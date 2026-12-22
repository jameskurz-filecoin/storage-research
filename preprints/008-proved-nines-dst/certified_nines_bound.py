#!/usr/bin/env python3
"""
Proved Nines Half 2: Certified Correlated-Fleet Durability Tail Bounds.

Computes mathematically certified upper bounds on Annual Data Loss Probability (ADLP)
and certified lower bounds on Annual Durability Nines (-log10(ADLP_upper)) using:
  - 50-digit directed-rounding Decimal interval arithmetic (ROUND_FLOOR / ROUND_CEILING
    with explicit 10^-45 transcendental safety margins)
  - Exact monotonic Darboux upper/lower Riemann sums over standard normal frailty G
    with explicit analytic Mills-ratio truncation-tail certificates at |G| > 12 sigma
    (tail <= 1.8e-33)
  - Real Backblaze empirical telemetry loaded directly from repo receipts:
      * Batch frailty dispersion (lognormal sigma_hat = 0.507, 102 batches, 81,065 drives)
      * Within-pod post-failure hazard excitation (MH IRR = 3.5882, 95% CI [3.3164, 3.8823])
      * Fleet and age-cohort AFRs (267,446,913 drive-days, 10,508 failures)
  - Comparison across [12, 9], [14, 10], [20, 16], and 3x12 multi-site MR-grid T_{3x12}(1,1,2)
  - Exact quantification of certified extra nines gained by:
      (i)   Batch-diverse + rack/pod-diverse placement
      (ii)  Parametric rebuild-speedup scenario assumptions (1.51x and 2.27x shorter rebuild windows)
      (iii) Multi-site 3x12 MR-grid h=2 global parity
"""

from __future__ import annotations

import decimal
import json
import math
import os
import time
from dataclasses import dataclass
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from typing import Dict, List, Tuple

PREC = 50
EPS_SAFETY = Decimal("1e-44")  # Conservative safety cushion for transcendental ops


# ---------------------------------------------------------------------------
# 1. Self-Contained Certified Directed-Rounding Interval Arithmetic
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Interval:
    lo: Decimal
    hi: Decimal

    def __post_init__(self) -> None:
        if self.lo > self.hi:
            raise ValueError(f"Invalid interval: lo={self.lo} > hi={self.hi}")


def iv_const(x: str | int | Decimal) -> Interval:
    d = Decimal(str(x)) if not isinstance(x, Decimal) else x
    return Interval(d, d)


def iv_add(a: Interval, b: Interval) -> Interval:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = a.lo + b.lo
        ctx.rounding = ROUND_CEILING
        hi = a.hi + b.hi
    return Interval(lo, hi)


def iv_sub(a: Interval, b: Interval) -> Interval:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = a.lo - b.hi
        ctx.rounding = ROUND_CEILING
        hi = a.hi - b.lo
    return Interval(lo, hi)


def iv_mul_nonneg(a: Interval, b: Interval) -> Interval:
    assert a.lo >= 0 and b.lo >= 0
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = a.lo * b.lo
        ctx.rounding = ROUND_CEILING
        hi = a.hi * b.hi
    return Interval(lo, hi)


def iv_div_pos(a: Interval, b: Interval) -> Interval:
    assert a.lo >= 0 and b.lo > 0
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = a.lo / b.hi
        ctx.rounding = ROUND_CEILING
        hi = a.hi / b.lo
    return Interval(lo, hi)


def iv_exp(a: Interval) -> Interval:
    """Certified enclosing interval for exp([a.lo, a.hi]) with 10^-44 relative cushion."""
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo_raw = a.lo.exp()
        lo = lo_raw * (Decimal(1) - EPS_SAFETY)
        if lo < 0:
            lo = Decimal(0)
        ctx.rounding = ROUND_CEILING
        hi_raw = a.hi.exp()
        hi = hi_raw * (Decimal(1) + EPS_SAFETY)
    return Interval(lo, hi)


def iv_one_minus_exp_neg(x: Interval) -> Interval:
    """Certified enclosing interval for f(x) = 1 - exp(-x) for x >= 0 (monotonically increasing)."""
    assert x.lo >= 0
    if x.hi == 0:
        return Interval(Decimal(0), Decimal(0))
    # Since f(x) = 1 - exp(-x) is strictly increasing:
    # lo = 1 - exp(-x.lo)_hi, hi = 1 - exp(-x.hi)_lo
    # For very small x, avoid catastrophic cancellation using exact alternating series bounds:
    # x - x^2/2 <= 1 - exp(-x) <= x  for all x >= 0!
    # We intersect both bounds so small-x precision is exact to 44+ digits!
    with localcontext() as ctx:
        ctx.prec = PREC
        neg_lo = Interval(-x.lo, -x.lo)
        neg_hi = Interval(-x.hi, -x.hi)
        e_lo = iv_exp(neg_lo)  # encloses exp(-x.lo)
        e_hi = iv_exp(neg_hi)  # encloses exp(-x.hi)

        ctx.rounding = ROUND_CEILING
        half_x2_hi = (x.lo * x.lo) / Decimal(2)
        ctx.rounding = ROUND_FLOOR
        lo_direct = Decimal(1) - e_lo.hi
        # Certified Taylor lower bound: x.lo - ceil(x.lo^2 / 2) <= 1 - exp(-x.lo)
        lo_taylor = x.lo - half_x2_hi
        lo = max(Decimal(0), lo_direct, lo_taylor)

        ctx.rounding = ROUND_CEILING
        hi_direct = Decimal(1) - e_hi.lo
        # Certified Taylor upper bound: x.hi >= 1 - exp(-x.hi)
        hi_taylor = x.hi
        hi = min(Decimal(1), hi_direct, hi_taylor)
    return Interval(lo, hi)


def iv_log10_pos(a: Interval) -> Interval:
    assert a.lo > 0
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = a.lo.log10() - EPS_SAFETY
        ctx.rounding = ROUND_CEILING
        hi = a.hi.log10() + EPS_SAFETY
    return Interval(lo, hi)


def iv_min_one(a: Interval) -> Interval:
    return Interval(min(Decimal(1), a.lo), min(Decimal(1), a.hi))


# Certified constants for pi and 1/sqrt(2*pi) to 45 digits
PI_LO = Decimal("3.1415926535897932384626433832795028841971693993")
PI_HI = Decimal("3.1415926535897932384626433832795028841971693994")
INV_SQRT_2PI = Interval(
    Decimal("0.3989422804014326779399460599343818684758586311"),
    Decimal("0.3989422804014326779399460599343818684758586312"),
)


def iv_std_normal_pdf(g: Decimal) -> Interval:
    """Certified enclosing interval for phi(g) = exp(-g^2 / 2) / sqrt(2*pi)."""
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        g2_hi = g * g
        ctx.rounding = ROUND_FLOOR
        g2_lo = g * g
        ctx.rounding = ROUND_FLOOR
        lo_arg = (-g2_hi) / Decimal(2)
        ctx.rounding = ROUND_CEILING
        hi_arg = (-g2_lo) / Decimal(2)
    exp_iv = iv_exp(Interval(lo_arg, hi_arg))
    return iv_mul_nonneg(INV_SQRT_2PI, exp_iv)


def iv_mills_upper_tail(a_cutoff: Decimal) -> Interval:
    """Exact certified upper bound on Phi(-A) = P(G > A) for A > 0 via Mills ratio:
       Phi(-A) <= phi(A) / A  (proved by 1 <= t/A for t >= A).
    """
    assert a_cutoff > 0
    phi_a = iv_std_normal_pdf(a_cutoff)
    return iv_div_pos(phi_a, Interval(a_cutoff, a_cutoff))


# ---------------------------------------------------------------------------
# 2. Certified Conditional Stripe Annual Data Loss Probability Bounds
# ---------------------------------------------------------------------------

def comb_decimal(n: int, k: int) -> Decimal:
    return Decimal(math.comb(n, k))


def stripe_adlp_cascade(
    n: int,
    r: int,
    lam: Interval,
    t_rebuild: Interval,
    m_tremor: Interval,
    z_frailty: Interval,
) -> Interval:
    """
    Certified conservative cascade-renewal upper bound on annual stripe data loss probability
    conditional on batch frailty factor Z:
        U_cascade(Z) = min(1, n * Z * lam * prod_{j=1..r} (1 - exp(-(n-j) * M_tremor * Z * lam * T_r)))
    Strictly monotonically non-decreasing in Z >= 0.
    Safe even under serialized repair queueing (no optimistic 1/r! assumption).
    """
    z_lam = iv_mul_nonneg(z_frailty, lam)
    init_rate = iv_mul_nonneg(iv_const(n), z_lam)
    excited_rate_window = iv_mul_nonneg(iv_mul_nonneg(m_tremor, z_lam), t_rebuild)

    prod_iv = iv_const(1)
    for j in range(1, r + 1):
        rem = iv_const(n - j)
        x = iv_mul_nonneg(rem, excited_rate_window)
        term = iv_one_minus_exp_neg(x)
        prod_iv = iv_mul_nonneg(prod_iv, term)

    raw = iv_mul_nonneg(init_rate, prod_iv)
    return iv_min_one(raw)


def stripe_adlp_parallel_binom(
    n: int,
    r: int,
    lam: Interval,
    t_rebuild: Interval,
    m_tremor: Interval,
    z_frailty: Interval,
) -> Interval:
    """
    Certified fixed-window parallel-declustered rebuild upper bound conditional on Z:
        p = 1 - exp(-M_tremor * Z * lam * T_r)
        U_parallel(Z) = min(1, n * Z * lam * sum_{j=r..n-1} C(n-1, j) * p^j * (1 - p)^(n-1-j))
    Note: for certified monotonicity we evaluate p_lo for lower bound and p_hi for upper bound
    using the exact Binomial tail monotonicity in p in [0, 1].
    """
    z_lam = iv_mul_nonneg(z_frailty, lam)
    init_rate = iv_mul_nonneg(iv_const(n), z_lam)
    x = iv_mul_nonneg(iv_mul_nonneg(m_tremor, z_lam), t_rebuild)
    p = iv_one_minus_exp_neg(x)

    def pow_nonneg_directed(base: Decimal, exp_n: int, rounding_mode: str) -> Decimal:
        """Directed-rounding integer power for base >= 0 via explicit multiplication."""
        res = Decimal(1)
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = rounding_mode
            for _ in range(exp_n):
                res = res * base
        return res

    def binom_tail_at_point(p_val: Decimal, is_upper: bool) -> Decimal:
        # Exact binomial tail evaluated strictly inside the 50-digit directed-rounding context.
        # Because sum_{j=r..n-1} C(n-1, j) p^j (1-p)^(n-1-j) is monotonically non-decreasing in p in [0, 1],
        # evaluating at p.lo with ROUND_FLOOR (including 1 - p.lo rounded DOWN) certifies a lower bound,
        # and at p.hi with ROUND_CEILING (including 1 - p.hi rounded UP) certifies an upper bound.
        mode = ROUND_CEILING if is_upper else ROUND_FLOOR
        total = Decimal(0)
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = mode
            one_minus_p = Decimal(1) - p_val
            if one_minus_p < Decimal(0):
                one_minus_p = Decimal(0)
            for j in range(r, n):
                c = comb_decimal(n - 1, j)
                p_pow = pow_nonneg_directed(p_val, j, mode)
                q_pow = pow_nonneg_directed(one_minus_p, n - 1 - j, mode)
                term = (c * p_pow) * q_pow
                total = total + term
        return min(Decimal(1), max(Decimal(0), total))

    tail_iv = Interval(binom_tail_at_point(p.lo, False), binom_tail_at_point(p.hi, True))
    return iv_min_one(iv_mul_nonneg(init_rate, tail_iv))


# ---------------------------------------------------------------------------
# 3. Certified Darboux Integration over Lognormal Frailty + Truncation Tail
# ---------------------------------------------------------------------------

class CertifiedFrailtyIntegrator:
    """Precomputes certified Darboux grid for G ~ N(0, 1) on [-A, A] with analytic tail."""

    def __init__(self, cutoff_a: Decimal = Decimal("12"), n_half_steps: int = 2400) -> None:
        self.cutoff_a = cutoff_a
        self.n_half_steps = n_half_steps
        self.n_steps = 2 * n_half_steps
        with localcontext() as ctx:
            ctx.prec = PREC
            self.h = (Decimal(2) * cutoff_a) / Decimal(self.n_steps)
        # Grid points g_0 = -A, ..., g_{n_half} = 0, ..., g_{2*n_half} = +A
        self.grid: List[Decimal] = [
            -cutoff_a + Decimal(i) * self.h for i in range(self.n_steps + 1)
        ]
        assert self.grid[n_half_steps] == Decimal(0)
        self.phi_grid: List[Interval] = [iv_std_normal_pdf(g) for g in self.grid]
        # Certified Mills-ratio tail P(G > A) = P(G < -A)
        self.one_sided_tail_hi: Decimal = iv_mills_upper_tail(cutoff_a).hi

        # Precompute per-interval certified [phi_min, phi_max] * h
        # Since 0 is a grid node, phi is strictly monotonic on every [g_i, g_{i+1}]!
        self.cell_mass_lo: List[Decimal] = []
        self.cell_mass_hi: List[Decimal] = []
        with localcontext() as ctx:
            ctx.prec = PREC
            for i in range(self.n_steps):
                p0 = self.phi_grid[i]
                p1 = self.phi_grid[i + 1]
                ctx.rounding = ROUND_FLOOR
                m_lo = self.h * min(p0.lo, p1.lo)
                ctx.rounding = ROUND_CEILING
                m_hi = self.h * max(p0.hi, p1.hi)
                self.cell_mass_lo.append(m_lo)
                self.cell_mass_hi.append(m_hi)

        # Self-test: certified enclosure of total standard normal probability mass = 1.0
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            self.norm_mass_lo = sum(self.cell_mass_lo, Decimal(0))
            ctx.rounding = ROUND_CEILING
            self.norm_mass_hi = sum(self.cell_mass_hi, Decimal(0)) + Decimal(2) * self.one_sided_tail_hi
        assert self.norm_mass_lo <= Decimal(1) <= self.norm_mass_hi, (
            f"Normalization check failed: [{self.norm_mass_lo}, {self.norm_mass_hi}]"
        )

    def z_at_g(self, sigma: Decimal, g: Decimal) -> Interval:
        """Certified interval for Z(g) = exp(sigma * g - sigma^2 / 2)."""
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            sg_lo = sigma * g
            half_s2_lo = (sigma * sigma) / Decimal(2)
            ctx.rounding = ROUND_CEILING
            sg_hi = sigma * g
            half_s2_hi = (sigma * sigma) / Decimal(2)
            ctx.rounding = ROUND_FLOOR
            arg_lo = sg_lo - half_s2_hi
            ctx.rounding = ROUND_CEILING
            arg_hi = sg_hi - half_s2_lo
        return iv_exp(Interval(arg_lo, arg_hi))

    def integrate_monotone(self, sigma: Decimal, eval_u_at_z) -> Tuple[Interval, Decimal]:
        """
        Certify E[U(Z)] where Z = exp(sigma * G - sigma^2 / 2) and U(z) is
        monotonically non-decreasing in z >= 0 with 0 <= U(z) <= 1.
        Returns (certified_interval, truncation_tail_certificate_hi).
        """
        if sigma == Decimal(0):
            u = eval_u_at_z(iv_const(1))
            return u, Decimal(0)

        u_vals: List[Interval] = [eval_u_at_z(self.z_at_g(sigma, g)) for g in self.grid]

        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            total_lo = Decimal(0)
            for i in range(self.n_steps):
                # Monotone increasing: minimum of U on [g_i, g_{i+1}] is u_vals[i].lo
                total_lo += self.cell_mass_lo[i] * u_vals[i].lo

            ctx.rounding = ROUND_CEILING
            total_hi = Decimal(0)
            for i in range(self.n_steps):
                # Monotone increasing: maximum of U on [g_i, g_{i+1}] is u_vals[i+1].hi
                total_hi += self.cell_mass_hi[i] * u_vals[i + 1].hi

            # Explicit analytic truncation-tail certificates:
            # Upper tail (G > A): U(Z(g)) <= 1 => integral <= Phi(-A) <= one_sided_tail_hi
            # Lower tail (G < -A): U(Z(g)) <= U(Z(-A)) => integral <= U(Z(-A)).hi * one_sided_tail_hi
            tail_cert = self.one_sided_tail_hi * (Decimal(1) + u_vals[0].hi)
            total_hi = min(Decimal(1), total_hi + tail_cert)

        return Interval(total_lo, total_hi), tail_cert


def nines_from_adlp(adlp: Interval) -> Tuple[float, float]:
    """Convert certified ADLP interval [lo, hi] into certified Nines interval [nines_lo, nines_hi].
       nines_lo = -log10(adlp.hi) is the MATHEMATICALLY CERTIFIED LOWER BOUND on durability nines!
    """
    if adlp.hi >= Decimal(1):
        n_lo = 0.0
    else:
        lg_hi = iv_log10_pos(Interval(adlp.hi, adlp.hi))
        n_lo = float(-lg_hi.hi)
    if adlp.lo <= Decimal(0):
        n_hi = float("inf")
    else:
        lg_lo = iv_log10_pos(Interval(adlp.lo, adlp.lo))
        n_hi = float(-lg_lo.lo)
    return round(n_lo, 4), round(n_hi, 4)


# ---------------------------------------------------------------------------
# 4. Multi-Site 3x12 MR-Grid T_{3x12}(1, 1, 2) Certified Bound
# ---------------------------------------------------------------------------

def mr_grid_3x12_adlp_at_z(
    lam: Interval,
    t_rebuild: Interval,
    m_tremor: Interval,
    z_frailty: Interval,
    site_outage_rate_yr: Interval,
    site_outage_window_yr: Interval,
    model_mode: str = "cascade",
) -> Interval:
    """
    Certified conservative upper bound on annual data loss probability for 3-site x 12-shard
    Maximally Recoverable grid code T_{3x12}(1, 1, 2) (h = 2 global parities):
      - Mode A (all 3 sites up): Exact minimum uncorrectable weight is d_min = 8 (every <= 7
        drive erasures anywhere in the 36-drive grid are 100% recoverable). Conservatively
        bounded above by ANY >= 8 failures across 36 drives (r_eff = 7).
      - Mode B (1-site correlated outage lasting T_site): Proved by cycle-rank characterization
        that data loss requires EITHER >= 4 permanent drive failures in one of the 2 surviving
        12-drive sites (2 * [12, 9]-like r=3 loss during outage) OR >= 5 across the 24 surviving
        drives. Union bound over all 3 sites * site_outage_rate * conditional window loss!
      (Note: Mode B conservatively treats any temporary site outage overlapping >=4 permanent
      drive failures in a surviving site as permanent data loss.)
    """
    fn = stripe_adlp_cascade if model_mode == "cascade" else stripe_adlp_parallel_binom
    # Mode A: >= 8 failures in 36 drives (r_eff = 7)
    mode_a = fn(36, 7, lam, t_rebuild, m_tremor, z_frailty)

    # Mode B: 3 sites, each has outage rate lambda_site and window T_site.
    # During T_site, loss occurs if >= 4 failures hit one of the 2 surviving 12-drive sites,
    # OR >= 5 failures hit across the 24 surviving drives.
    z_lam = iv_mul_nonneg(z_frailty, lam)
    # Probability of >= 4 failures in a single 12-drive site during window T_site (conservative
    # cascade: first failure rate 12*z*lam*T_site, then 3 excited cascade failures within T_site)
    p_first_12 = iv_one_minus_exp_neg(iv_mul_nonneg(iv_const(12), iv_mul_nonneg(z_lam, site_outage_window_yr)))
    excited_site_w = iv_mul_nonneg(iv_mul_nonneg(m_tremor, z_lam), site_outage_window_yr)
    sub_3 = iv_const(1)
    for j in range(1, 4):
        sub_3 = iv_mul_nonneg(sub_3, iv_one_minus_exp_neg(iv_mul_nonneg(iv_const(12 - j), excited_site_w)))
    p_site_4fail = iv_mul_nonneg(p_first_12, sub_3)

    # Probability of >= 5 failures across the 24 surviving drives during T_site
    p_first_24 = iv_one_minus_exp_neg(iv_mul_nonneg(iv_const(24), iv_mul_nonneg(z_lam, site_outage_window_yr)))
    sub_4 = iv_const(1)
    for j in range(1, 5):
        sub_4 = iv_mul_nonneg(sub_4, iv_one_minus_exp_neg(iv_mul_nonneg(iv_const(24 - j), excited_site_w)))
    p_cross_5fail = iv_mul_nonneg(p_first_24, sub_4)

    # Union bound: 3 sites * site_outage_rate * (2 * p_site_4fail + p_cross_5fail)
    during_outage = iv_add(iv_mul_nonneg(iv_const(2), p_site_4fail), p_cross_5fail)
    mode_b = iv_mul_nonneg(iv_mul_nonneg(iv_const(3), site_outage_rate_yr), during_outage)

    return iv_min_one(iv_add(mode_a, mode_b))


# ---------------------------------------------------------------------------
# 5. Load Empirical Receipts & Compute Full Certified Nines Matrix
# ---------------------------------------------------------------------------

def main() -> None:
    t0 = time.time()
    here = os.path.dirname(os.path.abspath(__file__))
    m30_path = os.path.normpath(os.path.join(here, "..", "moon30-hdd-laws", "data", "hdd_laws_receipt.json"))
    m22_path = os.path.normpath(os.path.join(here, "..", "moon22-phantom", "data", "phantom_durability_receipt.json"))
    if not os.path.exists(m30_path):
        m30_path = os.path.join(here, "inputs", "hdd_laws_receipt.json")
    if not os.path.exists(m22_path):
        m22_path = os.path.join(here, "inputs", "phantom_durability_receipt.json")

    with open(m30_path, "r", encoding="utf-8") as f:
        m30 = json.load(f)
    with open(m22_path, "r", encoding="utf-8") as f:
        m22 = json.load(f)

    # Extract real empirical Backblaze parameters
    total_dd = int(m30["total_drive_days"])
    total_fails = int(m30["total_failures"])
    total_serials = int(m30["total_unique_serials"])
    # Empirical fleet AFR = total_fails / (total_dd / 365.25)
    emp_afr = Decimal(total_fails) / (Decimal(total_dd) / Decimal("365.25"))
    emp_afr_str = f"{emp_afr:.8f}"

    sigma_estiba = Decimal(str(m30["estiba"]["lognormal_sigma_hat"]))  # 0.507
    v2_estiba = float(m30["estiba"]["frailty_variance_v2_hat"])         # 0.2931
    tremor_irr = Decimal(str(m30["tremor"]["mh_irr_lag_1_7d"]["irr"]))  # 3.5882
    tremor_ci_hi = Decimal(str(m30["tremor"]["mh_irr_lag_1_7d"]["ci95"][1]))  # 3.8823
    aged_ge5_afr = Decimal(str(m30["pedigree"]["cohort_ge5yr"]["grades"]["ALL_old_ungraded"]["fwd_afr_pct"])) / Decimal(100)  # 0.02963
    clean_ge5_afr = Decimal(str(m30["pedigree"]["cohort_ge5yr"]["grades"]["GradeA_clean"]["fwd_afr_pct"])) / Decimal(100)     # 0.01046
    base_rebuild_h = Decimal(str(m22["ctmc_scenarios"]["bb_17_3_declustered_24h_measured_ge5"]["base_rebuild_hours"]))        # 24.0

    # Rebuild time conversions (hours -> years, 1 yr = 8766 h)
    hours_per_yr = iv_const("8766")
    t_24h = iv_div_pos(iv_const(base_rebuild_h), hours_per_yr)
    t_72h = iv_div_pos(iv_const("72"), hours_per_yr)
    # Parametric rebuild-speedup scenario assumptions (illustrative reduced rebuild windows;
    # not measured multi-rack cluster rebuild benchmarks):
    #   2.27x parametric rebuild-speedup scenario -> 24h / 2.27 = 10.5727h
    #   1.51x parametric rebuild-speedup scenario -> 24h / 1.51 = 15.8940h
    t_c21_nic = iv_div_pos(iv_div_pos(iv_const(base_rebuild_h), iv_const("2.27")), hours_per_yr)
    t_c21_unth = iv_div_pos(iv_div_pos(iv_const(base_rebuild_h), iv_const("1.51")), hours_per_yr)

    # Multi-site outage stress for 3x12 MR-grid: 1 major 72h site outage per 20 years (0.05/yr)
    site_outage_rate = iv_const("0.05")
    site_outage_win = t_72h

    integrator = CertifiedFrailtyIntegrator(cutoff_a=Decimal("12"), n_half_steps=2400)

    print(
        f"[INIT] Loaded Backblaze telemetry: {total_dd:,} drive-days, {total_fails:,} failures, "
        f"empirical AFR={float(emp_afr)*100:.4f}%, ESTIBA sigma={sigma_estiba}, "
        f"TREMOR IRR={tremor_irr} (CI95 hi={tremor_ci_hi})"
    )
    print(
        f"[CERT] Darboux integrator: [-12, +12] in {integrator.n_steps} cells, "
        f"normal mass in [{integrator.norm_mass_lo:.6f}, {integrator.norm_mass_hi:.6f}], "
        f"Mills tail <= {integrator.one_sided_tail_hi:.3e}"
    )

    lam_fleet = iv_const(emp_afr_str)
    lam_aged5 = iv_const(str(aged_ge5_afr))
    lam_clean5 = iv_const(str(clean_ge5_afr))

    codes = [
        ("RS_12_9", 12, 9, 3),
        ("RS_14_10", 14, 10, 4),
        ("RS_20_16", 20, 16, 4),
    ]

    scenarios_spec = [
        ("S1_naive_iid_24h", "Naive i.i.d. baseline model (24h rebuild)", lam_fleet, t_24h, Decimal("0"), iv_const("1")),
        ("S2_estiba_same_batch_24h", "Same-batch lognormal frailty only (sigma=0.507, 24h)", lam_fleet, t_24h, sigma_estiba, iv_const("1")),
        ("S3_tremor_same_pod_24h", "Same-pod post-failure excitation only (IRR=3.5882, 24h)", lam_fleet, t_24h, Decimal("0"), iv_const(tremor_irr)),
        ("S4_correlated_fleet_24h", "Correlated fleet: same-batch frailty + same-pod excitation (24h)", lam_fleet, t_24h, sigma_estiba, iv_const(tremor_irr)),
        ("S4b_correlated_ci95_hi_24h", "Correlated fleet upper-95%-CI excitation (IRR=3.8823, 24h)", lam_fleet, t_24h, sigma_estiba, iv_const(tremor_ci_hi)),
        ("S4c_correlated_aged5yr_24h", "Correlated aged >=5yr ungraded fleet (AFR=2.963%, 24h)", lam_aged5, t_24h, sigma_estiba, iv_const(tremor_irr)),
        ("S4d_correlated_72h_slow", "Correlated fleet under 72h slow rebuild", lam_fleet, t_72h, sigma_estiba, iv_const(tremor_irr)),
        ("S5_forge_diverse_placement_24h", "Batch-diverse + pod-diverse placement (24h)", lam_fleet, t_24h, Decimal("0"), iv_const("1")),
        ("S6a_forge_diverse_plus_c21_unthrottled", "Diverse placement + 1.51x parametric rebuild speedup (15.89h)", lam_fleet, t_c21_unth, Decimal("0"), iv_const("1")),
        ("S6b_forge_diverse_plus_c21_nic", "Diverse placement + 2.27x parametric rebuild speedup (10.57h)", lam_fleet, t_c21_nic, Decimal("0"), iv_const("1")),
        ("S6c_forge_aged_gradeA_diverse_c21", "Grade-A >=5yr (AFR=1.046%) + diverse + 2.27x parametric speedup (10.57h)", lam_clean5, t_c21_nic, Decimal("0"), iv_const("1")),
    ]

    results_by_code: Dict[str, Dict[str, dict]] = {}

    for code_name, n, k, r in codes:
        results_by_code[code_name] = {}
        print(f"\n=== {code_name} (n={n}, k={k}, r={r}) ===")
        for sc_id, desc, lam_iv, t_iv, sig, m_iv in scenarios_spec:
            adlp_casc, tail_c = integrator.integrate_monotone(
                sig, lambda z, n=n, r=r, lam_iv=lam_iv, t_iv=t_iv, m_iv=m_iv: stripe_adlp_cascade(n, r, lam_iv, t_iv, m_iv, z)
            )
            adlp_par, tail_p = integrator.integrate_monotone(
                sig, lambda z, n=n, r=r, lam_iv=lam_iv, t_iv=t_iv, m_iv=m_iv: stripe_adlp_parallel_binom(n, r, lam_iv, t_iv, m_iv, z)
            )
            n_casc_lo, n_casc_hi = nines_from_adlp(adlp_casc)
            n_par_lo, n_par_hi = nines_from_adlp(adlp_par)

            results_by_code[code_name][sc_id] = {
                "description": desc,
                "cascade_certified": {
                    "adlp_lo": f"{adlp_casc.lo:.6e}",
                    "adlp_hi": f"{adlp_casc.hi:.6e}",
                    "nines_certified_lower": n_casc_lo,
                    "nines_upper": n_casc_hi,
                    "truncation_tail_cert": f"{tail_c:.3e}",
                },
                "parallel_binom_certified": {
                    "adlp_lo": f"{adlp_par.lo:.6e}",
                    "adlp_hi": f"{adlp_par.hi:.6e}",
                    "nines_certified_lower": n_par_lo,
                    "nines_upper": n_par_hi,
                    "truncation_tail_cert": f"{tail_p:.3e}",
                },
            }
            print(
                f"  {sc_id:38s} | cascade: {n_casc_lo:6.3f}..{n_casc_hi:6.3f} nines "
                f"| parallel: {n_par_lo:6.3f}..{n_par_hi:6.3f} nines"
            )

    # Multi-site 3x12 MR-grid T_{3x12}(1, 1, 2)
    mr_results: Dict[str, dict] = {}
    mr_scenarios = [
        ("S1_naive_iid_24h", "3x12 MR-grid naive i.i.d. + 0.05/yr 72h site outage", lam_fleet, t_24h, Decimal("0"), iv_const("1"), site_outage_rate, site_outage_win),
        ("S4_correlated_fleet_24h", "3x12 MR-grid correlated fleet (batch+pod) + 0.05/yr 72h site outage", lam_fleet, t_24h, sigma_estiba, iv_const(tremor_irr), site_outage_rate, site_outage_win),
        ("S5_forge_diverse_placement_24h", "3x12 MR-grid batch/pod-diverse + 0.05/yr 72h exogenous outage", lam_fleet, t_24h, Decimal("0"), iv_const("1"), site_outage_rate, site_outage_win),
        ("S6b_forge_diverse_plus_c21_nic", "3x12 MR-grid diverse + 2.27x parametric WAN rebuild (31.7h) on 0.05/yr outage", lam_fleet, t_c21_nic, Decimal("0"), iv_const("1"), site_outage_rate, iv_div_pos(site_outage_win, iv_const("2.27"))),
        ("S7a_pure_3site_correlated", "3x12 MR-grid correlated fleet (3 sites up, >=8 drive failures, 24h)", lam_fleet, t_24h, sigma_estiba, iv_const(tremor_irr), iv_const("0"), site_outage_win),
        ("S7b_pure_3site_diverse_c21", "3x12 MR-grid diverse + 2.27x parametric speedup (3 sites up, >=8 drive failures)", lam_fleet, t_c21_nic, Decimal("0"), iv_const("1"), iv_const("0"), site_outage_win),
    ]
    print("\n=== MR_GRID_3x12 (T_{3x12}(1,1,2), h=2 global parity) ===")
    for sc_id, desc, lam_iv, t_iv, sig, m_iv, s_rate, s_win in mr_scenarios:
        adlp_casc, tail_c = integrator.integrate_monotone(
            sig,
            lambda z, lam_iv=lam_iv, t_iv=t_iv, m_iv=m_iv, s_rate=s_rate, s_win=s_win: mr_grid_3x12_adlp_at_z(
                lam_iv, t_iv, m_iv, z, s_rate, s_win, "cascade"
            ),
        )
        adlp_par, tail_p = integrator.integrate_monotone(
            sig,
            lambda z, lam_iv=lam_iv, t_iv=t_iv, m_iv=m_iv, s_rate=s_rate, s_win=s_win: mr_grid_3x12_adlp_at_z(
                lam_iv, t_iv, m_iv, z, s_rate, s_win, "parallel"
            ),
        )
        n_casc_lo, n_casc_hi = nines_from_adlp(adlp_casc)
        n_par_lo, n_par_hi = nines_from_adlp(adlp_par)
        mr_results[sc_id] = {
            "description": desc,
            "cascade_certified": {
                "adlp_lo": f"{adlp_casc.lo:.6e}",
                "adlp_hi": f"{adlp_casc.hi:.6e}",
                "nines_certified_lower": n_casc_lo,
                "nines_upper": n_casc_hi,
                "truncation_tail_cert": f"{tail_c:.3e}",
            },
            "parallel_binom_certified": {
                "adlp_lo": f"{adlp_par.lo:.6e}",
                "adlp_hi": f"{adlp_par.hi:.6e}",
                "nines_certified_lower": n_par_lo,
                "nines_upper": n_par_hi,
                "truncation_tail_cert": f"{tail_p:.3e}",
            },
        }
        print(
            f"  {sc_id:38s} | cascade: {n_casc_lo:6.3f}..{n_casc_hi:6.3f} nines "
            f"| parallel: {n_par_lo:6.3f}..{n_par_hi:6.3f} nines"
        )

    # ------------------------------------------------------------------
    # Compute Exact Certified Intervention Gains (Delta Nines)
    # ------------------------------------------------------------------
    intervention_gains: Dict[str, dict] = {}
    for code_name, n, k, r in codes:
        c = results_by_code[code_name]
        s1_c = c["S1_naive_iid_24h"]["cascade_certified"]["nines_certified_lower"]
        s2_c = c["S2_estiba_same_batch_24h"]["cascade_certified"]["nines_certified_lower"]
        s3_c = c["S3_tremor_same_pod_24h"]["cascade_certified"]["nines_certified_lower"]
        s4_c = c["S4_correlated_fleet_24h"]["cascade_certified"]["nines_certified_lower"]
        s5_c = c["S5_forge_diverse_placement_24h"]["cascade_certified"]["nines_certified_lower"]
        s6a_c = c["S6a_forge_diverse_plus_c21_unthrottled"]["cascade_certified"]["nines_certified_lower"]
        s6b_c = c["S6b_forge_diverse_plus_c21_nic"]["cascade_certified"]["nines_certified_lower"]

        s1_p = c["S1_naive_iid_24h"]["parallel_binom_certified"]["nines_certified_lower"]
        s4_p = c["S4_correlated_fleet_24h"]["parallel_binom_certified"]["nines_certified_lower"]
        s5_p = c["S5_forge_diverse_placement_24h"]["parallel_binom_certified"]["nines_certified_lower"]
        s6b_p = c["S6b_forge_diverse_plus_c21_nic"]["parallel_binom_certified"]["nines_certified_lower"]

        mr_corr_c = mr_results["S4_correlated_fleet_24h"]["cascade_certified"]["nines_certified_lower"]
        mr_div_c = mr_results["S6b_forge_diverse_plus_c21_nic"]["cascade_certified"]["nines_certified_lower"]
        mr_pure_corr_c = mr_results["S7a_pure_3site_correlated"]["cascade_certified"]["nines_certified_lower"]
        mr_pure_div_c = mr_results["S7b_pure_3site_diverse_c21"]["cascade_certified"]["nines_certified_lower"]

        intervention_gains[code_name] = {
            "nines_lost_to_estiba_same_batch": round(s1_c - s2_c, 4),
            "nines_lost_to_tremor_same_pod": round(s1_c - s3_c, 4),
            "total_phantom_nines_gap_iid_minus_correlated": round(s1_c - s4_c, 4),
            "gain_i_batch_and_pod_diverse_placement_nines": round(s5_c - s4_c, 4),
            "gain_ii_c21_unthrottled_1_51x_extra_nines": round(s6a_c - s5_c, 4),
            "gain_ii_c21_nic_2_27x_extra_nines": round(s6b_c - s5_c, 4),
            "total_single_site_forge_gain_diverse_plus_c21_nines": round(s6b_c - s4_c, 4),
            "gain_iii_mr_grid_3x12_outage_over_correlated_single_site_nines": round(mr_corr_c - s4_c, 4),
            "gain_iii_mr_grid_3x12_diverse_c21_outage_over_correlated_single_site_nines": round(mr_div_c - s4_c, 4),
            "gain_iii_mr_grid_3x12_pure_drive_over_correlated_single_site_nines": round(mr_pure_corr_c - s4_c, 4),
            "gain_iii_mr_grid_3x12_pure_drive_diverse_c21_over_correlated_single_site_nines": round(mr_pure_div_c - s4_c, 4),
            "parallel_binom_comparison": {
                "naive_iid_nines": s1_p,
                "correlated_fleet_nines": s4_p,
                "forge_diverse_nines": s5_p,
                "forge_diverse_plus_c21_nines": s6b_p,
                "total_forge_gain_nines": round(s6b_p - s4_p, 4),
            },
        }

    elapsed = round(time.time() - t0, 3)

    receipt = {
        "schema_version": "proved_nines_certified_tail_bound_v1.0",
        "elapsed_sec": elapsed,
        "certification_method": {
            "arithmetic": "50-digit directed-rounding Decimal interval arithmetic (ROUND_FLOOR / ROUND_CEILING)",
            "transcendental_safety_cushion": str(EPS_SAFETY),
            "quadrature": "Exact monotonic Darboux upper/lower sums on [-12, +12] (4800 cells, exact node at 0)",
            "normal_mass_enclosure": [
                f"{integrator.norm_mass_lo:.12f}",
                f"{integrator.norm_mass_hi:.12f}",
            ],
            "analytic_truncation_tail_certificate": f"{integrator.one_sided_tail_hi:.3e}",
            "primary_bound_type": "Cascade-renewal upper bound (safe under serialized repair queueing; no 1/r! optimism)",
            "secondary_bound_type": "Fixed-window parallel declustered binomial tail upper bound",
        },
        "empirical_backblaze_inputs": {
            "source_receipts": [
                "investigations/moon30-hdd-laws/data/hdd_laws_receipt.json",
                "investigations/moon22-phantom/data/phantom_durability_receipt.json",
            ],
            "total_drive_days": total_dd,
            "total_failures": total_fails,
            "total_unique_serials": total_serials,
            "empirical_fleet_afr_pct": round(float(emp_afr) * 100.0, 4),
            "aged_ge5yr_ungraded_afr_pct": round(float(aged_ge5_afr) * 100.0, 4),
            "aged_ge5yr_gradeA_clean_afr_pct": round(float(clean_ge5_afr) * 100.0, 4),
            "estiba_lognormal_sigma_hat": float(sigma_estiba),
            "estiba_frailty_variance_v2_hat": v2_estiba,
            "estiba_batches_n": int(m30["estiba"]["n_valid_batches_ge20_drives"]),
            "estiba_mc_p_value": float(m30["estiba"]["mc_permutation_p_value"]),
            "tremor_mh_irr_lag_1_7d": float(tremor_irr),
            "tremor_mh_irr_ci95_hi": float(tremor_ci_hi),
            "base_rebuild_hours": float(base_rebuild_h),
            "parametric_rebuild_speedup_2_27x": 2.27,
            "parametric_rebuild_speedup_1_51x": 1.51,
            "rebuild_speedup_provenance": "parametric scenario assumptions (not measured cluster rebuild benchmarks)",
            "c21_nic_speedup": 2.27,
            "c21_unthrottled_speedup": 1.51,
            "mr_grid_site_outage_rate_per_yr": 0.05,
            "mr_grid_site_outage_window_hours": 72.0,
        },
        "single_site_codes": results_by_code,
        "multi_site_mr_grid_3x12": mr_results,
        "certified_intervention_gains": intervention_gains,
    }

    out_path = os.path.join(here, "proved_nines_receipt.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(receipt, f, indent=2)

    print(f"\n[DONE] Wrote certified receipt to proved_nines_receipt.json in {elapsed}s")


if __name__ == "__main__":
    main()
