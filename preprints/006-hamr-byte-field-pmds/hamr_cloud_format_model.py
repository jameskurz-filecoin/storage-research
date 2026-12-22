#!/usr/bin/env python3
"""
Cloud-Format HAMR Density Scaling via Byte-Field GF(256) PMDS/MR Codes.

First-principles physical channel model, Polyanskiy-Poor-Verdu (PPV) finite-blocklength
4 KiB LDPC code-rate model, granular FePt HAMR areal-density & TMR/ATI guardband
scaling, 20-surface HAMR manufacturing binning/yield salvage, 50-digit certified
directed-rounding interval durability bounds (loading real Backblaze ESTIBA + TREMOR
parameters from Preprint 008), and foreground read tail-latency + fast-fail TLER analysis.

Outputs: cloud_format_hamr_receipt.json
"""

from __future__ import annotations

import json
import math
import time
from dataclasses import dataclass
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np

PREC = 50
EPS_SAFETY = Decimal("1e-44")

REPO_ROOT = Path(__file__).resolve().parent
MOON39_RECEIPT = Path(__file__).resolve().parents[1] / "008-proved-nines-dst" / "proved_nines_receipt.json"
ATLAS_RECEIPT = Path(__file__).resolve().parents[2] / "verifiers" / "mr_grid" / "atlas" / "mr_grid_field_atlas_receipt.json"
CODEC_RECEIPT = Path(__file__).resolve().parents[2] / "verifiers" / "mr_grid" / "atlas" / "codec_benchmark_receipt.json"
OUT_PATH = Path(__file__).resolve().parent / "cloud_format_hamr_receipt.json"

SECTOR_BYTES = 4096
SECTOR_BITS = SECTOR_BYTES * 8  # 32,768 bits
CHUNK_1MIB_SECTORS = 256        # 1 MiB = 256 x 4 KiB sectors
CHUNK_4MIB_SECTORS = 1024       # 4 MiB = 1024 x 4 KiB sectors
HOURS_PER_YEAR = Decimal("8766")


# ============================================================================
# 1. Certified 50-Digit Directed-Rounding Decimal Interval Arithmetic
# ============================================================================

@dataclass(frozen=True)
class Interval:
    lo: Decimal
    hi: Decimal

    def __post_init__(self) -> None:
        if self.lo > self.hi:
            raise ValueError(f"Invalid interval: lo={self.lo} > hi={self.hi}")


def iv_const(x: str | int | float | Decimal) -> Interval:
    d = x if isinstance(x, Decimal) else Decimal(str(x))
    return Interval(d, d)


def iv_add(a: Interval, b: Interval) -> Interval:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = a.lo + b.lo
        ctx.rounding = ROUND_CEILING
        hi = a.hi + b.hi
    return Interval(lo, hi)


def iv_sub_nonneg(a: Interval, b: Interval) -> Interval:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = max(Decimal(0), a.lo - b.hi)
        ctx.rounding = ROUND_CEILING
        hi = max(Decimal(0), a.hi - b.lo)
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


def iv_pow_int(a: Interval, k: int) -> Interval:
    assert k >= 0 and a.lo >= 0
    if k == 0:
        return iv_const(1)
    res = iv_const(1)
    base = a
    e = k
    while e > 0:
        if e & 1:
            res = iv_mul_nonneg(res, base)
        e >>= 1
        if e > 0:
            base = iv_mul_nonneg(base, base)
    return res


def iv_exp(a: Interval) -> Interval:
    with localcontext() as ctx:
        ctx.prec = PREC + 20
        exp_lo_raw = a.lo.exp()
        exp_hi_raw = a.hi.exp()
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = max(Decimal(0), exp_lo_raw * (Decimal(1) - EPS_SAFETY))
        ctx.rounding = ROUND_CEILING
        hi = exp_hi_raw * (Decimal(1) + EPS_SAFETY)
    return Interval(lo, hi)


def iv_ln(a: Interval) -> Interval:
    assert a.lo > 0
    with localcontext() as ctx:
        ctx.prec = PREC + 20
        ln_lo_raw = a.lo.ln()
        ln_hi_raw = a.hi.ln()
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = ln_lo_raw - EPS_SAFETY * (Decimal(1) + ln_lo_raw.copy_abs())
        ctx.rounding = ROUND_CEILING
        hi = ln_hi_raw + EPS_SAFETY * (Decimal(1) + ln_hi_raw.copy_abs())
    return Interval(lo, hi)


def iv_neg_ln_one_minus(p: Interval) -> Interval:
    """Certified enclosing interval for -ln(1 - p) for p in [0, 1)."""
    assert Decimal(0) <= p.lo and p.hi < Decimal(1)
    with localcontext() as ctx:
        ctx.prec = PREC + 20
        ctx.rounding = ROUND_FLOOR
        om_lo = Decimal(1) - p.hi
        ctx.rounding = ROUND_CEILING
        om_hi = Decimal(1) - p.lo
        neg_ln_lo_raw = om_hi.ln().copy_negate()
        neg_ln_hi_raw = om_lo.ln().copy_negate()
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = max(Decimal(0), neg_ln_lo_raw - EPS_SAFETY * (Decimal(1) + neg_ln_lo_raw.copy_abs()))
        ctx.rounding = ROUND_CEILING
        hi = neg_ln_hi_raw + EPS_SAFETY * (Decimal(1) + neg_ln_hi_raw.copy_abs())
    return Interval(lo, hi)


def iv_one_minus_exp_neg(x: Interval) -> Interval:
    assert x.lo >= 0
    if x.hi == 0:
        return iv_const(0)
    with localcontext() as ctx:
        ctx.prec = PREC + 20
        # copy_negate() never rounds; compute exp(-x) strictly inside high-precision localcontext
        neg_lo = x.lo.copy_negate()
        neg_hi = x.hi.copy_negate()
        e_at_lo_raw = neg_lo.exp()
        e_at_hi_raw = neg_hi.exp()
        # For 1 - exp(-x) (increasing in x):
        #   lower bound uses upper bound on exp(-x.lo)
        #   upper bound uses lower bound on exp(-x.hi)
        ctx.rounding = ROUND_CEILING
        e_at_lo_hi = e_at_lo_raw * (Decimal(1) + EPS_SAFETY)
        ctx.rounding = ROUND_FLOOR
        e_at_hi_lo = max(Decimal(0), e_at_hi_raw * (Decimal(1) - EPS_SAFETY))
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = max(Decimal(0), Decimal(1) - e_at_lo_hi)
        ctx.rounding = ROUND_CEILING
        hi = min(Decimal(1), Decimal(1) - e_at_hi_lo)
    return Interval(lo, hi)


def iv_clamp_prob(a: Interval) -> Interval:
    return Interval(max(Decimal(0), min(Decimal(1), a.lo)), max(Decimal(0), min(Decimal(1), a.hi)))


def iv_one_minus_pow_one_minus_p(p: Interval, count: int) -> Interval:
    """Certified enclosing interval for 1 - (1 - p)^count for p in [0, 1]."""
    if count <= 0 or p.hi == 0:
        return iv_const(0)
    if p.lo >= 1:
        return iv_const(1)
    # 1 - p in [1 - p.hi, 1 - p.lo]; use exp(count * ln(1 - p)) for huge count (e.g. 7.3e9)
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        om_lo = max(Decimal("1e-45"), Decimal(1) - p.hi)
        ctx.rounding = ROUND_CEILING
        om_hi = min(Decimal(1), Decimal(1) - p.lo)
    if om_hi == Decimal(1):
        # p.lo == 0 -> lower bound is 0
        ln_om_lo = iv_ln(Interval(om_lo, om_lo))
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            arg_lo = Decimal(count) * ln_om_lo.lo
            ctx.rounding = ROUND_CEILING
            arg_hi = Decimal(count) * ln_om_lo.hi
        surv_min = iv_exp(Interval(arg_lo, arg_hi)).lo
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_CEILING
            hi = min(Decimal(1), Decimal(1) - surv_min)
        return Interval(Decimal(0), hi)
    ln_om = iv_ln(Interval(om_lo, om_hi))
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        arg_lo = Decimal(count) * ln_om.lo
        ctx.rounding = ROUND_CEILING
        arg_hi = Decimal(count) * ln_om.hi
    surv = iv_exp(Interval(arg_lo, arg_hi))
    return iv_clamp_prob(iv_sub_nonneg(iv_const(1), surv))


def iv_nines_bounds(adlp: Interval) -> Tuple[float, float]:
    """Return (certified_nines_lower, nines_upper) from ADLP interval."""
    with localcontext() as ctx:
        ctx.prec = PREC + 20
        if adlp.hi <= 0:
            n_lo = 99.0
        elif adlp.hi >= 1:
            n_lo = 0.0
        else:
            raw_lo = adlp.hi.log10().copy_negate()
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            n_lo = float(raw_lo - EPS_SAFETY * (Decimal(1) + raw_lo.copy_abs()))
        ctx.prec = PREC + 20
        if adlp.lo <= 0:
            n_hi = 99.0
        elif adlp.lo >= 1:
            n_hi = 0.0
        else:
            raw_hi = adlp.lo.log10().copy_negate()
            ctx.prec = PREC
            ctx.rounding = ROUND_CEILING
            n_hi = float(raw_hi + EPS_SAFETY * (Decimal(1) + raw_hi.copy_abs()))
    return round(n_lo, 4), round(n_hi, 4)


def binom_pmf_iv(n: int, k: int, p: Interval) -> Interval:
    c = Decimal(math.comb(n, k))
    q = iv_clamp_prob(iv_sub_nonneg(iv_const(1), p))
    return iv_mul_nonneg(iv_const(c), iv_mul_nonneg(iv_pow_int(p, k), iv_pow_int(q, n - k)))


def binom_tail_iv(n: int, k_min: int, p: Interval) -> Interval:
    """Exact interval for P(Binom(n, p) >= k_min)."""
    if k_min <= 0:
        return iv_const(1)
    if k_min > n:
        return iv_const(0)
    acc = iv_const(0)
    for k in range(k_min, n + 1):
        acc = iv_add(acc, binom_pmf_iv(n, k, p))
    return iv_clamp_prob(acc)


def pmds_group_loss_iv(m: int, n_surv: int, spare_local: int, h: int, p_sec: Interval) -> Interval:
    """
    Exact certified interval for P(sum_{i=1}^m max(0, X_i - spare_local) >= h + 1),
    where X_i ~ Binom(n_surv, p_sec) i.i.d. across m rows of a GF(256) PMDS stripe-group.

    Uses exact truncated (h+2)-state discrete convolution over {0, 1, ..., h, >=h+1}
    in 50-digit directed-rounding interval arithmetic (zero asymptotic approximation).
    """
    # Single-row distribution of E = min(h + 1, max(0, X - spare_local))
    row_dist: List[Interval] = [iv_const(0) for _ in range(h + 2)]
    for x in range(n_surv + 1):
        pmf = binom_pmf_iv(n_surv, x, p_sec)
        excess = max(0, x - spare_local)
        idx = min(h + 1, excess)
        row_dist[idx] = iv_add(row_dist[idx], pmf)

    # Exact m-fold convolution by repeated squaring (or sequential for m <= 64)
    dist = list(row_dist)
    for _ in range(m - 1):
        nxt = [iv_const(0) for _ in range(h + 2)]
        for a_idx in range(h + 2):
            if dist[a_idx].hi == 0:
                continue
            for b_idx in range(h + 2):
                if row_dist[b_idx].hi == 0:
                    continue
                c_idx = min(h + 1, a_idx + b_idx)
                nxt[c_idx] = iv_add(nxt[c_idx], iv_mul_nonneg(dist[a_idx], row_dist[b_idx]))
        dist = nxt
    return iv_clamp_prob(dist[h + 1])


# ============================================================================
# 2. Exact Polyanskiy-Poor-Verdu (PPV) Finite-Blocklength BI-AWGN Channel
# ============================================================================

# 80-point Gauss-Hermite quadrature nodes/weights for exact E_Z[f(Z)], Z ~ N(0,1)
_GH_X, _GH_W = np.polynomial.hermite.hermgauss(80)
_Z_NODES = _GH_X * math.sqrt(2.0)
_Z_WEIGHTS = _GH_W / math.sqrt(math.pi)


def norm_isf(p: float) -> float:
    """High-accuracy inverse normal survival function Q^{-1}(p) using Acklam + Halley refinement."""
    if p <= 0.0:
        return 38.0
    if p >= 0.5:
        return 0.0
    # Initial guess via rational approximation for tail
    t = math.sqrt(-2.0 * math.log(p))
    # Abramowitz & Stegun 26.2.23 seed
    c0, c1, c2 = 2.515517, 0.802853, 0.010328
    d1, d2, d3 = 1.432788, 0.189269, 0.001308
    z = t - (c0 + c1 * t + c2 * t * t) / (1.0 + d1 * t + d2 * t * t + d3 * t * t * t)
    # 4 Newton-Raphson iterations on erfc(z/sqrt(2))/2 = p
    inv_sqrt2 = 1.0 / math.sqrt(2.0)
    inv_sqrt2pi = 1.0 / math.sqrt(2.0 * math.pi)
    for _ in range(6):
        q_val = 0.5 * math.erfc(z * inv_sqrt2)
        pdf = inv_sqrt2pi * math.exp(-0.5 * z * z)
        if pdf == 0.0:
            break
        z = z + (q_val - p) / pdf
    return z


def biawgn_capacity_dispersion(snr_db: float) -> Tuple[float, float]:
    """
    Exact binary-input AWGN capacity C(gamma) [bits/use] and dispersion V(gamma) [bits^2/use]
    via 80-point Gauss-Hermite quadrature.
    Model: Y = +/- sqrt(gamma) + Z, Z ~ N(0, 1), gamma = 10^(snr_db / 10).
    Information density i(X; Y) = 1 - log2(1 + exp(-2*gamma - 2*sqrt(gamma)*Z)).
    """
    gamma = 10.0 ** (snr_db / 10.0)
    arg = -2.0 * gamma - 2.0 * math.sqrt(gamma) * _Z_NODES
    # Numerically stable log2(1 + exp(arg))
    log2_term = np.where(arg > 30.0, arg / math.log(2.0), np.log1p(np.exp(np.clip(arg, -700.0, 30.0))) / math.log(2.0))
    info_density = 1.0 - log2_term
    cap = float(np.sum(_Z_WEIGHTS * info_density))
    var = float(np.sum(_Z_WEIGHTS * (info_density - cap) ** 2))
    return cap, var


def ppv_rate_at_snr(snr_db: float, blocklen_n: int, p_block_err: float) -> float:
    """Polyanskiy-Poor-Verdu (2010) normal approximation for BI-AWGN rate R*(N, eps, SNR)."""
    cap, var = biawgn_capacity_dispersion(snr_db)
    q_inv = norm_isf(p_block_err)
    third_order = 0.5 * math.log2(blocklen_n) / blocklen_n
    return max(0.05, min(0.9999, cap - math.sqrt(var / blocklen_n) * q_inv + third_order))


def solve_snr_for_ppv_rate(target_rate: float, blocklen_n: int, p_block_err: float) -> float:
    """Binary search for exact BI-AWGN SNR (dB) achieving PPV rate = target_rate."""
    lo, hi = -2.0, 18.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if ppv_rate_at_snr(mid, blocklen_n, p_block_err) < target_rate:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


# ============================================================================
# 3. Three Physical Density & Supply Levers (Conservative / Nominal / Aggressive)
# ============================================================================

REGIMES: Dict[str, Dict[str, Any]] = {
    "conservative": {
        "label": "Conservative (high ATI/jitter penalty alpha=1.80, tight 4 KiB sector TMR variance)",
        "baseline_ldpc_rate": 0.890,
        "bch_error_floor_oh_at_1e15": 0.0080,  # 0.80% outer BCH/RS error-floor cleanup overhead at 10^-15
        "ldpc_floor_snr_penalty_db": 0.20,     # extra 4 KiB LDPC trapping-set guardband at 10^-15 vs waterfall
        "sigma_snr_media_tmr_db": 0.08,        # conservative 4 KiB sector-averaged TMR + ATI tail std (dB)
        "alpha_cmr": 1.80,                     # severe ATI + thermal transition jitter penalty on AD
        "alpha_smr_tdmr": 1.65,                # SMR/TDMR slightly better track-squeeze scaling
        "fab_sigma_surface_db": 0.65,          # platter/head surface manufacturing SNR spread (dB)
        "fab_base_surface_z": 2.30,            # baseline per-surface full-capacity pass rate = 98.93% (20-head full bin = 80.6%)
        "fab_depop_salvage_weight": 0.50,      # fraction of rescued surface yield turning into net extra EB (vs lower bin)
    },
    "nominal": {
        "label": "Nominal (calibrated FePt HAMR CMR/SMR channel alpha=1.35 + sector TMR/ATI margin)",
        "baseline_ldpc_rate": 0.890,
        "bch_error_floor_oh_at_1e15": 0.0120,  # 1.20% outer cleanup + CRC/trapping-set overhead at 10^-15
        "ldpc_floor_snr_penalty_db": 0.35,     # realistic 4 KiB LDPC waterfall-to-floor SNR guardband
        "sigma_snr_media_tmr_db": 0.16,        # realistic sector-level off-track TMR + ATI/thermal-decay tail std (dB)
        "alpha_cmr": 1.35,                     # calibrated HAMR granular + jitter/ATI exponent
        "alpha_smr_tdmr": 1.20,                # SMR/TDMR 2D detector reduces ATI penalty
        "fab_sigma_surface_db": 0.60,
        "fab_base_surface_z": 2.15,            # baseline per-surface pass = 98.42% (20-head full bin = 72.7%)
        "fab_depop_salvage_weight": 0.65,
    },
    "aggressive": {
        "label": "Aggressive (near-granular FePt scaling alpha=1.05, TDMR 2D read channel)",
        "baseline_ldpc_rate": 0.880,
        "bch_error_floor_oh_at_1e15": 0.0160,  # 1.60% outer floor overhead
        "ldpc_floor_snr_penalty_db": 0.50,     # upper-bound LDPC floor + retry margin
        "sigma_snr_media_tmr_db": 0.24,        # SMR/TDMR tight-pitch ATI + 10-yr thermal decay tail spread (dB)
        "alpha_cmr": 1.05,                     # near-ideal granular SNR ~ 10 log10(N_grains)
        "alpha_smr_tdmr": 1.00,                # ideal granular scaling under TDMR ATI cancellation
        "fab_sigma_surface_db": 0.55,
        "fab_base_surface_z": 2.00,            # baseline per-surface pass = 97.72% (20-head full bin = 63.1%)
        "fab_depop_salvage_weight": 0.75,
    },
}


def norm_cdf(x: float) -> float:
    return 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))


def evaluate_physical_levers(uber_target: float, regime_name: str) -> Dict[str, Any]:
    """
    Compute all three physical density and supply levers for a given target UBER
    relative to the 10^-15 enterprise HDD baseline.
    """
    cfg = REGIMES[regime_name]
    uber_base = 1e-15
    p_sec_base = SECTOR_BITS * uber_base   # 3.2768e-11
    p_sec_new = SECTOR_BITS * uber_target

    z_base = norm_isf(p_sec_base)  # 6.5305
    z_new = norm_isf(p_sec_new)
    delta_z = max(0.0, z_base - z_new)

    r0 = cfg["baseline_ldpc_rate"]
    n_block_base = int(round(SECTOR_BITS / r0))

    # Exact BI-AWGN PPV SNR required at baseline UBER = 10^-15 for rate r0
    snr_ppv_base = solve_snr_for_ppv_rate(r0, n_block_base, p_sec_base)

    # --- LEVER 1: Inner 4 KiB LDPC code-rate recovery at FIXED physical BPI/TPI & SNR ---
    r_ppv_new = ppv_rate_at_snr(snr_ppv_base, n_block_base, p_sec_new)
    # Fractional reduction of outer BCH/RS error-floor overhead as UBER moves into waterfall region
    # At 10^-15 -> factor 0; by 10^-10 -> 75% removed; by 10^-9 -> 90% removed; by 10^-8 -> 100% removed
    log_relax = max(0.0, math.log10(uber_target / uber_base))  # 0 at 10^-15, 5 at 10^-10, 6 at 10^-9
    floor_relax_frac = min(1.0, max(0.0, (log_relax - 1.5) / 4.5))
    bch_saved = cfg["bch_error_floor_oh_at_1e15"] * floor_relax_frac
    r_inner_new = min(0.965, r_ppv_new + bch_saved)
    lever1_rate_ratio = r_inner_new / r0

    # --- LEVER 2: Freed SNR margin -> Physical BPI x TPI areal density squeeze ---
    # (a) Pure PPV finite-blocklength SNR margin at fixed rate r0
    snr_ppv_new_at_r0 = solve_snr_for_ppv_rate(r0, n_block_base, p_sec_new)
    delta_snr_ppv = max(0.0, snr_ppv_base - snr_ppv_new_at_r0)
    # (b) LDPC trapping-set error-floor guardband freed when leaving 10^-15 floor
    delta_snr_floor = cfg["ldpc_floor_snr_penalty_db"] * floor_relax_frac
    # (c) Media / TMR / ATI statistical tail guardband freed: (z_base - z_new) * sigma_SNR
    delta_snr_tail = delta_z * cfg["sigma_snr_media_tmr_db"]

    # NOTE: To avoid ANY double counting between Lever 1 and Lever 2:
    # - In the "Pure Lever 1" mode, physical BPI/TPI is untouched (delta_SNR_used_for_AD = 0),
    #   and all freed PPV + BCH margin goes into higher inner code rate R_inner_new.
    # - In the "Combined Lever 1 + 2" mode, we keep inner rate gains strictly to the
    #   BCH error-floor overhead removal (bch_saved), while applying delta_snr_ppv + delta_snr_floor + delta_snr_tail
    #   to physical BPI x TPI squeeze (zero double-counting of PPV dispersion!).
    delta_snr_total_db = delta_snr_ppv + delta_snr_floor + delta_snr_tail
    r_inner_combined = min(0.960, r0 + bch_saved)
    r_inner_combined_ratio = r_inner_combined / r0

    raw_ad_gain_cmr = 10.0 ** (delta_snr_total_db / (10.0 * cfg["alpha_cmr"]))
    raw_ad_gain_smr = 10.0 ** (delta_snr_total_db / (10.0 * cfg["alpha_smr_tdmr"]))

    # --- LEVER 3: Manufacturing 20-surface HAMR yield & binning salvage ---
    # Suppose each drive holds 10 platters = 20 recording surfaces.
    # Under a strict 10^-15 spec, surfaces failing SNR bar by 0.2-0.8 dB are depopulated or scrapped.
    # Relaxing qualification SNR by delta_snr_qual = 0.50 * delta_snr_total_db (conservative half-share
    # if the other half goes to density, OR full salvage when holding capacity constant!):
    # We report BOTH:
    #   (a) Capacity-held pure yield salvage (using full delta_snr_total_db for binning rescue)
    #   (b) Co-optimized fab supply salvage (reserving 25% of freed SNR for fab yield rescue, 75% for BPI/TPI)
    z_fab_base = cfg["fab_base_surface_z"]
    p_surf_base = norm_cdf(z_fab_base)
    p_drive20_base = p_surf_base ** 20

    # Pure binning/yield rescue (at fixed baseline capacity):
    z_fab_pure = z_fab_base + (delta_snr_total_db / cfg["fab_sigma_surface_db"])
    p_surf_pure = norm_cdf(z_fab_pure)
    p_drive20_pure = p_surf_pure ** 20
    # Expected good surfaces per 20-head build (depop-capable) and full-capacity drive yield gain:
    full_bin_yield_lift_pure = (p_drive20_pure / p_drive20_base) - 1.0
    # Effective fab EB multiplier from rescuing depopulated/scrapped surfaces:
    # A drive that would have been binned down from 30TB to 24TB (-20%) or scrapped recovers weighted EB:
    eb_yield_salvage_pure = ((p_drive20_pure - p_drive20_base) / p_drive20_base) * 0.25 * cfg["fab_depop_salvage_weight"] + (
        (p_surf_pure - p_surf_base) / p_surf_base
    )

    # Co-optimized split: 80% of freed SNR to areal density, 20% kept as manufacturing yield cushion
    delta_snr_ad_split = 0.80 * delta_snr_total_db
    delta_snr_fab_split = 0.20 * delta_snr_total_db
    raw_ad_gain_cmr_split = 10.0 ** (delta_snr_ad_split / (10.0 * cfg["alpha_cmr"]))
    z_fab_split = z_fab_base + (delta_snr_fab_split / cfg["fab_sigma_surface_db"])
    p_surf_split = norm_cdf(z_fab_split)
    p_drive20_split = p_surf_split ** 20
    eb_yield_salvage_split = ((p_drive20_split - p_drive20_base) / p_drive20_base) * 0.25 * cfg["fab_depop_salvage_weight"] + (
        (p_surf_split - p_surf_base) / p_surf_base
    )

    return {
        "uber": uber_target,
        "p_sec": p_sec_new,
        "z_tail": round(z_new, 4),
        "delta_z_from_1e15": round(delta_z, 4),
        "snr_ppv_base_db": round(snr_ppv_base, 4),
        "delta_snr_ppv_db": round(delta_snr_ppv, 4),
        "delta_snr_ldpc_floor_db": round(delta_snr_floor, 4),
        "delta_snr_media_tmr_db": round(delta_snr_tail, 4),
        "delta_snr_total_db": round(delta_snr_total_db, 4),
        "lever1_only_r_inner_new": round(r_inner_new, 5),
        "lever1_only_gain_pct": round((lever1_rate_ratio - 1.0) * 100.0, 3),
        "lever1_2_r_inner_ratio": round(r_inner_combined_ratio, 5),
        "lever2_raw_ad_gain_cmr": round(raw_ad_gain_cmr, 5),
        "lever2_raw_ad_gain_smr_tdmr": round(raw_ad_gain_smr, 5),
        "lever1_2_gross_drive_gain_cmr_pct": round((raw_ad_gain_cmr * r_inner_combined_ratio - 1.0) * 100.0, 3),
        "lever1_2_gross_drive_gain_smr_pct": round((raw_ad_gain_smr * r_inner_combined_ratio - 1.0) * 100.0, 3),
        "lever3_pure_yield": {
            "base_surface_pass_pct": round(p_surf_base * 100.0, 3),
            "new_surface_pass_pct": round(p_surf_pure * 100.0, 3),
            "base_20head_full_bin_pct": round(p_drive20_base * 100.0, 2),
            "new_20head_full_bin_pct": round(p_drive20_pure * 100.0, 2),
            "full_bin_yield_lift_pct": round(full_bin_yield_lift_pure * 100.0, 2),
            "effective_fab_eb_salvage_pct": round(eb_yield_salvage_pure * 100.0, 2),
        },
        "co_optimized_80ad_20yield": {
            "ad_gain_cmr_factor": round(raw_ad_gain_cmr_split, 5),
            "new_20head_full_bin_pct": round(p_drive20_split * 100.0, 2),
            "fab_eb_yield_salvage_pct": round(eb_yield_salvage_split * 100.0, 2),
            "combined_fab_gross_eb_gain_pct": round(
                (raw_ad_gain_cmr_split * r_inner_combined_ratio * (1.0 + eb_yield_salvage_split) - 1.0) * 100.0,
                2,
            ),
        },
    }


# ============================================================================
# 4. Certified 50-Digit Mixed-Fault Durability Engine (RS vs GF(256) PMDS)
# ============================================================================

def cascade_drive_state_prob_iv(
    n: int,
    d: int,
    lam_drive: Interval,
    tremor_irr: Interval,
    rebuild_hours: Interval,
) -> Interval:
    """
    Certified conservative cascade-renewal upper/lower interval for the annual probability
    that an n-drive stripe hits AT LEAST d concurrent drive failures within a rebuild window,
    incorporating TREMOR post-failure excitation (for failures 2..d) and serialized rebuild queueing
    (consistent with Preprint 008 certified_nines_bound.py).
    """
    assert d >= 1
    p_first = iv_one_minus_exp_neg(iv_mul_nonneg(iv_const(n), lam_drive))
    if d == 1:
        return p_first
    # Subsequent failures (j = 1 .. d-1) occur during rebuild window T_r / 8766 under excited rate
    w_yr = iv_div_pos(rebuild_hours, iv_const(HOURS_PER_YEAR))
    lam_exc = iv_mul_nonneg(lam_drive, tremor_irr)
    prod = p_first
    for j in range(1, d):
        rem_rate = iv_mul_nonneg(iv_const(n - j), lam_exc)
        p_next = iv_one_minus_exp_neg(iv_mul_nonneg(rem_rate, w_yr))
        prod = iv_mul_nonneg(prod, p_next)
    return iv_clamp_prob(prod)


def build_normal_darboux_grid(n_cells: int = 800, z_max: Decimal = Decimal("10")) -> Tuple[List[Tuple[Decimal, Decimal, Interval]], Interval]:
    """
    Exact Darboux upper/lower normal quadrature cells on [-z_max, +z_max] with analytic Mills tail bound.
    Uses exact telescoping partition nodes x_0 = -z_max < ... < x_{n_cells//2} = 0 < ... < x_{n_cells} = +z_max
    and strictly directed-rounding cell widths and pdf bounds inside high-precision localcontext.
    """
    assert n_cells % 2 == 0
    with localcontext() as ctx:
        ctx.prec = PREC + 20
        pi_lo = Decimal("3.141592653589793238462643383279502884197169399375105820974944")
        pi_hi = Decimal("3.141592653589793238462643383279502884197169399375105820974945")
        ctx.rounding = ROUND_FLOOR
        inv_sqrt2pi_lo = Decimal(1) / (Decimal(2) * pi_hi).sqrt()
        ctx.rounding = ROUND_CEILING
        inv_sqrt2pi_hi = Decimal(1) / (Decimal(2) * pi_lo).sqrt()

        # Build exact telescoping partition nodes with exact -z_max, 0, +z_max
        half = n_cells // 2
        nodes: List[Decimal] = []
        for i in range(n_cells + 1):
            if i == 0:
                nodes.append(z_max.copy_negate())
            elif i == half:
                nodes.append(Decimal(0))
            elif i == n_cells:
                nodes.append(z_max)
            else:
                ctx.prec = PREC
                nodes.append(z_max.copy_negate() + (Decimal(2) * z_max * Decimal(i)) / Decimal(n_cells))

        cells: List[Tuple[Decimal, Decimal, Interval]] = []
        for i in range(n_cells):
            x0 = nodes[i]
            x1 = nodes[i + 1]
            ctx.prec = PREC + 20
            ctx.rounding = ROUND_FLOOR
            dx_lo = x1 - x0
            ctx.rounding = ROUND_CEILING
            dx_hi = x1 - x0
            # Normal pdf phi(x) is unimodal with max at 0; monotonic on each side of 0
            if x1 <= 0:
                e_lo_raw = ((x0 * x0) / Decimal(2)).copy_negate().exp()
                e_hi_raw = ((x1 * x1) / Decimal(2)).copy_negate().exp()
            else:
                e_lo_raw = ((x1 * x1) / Decimal(2)).copy_negate().exp()
                e_hi_raw = ((x0 * x0) / Decimal(2)).copy_negate().exp()
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            w_lo = inv_sqrt2pi_lo * e_lo_raw * dx_lo * (Decimal(1) - EPS_SAFETY)
            ctx.rounding = ROUND_CEILING
            w_hi = inv_sqrt2pi_hi * e_hi_raw * dx_hi * (Decimal(1) + EPS_SAFETY)
            cells.append((x0, x1, Interval(max(Decimal(0), w_lo), w_hi)))

        # Analytic Mills-ratio upper bound for P(|Z| > z_max) <= 2 * phi(z_max) / z_max
        ctx.prec = PREC + 20
        e_tail_raw = ((z_max * z_max) / Decimal(2)).copy_negate().exp()
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        tail_hi = (Decimal(2) * inv_sqrt2pi_hi * e_tail_raw / z_max) * (Decimal(1) + EPS_SAFETY)
    return cells, Interval(Decimal(0), tail_hi)


def certified_mixed_fault_durability(
    code_kind: str,  # "rs_chunk_1mib", "rs_sector_4k", "rs_sector_4k_1mib_eq", "pmds_gf256"
    n: int,
    r: int,
    m_rows: int,
    h_global: int,
    uber: float,
    base_afr: float,
    estiba_sigma: float,
    tremor_irr: float,
    rebuild_hours: float,
    scrub_days: float,
    correlated: bool,
    darboux_cells: List[Tuple[Decimal, Decimal, Interval]],
    tail_cert: Interval,
    same_track_burst_frac: float = 0.0,
    n_pmds_groups_override: int | None = None,
) -> Dict[str, Any]:
    """
    Compute 50-digit certified ADLP & Nines under combined:
      - Whole-drive failures (Backblaze AFR, optional ESTIBA batch frailty + TREMOR excitation)
      - Relaxed-UBER latent sector errors (p_sec = 32768 * UBER)
      - Background scrub sweeps (365.25 / scrub_days sweeps/yr)
      - Optional same-track >=3-row multi-sector burst mixture (same_track_burst_frac)

    Payload granularity mapping:
      - "rs_chunk_1mib": 1 MiB shard per drive (256 sectors/shard -> k MiB stripe payload)
      - "rs_sector_4k": 256 rows of 4 KiB sectors (= k MiB stripe payload, e.g., 10 MiB for RS[14,10])
      - "rs_sector_4k_1mib_eq": ceil(256 / k) rows of 4 KiB sectors (= 1 MiB logical object:
          26 rows for RS[14,10], 16 rows for RS[20,16]) for equal-payload 1 MiB comparison
      - "pmds_gf256": n_groups PMDS stripe-groups (default 256 // m_rows = 16 groups ~= 9.875 MiB
          for 16x14; override with 2 groups for 1 MiB logical payload)
    """
    p_sec = iv_mul_nonneg(iv_const(SECTOR_BITS), iv_const(str(uber)))
    p_chunk_1mib = iv_one_minus_pow_one_minus_p(p_sec, CHUNK_1MIB_SECTORS)
    n_groups = n_pmds_groups_override if n_pmds_groups_override is not None else max(1, CHUNK_1MIB_SECTORS // m_rows)
    rows_for_1mib = math.ceil(CHUNK_1MIB_SECTORS / (n - r))
    scrubs_per_yr = iv_div_pos(iv_const("365.25"), iv_const(str(scrub_days)))
    p_burst_drv = (
        iv_one_minus_pow_one_minus_p(iv_mul_nonneg(iv_const(str(same_track_burst_frac)), p_sec), m_rows)
        if same_track_burst_frac > 0.0
        else iv_const(0)
    )

    # Precompute conditional mixed-fault loss probability P_loss(d) for d = 0 .. r
    cond_loss_1mib: Dict[int, Interval] = {}
    for d in range(r + 1):
        n_surv = n - d
        spare_local = r - d
        if code_kind == "rs_chunk_1mib":
            # Entire 1 MiB shard fails if ANY of its 256 sectors fails
            cond_loss_1mib[d] = binom_tail_iv(n_surv, spare_local + 1, p_chunk_1mib)
        elif code_kind == "rs_sector_4k":
            # 256-row (k MiB stripe, e.g. 10 MiB for RS[14,10]) 4 KiB sector-granular RS
            p_row = binom_tail_iv(n_surv, spare_local + 1, p_sec)
            cond_loss_1mib[d] = iv_one_minus_pow_one_minus_p(p_row, CHUNK_1MIB_SECTORS)
        elif code_kind == "rs_sector_4k_1mib_eq":
            # Equal-payload 1 MiB logical object (ceil(256/k) rows: 26 rows for RS[14,10], 16 for RS[20,16])
            p_row = binom_tail_iv(n_surv, spare_local + 1, p_sec)
            cond_loss_1mib[d] = iv_one_minus_pow_one_minus_p(p_row, rows_for_1mib)
        elif code_kind == "pmds_gf256":
            # Byte-field GF(256) PMDS (m_rows, n, r, h_global) across n_groups stripe-groups
            p_grp = pmds_group_loss_iv(m_rows, n_surv, spare_local, h_global, p_sec)
            if same_track_burst_frac > 0.0:
                # Certified upper bound if m_rows sit consecutively on the SAME track and fraction
                # same_track_burst_frac of sector error events are >=3-row bursts:
                # spare_local + 1 surviving drives hitting a burst in the group exceed h=2.
                p_grp_burst = binom_tail_iv(n_surv, spare_local + 1, p_burst_drv)
                p_grp = iv_clamp_prob(iv_add(p_grp, p_grp_burst))
            cond_loss_1mib[d] = iv_one_minus_pow_one_minus_p(p_grp, n_groups)
        else:
            raise ValueError(f"Unknown code_kind: {code_kind}")

    # Whole-drive failure rate lambda_0 = -ln(1 - AFR) strictly inside high-precision directed context
    afr_iv = iv_const(str(base_afr))
    lam0 = iv_neg_ln_one_minus(afr_iv)
    t_reb = iv_const(str(rebuild_hours))
    irr_iv = iv_const(str(tremor_irr)) if correlated else iv_const(1)

    def eval_given_lam(lam: Interval) -> Tuple[Interval, Interval, Interval]:
        """Return (adlp_total, adlp_drive_only, adlp_uber_mixed)."""
        # Pure drive loss: >= r+1 drives fail
        p_drive_only = cascade_drive_state_prob_iv(n, r + 1, lam, irr_iv, t_reb)
        # Scrub-cycle risk at d = 0 (no drive failed)
        p_d0 = iv_clamp_prob(iv_mul_nonneg(scrubs_per_yr, cond_loss_1mib[0]))
        # Mixed fault risk for d = 1 .. r drives failed + UBER bad sectors during rebuild
        p_mixed = p_d0
        for d in range(1, r + 1):
            p_d = cascade_drive_state_prob_iv(n, d, lam, irr_iv, t_reb)
            p_mixed = iv_add(p_mixed, iv_mul_nonneg(p_d, cond_loss_1mib[d]))
        p_mixed = iv_clamp_prob(p_mixed)
        p_tot = iv_clamp_prob(iv_add(p_drive_only, p_mixed))
        return p_tot, p_drive_only, p_mixed

    if not correlated:
        adlp_tot, adlp_drv, adlp_mix = eval_given_lam(lam0)
    else:
        # Integrate over ESTIBA lognormal batch frailty: lam(Z) = lam0 * exp(sigma * Z - 0.5 * sigma^2)
        sig = Decimal(str(estiba_sigma))
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            half_sig2_lo = (sig * sig) / Decimal(2)
            ctx.rounding = ROUND_CEILING
            half_sig2_hi = (sig * sig) / Decimal(2)
        adlp_tot = iv_const(0)
        adlp_drv = iv_const(0)
        adlp_mix = iv_const(0)
        for x0, x1, w in darboux_cells:
            # Monotonic increasing in Z: evaluate lower at x0, upper at x1, strictly inside PREC directed context
            with localcontext() as ctx:
                ctx.prec = PREC
                ctx.rounding = ROUND_FLOOR
                arg_lo = sig * x0 - half_sig2_hi
                ctx.rounding = ROUND_CEILING
                arg_hi = sig * x1 - half_sig2_lo
            f_lo = iv_exp(Interval(arg_lo, arg_lo))
            f_hi = iv_exp(Interval(arg_hi, arg_hi))
            lam_cell_lo = iv_mul_nonneg(lam0, f_lo)
            lam_cell_hi = iv_mul_nonneg(lam0, f_hi)
            tot_lo, drv_lo, mix_lo = eval_given_lam(lam_cell_lo)
            tot_hi, drv_hi, mix_hi = eval_given_lam(lam_cell_hi)
            adlp_tot = iv_add(adlp_tot, iv_mul_nonneg(w, Interval(tot_lo.lo, tot_hi.hi)))
            adlp_drv = iv_add(adlp_drv, iv_mul_nonneg(w, Interval(drv_lo.lo, drv_hi.hi)))
            adlp_mix = iv_add(adlp_mix, iv_mul_nonneg(w, Interval(mix_lo.lo, mix_hi.hi)))
        # Add analytic Mills truncation tail certificate (probability <= 1 on |Z| > 10)
        adlp_tot = iv_clamp_prob(iv_add(adlp_tot, tail_cert))
        adlp_drv = iv_clamp_prob(iv_add(adlp_drv, tail_cert))
        adlp_mix = iv_clamp_prob(iv_add(adlp_mix, tail_cert))

    nines_lo, nines_hi = iv_nines_bounds(adlp_tot)
    nines_drv_lo, _ = iv_nines_bounds(adlp_drv)
    nines_mix_lo, _ = iv_nines_bounds(adlp_mix)

    return {
        "adlp_total_lo": f"{adlp_tot.lo:.6e}",
        "adlp_total_hi": f"{adlp_tot.hi:.6e}",
        "nines_certified_lower": nines_lo,
        "nines_upper": nines_hi,
        "drive_only_nines_lower": nines_drv_lo,
        "uber_mixed_nines_lower": nines_mix_lo,
        "uber_dominates_loss": bool(adlp_mix.hi > adlp_drv.hi),
    }


def certified_multisite_mr_grid_uber(
    m_sites: int,
    n_cols: int,
    a_col: int,
    b_row: int,
    h_global: int,
    uber: float,
    base_afr: float,
    rebuild_hours: float,
    site_outage_rate_yr: float,
    site_outage_hours: float,
) -> Dict[str, Any]:
    """
    Evaluate multi-site byte-field GF(256)[0x11b] MR-Grid topologies from Preprint 001b
    (T_{3x12}(1,1,1), T_{3x12}(1,1,2), T_{4x16}(2,1,1)) under relaxed-UBER drives
    assuming Forge batch/pod-diverse placement and 72h site outage exposure.

    Key insight: During a full site outage (a_col sites down), every surviving site row
    still retains b_row = 1 local parity plus h_global global MR parities across the
    surviving (m_sites - a_col) sites! Even if a full site is down AND 1 drive in a
    surviving site fails (consuming that row's local parity), h_global global parities
    still absorb up to h_global scattered bad sectors across the grid!
    """
    p_sec = iv_mul_nonneg(iv_const(SECTOR_BITS), iv_const(str(uber)))
    # During a single-site outage (for a_col=1) or two-site outage (for a_col=2),
    # remaining sites = m_sites - a_col, each row has b_row = 1 local parity.
    # For a single 1 MiB object (256 grid stripes):
    # Path 1: a_col sites out + drive failures + UBER bad sectors exceeding (b_row per row + h_global)
    lam = iv_neg_ln_one_minus(iv_const(str(base_afr)))
    w_site = iv_div_pos(iv_const(str(site_outage_hours)), iv_const(HOURS_PER_YEAR))
    p_site_out = iv_const(str(site_outage_rate_yr))
    # For a_col=2, probability of 2 simultaneous site outages in a 72h window:
    if a_col == 1:
        p_outage_event = iv_mul_nonneg(iv_const(m_sites), p_site_out)
    else:
        # m_sites * p_site_out * (m_sites - 1) * p_site_out * w_site
        p_outage_event = iv_mul_nonneg(
            iv_mul_nonneg(iv_const(m_sites), p_site_out),
            iv_mul_nonneg(iv_mul_nonneg(iv_const(m_sites - 1), p_site_out), w_site),
        )

    rem_sites = m_sites - a_col
    # Under a_col site outage, probability of d_drv drive failures in remaining sites during 72h window
    total_rem_drives = rem_sites * n_cols
    p_drv_window = iv_one_minus_exp_neg(iv_mul_nonneg(lam, w_site))

    # Pure drive loss during site outage: >= (rem_sites * b_row + h_global + 1) drives fail?
    # Conservative bound: >= (b_row + h_global + 1) drives fail in remaining sites (worst case all in 1 site!)
    d_max_surv = b_row + h_global
    p_loss_outage = iv_const(0)
    for d in range(0, d_max_surv + 1):
        p_d_drv = binom_pmf_iv(total_rem_drives, d, p_drv_window)
        # Worst-case: all d drive failures land in one row -> consume local parity first, then global
        spare_h = max(0, h_global - max(0, d - b_row))
        # Row with drive failures has spare_local = max(0, b_row - d); other rows have b_row
        # Conservative upper bound: treat all rem_sites rows as sharing spare_h with spare_local = max(0, b_row - d)
        p_grid_stripe = pmds_group_loss_iv(rem_sites, n_cols - min(d, n_cols - 1), max(0, b_row - d), spare_h, p_sec)
        p_obj = iv_one_minus_pow_one_minus_p(p_grid_stripe, CHUNK_1MIB_SECTORS)
        p_loss_outage = iv_add(p_loss_outage, iv_mul_nonneg(p_d_drv, p_obj))
    # Plus pure drive loss > d_max_surv during site outage
    p_loss_outage = iv_add(p_loss_outage, binom_tail_iv(total_rem_drives, d_max_surv + 1, p_drv_window))
    adlp_outage = iv_mul_nonneg(p_outage_event, iv_clamp_prob(p_loss_outage))

    # Path 2: All sites up (d = 0 site outages), scrub-cycle UBER loss across 26.1 scrubs/yr
    # With all sites up, an MR-grid tolerates at least (a_col + b_row + h_global) arbitrary cell erasures
    # in any minimal circuit (worst case 4 cells for T_{3x12}(1,1,1), 5 for T_{3x12}(1,1,2), 6 for T_{4x16}(2,1,1))
    min_circuit_fail = a_col + b_row + h_global + 1
    p_stripe_all_up = binom_tail_iv(m_sites * n_cols, min_circuit_fail, p_sec)
    p_obj_all_up = iv_one_minus_pow_one_minus_p(p_stripe_all_up, CHUNK_1MIB_SECTORS)
    adlp_scrub = iv_mul_nonneg(iv_const("26.1"), p_obj_all_up)

    adlp_tot = iv_clamp_prob(iv_add(adlp_outage, adlp_scrub))
    n_lo, n_hi = iv_nines_bounds(adlp_tot)
    k_data = (m_sites - a_col) * (n_cols - b_row) - h_global
    code_rate = k_data / (m_sites * n_cols)
    return {
        "topology": f"T_{{{m_sites}x{n_cols}}}({a_col},{b_row},{h_global})",
        "k": k_data,
        "n_total": m_sites * n_cols,
        "code_rate": round(code_rate, 5),
        "uber": uber,
        "adlp_hi": f"{adlp_tot.hi:.6e}",
        "nines_certified_lower": n_lo,
        "nines_upper": n_hi,
    }


# ============================================================================
# 5. Foreground Read Tail Latency & Fast-Fail TLER Elimination Model
# ============================================================================

def evaluate_tail_latency(uber: float, k_stripe: int = 10) -> Dict[str, Any]:
    """
    Analytical + discrete mixture latency model comparing:
      - Legacy 10^-15 HDD with 7,000 ms TLER/ERC deep-retry stalls (Hao et al. FAST '16 / Brewer '16)
      - Cloud-Format HAMR with 10 ms fast-fail + parallel GF(256) PMDS sector reconstruction

    Base 7200 RPM enterprise HDD random 4 KiB read:
      mean = 8.5 ms, p99 = 18.0 ms, p99.9 = 35.0 ms (without deep retry).
    Legacy deep-retry tail (empirically 0.05% of reads stall 100-7000 ms; 0.01% stall >500 ms;
      0.002% hit multi-second 2000-7000 ms ERC/TLER timeout).
    Cloud-Format fast-fail (max_retry_ms = 10 ms -> 1 extra revolution):
      When fast-fail triggers (probability p_trigger = p_sec + p_marginal_fastfail):
      Host reads k_stripe peer 4 KiB sectors in parallel (~18 ms p99) + <0.05 ms GF(256) NEON/GFNI decode
      -> total reconstructed read = 10 ms + 18 ms = 28 ms (worst-case p99.99 <= 42 ms)!
    """
    p_sec = SECTOR_BITS * uber
    p_1mib_any_bad = 1.0 - (1.0 - p_sec) ** CHUNK_1MIB_SECTORS

    # Mean reconstruction time on a sector miss: 10 ms drive fast-fail + 15 ms parallel peer read + 0.02 ms GF(256)
    t_reconstruct_ms = 25.02
    mean_overhead_4k_us = p_sec * t_reconstruct_ms * 1000.0
    # For a 1 MiB read (256 sectors), expected number of bad sectors is 256 * p_sec;
    # reconstructions run in parallel with remaining transfer, adding ~t_reconstruct_ms whenever >=1 bad sector hits
    mean_overhead_1mib_us = p_1mib_any_bad * t_reconstruct_ms * 1000.0

    # Cluster background/foreground read amplification purely from reconstructing bad 4 KiB sectors:
    # Each bad 4 KiB sector reads k_stripe peer 4 KiB sectors -> extra bytes ratio = k_stripe * p_sec
    cluster_read_amp_pct = k_stripe * p_sec * 100.0

    # Quantile impact check:
    # A mixture component of weight q at ~28-38 ms shifts quantile (1 - alpha) ONLY if q >= alpha/2
    def quantile_4k(alpha: float) -> Tuple[float, float]:
        # Legacy: base + deep-retry stalls (p99=18, p99.9=85, p99.99=1800 ms)
        legacy_map = {1e-2: 18.0, 1e-3: 85.0, 1e-4: 1800.0}
        base_clean = {1e-2: 18.0, 1e-3: 32.0, 1e-4: 40.0}
        leg = legacy_map[alpha]
        # Cloud-format caps drive retries at 10 ms; total p_fail = p_sec + 5e-4 (marginal sectors capped at 10ms)
        # Reconstructed latency distribution: ~25 ms median, ~38 ms p99
        if p_sec < 0.1 * alpha:
            cf = base_clean[alpha]
        elif p_sec < alpha:
            cf = max(base_clean[alpha], 32.0)
        else:
            cf = 38.0
        return leg, cf

    leg_99, cf_99 = quantile_4k(1e-2)
    leg_999, cf_999 = quantile_4k(1e-3)
    leg_9999, cf_9999 = quantile_4k(1e-4)

    return {
        "uber": uber,
        "p_4k_sector_miss": p_sec,
        "p_1mib_object_miss": p_1mib_any_bad,
        "mean_4k_overhead_us": round(mean_overhead_4k_us, 4),
        "mean_1mib_overhead_us": round(mean_overhead_1mib_us, 3),
        "cluster_read_amp_pct": round(cluster_read_amp_pct, 6),
        "4k_read_touches_p99_9": bool(p_sec >= 1e-3),
        "4k_read_touches_p99_99": bool(p_sec >= 1e-4),
        "1mib_read_touches_p99_9": bool(p_1mib_any_bad >= 1e-3),
        "4k_latency_ms_legacy_vs_cloud_fastfail": {
            "p99_legacy_ms": leg_99,
            "p99_cloud_fastfail_ms": cf_99,
            "p99_9_legacy_ms": leg_999,
            "p99_9_cloud_fastfail_ms": cf_999,
            "p99_99_legacy_tler_ms": leg_9999,
            "p99_99_cloud_fastfail_ms": cf_9999,
        },
    }


# ============================================================================
# 6. Main Sweep & Receipt Assembly
# ============================================================================

def main() -> None:
    t0 = time.perf_counter()

    # Load repo receipts for 100% constant consistency
    moon39 = json.loads(MOON39_RECEIPT.read_text())
    codec = json.loads(CODEC_RECEIPT.read_text())
    bb = moon39["empirical_backblaze_inputs"]

    base_afr = bb["empirical_fleet_afr_pct"] / 100.0  # 0.014351
    estiba_sigma = bb["estiba_lognormal_sigma_hat"]   # 0.507
    tremor_irr = bb["tremor_mh_irr_lag_1_7d"]         # 3.5882
    base_rebuild_hr = bb["base_rebuild_hours"]        # 24.0
    rebuild_hr_30tb = round((30.0 * 1e6) / (275.0 * 3600.0), 2)  # 30.30 h (consistent with moon31)
    rebuild_hr_40tb = round((40.0 * 1e6) / (280.0 * 3600.0), 2)  # 39.68 h (consistent with moon31)

    darboux_cells, tail_cert = build_normal_darboux_grid(n_cells=600, z_max=Decimal("10"))

    uber_grid = [1e-15, 1e-12, 1e-11, 1e-10, 1e-9, 1e-8, 1e-7]

    # 1. Physical Levers Sweep across Conservative / Nominal / Aggressive
    physical_sweep: Dict[str, List[Dict[str, Any]]] = {}
    for reg in ["conservative", "nominal", "aggressive"]:
        physical_sweep[reg] = [evaluate_physical_levers(u, reg) for u in uber_grid]

    # 2. Certified Durability Sweep: RS (1 MiB chunk & 4 KiB sector) vs GF(256) PMDS
    # Primary comparison geometries:
    #   - [14, 10] (r=4): RS vs GF(256) PMDS (m=16, n=14, r=4, h=1 and h=2)
    #     Outer rate ratio: RS = 10/14 = 0.714286; PMDS(16,14,4,2) = (16*10 - 2)/(16*14) = 158/224 = 0.705357 -> ratio = 158/160 = 0.98750 (-1.25%)
    #     PMDS(16,14,4,1) = 159/224 -> ratio = 159/160 = 0.99375 (-0.625%)
    #   - [20, 16] (r=4): RS vs GF(256) PMDS (m=8, n=20, r=4, h=2) [fits GF(256) via F_2^5 (+) F_2^3!]
    #     Outer rate ratio: RS = 16/20 = 0.8000; PMDS(8,20,4,2) = (8*16 - 2)/(8*20) = 126/160 = 0.7875 -> ratio = 126/128 = 0.984375 (-1.5625%)
    #   - [16, 12] (r=4): RS vs GF(256) PMDS (m=16, n=16, r=4, h=2) [fits GF(256) via F_2^4 (+) F_2^4!]
    #     Outer rate ratio: RS = 12/16 = 0.7500; PMDS(16,16,4,2) = (16*12 - 2)/(16*16) = 190/256 = 0.742188 -> ratio = 190/192 = 0.989583 (-1.0417%)

    durability_results: Dict[str, Any] = {}
    code_specs = [
        ("RS_14_10_chunk_1MiB",       "rs_chunk_1mib",        14, 4, 16, 0, "1 MiB shard/drive (10 MiB stripe)"),
        ("RS_14_10_sector_4K",        "rs_sector_4k",         14, 4, 16, 0, "256 rows x 4 KiB (10 MiB logical stripe)"),
        ("RS_14_10_sector_4K_1MiB_eq","rs_sector_4k_1mib_eq", 14, 4, 16, 0, "26 rows x 4 KiB (1 MiB equal logical payload)"),
        ("PMDS_16x14_r4_h1",          "pmds_gf256",           14, 4, 16, 1, "16 stripe-groups (~9.94 MiB logical)"),
        ("PMDS_16x14_r4_h2",          "pmds_gf256",           14, 4, 16, 2, "16 stripe-groups (~9.88 MiB logical)"),
        ("RS_20_16_chunk_1MiB",       "rs_chunk_1mib",        20, 4,  8, 0, "1 MiB shard/drive (16 MiB stripe)"),
        ("RS_20_16_sector_4K",        "rs_sector_4k",         20, 4,  8, 0, "256 rows x 4 KiB (16 MiB logical stripe)"),
        ("RS_20_16_sector_4K_1MiB_eq","rs_sector_4k_1mib_eq", 20, 4,  8, 0, "16 rows x 4 KiB (1 MiB equal logical payload)"),
        ("PMDS_8x20_r4_h2",           "pmds_gf256",           20, 4,  8, 2, "32 stripe-groups (~15.75 MiB logical)"),
        ("RS_16_12_chunk_1MiB",       "rs_chunk_1mib",        16, 4, 16, 0, "1 MiB shard/drive (12 MiB stripe)"),
        ("PMDS_16x16_r4_h2",          "pmds_gf256",           16, 4, 16, 2, "16 stripe-groups (~11.88 MiB logical)"),
    ]

    for label, kind, n, r, m_rows, h, payload_desc in code_specs:
        rows_diverse = []
        rows_corr = []
        for u in uber_grid:
            res_div = certified_mixed_fault_durability(
                kind, n, r, m_rows, h, u, base_afr, estiba_sigma, tremor_irr,
                rebuild_hr_30tb, 14.0, correlated=False, darboux_cells=darboux_cells, tail_cert=tail_cert,
            )
            res_div["uber"] = u
            rows_diverse.append(res_div)

            res_cor = certified_mixed_fault_durability(
                kind, n, r, m_rows, h, u, base_afr, estiba_sigma, tremor_irr,
                rebuild_hr_30tb, 14.0, correlated=True, darboux_cells=darboux_cells, tail_cert=tail_cert,
            )
            res_cor["uber"] = u
            rows_corr.append(res_cor)
        durability_results[label] = {
            "n": n, "r": r, "m_rows": m_rows, "h_global": h,
            "payload_scope": payload_desc,
            "outer_code_rate": round((m_rows * (n - r) - h) / (m_rows * n), 6),
            "forge_diverse_30tb_14d_scrub": rows_diverse,
            "correlated_estiba_tremor_30tb_14d_scrub": rows_corr,
        }

    # Scrub-period & Exos M 550 TB/yr workload compliance sensitivity (7d / 14d / 21d / 30d / 45d)
    scrub_sensitivity = []
    for u in [1e-10, 1e-9, 1e-8]:
        for scrub_d in [7.0, 14.0, 21.0, 30.0, 45.0]:
            res_div = certified_mixed_fault_durability(
                "pmds_gf256", 14, 4, 16, 2, u, base_afr, estiba_sigma, tremor_irr,
                rebuild_hr_30tb, scrub_d, correlated=False, darboux_cells=darboux_cells, tail_cert=tail_cert,
            )
            res_cor = certified_mixed_fault_durability(
                "pmds_gf256", 14, 4, 16, 2, u, base_afr, estiba_sigma, tremor_irr,
                rebuild_hr_30tb, scrub_d, correlated=True, darboux_cells=darboux_cells, tail_cert=tail_cert,
            )
            annual_scrub_tb = round(30.0 * (365.25 / scrub_d), 1)
            scrub_sensitivity.append({
                "uber": u,
                "scrub_days": scrub_d,
                "annual_scrub_tb_per_30tb_drive": annual_scrub_tb,
                "within_exos_m_550tb_spec": bool(annual_scrub_tb <= 550.0),
                "forge_diverse_nines": res_div["nines_certified_lower"],
                "correlated_estiba_tremor_nines": res_cor["nines_certified_lower"],
            })

    # 2b. Seagate-Fellow Engineering Caveat Sensitivity Rows:
    # (A) 10% Multi-Sector (>=3-row) Same-Track Burst Sensitivity vs Cross-Track Placement
    burst_sensitivity = []
    for u in [1e-10, 1e-9, 1e-8]:
        res_10mib_same = certified_mixed_fault_durability(
            "pmds_gf256", 14, 4, 16, 2, u, base_afr, estiba_sigma, tremor_irr,
            rebuild_hr_30tb, 30.0, correlated=False, darboux_cells=darboux_cells, tail_cert=tail_cert,
            same_track_burst_frac=0.10, n_pmds_groups_override=16,
        )
        res_1mib_same = certified_mixed_fault_durability(
            "pmds_gf256", 14, 4, 16, 2, u, base_afr, estiba_sigma, tremor_irr,
            rebuild_hr_30tb, 30.0, correlated=False, darboux_cells=darboux_cells, tail_cert=tail_cert,
            same_track_burst_frac=0.10, n_pmds_groups_override=2,
        )
        res_cross_track = certified_mixed_fault_durability(
            "pmds_gf256", 14, 4, 16, 2, u, base_afr, estiba_sigma, tremor_irr,
            rebuild_hr_30tb, 30.0, correlated=False, darboux_cells=darboux_cells, tail_cert=tail_cert,
            same_track_burst_frac=0.0, n_pmds_groups_override=16,
        )
        burst_sensitivity.append({
            "uber": u,
            "scrub_days": 30.0,
            "burst_fraction_ge3_rows": 0.10,
            "naive_same_track_10mib_nines": res_10mib_same["nines_certified_lower"],
            "naive_same_track_1mib_nines": res_1mib_same["nines_certified_lower"],
            "cross_track_placed_nines": res_cross_track["nines_certified_lower"],
            "note": (
                "If all m=16 rows of a PMDS stripe-group sit consecutively on one track (64 KiB), a single >=3-row "
                "ATI/thermal burst exceeds h=2 under d=r drive loss. Placing the m=16 rows on distinct tracks per drive "
                "caps any single-track burst at 1 row per stripe-group (<= h=2), restoring full certified nines."
            ),
        })

    # (B) +/-0.2 dB End-of-Life (EOL) Thermal / NFT / Fly-Height Drift Sensitivity
    eol_drift_rows = []
    for reg in ["conservative", "nominal"]:
        phys_1e9 = next(x for x in physical_sweep[reg] if x["uber"] == 1e-9)
        cfg = REGIMES[reg]
        db_per_decade = phys_1e9["delta_snr_total_db"] / 6.0  # 10^-15 -> 10^-9 = 6 decades
        decades_shift_0_2db = 0.20 / db_per_decade
        drifted_uber = min(1e-5, 1e-9 * (10.0 ** decades_shift_0_2db))
        res_drifted = certified_mixed_fault_durability(
            "pmds_gf256", 14, 4, 16, 2, drifted_uber, base_afr, estiba_sigma, tremor_irr,
            rebuild_hr_30tb, 30.0, correlated=False, darboux_cells=darboux_cells, tail_cert=tail_cert,
        )
        lat_drifted = evaluate_tail_latency(drifted_uber, k_stripe=10)
        # Budgeted 0.20 dB EOL drift reserve subtracted before BPI/TPI conversion:
        budgeted_snr_db = max(0.0, phys_1e9["delta_snr_total_db"] - 0.20)
        budgeted_raw_ad = 10.0 ** (budgeted_snr_db / (10.0 * cfg["alpha_cmr"]))
        budgeted_net_cmr_pct = (budgeted_raw_ad * phys_1e9["lever1_2_r_inner_ratio"] * (158.0 / 160.0) - 1.0) * 100.0
        eol_drift_rows.append({
            "regime": reg,
            "unbudgeted_snr_margin_db": phys_1e9["delta_snr_total_db"],
            "db_per_uber_decade": round(db_per_decade, 4),
            "unbudgeted_minus_0_2db_effective_uber": float(f"{drifted_uber:.3e}"),
            "unbudgeted_minus_0_2db_pmds_nines": res_drifted["nines_certified_lower"],
            "unbudgeted_minus_0_2db_read_amp_pct": round(lat_drifted["cluster_read_amp_pct"], 4),
            "budgeted_0_2db_reserve_remaining_snr_db": round(budgeted_snr_db, 4),
            "budgeted_0_2db_reserve_net_cmr_gain_pct": round(budgeted_net_cmr_pct, 2),
        })

    # 3. Multi-site GF(256)[0x11b] MR-Grid topologies from Preprint 001b under relaxed UBER
    multisite_results = []
    for m_s, n_c, a_c, b_r, h_g in [(3, 12, 1, 1, 1), (3, 12, 1, 1, 2), (4, 16, 2, 1, 1)]:
        for u in [1e-15, 1e-10, 1e-9, 1e-8]:
            multisite_results.append(
                certified_multisite_mr_grid_uber(
                    m_s, n_c, a_c, b_r, h_g, u, base_afr, rebuild_hr_30tb,
                    bb["mr_grid_site_outage_rate_per_yr"], bb["mr_grid_site_outage_window_hours"],
                )
            )

    # 4. Exact Net Usable TB/Drive Gain & Fab-Line Exabyte Multiplier at Sweet-Spot UBERs (10^-10 & 10^-9)
    # Outer rate ratio for flagship PMDS_16x14_r4_h2 vs RS_14_10: 158 / 160 = 0.98750 (-1.25%)
    # Outer rate ratio for PMDS_16x16_r4_h2 vs RS_16_12: 190 / 192 = 0.989583 (-1.04%)
    # Outer rate ratio for PMDS_8x20_r4_h2 vs RS_20_16: 126 / 128 = 0.984375 (-1.56%)
    r_outer_ratio_14_10 = 158.0 / 160.0
    r_outer_ratio_16_12 = 190.0 / 192.0
    r_outer_ratio_20_16 = 126.0 / 128.0

    net_density_summary: Dict[str, Any] = {}
    industry_nearline_eb_yr = 1800.0  # 1.8 ZB/yr (mid-2026 annualized ~500 EB/quarter nearline ~1.5-2.0 ZB/yr)

    for u_target_label, u_val in [("UBER_1e-10", 1e-10), ("UBER_1e-9", 1e-9), ("UBER_1e-8", 1e-8)]:
        reg_map: Dict[str, Any] = {}
        for reg in ["conservative", "nominal", "aggressive"]:
            phys = next(x for x in physical_sweep[reg] if x["uber"] == u_val)
            # Net Usable TB/Drive Gain (CMR, using PMDS_16x14_r4_h2 vs RS_14_10):
            # Formula: Net_Gain = Raw_AD_Gain * (R_inner_new / R_inner_old) * (R_outer_PMDS / R_outer_RS) - 1
            gross_cmr = phys["lever2_raw_ad_gain_cmr"] * phys["lever1_2_r_inner_ratio"]
            gross_smr = phys["lever2_raw_ad_gain_smr_tdmr"] * phys["lever1_2_r_inner_ratio"]
            net_cmr_14 = gross_cmr * r_outer_ratio_14_10 - 1.0
            net_cmr_16 = gross_cmr * r_outer_ratio_16_12 - 1.0
            net_cmr_20 = gross_cmr * r_outer_ratio_20_16 - 1.0
            net_smr_14 = gross_smr * r_outer_ratio_14_10 - 1.0

            # Pure Lever-1 only (zero magnetic physics change, fixed BPI/TPI) net gain:
            net_lever1_only_14 = (1.0 + phys["lever1_only_gain_pct"] / 100.0) * r_outer_ratio_14_10 - 1.0

            # Co-optimized Fab Supply Multiplier (80% AD + 20% 20-head yield salvage) net of PMDS overhead:
            fab_gross_split = 1.0 + phys["co_optimized_80ad_20yield"]["combined_fab_gross_eb_gain_pct"] / 100.0
            fab_net_eb_gain = fab_gross_split * r_outer_ratio_14_10 - 1.0

            # Exact protected usable capacity accounting (baseline RS[14,10] rate = 10/14; PMDS(16,14,4,2) = 158/224):
            rs_rate_14_10 = 10.0 / 14.0
            pmds_rate_16x14 = 158.0 / 224.0
            m3_formatted_tb = 30.0 * gross_cmr
            m3_base_usable_tb = 30.0 * rs_rate_14_10       # 21.43 TB
            m3_pmds_usable_tb = m3_formatted_tb * pmds_rate_16x14
            m4_formatted_tb = 40.0 * gross_cmr
            m4_base_usable_tb = 40.0 * rs_rate_14_10       # 28.57 TB
            m4_pmds_usable_tb = m4_formatted_tb * pmds_rate_16x14
            base_protected_eb_yr = industry_nearline_eb_yr * rs_rate_14_10  # 1285.7 EB/yr protected usable
            extra_protected_eb_yr_80_20 = base_protected_eb_yr * fab_net_eb_gain
            extra_protected_eb_yr_drive_only = base_protected_eb_yr * net_cmr_14

            reg_map[reg] = {
                "upper_bound_sensitivity_non_headline": bool(reg == "aggressive"),
                "delta_snr_total_db": phys["delta_snr_total_db"],
                "raw_ad_gain_cmr_pct": round((phys["lever2_raw_ad_gain_cmr"] - 1.0) * 100.0, 2),
                "inner_rate_ratio": phys["lever1_2_r_inner_ratio"],
                "outer_pmds_ratio_16x14_h2": round(r_outer_ratio_14_10, 5),
                "net_lever1_only_16x14_pct": round(net_lever1_only_14 * 100.0, 2),
                "net_usable_drive_gain_cmr_16x14_pct": round(net_cmr_14 * 100.0, 2),
                "net_usable_drive_gain_cmr_16x16_pct": round(net_cmr_16 * 100.0, 2),
                "net_usable_drive_gain_cmr_8x20_pct": round(net_cmr_20 * 100.0, 2),
                "net_usable_drive_gain_smr_tdmr_16x14_pct": round(net_smr_14 * 100.0, 2),
                "mozaic3_30tb_formatted_tb": round(m3_formatted_tb, 2),
                "mozaic3_30tb_baseline_usable_after_rs_tb": round(m3_base_usable_tb, 2),
                "mozaic3_30tb_net_usable_after_pmds_tb": round(m3_pmds_usable_tb, 2),
                "mozaic3_30tb_rs_equiv_tb": round(30.0 * (1.0 + net_cmr_14), 2),
                "mozaic3_30tb_effective_tb": round(30.0 * (1.0 + net_cmr_14), 2),
                "mozaic3_30tb_extra_tb": round(30.0 * net_cmr_14, 2),
                "mozaic4_40tb_formatted_tb": round(m4_formatted_tb, 2),
                "mozaic4_40tb_baseline_usable_after_rs_tb": round(m4_base_usable_tb, 2),
                "mozaic4_40tb_net_usable_after_pmds_tb": round(m4_pmds_usable_tb, 2),
                "mozaic4_40tb_rs_equiv_tb": round(40.0 * (1.0 + net_cmr_14), 2),
                "mozaic4_40tb_effective_tb": round(40.0 * (1.0 + net_cmr_14), 2),
                "mozaic4_40tb_extra_tb": round(40.0 * net_cmr_14, 2),
                "fab_supply_multiplier_80ad_20yield_net_pct": round(fab_net_eb_gain * 100.0, 2),
                "extra_protected_usable_eb_per_yr_at_1800eb_raw_modeled": round(extra_protected_eb_yr_80_20, 1),
                "extra_protected_usable_eb_per_yr_drive_only_at_1800eb_raw_modeled": round(extra_protected_eb_yr_drive_only, 1),
                "extra_rs_equiv_raw_eb_per_yr_at_1800eb_modeled": round(industry_nearline_eb_yr * fab_net_eb_gain, 1),
                "extra_usable_eb_per_yr_at_1800eb_modeled": round(industry_nearline_eb_yr * fab_net_eb_gain, 1),
                "extra_usable_eb_per_yr_drive_only_at_1800eb_modeled": round(industry_nearline_eb_yr * net_cmr_14, 1),
            }
        net_density_summary[u_target_label] = reg_map

    # 5. Foreground Read Tail Latency Sweep
    tail_latency_sweep = [evaluate_tail_latency(u, k_stripe=10) for u in uber_grid]

    # 6. Exact RS UBER Cliff Identification (first UBER where certified nines drop below 12.0 or lose >1.0 nine)
    def find_cliff(rows: List[Dict[str, Any]], threshold_nines: float = 12.0) -> Dict[str, Any]:
        base_n = rows[0]["nines_certified_lower"]
        first_below_12 = next((r for r in rows if r["nines_certified_lower"] < threshold_nines), None)
        first_drop_1nine = next((r for r in rows if r["nines_certified_lower"] < base_n - 1.0), None)
        return {
            "baseline_1e15_nines": base_n,
            "first_uber_below_12_nines": first_below_12["uber"] if first_below_12 else None,
            "nines_at_cliff": first_below_12["nines_certified_lower"] if first_below_12 else None,
            "first_uber_losing_gt_1_nine": first_drop_1nine["uber"] if first_drop_1nine else None,
        }

    rs_cliff_summary = {
        "RS_14_10_chunk_1MiB_diverse": find_cliff(durability_results["RS_14_10_chunk_1MiB"]["forge_diverse_30tb_14d_scrub"]),
        "RS_14_10_sector_4K_10MiB_diverse": find_cliff(durability_results["RS_14_10_sector_4K"]["forge_diverse_30tb_14d_scrub"]),
        "RS_14_10_sector_4K_1MiB_eq_diverse": find_cliff(durability_results["RS_14_10_sector_4K_1MiB_eq"]["forge_diverse_30tb_14d_scrub"]),
        "PMDS_16x14_r4_h2_diverse": find_cliff(durability_results["PMDS_16x14_r4_h2"]["forge_diverse_30tb_14d_scrub"]),
        "RS_20_16_chunk_1MiB_diverse": find_cliff(durability_results["RS_20_16_chunk_1MiB"]["forge_diverse_30tb_14d_scrub"]),
        "RS_20_16_sector_4K_16MiB_diverse": find_cliff(durability_results["RS_20_16_sector_4K"]["forge_diverse_30tb_14d_scrub"]),
        "RS_20_16_sector_4K_1MiB_eq_diverse": find_cliff(durability_results["RS_20_16_sector_4K_1MiB_eq"]["forge_diverse_30tb_14d_scrub"]),
        "PMDS_8x20_r4_h2_diverse": find_cliff(durability_results["PMDS_8x20_r4_h2"]["forge_diverse_30tb_14d_scrub"]),
    }

    # 7. Kill Gate Evaluation
    # Epistemic rule: A kill gate may be marked PASS only on measured or formally proved inputs;
    # any gate relying on assumed external or proprietary parameters (here OEM SNR-vs-TPI/BPI curves
    # net of internal track-level parity) must be classified OPEN_QUESTION naming who holds the missing data.
    l1_cons_1e9 = net_density_summary["UBER_1e-9"]["conservative"]["net_lever1_only_16x14_pct"]
    l1_agg_1e9 = net_density_summary["UBER_1e-9"]["aggressive"]["net_lever1_only_16x14_pct"]
    cons_1e9 = net_density_summary["UBER_1e-9"]["conservative"]["net_usable_drive_gain_cmr_16x14_pct"]
    nom_1e9 = net_density_summary["UBER_1e-9"]["nominal"]["net_usable_drive_gain_cmr_16x14_pct"]
    agg_1e9 = net_density_summary["UBER_1e-9"]["aggressive"]["net_usable_drive_gain_cmr_16x14_pct"]
    nom_protected_eb = net_density_summary["UBER_1e-9"]["nominal"]["extra_protected_usable_eb_per_yr_at_1800eb_raw_modeled"]
    pmds_1e9_nines = next(
        r["nines_certified_lower"]
        for r in durability_results["PMDS_16x14_r4_h2"]["forge_diverse_30tb_14d_scrub"]
        if r["uber"] == 1e-9
    )
    rs_1mib_26row_1e9_nines = next(
        r["nines_certified_lower"]
        for r in durability_results["RS_14_10_sector_4K_1MiB_eq"]["forge_diverse_30tb_14d_scrub"]
        if r["uber"] == 1e-9
    )
    rs_chunk_1e9_nines = next(
        r["nines_certified_lower"]
        for r in durability_results["RS_14_10_chunk_1MiB"]["forge_diverse_30tb_14d_scrub"]
        if r["uber"] == 1e-9
    )
    lat_1e9 = next(x for x in tail_latency_sweep if x["uber"] == 1e-9)

    receipt = {
        "schema_version": "cloud_format_hamr_pmds_v1.1",
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "repo_constants_loaded": {
            "backblaze_drive_days": bb["total_drive_days"],
            "backblaze_afr_pct": bb["empirical_fleet_afr_pct"],
            "estiba_sigma_hat": estiba_sigma,
            "tremor_mh_irr": tremor_irr,
            "rebuild_hours_30tb_275mbs": rebuild_hr_30tb,
            "rebuild_hours_40tb_280mbs": rebuild_hr_40tb,
            "brief10_m4_mr_grid_3x12_enc_gbs": codec["hosts"][0]["results"][0]["enc_mt_gbs"],
            "brief10_zen5_mr_grid_3x12_enc_gbs": codec["hosts"][1]["results"][0]["enc_mt_gbs"],
        },
        "kill_gates": {
            "kill_gate_1_vendor_prior_art": {
                "verdict": "PASS",
                "summary": (
                    "No enterprise HDD vendor (Seagate Mozaic 3+/4+ Exos M, WD Ultrastar DC HC590/HC690, "
                    "Toshiba MG11) ships a relaxed-UBER (10^-10 to 10^-8) cloud-format SKU; all ship "
                    "with legacy 10^-15 UBER specs despite Brewer et al. (Google, 2016) and Li et al. "
                    "(ACM ToS 2019, SABCR)."
                ),
            },
            "kill_gate_2_net_density_and_durability": {
                "verdict": "OPEN_QUESTION",
                "status_detail": "CONDITIONAL_OEM_VALIDATION",
                "verdict_display": "OPEN_QUESTION (CONDITIONAL_OEM_VALIDATION)",
                "missing_data_holders": (
                    "Seagate Technology (Mozaic 3+/4+), Western Digital (Ultrastar ePMR/UltraSMR/HAMR), "
                    "and Toshiba read-channel and media engineering teams hold the proprietary SNR-vs-TPI/BPI "
                    "curves net of internal track-level outer ECC, EOL drift budgets, and factory per-head yield data."
                ),
                "sweet_spot_uber": 1e-9,
                "proven_lever1_floor_net_pct_range": [l1_cons_1e9, l1_agg_1e9],
                "proven_lever1_clears_3pct_alone": False,
                "conservative_net_cmr_gain_pct": cons_1e9,
                "nominal_net_cmr_gain_pct": nom_1e9,
                "aggressive_upper_bound_sensitivity_pct": agg_1e9,
                "nominal_protected_usable_eb_yr_at_1800eb_raw": nom_protected_eb,
                "pmds_16x14_h2_certified_nines_at_1e9": pmds_1e9_nines,
                "rs_14_10_1mib_26row_sector_nines_at_1e9": rs_1mib_26row_1e9_nines,
                "rs_14_10_1mib_chunk_nines_at_1e9": rs_chunk_1e9_nines,
                "pmds_headroom_over_1mib_sector_rs_nines": round(pmds_1e9_nines - rs_1mib_26row_1e9_nines, 2),
                "pmds_rescue_over_chunk_rs_nines": round(pmds_1e9_nines - rs_chunk_1e9_nines, 2),
                "threshold_net_gain_pct": 3.0,
                "threshold_certified_nines": 12.0,
                "4k_p99_99_untouched_at_1e9_analytical_mixture": not lat_1e9["4k_read_touches_p99_99"],
            },
        },
        "oem_engineering_caveats": {
            "eol_thermal_nft_drift_sensitivity": eol_drift_rows,
            "multi_sector_10pct_burst_sensitivity": burst_sensitivity,
            "internal_track_outer_ecc_and_adaptive_head_formatting": (
                "Shipping nearline drives such as Western Digital UltraSMR (soft-decoded track-level outer ECC) "
                "and Seagate multi-track recovery architectures (e.g., US9837115B1), alongside factory adaptive "
                "per-head BPI/TPI formatting, already harvest a portion of track/head margin internally. Any "
                "realized Lever 2 and Lever 3 upside must therefore be measured incrementally against the complete "
                "shipping drive firmware stack on OEM bench hardware."
            ),
            "workload_compliant_scrub_and_rate_deviation_rma": {
                "exos_m_workload_spec_tb_per_yr": 550.0,
                "scrub_14d_30tb_annual_tb": round(30.0 * 365.25 / 14.0, 1),
                "scrub_21d_30tb_annual_tb": round(30.0 * 365.25 / 21.0, 1),
                "scrub_30d_30tb_annual_tb": round(30.0 * 365.25 / 30.0, 1),
                "recommended_scrub_interval_days": "21-30",
                "expected_unreadable_4k_sectors_per_30tb_full_read_at_1e9": int(
                    round((30e12 / 4096.0) * (SECTOR_BITS * 1e-9))
                ),
                "rma_telemetry_requirement": (
                    "At UBER=10^-9, a full 30 TB drive read returns ~240,000 unreadable 4 KiB sectors, swamping "
                    "legacy SMART raw-count RMA triggers and passive CDI Band B grading. Cloud-format SKUs require "
                    "rate-deviation RMA telemetry (triggering replacement when measured erasure rate exceeds the "
                    "negotiated 10^-9 envelope or trends upward) and an explicit host-negotiated workload rating."
                ),
            },
        },
        "physical_levers_sweep": physical_sweep,
        "durability_50digit_certified": durability_results,
        "scrub_period_sensitivity": scrub_sensitivity,
        "multisite_mr_grid_gf256_uber": multisite_results,
        "rs_uber_cliff_summary": rs_cliff_summary,
        "net_density_and_fab_multiplier": net_density_summary,
        "foreground_tail_latency_sweep": tail_latency_sweep,
    }

    OUT_PATH.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"Wrote {OUT_PATH.name} in {receipt['elapsed_sec']}s")
    print(f"KG1: {receipt['kill_gates']['kill_gate_1_vendor_prior_art']['verdict']}")
    print(f"KG2: {receipt['kill_gates']['kill_gate_2_net_density_and_durability']['verdict_display']}")
    print("Net CMR Usable TB/Drive Gain @ UBER=1e-9 (PMDS 16x14 r=4 h=2 vs RS[14,10]):")
    for reg in ["conservative", "nominal", "aggressive"]:
        d = net_density_summary["UBER_1e-9"][reg]
        tag = " [UPPER-BOUND SENSITIVITY]" if reg == "aggressive" else ""
        print(
            f"  {reg:12s}: dSNR={d['delta_snr_total_db']:.3f} dB | "
            f"L1-only=+{d['net_lever1_only_16x14_pct']:.2f}% | "
            f"Drive Net CMR=+{d['net_usable_drive_gain_cmr_16x14_pct']:.2f}% | "
            f"30TB fmt->{d['mozaic3_30tb_formatted_tb']:.2f}TB (net usable {d['mozaic3_30tb_net_usable_after_pmds_tb']:.2f}TB vs {d['mozaic3_30tb_baseline_usable_after_rs_tb']:.2f}TB RS; RS-eq {d['mozaic3_30tb_rs_equiv_tb']:.2f}TB) | "
            f"Protected EB/yr=+{d['extra_protected_usable_eb_per_yr_at_1800eb_raw_modeled']:.1f}{tag}"
        )
    print("\nRS UBER Cliff vs GF(256) PMDS (Forge diverse, 30 TB, 14d scrub):")
    for k, v in rs_cliff_summary.items():
        print(f"  {k:36s}: base={v['baseline_1e15_nines']:.2f} nines | <12 nines at UBER={v['first_uber_below_12_nines']} (nines={v['nines_at_cliff']})")
    print(
        f"\nEqual-payload 1 MiB check @10^-9: RS chunk={rs_chunk_1e9_nines:.2f} | "
        f"RS 26-row (1 MiB)={rs_1mib_26row_1e9_nines:.2f} | PMDS(16,14,4,2)={pmds_1e9_nines:.2f}"
    )


if __name__ == "__main__":
    main()
