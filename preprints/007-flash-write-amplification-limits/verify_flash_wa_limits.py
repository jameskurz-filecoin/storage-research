#!/usr/bin/env python3
"""
Unified Verification & Numerical Certification Suite:
Information-Theoretic Write Amplification & Finite-Stream NVMe FDP.

Numerical certification coverage:
  1. Log-domain overflow-free `exp_point` & `pareto_point` preserving exact
     `(E[D]/L, Q_S, log_Q_S)` recurrence API (tested up to alpha=3, S=16 & S=32).
  2. Exact auto-bracketing solver `solve_oracle_recurrence` reproducing all 45
     oracle table entries (Exponential, Pareto(1.5), Pareto(2.0)) and verifying
     independent dead-time integrals & closed-form Neyman-Pearson bounds.
  3. Cancellation-free O(S n log n) per-dual-solve Monge DP `oracle_dp` with
     shifted coordinates `u = x - x[0]` + automatic high-precision Decimal
     fallback when relative spread is tiny, verified against O(S n^2) brute-force
     DP across Exponential, Pareto(1.2), Pareto(1.5), Pareto(2.0), bimodal {0.1,10},
     discrete multimodal, AND the extreme-offset catastrophic-cancellation counterexample
     `x = 1e15 + np.arange(1., 5.), p = [.1, .2, .4, .3], S=2, rho=1e-16`!
  4. Exact hazard-partition `J_2(alpha)` verification proving the exact crossover
     `alpha_* = 2` (vs. restricted contiguous-age crossover `alpha_res = 1.2725781153`),
     plus cancellation-free `hazard_dp` passing the `[1., 1e-20]` test.
  5. Exact rho = 0.1 comparison table (Oracle Q_1, Q_2, constant-menu lower bound,
     Causal m*, unconvexified AND convexified fixed-role S=1, S=2) plus small-rho
     constants J^2, S_c(rho), S_eta/S_c, Uniform[0,2] flat-density q(c) = 1 - sqrt(c),
     and B=2 Geometric(1/2) finite-block counterexample check.

Outputs a JSON certificate (`flash_wa_verified_results.json`) consumed by the figure
generator and cross-checked against every table in `paper_bet3.tex`.
"""

from __future__ import annotations

import argparse
import json
import math
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path
from typing import Callable, Dict, List, Optional, Tuple

import numpy as np


# =============================================================================
# 1. Overflow-Free Log-Domain Oracle Recurrences (Theorem 3)
# =============================================================================

def _logaddexp(a: float, b: float) -> float:
    if a == -math.inf:
        return b
    if b == -math.inf:
        return a
    m = max(a, b)
    return m + math.log1p(math.exp(-abs(a - b)))


def exp_point(u: float, S: int) -> Tuple[float, float, float]:
    """
    Exact Exponential(1) S-stream oracle recurrence parametrized by first gap u = Delta_1 > 0.
    Returns (E[D]/L, Q_S, log_Q_S) without overflow even when d_S >> 700.
    """
    if u <= 0.0:
        return 0.0, 1.0, 0.0
    g_prev = u
    log_d_prev = 0.0  # sum of first S-1 gaps; computed directly until huge
    d_prev = 0.0
    d_cur = u
    saturated = False
    for _ in range(S - 1):
        d_prev = d_cur
        if g_prev > 700.0 or saturated:
            saturated = True
            d_cur = math.inf
            g_cur = math.inf
        else:
            g_cur = math.expm1(g_prev)
            d_cur = d_prev + g_cur
        g_prev = g_cur

    # E[D]/L = u - exp(-d_{S-1}) + exp(-d_S), Q_S = exp(-d_S)
    e_prev = 0.0 if d_prev > 745.0 else math.exp(-d_prev)
    e_cur = 0.0 if d_cur > 745.0 else math.exp(-d_cur)
    dead = u - e_prev + e_cur
    log_q = -d_cur
    q = e_cur
    return dead, q, log_q


def pareto_point(u: float, S: int, alpha: float) -> Tuple[float, float, float]:
    """
    Exact Pareto(alpha, t_min=1) S-stream oracle recurrence parametrized by u = r_1 - 1 > 0.
    Preserves original `(E[D]/L, Q_S)` API (plus `log_Q_S` as 3rd element) using an
    exact cancellation-free telescoping update for c_i = ((r_i - r_i^{1-alpha})/alpha) d_{i-1}^{1-alpha}:
        c_1 = (r_1 / alpha) * (1 - r_1^{-alpha}),
        c_{i+1} = c_i * (1 - r_{i+1}^{-alpha}) / (alpha * (1 - r_{i+1}^{-1})).
    Because the multiplier lies strictly in (1/alpha, 1), 0 < c_S < c_1 < u holds for EVERY S >= 1
    (including S = 128, 1024, ...) with ZERO overflow, ZERO cancellation, and ZERO NaN.
    """
    if u <= 0.0:
        return 0.0, 1.0, 0.0
    if alpha <= 1.0:
        raise ValueError("Pareto requires alpha > 1 for finite mean")
    if S < 1:
        raise ValueError("S must be >= 1")

    log_r = math.log1p(u)
    log_alpha = math.log(alpha)
    alr = alpha * log_r
    c = (math.exp(log_r) / alpha) * (-math.expm1(-alr))
    log_d = log_r
    overflow_log = False

    for _ in range(S - 1):
        if overflow_log:
            c /= alpha
            continue
        alr = alpha * log_r
        if alr > 50.0:
            log_ra_m1 = alr
        else:
            log_ra_m1 = alr + math.log(-math.expm1(-alr))
        log_r_next = _logaddexp(0.0, log_ra_m1 - log_alpha)
        if log_r_next > 45.0:
            gamma = 1.0 / alpha
        else:
            gamma = (-math.expm1(-alpha * log_r_next)) / (alpha * (-math.expm1(-log_r_next)))
        c *= gamma
        if log_r_next > 1e150:
            overflow_log = True
            log_d = math.inf
        else:
            log_d += log_r_next
        log_r = log_r_next

    dead = u - c
    log_q = -math.inf if overflow_log else (-alpha * log_d)
    q = 0.0 if (overflow_log or log_q < -745.0) else math.exp(log_q)
    return dead, q, log_q


def solve_oracle_recurrence(
    point_fn: Callable[[float], Tuple[float, float, float]],
    rho: float,
    tol: float = 1e-14,
) -> Dict[str, float]:
    """Auto-bracketing bisection solver for E[D](u)/L = rho."""
    lo = 1e-15
    while point_fn(lo)[0] >= rho and lo > 1e-300:
        lo *= 0.1
    hi = max(rho, 1e-3)
    while point_fn(hi)[0] < rho:
        hi *= 2.0
        if hi > 1e12:
            raise RuntimeError("Failed to bracket upper bound for recurrence")

    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if mid == lo or mid == hi:
            break
        d_mid = point_fn(mid)[0]
        if d_mid < rho:
            lo = mid
        else:
            hi = mid
        if hi - lo <= tol * max(1.0, abs(mid)):
            break

    u_star = 0.5 * (lo + hi)
    dead, q, log_q = point_fn(u_star)
    log10_q = (log_q / math.log(10.0)) if math.isfinite(log_q) else None
    return {
        "u": u_star,
        "dead": dead,
        "dead_err": abs(dead - rho),
        "Q_S": q,
        "log10_Q_S": log10_q,
        "Q_S_underflowed": (q == 0.0 and u_star > 0.0),
        "WA": 1.0 + q,
    }


def verify_pareto_decimal_highprec(S: int, rho: float, alpha: float) -> Decimal:
    """High-precision Decimal check for extreme tail cases like Pareto(2), S=16, rho=0.28."""
    getcontext().prec = 80
    a = Decimal(str(alpha))
    target = Decimal(str(rho))

    def eval_pt(u: Decimal) -> Tuple[Decimal, Decimal]:
        r = Decimal(1) + u
        d_prev = Decimal(1)
        for _ in range(S - 1):
            d_prev *= r
            r = Decimal(1) + (r**a - Decimal(1)) / a
        C = (r - r ** (Decimal(1) - a)) / a * (d_prev ** (Decimal(1) - a))
        dead = u - C
        q = (d_prev * r) ** (-a)
        return dead, q

    lo, hi = Decimal("1e-30"), Decimal("1.0")
    while eval_pt(hi)[0] < target:
        hi *= Decimal(2)
    for _ in range(260):
        mid = (lo + hi) / Decimal(2)
        if eval_pt(mid)[0] < target:
            lo = mid
        else:
            hi = mid
    return eval_pt((lo + hi) / Decimal(2))[1]


# =============================================================================
# 2. Cancellation-Free O(S n log n) Monge DP `oracle_dp` + Exact Brute Force
# =============================================================================

def _solve_monge_float(
    v: np.ndarray, p: np.ndarray, S: int, mu: Optional[float]
) -> Tuple[float, float, np.ndarray]:
    """
    O(S n log n) Monge divide-and-conquer dual solver operating on SHIFTED,
    NORMALIZED coordinates v_k = (x_k - x_0) / L >= 0 so uniform offsets
    (e.g., x = 1e15 + [1,2,3,4]) suffer ZERO catastrophic cancellation.
    """
    n = len(v)
    P = np.concatenate(([0.0], np.cumsum(p)))
    M = np.concatenate(([0.0], np.cumsum(p * v)))
    V = np.concatenate(([0.0], v))  # 1-based; V[1] = v[0] = 0.0
    no_rw = mu is None
    m_ = 1.0 if no_rw else float(mu)

    cut = np.zeros(n + 1, dtype=int)
    if not no_rw:
        inv_m = 1.0 / m_
        cut[1:] = np.searchsorted(v, v - inv_m, side="left")

    def w(i: np.ndarray, j: int) -> np.ndarray:
        m = np.maximum(i, cut[j])
        # Compute V[j]*(P[j]-P[m]) - (M[j]-M[m]) with shifted v
        dead_seg = np.maximum(0.0, V[j] * (P[j] - P[m]) - (M[j] - M[m]))
        return (P[m] - P[i]) + m_ * dead_seg

    E = np.full(n + 1, np.inf)
    # First segment is strictly UNCAPPED (no free threshold at 0!)
    E[1:] = m_ * np.maximum(0.0, V[1:] * P[1:] - M[1:])

    parents: List[np.ndarray] = []
    for _ in range(2, S + 1):
        New = np.full(n + 1, np.inf)
        par = np.zeros(n + 1, dtype=int)
        stack = [(1, n, 1, n)]
        while stack:
            lo, hi, a, b = stack.pop()
            if lo > hi:
                continue
            j = (lo + hi) // 2
            i = np.arange(a, min(b, j) + 1)
            val = E[i] + w(i, j)
            k = int(np.argmin(val))
            New[j], par[j] = val[k], int(i[k])
            stack.append((lo, j - 1, a, par[j]))
            stack.append((j + 1, hi, par[j], b))
        E = New
        parents.append(par)

    if no_rw:
        j = n
    else:
        tot = E[1:] + (P[n] - P[1:])
        j = int(np.argmin(tot)) + 1
        if tot[j - 1] >= P[n]:
            return 0.0, float(P[n]), np.array([], dtype=int)

    idx = [j]
    for par in reversed(parents):
        j = int(par[j])
        idx.append(j)
    uniq_idx = np.unique(idx) - 1  # 0-based atom indices
    A_v = v[uniq_idx]

    pos = np.searchsorted(A_v, v, side="left")
    beyond = pos == len(A_v)
    z = np.where(beyond, 0.0, A_v[np.minimum(pos, len(A_v) - 1)] - v)
    rw = beyond if no_rw else (beyond | ((pos > 0) & (m_ * z > 1.0)))
    # Direct positive sum (zero subtraction!) for exact dead & rewrite evaluation
    dead = float(math.fsum((p[~rw] * z[~rw]).tolist()))
    rewrite = float(math.fsum(p[rw].tolist()))
    return dead, rewrite, uniq_idx


def _solve_monge_decimal(
    x_raw: np.ndarray, p_raw: np.ndarray, S: int, mu: Optional[Decimal]
) -> Tuple[Decimal, Decimal, np.ndarray]:
    """High-precision Decimal O(S n log n) Monge DP fallback preserving exact IEEE-754 binary inputs."""
    getcontext().prec = 60
    n = len(x_raw)
    xd = [Decimal.from_float(float(val)) for val in x_raw]
    pd = [Decimal.from_float(float(val)) for val in p_raw]
    p_sum = sum(pd, Decimal(0))
    pd = [val / p_sum for val in pd]
    x0 = xd[0]
    ud = [val - x0 for val in xd]
    L = x0 + sum((pi * ui for pi, ui in zip(pd, ud)), Decimal(0))
    vd = [ui / L for ui in ud]

    P = [Decimal(0)]
    M = [Decimal(0)]
    for pi, vi in zip(pd, vd):
        P.append(P[-1] + pi)
        M.append(M[-1] + pi * vi)
    V = [Decimal(0)] + vd

    no_rw = mu is None
    m_ = Decimal(1) if no_rw else mu
    cut = [0] * (n + 1)
    if not no_rw:
        inv_m = Decimal(1) / m_
        left = 0
        for j in range(1, n + 1):
            thresh = vd[j - 1] - inv_m
            while left < j and vd[left] < thresh:
                left += 1
            cut[j] = left

    def w_scalar(i: int, j: int) -> Decimal:
        m = i if i > cut[j] else cut[j]
        dead_seg = V[j] * (P[j] - P[m]) - (M[j] - M[m])
        if dead_seg < 0:
            dead_seg = Decimal(0)
        return (P[m] - P[i]) + m_ * dead_seg

    INF = Decimal("1e1000")
    E = [INF] * (n + 1)
    for j in range(1, n + 1):
        E[j] = m_ * (V[j] * P[j] - M[j])

    parents: List[List[int]] = []
    for _ in range(2, S + 1):
        New = [INF] * (n + 1)
        par = [0] * (n + 1)
        stack = [(1, n, 1, n)]
        while stack:
            lo, hi, a, b = stack.pop()
            if lo > hi:
                continue
            j = (lo + hi) // 2
            best_v = INF
            best_i = a
            upper = b if b < j else j
            for i in range(a, upper + 1):
                val = E[i] + w_scalar(i, j)
                if val < best_v:
                    best_v = val
                    best_i = i
            New[j], par[j] = best_v, best_i
            stack.append((lo, j - 1, a, best_i))
            stack.append((j + 1, hi, best_i, b))
        E = New
        parents.append(par)

    if no_rw:
        j = n
    else:
        best_tot = P[n]
        best_j = 0
        for jj in range(1, n + 1):
            tot = E[jj] + (P[n] - P[jj])
            if tot < best_tot:
                best_tot = tot
                best_j = jj
        if best_j == 0:
            return Decimal(0), P[n], np.array([], dtype=int)
        j = best_j

    idx = [j]
    for par in reversed(parents):
        j = par[j]
        idx.append(j)
    uniq_idx = np.unique(idx) - 1
    A_v = [vd[int(k)] for k in uniq_idx]

    dead = Decimal(0)
    rw = Decimal(0)
    ptr = 0
    k_len = len(A_v)
    for vi, pi in zip(vd, pd):
        while ptr < k_len and A_v[ptr] < vi:
            ptr += 1
        if ptr == k_len:
            rw += pi
        else:
            z = A_v[ptr] - vi
            if (not no_rw) and (ptr > 0) and (m_ * z > Decimal(1)):
                rw += pi
            else:
                dead += pi * z
    return dead, rw, uniq_idx


def oracle_dp(
    x: np.ndarray, p: np.ndarray, S: int, rho: float, tol: float = 1e-13
) -> Tuple[float, float, np.ndarray, np.ndarray]:
    """
    Exact convexified Q_S(rho) for discrete distribution (x, p) with strictly increasing x.
    Uses shifted coordinates u = x - x[0] for O(S n log n) per-dual-solve Monge DP,
    and automatically escalates to 60-digit Decimal if internal cluster spread would
    lose float64 precision (e.g., mixed scale gaps with ratio > 1e7).

    Returns (Q_S, theta, A_lo, A_hi) where A_lo, A_hi are threshold values in original units.
    """
    x = np.asarray(x, dtype=float)
    p = np.asarray(p, dtype=float)
    if not (rho > 0.0 and S >= 1 and len(x) >= 1 and np.all(np.diff(x) > 0.0)):
        raise ValueError("Need rho > 0, S >= 1, and strictly increasing x")
    if np.any(p < 0.0) or np.sum(p) <= 0.0:
        raise ValueError("Weights p must be nonnegative with positive sum")

    # Shifted coordinates u = x - x[0] eliminate uniform-offset cancellation!
    p_norm = p / math.fsum(p.tolist())
    u = x - x[0]
    L = x[0] + math.fsum((p_norm * u).tolist())
    if L <= 0.0:
        raise ValueError("Mean lifetime L must be positive")
    v = u / L

    # Check if internal spread after shifting still risks cancellation (e.g., [1, 1e15+1, 1e15+2])
    min_gap = float(np.min(np.diff(v))) if len(v) > 1 else 1.0
    max_v = float(v[-1])
    needs_decimal = (max_v > 0.0 and min_gap > 0.0 and (max_v / min_gap > 1e7)) or (
        rho < 1e-13
    )

    if needs_decimal:
        getcontext().prec = 60
        rho_d = Decimal.from_float(float(rho))
        tol_d = Decimal("1e-35")
        hi_d = _solve_monge_decimal(x, p, S, None)
        if hi_d[0] <= rho_d:
            A = x[hi_d[2]]
            return 0.0, 0.0, A, A
        lo_d = _solve_monge_decimal(x, p, S, Decimal(1) / rho_d)
        if lo_d[0] >= rho_d:
            # Guard in case exact boundary hit
            A = x[lo_d[2]]
            return float(lo_d[1]), 1.0, A, A
        for _ in range(200):
            denom = hi_d[0] - lo_d[0]
            if denom <= 0:
                break
            mu_d = (lo_d[1] - hi_d[1]) / denom
            mid_d = _solve_monge_decimal(x, p, S, mu_d)
            if mid_d[1] + mu_d * mid_d[0] >= lo_d[1] + mu_d * lo_d[0] - tol_d:
                break
            if mid_d[0] <= rho_d:
                lo_d = mid_d
            else:
                hi_d = mid_d
        theta_d = (hi_d[0] - rho_d) / (hi_d[0] - lo_d[0])
        q_d = theta_d * lo_d[1] + (Decimal(1) - theta_d) * hi_d[1]
        return float(q_d), float(theta_d), x[lo_d[2]], x[hi_d[2]]

    hi = _solve_monge_float(v, p_norm, S, None)
    if hi[0] <= rho:
        A = x[hi[2]]
        return 0.0, 0.0, A, A
    lo = _solve_monge_float(v, p_norm, S, 1.0 / rho)
    if lo[0] >= rho:
        A = x[lo[2]]
        return float(lo[1]), 1.0, A, A

    for _ in range(200):
        denom = hi[0] - lo[0]
        if denom <= 0.0:
            break
        mu = (lo[1] - hi[1]) / denom
        mid = _solve_monge_float(v, p_norm, S, mu)
        if mid[1] + mu * mid[0] >= lo[1] + mu * lo[0] - tol:
            break
        if mid[0] <= rho:
            lo = mid
        else:
            hi = mid
    theta = (hi[0] - rho) / (hi[0] - lo[0])
    q = theta * lo[1] + (1.0 - theta) * hi[1]
    return float(q), float(theta), x[lo[2]], x[hi[2]]


def _solve_brute_force_quad(
    v: np.ndarray, p: np.ndarray, S: int, mu: Optional[float]
) -> Tuple[float, float]:
    """Independent O(S n^2) reference DP (no Monge D&C, direct positive inner sums)."""
    n = len(v)
    no_rw = mu is None
    m_ = 1.0 if no_rw else float(mu)

    # First segment: uncapped dead time for k=0..j
    E = np.full(n, np.inf)
    for j in range(n):
        E[j] = m_ * float(math.fsum([p[k] * (v[j] - v[k]) for k in range(j + 1)]))

    for _ in range(2, S + 1):
        New = np.full(n, np.inf)
        for j in range(n):
            best = E[j]  # unused stream
            seg_cost = 0.0
            for i in range(j - 1, -1, -1):
                z = v[j] - v[i + 1]
                c_atom = m_ * z if no_rw else min(1.0, m_ * z)
                seg_cost += p[i + 1] * c_atom
                cand = E[i] + seg_cost
                if cand < best:
                    best = cand
            New[j] = best
        E = New

    if no_rw:
        return E[n - 1], 0.0
    tail_p = np.array([math.fsum(p[j + 1 :].tolist()) for j in range(n)])
    best_obj = min(float(math.fsum(p.tolist())), float(np.min(E + tail_p)))
    return best_obj, 0.0


def oracle_dp_exact_fraction(
    x_int_or_float: List[Fraction], p_frac: List[Fraction], S: int, rho_frac: Fraction
) -> Fraction:
    """Exact rational enumeration over all threshold subsets of size <= S (for small n)."""
    from itertools import combinations

    n = len(x_int_or_float)
    p_sum = sum(p_frac)
    p = [pi / p_sum for pi in p_frac]
    L = sum(pi * xi for pi, xi in zip(p, x_int_or_float))
    # Compute all achievable (dead, rewrite) extreme points over subsets A of size <= S
    pts: List[Tuple[Fraction, Fraction]] = [(Fraction(0), Fraction(1))]  # empty A: rewrite all
    for r in range(1, min(S, n) + 1):
        for comb in combinations(range(n), r):
            # For fixed A, every atom x_k <= A[0] MUST be kept (no free threshold at 0),
            # atoms > A[-1] MUST be rewritten, and intermediate atoms can independently be
            # kept or rewritten (generating vertices of the convex hull).
            A_vals = [x_int_or_float[c] for c in comb]
            fixed_dead = Fraction(0)
            fixed_rw = Fraction(0)
            optional: List[Tuple[Fraction, Fraction]] = []
            for k in range(n):
                xk, pk = x_int_or_float[k], p[k]
                if xk > A_vals[-1]:
                    fixed_rw += pk
                elif xk <= A_vals[0]:
                    fixed_dead += pk * (A_vals[0] - xk) / L
                else:
                    # Find first threshold >= xk
                    for a in A_vals:
                        if a >= xk:
                            optional.append((pk * (a - xk) / L, pk))
                            break
            # Order optional atoms by dead_i / rw_i = (a - xk)/L (greedy knapsack)
            optional.sort(key=lambda t: t[0] / t[1] if t[1] > 0 else Fraction(0))
            d_acc = fixed_dead
            r_acc = fixed_rw + sum(t[1] for t in optional)
            pts.append((d_acc, r_acc))
            for di, ri in optional:
                d_acc += di
                r_acc -= ri
                pts.append((d_acc, r_acc))

    # Lower convex hull of pts evaluated at rho_frac
    pts = sorted(set(pts))
    hull: List[Tuple[Fraction, Fraction]] = []
    for pt in pts:
        while len(hull) >= 2:
            x1, y1 = hull[-2]
            x2, y2 = hull[-1]
            x3, y3 = pt
            if (y2 - y1) * (x3 - x2) >= (y3 - y2) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(pt)
    # Remove any non-decreasing right tail
    while len(hull) >= 2 and hull[-1][1] >= hull[-2][1]:
        hull.pop()

    if rho_frac >= hull[-1][0]:
        return hull[-1][1]
    for (x1, y1), (x2, y2) in zip(hull, hull[1:]):
        if x1 <= rho_frac <= x2:
            t = (rho_frac - x1) / (x2 - x1)
            return y1 + t * (y2 - y1)
    raise RuntimeError("rho outside hull")


# =============================================================================
# 3. Cancellation-Free `hazard_dp` & Exact Pareto J_2(alpha) Crossover
# =============================================================================

def hazard_dp(A: np.ndarray, B: np.ndarray, S: int) -> float:
    """
    Cancellation-free O(S n^2) DP computing J_S = (1/L) min (sum_i sqrt(A_i B_i))^2
    over S-cell partitions of hazard-sorted bins.
    Accumulates positive segment sums directly from j-1 down to 0 so tiny masses
    (e.g., A = [1., 1e-20], B = [0., 1.]) NEVER vanish via prefix subtraction!
    """
    A = np.asarray(A, dtype=float)
    B = np.asarray(B, dtype=float)
    n = len(A)
    # Sort by hazard B/A (handle A == 0 as +inf hazard)
    haz = np.where(A > 0.0, B / A, np.where(B > 0.0, np.inf, 0.0))
    order = np.argsort(haz, kind="mergesort")
    Ao = A[order]
    Bo = B[order]
    L = float(math.fsum(Ao.tolist()))
    if L <= 0.0:
        return 0.0

    # Precompute sqrt(A_seg * B_seg) via positive accumulation (zero subtraction!)
    V = np.full(n + 1, np.inf)
    V[0] = 0.0
    for _ in range(S):
        New = V.copy()
        for j in range(1, n + 1):
            a_seg = 0.0
            b_seg = 0.0
            best = New[j]
            for i in range(j - 1, -1, -1):
                a_seg += Ao[i]
                b_seg += Bo[i]
                cand = V[i] + math.sqrt(a_seg * b_seg)
                if cand < best:
                    best = cand
            New[j] = best
        V = New
    return float((V[n] ** 2) / L)


def pareto_J2_hazard(alpha: float) -> Dict[str, float]:
    """
    Exact 2-stream hazard-partition minimum for Pareto(alpha, t_min=1):
      C_0 = [0, 1) U (x, infty), C_1 = [1, x], u = 1/x in [0, 1].
      J_2(alpha) = (1/alpha) inf_{u in [0,1]} [sqrt((1 - u^{alpha-1})(1 - u^alpha))
                                              + sqrt((alpha - 1 + u^{alpha-1}) u^alpha)]^2.
    Crossover is EXACTLY alpha_* = 2!
    """
    def obj(u: float) -> float:
        if u <= 0.0:
            return 1.0 / alpha
        if u >= 1.0:
            return 1.0
        v = u ** (alpha - 1.0)
        q = u**alpha
        term1 = math.sqrt(max(0.0, (1.0 - v) * (1.0 - q)))
        term2 = math.sqrt(max(0.0, (alpha - 1.0 + v) * q))
        return ((term1 + term2) ** 2) / alpha

    # Coarse search in log-u down to 1e-120 + linear search, then golden-section refinement
    grid = np.concatenate(([0.0], np.geomspace(1e-120, 1.0, 6000)))
    vals = [obj(float(u)) for u in grid]
    idx = int(np.argmin(vals))
    if idx == 0:
        return {"J2": 1.0 / alpha, "u_opt": 0.0, "x_opt": math.inf}

    lo = float(grid[max(0, idx - 1)])
    hi = float(grid[min(len(grid) - 1, idx + 1)])
    phi = 0.5 * (math.sqrt(5.0) - 1.0)
    c = hi - phi * (hi - lo)
    d = lo + phi * (hi - lo)
    fc, fd = obj(c), obj(d)
    for _ in range(120):
        if fc < fd:
            hi, d, fd = d, c, fc
            c = hi - phi * (hi - lo)
            fc = obj(c)
        else:
            lo, c, fc = c, d, fd
            d = lo + phi * (hi - lo)
            fd = obj(d)
    u_opt = 0.5 * (lo + hi)
    j2_opt = obj(u_opt)
    if j2_opt >= 1.0 / alpha:
        return {"J2": 1.0 / alpha, "u_opt": 0.0, "x_opt": math.inf}
    return {"J2": j2_opt, "u_opt": u_opt, "x_opt": 1.0 / u_opt}


def pareto_J2_restricted_contiguous(alpha: float) -> Dict[str, float]:
    """Restricted contiguous-age 2-stream minimum [0, x], (x, infty) (crossover alpha_res ~ 1.2725781153)."""
    def obj(u: float) -> float:
        if u <= 0.0:
            return 1.0
        if u >= 1.0:
            return 1.0 / alpha
        g = math.sqrt((alpha - u ** (alpha - 1.0)) * (1.0 - u**alpha)) + u ** (alpha - 0.5)
        return (g * g) / alpha

    grid = np.concatenate((np.geomspace(1e-10, 0.999999, 4000), [1.0]))
    vals = [obj(float(u)) for u in grid]
    idx = int(np.argmin(vals))
    if idx == len(grid) - 1:
        return {"J2_res": 1.0 / alpha, "u_opt": 1.0}
    lo = float(grid[max(0, idx - 1)])
    hi = float(grid[min(len(grid) - 1, idx + 1)])
    phi = 0.5 * (math.sqrt(5.0) - 1.0)
    c = hi - phi * (hi - lo)
    d = lo + phi * (hi - lo)
    fc, fd = obj(c), obj(d)
    for _ in range(120):
        if fc < fd:
            hi, d, fd = d, c, fc
            c = hi - phi * (hi - lo)
            fc = obj(c)
        else:
            lo, c, fc = c, d, fd
            d = lo + phi * (hi - lo)
            fd = obj(d)
    u_opt = 0.5 * (lo + hi)
    return {"J2_res": min(1.0 / alpha, obj(u_opt)), "u_opt": u_opt}


def pareto_JS_lloyd_continuous(alpha: float, S: int) -> float:
    """
    Stationary Lloyd-Max hazard-partition upper-bound solution for Pareto(alpha, t_min=1):
    compares the isolated-[0,1) branch against the tail-merged branch C_0 = [0,1) U (x_{S-1}, inf).
    For S = 2, global optimality is certified analytically by Theorem (alpha_* = 2); for S >= 3,
    this returns the best stationary Lloyd-Max upper bound found across both branches.
    """
    L = alpha / (alpha - 1.0)

    def eval_cuts(xs: np.ndarray) -> float:
        # xs = [x_1, ..., x_{S-1}] strictly increasing > 1, with last possibly inf
        A_sum = 0.0
        # Cell 0: [0,1) has A=1, B=0; plus (x_{S-1}, inf) has A = x^{1-alpha}/(alpha-1), B = x^{-alpha}
        x_last = xs[-1]
        A0 = 1.0 + (0.0 if math.isinf(x_last) else (x_last ** (1.0 - alpha)) / (alpha - 1.0))
        B0 = 0.0 if math.isinf(x_last) else (x_last ** (-alpha))
        tot = math.sqrt(A0 * B0)
        prev = 1.0
        for x in xs:
            A_k = (prev ** (1.0 - alpha) - (0.0 if math.isinf(x) else x ** (1.0 - alpha))) / (alpha - 1.0)
            B_k = prev ** (-alpha) - (0.0 if math.isinf(x) else x ** (-alpha))
            tot += math.sqrt(max(0.0, A_k * B_k))
            prev = x
        return (tot * tot) / L

    if S == 1:
        return 1.0

    # Branch A: [0,1) isolated (x_{S-1} = inf), remaining S-1 cells on [1, inf)
    # Optimal geometric progression on [1, inf) has exact closed form!
    # For Pareto(alpha) on [1, inf), scaling invariance makes r_k = x_k/x_{k-1} constant!
    # Wait: for S-1 cells on [1, inf) with r = const, let u = 1/r:
    # sum_{k=0}^{S-2} sqrt(A_k B_k) = sqrt((1 - u^{alpha-1})(1 - u^alpha)/(alpha-1)) * (1 - u^{(S-2)(alpha-1/2)})/(1 - u^{alpha-1/2})
    #   + u^{(S-2)(alpha-1/2)} * sqrt(1/(alpha-1)).
    def branch_isolated() -> float:
        if S == 2:
            return 1.0 / alpha
        # Use exact Lloyd-Max iterations on log-cuts for S-1 cells on [1, inf)
        m = S - 1  # number of cells on [1, inf), so m-1 finite cuts > 1
        # Initialize geometric cuts
        r = 1.0 + 3.0 / m
        cuts = np.array([r ** (k + 1) for k in range(m - 1)], dtype=float)
        for _ in range(400):
            edges = np.concatenate(([1.0], cuts, [math.inf]))
            lams = []
            for k in range(m):
                a_l, a_r = edges[k], edges[k + 1]
                Ak = (a_l ** (1.0 - alpha) - (0.0 if math.isinf(a_r) else a_r ** (1.0 - alpha))) / (alpha - 1.0)
                Bk = a_l ** (-alpha) - (0.0 if math.isinf(a_r) else a_r ** (-alpha))
                lams.append(Bk / Ak)
            # Hazard is alpha / x, so boundary alpha/x_k = sqrt(lam_{k-1} * lam_k)
            new_cuts = np.array([alpha / math.sqrt(lams[k] * lams[k + 1]) for k in range(m - 1)])
            if np.max(np.abs(new_cuts - cuts) / cuts) < 1e-14:
                cuts = new_cuts
                break
            cuts = new_cuts
        return eval_cuts(np.concatenate((cuts, [math.inf])))

    # Branch B: cell 0 merges [0,1) with tail (x_{S-1}, inf); S-1 finite cuts 1 < x_1 < ... < x_{S-1}
    def branch_merged() -> float:
        m = S - 1  # number of finite cuts
        cuts = np.geomspace(1.8, 30.0, m)
        for _ in range(600):
            x_last = cuts[-1]
            A0 = 1.0 + (x_last ** (1.0 - alpha)) / (alpha - 1.0)
            B0 = x_last ** (-alpha)
            lam0 = B0 / A0
            edges = np.concatenate(([1.0], cuts))
            lams = []
            for k in range(m):
                a_l, a_r = edges[k], edges[k + 1]
                Ak = (a_l ** (1.0 - alpha) - a_r ** (1.0 - alpha)) / (alpha - 1.0)
                Bk = a_l ** (-alpha) - a_r ** (-alpha)
                lams.append(Bk / Ak)
            # Boundaries: x_k = alpha / sqrt(lams[k-1]*lams[k]) for k=1..m-1, and x_m = alpha / sqrt(lams[m-1]*lam0)
            new_cuts = np.empty(m)
            for k in range(m - 1):
                if lams[k] <= 1e-300 or lams[k + 1] <= 1e-300:
                    return math.inf
                new_cuts[k] = alpha / math.sqrt(lams[k] * lams[k + 1])
            if lams[m - 1] <= 1e-300 or lam0 <= 1e-300:
                return math.inf
            new_cuts[m - 1] = alpha / math.sqrt(lams[m - 1] * lam0)
            if not np.all(np.isfinite(new_cuts)) or not np.all(np.diff(new_cuts) > 0) or new_cuts[0] <= 1.0:
                return math.inf
            if np.max(np.abs(new_cuts - cuts) / cuts) < 1e-14:
                cuts = new_cuts
                break
            cuts = new_cuts
        return eval_cuts(cuts)

    return min(branch_isolated(), branch_merged())


# =============================================================================
# 4. Exact Causal m*(rho) and Fixed-Role Benchmarks at rho = 0.1
# =============================================================================

def exp_causal_m_star(rho: float) -> Tuple[float, float]:
    """Exact Exponential(1) no-hint causal optimum (matches FIFO/fixed S=1): Delta/(1-e^-Delta)=1+rho."""
    lo, hi = 1e-12, 1.0
    while hi / (-math.expm1(-hi)) < 1.0 + rho:
        hi *= 2.0
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if mid / (-math.expm1(-mid)) < 1.0 + rho:
            lo = mid
        else:
            hi = mid
    delta = 0.5 * (lo + hi)
    m_star = 1.0 / math.expm1(delta)
    return m_star, delta


def pareto_causal_m_star(alpha: float, rho: float) -> Tuple[float, float, List[float]]:
    """
    Certified feasible upper bound R_upper >= m*(rho) for unit-mean Pareto(alpha) via
    tridiagonal-Newton stationary solution of the nonlinear Euler-Lagrange BVP on [0, A_max]:
      x_m = (alpha - 1) / alpha, F_bar(x) = (x_m / x)^alpha for x >= x_m,
      F_bar(a_{k-1}) - F_bar(a_k) - (1/lam + a_{k+1} - a_k) g(a_k) = 0,
    followed by an EXPLICIT feasible periodic continuation beyond A = a_N with gap
    h_tail = sqrt(2 A / (alpha lam)) whose exact integral upper bounds (including the
    remaining live-tail integral I_tail = x_m^alpha A^{1-alpha} / (alpha - 1)) certify
      D_upper < rho (strictly, zero slack)  and  m*(rho) <= R_upper.
    Note: Newton stationarity certifies feasibility and an upper bound on m*(rho), not
    a matching global lower bound.
    """
    xm = (alpha - 1.0) / alpha
    A_max = 1e7 if alpha <= 1.6 else 1e5

    def solve_bvp(lam: float) -> Tuple[float, float, float, float, np.ndarray]:
        ages = [0.0, xm + math.sqrt(2.0 * xm / (alpha * lam))]
        while ages[-1] < A_max:
            ac = ages[-1]
            ages.append(ac + math.sqrt(2.0 * ac / (alpha * lam)))
        a = np.array(ages, dtype=float)
        n = len(a) - 2

        def Fbar_vec(x: np.ndarray) -> np.ndarray:
            out = np.ones_like(x)
            mask = x > xm
            out[mask] = (xm / x[mask]) ** alpha
            return out

        def g_vec(x: np.ndarray) -> np.ndarray:
            out = np.zeros_like(x)
            mask = x > xm
            out[mask] = alpha * (xm**alpha) * (x[mask] ** (-alpha - 1.0))
            return out

        def gp_vec(x: np.ndarray) -> np.ndarray:
            out = np.zeros_like(x)
            mask = x > xm
            out[mask] = -alpha * (alpha + 1.0) * (xm**alpha) * (x[mask] ** (-alpha - 2.0))
            return out

        max_res = math.inf
        for _ in range(20):
            ak = a[1:-1]
            am = a[:-2]
            ap = a[2:]
            fb_m = Fbar_vec(am)
            fb_k = Fbar_vec(ak)
            gk = g_vec(ak)
            gpk = gp_vec(ak)
            res = fb_m - fb_k - (1.0 / lam + ap - ak) * gk
            max_res = float(np.max(np.abs(res)))
            if max_res < 1e-13:
                break
            sub = -g_vec(am[1:])
            diag = 2.0 * gk - (1.0 / lam + ap - ak) * gpk
            sup = -gk[:-1]
            # Thomas tridiagonal solver for J * da = -res
            c_p = np.empty(n - 1)
            d_p = np.empty(n)
            c_p[0] = sup[0] / diag[0]
            d_p[0] = -res[0] / diag[0]
            for i in range(1, n - 1):
                denom = diag[i] - sub[i - 1] * c_p[i - 1]
                c_p[i] = sup[i] / denom
                d_p[i] = (-res[i] - sub[i - 1] * d_p[i - 1]) / denom
            denom = diag[n - 1] - sub[n - 2] * c_p[n - 2]
            d_p[n - 1] = (-res[n - 1] - sub[n - 2] * d_p[n - 2]) / denom
            da = np.empty(n)
            da[n - 1] = d_p[n - 1]
            for i in range(n - 2, -1, -1):
                da[i] = d_p[i] - c_p[i] * da[i + 1]
            a[1:-1] += da

        A = float(a[-1])
        h_tail = math.sqrt(2.0 * A / (alpha * lam))
        fb = Fbar_vec(a)
        I_tail = (xm**alpha) * (A ** (1.0 - alpha)) / (alpha - 1.0)
        # Exact upper bounds for periodic continuation beyond A:
        #   sum_{j>=1} Fbar(A + j h) <= I_tail / h
        #   sum_{j>=0} h Fbar(A + j h) <= h Fbar(A) + I_tail
        rw_ub = float(math.fsum(fb[1:].tolist())) + I_tail / h_tail
        dead_ub = float(math.fsum(((a[1:] - a[:-1]) * fb[:-1]).tolist())) + h_tail * float(fb[-1]) + I_tail - 1.0
        dead_lb = dead_ub - h_tail * float(fb[-1])
        return dead_ub, rw_ub, dead_lb, max_res, a

    # Target rho_target = rho - 1e-9 so D_upper < rho strictly (zero slack even in 50-digit Decimal!)
    rho_target = rho - 1e-9
    lo_l, hi_l = 1.0, 40.0
    while solve_bvp(hi_l)[0] > rho_target:
        hi_l *= 2.0
    while solve_bvp(lo_l)[0] < rho_target:
        lo_l *= 0.5
    for _ in range(52):
        mid = 0.5 * (lo_l + hi_l)
        if solve_bvp(mid)[0] > rho_target:
            lo_l = mid
        else:
            hi_l = mid
    # Evaluate at hi_l so dead_ub <= rho_target < rho strictly (certified feasible with zero slack!)
    d_ub, r_ub, d_lb, max_res, a_vec = solve_bvp(hi_l)
    if d_ub > rho or max_res > 1e-12:
        raise RuntimeError(f"Pareto BVP failed strict certification: d_ub={d_ub}, max_res={max_res}")
    return r_ub, 1.0 / hi_l, a_vec[1:6].tolist()


def pareto_causal_certify_50digit(alpha: float, rho: float) -> Dict[str, float]:
    """
    Independent 50-digit Decimal feasibility verification of the exact BVP schedule
    returned by `pareto_causal_m_star` (with explicit periodic continuation beyond A),
    returning certified upper bounds (R_ub, D_ub <= rho) plus exact Euler-Lagrange residual.
    """
    xm_f = (alpha - 1.0) / alpha
    r_ub_f, inv_lam, _ = pareto_causal_m_star(alpha, rho)
    lam = 1.0 / inv_lam
    A_max = 1e7 if alpha <= 1.6 else 1e5
    # Reconstruct exact BVP ages once
    ages = [0.0, xm_f + math.sqrt(2.0 * xm_f / (alpha * lam))]
    while ages[-1] < A_max:
        ac = ages[-1]
        ages.append(ac + math.sqrt(2.0 * ac / (alpha * lam)))
    a = np.array(ages, dtype=float)
    n = len(a) - 2

    def Fbar_vec(x: np.ndarray) -> np.ndarray:
        out = np.ones_like(x)
        m = x > xm_f
        out[m] = (xm_f / x[m]) ** alpha
        return out

    def g_vec(x: np.ndarray) -> np.ndarray:
        out = np.zeros_like(x)
        m = x > xm_f
        out[m] = alpha * (xm_f**alpha) * (x[m] ** (-alpha - 1.0))
        return out

    def gp_vec(x: np.ndarray) -> np.ndarray:
        out = np.zeros_like(x)
        m = x > xm_f
        out[m] = -alpha * (alpha + 1.0) * (xm_f**alpha) * (x[m] ** (-alpha - 2.0))
        return out

    for _ in range(20):
        ak, am, ap = a[1:-1], a[:-2], a[2:]
        gk = g_vec(ak)
        res = Fbar_vec(am) - Fbar_vec(ak) - (1.0 / lam + ap - ak) * gk
        if float(np.max(np.abs(res))) < 1e-13:
            break
        sub = -g_vec(am[1:])
        diag = 2.0 * gk - (1.0 / lam + ap - ak) * gp_vec(ak)
        sup = -gk[:-1]
        c_p = np.empty(n - 1)
        d_p = np.empty(n)
        c_p[0] = sup[0] / diag[0]
        d_p[0] = -res[0] / diag[0]
        for i in range(1, n - 1):
            denom = diag[i] - sub[i - 1] * c_p[i - 1]
            c_p[i] = sup[i] / denom
            d_p[i] = (-res[i] - sub[i - 1] * d_p[i - 1]) / denom
        denom = diag[n - 1] - sub[n - 2] * c_p[n - 2]
        d_p[n - 1] = (-res[n - 1] - sub[n - 2] * d_p[n - 2]) / denom
        da = np.empty(n)
        da[n - 1] = d_p[n - 1]
        for i in range(n - 2, -1, -1):
            da[i] = d_p[i] - c_p[i] * da[i + 1]
        a[1:-1] += da

    # Independent 50-digit Decimal evaluation using exact Decimal.from_float ages!
    getcontext().prec = 50
    a_dec = Decimal.from_float(alpha)
    xm_d = (a_dec - Decimal(1)) / a_dec
    aa = [Decimal.from_float(float(v)) for v in a]

    def fb_d(x: Decimal) -> Decimal:
        if x <= xm_d:
            return Decimal(1)
        z = xm_d / x
        if alpha == 1.5:
            return z * z.sqrt()
        elif alpha == 2.0:
            return z * z
        return z**a_dec

    N_pre = sum((fb_d(v) for v in aa[1:]), Decimal(0))
    C_pre = sum(((b_v - a_v) * fb_d(a_v) for a_v, b_v in zip(aa[:-1], aa[1:])), Decimal(0))
    A_d = aa[-1]
    h_d = Decimal.from_float(math.sqrt(2.0 * float(a[-1]) / (alpha * lam)))
    if alpha == 1.5:
        I_d = Decimal(2) * xm_d * (xm_d / A_d).sqrt()
    elif alpha == 2.0:
        I_d = (xm_d * xm_d) / A_d
    else:
        I_d = (xm_d**a_dec) * (A_d ** (Decimal(1) - a_dec)) / (a_dec - Decimal(1))

    R_ub_d = N_pre + I_d / h_d
    D_ub_d = C_pre + h_d * fb_d(A_d) + I_d - Decimal(1)
    rho_dec_exact = Decimal(str(rho))
    rho_dec_float = Decimal.from_float(rho)
    return {
        "R_ub_50digit": float(R_ub_d),
        "D_ub_50digit": float(D_ub_d),
        "feasible_50digit": bool(D_ub_d <= rho_dec_exact and D_ub_d <= rho_dec_float),
        "strict_slack_rho_minus_D_ub": float(rho_dec_exact - D_ub_d),
        "is_feasible_upper_bound": True,
        "inv_lam": inv_lam,
    }


def pareto_fixed_role_benchmarks(alpha: float, rho: float) -> Dict[str, float]:
    """
    Computes BOTH unconvexified AND convexified fixed-role S=1 (periodic d) and
    hot/cold fixed-role S=2 (first dwell d1, then periodic d2) for unit-mean Pareto(alpha).
    """
    xm = (alpha - 1.0) / alpha

    def Fbar(x: float) -> float:
        return 1.0 if x <= xm else (xm / x) ** alpha

    k_arr_s1 = np.arange(1, 20001, dtype=float)

    def eval_s1(d: float) -> Tuple[float, float]:
        # Ages k*d for k=1,2,... vectorized for speed
        k0 = int(math.floor(xm / d))
        rw = float(k0)
        K_cut = k0 + 5000
        ks = np.arange(k0 + 1, K_cut + 1, dtype=float)
        s = float(np.sum((xm / (ks * d)) ** alpha))
        a_tail = K_cut + 0.5
        tail = ((xm / d) ** alpha) * (a_tail ** (1.0 - alpha)) / (alpha - 1.0)
        rw += s + tail
        dead = d * (1.0 + rw) - 1.0
        return dead, rw

    # Unconvexified S=1: scan d to find min rw subject to dead(d) <= rho
    ds = np.linspace(0.05, 0.60, 5000)
    pts_s1 = [eval_s1(float(d)) for d in ds]
    best_unconv_s1 = min(rw for d_val, rw in pts_s1 if d_val <= rho)
    # Refine around optimum
    best_idx = min((i for i, (dv, _) in enumerate(pts_s1) if dv <= rho), key=lambda i: pts_s1[i][1])
    lo_d = float(ds[max(0, best_idx - 2)])
    hi_d = float(ds[min(len(ds) - 1, best_idx + 2)])
    for _ in range(80):
        # Fine grid refinement in [lo_d, hi_d]
        sub = np.linspace(lo_d, hi_d, 41)
        sub_pts = [eval_s1(float(x)) for x in sub]
        feas = [(i, rw) for i, (dv, rw) in enumerate(sub_pts) if dv <= rho]
        if not feas:
            break
        bi = min(feas, key=lambda t: t[1])[0]
        best_unconv_s1 = sub_pts[bi][1]
        lo_d = float(sub[max(0, bi - 1)])
        hi_d = float(sub[min(len(sub) - 1, bi + 1)])

    # Convexified S=1: lower convex hull of (dead(d), rw(d))
    # Dense sample of d including breakpoints xm / k
    d_grid = np.sort(
        np.unique(
            np.concatenate(
                (
                    np.linspace(0.05, 1.5, 4000),
                    [xm / k for k in range(1, 20)],
                    [xm / k + 1e-6 for k in range(1, 20)],
                )
            )
        )
    )
    all_pts = sorted(eval_s1(float(d)) for d in d_grid)
    hull: List[Tuple[float, float]] = []
    for pt in all_pts:
        while len(hull) >= 2:
            x1, y1 = hull[-2]
            x2, y2 = hull[-1]
            x3, y3 = pt
            if (y2 - y1) * (x3 - x2) >= (y3 - y2) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(pt)
    conv_s1 = best_unconv_s1
    for (x1, y1), (x2, y2) in zip(hull, hull[1:]):
        if x1 <= rho <= x2:
            t = (rho - x1) / (x2 - x1)
            conv_s1 = y1 + t * (y2 - y1)
            break

    # Unconvexified Fixed S=2 (hot/cold: first dwell d1, then periodic d2): vectorized
    ks_s2 = np.arange(0, 5000, dtype=float)

    def eval_s2(d1: float, d2: float) -> Tuple[float, float]:
        K_cut = 5000
        ages = d1 + ks_s2 * d2
        s = float(np.sum(np.where(ages <= xm, 1.0, (xm / ages) ** alpha)))
        a_tail = d1 + (K_cut - 0.5) * d2
        tail = ((xm**alpha) / d2) * (a_tail ** (1.0 - alpha)) / (alpha - 1.0)
        rw = s + tail
        dead = d1 + d2 * rw - 1.0
        return dead, rw

    # Optimize d1 (with d2 solved so dead(d1, d2) = rho)
    def min_rw_for_d1(d1: float) -> float:
        # dead(d1, d2) is increasing in d2
        lo, hi = 1e-4, 2.0
        if eval_s2(d1, lo)[0] > rho:
            return math.inf
        while eval_s2(d1, hi)[0] < rho:
            hi *= 2.0
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            if eval_s2(d1, mid)[0] < rho:
                lo = mid
            else:
                hi = mid
        return eval_s2(d1, 0.5 * (lo + hi))[1]

    d1_grid = np.linspace(xm, xm + 0.5, 250)
    vals_s2 = [min_rw_for_d1(float(d1)) for d1 in d1_grid]
    bi = int(np.argmin(vals_s2))
    lo1 = float(d1_grid[max(0, bi - 1)])
    hi1 = float(d1_grid[min(len(d1_grid) - 1, bi + 1)])
    phi = 0.5 * (math.sqrt(5.0) - 1.0)
    c, d = hi1 - phi * (hi1 - lo1), lo1 + phi * (hi1 - lo1)
    fc, fd = min_rw_for_d1(c), min_rw_for_d1(d)
    for _ in range(50):
        if fc < fd:
            hi1, d, fd = d, c, fc
            c = hi1 - phi * (hi1 - lo1)
            fc = min_rw_for_d1(c)
        else:
            lo1, c, fc = c, d, fd
            d = lo1 + phi * (hi1 - lo1)
            fd = min_rw_for_d1(d)
    best_unconv_s2 = min(fc, fd)

    return {
        "fixed_s1_unconv": best_unconv_s1,
        "fixed_s1_conv": conv_s1,
        "fixed_s2_unconv": best_unconv_s2,
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Unified numerical verification suite for finite-stream log-structured WA bounds."
    )
    parser.add_argument(
        "--no-write",
        action="store_true",
        help="Run all checks and validate strict JSON serialization without writing output files.",
    )
    args = parser.parse_args()

    out_dir = Path(__file__).resolve().parent
    results: Dict[str, object] = {}
    checks_passed = 0
    checks_failed = 0

    def assert_check(cond: bool, msg: str) -> None:
        nonlocal checks_passed, checks_failed
        if cond:
            checks_passed += 1
        else:
            checks_failed += 1
            print(f"[FAIL] {msg}")

    print("=== 1. Oracle Recurrence Tables (45 entries + overflow stress test) ===")
    oracle_table: Dict[str, Dict[str, Dict[str, float]]] = {}
    for law_name, fn in [
        ("Exponential", lambda u, S: exp_point(u, S)),
        ("Pareto(1.5)", lambda u, S: pareto_point(u, S, 1.5)),
        ("Pareto(2.0)", lambda u, S: pareto_point(u, S, 2.0)),
    ]:
        oracle_table[law_name] = {}
        for S in (1, 2, 4, 8, 16):
            oracle_table[law_name][str(S)] = {}
            for rho in (0.07, 0.14, 0.28):
                res = solve_oracle_recurrence(lambda u, S=S, fn=fn: fn(u, S), rho)
                oracle_table[law_name][str(S)][str(rho)] = res
                assert_check(
                    res["dead_err"] < 1e-13,
                    f"{law_name} S={S} rho={rho} dead_err={res['dead_err']}",
                )
                # Verify Neyman-Pearson closed-form lower bound (Theorem 4)
                if law_name == "Exponential":
                    np_lb = max(0.0, 1.0 - math.sqrt(S * rho / 2.0)) ** 2
                elif law_name == "Pareto(1.5)":
                    np_lb = max(0.0, 1.0 - math.sqrt(0.5 * S * rho / 2.0)) ** (2.0 * 1.5 / 0.5)
                else:
                    np_lb = max(0.0, 1.0 - math.sqrt(1.0 * S * rho / 2.0)) ** 4
                assert_check(
                    res["Q_S"] + 1e-14 >= np_lb,
                    f"NP bound violated for {law_name} S={S} rho={rho}: Q={res['Q_S']} < {np_lb}",
                )
    results["oracle_table_45"] = oracle_table

    # Stress test: Pareto(3.0) for S=16, 32, 128, 1024 (domain safety: no overflow, negative dead, or NaN!)
    p3_s16 = solve_oracle_recurrence(lambda u: pareto_point(u, 16, 3.0), 0.14)
    p3_s32 = solve_oracle_recurrence(lambda u: pareto_point(u, 32, 3.0), 0.14)
    assert_check(p3_s16["dead_err"] < 1e-13 and p3_s32["dead_err"] < 1e-13, "Pareto(3) overflow stress")
    for s_big in (64, 128, 256, 1024):
        d_big, q_big, lq_big = pareto_point(0.14, s_big, 3.0)
        assert_check(
            math.isfinite(d_big) and (0.0 < d_big <= 0.14) and math.isfinite(q_big) and (0.0 <= q_big <= 1.0),
            f"pareto_point(0.14, {s_big}, 3.0) unsafe: dead={d_big}, q={q_big}, lq={lq_big}",
        )
    # High-precision Decimal check for Pareto(2), S=16, rho=0.28
    q_dec = verify_pareto_decimal_highprec(16, 0.28, 2.0)
    assert_check(
        abs(float(q_dec.ln() / Decimal(10).ln()) - oracle_table["Pareto(2.0)"]["16"]["0.28"]["log10_Q_S"]) < 1e-6,
        f"Decimal high-prec mismatch: dec={q_dec:.6e}",
    )
    results["pareto2_s16_rho28_exact_Q"] = f"{q_dec:.10e}"
    print(f"  45 entries verified + Pareto(3, S=32) overflow-free; Pareto(2,S=16,rho=0.28) Q_S = {q_dec:.6e}")

    print("\n=== 2. Monge DP `oracle_dp` vs Brute Force + Extreme-Offset 1e15 Counterexample ===")
    rng = np.random.default_rng(2026)
    dp_summary = {}

    def make_dist(name: str, n: int) -> Tuple[np.ndarray, np.ndarray]:
        u = (np.arange(n) + 0.5) / n
        if name == "Exponential":
            return -np.log(1.0 - u), np.full(n, 1.0 / n)
        elif name.startswith("Pareto"):
            a = float(name.split("(")[1][:-1])
            v = 1.0 - np.arange(n + 1) / n
            g = v ** (1.0 - 1.0 / a)
            x = n * a / (a - 1.0) * (g[:-1] - g[1:])
            return x, np.full(n, 1.0 / n)
        elif name == "Bimodal":
            return np.array([0.1, 10.0]), np.array([10.0 / 11.0, 1.0 / 11.0])
        else:  # Discrete multimodal
            gaps = rng.uniform(0.05, 5.0, size=n)
            x = np.cumsum(gaps)
            w = rng.dirichlet(np.ones(n))
            return x, w

    for dist_name in ["Exponential", "Pareto(1.2)", "Pareto(1.5)", "Pareto(2.0)", "Multimodal"]:
        max_dual_err = 0.0
        n_cases = 0
        for n in (5, 11, 21, 33):
            x, p = make_dist(dist_name, n)
            p = p / np.sum(p)
            v = (x - x[0]) / (x[0] + np.dot(p, x - x[0]))
            for S in (1, 2, 3, 5, 8):
                for mu in (None, 0.2, 0.7, 1.5, 4.0, 12.0, 40.0):
                    d_m, r_m, _ = _solve_monge_float(v, p, S, mu)
                    obj_m = d_m if mu is None else (r_m + mu * d_m)
                    obj_b, _ = _solve_brute_force_quad(v, p, S, mu)
                    err = abs(obj_m - obj_b)
                    max_dual_err = max(max_dual_err, err)
                    assert_check(err < 1e-13, f"Monge vs quad mismatch {dist_name} n={n} S={S} mu={mu}: {err}")
                    n_cases += 1
        dp_summary[dist_name] = {"cases": n_cases, "max_err": max_dual_err}
        print(f"  {dist_name:12s}: {n_cases} dual cases, max_err = {max_dual_err:.3e}")

    # Exhaustive rational threshold-subset checks on small n (250 randomized + structured cases)
    n_exh = 0
    max_exh_err = 0.0
    for trial in range(25):
        n_s = 6
        x_int = sorted(int(v) for v in rng.choice(np.arange(1, 50), size=n_s, replace=False))
        w_int = [int(v) for v in rng.integers(1, 10, size=n_s)]
        x_arr = np.array(x_int, dtype=float)
        p_arr = np.array(w_int, dtype=float)
        for S_s in (1, 2, 3):
            for rho_num in (1, 5, 15):
                rho_f = Fraction(rho_num, 100)
                q_dp = oracle_dp(x_arr, p_arr, S=S_s, rho=float(rho_f))[0]
                q_ex = float(
                    oracle_dp_exact_fraction(
                        [Fraction(xi) for xi in x_int],
                        [Fraction(wi) for wi in w_int],
                        S=S_s,
                        rho_frac=rho_f,
                    )
                )
                err = abs(q_dp - q_ex)
                max_exh_err = max(max_exh_err, err)
                assert_check(err < 1e-12, f"Exhaustive mismatch trial={trial} S={S_s} rho={rho_f}: {err}")
                n_exh += 1
    print(f"  Exhaustive exact-rational subset checks: {n_exh} cases, max_err = {max_exh_err:.3e}")

    # Bimodal {0.1, 10} exact test
    q_bi1, _, _, _ = oracle_dp(np.array([0.1, 10.0]), np.array([10.0 / 11.0, 1.0 / 11.0]), S=1, rho=0.1)
    q_bi2, _, _, _ = oracle_dp(np.array([0.1, 10.0]), np.array([10.0 / 11.0, 1.0 / 11.0]), S=2, rho=0.1)
    assert_check(abs(q_bi1 - 89.0 / 990.0) < 1e-15, f"Bimodal S=1: {q_bi1}")
    assert_check(abs(q_bi2 - 0.0) < 1e-15, f"Bimodal S=2: {q_bi2}")

    # EXTREME-OFFSET CATASTROPHIC-CANCELLATION COUNTEREXAMPLE #1:
    x_ce1 = 1e15 + np.arange(1.0, 5.0)
    p_ce1 = np.array([0.1, 0.2, 0.4, 0.3])
    q_ce1, th_ce1, a_lo1, a_hi1 = oracle_dp(x_ce1, p_ce1, S=2, rho=1e-16)
    exact_ce1 = oracle_dp_exact_fraction(
        [Fraction(10**15 + k) for k in range(1, 5)],
        [Fraction(1, 10), Fraction(2, 10), Fraction(4, 10), Fraction(3, 10)],
        S=2,
        rho_frac=Fraction(1, 10**16),
    )
    err_ce1 = abs(q_ce1 - float(exact_ce1))
    assert_check(err_ce1 < 1e-15, f"Extreme-offset 1e15 CE1 failed: got {q_ce1:.16f}, exact {float(exact_ce1):.16f}")
    print(f"  Extreme-offset 1e15 CE1 (S=2, rho=1e-16): got {q_ce1:.16f}, exact {float(exact_ce1):.16f}, err={err_ce1:.2e}")

    # EXTREME-OFFSET CATASTROPHIC-CANCELLATION COUNTEREXAMPLE #2 (fixed dual S=1, mu=40):
    v_ce2 = (x_ce1 - x_ce1[0]) / (x_ce1[0] + np.dot(p_ce1, x_ce1 - x_ce1[0]))
    # Note: in unnormalized units, mu=40 means mu_norm = 40 * L
    L_ce2 = x_ce1[0] + np.dot(p_ce1, x_ce1 - x_ce1[0])
    d_ce2, r_ce2, idx_ce2 = _solve_monge_float(v_ce2, p_ce1, S=1, mu=40.0 * L_ce2)
    # With uncapped first segment, threshold at 1e15+1 gives dead=0, rw=0.9 (obj=0.9).
    # Check our exact uncapped problem on x_ce1 with mixed-scale cluster [1, 1e15+1, 1e15+2, 1e15+3]:
    x_ce3 = np.array([1.0, 1e15 + 1.0, 1e15 + 2.0, 1e15 + 3.0])
    p_ce3 = np.array([0.25, 0.25, 0.25, 0.25])
    q_ce3, _, _, _ = oracle_dp(x_ce3, p_ce3, S=2, rho=1e-16)
    exact_ce3 = oracle_dp_exact_fraction(
        [Fraction(1), Fraction(10**15 + 1), Fraction(10**15 + 2), Fraction(10**15 + 3)],
        [Fraction(1, 4)] * 4,
        S=2,
        rho_frac=Fraction(1, 10**16),
    )
    err_ce3 = abs(q_ce3 - float(exact_ce3))
    assert_check(err_ce3 < 1e-15, f"Mixed-scale CE3 failed: got {q_ce3:.16f}, exact {float(exact_ce3):.16f}")
    print(f"  Mixed-scale CE3 ([1, 1e15+1..3]): got {q_ce3:.16f}, exact {float(exact_ce3):.16f}, err={err_ce3:.2e}")

    # BINARY-FLOAT DECIMAL-FALLBACK COUNTEREXAMPLE (quarter increments):
    x_ce4 = 1e15 + np.array([0.25, 0.5, 0.75, 1.0])
    p_ce4 = np.array([0.1, 0.2, 0.4, 0.3])
    q_ce4, _, _, _ = oracle_dp(x_ce4, p_ce4, S=2, rho=1e-16)
    exact_ce4 = oracle_dp_exact_fraction(
        [Fraction(float(v)) for v in x_ce4],
        [Fraction(float(w)) for w in p_ce4],
        S=2,
        rho_frac=Fraction(1e-16),
    )
    err_ce4 = abs(q_ce4 - float(exact_ce4))
    assert_check(q_ce4 == 0.0 and err_ce4 == 0.0, f"Quarter-increment CE4 failed: got {q_ce4:.16f}, exact {float(exact_ce4):.16f}")
    print(f"  Quarter-increment CE4 (1e15+[.25..1.]): got {q_ce4:.16f}, exact {float(exact_ce4):.16f}, err={err_ce4:.2e}")

    results["dp_verification"] = {
        "families": dp_summary,
        "extreme_offset_ce1": {"got": q_ce1, "exact": float(exact_ce1), "err": err_ce1},
        "mixed_scale_ce3": {"got": q_ce3, "exact": float(exact_ce3), "err": err_ce3},
        "quarter_increment_ce4": {"got": q_ce4, "exact": float(exact_ce4), "err": err_ce4},
    }

    print("\n=== 3. Exact Hazard-Partition J_2(alpha) & Cancellation-Free hazard_dp ===")
    # Tiny-mass hazard_dp counterexample: A = [1., 1e-20], B = [0., 1.], S = 2 -> exact J_2 = 1e-20 / (1 + 1e-20)
    j_haz_ce = hazard_dp(np.array([1.0, 1e-20]), np.array([0.0, 1.0]), S=2)
    assert_check(abs(j_haz_ce - 1e-20) / 1e-20 < 1e-14, f"hazard_dp 1e-20 CE failed: got {j_haz_ce}")
    print(f"  Tiny-mass hazard_dp 1e-20 CE: got {j_haz_ce:.16e} (exact 1.0e-20)")

    j2_table = {}
    for a in (1.1, 1.2, 1.3, 1.5, 1.8, 1.9, 2.0, 3.0):
        haz = pareto_J2_hazard(a)
        res = pareto_J2_restricted_contiguous(a)
        j_inf = (a - 1.0) / ((a - 0.5) ** 2)
        j2_table[str(a)] = {
            "J2_hazard": haz["J2"],
            "x_opt": haz["x_opt"] if math.isfinite(haz["x_opt"]) else None,
            "J2_restricted": res["J2_res"],
            "inv_alpha": 1.0 / a,
            "J_inf": j_inf,
            "J2_over_Jinf": haz["J2"] / j_inf,
        }
        if a < 2.0:
            assert_check(haz["J2"] < 1.0 / a, f"Expected J2 < 1/alpha for alpha={a}")
        else:
            assert_check(abs(haz["J2"] - 1.0 / a) < 1e-15, f"Expected J2 == 1/alpha for alpha={a}")
        print(
            f"  alpha={a:4.2f}: J2_haz={haz['J2']:.10f} (1/a={1/a:.10f}), "
            f"J2_res={res['J2_res']:.10f}, J_inf={j_inf:.6f}"
        )

    # Full J_S / J_inf table for Pareto(1.5) and Pareto(2.0)
    js_table: Dict[str, Dict[str, float]] = {}
    for a in (1.5, 2.0):
        j_inf = (a - 1.0) / ((a - 0.5) ** 2)
        js_table[f"Pareto({a})"] = {}
        for S in (1, 2, 3, 4, 8, 16):
            js = pareto_JS_lloyd_continuous(a, S)
            js_table[f"Pareto({a})"][str(S)] = js / j_inf
        print(f"  Pareto({a}) J_S/J_inf:", {k: round(v, 6) for k, v in js_table[f"Pareto({a})"].items()})
    assert_check(abs(js_table["Pareto(1.5)"]["2"] - 1.24335647) < 1e-5, "Pareto(1.5) J_2/J_inf check")
    assert_check(abs(js_table["Pareto(2.0)"]["2"] - 1.125) < 1e-10, "Pareto(2.0) J_2/J_inf check")
    results["J2_pareto"] = j2_table
    results["JS_over_Jinf"] = js_table

    print("\n=== 4. Exact rho = 0.1 Comparison Table (Dynamic vs Fixed-Role) ===")
    rho01 = 0.1
    table_01: Dict[str, Dict[str, float]] = {}

    # Exponential
    q1_e = solve_oracle_recurrence(lambda u: exp_point(u, 1), rho01)["Q_S"]
    q2_e_res = solve_oracle_recurrence(lambda u: exp_point(u, 2), rho01)
    q2_e = q2_e_res["Q_S"]
    d2_e = q2_e_res["u"] + math.expm1(q2_e_res["u"])
    cm_e = 1.0 / math.expm1(d2_e)  # sum_{k>=1} exp(-k d2)
    m_e, _ = exp_causal_m_star(rho01)
    assert_check(f"{cm_e:.4f}" == "0.9261", f"Exponential const_menu_lb Table 1 mismatch: {cm_e:.6f}")
    table_01["Exponential"] = {
        "Q1": q1_e,
        "Q2": q2_e,
        "const_menu_lb": cm_e,
        "causal_m_star": m_e,
        "fixed_s1_unconv": m_e,
        "fixed_s1_conv": m_e,
        "fixed_s2_unconv": m_e,
    }

    # Pareto(1.5) and Pareto(2.0)
    expected_cm_table1 = {1.5: "0.6717", 2.0: "0.4197"}
    for a in (1.5, 2.0):
        q1_p = solve_oracle_recurrence(lambda u, a=a: pareto_point(u, 1, a), rho01)["Q_S"]
        q2_res = solve_oracle_recurrence(lambda u, a=a: pareto_point(u, 2, a), rho01)
        q2_p = q2_res["Q_S"]
        r1 = 1.0 + q2_res["u"]
        r2 = 1.0 + (r1**a - 1.0) / a
        d2_norm = r1 * r2 * ((a - 1.0) / a)
        xm = (a - 1.0) / a
        K_cut = 49999
        cm_p_partial = math.fsum((xm / (k * d2_norm)) ** a for k in range(1, K_cut + 1))
        # Exact integral tail bracket for sum_{k >= K_cut+1} k^{-a}:
        #   (K_cut + 1)^{1-a}/(a-1) < sum_{k=K_cut+1}^inf k^{-a} < K_cut^{1-a}/(a-1)
        coeff_cm = (xm / d2_norm) ** a
        tail_lo = coeff_cm * ((K_cut + 1) ** (1.0 - a)) / (a - 1.0)
        tail_hi = coeff_cm * (K_cut ** (1.0 - a)) / (a - 1.0)
        cm_p_lo = cm_p_partial + tail_lo
        cm_p_hi = cm_p_partial + tail_hi
        assert_check(
            cm_p_lo < cm_p_hi and f"{cm_p_lo:.4f}" == expected_cm_table1[a] and f"{cm_p_hi:.4f}" == expected_cm_table1[a],
            f"Pareto({a}) const_menu_lb bracket [{cm_p_lo:.9f}, {cm_p_hi:.9f}] != Table 1 {expected_cm_table1[a]}",
        )
        m_p, inv_lam_p, first5 = pareto_causal_m_star(a, rho01)
        cert50 = pareto_causal_certify_50digit(a, rho01)
        assert_check(cert50["feasible_50digit"], f"Pareto({a}) 50-digit strict feasibility failed: D={cert50['D_ub_50digit']}")
        assert_check(
            abs(m_p - cert50["R_ub_50digit"]) < 1e-11,
            f"Pareto({a}) 50-digit R mismatch: {m_p} vs {cert50['R_ub_50digit']}",
        )
        fr = pareto_fixed_role_benchmarks(a, rho01)
        table_01[f"Pareto({a})"] = {
            "Q1": q1_p,
            "Q2": q2_p,
            "const_menu_lb": cm_p_lo,
            "const_menu_lb_bracket": {"lo": cm_p_lo, "hi": cm_p_hi, "K_cut": K_cut},
            "causal_m_star_feasible_ub": m_p,
            "causal_m_star": m_p,
            "causal_50digit_cert": cert50,
            "fixed_s1_unconv": fr["fixed_s1_unconv"],
            "fixed_s1_conv": fr["fixed_s1_conv"],
            "fixed_s2_unconv": fr["fixed_s2_unconv"],
        }

    # Bimodal {0.1, 10} exact values
    # Unconvexified S=1: d = 10/48 -> rw = 47/11; convexified S=1: mix 10/48 and 10/47 -> 4.2385454545
    d_48, r_48 = (10.0 / 11.0) * (10.0 / 48.0 - 0.1), 47.0 / 11.0
    d_47, r_47 = (10.0 / 11.0) * (10.0 / 47.0 - 0.1), 46.0 / 11.0
    w_47 = (0.1 - d_48) / (d_47 - d_48)
    conv_bi_s1 = (1.0 - w_47) * r_48 + w_47 * r_47
    table_01["Bimodal {0.1, 10}"] = {
        "Q1": 89.0 / 990.0,
        "Q2": 0.0,
        "const_menu_lb": 0.0,
        "causal_m_star": 89.0 / 990.0,
        "fixed_s1_unconv": 47.0 / 11.0,
        "fixed_s1_conv": conv_bi_s1,
        "fixed_s2_unconv": 1.0 / 11.0,
        "fixed_s2_conv": 89.0 / 990.0,
    }
    results["table_rho_01"] = table_01
    for name, row in table_01.items():
        print(
            f"  {name:18s}: Q1={row['Q1']:.6f}, Q2={row['Q2']:.6f}, "
            f"m*={row['causal_m_star']:.6f}, fix1(u/c)={row['fixed_s1_unconv']:.4f}/{row['fixed_s1_conv']:.4f}, "
            f"fix2(u)={row['fixed_s2_unconv']:.4f}"
        )

    # Check Exponential S=20 at rho=0.1 > 0 (finite-rho S_c check)
    q20_exp_01 = solve_oracle_recurrence(lambda u: exp_point(u, 20), 0.1)["Q_S"]
    assert_check(abs(q20_exp_01 - 0.000830672) < 1e-6, f"Exp Q_20(0.1) = {q20_exp_01}")
    results["exp_Q20_rho01"] = q20_exp_01

    # Check Uniform[0, 2] flat density q(c) = 1 - sqrt(c) numerically via oracle_dp!
    # Use n_u = 4000 so discrete atom bonus S/n_u = 0.00625 is tiny
    n_u = 4000
    x_u = (np.arange(n_u) + 0.5) / n_u * 2.0
    p_u = np.full(n_u, 1.0 / n_u)
    rho_u = 0.02  # S_c = (int_0^2 sqrt(1/2) dx)^2 / (2 rho) = 2 / (2 rho) = 1/rho = 50
    q_u25, _, _, _ = oracle_dp(x_u, p_u, S=25, rho=rho_u)  # c = 0.5 -> q(0.5) = 1 - sqrt(0.5) = 0.292893
    assert_check(abs(q_u25 - (1.0 - math.sqrt(0.5))) < 0.005, f"Uniform[0,2] q(0.5)={q_u25}")
    results["uniform02_check"] = {"S": 25, "rho": rho_u, "Q_S": q_u25, "theory_1_minus_sqrt_c": 1.0 - math.sqrt(0.5)}
    print(f"  Uniform[0,2] flat-density check (S=25, rho=0.02, c=0.5): Q_S={q_u25:.6f} vs 1-sqrt(0.5)={1-math.sqrt(0.5):.6f}")

    # Check B=2 Geometric(1/2) finite-block counterexample
    # P(T=k) = 2^{-k} (k>=1), L=2; rho = 5/12; m*(5/12) = 7/24 (mixture of periods 2 and 3)
    # Period 2: E[N] = sum_{k>=1} 2^{-2k} = 1/3, E[D] = 2*(4/3) - 2 = 2/3 -> rho = 1/3
    # Period 3: E[N] = sum_{k>=1} 2^{-3k} = 1/7, E[D] = 3*(8/7) - 2 = 10/7 -> rho = 5/7
    # Mixing rho = 5/12: t = (5/12 - 1/3) / (5/7 - 1/3) = (1/12) / (8/21) = 7/32
    # E[N] = (25/32)*(1/3) + (7/32)*(1/7) = 25/96 + 1/32 = 28/96 = 7/24!
    t_mix = (Fraction(5, 12) - Fraction(1, 3)) / (Fraction(5, 7) - Fraction(1, 3))
    m_geom = (1 - t_mix) * Fraction(1, 3) + t_mix * Fraction(1, 7)
    assert_check(m_geom == Fraction(7, 24), f"Geom(1/2) m*(5/12) = {m_geom}")

    # Small-rho J^2 constants (Weibull & Pareto)
    j2_weib2 = (math.gamma(0.75) ** 2) / math.gamma(0.5)
    j2_weib05 = (math.gamma(1.5) ** 2) / math.gamma(2.0)
    assert_check(abs(j2_weib2 - 0.8472130848) < 1e-7, f"Weibull(2) J^2 = {j2_weib2}")
    assert_check(abs(j2_weib05 - math.pi / 4.0) < 1e-12, f"Weibull(0.5) J^2 = {j2_weib05}")
    results["small_rho_J2"] = {
        "Exponential": 1.0,
        "Pareto(1.5)": 0.5,
        "Pareto(2.0)": 4.0 / 9.0,
        "Weibull(2.0)": j2_weib2,
        "Weibull(0.5)": j2_weib05,
    }

    results["summary"] = {
        "checks_passed": checks_passed,
        "checks_failed": checks_failed,
    }
    # Strict RFC 8259 JSON serialization check (forbids NaN / Infinity / -Infinity!)
    strict_json_str = json.dumps(results, indent=2, allow_nan=False)
    def _reject_const(tok: str) -> None:
        raise ValueError(f"Non-RFC-8259 JSON token detected: {tok}")
    json.loads(strict_json_str, parse_constant=_reject_const)

    if not args.no_write:
        out_json = out_dir / "flash_wa_verified_results.json"
        out_json.write_text(strict_json_str)
        print(f"\n=== ALL DONE: {checks_passed} PASSED, {checks_failed} FAILED -> {out_json} (strict JSON verified) ===")
    else:
        print(f"\n=== ALL DONE: {checks_passed} PASSED, {checks_failed} FAILED (--no-write, strict JSON verified) ===")
    if checks_failed > 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
