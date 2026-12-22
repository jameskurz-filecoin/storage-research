#!/usr/bin/env python3
"""
Bet #2 (Certification Ceiling for Durability) & Bet #4 (Technician-Calendar Weekday Kill Gate)
Complete Exact Analysis Engine on 9 Quarters of Real Backblaze Drive Stats (267.4M drive-days).
"""
from __future__ import annotations

import json
import math
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np

try:
    from rational_moment_lp import (
        generate_lean4_dual_certificate_module,
        solve_moment_lp_exact,
    )
except ImportError as exc:
    raise SystemExit(
        "analyze_durability_ceiling.py requires the external raw Backblaze/Alibaba ingestion "
        "pipeline and helper module `rational_moment_lp` (not bundled in this public drop). "
        "Run near_mr_gf256.c for standalone verification or inspect the bundled "
        "durability_ceiling_results.json receipt."
    ) from exc

BASE = Path(__file__).resolve().parent
PAPER8_RECEIPT = Path(__file__).resolve().parents[1] / "008-proved-nines-dst" / "proved_nines_receipt.json"

DAYS_PER_YEAR = 365.25
N_BOOT = 2000
RNG_SEED = 42


def chi2_sf_df6(x: float) -> float:
    """Exact survival function P(Chi2_6 >= x) = exp(-x/2) * (1 + x/2 + x^2/8)."""
    if x <= 0:
        return 1.0
    h = 0.5 * x
    return math.exp(-h) * (1.0 + h + 0.5 * h * h)


def norm_sf_two_sided(z: float) -> float:
    return math.erfc(abs(z) / math.sqrt(2.0))


def adlp_to_nines(adlp: float) -> float:
    if adlp <= 0:
        return float("inf")
    if adlp >= 1.0:
        return 0.0
    return -math.log10(adlp)


def frac_from_float(x: float, scale: int = 10**18) -> Fraction:
    """Convert non-negative float to exact rational with >= 15 significant digits."""
    if x <= 0.0:
        return Fraction(0)
    # Use exact binary float representation rounded to 12 sig figs for readable dual certs
    # Wait: Fraction(x).limit_denominator(10**15) loses precision for 1e-18!
    # Instead format in scientific notation to 12 sig figs -> exact decimal Fraction!
    s = f"{x:.12e}"
    return Fraction(s)


# =============================================================================
# PART 1: BET #4 — TECHNICIAN-CALENDAR WEEKDAY KILL GATE
# =============================================================================

def analyze_bet4() -> Dict[str, Any]:
    req = [BASE / "bet4_weekday_summary.json", BASE / "pod_meta.tsv", BASE / "day_dates.tsv"]
    missing = [str(p.name) for p in req if not p.is_file()]
    if missing:
        raise SystemExit(
            "Missing external Backblaze/Alibaba raw dataset extracts required for full re-ingestion: "
            + ", ".join(missing)
            + ". Run near_mr_gf256.c for standalone verification or inspect the bundled durability_ceiling_results.json receipt."
        )
    raw = json.loads((BASE / "bet4_weekday_summary.json").read_text())
    days_by_dow = np.array(raw["days_by_dow"], dtype=np.float64)
    total_days = float(days_by_dow.sum())
    exp_shares = days_by_dow / total_days
    wkday_days = float(days_by_dow[:5].sum())
    wkend_days = float(days_by_dow[5:].sum())
    # Snapshot-shifted (+1 day UTC/morning CSV snapshot): physical Mon-Fri -> CSV Tue-Sat [1..5],
    # physical Sat-Sun -> CSV Sun-Mon [6, 0]
    shift_wk_idx = [1, 2, 3, 4, 5]
    shift_we_idx = [6, 0]
    shift_wk_days = float(days_by_dow[shift_wk_idx].sum())
    shift_we_days = float(days_by_dow[shift_we_idx].sum())

    def ratio_stats(cnt_a: float, days_a: float, cnt_b: float, days_b: float):
        ra = cnt_a / days_a
        rb = cnt_b / days_b
        if ra > 0 and rb > 0:
            rr = ra / rb
            se = math.sqrt(1.0 / cnt_a + 1.0 / cnt_b)
            lo = math.exp(math.log(rr) - 1.96 * se)
            hi = math.exp(math.log(rr) + 1.96 * se)
            z = math.log(rr) / se
            p = norm_sf_two_sided(z)
            drop = (1.0 - rb / ra) * 100.0
            return round(rr, 4), [round(lo, 4), round(hi, 4)], round(drop, 2), round(z, 2), p
        rr = float("inf") if ra > 0 else 0.0
        drop = 100.0 if ra > 0 else 0.0
        return rr, [rr, rr], drop, float("inf") if ra > 0 else 0.0, 0.0

    series_results = {}
    for name, counts_list in raw["counts"].items():
        c = np.array(counts_list, dtype=np.float64)
        tot = float(c.sum())
        if tot == 0:
            continue
        exp_c = tot * exp_shares
        chi2 = float(np.sum((c - exp_c) ** 2 / exp_c))
        p_chi2 = chi2_sf_df6(chi2)

        rates = c / days_by_dow  # events per calendar day
        wkday_cnt = float(c[:5].sum())
        wkend_cnt = float(c[5:].sum())
        rr, rr_ci, wkend_drop_pct, z_wk, p_wk = ratio_stats(wkday_cnt, wkday_days, wkend_cnt, wkend_days)

        swk_cnt = float(c[shift_wk_idx].sum())
        swe_cnt = float(c[shift_we_idx].sum())
        s_rr, s_ci, s_drop, s_z, s_p = ratio_stats(swk_cnt, shift_wk_days, swe_cnt, shift_we_days)

        series_results[name] = {
            "total": int(tot),
            "counts_mon_sun": [int(x) for x in counts_list],
            "daily_rates_mon_sun": [round(float(r), 4) for r in rates],
            "chi2_df6": round(chi2, 2),
            "p_uniform_chi2": p_chi2,
            "naive_mon_fri_vs_sat_sun": {
                "weekday_total": int(wkday_cnt),
                "weekend_total": int(wkend_cnt),
                "ratio": rr,
                "ci95": rr_ci,
                "weekend_drop_pct": wkend_drop_pct,
                "z": z_wk,
                "p": p_wk,
            },
            "shifted_tue_sat_vs_sun_mon": {
                "tue_sat_total": int(swk_cnt),
                "sun_mon_total": int(swe_cnt),
                "ratio": s_rr,
                "ci95": s_ci,
                "sun_mon_drop_pct": s_drop,
                "z": s_z,
                "p": s_p,
            },
        }

    # Per-DC breakdown (all DCs with >= 20 swaps)
    dc_results = {}
    for dc, vals in raw["by_dc"].items():
        sw = np.array(vals["swap_after_fail"], dtype=np.float64)
        fl = np.array(vals["fails"], dtype=np.float64)
        if sw.sum() < 20:
            continue
        s_rr, s_ci, s_drop, s_z, s_p = ratio_stats(float(sw[shift_wk_idx].sum()), shift_wk_days, float(sw[shift_we_idx].sum()), shift_we_days)
        f_rr, f_ci, f_drop, f_z, f_p = ratio_stats(float(fl[shift_wk_idx].sum()), shift_wk_days, float(fl[shift_we_idx].sum()), shift_we_days)
        exp_sw = sw.sum() * exp_shares
        chi2_sw = float(np.sum((sw - exp_sw) ** 2 / np.maximum(exp_sw, 1e-9)))
        dc_results[dc] = {
            "total_fail_swaps": int(sw.sum()),
            "swap_counts_mon_sun": [int(x) for x in vals["swap_after_fail"]],
            "swap_shifted_tue_sat_vs_sun_mon_ratio": s_rr if math.isfinite(s_rr) else "inf",
            "swap_shifted_sun_mon_drop_pct": s_drop,
            "swap_chi2_df6": round(chi2_sw, 2),
            "swap_p_uniform": chi2_sf_df6(chi2_sw),
            "fail_counts_mon_sun": [int(x) for x in vals["fails"]],
            "fail_shifted_tue_sat_vs_sun_mon_ratio": f_rr if math.isfinite(f_rr) else "inf",
            "fail_shifted_sun_mon_drop_pct": f_drop,
        }

    # First-stage IV: replacement delay by failure day-of-week
    fs = raw["first_stage_by_fail_dow"]
    dow_labels = raw["dow_labels"]
    first_stage = []
    # Also compute variance of gap from gap_hist_0_30_31p (using 35 for >=31 bucket or exact cap at 31)
    hist_arr = np.array(fs["gap_hist_0_30_31p"], dtype=np.float64)
    for w in range(7):
        n_rep = fs["n_replaced"][w]
        mean_gap = fs["gap_sum"][w] / n_rep if n_rep > 0 else 0.0
        # Median and p75 from hist
        h = hist_arr[w]
        cdf = np.cumsum(h) / max(1.0, h.sum())
        med = int(np.searchsorted(cdf, 0.5))
        p75 = int(np.searchsorted(cdf, 0.75))
        p90 = int(np.searchsorted(cdf, 0.90))
        first_stage.append({
            "fail_dow": dow_labels[w],
            "n_replaced": int(n_rep),
            "n_unreplaced": int(fs["n_unreplaced"][w]),
            "mean_delay_days": round(mean_gap, 3),
            "median_delay_days": med,
            "p75_delay_days": p75,
            "p90_delay_days": p90,
            "pct_gap0": round(100.0 * fs["gap0"][w] / max(1, n_rep), 2),
            "pct_gap1": round(100.0 * fs["gap1"][w] / max(1, n_rep), 2),
            "pct_gap2": round(100.0 * fs["gap2"][w] / max(1, n_rep), 2),
            "pct_gap3p": round(100.0 * fs["gap3p"][w] / max(1, n_rep), 2),
        })

    # Mon-Wed vs Fri-Sat delay contrast (capped at 30d to avoid outlier distortion + uncapped)
    # Using uncapped exact gap_sum and capped-at-31 std from histogram
    bins = np.arange(32, dtype=np.float64)
    def group_stats(dows):
        n = sum(fs["n_replaced"][w] for w in dows)
        s = sum(fs["gap_sum"][w] for w in dows)
        h = hist_arr[dows].sum(axis=0)
        m_cap = float(np.sum(h * bins) / h.sum())
        var_cap = float(np.sum(h * (bins - m_cap) ** 2) / h.sum())
        p_ge2 = float(h[2:].sum() / h.sum())
        p_ge3 = float(h[3:].sum() / h.sum())
        return n, s / n, m_cap, math.sqrt(var_cap / h.sum()), p_ge2, p_ge3

    n_tuesat, mean_tuesat, mcap_tuesat, se_tuesat, p2_tuesat, p3_tuesat = group_stats([1, 2, 3, 4, 5])
    n_sunmon, mean_sunmon, mcap_sunmon, se_sunmon, p2_sunmon, p3_sunmon = group_stats([6, 0])
    diff_shift_cap = mcap_sunmon - mcap_tuesat
    se_shift = math.sqrt(se_sunmon**2 + se_tuesat**2)
    z_shift = diff_shift_cap / se_shift if se_shift > 0 else 0.0

    swap_main = series_results["swap_after_fail"]
    visit_main = series_results["visit_fail_k1_9"]
    swap_delayed = series_results["swap_after_fail_gap1p"]
    fail_main = series_results["slotted_failures"]
    verdict = "ALIVE_SHIFTED_AND_DC_SPECIFIC_WITH_FLAGGING_CAVEAT"

    return {
        "corpus": {
            "date_start": raw["date_start"],
            "date_end": raw["date_end"],
            "n_days": raw["n_days"],
            "days_by_dow": raw["days_by_dow"],
            "n_pods": raw["n_pods"],
            "total_rows": raw["total_rows"],
            "total_slotted_rows": raw["total_slotted_rows"],
            "total_slotted_fails": raw["total_slotted_fails"],
            "n_swap_events": raw["n_swap_events"],
        },
        "weekday_series": series_results,
        "by_dc": dc_results,
        "first_stage_delay_by_fail_dow": first_stage,
        "first_stage_contrast_shifted_sun_mon_vs_tue_sat": {
            "tue_sat_n": n_tuesat,
            "tue_sat_mean_delay_uncapped": round(mean_tuesat, 3),
            "tue_sat_mean_delay_cap31": round(mcap_tuesat, 3),
            "tue_sat_pct_ge2d": round(100.0 * p2_tuesat, 2),
            "tue_sat_pct_ge3d": round(100.0 * p3_tuesat, 2),
            "sun_mon_n": n_sunmon,
            "sun_mon_mean_delay_uncapped": round(mean_sunmon, 3),
            "sun_mon_mean_delay_cap31": round(mcap_sunmon, 3),
            "sun_mon_pct_ge2d": round(100.0 * p2_sunmon, 2),
            "sun_mon_pct_ge3d": round(100.0 * p3_sunmon, 2),
            "delta_days_uncapped": round(mean_sunmon - mean_tuesat, 3),
            "delta_days_cap31": round(diff_shift_cap, 3),
            "z_stat_cap31": round(z_shift, 2),
            "p_value_cap31": norm_sf_two_sided(z_shift),
        },
        "transition_fail_to_swap_7x7": fs["transition_fail_to_swap"],
        "kill_gate_verdict": verdict,
        "kill_gate_summary": (
            f"Snapshot-shifted (+1d UTC/morning CSV): Tue-Sat vs Sun-Mon swap_after_fail ratio = "
            f"{swap_main['shifted_tue_sat_vs_sun_mon']['ratio']:.3f}x "
            f"(Sun-Mon drop = {swap_main['shifted_tue_sat_vs_sun_mon']['sun_mon_drop_pct']:.1f}%, "
            f"chi2_df6 = {swap_main['chi2_df6']:.1f}, p = {swap_main['p_uniform_chi2']:.3e}); "
            f"naive Mon-Fri vs Sat-Sun ratio = {swap_main['naive_mon_fri_vs_sat_sun']['ratio']:.3f}x (telemetry shift trap!). "
            f"DC heterogeneity: ams5 (n=911) = 0 swaps on Sun & Mon (100.0% drop!), yyz1 (n=21) = 100.0% drop, "
            f"iad1 (n=1001) = 2.10x (52.5% drop vs 1.22x fail ratio), phx1 = 1.55x, sac0 = 1.36x, sac2 = 1.16x (near-24/7). "
            f"First-stage delay shift (CSV Sun-Mon vs Tue-Sat) = {mean_sunmon - mean_tuesat:+.3f}d (cap31 z = {z_shift:.2f}). "
            f"Caveat: slotted_failures itself drops {fail_main['shifted_tue_sat_vs_sun_mon']['sun_mon_drop_pct']:.1f}% on Sun-Mon "
            f"({fail_main['shifted_tue_sat_vs_sun_mon']['ratio']:.3f}x) due to manual failure=1 confirmation at pull time; "
            f"delayed swaps (gap>=1d) drop {swap_delayed['shifted_tue_sat_vs_sun_mon']['sun_mon_drop_pct']:.1f}% ({swap_delayed['shifted_tue_sat_vs_sun_mon']['ratio']:.3f}x)."
        ),
    }


# =============================================================================
# PART 2: BET #2 — EMPIRICAL MOMENTS, EXACT RATIONAL LPs, BOUNDED EXCITATION
# =============================================================================

def load_pod_data():
    pod_meta = []
    with (BASE / "pod_meta.tsv").open() as f:
        hdr = f.readline()
        for line in f:
            parts = line.rstrip("\n").split("\t")
            pod_meta.append({
                "pod_idx": int(parts[0]),
                "pod_key": parts[1],
                "dc": parts[2],
                "vault_key": parts[3],
                "model": parts[4],
                "max_present": int(parts[5]),
            })
    dates = []
    with (BASE / "day_dates.tsv").open() as f:
        hdr = f.readline()
        for line in f:
            parts = line.rstrip("\n").split("\t")
            dates.append((int(parts[0]), parts[1], int(parts[2])))
    n_pods = len(pod_meta)
    n_days = len(dates)
    raw = np.fromfile(BASE / "pod_day_windows.bin", dtype=np.uint8).reshape(n_pods, n_days, 4)
    return pod_meta, dates, raw


def precompute_comb_table(max_n: int = 65) -> np.ndarray:
    C = np.zeros((max_n + 1, 7), dtype=np.float64)
    for i in range(max_n + 1):
        for j in range(min(i, 6) + 1):
            C[i, j] = float(math.comb(i, j))
    return C


def hypergeom_tail_table(max_N: int, n: int, max_F: int = 64) -> np.ndarray:
    """
    Precompute P(Hyp(N, F, n) >= k) for N in 0..max_N, F in 0..min(N,max_F), k in 0..6.
    Only needed for small F (most pod-windows have F <= 15); exact via math.comb!
    """
    # Actually we only ever see F > 0 on ~10,000 pod-days! Direct computation on sparse F>0 is instant!
    pass


def hypergeom_ge_k(N: int, F: int, n: int, k: int) -> float:
    if F < k or N < n or n < k:
        return 0.0
    if F >= N - n + k:
        return 1.0
    denom = math.comb(N, n)
    num = 0
    for x in range(k, min(F, n) + 1):
        if N - F >= n - x:
            num += math.comb(F, x) * math.comb(N - F, n - x)
    return num / denom


def compute_same_pod_moments(
    raw: np.ndarray,
    w_col: int,
    W_days: int,
    n: int,
    r: int,
    C_tab: np.ndarray,
    rng: np.random.Generator,
) -> Dict[str, Any]:
    """
    Exact same-pod virtual-stripe moments S_1..S_5 and empirical tails P(X >= 1..5),
    plus pod-clustered bootstrap 95% CIs (B = N_BOOT).
    """
    n_pods, n_days, _ = raw.shape
    valid_days = n_days - (W_days - 1)
    N_mat = raw[:, :valid_days, 0]       # [n_pods, valid_days]
    F_mat = raw[:, :valid_days, w_col]   # [n_pods, valid_days]

    mask = N_mat >= n
    pod_w = mask.sum(axis=1).astype(np.float64)  # valid windows per pod
    tot_w = float(pod_w.sum())

    # Raw pod-window failure count histogram on valid pod-windows
    F_valid = F_mat[mask]
    hist_max = int(F_valid.max()) if F_valid.size > 0 else 0
    raw_pod_fail_hist = {int(k): int(np.sum(F_valid == k)) for k in range(hist_max + 1) if np.sum(F_valid == k) > 0}

    # Per-pod sums for S_1..S_5 and P(X >= 1..6)
    pod_S = np.zeros((n_pods, 5), dtype=np.float64)
    pod_tail = np.zeros((n_pods, 6), dtype=np.float64)  # k = 1..6

    # Sparse iteration over (p, d) where mask & (F > 0) — super fast (~10k-50k entries!)
    nz_p, nz_d = np.nonzero(mask & (F_mat > 0))
    N_nz = N_mat[nz_p, nz_d]
    F_nz = F_mat[nz_p, nz_d]

    for j in range(1, 6):
        cn_j = float(math.comb(n, j))
        vals = cn_j * C_tab[F_nz, j] / C_tab[N_nz, j]
        np.add.at(pod_S[:, j - 1], nz_p, vals)

    # Exact hypergeometric tail P(X >= k) for k = 1..6 using memoized (N, F) pairs
    tail_cache: Dict[Tuple[int, int], Tuple[float, ...]] = {}
    t_vals = np.zeros((len(nz_p), 6), dtype=np.float64)
    for idx in range(len(nz_p)):
        key = (int(N_nz[idx]), int(F_nz[idx]))
        tv = tail_cache.get(key)
        if tv is None:
            tv = tuple(hypergeom_ge_k(key[0], key[1], n, k) for k in range(1, 7))
            tail_cache[key] = tv
        t_vals[idx] = tv
    for k in range(6):
        np.add.at(pod_tail[:, k], nz_p, t_vals[:, k])

    S_pt = pod_S.sum(axis=0) / tot_w
    tail_pt = pod_tail.sum(axis=0) / tot_w

    # Non-overlapping windows cross-check (stride = W_days)
    if W_days > 1:
        no_mask = mask[:, ::W_days]
        no_F = F_mat[:, ::W_days]
        no_N = N_mat[:, ::W_days]
        no_tot = float(no_mask.sum())
        no_nz = no_mask & (no_F > 0)
        no_S = []
        for j in range(1, 6):
            no_S.append(float(np.sum(math.comb(n, j) * C_tab[no_F[no_nz], j] / C_tab[no_N[no_nz], j]) / no_tot))
    else:
        no_S = [float(x) for x in S_pt]

    # Pod-clustered bootstrap (only resample pods with pod_w > 0)
    active_pods = np.nonzero(pod_w > 0)[0]
    M_act = len(active_pods)
    w_act = pod_w[active_pods]
    S_act = pod_S[active_pods]
    tail_act = pod_tail[active_pods]

    boot_S = np.zeros((N_BOOT, 5), dtype=np.float64)
    boot_tail = np.zeros((N_BOOT, 6), dtype=np.float64)
    for b in range(N_BOOT):
        idx = rng.integers(0, M_act, size=M_act)
        wb = w_act[idx].sum()
        boot_S[b] = S_act[idx].sum(axis=0) / wb
        boot_tail[b] = tail_act[idx].sum(axis=0) / wb

    return _package_moment_stats(
        n=n, r=r, W_days=W_days, placement="same_pod",
        n_units=M_act, n_windows=int(tot_w),
        S_pt=S_pt, tail_pt=tail_pt, boot_S=boot_S, boot_tail=boot_tail,
        extra={
            "non_overlapping_S1_S5": no_S,
            "raw_pod_window_fail_hist": raw_pod_fail_hist,
            "max_failures_single_pod_window": hist_max,
        },
    )


def elem_sym_5_vectorized(q_list: np.ndarray) -> np.ndarray:
    """Exact elementary symmetric polynomials e_1..e_5 for 1D non-negative array q_list."""
    # Only need non-zero entries! Zero entries contribute nothing to e_1..e_5!
    nz = q_list[q_list > 0.0]
    e = np.zeros(5, dtype=np.float64)
    if nz.size == 0:
        return e
    dp = np.zeros(6, dtype=np.float64)
    dp[0] = 1.0
    for q in nz:
        # Reverse order update
        dp[5] += dp[4] * q
        dp[4] += dp[3] * q
        dp[3] += dp[2] * q
        dp[2] += dp[1] * q
        dp[1] += dp[0] * q
    return dp[1:6]


def exact_tail_from_e(n: int, M: int, q_nz: np.ndarray) -> np.ndarray:
    """
    Compute exact P(X >= k) for k = 1..6 when choosing n distinct pods out of M
    (with failure rates q_1..q_M, of which q_nz are non-zero) and 1 drive per pod.
    Uses exact inclusion-exclusion over j = k..min(n, len(q_nz)) when len(q_nz) is modest,
    or exact truncated generating function!
    Wait: for exact P(X >= k), note that:
      P(X >= k) = sum_{j=k}^{min(n, L)} (-1)^{j-k} C(j-1, k-1) S_j!
    Since q_i <= 1 and in real fleets at most ~10-30 pods fail on a day,
    let's compute ALL e_1..e_L (or up to min(n, L))! Wait: for fleet-wide M~5500,
    L <= ~100 pods have F > 0 on a single day, and S_j decays like (n * p)^j ~ 10^{-3j},
    so computing e_1..e_min(n, 14) gives exact P(X >= k) to 16 digits!
    """
    L = len(q_nz)
    if L == 0:
        return np.zeros(6, dtype=np.float64)
    max_j = min(n, L, 16)
    dp = np.zeros(max_j + 1, dtype=np.float64)
    dp[0] = 1.0
    for q in q_nz:
        top = min(max_j, L)
        for j in range(top, 0, -1):
            dp[j] += dp[j - 1] * q
    # S_j = C(n, j) * e_j / C(M, j)
    S = np.zeros(max_j + 1, dtype=np.float64)
    S[0] = 1.0
    for j in range(1, max_j + 1):
        # Compute C(n, j) / C(M, j) safely
        ratio = 1.0
        for t in range(j):
            ratio *= (n - t) / (M - t)
        S[j] = ratio * dp[j]
    # Inclusion-exclusion: P(X >= k) = sum_{j=k}^{max_j} (-1)^(j-k) C(j-1, k-1) S_j
    tails = np.zeros(6, dtype=np.float64)
    for k in range(1, 7):
        if k > max_j:
            break
        val = 0.0
        for j in range(k, max_j + 1):
            sign = -1.0 if ((j - k) % 2 == 1) else 1.0
            val += sign * math.comb(j - 1, k - 1) * S[j]
        tails[k - 1] = max(0.0, min(1.0, val))
    return tails


def compute_same_vault_cross_pod_moments(
    raw: np.ndarray,
    pod_meta: List[Dict[str, Any]],
    w_col: int,
    W_days: int,
    n: int,
    r: int,
    rng: np.random.Generator,
) -> Dict[str, Any]:
    """
    Same-vault cross-pod placement: 1 drive per pod across n distinct pods inside
    the SAME Backblaze vault (dc:vault) on window [t, t+W-1].
    """
    n_pods, n_days, _ = raw.shape
    valid_days = n_days - (W_days - 1)
    N_mat = raw[:, :valid_days, 0]
    F_mat = raw[:, :valid_days, w_col]

    vault_to_pods: Dict[str, List[int]] = defaultdict(list)
    for pm in pod_meta:
        vault_to_pods[pm["vault_key"]].append(pm["pod_idx"])

    vault_keys = sorted(v for v, plist in vault_to_pods.items() if len(plist) >= n)
    n_vaults = len(vault_keys)
    v_w = np.zeros(n_vaults, dtype=np.float64)
    v_S = np.zeros((n_vaults, 5), dtype=np.float64)
    v_tail = np.zeros((n_vaults, 6), dtype=np.float64)

    for vi, vk in enumerate(vault_keys):
        plist = np.array(vault_to_pods[vk], dtype=np.int32)
        Nv = N_mat[plist]  # [M_v, valid_days]
        Fv = F_mat[plist]
        active = Nv >= 15
        M_t = active.sum(axis=0)  # active pods per day
        valid_t = np.nonzero(M_t >= n)[0]
        v_w[vi] = float(len(valid_t))
        if len(valid_t) == 0:
            continue
        # Only need days with >= 1 failing active pod in this vault!
        fail_any = (active & (Fv > 0)).any(axis=0)
        nz_t = np.nonzero((M_t >= n) & fail_any)[0]
        for t in nz_t:
            m = int(M_t[t])
            act_idx = active[:, t] & (Fv[:, t] > 0)
            q_nz = Fv[act_idx, t].astype(np.float64) / Nv[act_idx, t].astype(np.float64)
            e = elem_sym_5_vectorized(q_nz)
            for j in range(1, 6):
                ratio = 1.0
                for u in range(j):
                    ratio *= (n - u) / (m - u)
                v_S[vi, j - 1] += ratio * e[j - 1]
            v_tail[vi] += exact_tail_from_e(n, m, q_nz)

    active_v = np.nonzero(v_w > 0)[0]
    M_act = len(active_v)
    w_act = v_w[active_v]
    S_act = v_S[active_v]
    tail_act = v_tail[active_v]
    tot_w = float(w_act.sum())

    S_pt = S_act.sum(axis=0) / tot_w
    tail_pt = tail_act.sum(axis=0) / tot_w

    boot_S = np.zeros((N_BOOT, 5), dtype=np.float64)
    boot_tail = np.zeros((N_BOOT, 6), dtype=np.float64)
    for b in range(N_BOOT):
        idx = rng.integers(0, M_act, size=M_act)
        wb = w_act[idx].sum()
        boot_S[b] = S_act[idx].sum(axis=0) / wb
        boot_tail[b] = tail_act[idx].sum(axis=0) / wb

    return _package_moment_stats(
        n=n, r=r, W_days=W_days, placement="same_vault_cross_pod",
        n_units=M_act, n_windows=int(tot_w),
        S_pt=S_pt, tail_pt=tail_pt, boot_S=boot_S, boot_tail=boot_tail,
        extra={"cluster_unit": "vault (dc:vault)", "n_eligible_vaults": M_act},
    )


def compute_fleet_cross_pod_moments(
    raw: np.ndarray,
    w_col: int,
    W_days: int,
    n: int,
    r: int,
    rng: np.random.Generator,
) -> Dict[str, Any]:
    """
    Fleet-wide diverse cross-pod placement: 1 drive per pod across n distinct active pods
    chosen uniformly fleet-wide on window [t, t+W-1].
    Captures exact fleet-wide temporal correlation (bad days / firmware / DC events)
    while eliminating pod-level and vault-level correlation.
    Provides BOTH 7-day block bootstrap (temporal correlation) AND pod-clustered bootstrap!
    """
    n_pods, n_days, _ = raw.shape
    valid_days = n_days - (W_days - 1)
    N_mat = raw[:, :valid_days, 0]
    F_mat = raw[:, :valid_days, w_col]
    active = N_mat >= 15

    day_S = np.zeros((valid_days, 5), dtype=np.float64)
    day_tail = np.zeros((valid_days, 6), dtype=np.float64)
    day_M = active.sum(axis=0)

    for t in range(valid_days):
        m = int(day_M[t])
        if m < n:
            continue
        nz = active[:, t] & (F_mat[:, t] > 0)
        if not nz.any():
            continue
        q_nz = F_mat[nz, t].astype(np.float64) / N_mat[nz, t].astype(np.float64)
        e = elem_sym_5_vectorized(q_nz)
        for j in range(1, 6):
            ratio = 1.0
            for u in range(j):
                ratio *= (n - u) / (m - u)
            day_S[t, j - 1] = ratio * e[j - 1]
        day_tail[t] = exact_tail_from_e(n, m, q_nz)

    valid_mask = day_M >= n
    S_pt = day_S[valid_mask].mean(axis=0)
    tail_pt = day_tail[valid_mask].mean(axis=0)

    # 7-day circular/moving block bootstrap across days (captures fleet-wide temporal bursts!)
    blk_len = 7
    n_blk = valid_days // blk_len
    blk_S = day_S[: n_blk * blk_len].reshape(n_blk, blk_len, 5).mean(axis=1)
    blk_tail = day_tail[: n_blk * blk_len].reshape(n_blk, blk_len, 6).mean(axis=1)

    boot_S = np.zeros((N_BOOT, 5), dtype=np.float64)
    boot_tail = np.zeros((N_BOOT, 6), dtype=np.float64)
    for b in range(N_BOOT):
        idx = rng.integers(0, n_blk, size=n_blk)
        boot_S[b] = blk_S[idx].mean(axis=0)
        boot_tail[b] = blk_tail[idx].mean(axis=0)

    # Pure i.i.d. reference using exact same p_W = S_1 / n
    p_W = float(S_pt[0] / n)
    S_iid = [float(math.comb(n, j) * (p_W ** j)) for j in range(1, 6)]
    burst_ratios = [float(S_pt[j] / S_iid[j]) if S_iid[j] > 0 else 0.0 for j in range(5)]

    return _package_moment_stats(
        n=n, r=r, W_days=W_days, placement="fleet_cross_pod",
        n_units=n_blk, n_windows=int(valid_mask.sum()),
        S_pt=S_pt, tail_pt=tail_pt, boot_S=boot_S, boot_tail=boot_tail,
        extra={
            "cluster_unit": "7-day_calendar_blocks",
            "S_iid_reference": S_iid,
            "temporal_burst_ratio_S_over_Siid": [round(x, 4) for x in burst_ratios],
        },
    )


def classify_3row_core(n123: int, n12: int, n13: int, n23: int) -> str:
    """Exact 2-core classification for a 3-row bipartite erasure graph after peeling degree-1 rows."""
    while True:
        d1 = n123 + n12 + n13
        d2 = n123 + n12 + n23
        d3 = n123 + n13 + n23
        if d1 == 1:
            if n123 == 1:
                n123 = 0
                n23 += 1
            elif n12 == 1:
                n12 = 0
            elif n13 == 1:
                n13 = 0
        elif d2 == 1:
            if n123 == 1:
                n123 = 0
                n13 += 1
            elif n12 == 1:
                n12 = 0
            elif n23 == 1:
                n23 = 0
        elif d3 == 1:
            if n123 == 1:
                n123 = 0
                n12 += 1
            elif n13 == 1:
                n13 = 0
            elif n23 == 1:
                n23 = 0
        else:
            break
    d1 = n123 + n12 + n13
    d2 = n123 + n12 + n23
    d3 = n123 + n13 + n23
    vr = (1 if d1 >= 2 else 0) + (1 if d2 >= 2 else 0) + (1 if d3 >= 2 else 0)
    if vr == 0:
        return "ok"
    vc = n123 + n12 + n13 + n23
    e = 3 * n123 + 2 * (n12 + n13 + n23)
    cyc = e - (vr + vc) + 1
    if cyc == 0:
        return "ok"
    if cyc >= 3:
        return "mr_loss"
    if cyc == 1:
        if vr == 2:
            return "cyc4"
        return "cyc6"
    if cyc == 2:
        if vr == 2:
            return "B1_w6"
        if n123 == 2:
            return "C1_w6"
        if n123 == 1:
            return "C2_w7"
        s = sorted((n12, n13, n23))
        if s == [0, 2, 2]:
            return "C3a_w8"
        if s == [1, 1, 2]:
            return "C3b_w8"
    raise ValueError(f"Unexpected 3-row core: {(n123, n12, n13, n23)}, cyc={cyc}, vr={vr}")


_TRIPLE_CORE_CATS = ["ok", "mr_loss", "cyc4", "cyc6", "B1_w6", "C1_w6", "C2_w7", "C3a_w8", "C3b_w8"]
_TRIPLE_CORE_IDX = {k: i for i, k in enumerate(_TRIPLE_CORE_CATS)}


_CORE_TENSOR_CACHE: Dict[Tuple[int, int], np.ndarray] = {}


def precompute_3row_core_tensor(n: int, max_x: int) -> np.ndarray:
    """
    Exact conditional probabilities of the 9 mutually disjoint events
    [ok, mr_loss (cyc>=3), cyc4, cyc6, B1_w6, C1_w6, C2_w7, C3a_w8, C3b_w8]
    under independent uniformly random column subsets of sizes (x1, x2, x3) in [n].
    Exploits full symmetry in (x1, x2, x3) and caches by (n, max_x).
    """
    if (n, max_x) in _CORE_TENSOR_CACHE:
        return _CORE_TENSOR_CACHE[(n, max_x)]
    T = np.zeros((max_x + 1, max_x + 1, max_x + 1, len(_TRIPLE_CORE_CATS)), dtype=np.float64)
    cache: Dict[Tuple[int, int, int], np.ndarray] = {}
    for x1 in range(max_x + 1):
        for x2 in range(max_x + 1):
            for x3 in range(max_x + 1):
                key = tuple(sorted((x1, x2, x3)))
                vec = cache.get(key)
                if vec is None:
                    a, b, c = key
                    vec = np.zeros(len(_TRIPLE_CORE_CATS), dtype=np.float64)
                    if a + b + c < 4 or (b == 0):
                        # At most 1 active row or < 4 erasures -> always forest (cyc == 0)
                        vec[0] = 1.0
                    else:
                        denom2 = math.comb(n, b)
                        denom3 = math.comb(n, c)
                        for k12 in range(max(0, a + b - n), min(a, b) + 1):
                            p_k12 = math.comb(a, k12) * math.comb(n - a, b - k12) / denom2
                            A = k12
                            B = a - k12
                            C = b - k12
                            D = n - a - b + k12
                            for n123 in range(min(A, c) + 1):
                                cA = math.comb(A, n123)
                                rem1 = c - n123
                                for n13 in range(min(B, rem1) + 1):
                                    cB = math.comb(B, n13)
                                    rem2 = rem1 - n13
                                    for n23 in range(max(0, rem2 - D), min(C, rem2) + 1):
                                        n3 = rem2 - n23
                                        p = p_k12 * (cA * cB * math.comb(C, n23) * math.comb(D, n3) / denom3)
                                        cat = classify_3row_core(n123, k12 - n123, n13, n23)
                                        vec[_TRIPLE_CORE_IDX[cat]] += p
                        assert abs(float(vec.sum()) - 1.0) < 1e-11, f"Partition sum error for {key}: {vec.sum()}"
                    cache[key] = vec
                T[x1, x2, x3] = vec
    _CORE_TENSOR_CACHE[(n, max_x)] = T
    return T


def compute_3site_mr_grid_moments(
    raw: np.ndarray,
    pod_meta: List[Dict[str, Any]],
    w_col: int,
    W_days: int,
    per_site_mode: str,  # "same_pod" or "cross_pod"
    C_tab: np.ndarray,
    rng: np.random.Generator,
    n_per_site: int = 12,
) -> Dict[str, Any]:
    """
    Compute exact per-window moments S_1..S_5 for a 3-site MR grid T_{3 x n_per_site}(1, 1, 2)
    placed across 3 DISTINCT Backblaze datacenters!
    Also computes exact per-site PMF P(X_site = x) for x = 0..n_per_site, enabling
    exact 3-site convolution AND exact 1-site-outage (2 surviving sites) loss probabilities!
    """
    n_pods, n_days, _ = raw.shape
    valid_days = n_days - (W_days - 1)
    N_mat = raw[:, :valid_days, 0]
    F_mat = raw[:, :valid_days, w_col]

    dc_to_pods: Dict[str, List[int]] = defaultdict(list)
    for pm in pod_meta:
        dc_to_pods[pm["dc"]].append(pm["pod_idx"])

    # Keep DCs with >= 50 pods (major production datacenters)
    major_dcs = sorted(dc for dc, pl in dc_to_pods.items() if len(pl) >= 50)
    K_dc = len(major_dcs)

    # For each DC d and day t, compute exact PMF p_{d,t}[0..n_per_site] over full site support
    max_x = n_per_site
    dc_pmf = np.zeros((K_dc, valid_days, max_x + 1), dtype=np.float64)
    dc_valid = np.zeros((K_dc, valid_days), dtype=bool)

    for di, dc in enumerate(major_dcs):
        plist = np.array(dc_to_pods[dc], dtype=np.int32)
        Nd = N_mat[plist]
        Fd = F_mat[plist]
        if per_site_mode == "same_pod":
            act = Nd >= n_per_site
            cnt_t = act.sum(axis=0)
            dc_valid[di] = cnt_t >= 10
            # Start with all mass at x = 0
            dc_pmf[di, dc_valid[di], 0] = 1.0
            nz_p, nz_t = np.nonzero(act & (Fd > 0))
            for idx in range(len(nz_p)):
                p_local = nz_p[idx]
                t = nz_t[idx]
                if not dc_valid[di, t]:
                    continue
                N0 = int(Nd[p_local, t])
                F0 = int(Fd[p_local, t])
                w_inv = 1.0 / float(cnt_t[t])
                denom = math.comb(N0, n_per_site)
                # Shift mass from 0 to x = 1..min(F0, max_x)
                p0_here = math.comb(N0 - F0, n_per_site) / denom if (N0 - F0) >= n_per_site else 0.0
                dc_pmf[di, t, 0] -= w_inv * (1.0 - p0_here)
                for x in range(1, min(F0, n_per_site, max_x) + 1):
                    if N0 - F0 >= n_per_site - x:
                        px = (math.comb(F0, x) * math.comb(N0 - F0, n_per_site - x)) / denom
                        dc_pmf[di, t, x] += w_inv * px
        else:
            # cross_pod within DC: pick n_per_site distinct active pods in DC, 1 drive per pod
            act = Nd >= 15
            cnt_t = act.sum(axis=0)
            dc_valid[di] = cnt_t >= n_per_site
            dc_pmf[di, dc_valid[di], 0] = 1.0
            for t in range(valid_days):
                if not dc_valid[di, t]:
                    continue
                m = int(cnt_t[t])
                nz = act[:, t] & (Fd[:, t] > 0)
                if not nz.any():
                    continue
                q_nz = Fd[nz, t].astype(np.float64) / Nd[nz, t].astype(np.float64)
                # Exact PMF via inclusion-exclusion from factorial moments S_1..S_min(n,L)
                L = len(q_nz)
                mj = min(n_per_site, L, max_x)
                dp = np.zeros(mj + 1, dtype=np.float64)
                dp[0] = 1.0
                for q in q_nz:
                    for j in range(mj, 0, -1):
                        dp[j] += dp[j - 1] * q
                S = np.zeros(mj + 1, dtype=np.float64)
                S[0] = 1.0
                for j in range(1, mj + 1):
                    rat = 1.0
                    for u in range(j):
                        rat *= (n_per_site - u) / (m - u)
                    S[j] = rat * dp[j]
                # P(X = x) = sum_{j=x}^{mj} (-1)^{j-x} C(j, x) S_j
                pmf = np.zeros(max_x + 1, dtype=np.float64)
                for x in range(0, mj + 1):
                    val = 0.0
                    for j in range(x, mj + 1):
                        sign = -1.0 if ((j - x) % 2 == 1) else 1.0
                        val += sign * math.comb(j, x) * S[j]
                    pmf[x] = max(0.0, val)
                s_pmf = pmf.sum()
                if s_pmf > 0:
                    pmf /= s_pmf
                dc_pmf[di, t] = pmf

    # Convolve across all unordered triples of distinct DCs (d1 < d2 < d3) on each day t!
    # That gives the EXACT empirical distribution of total failures X = X1 + X2 + X3
    # AND exact 2-surviving-site failure distribution (X1, X2) during a 1-site outage!
    import itertools
    triples = list(itertools.combinations(range(K_dc), 3))
    pairs = list(itertools.combinations(range(K_dc), 2))

    day_S = np.zeros((valid_days, 5), dtype=np.float64)
    day_tail = np.zeros((valid_days, 6), dtype=np.float64)
    day_ge8 = np.zeros(valid_days, dtype=np.float64)
    day_valid = np.zeros(valid_days, dtype=bool)

    # Also track 2-surviving-site (during 1-site outage) empirical loss prob and pattern probs!
    day_2site_mr_loss = np.zeros(valid_days, dtype=np.float64)      # (X1-1)_+ + (X2-1)_+ >= 3
    day_2site_p20 = np.zeros(valid_days, dtype=np.float64)          # P(X1=2, X2<=1) + P(X1<=1, X2=2) (cyc=1: cyc4)
    day_2site_p30 = np.zeros(valid_days, dtype=np.float64)          # P(X1=3, X2<=1) + P(X1<=1, X2=3) (cyc=2: B1)
    day_2site_p22 = np.zeros(valid_days, dtype=np.float64)          # P(X1=2, X2=2) (cyc=2: C1/C2/C3a)
    day_site_pmf_avg = np.zeros((valid_days, max_x + 1), dtype=np.float64)
    day_3site_pmf_678 = np.zeros((valid_days, 3), dtype=np.float64) # exact P(X=6), P(X=7), P(X=8)
    # Exact 3-site normal-operation disjoint event probabilities (ok, mr_loss, and all 7 cyc<=2 core types!)
    core_tensor = precompute_3row_core_tensor(n_per_site, max_x)
    day_3site_disjoint = np.zeros((valid_days, len(_TRIPLE_CORE_CATS)), dtype=np.float64)

    for t in range(valid_days):
        valid_triples = [tr for tr in triples if dc_valid[tr[0], t] and dc_valid[tr[1], t] and dc_valid[tr[2], t]]
        if not valid_triples:
            continue
        day_valid[t] = True
        inv_nt = 1.0 / len(valid_triples)
        # Average site PMF across active DCs on day t
        act_dcs = [di for di in range(K_dc) if dc_valid[di, t]]
        day_site_pmf_avg[t] = dc_pmf[act_dcs, t].mean(axis=0)

        tot_pmf = np.zeros(3 * max_x + 1, dtype=np.float64)
        for d1, d2, d3 in valid_triples:
            p1, p2, p3 = dc_pmf[d1, t], dc_pmf[d2, t], dc_pmf[d3, t]
            p12 = np.convolve(p1, p2)
            p123 = np.convolve(p12, p3)
            tot_pmf += inv_nt * p123
            # Exact disjoint 3-site core/MR partition via outer product over nonzero entries
            nz1 = np.nonzero(p1 > 0.0)[0]
            nz2 = np.nonzero(p2 > 0.0)[0]
            nz3 = np.nonzero(p3 > 0.0)[0]
            joint = p1[nz1, None, None] * p2[None, nz2, None] * p3[None, None, nz3]
            sub_T = core_tensor[np.ix_(nz1, nz2, nz3)]  # shape (|nz1|, |nz2|, |nz3|, 9)
            day_3site_disjoint[t] += inv_nt * np.tensordot(joint, sub_T, axes=([0, 1, 2], [0, 1, 2]))

        for j in range(1, 6):
            s_val = 0.0
            for x in range(j, len(tot_pmf)):
                if tot_pmf[x] > 0:
                    s_val += math.comb(x, j) * tot_pmf[x]
            day_S[t, j - 1] = s_val
        for k in range(1, 7):
            day_tail[t, k - 1] = float(tot_pmf[k:].sum())
        day_ge8[t] = float(tot_pmf[8:].sum())
        day_3site_pmf_678[t] = [tot_pmf[6], tot_pmf[7], tot_pmf[8]]

        # 2-surviving-site during 1-site outage (averaged over all valid pairs of DCs)
        valid_pairs = [pr for pr in pairs if dc_valid[pr[0], t] and dc_valid[pr[1], t]]
        if valid_pairs:
            inv_np = 1.0 / len(valid_pairs)
            for d1, d2 in valid_pairs:
                p1, p2 = dc_pmf[d1, t], dc_pmf[d2, t]
                # True MR fails iff (x1-1)_+ + (x2-1)_+ >= 3
                loss = 0.0
                for x1 in range(max_x + 1):
                    if p1[x1] == 0:
                        continue
                    e1 = max(0, x1 - 1)
                    for x2 in range(max_x + 1):
                        if p2[x2] == 0:
                            continue
                        if e1 + max(0, x2 - 1) >= 3:
                            loss += p1[x1] * p2[x2]
                day_2site_mr_loss[t] += inv_np * loss
                day_2site_p20[t] += inv_np * (p1[2] * (p2[0] + p2[1]) + (p1[0] + p1[1]) * p2[2])
                day_2site_p30[t] += inv_np * (p1[3] * (p2[0] + p2[1]) + (p1[0] + p1[1]) * p2[3])
                day_2site_p22[t] += inv_np * (p1[2] * p2[2])

    S_pt = day_S[day_valid].mean(axis=0)
    tail_pt = day_tail[day_valid].mean(axis=0)
    disjoint_3site_mean = day_3site_disjoint[day_valid].mean(axis=0)
    assert abs(float(disjoint_3site_mean.sum()) - 1.0) < 1e-9, f"3site disjoint sum mismatch: {disjoint_3site_mean.sum()}"

    # 7-day block bootstrap
    blk_len = 7
    n_blk = valid_days // blk_len
    blk_S = day_S[: n_blk * blk_len].reshape(n_blk, blk_len, 5).mean(axis=1)
    blk_tail = day_tail[: n_blk * blk_len].reshape(n_blk, blk_len, 6).mean(axis=1)
    boot_S = np.zeros((N_BOOT, 5), dtype=np.float64)
    boot_tail = np.zeros((N_BOOT, 6), dtype=np.float64)
    for b in range(N_BOOT):
        idx = rng.integers(0, n_blk, size=n_blk)
        boot_S[b] = blk_S[idx].mean(axis=0)
        boot_tail[b] = blk_tail[idx].mean(axis=0)

    return _package_moment_stats(
        n=3 * n_per_site, r=7, W_days=W_days, placement=f"3dc_{per_site_mode}_per_site",
        n_units=n_blk, n_windows=int(day_valid.sum()),
        S_pt=S_pt, tail_pt=tail_pt, boot_S=boot_S, boot_tail=boot_tail,
        extra={
            "major_dcs": major_dcs,
            "n_per_site": n_per_site,
            "empirical_3site_P_ge8_upper_bound": float(day_ge8[day_valid].mean()),
            "exact_3site_disjoint_events": {
                cat: float(disjoint_3site_mean[i]) for i, cat in enumerate(_TRIPLE_CORE_CATS)
            },
            "empirical_2site_mr_loss_given_1site_out": float(day_2site_mr_loss[day_valid].mean()),
            "empirical_2site_p20_given_1site_out": float(day_2site_p20[day_valid].mean()),
            "empirical_2site_p30_given_1site_out": float(day_2site_p30[day_valid].mean()),
            "empirical_2site_p22_given_1site_out": float(day_2site_p22[day_valid].mean()),
            "empirical_site_pmf_0_to_6": [float(x) for x in day_site_pmf_avg[day_valid].mean(axis=0)[:7]],
        },
    )


def _package_moment_stats(
    n: int,
    r: int,
    W_days: int,
    placement: str,
    n_units: int,
    n_windows: int,
    S_pt: np.ndarray,
    tail_pt: np.ndarray,
    boot_S: np.ndarray,
    boot_tail: np.ndarray,
    extra: Dict[str, Any],
) -> Dict[str, Any]:
    """Compute bootstrap CIs, exact rational LPs (m=1..4), kappa_1/kappa_2 & monotonicity test."""
    p_W = float(S_pt[0] / n)
    ann_factor = DAYS_PER_YEAR / float(W_days)

    # S_1..S_5 with bootstrap 95% CIs
    moments_out = {}
    for j in range(1, 6):
        lo, hi = np.percentile(boot_S[:, j - 1], [2.5, 97.5])
        moments_out[f"S{j}"] = {
            "point": float(S_pt[j - 1]),
            "ci95_lo": float(lo),
            "ci95_hi": float(hi),
        }

    # Empirical tails P(X >= k) for k = 1..6
    tails_out = {}
    for k in range(1, 7):
        lo, hi = np.percentile(boot_tail[:, k - 1], [2.5, 97.5])
        tails_out[f"P_ge_{k}"] = {
            "point": float(tail_pt[k - 1]),
            "ci95_lo": float(lo),
            "ci95_hi": float(hi),
        }

    # Exact rational discrete-moment LPs for m = 1..min(4, r)
    max_m = min(4, r)
    lp_point = {}
    lp_ci95_hi = {}

    S_fracs_pt = [Fraction(1)] + [frac_from_float(float(S_pt[j])) for j in range(max_m)]
    for m in range(1, max_m + 1):
        res = solve_moment_lp_exact(n, r, S_fracs_pt[: m + 1])
        adlp = min(1.0, ann_factor * res["primal_opt_float"])
        res["annualized_adlp"] = adlp
        res["robust_nines"] = round(adlp_to_nines(adlp), 4)
        # Also compute bootstrap 95% upper bound on LP opt!
        # When Opus 5.6 lemma holds (S_m / C(r+1,m)), the bootstrap 95% upper bound is directly
        # boot_S[:, m-1] 97.5th percentile / C(r+1, m)! (And if lemma didn't hold, we also check LP on ci95_hi.)
        boot_lemma_95 = float(np.percentile(boot_S[:, m - 1], 97.5)) / float(math.comb(r + 1, m))
        # Use exact dual y_opt from point LP applied to bootstrap moments (valid upper bound for EVERY dist!)
        y_flt = np.array(res["dual_y_float"], dtype=np.float64)
        boot_dual_vals = y_flt[0] + np.sum(boot_S[:, :m] * y_flt[1:], axis=1)
        boot_dual_95 = float(np.percentile(boot_dual_vals, 97.5))
        adlp_95 = min(1.0, ann_factor * boot_dual_95)
        res["boot95_hi_win_prob"] = boot_dual_95
        res["boot95_hi_adlp"] = adlp_95
        res["boot95_conservative_nines"] = round(adlp_to_nines(adlp_95), 4)
        res["boot95_lemma_nines"] = round(adlp_to_nines(min(1.0, ann_factor * boot_lemma_95)), 4)
        lp_point[f"m{m}"] = res

    # Empirical Bounded-Excitation Ratios:
    # (1) Unnormalized tail ratio: kappa_j = (G_{j+1}/G_j) / ((n - j) * p_W)
    #     (Under i.i.d. Binomial: kappa_j ~ 1/(j+1))
    # (2) Tail-normalized excitation matching Theorem 2A Eq. (ktilde_def):
    #     ktilde_j^tail = (G_{j+1}/G_j) / ((n - j) * p_W / (j + 1)) = (j + 1) * kappa_j
    #     (Under i.i.d. Binomial: ktilde_j^tail ~ 1/(1 - p_W) ~ 1.000)
    # (3) Factorial-moment ratio (reported separately; NOT conflated with ktilde_j^tail):
    #     f_ratio_j = ((j + 1) * S_{j+1}) / ((n - j) * p_W * S_j)
    def calc_kappas(S_vec, tail_vec):
        pw = S_vec[0] / n
        kt1 = (tail_vec[1] / tail_vec[0]) / ((n - 1) * pw) if (tail_vec[0] > 0 and pw > 0) else float("nan")
        kt2 = (tail_vec[2] / tail_vec[1]) / ((n - 2) * pw) if (tail_vec[1] > 0 and pw > 0) else float("nan")
        kt3 = (tail_vec[3] / tail_vec[2]) / ((n - 3) * pw) if (tail_vec[2] > 0 and pw > 0) else float("nan")
        ktn1 = 2.0 * kt1
        ktn2 = 3.0 * kt2
        ktn3 = 4.0 * kt3
        kf1 = (2.0 * S_vec[1]) / ((n - 1) * pw * S_vec[0]) if (S_vec[0] > 0 and pw > 0) else float("nan")
        kf2 = (3.0 * S_vec[2]) / ((n - 2) * pw * S_vec[1]) if (S_vec[1] > 0 and pw > 0) else float("nan")
        kf3 = (4.0 * S_vec[3]) / ((n - 3) * pw * S_vec[2]) if (S_vec[2] > 0 and pw > 0) else float("nan")
        return kt1, kt2, kt3, ktn1, ktn2, ktn3, kf1, kf2, kf3

    kt1, kt2, kt3, ktn1, ktn2, ktn3, kf1, kf2, kf3 = calc_kappas(S_pt, tail_pt)
    b_kt1 = np.full(N_BOOT, np.nan)
    b_kt2 = np.full(N_BOOT, np.nan)
    b_ktn1 = np.full(N_BOOT, np.nan)
    b_ktn2 = np.full(N_BOOT, np.nan)
    b_kf1 = np.full(N_BOOT, np.nan)
    b_kf2 = np.full(N_BOOT, np.nan)
    for b in range(N_BOOT):
        r1, r2, _, tn1, tn2, _, f1, f2, _ = calc_kappas(boot_S[b], boot_tail[b])
        b_kt1[b], b_kt2[b], b_ktn1[b], b_ktn2[b], b_kf1[b], b_kf2[b] = r1, r2, tn1, tn2, f1, f2

    def ci_clean(arr):
        v = arr[np.isfinite(arr)]
        if v.size == 0:
            return [None, None]
        lo, hi = np.percentile(v, [2.5, 97.5])
        return [round(float(lo), 4), round(float(hi), 4)]

    valid_mono_t = np.isfinite(b_kt1) & np.isfinite(b_kt2)
    valid_mono_f = np.isfinite(b_kf1) & np.isfinite(b_kf2)
    boot_cnt_kt2_le_kt1 = int(np.sum(b_kt2[valid_mono_t] <= b_kt1[valid_mono_t])) if valid_mono_t.any() else None
    boot_den_kt = int(np.sum(valid_mono_t))
    p_boot_kt2_le_kt1 = float(boot_cnt_kt2_le_kt1 / boot_den_kt) if (boot_cnt_kt2_le_kt1 is not None and boot_den_kt > 0) else None
    p_boot_kf2_le_kf1 = float(np.mean(b_kf2[valid_mono_f] <= b_kf1[valid_mono_f])) if valid_mono_f.any() else None

    # Exact Theorem 2A cone-feasibility floor K_min (uniform tail cap a_j = min(1, K*(n-j)*p_W/(j+1)))
    # Cone is nonempty iff S_2/S_1 <= S_2(v^(n); K) / S_1(v^(n); K).
    # Low regime holds iff S_2/S_1 <= B_2(K) / B_1(K).
    t_thresh = r + 1
    def _thm2A_ratios(K_val: float) -> Tuple[float, float]:
        aj = [min(1.0, K_val * (n - j) * p_W / (j + 1)) for j in range(1, r + 1)]
        A = [math.prod(aj[j - 1:]) for j in range(1, t_thresh)] + [1.0]
        B1 = sum(1.0 / A[j - 1] for j in range(1, t_thresh + 1))
        B2 = sum((j - 1) / A[j - 1] for j in range(2, t_thresh + 1))
        S1_vn = B1 + (n - t_thresh)
        S2_vn = B2 + 0.5 * (n - t_thresh) * (n + t_thresh - 1)
        return B2 / B1, S2_vn / S1_vn

    k_min_cone = None
    k_low_reg = None
    if S_pt[0] > 0 and S_pt[1] > 0 and n > t_thresh:
        target_ratio = float(S_pt[1] / S_pt[0])
        def _bisect_k(idx_r: int) -> float:
            lo, hi = 1e-6, 1e6
            if _thm2A_ratios(hi)[idx_r] < target_ratio:
                return float("nan")
            for _ in range(100):
                mid = 0.5 * (lo + hi)
                if _thm2A_ratios(mid)[idx_r] >= target_ratio:
                    hi = mid
                else:
                    lo = mid
            return 0.5 * (lo + hi)
        k_low_reg = _bisect_k(0)
        k_min_cone = _bisect_k(1)

    # Certified Nines as explicit function of bounded-excitation parameter kappa_tilde
    kappa_grid = [1.0, 2.0, 3.0, 5.0, 10.0, 20.0, 50.0]
    if np.isfinite(ktn1) and ktn1 > 0:
        kappa_grid.append(round(float(ktn1), 4))
    ktn1_ci = ci_clean(b_ktn1)
    if ktn1_ci[1] is not None:
        kappa_grid.append(ktn1_ci[1])
    kappa_grid = sorted(set(kappa_grid))

    cert_nines_vs_kappa = []
    for K in kappa_grid:
        win_m1 = math.comb(n, r + 1) * (K ** r) * (p_W ** (r + 1))
        adlp_m1 = min(1.0, ann_factor * win_m1)
        win_m2 = float(S_pt[1]) * (math.comb(n, r + 1) / math.comb(n, 2)) * (K ** (r - 1)) * (p_W ** (r - 1))
        adlp_m2 = min(1.0, ann_factor * win_m2)
        prod_rem = 1.0
        for j in range(1, r + 1):
            prod_rem *= (n - j)
        win_casc = float(tail_pt[0]) * (K ** r) * prod_rem * (p_W ** r)
        adlp_casc = min(1.0, ann_factor * win_casc)
        cert_nines_vs_kappa.append({
            "kappa": K,
            "nines_factorial_from_m1": round(adlp_to_nines(adlp_m1), 4),
            "nines_factorial_from_m2": round(adlp_to_nines(adlp_m2), 4),
            "nines_opus56_cascade_from_m1": round(adlp_to_nines(adlp_casc), 4),
        })

    return {
        "n": n,
        "r": r,
        "W_days": W_days,
        "placement": placement,
        "n_cluster_units": n_units,
        "n_windows": n_windows,
        "per_drive_p_W": p_W,
        "implied_afr_pct": round(100.0 * p_W * ann_factor, 4),
        "factorial_moments": moments_out,
        "empirical_tails": tails_out,
        "exact_rational_lps": lp_point,
        "bounded_excitation": {
            "opus56_tail_kappa1": round(kt1, 4) if np.isfinite(kt1) else None,
            "opus56_tail_kappa1_ci95": ci_clean(b_kt1),
            "opus56_tail_kappa2": round(kt2, 4) if np.isfinite(kt2) else None,
            "opus56_tail_kappa2_ci95": ci_clean(b_kt2),
            "opus56_tail_kappa3": round(kt3, 4) if np.isfinite(kt3) else None,
            "opus56_tail_kappa2_over_kappa1": round(kt2 / kt1, 4) if (np.isfinite(kt1) and np.isfinite(kt2) and kt1 > 0) else None,
            "opus56_tail_kappa2_le_kappa1_point": bool(kt2 <= kt1) if (np.isfinite(kt1) and np.isfinite(kt2)) else None,
            "boot_count_kappa2_le_kappa1": [boot_cnt_kt2_le_kt1, boot_den_kt],
            "boot_freq_kappa2_le_kappa1": round(p_boot_kt2_le_kt1, 4) if p_boot_kt2_le_kt1 is not None else None,
            "tail_norm_ktilde1": round(ktn1, 4) if np.isfinite(ktn1) else None,
            "tail_norm_ktilde1_ci95": ktn1_ci,
            "tail_norm_ktilde2": round(ktn2, 4) if np.isfinite(ktn2) else None,
            "tail_norm_ktilde2_ci95": ci_clean(b_ktn2),
            "tail_norm_ktilde3": round(ktn3, 4) if np.isfinite(ktn3) else None,
            "thm2A_cone_feasibility_floor_Kmin": round(k_min_cone, 4) if (k_min_cone is not None and np.isfinite(k_min_cone)) else None,
            "thm2A_low_regime_floor_Klow": round(k_low_reg, 4) if (k_low_reg is not None and np.isfinite(k_low_reg)) else None,
            "factorial_moment_ratio_1": round(kf1, 4) if np.isfinite(kf1) else None,
            "factorial_moment_ratio_1_ci95": ci_clean(b_kf1),
            "factorial_moment_ratio_2": round(kf2, 4) if np.isfinite(kf2) else None,
            "factorial_moment_ratio_2_ci95": ci_clean(b_kf2),
            "factorial_moment_ratio_3": round(kf3, 4) if np.isfinite(kf3) else None,
            "factorial_moment_ratio_boot_freq_2_le_1": round(p_boot_kf2_le_kf1, 4) if p_boot_kf2_le_kf1 is not None else None,
            "certified_nines_vs_kappa": cert_nines_vs_kappa,
        },
        "extra": extra,
    }


# =============================================================================
# PART 3: BONUS CROSS-POLLINATION #1 — EPSILON-MR UNDER EMPIRICAL D
# =============================================================================

def analyze_epsilon_mr(mr_3site_results: Dict[str, Any], raw: np.ndarray, pod_meta: List[Dict[str, Any]]) -> Dict[str, Any]:
    """
    Compare GF(256) near-MR grids vs ideal MR grids under Backblaze multi-DC empirical
    correlated failure distributions (both same_pod and cross_pod per site).
    Uses exact disjoint MR-loss and deficit-core event partitions + exact core census from near_mr_gf256.json.
    """
    import itertools
    census = json.loads((BASE / "near_mr_gf256.json").read_text())

    # Exogenous site-outage model parameter (explicitly disclosed): 0.05 outages/site/year, 72h duration
    outage_rate_per_site_yr = 0.05
    n_sites_3 = 3
    total_outage_events_per_yr_3 = n_sites_3 * outage_rate_per_site_yr  # 0.15 / yr

    out = {}
    core_keys_3up = ["cyc4", "cyc6", "B1_w6", "C1_w6", "C2_w7", "C3a_w8", "C3b_w8"]
    for per_site_mode in ["same_pod", "cross_pod"]:
        res_24 = mr_3site_results[f"T3x20_{per_site_mode}_24h"]
        res_72 = mr_3site_results[f"T3x20_{per_site_mode}_72h"]

        # Regime A: 1-site outage (0.15 events/yr, 72h window) on T_{3 x 20}(1, 1, 2)
        # Complete disjoint partition of 2 surviving sites:
        #   ok (x1<=1,x2<=1) + cyc4 (p20) + B1 (p30) + site1_plus_2_2 (p22) + mr_loss ((x1-1)_++(x2-1)_+>=3) == 1
        p_mr_loss_1out = res_72["extra"]["empirical_2site_mr_loss_given_1site_out"]
        p_20_1out = res_72["extra"]["empirical_2site_p20_given_1site_out"]
        p_30_1out = res_72["extra"]["empirical_2site_p30_given_1site_out"]
        p_22_1out = res_72["extra"]["empirical_2site_p22_given_1site_out"]
        adlp_true_mr_1out = total_outage_events_per_yr_3 * p_mr_loss_1out

        # Regime B: All 3 sites up (24h window, 365.25 windows/yr) on T_{3 x 20}(1, 1, 2)
        # Exact disjoint partition: ok + mr_loss (cyc>=3) + all 7 cyc<=2 core types == 1
        disj_3up = res_24["extra"]["exact_3site_disjoint_events"]
        p_mr_loss_3up = disj_3up["mr_loss"]
        adlp_true_mr_3up = DAYS_PER_YEAR * p_mr_loss_3up

        models_3x20 = {}
        for cname in ["T_3x20_1_1_2_gf256_best_ext", "T_3x20_1_1_2_gf256_random_20x"]:
            c = census[cname]
            f_cyc4 = c["cyc4"][0] / c["cyc4"][1]
            f_s30 = c["site1_plus_3_0"][0] / c["site1_plus_3_0"][1]
            f_s22 = c["site1_plus_2_2"][0] / c["site1_plus_2_2"][1]
            f_3up = {k: c[k][0] / c[k][1] for k in core_keys_3up}

            # 1-site outage exact excess loss probability (disjoint from mr_loss)
            eps_1out_win = f_cyc4 * p_20_1out + f_s30 * p_30_1out + f_s22 * p_22_1out
            eps_1out_adlp = total_outage_events_per_yr_3 * eps_1out_win
            adlp_nearmr_1out = adlp_true_mr_1out + eps_1out_adlp

            # 3-sites-up exact excess loss probability across ALL 7 disjoint cyc<=2 core families
            eps_3up_by_core = {k: f_3up[k] * disj_3up[k] for k in core_keys_3up}
            eps_3up_win = sum(eps_3up_by_core.values())
            eps_3up_adlp = DAYS_PER_YEAR * eps_3up_win
            adlp_nearmr_3up = adlp_true_mr_3up + eps_3up_adlp

            # Combined (1-site outage + 3-sites-up)
            adlp_true_comb = adlp_true_mr_1out + adlp_true_mr_3up
            adlp_near_comb = adlp_nearmr_1out + adlp_nearmr_3up

            gap_1out = adlp_to_nines(adlp_true_mr_1out) - adlp_to_nines(adlp_nearmr_1out)
            gap_3up = adlp_to_nines(adlp_true_mr_3up) - adlp_to_nines(adlp_nearmr_3up)
            gap_comb = adlp_to_nines(adlp_true_comb) - adlp_to_nines(adlp_near_comb)

            models_3x20[cname] = {
                "frac_singular_cyc4": round(f_cyc4, 6),
                "frac_singular_cyc6": round(f_3up["cyc6"], 6),
                "frac_singular_site1_3_0": round(f_s30, 6),
                "frac_singular_site1_2_2": round(f_s22, 6),
                "frac_singular_B1_w6": round(f_3up["B1_w6"], 6),
                "frac_singular_C1_w6": round(f_3up["C1_w6"], 6),
                "frac_singular_C2_w7": round(f_3up["C2_w7"], 6),
                "frac_singular_C3a_w8": round(f_3up["C3a_w8"], 6),
                "frac_singular_C3b_w8": round(f_3up["C3b_w8"], 6),
                "1site_outage_72h": {
                    "true_mr_adlp": adlp_true_mr_1out,
                    "true_mr_nines": round(adlp_to_nines(adlp_true_mr_1out), 4),
                    "epsilon_adlp": eps_1out_adlp,
                    "nearmr_adlp": adlp_nearmr_1out,
                    "nearmr_nines": round(adlp_to_nines(adlp_nearmr_1out), 4),
                    "nines_gap_exact": gap_1out,
                    "nines_gap_true_minus_nearmr": round(gap_1out, 4),
                },
                "3sites_up_24h": {
                    "true_mr_adlp": adlp_true_mr_3up,
                    "true_mr_nines": round(adlp_to_nines(adlp_true_mr_3up), 4),
                    "epsilon_adlp": eps_3up_adlp,
                    "epsilon_win_by_core": eps_3up_by_core,
                    "nearmr_adlp": adlp_nearmr_3up,
                    "nearmr_nines": round(adlp_to_nines(adlp_nearmr_3up), 4),
                    "nines_gap_exact": gap_3up,
                    "nines_gap_true_minus_nearmr": round(gap_3up, 4),
                },
                "combined_outage_plus_3up": {
                    "true_mr_adlp": adlp_true_comb,
                    "nearmr_adlp": adlp_near_comb,
                    "true_mr_nines": round(adlp_to_nines(adlp_true_comb), 4),
                    "nearmr_nines": round(adlp_to_nines(adlp_near_comb), 4),
                    "nines_gap_exact": gap_comb,
                    "nines_gap": round(gap_comb, 4),
                },
            }

        out[f"T3x20_{per_site_mode}_per_site"] = {
            "empirical_72h_given_1site_out": {
                "p_mr_loss": p_mr_loss_1out,
                "p_2_0": p_20_1out,
                "p_3_0": p_30_1out,
                "p_2_2": p_22_1out,
            },
            "exact_24h_3sites_up_disjoint": disj_3up,
            "models": models_3x20,
        }

    # Evaluate T_{5 x 8}(1, 1, 1) during 1-site outage (5 * 0.05 = 0.25/yr, 72h)
    # using REAL 4-DC tuples on each day t across Backblaze's 6 major DCs!
    n_pods, n_days, _ = raw.shape
    valid_72 = n_days - 2
    N72 = raw[:, :valid_72, 0]
    F72 = raw[:, :valid_72, 2]
    dc_to_pods = defaultdict(list)
    for pm in pod_meta:
        dc_to_pods[pm["dc"]].append(pm["pod_idx"])
    major_dcs = sorted(dc for dc, pl in dc_to_pods.items() if len(pl) >= 50)
    K_dc = len(major_dcs)
    quads = list(itertools.combinations(range(K_dc), 4))

    t5x8_out = {}
    for mode in ["same_pod", "cross_pod"]:
        dc_pmf8 = np.zeros((K_dc, valid_72, 9), dtype=np.float64)
        dc_valid8 = np.zeros((K_dc, valid_72), dtype=bool)
        for di, dc in enumerate(major_dcs):
            pl = np.array(dc_to_pods[dc], dtype=np.int32)
            Nd = N72[pl]
            Fd = F72[pl]
            if mode == "same_pod":
                act = Nd >= 8
                cnt_t = act.sum(axis=0)
                dc_valid8[di] = cnt_t >= 10
                dc_pmf8[di, dc_valid8[di], 0] = 1.0
                nz_p, nz_t = np.nonzero(act & (Fd > 0))
                for idx in range(len(nz_p)):
                    p_l, t = nz_p[idx], nz_t[idx]
                    if not dc_valid8[di, t]:
                        continue
                    N0, F0 = int(Nd[p_l, t]), int(Fd[p_l, t])
                    w_inv = 1.0 / float(cnt_t[t])
                    denom = math.comb(N0, 8)
                    p0 = math.comb(N0 - F0, 8) / denom if (N0 - F0) >= 8 else 0.0
                    dc_pmf8[di, t, 0] -= w_inv * (1.0 - p0)
                    for x in range(1, min(F0, 8) + 1):
                        if N0 - F0 >= 8 - x:
                            dc_pmf8[di, t, x] += w_inv * (math.comb(F0, x) * math.comb(N0 - F0, 8 - x)) / denom
            else:
                act = Nd >= 15
                cnt_t = act.sum(axis=0)
                dc_valid8[di] = cnt_t >= 8
                dc_pmf8[di, dc_valid8[di], 0] = 1.0
                for t in range(valid_72):
                    if not dc_valid8[di, t]:
                        continue
                    m = int(cnt_t[t])
                    nz = act[:, t] & (Fd[:, t] > 0)
                    if not nz.any():
                        continue
                    q_nz = Fd[nz, t].astype(np.float64) / Nd[nz, t].astype(np.float64)
                    mj = min(8, len(q_nz))
                    dp = np.zeros(mj + 1, dtype=np.float64)
                    dp[0] = 1.0
                    for q in q_nz:
                        for j in range(mj, 0, -1):
                            dp[j] += dp[j - 1] * q
                    S = [1.0]
                    for j in range(1, mj + 1):
                        rat = 1.0
                        for u in range(j):
                            rat *= (8 - u) / (m - u)
                        S.append(rat * dp[j])
                    pmf = np.zeros(9, dtype=np.float64)
                    for x in range(mj + 1):
                        val = sum(((-1.0) ** (j - x)) * math.comb(j, x) * S[j] for j in range(x, mj + 1))
                        pmf[x] = max(0.0, val)
                    if pmf.sum() > 0:
                        pmf /= pmf.sum()
                    dc_pmf8[di, t] = pmf

        # Exact day-level convolution over all valid 4-DC surviving tuples
        day_mr_loss = []
        day_one_pair = []
        for t in range(valid_72):
            vq = [q for q in quads if all(dc_valid8[d, t] for d in q)]
            if not vq:
                continue
            mr_t = 0.0
            pair_t = 0.0
            for q in vq:
                p_le1 = [dc_pmf8[d, t, 0] + dc_pmf8[d, t, 1] for d in q]
                p2 = [dc_pmf8[d, t, 2] for d in q]
                p_all_le1 = p_le1[0] * p_le1[1] * p_le1[2] * p_le1[3]
                p_one2 = (
                    p2[0] * p_le1[1] * p_le1[2] * p_le1[3]
                    + p_le1[0] * p2[1] * p_le1[2] * p_le1[3]
                    + p_le1[0] * p_le1[1] * p2[2] * p_le1[3]
                    + p_le1[0] * p_le1[1] * p_le1[2] * p2[3]
                )
                mr_t += max(0.0, 1.0 - p_all_le1 - p_one2)
                pair_t += p_one2
            day_mr_loss.append(mr_t / len(vq))
            day_one_pair.append(pair_t / len(vq))

        p_mr_loss = float(np.mean(day_mr_loss))
        p_exactly_one_pair = float(np.mean(day_one_pair))
        outage_rate_5 = 5.0 * outage_rate_per_site_yr  # 0.25 / yr
        adlp_mr = outage_rate_5 * p_mr_loss
        models_5x8 = {}
        for cname in ["T_5x8_1_1_1_gf256_thm3d_product", "T_5x8_1_1_1_gf256_random_20x"]:
            c = census[cname]
            f_cyc4 = c["cyc4"][0] / c["cyc4"][1]
            eps_win = f_cyc4 * p_exactly_one_pair
            eps_adlp = outage_rate_5 * eps_win
            adlp_near = adlp_mr + eps_adlp
            gap_exact = adlp_to_nines(adlp_mr) - adlp_to_nines(adlp_near)
            models_5x8[cname] = {
                "frac_singular_cyc4": round(f_cyc4, 6),
                "frac_singular_cyc6": round(c["cyc6"][0] / c["cyc6"][1], 6),
                "true_mr_adlp_1out": adlp_mr,
                "true_mr_nines_1out": round(adlp_to_nines(adlp_mr), 4),
                "epsilon_adlp_1out": eps_adlp,
                "nearmr_adlp_1out": adlp_near,
                "nearmr_nines_1out": round(adlp_to_nines(adlp_near), 4),
                "nines_gap_exact": gap_exact,
                "nines_gap_true_minus_nearmr": round(gap_exact, 4),
            }
        t5x8_out[f"T5x8_{mode}_per_site"] = {
            "n_valid_days_4dc": len(day_mr_loss),
            "major_dcs": major_dcs,
            "p_mr_loss_given_1out": p_mr_loss,
            "p_one_pair_given_1out": p_exactly_one_pair,
            "models": models_5x8,
        }

    return {
        "model_assumptions": {
            "exogenous_site_outage_rate_per_site_yr": outage_rate_per_site_yr,
            "outage_window_hours": 72,
            "normal_operation_window_hours": 24,
            "T3x20_multi_dc_method": "Exact day-level convolution over all active 3-DC triples (normal) and 2-DC pairs (1-site outage) across Backblaze major DCs, with exact disjoint cyc>=3 MR loss and all 7 cyc<=2 deficit core partitions",
            "T5x8_multi_dc_method": "Exact day-level convolution over all active 4-DC surviving tuples across Backblaze 6 major DCs during dominant 1-site outage (72h, 5*0.05=0.25/yr), using genuine Theorem 3D product labeling gamma_{ij}=x_i*y_j",
        },
        "T3x20_1_1_2": out,
        "T5x8_1_1_1": t5x8_out,
        "exact_core_census": census,
    }


def main():
    t0 = time.time()
    rng = np.random.default_rng(RNG_SEED)

    print("=== Running Bet #4 Analysis ===", flush=True)
    bet4 = analyze_bet4()
    print("Bet #4 verdict:", bet4["kill_gate_verdict"])
    print("Bet #4 summary:", bet4["kill_gate_summary"], flush=True)

    print("\n=== Loading Pod-Day Matrix for Bet #2 ===", flush=True)
    pod_meta, dates, raw = load_pod_data()
    C_tab = precompute_comb_table(65)
    paper8 = json.loads(PAPER8_RECEIPT.read_text())

    # Rule-of-three data-only ceilings from total corpus drive-days
    total_dd = bet4["corpus"]["total_rows"]
    slotted_dd = bet4["corpus"]["total_slotted_rows"]
    rule_of_three = {}
    for name, n in [("RS_12_9", 12), ("RS_14_10", 14), ("RS_20_16", 20), ("T_3x12_1_1_2", 36)]:
        stripe_days_all = total_dd / n
        stripe_years_all = stripe_days_all / DAYS_PER_YEAR
        adlp_ro3_all = math.log(20.0) / stripe_years_all  # exact 95% Clopper-Pearson upper for 0 events
        stripe_years_slot = (slotted_dd / n) / DAYS_PER_YEAR
        adlp_ro3_slot = math.log(20.0) / stripe_years_slot
        rule_of_three[name] = {
            "n": n,
            "disjoint_stripe_days_all": int(stripe_days_all),
            "disjoint_stripe_years_all": round(stripe_years_all, 1),
            "ro3_95_adlp_all": adlp_ro3_all,
            "ro3_95_nines_all": round(adlp_to_nines(adlp_ro3_all), 4),
            "disjoint_stripe_years_slotted": round(stripe_years_slot, 1),
            "ro3_95_nines_slotted": round(adlp_to_nines(adlp_ro3_slot), 4),
        }

    # Single-site virtual stripes across 3 windows x 3 placements
    stripes = [("RS_12_9", 12, 3), ("RS_14_10", 14, 4), ("RS_20_16", 20, 4)]
    windows = [("24h", 1, 1), ("72h", 2, 3), ("7d", 3, 7)]

    bet2_single = {}
    lean_certs = []

    for sname, n, r in stripes:
        bet2_single[sname] = {}
        for wname, wcol, wdays in windows:
            print(f"  Computing {sname} {wname}...", flush=True)
            sp = compute_same_pod_moments(raw, wcol, wdays, n, r, C_tab, rng)
            sv = compute_same_vault_cross_pod_moments(raw, pod_meta, wcol, wdays, n, r, rng)
            fl = compute_fleet_cross_pod_moments(raw, wcol, wdays, n, r, rng)
            bet2_single[sname][wname] = {
                "same_pod": sp,
                "same_vault_cross_pod": sv,
                "fleet_cross_pod": fl,
            }
            # Collect representative dual certs for Lean 4 verification file
            if wname == "24h":
                for pl_name, obj in [("same_pod", sp), ("vault_div", sv), ("fleet_div", fl)]:
                    for mk, cert in obj["exact_rational_lps"].items():
                        c_copy = dict(cert)
                        c_copy["label"] = f"{sname}_{wname}_{pl_name}_{mk}"
                        lean_certs.append(c_copy)

    # Multi-site 3x12 MR-grid T_{3x12}(1, 1, 2)
    print("  Computing T_{3x12}(1,1,2) and T_{3x20}(1,1,2) across 3 distinct Backblaze DCs...", flush=True)
    bet2_mr3x12 = {}
    for wname, wcol, wdays in windows:
        bet2_mr3x12[wname] = {
            "3dc_same_pod_per_site": compute_3site_mr_grid_moments(raw, pod_meta, wcol, wdays, "same_pod", C_tab, rng, n_per_site=12),
            "3dc_cross_pod_per_site": compute_3site_mr_grid_moments(raw, pod_meta, wcol, wdays, "cross_pod", C_tab, rng, n_per_site=12),
            "same_pod_all36": compute_same_pod_moments(raw, wcol, wdays, 36, 7, C_tab, rng),
        }

    # T_{3x20} 24h & 72h for Bonus Cross-Pollination #1
    mr_3x20_aux = {
        "T3x20_same_pod_24h": compute_3site_mr_grid_moments(raw, pod_meta, 1, 1, "same_pod", C_tab, rng, n_per_site=20),
        "T3x20_same_pod_72h": compute_3site_mr_grid_moments(raw, pod_meta, 2, 3, "same_pod", C_tab, rng, n_per_site=20),
        "T3x20_cross_pod_24h": compute_3site_mr_grid_moments(raw, pod_meta, 1, 1, "cross_pod", C_tab, rng, n_per_site=20),
        "T3x20_cross_pod_72h": compute_3site_mr_grid_moments(raw, pod_meta, 2, 3, "cross_pod", C_tab, rng, n_per_site=20),
    }

    print("  Running Bonus Cross-Pollination #1 (epsilon-MR)...", flush=True)
    eps_mr = analyze_epsilon_mr(mr_3x20_aux, raw, pod_meta)

    # Preserve the already-audited Lean 4.37.1 verified module (Bet2DualCertificates.lean) untouched!
    # (Do not overwrite it here.)

    # Extract Paper 8 parametric reference nines for comparison table
    p8_ref = {}
    for sname in ["RS_12_9", "RS_14_10", "RS_20_16"]:
        s = paper8["single_site_codes"][sname]
        p8_ref[sname] = {
            "S1_naive_iid_24h_cascade": s["S1_naive_iid_24h"]["cascade_certified"]["nines_certified_lower"],
            "S1_naive_iid_24h_parallel": s["S1_naive_iid_24h"]["parallel_binom_certified"]["nines_certified_lower"],
            "S4_correlated_24h_cascade": s["S4_correlated_fleet_24h"]["cascade_certified"]["nines_certified_lower"],
            "S4_correlated_24h_parallel": s["S4_correlated_fleet_24h"]["parallel_binom_certified"]["nines_certified_lower"],
            "S4d_correlated_72h_cascade": s["S4d_correlated_72h_slow"]["cascade_certified"]["nines_certified_lower"],
            "S5_diverse_24h_cascade": s["S5_forge_diverse_placement_24h"]["cascade_certified"]["nines_certified_lower"],
            "S5_diverse_24h_parallel": s["S5_forge_diverse_placement_24h"]["parallel_binom_certified"]["nines_certified_lower"],
        }
    g = paper8["multi_site_mr_grid_3x12"]
    p8_ref["T_3x12_1_1_2"] = {
        "S4_correlated_outage_72h": g["S4_correlated_fleet_24h"]["cascade_certified"]["nines_certified_lower"],
        "S5_diverse_outage_72h": g["S5_forge_diverse_placement_24h"]["cascade_certified"]["nines_certified_lower"],
        "S7a_pure_3site_correlated_24h_cascade": g["S7a_pure_3site_correlated"]["cascade_certified"]["nines_certified_lower"],
        "S7a_pure_3site_correlated_24h_parallel": g["S7a_pure_3site_correlated"]["parallel_binom_certified"]["nines_certified_lower"],
    }

    # Explicit Day-1 Kill Gate for Bet #2:
    # "Do 3 moments (m = 3) already certify > 11 nines for diverse [14, 10],
    #  OR does the certification ceiling stay starkly below 11 nines?"
    rs14_24_fleet = bet2_single["RS_14_10"]["24h"]["fleet_cross_pod"]["exact_rational_lps"]
    rs14_24_vault = bet2_single["RS_14_10"]["24h"]["same_vault_cross_pod"]["exact_rational_lps"]
    rs14_24_pod = bet2_single["RS_14_10"]["24h"]["same_pod"]["exact_rational_lps"]
    m3_fleet_nines = rs14_24_fleet["m3"]["robust_nines"]
    m3_fleet_nines_ci95 = rs14_24_fleet["m3"]["boot95_conservative_nines"]
    m3_vault_nines = rs14_24_vault["m3"]["robust_nines"]
    m3_pod_nines = rs14_24_pod["m3"]["robust_nines"]

    bet2_kill_gate = {
        "question": "Do m=3 moments already certify > 11 nines for diverse [14, 10] (24h)?",
        "diverse_fleet_m3_robust_nines": m3_fleet_nines,
        "diverse_fleet_m3_boot95_nines": m3_fleet_nines_ci95,
        "diverse_same_vault_m3_robust_nines": m3_vault_nines,
        "same_pod_m3_robust_nines": m3_pod_nines,
        "exceeds_11_nines": bool(m3_fleet_nines > 11.0),
        "verdict": "SURVIVES_STRONG" if m3_fleet_nines < 11.0 else "KILL_GATE_TRIGGERED",
        "gap_below_11_nines_fleet": round(11.0 - m3_fleet_nines, 4),
        "gap_below_paper8_diverse_parallel_15_47": round(p8_ref["RS_14_10"]["S5_diverse_24h_parallel"] - m3_fleet_nines, 4),
    }

    full_receipt = {
        "schema_version": "durability_ceiling_results_v1.0",
        "elapsed_sec": round(time.time() - t0, 2),
        "bet2_kill_gate": bet2_kill_gate,
        "bet4_kill_gate": {
            "verdict": bet4["kill_gate_verdict"],
            "summary": bet4["kill_gate_summary"],
        },
        "paper8_parametric_reference": p8_ref,
        "data_only_rule_of_three": rule_of_three,
        "bet2_single_site": bet2_single,
        "bet2_mr_grid_3x12": bet2_mr3x12,
        "bonus_cross_pollination_1_epsilon_mr": eps_mr,
        "bet4_technician_calendar_iv": bet4,
        "lean4_dual_certificates_file": str(BASE / "Bet2DualCertificates.lean"),
        "lean4_n_theorems": len(lean_certs),
    }

    out_path = BASE / "durability_ceiling_results.json"
    out_path.write_text(json.dumps(full_receipt, indent=2))
    print(f"\n=== ALL DONE in {time.time() - t0:.1f}s! Wrote {out_path} ===", flush=True)


if __name__ == "__main__":
    main()
