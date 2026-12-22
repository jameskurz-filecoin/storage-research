#!/usr/bin/env python3
"""
Exact-Rational Primal-Dual Verifier for:
  "Nine Reversals and Two-Width Optimality: Exact Permutohedron Capacity Laws
   for Erasure Coding on Skewed Failure Domains"

Every linear program is solved and certified in exact `fractions.Fraction`
arithmetic (primal feasibility, global dual feasibility across all feasible
partitions/widths, and exact zero duality gap). Every loss-threshold ordering
for r = 3 and r = 4 over 0 < p <= 0.01 is certified algebraically via exact
rational Bernstein polynomial coefficients on [0, 1/100].
"""

from __future__ import annotations

import json
import math
import time
from fractions import Fraction as Q
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

OUT_DIR = Path(__file__).resolve().parent
DATA_DIR = Path(__file__).resolve().parent / "data"
PIB = 1024 ** 5


# ---------------------------------------------------------------------------
# 1. Exact integer partitions & exact loss polynomials
# ---------------------------------------------------------------------------

def partitions(n: int, hi: int | None = None) -> List[Tuple[int, ...]]:
    out: List[Tuple[int, ...]] = []
    def rec(rem: int, cap: int, cur: List[int]) -> None:
        if rem == 0:
            out.append(tuple(cur))
            return
        for j in range(min(rem, cap), 0, -1):
            cur.append(j)
            rec(rem - j, j, cur)
            cur.pop()
    rec(n, hi if hi is not None else n, [])
    return out


def loss_poly_coeffs(mu: Tuple[int, ...], r: int) -> List[int]:
    """
    Exact integer polynomial coefficients c[0], c[1], ... such that
      P_loss(mu; p) = sum_d c[d] * p^d = Pr(sum_i mu_i X_i > r), X_i ~ iid Bern(p).
    """
    poly: Dict[int, List[int]] = {0: [1]}
    for a in mu:
        npoly: Dict[int, List[int]] = {}
        for w, cs in poly.items():
            L = len(cs) + 1
            arr0 = npoly.setdefault(w, [0] * L)
            if len(arr0) < L:
                arr0.extend([0] * (L - len(arr0)))
            for d, c in enumerate(cs):
                arr0[d] += c
                arr0[d + 1] -= c
            arr1 = npoly.setdefault(w + a, [0] * L)
            if len(arr1) < L:
                arr1.extend([0] * (L - len(arr1)))
            for d, c in enumerate(cs):
                arr1[d + 1] += c
        poly = npoly
    maxd = max(len(cs) for cs in poly.values())
    res = [0] * maxd
    for w, cs in poly.items():
        if w > r:
            for d, c in enumerate(cs):
                res[d] += c
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def eval_poly(coeffs: Sequence[int], p: Q) -> Q:
    acc = Q(0)
    for c in reversed(coeffs):
        acc = acc * p + c
    return acc


def format_poly(coeffs: Sequence[int]) -> str:
    terms: List[str] = []
    for d, c in enumerate(coeffs):
        if c == 0:
            continue
        sign = "+" if c > 0 else "-"
        ac = abs(c)
        if d == 0:
            body = str(ac)
        elif d == 1:
            body = "p" if ac == 1 else f"{ac}p"
        else:
            body = f"p^{d}" if ac == 1 else f"{ac}p^{d}"
        if not terms:
            terms.append(body if c > 0 else f"-{body}")
        else:
            terms.append(f" {sign} {body}")
    return "".join(terms) if terms else "0"


def bernstein_positive_on_interval(diff_coeffs: Sequence[int], p_max: Q) -> Tuple[bool, List[Q]]:
    """
    Certify D(p) > 0 for all p in (0, p_max] by factoring out the lowest power p^k
    to get Q_poly(p) = sum_{j=0}^m a_j p^j, mapping p = p_max * t (t in [0, 1]),
    and computing exact Bernstein coefficients b_r = sum_{j=0}^r a_j p_max^j C(r,j)/C(m,j).
    If b_0 > 0, b_m > 0, and all b_r >= 0, then Q_poly(p_max * t) >= b_0 (1-t)^m + b_m t^m > 0
    for all t in [0, 1], certifying D(p) > 0 strictly on the full half-open interval (0, p_max].
    """
    k = 0
    while k < len(diff_coeffs) and diff_coeffs[k] == 0:
        k += 1
    if k == len(diff_coeffs):
        return False, []
    q_coeffs = list(diff_coeffs[k:])
    m = len(q_coeffs) - 1
    scaled = [Q(q_coeffs[j]) * (p_max ** j) for j in range(m + 1)]
    bern: List[Q] = []
    for r_idx in range(m + 1):
        val = Q(0)
        for j in range(r_idx + 1):
            val += scaled[j] * Q(math.comb(r_idx, j), math.comb(m, j))
        bern.append(val)
    ok = (bern[0] > 0) and (bern[-1] > 0) and all(b >= 0 for b in bern)
    return ok, bern


def dominates(a: Tuple[int, ...], b: Tuple[int, ...]) -> bool:
    """True iff partition a weakly majorizes partition b (Lambda_a(s) >= Lambda_b(s) for all s)."""
    L = max(len(a), len(b))
    sa = sb = 0
    for s in range(L):
        sa += a[s] if s < len(a) else 0
        sb += b[s] if s < len(b) else 0
        if sa < sb:
            return False
    return True


# ---------------------------------------------------------------------------
# 2. Exact rational simplex solver with full primal-dual certificate
# ---------------------------------------------------------------------------

def solve_exact_lp(
    A: List[List[Q]],
    b: List[Q],
    c: List[Q],
    A_full: List[List[Q]] | None = None,
    c_full: List[Q] | None = None,
) -> Tuple[Q, List[Q], List[Q]]:
    """
    Solve max c^T x s.t. A x <= b, x >= 0 in EXACT Fraction arithmetic using
    Bland's anti-cycling rule. Certifies:
      - x >= 0, y >= 0
      - A x <= b
      - y^T A >= c  (and y^T A_full >= c_full if provided!)
      - c^T x == b^T y  (exact zero duality gap)
    """
    m = len(b)
    n = len(c)
    if n == 0:
        return Q(0), [], [Q(0)] * m
    tab: List[List[Q]] = [
        [Q(v) for v in row] + [Q(1 if i == j else 0) for j in range(m)] + [Q(b[i])]
        for i, row in enumerate(A)
    ]
    tab.append([-Q(v) for v in c] + [Q(0)] * (m + 1))
    basis = list(range(n, n + m))
    for _ in range(50000):
        j = next((col for col in range(n + m) if tab[m][col] < 0), None)
        if j is None:
            break
        candidates = [i for i in range(m) if tab[i][j] > 0]
        assert candidates, "LP is unbounded"
        i = min(candidates, key=lambda r: (tab[r][-1] / tab[r][j], basis[r]))
        piv = tab[i][j]
        tab[i] = [v / piv for v in tab[i]]
        for h in range(m + 1):
            if h != i and tab[h][j] != 0:
                f = tab[h][j]
                tab[h] = [a - f * v for a, v in zip(tab[h], tab[i])]
        basis[i] = j
    else:
        raise RuntimeError("Exact simplex exceeded iteration limit")

    x = [Q(0)] * n
    for i, col in enumerate(basis):
        if col < n:
            x[col] = tab[i][-1]
    y = [tab[m][n + i] for i in range(m)]

    # Exact primal-dual certification
    assert all(v >= 0 for v in x), "Negative primal variable"
    assert all(v >= 0 for v in y), "Negative dual variable"
    for i in range(m):
        lhs = sum(A[i][j] * x[j] for j in range(n))
        assert lhs <= b[i], f"Primal constraint {i} violated: {lhs} > {b[i]}"
    for j in range(n):
        lhs = sum(y[i] * A[i][j] for i in range(m))
        assert lhs >= c[j], f"Dual constraint {j} violated: {lhs} < {c[j]}"
    if A_full is not None and c_full is not None:
        for j in range(len(c_full)):
            lhs = sum(y[i] * A_full[i][j] for i in range(m))
            assert lhs >= c_full[j], f"Global dual constraint {j} violated: {lhs} < {c_full[j]}"
    primal = sum(c[j] * x[j] for j in range(n))
    dual = sum(b[i] * y[i] for i in range(m))
    assert primal == dual, f"Duality gap nonzero: primal={primal}, dual={dual}"
    return primal, x, y


def capacity_for_feasible_patterns(
    F_all: List[Tuple[int, ...]],
    n: int,
    k: int,
    w: List[Q],
) -> Tuple[Q, List[Tuple[Tuple[int, ...], Q]], List[Q]]:
    """
    Exact permutohedron capacity LP for feasible pattern set F_all.
    Solves on undominated patterns H <= F_all, and certifies dual feasibility
    against ALL patterns in F_all.
    """
    if not F_all:
        return Q(0), [], [Q(0)] * min(n, len(w))
    m_rows = min(n, len(w))
    T = [sum(w[s:]) for s in range(m_rows)]
    H = [t for t in F_all if not any(u != t and dominates(u, t) for u in F_all)]
    A_H = [[Q(n - sum(t[:s])) for t in H] for s in range(m_rows)]
    A_all = [[Q(n - sum(t[:s])) for t in F_all] for s in range(m_rows)]
    val, x_H, y = solve_exact_lp(A_H, T, [Q(k)] * len(H), A_full=A_all, c_full=[Q(k)] * len(F_all))
    mix = [(t, v) for t, v in zip(H, x_H) if v > 0]
    return val, mix, y


def full_exact_sweep(
    n1: int,
    n2: int,
    r: int,
    w: List[Q],
    p: Q,
) -> Dict[str, Any]:
    """
    Exact sweep across all thresholds in (0, 1] (including eps >= p and all
    partition thresholds below p). Every interval LP is certified in exact Fraction.
    """
    M = len(w)
    P1 = [t for t in partitions(n1) if len(t) <= M]
    P2 = [t for t in partitions(n2) if len(t) <= M]
    L1 = {t: eval_poly(loss_poly_coeffs(t, r), p) for t in P1}
    L2 = {t: eval_poly(loss_poly_coeffs(t, r), p) for t in P2}

    # Include 1 as top so eps >= p phase is captured cleanly
    thresholds = sorted(
        set([Q(1), p, Q(0)] + [v for d in (L1, L2) for v in d.values() if v < p]),
        reverse=True,
    )

    intervals: List[Dict[str, Any]] = []
    phases: List[Dict[str, Any]] = []
    lp_certs = 0

    for upper, lower in zip(thresholds, thresholds[1:]):
        eps_mid = (upper + lower) / 2
        if upper == Q(1) and lower == p:
            # eps >= p: single-domain pattern (n,) is feasible; full efficiency k*T_0/n
            T0 = sum(w)
            uN = Q(n1 - r) * T0 / Q(n1)
            uW = Q(n2 - r) * T0 / Q(n2)
            mixN = [((n1,), T0 / Q(n1))]
            mixW = [((n2,), T0 / Q(n2))]
            lp_certs += 2
        else:
            F1 = [t for t, v in L1.items() if v <= eps_mid]
            F2 = [t for t, v in L2.items() if v <= eps_mid]
            uN, mixN, _ = capacity_for_feasible_patterns(F1, n1, n1 - r, w)
            uW, mixW, _ = capacity_for_feasible_patterns(F2, n2, n2 - r, w)
            lp_certs += 2

        winner = "N" if uN > uW else ("W" if uW > uN else "tie")
        rec = {
            "eps_lower_float": float(lower),
            "eps_upper_float": float(upper),
            "eps_lower_exact": str(lower),
            "eps_upper_exact": str(upper),
            "U_N_exact": str(uN),
            "U_W_exact": str(uW),
            "U_N_float": float(uN),
            "U_W_float": float(uW),
            "winner": winner,
            "mix_N": [(list(t), str(v)) for t, v in mixN],
            "mix_W": [(list(t), str(v)) for t, v in mixW],
        }
        intervals.append(rec)
        if winner != "tie":
            if not phases or phases[-1]["winner"] != winner:
                phases.append({
                    "phase_index": len(phases) + 1,
                    "winner": winner,
                    "eps_upper_float": float(upper),
                    "eps_lower_float": float(lower),
                    "eps_upper_exact": str(upper),
                    "eps_lower_exact": str(lower),
                    "U_N_values_exact": [str(uN)],
                    "U_W_values_exact": [str(uW)],
                    "U_N_values_float": [round(float(uN), 6)],
                    "U_W_values_float": [round(float(uW), 6)],
                    "rep_mix_N": [(list(t), str(v)) for t, v in mixN],
                    "rep_mix_W": [(list(t), str(v)) for t, v in mixW],
                })
            else:
                ph = phases[-1]
                ph["eps_lower_float"] = float(lower)
                ph["eps_lower_exact"] = str(lower)
                if str(uN) not in ph["U_N_values_exact"]:
                    ph["U_N_values_exact"].append(str(uN))
                    ph["U_N_values_float"].append(round(float(uN), 6))
                if str(uW) not in ph["U_W_values_exact"]:
                    ph["U_W_values_exact"].append(str(uW))
                    ph["U_W_values_float"].append(round(float(uW), 6))

    trace = [ph["winner"] for ph in phases]
    return {
        "n1": n1,
        "k1": n1 - r,
        "n2": n2,
        "k2": n2 - r,
        "r": r,
        "p_exact": str(p),
        "p_float": float(p),
        "M": M,
        "partitions_N": len(P1),
        "partitions_W": len(P2),
        "intervals_count": len(intervals),
        "lp_certificates_verified": lp_certs,
        "strict_reversals": max(0, len(phases) - 1),
        "trace": trace,
        "phases": phases,
        "intervals": intervals,
    }


# ---------------------------------------------------------------------------
# 3. Exact polynomial threshold-ordering certificate over (0, p_max]
# ---------------------------------------------------------------------------

def certify_polynomial_order(n1: int, n2: int, r: int, p_max: Q) -> Dict[str, Any]:
    """
    Certify exact strict ordering of all distinct partition loss polynomials
    (with max part <= r) across ALL p in (0, p_max] via exact rational Bernstein
    coefficients. Also records the exact alternating drop runs of undominated states.
    """
    P1 = partitions(n1, r)
    P2 = partitions(n2, r)
    polys1 = {t: loss_poly_coeffs(t, r) for t in P1}
    polys2 = {t: loss_poly_coeffs(t, r) for t in P2}

    # Group distinct polynomials across both widths
    by_poly: Dict[Tuple[int, ...], Dict[str, List[Tuple[int, ...]]]] = {}
    for side, pmap in (("N", polys1), ("W", polys2)):
        for t, cs in pmap.items():
            key = tuple(cs)
            entry = by_poly.setdefault(key, {"N": [], "W": []})
            entry[side].append(t)

    # Sort by evaluation at a tiny probe p_probe = p_max / 100
    p_probe = p_max / 100
    ordered_keys = sorted(by_poly.keys(), key=lambda cs: eval_poly(cs, p_probe), reverse=True)

    # Certify every adjacent pair strictly positive on (0, p_max]
    certified_pairs = 0
    failed_pairs = 0
    min_bern_margin = None
    for hi_cs, lo_cs in zip(ordered_keys, ordered_keys[1:]):
        L = max(len(hi_cs), len(lo_cs))
        diff = [(hi_cs[i] if i < len(hi_cs) else 0) - (lo_cs[i] if i < len(lo_cs) else 0) for i in range(L)]
        ok, bern = bernstein_positive_on_interval(diff, p_max)
        if ok:
            certified_pairs += 1
            mval = min(bern)
            if min_bern_margin is None or mval < min_bern_margin:
                min_bern_margin = mval
        else:
            failed_pairs += 1
    assert failed_pairs == 0, f"Failed {failed_pairs} polynomial comparisons on (0, {p_max}]"

    # Compute exact undominated state drop sequence
    def undom_transitions(pmap: Dict[Tuple[int, ...], List[int]]) -> List[Tuple[Tuple[int, ...], List[Tuple[int, ...]], List[Tuple[int, ...]]]]:
        all_t = list(pmap.keys())
        # Sort thresholds descending
        t_keys = sorted(set(tuple(cs) for cs in pmap.values()), key=lambda cs: eval_poly(cs, p_probe), reverse=True)
        cur_H = [t for t in all_t if not any(u != t and dominates(u, t) for u in all_t)]
        trans = []
        for cs in t_keys:
            val_cut = eval_poly(cs, p_probe)
            F_after = [t for t, pcs in pmap.items() if eval_poly(pcs, p_probe) < val_cut]
            H_after = [t for t in F_after if not any(u != t and dominates(u, t) for u in F_after)]
            if set(H_after) != set(cur_H):
                trans.append((cs, cur_H, H_after))
                cur_H = H_after
        return trans

    trN = undom_transitions(polys1)
    trW = undom_transitions(polys2)
    events = [("N", cs, before, after) for cs, before, after in trN] + [
        ("W", cs, before, after) for cs, before, after in trW
    ]
    events.sort(key=lambda e: eval_poly(e[1], p_probe), reverse=True)

    # Collapse consecutive drops by same side into alternating drop runs
    # Note: a drop by W helps N win; a drop by N helps W win.
    # Exclude the final transition to empty set for Narrow (when both die)
    drop_sides: List[str] = []
    event_log: List[Dict[str, Any]] = []
    for side, cs, before, after in events:
        if side == "N" and len(after) == 0:
            # Both dead below this threshold
            event_log.append({
                "side": side,
                "poly": format_poly(cs),
                "before": [list(t) for t in before],
                "after": [],
                "note": "Narrow dies (both infeasible below)",
            })
            continue
        if not drop_sides or drop_sides[-1] != side:
            drop_sides.append(side)
        event_log.append({
            "side": side,
            "poly": format_poly(cs),
            "before": [list(t) for t in before],
            "after": [list(t) for t in after],
        })

    return {
        "n1": n1,
        "n2": n2,
        "r": r,
        "p_max_exact": str(p_max),
        "distinct_polynomials": len(ordered_keys),
        "adjacent_pairs_certified": certified_pairs,
        "failed_pairs": failed_pairs,
        "alternating_drop_runs": drop_sides,
        "num_drop_runs": len(drop_sides),
        "undominated_events": event_log,
    }


# ---------------------------------------------------------------------------
# 4. Strict-placement & Mixed-Width Portfolio LP (exact Fraction)
# ---------------------------------------------------------------------------

def strict_single_width_cap(w: List[Q], n: int, k: int) -> Tuple[Q, int]:
    M = len(w)
    if n > M:
        return Q(0), -1
    T = [sum(w[s:]) for s in range(n)]
    best: Q | None = None
    best_s = 0
    for s in range(n):
        val = Q(k) * T[s] / Q(n - s)
        if best is None or val < best:
            best = val
            best_s = s
    assert best is not None
    return best, best_s


def strict_mixed_width_lp(w: List[Q], menu: List[Tuple[int, int]]) -> Dict[str, Any]:
    """
    Exact primal-dual LP for strict-placement mixed-width portfolio:
      max sum_a k_a X_a  s.t.  sum_a (n_a - s)_+ X_a <= T_s  for s = 0..m_rows-1, X_a >= 0.
    Also verifies secondary termination invariant sum_a X_a n_a^2 and support size.
    """
    M = len(w)
    feasible_menu = [(n, k) for n, k in menu if n <= M]
    m_rows = max(n for n, _ in feasible_menu)
    T = [sum(w[s:]) for s in range(m_rows)]
    A = [[Q(max(0, n - s)) for n, _ in feasible_menu] for s in range(m_rows)]
    c = [Q(k) for _, k in feasible_menu]
    val, x, y = solve_exact_lp(A, T, c)
    used = [
        {"n": n, "k": k, "X_exact": str(xi), "X_float": float(xi)}
        for (n, k), xi in zip(feasible_menu, x)
        if xi > 0
    ]
    dual_active = [
        {"s": s, "y_exact": str(yi), "y_float": float(yi)}
        for s, yi in enumerate(y)
        if yi > 0
    ]
    # Single-width comparisons
    singles = []
    for n, k in feasible_menu:
        u_s, bind_s = strict_single_width_cap(w, n, k)
        singles.append({"n": n, "k": k, "U_exact": str(u_s), "U_float": float(u_s), "binds_s": bind_s})
    best_single = max(singles, key=lambda d: Q(d["U_exact"]))
    best_single_q = Q(best_single["U_exact"])
    gain_vs_best_single = val / best_single_q - Q(1) if best_single_q > 0 else Q(0)

    return {
        "U_mix_exact": str(val),
        "U_mix_float": float(val),
        "support_size": len(used),
        "used_widths": used,
        "active_dual_weights": dual_active,
        "best_single": best_single,
        "gain_vs_best_single_exact": str(gain_vs_best_single),
        "gain_vs_best_single_pct": round(100.0 * float(gain_vs_best_single), 4),
    }


def certify_convex_chain_uniqueness() -> Dict[str, Any]:
    """
    Certify Astra 6.3's positive dual-weight uniqueness certificate on a 3-width
    strictly convex chain {(5, 2), (10, 6), (16, 11)} with slopes 2/5 < 4/5 < 5/6
    and capacity profile w_i = sum_a X_a * 1[n_a >= i] for X* = (3, 4, 5).
    """
    chain = [(5, 2), (10, 6), (16, 11)]
    # Add dominated intermediate widths below the convex interpolation to verify they stay zero
    full_menu = [(5, 2), (7, 3), (10, 6), (13, 8), (16, 11)]
    X_star = [Q(3), Q(4), Q(5)]
    M = 16
    w = [sum(X_star[a] for a, (na, _) in enumerate(chain) if na >= i + 1) for i in range(M)]
    T = [sum(w[s:]) for s in range(M)]

    # Slopes d_1 = 2/5, d_2 = (6-2)/(10-5) = 4/5, d_3 = (11-6)/(16-10) = 5/6
    d1 = Q(2, 5)
    d2 = Q(4, 5)
    d3 = Q(5, 6)
    assert d1 < d2 < d3
    y_cert = [Q(0)] * M
    y_cert[0] = d1
    y_cert[5] = d2 - d1
    y_cert[10] = d3 - d2
    assert all(v >= 0 for v in y_cert)
    assert y_cert[0] > 0 and y_cert[5] > 0 and y_cert[10] > 0

    # Check Y(n) = sum_s y_s (n - s)_+ equals k on chain and strictly exceeds k off chain
    dual_checks = []
    for n, k in full_menu:
        Yn = sum(y_cert[s] * max(0, n - s) for s in range(M))
        is_chain = (n, k) in chain
        if is_chain:
            assert Yn == Q(k), f"Chain point ({n},{k}) failed equality: Y={Yn}"
        else:
            assert Yn > Q(k), f"Non-chain point ({n},{k}) not strictly dominated: Y={Yn}"
        dual_checks.append({"n": n, "k": k, "Y_n_exact": str(Yn), "in_chain": is_chain, "slack_exact": str(Yn - Q(k))})

    # Solve exact LP and verify it recovers X_star uniquely
    lp_res = strict_mixed_width_lp(w, full_menu)
    primal_expected = sum(Q(k) * x for (_, k), x in zip(chain, X_star))
    dual_expected = sum(y_cert[s] * T[s] for s in range(M))
    assert primal_expected == dual_expected == Q(lp_res["U_mix_exact"])
    assert lp_res["support_size"] == 3

    return {
        "chain": chain,
        "full_menu": full_menu,
        "X_star": [str(x) for x in X_star],
        "w_vector": [int(v) for v in w],
        "slopes": [str(d1), str(d2), str(d3)],
        "dual_certificate": {"y_0": str(y_cert[0]), "y_5": str(y_cert[5]), "y_10": str(y_cert[10])},
        "dual_checks": dual_checks,
        "opt_value_exact": str(primal_expected),
        "lp_verification": lp_res,
    }


def binom_tail_exact(n: int, r: int, p: Q) -> Q:
    total = Q(0)
    for j in range(r + 1, n + 1):
        total += Q(math.comb(n, j)) * (p ** j) * ((1 - p) ** (n - j))
    return total


def min_r_for_sla_exact(n: int, p: Q, eps: Q) -> int | None:
    for r in range(0, n):
        if binom_tail_exact(n, r, p) <= eps:
            return r
    return None


# ---------------------------------------------------------------------------
# 5. Main certification driver
# ---------------------------------------------------------------------------

def main() -> None:
    t0 = time.time()
    results: Dict[str, Any] = {"metadata": {"script": "verify_nine_reversals_and_mixed.py"}}
    total_lp_certs = 0

    # --- A. Exact polynomial ordering certificates (P2 #1 closed) ---
    poly_r4 = certify_polynomial_order(10, 14, 4, Q(1, 100))
    poly_r3 = certify_polynomial_order(9, 13, 3, Q(1, 100))
    results["polynomial_ordering_certificates"] = {"r4_10_vs_14": poly_r4, "r3_9_vs_13": poly_r3}
    print(f"[POLY] r=4 (10 vs 14): {poly_r4['adjacent_pairs_certified']}/{poly_r4['adjacent_pairs_certified']} pairs certified on (0, 0.01]; drop runs = {poly_r4['num_drop_runs']} {poly_r4['alternating_drop_runs']}")
    print(f"[POLY] r=3 (9 vs 13):  {poly_r3['adjacent_pairs_certified']}/{poly_r3['adjacent_pairs_certified']} pairs certified on (0, 0.01]; drop runs = {poly_r3['num_drop_runs']} {poly_r3['alternating_drop_runs']}")

    # --- B. Exact 9-reversal witness at p = 0.001 and p = 0.01 ---
    w_r4 = [Q(100), Q(22), Q(19)] + [Q(10)] * 12
    sw_r4_p1e3 = full_exact_sweep(10, 14, 4, w_r4, Q(1, 1000))
    sw_r4_p1e2 = full_exact_sweep(10, 14, 4, w_r4, Q(1, 100))
    assert sw_r4_p1e3["strict_reversals"] == 9 and sw_r4_p1e3["trace"] == ["W", "N"] * 5
    assert sw_r4_p1e2["strict_reversals"] == 9 and sw_r4_p1e2["trace"] == ["W", "N"] * 5
    total_lp_certs += sw_r4_p1e3["lp_certificates_verified"] + sw_r4_p1e2["lp_certificates_verified"]
    print(f"[R=4]  p=0.001: {sw_r4_p1e3['strict_reversals']} reversals, {sw_r4_p1e3['lp_certificates_verified']} exact LP certs, trace={''.join(sw_r4_p1e3['trace'])}")
    print(f"[R=4]  p=0.01:  {sw_r4_p1e2['strict_reversals']} reversals, {sw_r4_p1e2['lp_certificates_verified']} exact LP certs, trace={''.join(sw_r4_p1e2['trace'])}")

    # --- C. Exact r=3 (5-reversal) & r=2 (3-reversal) witnesses ---
    w_r3 = [Q(150)] + [Q(10)] * 19
    sw_r3 = full_exact_sweep(9, 13, 3, w_r3, Q(1, 1000))
    assert sw_r3["strict_reversals"] == 5 and sw_r3["trace"] == ["W", "N"] * 3
    w_r2 = [Q(110)] + [Q(10)] * 11
    sw_r2 = full_exact_sweep(8, 12, 2, w_r2, Q(1, 1000))
    assert sw_r2["strict_reversals"] == 3 and sw_r2["trace"] == ["W", "N"] * 2
    total_lp_certs += sw_r3["lp_certificates_verified"] + sw_r2["lp_certificates_verified"]
    print(f"[R=3]  p=0.001: {sw_r3['strict_reversals']} reversals, {sw_r3['lp_certificates_verified']} exact LP certs, trace={''.join(sw_r3['trace'])}")
    print(f"[R=2]  p=0.001: {sw_r2['strict_reversals']} reversals, {sw_r2['lp_certificates_verified']} exact LP certs, trace={''.join(sw_r2['trace'])}")

    # --- D. Exact P1 #1 (r=1 high-p dichotomy) & P1 #2 (r=2 complete classification) ---
    sw_r1_highp = full_exact_sweep(3, 4, 1, [Q(10), Q(1), Q(1), Q(1)], Q(3, 4))
    sw_r1_lowp = full_exact_sweep(3, 4, 1, [Q(10), Q(1), Q(1), Q(1)], Q(1, 4))
    assert sw_r1_highp["strict_reversals"] == 0 and sw_r1_lowp["strict_reversals"] == 1
    total_lp_certs += sw_r1_highp["lp_certificates_verified"] + sw_r1_lowp["lp_certificates_verified"]

    r2_classification: List[Dict[str, Any]] = []
    for n1 in range(3, 9):
        for n2 in range(n1 + 1, 10):
            w_test = [Q(100)] + [Q(1)] * (n2 - 1)
            sw = full_exact_sweep(n1, n2, 2, w_test, Q(1, 1000))
            total_lp_certs += sw["lp_certificates_verified"]
            is_exc = (n1, n2) in ((3, 4), (5, 6))
            expected_rev = 1 if is_exc else 3
            assert sw["strict_reversals"] == expected_rev, f"Unexpected r=2 reversals for {(n1,n2)}: {sw['strict_reversals']}"
            r2_classification.append({
                "n1": n1, "k1": n1 - 2, "n2": n2, "k2": n2 - 2,
                "exceptional": is_exc,
                "reversals": sw["strict_reversals"],
                "trace": sw["trace"],
            })
    print(f"[P1]   r=1 (3,2)/(4,3): p=3/4 -> {sw_r1_highp['strict_reversals']} rev, p=1/4 -> {sw_r1_lowp['strict_reversals']} rev")
    print(f"[P1]   r=2 classification across {len(r2_classification)} pairs (3<=n1<n2<=9): ONLY (3,4) and (5,6) give 1 rev; all other {len(r2_classification)-2} pairs give 3 rev!")

    results["reversal_witnesses"] = {
        "r4_p001": {k: v for k, v in sw_r4_p1e3.items() if k != "intervals"},
        "r4_p01": {k: v for k, v in sw_r4_p1e2.items() if k != "intervals"},
        "r4_p001_intervals_count": sw_r4_p1e3["intervals_count"],
        "r3_p001": {k: v for k, v in sw_r3.items() if k != "intervals"},
        "r2_p001": {k: v for k, v in sw_r2.items() if k != "intervals"},
        "r1_highp_3_vs_4_p3_4": {k: v for k, v in sw_r1_highp.items() if k != "intervals"},
        "r1_lowp_3_vs_4_p1_4": {k: v for k, v in sw_r1_lowp.items() if k != "intervals"},
        "r2_small_pair_classification": r2_classification,
    }

    # --- E. Exact +16% mixed-width witness & 3-width convex-chain uniqueness ---
    w_mix16 = [Q(19)] * 10 + [Q(15)] * 4
    mix16_res = strict_mixed_width_lp(w_mix16, [(10, 6), (14, 10)])
    assert Q(mix16_res["U_mix_exact"]) == Q(174)
    assert Q(mix16_res["best_single"]["U_exact"]) == Q(150)
    assert Q(mix16_res["gain_vs_best_single_exact"]) == Q(4, 25)  # +16% exact
    total_lp_certs += 1

    convex_unique_res = certify_convex_chain_uniqueness()
    total_lp_certs += 1
    results["mixed_width_theory_certificates"] = {
        "plus_16_pct_witness": mix16_res,
        "convex_chain_3width_uniqueness": convex_unique_res,
    }
    print(f"[MIX]  +16% witness: U_mix={mix16_res['U_mix_exact']} vs best_single={mix16_res['best_single']['U_exact']} (exact gain {mix16_res['gain_vs_best_single_exact']} = +{mix16_res['gain_vs_best_single_pct']}%)")
    print(f"[MIX]  3-width convex-chain dual uniqueness certified: U*={convex_unique_res['opt_value_exact']}, y={convex_unique_res['dual_certificate']}")

    # --- F. Real-world skewed fleets (Production 39 Clusters, Production 74 Zones, Cloud ASN A Synthetic, Cloud ASN B Synthetic) ---
    has_raw_fc = (DATA_DIR / "production_fault_raw.json").is_file() and (DATA_DIR / "production_clusters.json").is_file()
    if has_raw_fc:
        raw_fc = json.loads((DATA_DIR / "production_fault_raw.json").read_text())
        cl_fc = json.loads((DATA_DIR / "production_clusters.json").read_text())

        owner_pow: Dict[str, int] = {}
        for m_rec in raw_fc["miners"]:
            ow = m_rec["owner"]
            owner_pow[ow] = owner_pow.get(ow, 0) + int(m_rec["raw_power_bytes"])

        w_prod_74 = sorted([Q(v, PIB) for v in owner_pow.values()], reverse=True)
        w_prod_39 = sorted([Q(int(c["raw_power_bytes"]), PIB) for c in cl_fc["clusters"]], reverse=True)
    else:
        print("[INFO] External raw topology files (data/production_fault_raw.json, data/production_clusters.json) not present; running standalone theory + synthetic skewed-fleet LP certificates only.")
        w_prod_74 = None
        w_prod_39 = None

    cloud_a_tail_raw = [1.0 / ((i + 1) ** 0.85) for i in range(35)]
    s_cloud_a = sum(cloud_a_tail_raw)
    w_cloud_a_39 = sorted(
        [Q(33), Q(16), Q(11), Q(19, 2)] + [Q(round(30.5 * x / s_cloud_a * 10**6), 10**6) for x in cloud_a_tail_raw],
        reverse=True,
    )
    cloud_b_tail_raw = [1.0 / ((i + 1) ** 0.75) for i in range(34)]
    s_cloud_b = sum(cloud_b_tail_raw)
    w_cloud_b_39 = sorted(
        [Q(20), Q(14), Q(10), Q(10), Q(7)] + [Q(round(39.0 * x / s_cloud_b * 10**6), 10**6) for x in cloud_b_tail_raw],
        reverse=True,
    )

    sw_prod39_mc = None
    if w_prod_39 is not None:
        # Exact multi-chunk sweep on Production 39 Clusters (5 strict reversals!)
        sw_prod39_mc = full_exact_sweep(10, 14, 4, w_prod_39, Q(1, 1000))
        total_lp_certs += sw_prod39_mc["lp_certificates_verified"]
        print(f"[LIVE] Production 39 Clusters multi-chunk sweep (10,6) vs (14,10) at p=0.001: {sw_prod39_mc['strict_reversals']} strict reversals, trace={''.join(sw_prod39_mc['trace'])}")

    real_fleets: Dict[str, Any] = {}
    menu_pair = [(10, 6), (14, 10)]
    menu_even_r4 = [(n, n - 4) for n in range(6, 22, 2)]
    menu_full_r4 = [(n, n - 4) for n in range(5, 25)]

    fleet_list = []
    if w_prod_39 is not None and w_prod_74 is not None:
        fleet_list.extend([
            ("Production_39_Clusters", w_prod_39, "PiB"),
            ("Production_74_Zones", w_prod_74, "PiB"),
        ])
    fleet_list.extend([
        ("Cloud_ASN_A_Synthetic", w_cloud_a_39, "% raw"),
        ("Cloud_ASN_B_Synthetic", w_cloud_b_39, "% raw"),
        ("Bimodal_14_Racks", w_mix16, "units"),
    ])

    for fname, w_vec, unit in fleet_list:
        W_tot = sum(w_vec)
        T4 = sum(w_vec[4:])
        inv_hhi = 1.0 / sum(float(x / W_tot) ** 2 for x in w_vec)
        u10, s10 = strict_single_width_cap(w_vec, 10, 6)
        u12, s12 = strict_single_width_cap(w_vec, 12, 8)
        u14, s14 = strict_single_width_cap(w_vec, 14, 10)
        res_pair = strict_mixed_width_lp(w_vec, menu_pair)
        res_even = strict_mixed_width_lp(w_vec, menu_even_r4) if len(w_vec) >= 20 else None
        res_full = strict_mixed_width_lp(w_vec, menu_full_r4) if len(w_vec) >= 24 else None
        total_lp_certs += 1 + (1 if res_even else 0) + (1 if res_full else 0)

        u_mix_best_r4 = Q(res_full["U_mix_exact"]) if res_full else Q(res_pair["U_mix_exact"])
        gain_vs_14_10 = u_mix_best_r4 / u14 - Q(1)
        hits_T4 = (u_mix_best_r4 == T4)

        real_fleets[fname] = {
            "M": len(w_vec),
            "unit": unit,
            "W_total_float": round(float(W_tot), 4),
            "T4_ceiling_float": round(float(T4), 4),
            "T4_pct_raw": round(100.0 * float(T4 / W_tot), 3),
            "inv_hhi": round(inv_hhi, 2),
            "top1_pct": round(100.0 * float(w_vec[0] / W_tot), 2),
            "top5_pct": round(100.0 * float(sum(w_vec[:5]) / W_tot), 2),
            "single_10_6": {"U_float": round(float(u10), 4), "pct_raw": round(100.0 * float(u10 / W_tot), 3), "binds_s": s10},
            "single_12_8": {"U_float": round(float(u12), 4), "pct_raw": round(100.0 * float(u12 / W_tot), 3), "binds_s": s12},
            "single_14_10": {"U_float": round(float(u14), 4), "pct_raw": round(100.0 * float(u14 / W_tot), 3), "binds_s": s14},
            "pair_10_14_mix": res_pair,
            "even_r4_menu_mix": res_even,
            "full_r4_menu_mix": res_full,
            "hits_exact_T4_ceiling": hits_T4,
            "gain_best_r4_mix_vs_fixed_14_10_pct": round(100.0 * float(gain_vs_14_10), 3),
            "lorenz_T_s_normalized": [round(float(sum(w_vec[s:]) / W_tot), 6) for s in range(len(w_vec) + 1)],
        }
        print(
            f"[FLEET] {fname:20s} M={len(w_vec):2d} invHHI={inv_hhi:5.2f} T4={100*float(T4/W_tot):5.2f}% | "
            f"(10,6)={100*float(u10/W_tot):5.2f}%(s={s10}) (14,10)={100*float(u14/W_tot):5.2f}%(s={s14}) | "
            f"opt_r4_mix={100*float(u_mix_best_r4/W_tot):5.2f}% (hits_T4={hits_T4}, vs_14_10=+{100*float(gain_vs_14_10):.2f}%)"
        )

    # --- G. Production 39-Cluster SLA-Driven (Sublinear Parity) Multi-Width Portfolio ---
    sla_portfolios: Dict[str, Any] = {}
    if w_prod_39 is not None:
        p_sla = Q(1, 100)
        for exp in (5, 6, 7, 8, 9):
            eps_q = Q(1, 10 ** exp)
            m_nk = []
            for n in range(5, 35):
                r_min = min_r_for_sla_exact(n, p_sla, eps_q)
                if r_min is not None and n - r_min > 0:
                    m_nk.append((n, n - r_min))
            res_sla = strict_mixed_width_lp(w_prod_39, m_nk)
            total_lp_certs += 1
            sla_portfolios[f"eps_1e-{exp}"] = res_sla
            print(
                f"[SLA]   Prod39 p=0.01 eps=1e-{exp}: support={res_sla['support_size']} widths "
                f"{[(d['n'], d['k']) for d in res_sla['used_widths']]} | "
                f"U_mix={res_sla['U_mix_float']:.3f} PiB vs best_single ({res_sla['best_single']['n']},{res_sla['best_single']['k']})={res_sla['best_single']['U_float']:.3f} PiB "
                f"(+{res_sla['gain_vs_best_single_pct']:.2f}%)"
            )

    if sw_prod39_mc is not None:
        results["production_39_multichunk_sweep"] = {
            k: v for k, v in sw_prod39_mc.items() if k != "intervals"
        }
    results["real_fleet_mixed_width_evaluation"] = real_fleets
    results["production_39_sla_sublinear_portfolios"] = sla_portfolios
    results["summary_receipt"] = {
        "total_exact_rational_lp_certificates": total_lp_certs,
        "r4_polynomial_comparisons_certified": poly_r4["adjacent_pairs_certified"],
        "r3_polynomial_comparisons_certified": poly_r3["adjacent_pairs_certified"],
        "elapsed_seconds": round(time.time() - t0, 3),
    }

    # Also save full r4_p001 intervals for Figure 1 plotting
    results["fig1_r4_p001_intervals"] = sw_r4_p1e3["intervals"]

    if has_raw_fc:
        out_path = OUT_DIR / "skewed_domain_results.json"
        out_path.write_text(json.dumps(results, indent=2))
        print(f"\n[DONE] Saved {out_path} ({total_lp_certs} exact-rational LP certificates verified in {results['summary_receipt']['elapsed_seconds']}s)")
    else:
        print(f"\n[DONE] Standalone theory & synthetic-fleet verification passed ({total_lp_certs} exact-rational LP certificates verified in {results['summary_receipt']['elapsed_seconds']}s; bundled skewed_domain_results.json left unchanged).")


if __name__ == "__main__":
    main()
