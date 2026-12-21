#!/usr/bin/env python3
"""
Trace Repair for Multi-Site Maximally Recoverable (MR) Grid Codes
over GF(2^8) (0x11d).

Constructs, optimizes, and verifies bit-exact trace-repair schemes for:
  1. Multi-site MR-LRC grids T_{3 x n}(a=0, b=1, h=2) for n in {6, 8, 12, 16}:
     - Subfield-Coset Frobenius construction gamma^(1)_{i,j} = z_j,
       gamma^(2)_{i,j} = d_i * z_j^2 (z_j in GF(16), d_i in distinct cosets
       of GF(16)^* in GF(256)^*), exhaustively MR-verified across all triple-in-site
       and 2+2 cross-site erasure patterns.
     - Single-site double failure (exceeding b=1 local row parity):
       compares naive WAN download vs. analytical subfield trace repair vs.
       joint (u, v, alpha_1, alpha_2) dual-space optimizer.
     - Evaluates the MR-LRC counting lower bound:
         sum_{remote nodes} (2^(8 - b_j) - 1) <= 3 * 255.
  2. Multi-site MR-LRC grids T_{3 x n}(a=0, b=2, h=2) for n in {8, 12, 16}:
     - Intra-site single-node trace repair (0 WAN, reduced intra-site traffic)
       and cross-site triple-failure WAN trace repair.
  3. Full 2D MR Grid Codes T_{3 x n}(a=1, b=1, h=2) on the verified
     GF(256) matrices (T_{3x8}, T_{3x12}, T_{3x16} Frobenius-Moore and norm-one
     T_{3x17}(1,1,2)) under 4-cycle cross-site erasures {(0,j1),(0,j2),(1,j1),(1,j2)}:
     - Unmodified stored MR grid parity-check matrices.
     - Exploits the full dual space (m + n - 1 row/col parities + h=2 global parities)
       to minimize total helper bits and cross-site WAN bits.

Every constructed scheme is verified bit-exact (encode -> helper trace extraction
-> dual-basis reconstruction == original erased bytes) across random codewords.
"""

import json
import os
import random
import time
from itertools import combinations

from rs_trace_repair_optimizer import (
    GF2m,
    f2_rank,
    gf_mat_inv,
    gf_mat_mul,
    verify_end_to_end_repair,
)


# ============================================================================
# Helper: General Erasure-Elimination & Weighted Trace-Repair Optimizer
# ============================================================================

def reduce_H_for_erasure_set(gf: GF2m, H, erased_indices, target_idx):
    """
    Given r x N parity-check matrix H, a set of erased column indices
    `erased_indices` containing `target_idx`, return the exact submatrix H_red
    of dual codewords that:
      - vanish on ALL erased_indices except target_idx,
      - have column target_idx = [1, 0, ..., 0]^T.
    Let e = len(erased_indices). If the pattern is recoverable, rank of H on
    `erased_indices` is e, so row-reducing H on the other (e-1) erased columns
    leaves (r - (e - 1)) rows that vanish on all other erasures, with row 0
    having 1 at target_idx and rows 1.. having 0 at target_idx.
    """
    r = len(H)
    N = len(H[0])
    A = [row[:] for row in H]
    other_erased = [idx for idx in erased_indices if idx != target_idx]

    used_rows = 0
    # Eliminate each other erased column
    for col in other_erased:
        piv = next((rr for rr in range(used_rows, r) if A[rr][col] != 0), None)
        assert piv is not None, f"Erasure set {erased_indices} is NOT recoverable (rank drop at col {col})!"
        A[used_rows], A[piv] = A[piv], A[used_rows]
        invp = gf.inv(A[used_rows][col])
        for c in range(N):
            A[used_rows][c] = gf.mul(A[used_rows][c], invp)
        for rr in range(r):
            if rr != used_rows and A[rr][col] != 0:
                fac = A[rr][col]
                for c in range(N):
                    A[rr][c] ^= gf.mul(fac, A[used_rows][c])
        used_rows += 1

    # Remaining rows A[used_rows:] vanish on ALL other_erased!
    rem = A[used_rows:]
    assert len(rem) >= 1
    # Pivot on target_idx
    piv = next((rr for rr in range(len(rem)) if rem[rr][target_idx] != 0), None)
    assert piv is not None, f"target_idx {target_idx} not recoverable from remaining rows!"
    rem[0], rem[piv] = rem[piv], rem[0]
    invp = gf.inv(rem[0][target_idx])
    for c in range(N):
        rem[0][c] = gf.mul(rem[0][c], invp)
    for rr in range(1, len(rem)):
        fac = rem[rr][target_idx]
        if fac:
            for c in range(N):
                rem[rr][c] ^= gf.mul(fac, rem[0][c])

    # Verify invariants
    for rr in range(len(rem)):
        for col in other_erased:
            assert rem[rr][col] == 0
    assert rem[0][target_idx] == 1
    for rr in range(1, len(rem)):
        assert rem[rr][target_idx] == 0
    return rem


def optimize_weighted_dual(gf: GF2m, H_red, erased_indices, target_idx,
                           col_weights, init_C=None, restarts: int = 8, seed: int = 42):
    """
    Optimize weighted helper trace bandwidth sum_{j not erased} col_weights[j] * rank(S_j)
    over free variables C of shape m x (r_red - 1) where:
      dual[t][j] = (1<<t) * H_red[0][j] ^ sum_{u=1}^{r_red-1} C[t][u-1] * H_red[u][j].
    Supports pure WAN minimization (col_weights[j] = 1 for remote sites, 0 for local site)
    or lexicographic WAN + tiny local tie-break (e.g., weight 1000 for WAN, 1 for local)!
    """
    m = gf.m
    r_red = len(H_red)
    N = len(H_red[0])
    erased_set = set(erased_indices)
    helpers = [j for j in range(N) if j not in erased_set and col_weights[j] > 0]
    all_helpers = [j for j in range(N) if j not in erased_set]
    mul_tbl = gf.mul_tbl
    rng = random.Random(seed)

    base = [[mul_tbl[1 << t][H_red[0][j]] for j in range(N)] for t in range(m)]
    num_free = r_red - 1

    def rank_col(dual, j):
        basis = []
        for t in range(m):
            x = dual[t][j]
            for b in basis:
                if x ^ b < x:
                    x ^= b
            if x:
                basis.append(x)
                basis.sort(reverse=True)
        return len(basis)

    def full_eval(C):
        dual = [[0] * N for _ in range(m)]
        for t in range(m):
            for j in range(N):
                v = base[t][j]
                for u in range(num_free):
                    c = C[t][u]
                    if c and H_red[u + 1][j]:
                        v ^= mul_tbl[c][H_red[u + 1][j]]
                dual[t][j] = v
        ranks = [0] * N
        w_tot = 0
        for j in all_helpers:
            rk = rank_col(dual, j)
            ranks[j] = rk
            w_tot += col_weights[j] * rk
        return w_tot, ranks, dual

    if num_free == 0:
        C0 = [[] for _ in range(m)]
        return full_eval(C0) + (C0,)

    best_C = [[0] * num_free for _ in range(m)]
    best_w, best_ranks, best_dual = full_eval(best_C)

    if init_C is not None:
        w, rks, d = full_eval(init_C)
        if w < best_w:
            best_w, best_ranks, best_dual, best_C = w, rks, d, [row[:] for row in init_C]

    # Also build zero-helper seed: greedily zero out highest-weight helpers using H_red[1:]
    # For each u in 0..num_free-1, try zeroing one nonzero helper column of H_red[u+1]
    def coordinate_descent(C_start):
        C = [row[:] for row in C_start]
        w_tot, ranks, dual = full_eval(C)
        improved = True
        while improved:
            improved = False
            order = [(t, u) for t in range(m) for u in range(num_free)]
            rng.shuffle(order)
            for t, u in order:
                h_u = H_red[u + 1]
                # Only helpers where h_u[j] != 0 and col_weights[j] > 0 can change!
                active = [j for j in helpers if h_u[j] != 0]
                if not active:
                    continue
                old_c = C[t][u]
                row_without = {j: dual[t][j] ^ mul_tbl[old_c][h_u[j]] for j in active}
                other_basis = {}
                active_base_w = 0
                old_active_w = 0
                for j in active:
                    ob = []
                    for tt in range(m):
                        if tt == t:
                            continue
                        x = dual[tt][j]
                        for b in ob:
                            if x ^ b < x:
                                x ^= b
                        if x:
                            ob.append(x)
                            ob.sort(reverse=True)
                    other_basis[j] = ob
                    wj = col_weights[j]
                    active_base_w += wj * len(ob)
                    # Check current rank at j
                    x0 = dual[t][j]
                    for b in ob:
                        if x0 ^ b < x0:
                            x0 ^= b
                    old_active_w += wj * (len(ob) + (1 if x0 else 0))

                best_local_c = old_c
                best_local_aw = old_active_w
                for cand_c in range(gf.q):
                    cand_aw = active_base_w
                    for j in active:
                        x = row_without[j] ^ mul_tbl[cand_c][h_u[j]]
                        for b in other_basis[j]:
                            if x ^ b < x:
                                x ^= b
                        if x:
                            cand_aw += col_weights[j]
                            if cand_aw >= best_local_aw:
                                break
                    if cand_aw < best_local_aw:
                        best_local_aw = cand_aw
                        best_local_c = cand_c
                if best_local_c != old_c:
                    C[t][u] = best_local_c
                    for j in range(N):
                        if h_u[j]:
                            dual[t][j] ^= mul_tbl[old_c ^ best_local_c][h_u[j]]
                    w_tot -= (old_active_w - best_local_aw)
                    improved = True
        w_tot, ranks, dual = full_eval(C)
        return w_tot, ranks, dual, C

    w, rks, d, C_cd = coordinate_descent(best_C)
    if w < best_w:
        best_w, best_ranks, best_dual, best_C = w, rks, d, C_cd

    for rs in range(restarts):
        if rs == 0 and init_C is not None:
            C_cur = [row[:] for row in best_C]
            for _ in range(max(2, (m * num_free) // 4)):
                C_cur[rng.randrange(m)][rng.randrange(num_free)] = rng.randrange(gf.q)
        elif rs == 1:
            # Structured subfield seed (elements of GF(16) or cosets)
            sf = gf.subfield
            C_cur = [[rng.choice(sf) for _ in range(num_free)] for _ in range(m)]
        else:
            C_cur = [[rng.randrange(gf.q) for _ in range(num_free)] for _ in range(m)]
        w, rks, d, C_cd = coordinate_descent(C_cur)
        if w < best_w:
            best_w, best_ranks, best_dual, best_C = w, rks, d, C_cd

    return best_w, best_ranks, best_dual, best_C


def verify_multi_erasure_trace_repair(gf: GF2m, H, erased_indices, target_idx,
                                      dual_rows, trials: int = 16):
    """
    Bit-exact verification that `dual_rows` (m dual codewords of H that vanish on
    all erased_indices except target_idx) reconstructs cw[target_idx] using ONLY
    dim(S_j) trace bits from each surviving helper j.
    """
    r = len(H)
    N = len(H[0])
    k = N - r
    m = gf.m
    erased_set = set(erased_indices)

    # Check orthogonality to C = ker(H)
    A = [row[:] for row in H]
    piv_cols = []
    r_idx = 0
    for col in range(N):
        piv = next((rr for rr in range(r_idx, r) if A[rr][col] != 0), None)
        if piv is None:
            continue
        A[r_idx], A[piv] = A[piv], A[r_idx]
        invp = gf.inv(A[r_idx][col])
        for c in range(N):
            A[r_idx][c] = gf.mul(A[r_idx][c], invp)
        for rr in range(r):
            if rr != r_idx and A[rr][col] != 0:
                fac = A[rr][col]
                for c in range(N):
                    A[rr][c] ^= gf.mul(fac, A[r_idx][c])
        piv_cols.append(col)
        r_idx += 1
    free_cols = [c for c in range(N) if c not in piv_cols]
    k_eff = len(free_cols)
    G = [[0] * N for _ in range(k_eff)]
    for fi, fc in enumerate(free_cols):
        G[fi][fc] = 1
        for pi, pc in enumerate(piv_cols):
            G[fi][pc] = A[pi][fc]

    for t in range(m):
        for col in erased_set:
            if col != target_idx:
                assert dual_rows[t][col] == 0
        for fi in range(k_eff):
            s = 0
            for j in range(N):
                s ^= gf.mul(dual_rows[t][j], G[fi][j])
            assert s == 0, "Dual codeword not in C^perp!"

    # Helper bases & linear combos
    helper_bases = {}
    helper_combos = {}
    for j in range(N):
        if j in erased_set:
            continue
        vals = [dual_rows[t][j] for t in range(m)]
        basis = []
        piv_bits = []
        for v in vals:
            x = v
            for bi, b in enumerate(basis):
                if (x >> piv_bits[bi]) & 1:
                    x ^= b
            if x:
                basis.append(x)
                piv_bits.append(x.bit_length() - 1)
        combos = []
        for t in range(m):
            x = vals[t]
            mask = 0
            for bi, b in enumerate(basis):
                if (x >> piv_bits[bi]) & 1:
                    x ^= b
                    mask |= (1 << bi)
            assert x == 0
            combos.append(mask)
        helper_bases[j] = basis
        helper_combos[j] = combos

    db = gf.dual_basis([dual_rows[t][target_idx] for t in range(m)])
    rng = random.Random(7771 + target_idx)
    for _ in range(trials):
        msg = [rng.randrange(gf.q) for _ in range(k_eff)]
        cw = [0] * N
        for fi in range(k_eff):
            if msg[fi]:
                for j in range(N):
                    cw[j] ^= gf.mul(msg[fi], G[fi][j])
        sent = {j: [gf.trace(gf.mul(beta, cw[j])) for beta in helper_bases[j]]
                for j in range(N) if j not in erased_set}
        rec = 0
        for t in range(m):
            tv = 0
            for j in range(N):
                if j in erased_set:
                    continue
                mask = helper_combos[j][t]
                sb = sent[j]
                for bi in range(len(sb)):
                    if (mask >> bi) & 1:
                        tv ^= sb[bi]
            if tv:
                rec ^= db[t]
        assert rec == cw[target_idx]
    return True


# ============================================================================
# 1. Multi-Site MR-LRC Grid T_{3 x n}(a=0, b=1, h=2) over GF(256)
# ============================================================================

def build_mr_lrc_h2(gf: GF2m, m_sites: int, n: int, d_site):
    """
    Subfield-Coset Frobenius MR-LRC T_{m_sites x n}(a=0, b=1, h=2) over GF(256):
      - Local parity row i (0..m_sites-1): sum_{j=0}^{n-1} c_{i,j} = 0
      - Global parity 1: sum_{i,j} z_j * c_{i,j} = 0
      - Global parity 2: sum_{i,j} (d_i * z_j^2) * c_{i,j} = 0
    where z_0, ..., z_{n-1} are distinct elements of GF(16) subset GF(256),
    and d_0, ..., d_{m_sites-1} lie in pairwise distinct cosets of GF(16)^*.
    """
    assert n <= 16
    zs = gf.subfield[:n]
    N = m_sites * n
    H = [[0] * N for _ in range(m_sites + 2)]
    for i in range(m_sites):
        for j in range(n):
            col = i * n + j
            H[i][col] = 1
            H[m_sites][col] = zs[j]
            H[m_sites + 1][col] = gf.mul(d_site[i], gf.mul(zs[j], zs[j]))
    return H, zs


def verify_mr_lrc_h2_exhaustive(gf: GF2m, m_sites: int, n: int, H):
    """
    Exhaustively verify Maximally Recoverable property for T_{m_sites x n}(0, 1, 2):
      - Every 3-erasure pattern within a single site (+ 0 or 1 in other sites ->
        sufficient to check 3 erasures in one site, since local parities fix 1 per other site!)
      - Every (2 erasures in site i1) + (2 erasures in site i2) pattern!
    Check exact rank over GF(256) of the corresponding (m_sites + 2) x e submatrix
    (equivalently, after removing 1 arbitrary node per untouched site, check rank m_sites + 2).
    """
    checks = 0
    # Type 1: 3 erasures in site i0, 1 erasure (col 0) in each other site => m_sites + 2 erasures
    for i0 in range(m_sites):
        other_cols = [i * n + 0 for i in range(m_sites) if i != i0]
        for j1, j2, j3 in combinations(range(n), 3):
            erased = [i0 * n + j1, i0 * n + j2, i0 * n + j3] + other_cols
            sub = [[H[r][c] for c in erased] for r in range(m_sites + 2)]
            # Invertible check
            gf_mat_inv(gf, sub)
            checks += 1
    # Type 2: 2 erasures in site i1, 2 erasures in site i2, 1 erasure in each other site
    for i1, i2 in combinations(range(m_sites), 2):
        other_cols = [i * n + 0 for i in range(m_sites) if i not in (i1, i2)]
        for j1, j2 in combinations(range(n), 2):
            for k1, k2 in combinations(range(n), 2):
                erased = [i1 * n + j1, i1 * n + j2, i2 * n + k1, i2 * n + k2] + other_cols
                sub = [[H[r][c] for c in erased] for r in range(m_sites + 2)]
                gf_mat_inv(gf, sub)
                checks += 1
    return checks


def analytical_mr_lrc_h2_duals(gf: GF2m, m_sites: int, n: int, zs, d_site,
                               failed_site: int, j1: int, j2: int):
    """
    Explicit analytical trace-repair scheme for T_{3 x n}(0, 1, 2) on double
    failure (failed_site, j1), (failed_site, j2):
      - Kills 1 node (j=0) in EVERY remote site via local parity R_i.
      - Uses 4 duals with u_t in GF(16), v_t = 0 (puts ALL remote sites in GF(16), 4 bits!)
      - Uses 4 duals with u_t = 0, v_t in d_{rem1}^{-1} * GF(16) (keeps remote site 1
        in the EXACT SAME 4-dim subspace GF(16) => 4 bits/node on remote site 1,
        50% WAN cut on remote site 1, 25% total WAN cut across both remote sites!).
    """
    assert m_sites == 3
    rem_sites = [i for i in range(m_sites) if i != failed_site]
    rem1 = rem_sites[0]

    # Build F_2-basis of GF(16)
    sf_basis = []
    for x in gf.subfield:
        if x and f2_rank(sf_basis + [x]) > len(sf_basis):
            sf_basis.append(x)
            if len(sf_basis) == 4:
                break
    assert len(sf_basis) == 4

    N = m_sites * n
    duals = [[0] * N for _ in range(8)]
    d1_inv = gf.inv(d_site[rem1])

    for t in range(8):
        if t < 4:
            u = sf_basis[t]
            v = 0
        else:
            u = 0
            v = gf.mul(d1_inv, sf_basis[t - 4])

        # Local parity shift alpha_i for each site:
        # - On failed_site: kill (failed_site, j2)
        # - On each remote site i: kill (i, 0)
        for i in range(m_sites):
            kill_j = j2 if i == failed_site else 0
            z_kill = zs[kill_j]
            alpha_i = gf.mul(u, z_kill) ^ gf.mul(v, gf.mul(d_site[i], gf.mul(z_kill, z_kill)))
            for j in range(n):
                zj = zs[j]
                val = gf.mul(u, zj) ^ gf.mul(v, gf.mul(d_site[i], gf.mul(zj, zj))) ^ alpha_i
                duals[t][i * n + j] = val
    return duals


def mr_lrc_h2_wan_lower_bound(n: int, ell: int = 8) -> int:
    """
    Universal MR-LRC counting lower bound for T_{3 x n}(0, 1, 2) over GF(2^ell):
    Every nonzero dual codeword g in V has at most 3 zeros across the 2n remote nodes
    (cannot have >=3 in one site or 2+2 across two sites by MR!).
    Hence: sum_{remote j=1..2n} (2^(ell - b_j) - 1) <= 3 * (2^ell - 1).
    """
    rhs = 3 * ((1 << ell) - 1)
    h_cnt = 2 * n
    best = ell * h_cnt
    for b_low in range(0, ell + 1):
        for cnt_low in range(0, h_cnt + 1):
            cnt_high = h_cnt - cnt_low
            b_high = min(ell, b_low + 1)
            lhs = cnt_low * ((1 << (ell - b_low)) - 1) + cnt_high * ((1 << (ell - b_high)) - 1)
            if lhs <= rhs:
                tot = cnt_low * b_low + cnt_high * b_high
                if tot < best:
                    best = tot
    return best


# ============================================================================
# 2. Full 2D MR Grid Codes T_{3 x n}(1, 1, 2)
# ============================================================================

def build_full_mr_grid_H(m: int, n: int, layers):
    """
    Parity-check matrix H for T_{m x n}(1, 1, h) with row parities (m),
    independent column parities (n-1, since sum rows = sum cols), and h global layers.
    Total rows = m + (n - 1) + h, columns = m * n.
    """
    h = len(layers)
    N = m * n
    H = []
    # m row parities
    for i in range(m):
        row = [0] * N
        for j in range(n):
            row[i * n + j] = 1
        H.append(row)
    # n - 1 column parities (col 0..n-2; col n-1 is sum of all rows + cols 0..n-2)
    for j in range(n - 1):
        row = [0] * N
        for i in range(m):
            row[i * n + j] = 1
        H.append(row)
    # h global parities
    for ell in range(h):
        row = [0] * N
        for i in range(m):
            for j in range(n):
                row[i * n + j] = layers[ell][i][j]
        H.append(row)
    return H


def build_c22_norm_one_t3x17(gf: GF2m):
    """
    Build the exact C22 Norm-One T_{3 x 17}(1, 1, 2) over GF(256) (0x11d):
      U = {x in GF(256)^* : x^17 = 1} (|U| = 17),
      omega in GF(4)^* \ {1} (omega^2 + omega + 1 = 0),
      Lambda_0(x) = (x, x^{-1}), Lambda_1(x) = (omega*x, omega^2*x^{-1}), Lambda_2(x) = (0, 0).
    """
    U = [x for x in range(1, 256) if gf.pow(x, 17) == 1]
    assert len(U) == 17
    omega = next(x for x in range(2, 256) if (gf.mul(x, x) ^ x ^ 1) == 0)
    omega2 = gf.mul(omega, omega)
    layer1 = [
        [x for x in U],
        [gf.mul(omega, x) for x in U],
        [0] * 17,
    ]
    layer2 = [
        [gf.inv(x) for x in U],
        [gf.mul(omega2, gf.inv(x)) for x in U],
        [0] * 17,
    ]
    return [layer1, layer2], U, omega


def main():
    t0 = time.time()
    gf = GF2m(8, 0x11d)
    sf_set = set(gf.subfield)
    sf_nz = [x for x in gf.subfield if x != 0]

    # Pick 3 distinct coset reps of GF(16)^* in GF(256)^*
    cosets = []
    seen = {0}
    for x in range(1, 256):
        if x not in seen:
            cosets.append(x)
            for s in sf_nz:
                seen.add(gf.mul(x, s))
    assert len(cosets) == 17
    d_site = [cosets[0], cosets[1], cosets[2]]  # 1, 2, ... (3 distinct cosets!)

    print("=" * 84)
    print("PART A: MULTI-SITE MR-LRC GRIDS T_{3 x n}(a=0, b=1, h=2) OVER GF(256)")
    print("Scenario: Single-site double failure in Site 0 (exceeds a=1 local parity)")
    print("=" * 84)

    mr_lrc_h2_results = []
    for n in [6, 8, 12, 16]:
        H, zs = build_mr_lrc_h2(gf, 3, n, d_site)
        mr_checks = verify_mr_lrc_h2_exhaustive(gf, 3, n, H)

        # Double failure in Site 0: (0, 0) and (0, 1)
        erased = [0, 1]
        target = 0
        # Naive WAN:
        #   - Without remote local-parity drop: 8 * 2n = 16n bits
        #   - With remote local-parity drop (1 node skipped per remote site): 8 * 2(n-1) = 16(n-1) bits
        naive_wan_raw = 16 * n
        naive_wan_drop = 16 * (n - 1)
        wan_lb = mr_lrc_h2_wan_lower_bound(n, 8)

        # 1) Analytical Subfield-Coset Trace Repair (ZERO search!)
        ana_duals = analytical_mr_lrc_h2_duals(gf, 3, n, zs, d_site, 0, 0, 1)
        verify_multi_erasure_trace_repair(gf, H, erased, target, ana_duals, trials=12)
        ana_ranks = [0 if j in erased else f2_rank([ana_duals[t][j] for t in range(8)]) for j in range(3 * n)]
        ana_wan = sum(ana_ranks[n:])
        ana_local = sum(ana_ranks[:n])

        # 2) Joint Optimizer over ALL free dual variables (u, v, alpha_1, alpha_2)
        #    Weight: 1000 per WAN bit (sites 1 & 2), 1 per local bit (site 0)
        H_red = reduce_H_for_erasure_set(gf, H, erased, target)
        weights_wan = [1 if j < n else 1000 for j in range(3 * n)]

        # Also initialize optimizer from analytical duals!
        # Recover init_C for H_red from ana_duals:
        # Normalize ana_duals at target=0 to {1<<t}
        e_vals = [ana_duals[t][target] for t in range(8)]
        M_f2 = e_vals[:]
        T_f2 = [1 << t for t in range(8)]
        for col in range(8):
            piv = next(rr for rr in range(col, 8) if (M_f2[rr] >> col) & 1)
            M_f2[col], M_f2[piv] = M_f2[piv], M_f2[col]
            T_f2[col], T_f2[piv] = T_f2[piv], T_f2[col]
            for rr in range(8):
                if rr != col and ((M_f2[rr] >> col) & 1):
                    M_f2[rr] ^= M_f2[col]
                    T_f2[rr] ^= T_f2[col]
        norm_ana = [[0] * (3 * n) for _ in range(8)]
        for t in range(8):
            for s in range(8):
                if (T_f2[t] >> s) & 1:
                    for j in range(3 * n):
                        norm_ana[t][j] ^= ana_duals[s][j]
        # Solve for init_C (8 x (len(H_red)-1))
        num_free = len(H_red) - 1
        # Pick num_free independent columns of H_red[1:]
        sub_cols = []
        for j in range(3 * n):
            if j in erased:
                continue
            cand = sub_cols + [j]
            tmp = [[H_red[u + 1][jj] for jj in cand] for u in range(num_free)]
            rk = 0
            for cc in range(len(cand)):
                piv = next((rr for rr in range(rk, num_free) if tmp[rr][cc] != 0), None)
                if piv is None:
                    continue
                tmp[rk], tmp[piv] = tmp[piv], tmp[rk]
                invp = gf.inv(tmp[rk][cc])
                for rr in range(rk + 1, num_free):
                    if tmp[rr][cc]:
                        fac = gf.mul(tmp[rr][cc], invp)
                        for c2 in range(cc, len(cand)):
                            tmp[rr][c2] ^= gf.mul(fac, tmp[rk][c2])
                rk += 1
            if rk == len(cand):
                sub_cols = cand
                if len(sub_cols) == num_free:
                    break
        M_sub = [[H_red[u + 1][jj] for u in range(num_free)] for jj in sub_cols]
        M_sub_inv = gf_mat_inv(gf, M_sub)
        init_C = [[0] * num_free for _ in range(8)]
        for t in range(8):
            rhs = [norm_ana[t][jj] ^ gf.mul(1 << t, H_red[0][jj]) for jj in sub_cols]
            for u in range(num_free):
                s = 0
                for ii in range(num_free):
                    s ^= gf.mul(M_sub_inv[u][ii], rhs[ii])
                init_C[t][u] = s

        _, opt_ranks, opt_dual, _ = optimize_weighted_dual(
            gf, H_red, erased, target, weights_wan, init_C=init_C, restarts=14, seed=500 + n
        )
        verify_multi_erasure_trace_repair(gf, H, erased, target, opt_dual, trials=12)
        opt_wan = sum(opt_ranks[n:])
        opt_local = sum(opt_ranks[:n])
        opt_s1 = opt_ranks[n:2 * n]
        opt_s2 = opt_ranks[2 * n:3 * n]

        # Also verify analytical scheme across ALL 3 * C(n,2) double-failure pairs!
        all_pairs_verified = 0
        for fi in range(3):
            for j1, j2 in combinations(range(n), 2):
                ad = analytical_mr_lrc_h2_duals(gf, 3, n, zs, d_site, fi, j1, j2)
                rk_t = f2_rank([ad[t][fi * n + j1] for t in range(8)])
                assert rk_t == 8
                wan_p = sum(
                    f2_rank([ad[t][si * n + jj] for t in range(8)])
                    for si in range(3) if si != fi for jj in range(n)
                )
                assert wan_p == 12 * (n - 1)
                all_pairs_verified += 1

        print(f"\nT_{{3x{n}}}(0,1,2) [MR checks: {mr_checks:,} PASS | all {all_pairs_verified} double-fail pairs verified]:")
        print(f"  Naive WAN (raw / w-drop): {naive_wan_raw:3d}b / {naive_wan_drop:3d}b | MR-LRC Counting LB: {wan_lb:3d}b")
        print(f"  Analytical Subfield WAN : {ana_wan:3d}b "
              f"({100*(naive_wan_drop-ana_wan)/naive_wan_drop:5.1f}% vs drop, "
              f"{100*(naive_wan_raw-ana_wan)/naive_wan_raw:5.1f}% vs raw) | local={ana_local}b")
        print(f"  Optimized Dual WAN      : {opt_wan:3d}b "
              f"({100*(naive_wan_drop-opt_wan)/naive_wan_drop:5.1f}% vs drop, "
              f"{100*(naive_wan_raw-opt_wan)/naive_wan_raw:5.1f}% vs raw) | local={opt_local}b")
        print(f"    Site1 bits: {opt_s1} (sum={sum(opt_s1)})")
        print(f"    Site2 bits: {opt_s2} (sum={sum(opt_s2)})")

        mr_lrc_h2_results.append({
            "grid": f"T_{{3x{n}}}(0,1,2)",
            "m": 3, "n": n, "a": 1, "b": 0, "h": 2,
            "mr_patterns_verified": mr_checks,
            "all_double_fail_pairs_verified": all_pairs_verified,
            "naive_wan_raw_bits": naive_wan_raw,
            "naive_wan_drop_bits": naive_wan_drop,
            "mr_lrc_counting_lb_bits": wan_lb,
            "analytical_wan_bits": ana_wan,
            "analytical_savings_vs_drop_pct": round(100 * (naive_wan_drop - ana_wan) / naive_wan_drop, 2),
            "analytical_savings_vs_raw_pct": round(100 * (naive_wan_raw - ana_wan) / naive_wan_raw, 2),
            "optimized_wan_bits": opt_wan,
            "optimized_savings_vs_drop_pct": round(100 * (naive_wan_drop - opt_wan) / naive_wan_drop, 2),
            "optimized_savings_vs_raw_pct": round(100 * (naive_wan_raw - opt_wan) / naive_wan_raw, 2),
            "optimized_local_bits": opt_local,
            "site1_bits": opt_s1,
            "site2_bits": opt_s2,
        })

    # ========================================================================
    # PART B: Multi-Site MR-LRC with h=2 + Intra-Site a=2 T_{3 x n}(2, 0, 2)
    # ========================================================================
    print("\n" + "=" * 84)
    print("PART B: MULTI-SITE MR-LRC T_{3 x n}(a=2, b=0, h=2) OVER GF(256)")
    print("Scenario 1: Single-node repair (0 WAN + intra-site trace repair)")
    print("Scenario 2: Triple failure in Site 0 (exceeds a=2 -> cross-site WAN trace repair)")
    print("=" * 84)
    mr_lrc_a2_results = []
    for n in [8, 12, 16]:
        zs = gf.subfield[:n]
        # Local parities per site: sum_j c_{i,j} = 0 and sum_j z_j c_{i,j} = 0 (RS(n, n-2) per site!)
        # Global parities (h=2): sum_{i,j} d_i z_j^2 c_{i,j} = 0 and sum_{i,j} e_i z_j^3 c_{i,j} = 0
        # Verify MR property for triple failure in Site 0 (with local parities eliminated)
        N = 3 * n
        H_a2 = []
        for i in range(3):
            r0 = [0] * N
            r1 = [0] * N
            for j in range(n):
                r0[i * n + j] = 1
                r1[i * n + j] = zs[j]
            H_a2.append(r0)
            H_a2.append(r1)
        # Global parities: gamma1_{i,j} = z_j^2, gamma2_{i,j} = d_i * z_j^4 (or d_i * z_j^3)
        # Check with z_j^2 and d_i * z_j^3 (Vandermonde inside each site: 1, z, z^2, z^3 -> full rank for 4 erasures in 1 site!)
        g1 = [0] * N
        g2 = [0] * N
        for i in range(3):
            for j in range(n):
                z = zs[j]
                z2 = gf.mul(z, z)
                z3 = gf.mul(z2, z)
                g1[i * n + j] = z2
                g2[i * n + j] = gf.mul(d_site[i], z3)
        H_a2.append(g1)
        H_a2.append(g2)

        # Scenario 2: 3 failures in Site 0: cols 0, 1, 2
        erased3 = [0, 1, 2]
        H_red3 = reduce_H_for_erasure_set(gf, H_a2, erased3, 0)
        # Note: naive WAN drops 2 nodes per remote site (using a=2 local parities!) => 8 * 2*(n-2) = 16*(n-2)
        naive_wan_drop2 = 16 * (n - 2)
        naive_wan_raw = 16 * n
        weights_wan = [1 if j < n else 1000 for j in range(N)]

        # Construct EXPLICIT analytical subfield-coset duals for T_{3xn}(2,0,2):
        # For each dual t=0..7:
        #   - t < 4: u_t in GF(16), v_t = 0
        #   - t >= 4: u_t = 0, v_t in d_1^{-1} * GF(16)
        # For each site i, solve its 2 local parities (a0_i + a1_i * z_j) to kill
        #   - on Site 0: (0, 1) and (0, 2)
        #   - on Remote Sites 1, 2: (i, 0) and (i, 1)
        sf_basis = []
        for x in gf.subfield:
            if x and f2_rank(sf_basis + [x]) > len(sf_basis):
                sf_basis.append(x)
                if len(sf_basis) == 4:
                    break
        d1_inv = gf.inv(d_site[1])
        ana_d3 = [[0] * N for _ in range(8)]
        for t in range(8):
            u = sf_basis[t] if t < 4 else 0
            v = 0 if t < 4 else gf.mul(d1_inv, sf_basis[t - 4])
            for i in range(3):
                ka, kb = (1, 2) if i == 0 else (0, 1)
                za, zb = zs[ka], zs[kb]
                va = gf.mul(u, gf.mul(za, za)) ^ gf.mul(v, gf.mul(d_site[i], gf.mul(gf.mul(za, za), za)))
                vb = gf.mul(u, gf.mul(zb, zb)) ^ gf.mul(v, gf.mul(d_site[i], gf.mul(gf.mul(zb, zb), zb)))
                # Solve a0 + a1*za = va, a0 + a1*zb = vb => a1 = (va ^ vb) / (za ^ zb), a0 = va ^ a1*za
                a1 = gf.div(va ^ vb, za ^ zb)
                a0 = va ^ gf.mul(a1, za)
                for j in range(n):
                    zj = zs[j]
                    z2 = gf.mul(zj, zj)
                    z3 = gf.mul(z2, zj)
                    ana_d3[t][i * n + j] = (
                        gf.mul(u, z2) ^ gf.mul(v, gf.mul(d_site[i], z3)) ^ a0 ^ gf.mul(a1, zj)
                    )
        verify_multi_erasure_trace_repair(gf, H_a2, erased3, 0, ana_d3, trials=12)
        ana_r3 = [0 if j in erased3 else f2_rank([ana_d3[t][j] for t in range(8)]) for j in range(N)]
        ana_wan3 = sum(ana_r3[n:])
        assert ana_wan3 == 12 * (n - 2)

        # Convert ana_d3 into init_C3 for H_red3!
        e_vals3 = [ana_d3[t][0] for t in range(8)]
        M_f2 = e_vals3[:]
        T_f2 = [1 << t for t in range(8)]
        for col in range(8):
            piv = next(rr for rr in range(col, 8) if (M_f2[rr] >> col) & 1)
            M_f2[col], M_f2[piv] = M_f2[piv], M_f2[col]
            T_f2[col], T_f2[piv] = T_f2[piv], T_f2[col]
            for rr in range(8):
                if rr != col and ((M_f2[rr] >> col) & 1):
                    M_f2[rr] ^= M_f2[col]
                    T_f2[rr] ^= T_f2[col]
        norm_ana3 = [[0] * N for _ in range(8)]
        for t in range(8):
            for s in range(8):
                if (T_f2[t] >> s) & 1:
                    for j in range(N):
                        norm_ana3[t][j] ^= ana_d3[s][j]
        nf3 = len(H_red3) - 1
        sub_cols3 = []
        for j in range(N):
            if j in erased3:
                continue
            cand = sub_cols3 + [j]
            tmp = [[H_red3[u + 1][jj] for jj in cand] for u in range(nf3)]
            rk = 0
            for cc in range(len(cand)):
                piv = next((rr for rr in range(rk, nf3) if tmp[rr][cc] != 0), None)
                if piv is None:
                    continue
                tmp[rk], tmp[piv] = tmp[piv], tmp[rk]
                invp = gf.inv(tmp[rk][cc])
                for rr in range(rk + 1, nf3):
                    if tmp[rr][cc]:
                        fac = gf.mul(tmp[rr][cc], invp)
                        for c2 in range(cc, len(cand)):
                            tmp[rr][c2] ^= gf.mul(fac, tmp[rk][c2])
                rk += 1
            if rk == len(cand):
                sub_cols3 = cand
                if len(sub_cols3) == nf3:
                    break
        M_s3 = [[H_red3[u + 1][jj] for u in range(nf3)] for jj in sub_cols3]
        M_s3_inv = gf_mat_inv(gf, M_s3)
        init_C3 = [[0] * nf3 for _ in range(8)]
        for t in range(8):
            rhs = [norm_ana3[t][jj] ^ gf.mul(1 << t, H_red3[0][jj]) for jj in sub_cols3]
            for u in range(nf3):
                s_acc = 0
                for ii in range(nf3):
                    s_acc ^= gf.mul(M_s3_inv[u][ii], rhs[ii])
                init_C3[t][u] = s_acc

        _, opt_r3, opt_d3, _ = optimize_weighted_dual(
            gf, H_red3, erased3, 0, weights_wan, init_C=init_C3, restarts=12, seed=700 + n
        )
        verify_multi_erasure_trace_repair(gf, H_a2, erased3, 0, opt_d3, trials=12)
        opt_wan3 = sum(opt_r3[n:])

        # Also verify Scenario 1 (single-node failure in Site 0: intra-site RS(n, n-2) trace repair, 0 WAN!)
        H_local = [[1] * n, zs[:]]
        H_loc_red = reduce_H_for_erasure_set(gf, H_local, [0], 0)
        _, opt_loc_r, opt_loc_d, _ = optimize_weighted_dual(
            gf, H_loc_red, [0], 0, [1] * n, restarts=10, seed=750 + n
        )
        verify_multi_erasure_trace_repair(gf, H_local, [0], 0, opt_loc_d, trials=12)
        loc_naive = 8 * (n - 2)
        loc_opt = sum(opt_loc_r)

        print(f"T_{{3x{n}}}(2,0,2):")
        print(f"  Single-node intra-site  : 0 WAN | LAN naive={loc_naive:3d}b -> trace={loc_opt:3d}b "
              f"({100*(loc_naive-loc_opt)/loc_naive:5.1f}% LAN saved)")
        print(f"  Triple-fail in Site 0   : naive_drop2={naive_wan_drop2:3d}b (raw {naive_wan_raw}b) | "
              f"analytical={ana_wan3:3d}b (25.0%) | opt_WAN={opt_wan3:3d}b "
              f"({100*(naive_wan_drop2-opt_wan3)/naive_wan_drop2:5.1f}% vs drop2, "
              f"{100*(naive_wan_raw-opt_wan3)/naive_wan_raw:5.1f}% vs raw)")
        print(f"    Site1: {opt_r3[n:2*n]} (sum={sum(opt_r3[n:2*n])}) | "
              f"Site2: {opt_r3[2*n:]} (sum={sum(opt_r3[2*n:])})")
        mr_lrc_a2_results.append({
            "grid": f"T_{{3x{n}}}(2,0,2)",
            "m": 3, "n": n, "a": 2, "b": 0, "h": 2,
            "single_fail_lan_naive_bits": loc_naive,
            "single_fail_lan_trace_bits": loc_opt,
            "single_fail_lan_savings_pct": round(100 * (loc_naive - loc_opt) / loc_naive, 2),
            "naive_wan_raw_bits": naive_wan_raw,
            "naive_wan_drop2_bits": naive_wan_drop2,
            "analytical_wan_bits": ana_wan3,
            "optimized_wan_bits": opt_wan3,
            "savings_vs_drop2_pct": round(100 * (naive_wan_drop2 - opt_wan3) / naive_wan_drop2, 2),
            "savings_vs_raw_pct": round(100 * (naive_wan_raw - opt_wan3) / naive_wan_raw, 2),
            "site1_bits": opt_r3[n:2 * n],
            "site2_bits": opt_r3[2 * n:],
        })

    # ========================================================================
    # PART C: FULL 2D MR GRID CODES T_{3 x n}(1, 1, 2) (UNMODIFIED MATRICES)
    # Scenario: 4-cycle cross-site erasure {(0,0), (0,1), (1,0), (1,1)}
    # (2 failures in Site 0 + 2 matching failures in Site 1 -> exceeds row/col parities)
    # ========================================================================
    print("\n" + "=" * 84)
    print("PART C: FULL 2D MR GRID CODES T_{3 x n}(1,1,2): UNMODIFIED GF(256) MATRICES")
    print("Scenario: 4-cycle cross-site failure {(0,0),(0,1),(1,0),(1,1)}")
    print("=" * 84)
    repo_root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    mr_grid_data_dir = os.path.join(repo_root, "verifiers", "mr_grid", "data")

    full_grid_cases = []
    for fname, label in [
        ("sol_t3x8_h2_frob_gf256.json", "T_{3x8}(1,1,2) Frobenius-Moore"),
        ("sol_t3x12_h2_frob_gf256.json", "T_{3x12}(1,1,2) Frobenius-Moore"),
        ("sol_t3x16_h2_frob_gf256.json", "T_{3x16}(1,1,2) Frobenius-Moore"),
    ]:
        with open(os.path.join(mr_grid_data_dir, fname)) as f:
            d = json.load(f)
        full_grid_cases.append((label, d["m"], d["n"], d["layers"]))

    # Also include Norm-One T_{3 x 17}(1, 1, 2)
    c22_layers, _, _ = build_c22_norm_one_t3x17(gf)
    full_grid_cases.append(("T_{3x17}(1,1,2) Norm-One", 3, 17, c22_layers))

    full_grid_results = []
    for label, m_g, n_g, layers in full_grid_cases:
        H_grid = build_full_mr_grid_H(m_g, n_g, layers)
        # 4-cycle erasure: (0,0), (0,1), (1,0), (1,1) -> indices 0, 1, n_g, n_g+1
        erased4 = [0, 1, n_g, n_g + 1]
        target = 0
        H_red4 = reduce_H_for_erasure_set(gf, H_grid, erased4, target)

        # Compute full-symbol (8-bit/helper) 1-global-parity baseline by dropping
        # the second global parity row and eliminating n - 1 surviving coordinates
        # (prioritizing remote sites 1 and 2) via the remaining row/column parities.
        N_g = m_g * n_g
        H_grid_h1 = H_grid[:-1]
        H_red_h1 = reduce_H_for_erasure_set(gf, H_grid_h1, erased4, target)
        r_h1 = len(H_red_h1)
        rem_cols_pref = [j for j in range(n_g, N_g) if j not in erased4] + [j for j in range(n_g) if j not in erased4]
        vec_h1 = H_red_h1[0][:]
        # Row-reduce H_red_h1[1:] prioritizing remote columns first for 1-global full-byte WAN baseline.
        F = [row[:] for row in H_red_h1[1:]]
        rf = len(F)
        used = 0
        for col in rem_cols_pref:
            piv = next((rr for rr in range(used, rf) if F[rr][col] != 0), None)
            if piv is None:
                continue
            F[used], F[piv] = F[piv], F[used]
            invp = gf.inv(F[used][col])
            for c in range(N_g):
                F[used][c] = gf.mul(F[used][c], invp)
            for rr in range(rf):
                if rr != used and F[rr][col] != 0:
                    fac = F[rr][col]
                    for c in range(N_g):
                        F[rr][c] ^= gf.mul(fac, F[used][c])
            # Eliminate col from vec_h1!
            if vec_h1[col] != 0:
                fac = vec_h1[col]
                for c in range(N_g):
                    vec_h1[c] ^= gf.mul(fac, F[used][c])
            used += 1
            if used == rf:
                break
        naive_fb_total_nodes = sum(1 for j in range(N_g) if j not in erased4 and vec_h1[j] != 0)
        naive_fb_wan_nodes = sum(1 for j in range(n_g, N_g) if j not in erased4 and vec_h1[j] != 0)
        naive_fb_total_bits = 8 * naive_fb_total_nodes
        naive_fb_wan_bits = 8 * naive_fb_wan_nodes

        # Also check naive full-byte with BOTH global parities (1 extra free row -> saves 1 more node = 8 bits)
        F2 = [row[:] for row in H_red4[1:]]
        rf2 = len(F2)
        vec_h2 = H_red4[0][:]
        used2 = 0
        for col in rem_cols_pref:
            piv = next((rr for rr in range(used2, rf2) if F2[rr][col] != 0), None)
            if piv is None:
                continue
            F2[used2], F2[piv] = F2[piv], F2[used2]
            invp = gf.inv(F2[used2][col])
            for c in range(N_g):
                F2[used2][c] = gf.mul(F2[used2][c], invp)
            for rr in range(rf2):
                if rr != used2 and F2[rr][col] != 0:
                    fac = F2[rr][col]
                    for c in range(N_g):
                        F2[rr][c] ^= gf.mul(fac, F2[used2][c])
            if vec_h2[col] != 0:
                fac = vec_h2[col]
                for c in range(N_g):
                    vec_h2[c] ^= gf.mul(fac, F2[used2][c])
            used2 += 1
            if used2 == rf2:
                break
        naive_h2_wan_bits = 8 * sum(1 for j in range(n_g, N_g) if j not in erased4 and vec_h2[j] != 0)
        naive_h2_tot_bits = 8 * sum(1 for j in range(N_g) if j not in erased4 and vec_h2[j] != 0)

        # NOW run our TRACE-REPAIR OPTIMIZER on H_red4!
        # Replace H_red4[0] with vec_h2 and H_red4[1:] with F2 (exact same row space,
        # already pre-sparse in remote WAN columns: huge head start!)
        H_red4_sparse = [vec_h2] + F2
        # Mode 1: Minimize cross-site WAN bits (Sites 1 & 2, weight 1000) + local tie-break (weight 1)
        weights_wan4 = [1 if j < n_g else 1000 for j in range(N_g)]
        _, opt_r4_wan, opt_d4_wan, _ = optimize_weighted_dual(
            gf, H_red4_sparse, erased4, target, weights_wan4, restarts=10, seed=900 + n_g
        )
        verify_multi_erasure_trace_repair(gf, H_grid, erased4, target, opt_d4_wan, trials=8)
        tr_wan_bits = sum(opt_r4_wan[n_g:])
        tr_tot_with_wan_opt = sum(opt_r4_wan)

        # Mode 2: Minimize TOTAL helper bits across all 3 sites (uniform weight 1)
        weights_tot4 = [1] * N_g
        _, opt_r4_tot, opt_d4_tot, _ = optimize_weighted_dual(
            gf, H_red4_sparse, erased4, target, weights_tot4, restarts=10, seed=950 + n_g
        )
        verify_multi_erasure_trace_repair(gf, H_grid, erased4, target, opt_d4_tot, trials=8)
        tr_min_tot_bits = sum(opt_r4_tot)
        tr_wan_at_min_tot = sum(opt_r4_tot[n_g:])

        print(f"\n{label} (k={2*n_g - 4}, 4-cycle erased):")
        print(f"  Naive full-byte (1-glob / 2-glob): WAN={naive_fb_wan_bits:3d}b / {naive_h2_wan_bits:3d}b | "
              f"Total={naive_fb_total_bits:3d}b / {naive_h2_tot_bits:3d}b")
        print(f"  Trace Repair (WAN-opt)           : WAN={tr_wan_bits:3d}b "
              f"({100*(naive_fb_wan_bits-tr_wan_bits)/naive_fb_wan_bits:5.1f}% vs 1-glob, "
              f"{100*(naive_h2_wan_bits-tr_wan_bits)/naive_h2_wan_bits:5.1f}% vs 2-glob) | Total={tr_tot_with_wan_opt:3d}b")
        print(f"  Trace Repair (Total-opt)         : Total={tr_min_tot_bits:3d}b "
              f"({100*(naive_fb_total_bits-tr_min_tot_bits)/naive_fb_total_bits:5.1f}% vs 1-glob, "
              f"{100*(naive_h2_tot_bits-tr_min_tot_bits)/naive_h2_tot_bits:5.1f}% vs 2-glob) | WAN={tr_wan_at_min_tot:3d}b")
        print(f"    WAN-opt remote bits S1: {opt_r4_wan[n_g:2*n_g]} | S2: {opt_r4_wan[2*n_g:]}")

        full_grid_results.append({
            "grid": label, "m": m_g, "n": n_g, "k": 2 * n_g - 4,
            "naive_1glob_wan_bits": naive_fb_wan_bits,
            "naive_2glob_wan_bits": naive_h2_wan_bits,
            "naive_1glob_total_bits": naive_fb_total_bits,
            "naive_2glob_total_bits": naive_h2_tot_bits,
            "trace_wan_opt_wan_bits": tr_wan_bits,
            "trace_wan_opt_total_bits": tr_tot_with_wan_opt,
            "trace_wan_savings_vs_1glob_pct": round(100 * (naive_fb_wan_bits - tr_wan_bits) / naive_fb_wan_bits, 2),
            "trace_wan_savings_vs_2glob_pct": round(100 * (naive_h2_wan_bits - tr_wan_bits) / naive_h2_wan_bits, 2),
            "trace_tot_opt_total_bits": tr_min_tot_bits,
            "trace_tot_opt_wan_bits": tr_wan_at_min_tot,
            "trace_tot_savings_vs_1glob_pct": round(100 * (naive_fb_total_bits - tr_min_tot_bits) / naive_fb_total_bits, 2),
            "trace_tot_savings_vs_2glob_pct": round(100 * (naive_h2_tot_bits - tr_min_tot_bits) / naive_h2_tot_bits, 2),
        })

    print(f"\nAll MR grid trace-repair schemes verified bit-exact! Completed in {time.time() - t0:.2f}s")
    base_dir = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(base_dir, "mr_grid_trace_results.json"), "w") as f:
        json.dump({
            "mr_lrc_h2": mr_lrc_h2_results,
            "mr_lrc_a2_h2": mr_lrc_a2_results,
            "full_2d_mr_grids": full_grid_results,
        }, f, indent=2)


if __name__ == "__main__":
    main()
