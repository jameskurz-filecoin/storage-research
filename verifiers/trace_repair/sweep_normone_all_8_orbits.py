#!/usr/bin/env python3
"""
All-8-Orbit Sweep & Full Automorphism Verifier for Norm-One T_{3x17}(1, 1, 2)
over GF(256) [0x11d].

Covers all 8 cyclic orbits of the C(17, 2) = 136 unordered column pairs under the
order-17 norm-one subgroup U = {x in GF(256)^* : x^17 = 1} (generator g = 15),
and verifies full S_3 row-pair symmetry across all 3 row pairs {(0,1), (0,2), (1,2)}
plus the order-8 Frobenius-inversion semilinear automorphism Phi: v'_{i, x^{-2}} = v_{i, x}^2,
certifying all 3 * 136 = 408 possible 4-cycle erasures (1,632 (4-cycle, target) pairs).

Note on independent orbits:
  Under Phi (d -> +/- 2d mod 17), the 8 cyclic orbits partition into exactly 2
  independent semilinear orbits:
    - Semilinear Orbit A (QR):  d in {1, 2, 4, 8}
    - Semilinear Orbit B (QNR): d in {3, 5, 6, 7}
  Hence agreement across all 8 cyclic orbits represents 2 independent semilinear classes.

Key exact mathematical reductions, bounds, and verifications performed:
  1. Partition verification:
       Verifies that {0, col_d} (U[0] = 1, U[col_d] = g^d for d = 1..8) generate 8
       disjoint orbits of size 17 covering all 136/136 unordered column pairs.
  2. Exact exhaustive full-symbol remote-support baselines for each d in 1..8:
       - Same code (2-global, h=2, k=30; 65,536 remote-diff vectors):
         exact full-symbol minimum = 15 symbols (120b), matching the k - 15 local-free
         baseline (with 15 surviving local Site-0 shards read in full = 120 local bits).
       - Reference different code (1-global, h=1, k=31; 256 remote-diff vectors):
         exact full-symbol minimum = 16 symbols (128b). Reported separately as a
         different-code reference, never conflated as the 2-global baseline.
       - Counting lower bounds for F_2-linear schemes derived dynamically from
         max_zeros = 17 - min_2g (= 2):
           * Single-target Phase 1 (17 remote columns): >= 53 bits (53 <= P1 <= 60).
           * Two-stage Site-2-absorbed 4-cycle class (15 untouched columns + 16b on
             erased columns): >= 44 + 16 = 60 bits (60 <= Total_{2-stage} <= 68).
         Achieved 60b (Phase 1) and 68b (4-cycle) are heuristic upper bounds from ILS,
         not certified global optima.
  3. Exact 17 -> 2 remote-difference reduction (exact for WAN when local Site-0 reads
     are free; Site 0 reads all 120 local bits, and local I/O is not minimized):
       - Across all 256^(15*8) choices of the 15 free untouched column parities across
         8 dual rows (2 column parities are pinned by vanishing on (1,0) and (1,col_d)),
         WAN cost satisfies rank(v_{1,j}) + rank(v_{2,j}) >= rank(d_j) with equality at
         v_{1,j} = 0 (Site-1 WAN = 0b, pure Site-2 WAN = sum rank(d_j)).
       - Optimizes Phase-1 objective (wts = 99 on erased cols, 100 on untouched cols)
         across all 8 cyclic orbits, AND directly tests the completed-4-cycle objective
         (wts = 0 on erased cols, 100 on 15 untouched cols) on both semilinear orbit
         representatives (d=1 QR and d=3 QNR).
       - Explicitly checks non-vacuous dual-column ranks (target rank = 8, other 3
         erased columns rank = 0, all 17 Site-1 columns rank = 0), explicit Phase-1-only
         F_2 span membership (target in span(local + P1) BEFORE adding P2), and joint
         4-cycle bit-exact recovery + explicit Site-1 delivery accounting (+16b -> 84b
         vs 136b baseline, -38.24%).
  4. Explicit automorphism transport verifications:
       - All 17 cyclic U-shifts on Orbit d=1 (bit-exact P1 + 4-cycle).
       - All 6 S_3 row permutations (RowSpace(H) invariance + bit-exact transport).
       - All 8 powers Phi^0 .. Phi^7 on both Orbit A (d=1) and Orbit B (d=3),
         explicitly including Phi^4 which transports to the second target (0, col_d)
         of the same 4-cycle.

Writes receipt (including explicit d=1 and d=3 dual witnesses) to:
  investigations/moon38-trace-repair/normone_all_8_orbits_receipt.json
"""

import concurrent.futures
import json
import os
import random
import time
from itertools import combinations, permutations
from pathlib import Path

from rs_trace_repair_optimizer import GF2m, f2_rank, gf_mat_inv
from mr_grid_trace_repair import (
    build_c22_norm_one_t3x17,
    build_full_mr_grid_H,
    reduce_H_for_erasure_set,
    verify_multi_erasure_trace_repair,
)
from optimality_push import (
    compile_c_engine,
    extract_helper_betas_and_weights,
    run_c_opt,
)
from verify_exact_baselines_and_pairs import gf_rank

BASE_DIR = Path(__file__).resolve().parent


# ============================================================================
# Linear-Algebra Helpers over GF(256) and F_2
# ============================================================================

def build_generator_and_binary_basis(gf: GF2m, H_mat):
    """Build exact 30x51 GF(256) generator G and 240-dim F_2 codeword basis; assert H*G^T == 0."""
    A = [row[:] for row in H_mat]
    piv_cols = []
    r_idx = 0
    for col in range(51):
        piv = next((r for r in range(r_idx, 21) if A[r][col] != 0), None)
        if piv is None:
            continue
        A[r_idx], A[piv] = A[piv], A[r_idx]
        invp = gf.inv(A[r_idx][col])
        A[r_idx] = [gf.mul(x, invp) for x in A[r_idx]]
        for r in range(21):
            if r != r_idx and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][c] ^ gf.mul(fac, A[r_idx][c]) for c in range(51)]
        piv_cols.append(col)
        r_idx += 1
    assert len(piv_cols) == 21
    free_cols = [c for c in range(51) if c not in piv_cols]
    G_mat = []
    for fc in free_cols:
        cw = [0] * 51
        cw[fc] = 1
        for pi, pc in enumerate(piv_cols):
            cw[pc] = A[pi][fc]
        G_mat.append(cw)
    assert len(G_mat) == 30

    # Direct orthogonality verification: H * G^T == 0 over GF(256)
    for r in range(21):
        hr = H_mat[r]
        for fi in range(30):
            gf_row = G_mat[fi]
            acc = 0
            for c in range(51):
                if hr[c] and gf_row[c]:
                    acc ^= gf.mul(hr[c], gf_row[c])
            assert acc == 0, f"H * G^T != 0 at ({r}, {fi})!"

    basis_cws = [
        [gf.mul(1 << bit, G_mat[fi][c]) for c in range(51)]
        for fi in range(30)
        for bit in range(8)
    ]
    return G_mat, basis_cws


def f2_rank_ints(rows):
    """Exact rank over F_2 of a list of Python-int bitvectors."""
    basis = []
    for x in rows:
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def f2_solve_row_combinations(obs_rows, target_rows):
    """
    Given obs_rows (list of M 240-bit ints) and target_rows (list of T 240-bit ints),
    express every target_row as an exact F_2 XOR combination of obs_rows.
    Returns list of T bitmasks (Python ints of width M) such that
      XOR_{i : (mask >> i) & 1} obs_rows[i] == target_rows[t].
    Raises AssertionError if any target_row is NOT in span(obs_rows).
    """
    basis_vec = []
    basis_mask = []
    for idx, vec in enumerate(obs_rows):
        x = vec
        m = 1 << idx
        for bv, bm in zip(basis_vec, basis_mask):
            if (x ^ bv) < x:
                x ^= bv
                m ^= bm
        if x:
            pos = 0
            while pos < len(basis_vec) and basis_vec[pos] > x:
                pos += 1
            basis_vec.insert(pos, x)
            basis_mask.insert(pos, m)

    combos = []
    for tgt in target_rows:
        x = tgt
        m = 0
        for bv, bm in zip(basis_vec, basis_mask):
            if (x ^ bv) < x:
                x ^= bv
                m ^= bm
        assert x == 0, "Target bit is NOT in the F_2-span of observations!"
        combos.append(m)
    return combos


def gw_counting_lb(num_cols: int, max_zeros: int, ell: int = 8) -> int:
    """
    Exact Guruswami-Wootters counting lower bound for F_2-linear schemes over
    `num_cols` columns where every nonzero remote-difference codeword has at most
    `max_zeros` zeros:
      sum_{j=0}^{num_cols-1} (2^(ell - b_j) - 1) <= max_zeros * (2^ell - 1).
    By convexity of 2^(ell - b), the minimum sum(b_j) is achieved by a two-level
    allocation taking values in {b_low, b_low + 1}.
    """
    rhs = max_zeros * ((1 << ell) - 1)
    best = ell * num_cols
    for b_low in range(0, ell + 1):
        for cnt_low in range(0, num_cols + 1):
            cnt_high = num_cols - cnt_low
            b_high = min(ell, b_low + 1)
            lhs = cnt_low * ((1 << (ell - b_low)) - 1) + cnt_high * ((1 << (ell - b_high)) - 1)
            if lhs <= rhs:
                tot = cnt_low * b_low + cnt_high * b_high
                if tot < best:
                    best = tot
    return best


def lift_diff_to_full_dual(gf: GF2m, d_opt, col_d: int, H_red4, d0, b_vecs, b_full):
    """
    Lift an 8x17 remote-difference dual matrix d_opt back to a full 8x51 dual matrix
    in RowSpace(H) vanishing on {col_d, 17, 17+col_d}, full-rank at target 0,
    with Site-1 WAN = 0b and Site-2 WAN = sum_j rank(d_opt[:, j]).
    """
    M3 = [d0, b_vecs[0], b_vecs[1]]
    assert gf_rank(gf, M3) == 3
    pcols = []
    for c in range(17):
        cand = pcols + [c]
        if gf_rank(gf, [[M3[r][j] for j in cand] for r in range(3)]) == len(cand):
            pcols = cand
            if len(pcols) == 3:
                break
    assert len(pcols) == 3
    Ainv = gf_mat_inv(gf, [[M3[r][pcols[i]] for r in range(3)] for i in range(3)])

    dual_51 = []
    for t in range(8):
        rhs = [d_opt[t][j] for j in pcols]
        a_t, c0_t, c1_t = [
            gf.mul(Ainv[r][0], rhs[0]) ^ gf.mul(Ainv[r][1], rhs[1]) ^ gf.mul(Ainv[r][2], rhs[2])
            for r in range(3)
        ]
        for j in range(17):
            chk = gf.mul(a_t, d0[j]) ^ gf.mul(c0_t, b_vecs[0][j]) ^ gf.mul(c1_t, b_vecs[1][j])
            assert chk == d_opt[t][j]
        row51 = [
            gf.mul(a_t, H_red4[0][j]) ^ gf.mul(c0_t, b_full[0][j]) ^ gf.mul(c1_t, b_full[1][j])
            for j in range(51)
        ]
        # Apply pure column parity c_j = row51[17 + j] on each of the 15 untouched columns
        # so Site 1 is identically 0 and Site 2 equals d_opt[t][j].
        for j in range(17):
            if j in (0, col_d):
                assert row51[17 + j] == 0
                assert row51[34 + j] == d_opt[t][j]
                continue
            cj = row51[17 + j]
            row51[j] ^= cj
            row51[17 + j] ^= cj
            row51[34 + j] ^= cj
            assert row51[17 + j] == 0
            assert row51[34 + j] == d_opt[t][j]
        dual_51.append(row51)
    return dual_51


def evaluate_phase2_and_verify_4cycle(
    gf: GF2m, G_mat, basis_cws, erased4, local_row: int, dual_51, target_idx: int, trials: int = 16
):
    """
    Given a Phase-1 dual scheme `dual_51` isolating `target_idx` under 4-cycle
    `erased4 = [(r1, j1), (r1, j2), (r2, j1), (r2, j2)]` (with `local_row = r1`),
    directly verifies:
      - Non-vacuous erased-column ranks on dual_51:
          f2_rank(dual_51[:, target_idx]) == 8,
          f2_rank(dual_51[:, e]) == 0 for all e in erased4 \ {target_idx}.
      - Explicit Phase-1-only span membership: all 8 bits of `target_idx` lie in
        span(obs_local + obs_p1_wan) BEFORE adding any Phase-2 observations.
      - Exact binary observation ranks: rk_local (=120), rk_p1, rk_p1_e4,
        min_ext = rk_p1_e4 - rk_p1.
      - Explicit minimum Phase-2 extension witness strictly from the untouched third row
        in the two erased columns {(r3, j1), (r3, j2)}.
      - End-to-end bit-exact 4-shard joint recovery check over `trials` random codewords.
    """
    erased_set = set(erased4)
    erased_rows = sorted({e // 17 for e in erased4})
    erased_cols = sorted({e % 17 for e in erased4})
    assert len(erased_rows) == 2 and len(erased_cols) == 2
    assert local_row in erased_rows
    untouched_row = next(r for r in range(3) if r not in erased_rows)

    # Non-vacuous direct dual-column rank assertions on all 4 erased positions
    tgt_rk = f2_rank([dual_51[t][target_idx] for t in range(8)])
    assert tgt_rk == 8, f"Target dual column rank {tgt_rk} != 8"
    for e in erased4:
        if e != target_idx:
            erk = f2_rank([dual_51[t][e] for t in range(8)])
            assert erk == 0, f"Non-target erased dual column {e} has nonzero rank {erk}"

    b_bits, betas, _ = extract_helper_betas_and_weights(gf, dual_51, erased4, target_idx)
    for e in erased4:
        assert b_bits[e] == 0, f"Nonzero erased-helper width b_bits[{e}] = {b_bits[e]}"

    def bit_row(shard_j, k):
        val = 0
        for i, cw in enumerate(basis_cws):
            if (cw[shard_j] >> k) & 1:
                val |= (1 << i)
        return val

    def trace_row(shard_j, beta):
        val = 0
        for i, cw in enumerate(basis_cws):
            if gf.trace(gf.mul(beta, cw[shard_j])):
                val |= (1 << i)
        return val

    local_shards = [local_row * 17 + j for j in range(17) if j not in erased_cols]
    remote_shards = [
        r * 17 + j
        for r in range(3)
        if r != local_row
        for j in range(17)
        if (r * 17 + j) not in erased_set
    ]

    obs_local = [bit_row(s, k) for s in local_shards for k in range(8)]
    p1_specs = [(s, betas[s][idx]) for s in remote_shards for idx in range(b_bits[s])]
    obs_p1_wan = [trace_row(s, beta) for (s, beta) in p1_specs]

    # Explicit Phase-1-only span assertion BEFORE adding obs_p2_wan
    obs_target = [bit_row(target_idx, k) for k in range(8)]
    p1_target_combos = f2_solve_row_combinations(obs_local + obs_p1_wan, obs_target)
    assert len(p1_target_combos) == 8

    obs_e4 = [bit_row(e, k) for e in erased4 for k in range(8)]

    rk_local = f2_rank_ints(obs_local)
    rk_p1 = f2_rank_ints(obs_local + obs_p1_wan)
    rk_p1_e4 = f2_rank_ints(obs_local + obs_p1_wan + obs_e4)
    min_ext = rk_p1_e4 - rk_p1
    assert rk_local == 120

    # Construct explicit minimum Phase-2 extension witness from the 2 untouched-row shards
    # in the erased columns: s_a = (untouched_row, j1), s_b = (untouched_row, j2).
    ext_shards = [untouched_row * 17 + j for j in erased_cols]
    indep_ext = sum(8 - b_bits[s] for s in ext_shards)

    cur_basis = []
    for x in obs_local + obs_p1_wan:
        v = x
        for b in cur_basis:
            if (v ^ b) < v:
                v ^= b
        if v:
            cur_basis.append(v)
            cur_basis.sort(reverse=True)
    assert len(cur_basis) == rk_p1

    p2_specs = []
    obs_p2_wan = []
    for s in ext_shards:
        for bit in range(8):
            beta = 1 << bit
            tr = trace_row(s, beta)
            v = tr
            for b in cur_basis:
                if (v ^ b) < v:
                    v ^= b
            if v:
                cur_basis.append(v)
                cur_basis.sort(reverse=True)
                p2_specs.append((s, beta))
                obs_p2_wan.append(tr)
                if len(cur_basis) == rk_p1_e4:
                    break
        if len(cur_basis) == rk_p1_e4:
            break

    assert len(p2_specs) == min_ext, f"Expected {min_ext} ext bits, got {len(p2_specs)}"
    rk_final = f2_rank_ints(obs_local + obs_p1_wan + obs_p2_wan)
    rk_final_e4 = f2_rank_ints(obs_local + obs_p1_wan + obs_p2_wan + obs_e4)
    obs_ext_full = [bit_row(s, k) for s in ext_shards for k in range(8)]
    rk_final_ext = f2_rank_ints(obs_local + obs_p1_wan + obs_p2_wan + obs_ext_full)
    assert rk_final == rk_p1_e4 and rk_final_e4 == rk_p1_e4 and rk_final_ext == rk_p1_e4

    # Solve exact F_2 reconstruction map for all 32 erased bits and verify end-to-end
    all_obs = obs_local + obs_p1_wan + obs_p2_wan
    combos = f2_solve_row_combinations(all_obs, obs_e4)

    rng = random.Random(202600 + sum(erased4) + 17 * local_row)
    for _ in range(trials):
        msg = [rng.randrange(256) for _ in range(30)]
        cw = [0] * 51
        for fi in range(30):
            if msg[fi]:
                for j in range(51):
                    cw[j] ^= gf.mul(msg[fi], G_mat[fi][j])
        obs_bits = []
        for s in local_shards:
            val = cw[s]
            for k in range(8):
                obs_bits.append((val >> k) & 1)
        for s, beta in p1_specs:
            obs_bits.append(gf.trace(gf.mul(beta, cw[s])))
        for s, beta in p2_specs:
            obs_bits.append(gf.trace(gf.mul(beta, cw[s])))
        obs_int = 0
        for idx, b in enumerate(obs_bits):
            if b:
                obs_int |= (1 << idx)

        # Verify Phase-1-only reconstruction of target shard
        rec_tgt = 0
        for k in range(8):
            if bin(obs_int & p1_target_combos[k]).count("1") & 1:
                rec_tgt |= (1 << k)
        assert rec_tgt == cw[target_idx], f"Phase-1-only mismatch at target {target_idx}!"

        # Verify joint 4-cycle reconstruction of all 4 erased shards
        for ei, e in enumerate(erased4):
            rec_byte = 0
            for k in range(8):
                mask = combos[ei * 8 + k]
                bit_val = bin(obs_int & mask).count("1") & 1
                if bit_val:
                    rec_byte |= (1 << k)
            assert rec_byte == cw[e], f"Bit-exact 4-cycle mismatch at shard {e}!"

    return {
        "p1_wan_bits": len(p1_specs),
        "p1_site_breakdown": {
            f"row{r}": sum(b_bits[r * 17 + j] for j in range(17))
            for r in range(3)
        },
        "erased_dual_ranks_verified": True,
        "phase1_only_span_verified": True,
        "local_site0_read_bits": rk_local,
        "rk_local": rk_local,
        "rk_p1": rk_p1,
        "rk_p1_plus_e4": rk_p1_e4,
        "min_ext_bits": min_ext,
        "indep_ext_bits": indep_ext,
        "p1_specs": [{"shard": s, "beta": b} for (s, b) in p1_specs],
        "ext_witness": [{"shard": s, "beta": b} for (s, b) in p2_specs],
        "total_4cycle_wan_bits": len(p1_specs) + min_ext,
        "rk_after_ext": rk_final,
        "joint_4cycle_bit_exact_trials": trials,
        "joint_4cycle_bit_exact_pass": True,
    }


# ============================================================================
# Worker: Sweep ONE Cyclic Orbit d in {1..8} Independently
# ============================================================================

def _sweep_single_orbit(args):
    """
    Independently certify exact 2-global (same code) and 1-global (different-code ref)
    full-symbol minima, optimize Phase-1 WAN + Phase-2 completion via exact 2-var
    remote-diff Joint-2 + GL(8,2) descent, and verify bit-exact Phase-1 & 4-cycle
    recovery for cyclic orbit `d` (rep columns `{0, col_d}`).
    """
    d, col_d, g_pow_d, num_seeds, gl_rounds, ils_restarts = args
    t0 = time.time()
    gf = GF2m(8, 0x11d)
    layers, U, omega = build_c22_norm_one_t3x17(gf)
    H_mat = build_full_mr_grid_H(3, 17, layers)
    H_1g_ref = H_mat[:-1]
    assert U[0] == 1 and U[col_d] == g_pow_d

    erased4 = [0, col_d, 17, 17 + col_d]
    target = 0

    # --- Step (a): Exact exhaustive 2-global (same code) & 1-global (ref code) support ---
    H_red_2g = reduce_H_for_erasure_set(gf, H_mat, erased4, target)
    H_red_1g = reduce_H_for_erasure_set(gf, H_1g_ref, erased4, target)
    assert len(H_red_2g) == 18 and len(H_red_1g) == 17

    def remote_diff_vec(row):
        return [row[17 + j] ^ row[34 + j] for j in range(17)]

    d0_2g = remote_diff_vec(H_red_2g[0])
    b_vecs_2g = []
    b_full_2g = []
    for row in H_red_2g[1:]:
        rv = remote_diff_vec(row)
        if any(rv) and gf_rank(gf, b_vecs_2g + [rv]) > len(b_vecs_2g):
            b_vecs_2g.append(rv)
            b_full_2g.append(row)
    assert len(b_vecs_2g) == 2

    d0_1g = remote_diff_vec(H_red_1g[0])
    b_vecs_1g = []
    for row in H_red_1g[1:]:
        rv = remote_diff_vec(row)
        if any(rv) and gf_rank(gf, b_vecs_1g + [rv]) > len(b_vecs_1g):
            b_vecs_1g.append(rv)
    assert len(b_vecs_1g) == 1

    mul_tbl = gf.mul_tbl
    # Exhaustive 1-global (reference different code, k=31) over all 256 vectors
    min_1g = 18
    min_1g_cnt = 0
    wit_1g_zeros = None
    b1g = b_vecs_1g[0]
    for c0 in range(256):
        m0 = mul_tbl[c0]
        wt = 0
        for j in range(17):
            if d0_1g[j] ^ m0[b1g[j]]:
                wt += 1
        if wt < min_1g:
            min_1g = wt
            min_1g_cnt = 1
            wit_1g_zeros = [j for j in range(17) if (d0_1g[j] ^ m0[b1g[j]]) == 0]
        elif wt == min_1g:
            min_1g_cnt += 1

    # Exhaustive 2-global (same code, k=30) over all 65,536 vectors
    min_2g = 18
    min_2g_cnt = 0
    wit_2g_zeros = None
    b0, b1 = b_vecs_2g[0], b_vecs_2g[1]
    for c0 in range(256):
        m0 = mul_tbl[c0]
        base = [d0_2g[j] ^ m0[b0[j]] for j in range(17)]
        for c1 in range(256):
            m1 = mul_tbl[c1]
            wt = 0
            for j in range(17):
                if base[j] ^ m1[b1[j]]:
                    wt += 1
            if wt < min_2g:
                min_2g = wt
                min_2g_cnt = 1
                wit_2g_zeros = [j for j in range(17) if (base[j] ^ m1[b1[j]]) == 0]
            elif wt == min_2g:
                min_2g_cnt += 1

    # Derive max_zeros dynamically from exhaustive min_2g (no hard-coded constant)
    max_zeros = 17 - min_2g
    p1_lb_f2 = gw_counting_lb(num_cols=17, max_zeros=max_zeros, ell=8)
    untouched_15_lb_f2 = gw_counting_lb(num_cols=15, max_zeros=max_zeros, ell=8)
    completed_4c_twostage_lb = untouched_15_lb_f2 + 16

    # Completed 4-cycle full-symbol recoverability rank check (2g: 15 Site-1 shards = k - 15)
    rem_all = [j for j in range(17, 51) if j not in erased4]
    R_2g_15 = [17 + j for j in range(17) if j not in (0, col_d)]
    assert len(R_2g_15) == 15
    unk_2g = erased4 + [j for j in rem_all if j not in R_2g_15]
    rk_2g_4c = gf_rank(gf, [[H_mat[r][c] for c in unk_2g] for r in range(21)])
    assert rk_2g_4c == 21

    # Reference 1-global different-code rank check (16 Site-2 shards = k_1g - 15)
    omit_col = next(j for j in range(17) if j not in (0, col_d))
    R_1g_16 = [34 + j for j in range(17) if j != omit_col]
    assert len(R_1g_16) == 16
    unk_1g = erased4 + [j for j in rem_all if j not in R_1g_16]
    rk_1g_4c = gf_rank(gf, [[H_1g_ref[r][c] for c in unk_1g] for r in range(20)])
    assert rk_1g_4c == 20

    # --- Step (b): Independent Exact 2-var Remote-Diff Joint-2 + GL(8,2) Descent ---
    # Weights: 100 on the 15 untouched columns, 99 on the 2 erased columns (0, col_d).
    # Because the max weight delta of 99 vs 100 across 2 columns (each rank <= 8) is
    # at most 2 * 8 = 16 < 100, this strictly minimizes Phase-1 WAN first, and among
    # minimum-Phase-1 solutions prefers higher rank on (2, 0) and (2, col_d) so Phase-2
    # completion cost is reduced.
    lib, tmpdir = compile_c_engine()
    try:
        wts = [99 if j in (0, col_d) else 100 for j in range(17)]
        best_obj = 10**9
        best_diff = None
        for si in range(num_seeds):
            sd = [[gf.mul(1 << t, d0_2g[j]) for j in range(17)] for t in range(8)]
            obj, opt_diff = run_c_opt(
                lib, sd, b_vecs_2g, wts, mode=0,
                gl_rounds=gl_rounds, ils_restarts=ils_restarts, use_joint2=1,
                seed=310000 + 1009 * d + 37 * si
            )
            if obj < best_obj:
                best_obj = obj
                best_diff = opt_diff
    finally:
        for fn in os.listdir(tmpdir):
            os.remove(os.path.join(tmpdir, fn))
        os.rmdir(tmpdir)

    dual_51 = lift_diff_to_full_dual(gf, best_diff, col_d, H_red_2g, d0_2g, b_vecs_2g, b_full_2g)
    verify_multi_erasure_trace_repair(gf, H_mat, erased4, target, dual_51, trials=16)

    G_mat, basis_cws = build_generator_and_binary_basis(gf, H_mat)
    p2_res = evaluate_phase2_and_verify_4cycle(
        gf, G_mat, basis_cws, erased4, local_row=0, dual_51=dual_51, target_idx=target, trials=16
    )

    p1_wan = p2_res["p1_wan_bits"]
    tot_4c = p2_res["total_4cycle_wan_bits"]
    s2_ranks = [f2_rank([dual_51[t][34 + j] for t in range(8)]) for j in range(17)]
    # Check ALL 17 Site-1 columns directly (non-vacuous: erased cols 0, col_d also rank 0)
    s1_ranks_all17 = [f2_rank([dual_51[t][17 + j] for t in range(8)]) for j in range(17)]
    assert sum(s1_ranks_all17) == 0 and sum(s2_ranks) == p1_wan

    untouched_s2_bits = sum(s2_ranks[j] for j in range(17) if j not in (0, col_d))
    tot_4c_with_delivery = tot_4c + 16
    baseline_2g_with_delivery = 8 * min_2g + 16

    elapsed = round(time.time() - t0, 2)
    semilinear_orbit = "A (QR: {1,2,4,8})" if d in (1, 2, 4, 8) else "B (QNR: {3,5,6,7})"

    return {
        "orbit_d": d,
        "semilinear_orbit": semilinear_orbit,
        "rep_cols": [0, col_d],
        "rep_u_elems": [U[0], U[col_d]],
        "erased_4cycle": erased4,
        "orbit_size_pairs": 17,
        "exact_min_2g_symbols": min_2g,
        "exact_min_2g_wan_bits": 8 * min_2g,
        "baseline_2g_note": "Exact full-symbol minimum for this k=30, h=2 code (= k - 15 local-free baseline)",
        "min_2g_achieving_count": min_2g_cnt,
        "min_2g_witness_zero_cols": wit_2g_zeros,
        "derived_max_zeros_17col": max_zeros,
        "p1_lower_bound_f2_linear_bits": p1_lb_f2,
        "untouched_15col_lb_f2_linear_bits": untouched_15_lb_f2,
        "completed_4cycle_twostage_lb_bits": completed_4c_twostage_lb,
        "completed_4cycle_2g_15sym_rank_verified": (rk_2g_4c == 21),
        "reference_different_code_1g_k31": {
            "exact_min_1g_symbols": min_1g,
            "exact_min_1g_wan_bits": 8 * min_1g,
            "min_1g_achieving_count": min_1g_cnt,
            "min_1g_witness_zero_cols": wit_1g_zeros,
            "completed_4cycle_1g_16sym_rank_verified": (rk_1g_4c == 20),
        },
        "p1_wan_bits": p1_wan,
        "p1_site1_bits": sum(s1_ranks_all17),
        "p1_site2_bits": sum(s2_ranks),
        "p1_s2_per_col": s2_ranks,
        "p1_untouched_15col_bits": untouched_s2_bits,
        "p1_savings_vs_120b_pct": round(100.0 * (8 * min_2g - p1_wan) / (8 * min_2g), 2),
        "local_site0_read_bits": p2_res["local_site0_read_bits"],
        "rk_s0": p2_res["rk_local"],
        "rk_p1": p2_res["rk_p1"],
        "rk_p1_plus_e4": p2_res["rk_p1_plus_e4"],
        "min_ext_bits": p2_res["min_ext_bits"],
        "indep_ext_bits": p2_res["indep_ext_bits"],
        "ext_witness": p2_res["ext_witness"],
        "total_4cycle_wan_bits": tot_4c,
        "total_4cycle_savings_vs_120b_pct": round(100.0 * (8 * min_2g - tot_4c) / (8 * min_2g), 2),
        "site1_delivery_bits": 16,
        "total_4cycle_including_site1_delivery_bits": tot_4c_with_delivery,
        "baseline_2g_including_site1_delivery_bits": baseline_2g_with_delivery,
        "total_4cycle_with_delivery_savings_vs_136b_pct": round(
            100.0 * (baseline_2g_with_delivery - tot_4c_with_delivery) / baseline_2g_with_delivery, 2
        ),
        "erased_dual_ranks_verified": p2_res["erased_dual_ranks_verified"],
        "phase1_only_span_verified": p2_res["phase1_only_span_verified"],
        "phase1_bit_exact_pass": True,
        "joint_4cycle_bit_exact_pass": p2_res["joint_4cycle_bit_exact_pass"],
        "elapsed_sec": elapsed,
        "dual_51": dual_51,
        "p1_specs": p2_res["p1_specs"],
    }


def _optimize_direct_4cycle_objective(args):
    """
    Directly optimize the completed-4-cycle objective on the two-stage Site-2-absorbed
    scheme class: wts = [0 on erased columns (0, col_d), 100 on the 15 untouched columns].
    Because Total_{2-stage} = 16 + sum_{j not in {0, col_d}} b_j (when min_ext == indep_ext),
    zeroing the weight on the erased columns explicitly tests whether sacrificing Phase-1
    rank on (2,0)/(2,col_d) can lower the 15-untouched-column sum below 52b (< 68b total).
    """
    d, col_d, label, num_seeds, gl_rounds, ils_restarts = args
    t0 = time.time()
    gf = GF2m(8, 0x11d)
    layers, U, _ = build_c22_norm_one_t3x17(gf)
    H_mat = build_full_mr_grid_H(3, 17, layers)
    G_mat, basis_cws = build_generator_and_binary_basis(gf, H_mat)

    erased4 = [0, col_d, 17, 17 + col_d]
    target = 0
    H_red_2g = reduce_H_for_erasure_set(gf, H_mat, erased4, target)

    def remote_diff_vec(row):
        return [row[17 + j] ^ row[34 + j] for j in range(17)]

    d0_2g = remote_diff_vec(H_red_2g[0])
    b_vecs_2g = []
    b_full_2g = []
    for row in H_red_2g[1:]:
        rv = remote_diff_vec(row)
        if any(rv) and gf_rank(gf, b_vecs_2g + [rv]) > len(b_vecs_2g):
            b_vecs_2g.append(rv)
            b_full_2g.append(row)
    assert len(b_vecs_2g) == 2

    lib, tmpdir = compile_c_engine()
    try:
        wts = [0 if j in (0, col_d) else 100 for j in range(17)]
        best_obj = 10**9
        best_diff = None
        seed_untouched = []
        for si in range(num_seeds):
            sd = [[gf.mul(1 << t, d0_2g[j]) for j in range(17)] for t in range(8)]
            obj, opt_diff = run_c_opt(
                lib, sd, b_vecs_2g, wts, mode=0,
                gl_rounds=gl_rounds, ils_restarts=ils_restarts, use_joint2=1,
                seed=770000 + 2017 * d + 53 * si
            )
            seed_untouched.append(obj // 100)
            if obj < best_obj:
                best_obj = obj
                best_diff = opt_diff
    finally:
        for fn in os.listdir(tmpdir):
            os.remove(os.path.join(tmpdir, fn))
        os.rmdir(tmpdir)

    dual_51 = lift_diff_to_full_dual(gf, best_diff, col_d, H_red_2g, d0_2g, b_vecs_2g, b_full_2g)
    verify_multi_erasure_trace_repair(gf, H_mat, erased4, target, dual_51, trials=16)
    p2_res = evaluate_phase2_and_verify_4cycle(
        gf, G_mat, basis_cws, erased4, local_row=0, dual_51=dual_51, target_idx=target, trials=16
    )
    s2_ranks = [f2_rank([dual_51[t][34 + j] for t in range(8)]) for j in range(17)]
    untouched_sum = sum(s2_ranks[j] for j in range(17) if j not in (0, col_d))
    erased_col_ranks = [s2_ranks[0], s2_ranks[col_d]]
    assert untouched_sum == best_obj // 100

    return {
        "label": label,
        "orbit_d": d,
        "rep_cols": [0, col_d],
        "weights_used": "0 on erased cols (0, col_d); 100 on 15 untouched cols",
        "search_budget": {"num_seeds": num_seeds, "gl_rounds": gl_rounds, "ils_restarts": ils_restarts, "use_joint2": 1},
        "per_seed_untouched_15col_bits": seed_untouched,
        "best_untouched_15col_bits": untouched_sum,
        "erased_col_s2_ranks": erased_col_ranks,
        "p1_wan_bits": p2_res["p1_wan_bits"],
        "min_ext_bits": p2_res["min_ext_bits"],
        "indep_ext_bits": p2_res["indep_ext_bits"],
        "total_4cycle_wan_bits": p2_res["total_4cycle_wan_bits"],
        "total_4cycle_including_site1_delivery_bits": p2_res["total_4cycle_wan_bits"] + 16,
        "s2_per_col": s2_ranks,
        "phase1_only_span_verified": p2_res["phase1_only_span_verified"],
        "joint_4cycle_bit_exact_pass": p2_res["joint_4cycle_bit_exact_pass"],
        "elapsed_sec": round(time.time() - t0, 2),
    }


# ============================================================================
# Explicit Automorphism & Orbit-Coverage Verifications
# ============================================================================

def verify_automorphisms_and_transport(gf: GF2m, H_mat, U, g, G_mat, basis_cws, d1_dual_51, d3_dual_51):
    """
    Explicitly verify:
      1. Cyclic U-shift (all 17 u in U): preserves RowSpace(H) and transports d1_dual_51
         isometrically to all 17 column pairs in Orbit d=1 (bit-exact P1 + 4-cycle).
      2. Full S_3 row-pair symmetry: verifies all 6 row permutations (even pure, odd + x -> x^{-1})
         preserve RowSpace(H), and transports d1_dual_51 isometrically across all 6 directed
         row pairs (bit-exact P1 + 4-cycle).
      3. Frobenius-inversion semilinear automorphism Phi: v'_{i, x^{-2}} = (v_{i, x})^2 (order 8):
         verifies C^perp invariance and transports d1_dual_51 across ALL 8 powers Phi^0 .. Phi^7
         for Orbit A (QR) and d3_dual_51 across ALL 8 powers Phi^0 .. Phi^7 for Orbit B (QNR),
         explicitly transporting to target (0, col_d) at Phi^4 and returning to start at Phi^8.
    """
    u_to_idx = {u: i for i, u in enumerate(U)}
    col_d1 = u_to_idx[g]
    col_d3 = u_to_idx[gf.pow(g, 3)]

    def in_rowspace(vec):
        return gf_rank(gf, H_mat + [vec]) == 21

    # --- 1. Cyclic U-shift across all 17 shifts u in U ---
    rowspace_u_ok = True
    orbit1_pairs_verified = []
    for k in range(17):
        u = gf.pow(g, k)
        perm = [u_to_idx[gf.mul(u, x)] for x in U]
        for row in H_mat:
            nr = [0] * 51
            for r in range(3):
                for j in range(17):
                    nr[r * 17 + perm[j]] = row[r * 17 + j]
            if not in_rowspace(nr):
                rowspace_u_ok = False
        j1, j2 = perm[0], perm[col_d1]
        erased_k = sorted([j1, j2, 17 + j1, 17 + j2])
        target_k = j1
        dual_k = [[0] * 51 for _ in range(8)]
        for t in range(8):
            for r in range(3):
                for j in range(17):
                    dual_k[t][r * 17 + perm[j]] = d1_dual_51[t][r * 17 + j]
        verify_multi_erasure_trace_repair(gf, H_mat, erased_k, target_k, dual_k, trials=4)
        p2_k = evaluate_phase2_and_verify_4cycle(
            gf, G_mat, basis_cws, erased_k, local_row=0, dual_51=dual_k, target_idx=target_k, trials=4
        )
        assert p2_k["p1_wan_bits"] == 60 and p2_k["total_4cycle_wan_bits"] == 68
        orbit1_pairs_verified.append(sorted([j1, j2]))
    assert rowspace_u_ok
    assert len({tuple(p) for p in orbit1_pairs_verified}) == 17

    # --- 2. Full S_3 row-permutation symmetry ---
    perm_inv = [u_to_idx[gf.inv(x)] for x in U]
    s3_results = {}
    for rperm in permutations([0, 1, 2]):
        invs = sum(1 for a in range(3) for b in range(a + 1, 3) if rperm[a] > rperm[b])
        is_even = (invs % 2 == 0)
        cperm = list(range(17)) if is_even else perm_inv
        ok = True
        for row in H_mat:
            nr = [0] * 51
            for r in range(3):
                for j in range(17):
                    nr[rperm[r] * 17 + cperm[j]] = row[r * 17 + j]
            if not in_rowspace(nr):
                ok = False
                break
        assert ok, f"S_3 automorphism failed for {rperm}!"
        s3_results[str(rperm)] = {
            "parity": "even (pure row perm)" if is_even else "odd (row perm + x -> x^-1)",
            "preserves_rowspace": ok,
        }

    row_pair_transport = {}
    for label, rperm, new_local_row in [
        ("rows (0,1), target row 0", (0, 1, 2), 0),
        ("rows (1,2), target row 1", (1, 2, 0), 1),
        ("rows (2,0), target row 2", (2, 0, 1), 2),
        ("rows (0,2), target row 0", (0, 2, 1), 0),
        ("rows (1,0), target row 1", (1, 0, 2), 1),
        ("rows (2,1), target row 2", (2, 1, 0), 2),
    ]:
        invs = sum(1 for a in range(3) for b in range(a + 1, 3) if rperm[a] > rperm[b])
        cperm = list(range(17)) if (invs % 2 == 0) else perm_inv
        erased_rp = sorted([
            rperm[0] * 17 + cperm[0],
            rperm[0] * 17 + cperm[col_d1],
            rperm[1] * 17 + cperm[0],
            rperm[1] * 17 + cperm[col_d1],
        ])
        target_rp = rperm[0] * 17 + cperm[0]
        dual_rp = [[0] * 51 for _ in range(8)]
        for t in range(8):
            for r in range(3):
                for j in range(17):
                    dual_rp[t][rperm[r] * 17 + cperm[j]] = d1_dual_51[t][r * 17 + j]
        verify_multi_erasure_trace_repair(gf, H_mat, erased_rp, target_rp, dual_rp, trials=4)
        p2_rp = evaluate_phase2_and_verify_4cycle(
            gf, G_mat, basis_cws, erased_rp, local_row=new_local_row,
            dual_51=dual_rp, target_idx=target_rp, trials=4
        )
        assert p2_rp["p1_wan_bits"] == 60 and p2_rp["total_4cycle_wan_bits"] == 68
        row_pair_transport[label] = {
            "rperm": list(rperm),
            "erased_4cycle": erased_rp,
            "target": target_rp,
            "local_row": new_local_row,
            "p1_wan_bits": p2_rp["p1_wan_bits"],
            "min_ext_bits": p2_rp["min_ext_bits"],
            "total_4cycle_wan_bits": p2_rp["total_4cycle_wan_bits"],
            "verified_bit_exact": True,
        }

    # --- 3. Frobenius-inversion semilinear automorphism Phi: v'_{i, x^{-2}} = (v_{i, x})^2 ---
    perm_fi = [u_to_idx[gf.inv(gf.mul(x, x))] for x in U]
    fi_preserves_cperp = True
    for row in H_mat:
        nr = [0] * 51
        for r in range(3):
            for j in range(17):
                v = row[r * 17 + j]
                nr[r * 17 + perm_fi[j]] = gf.mul(v, v)
        if not in_rowspace(nr):
            fi_preserves_cperp = False
    assert fi_preserves_cperp

    dlog = {gf.pow(g, k): k for k in range(17)}

    def apply_phi(dual_in, erased_in, target_in):
        dual_out = [[0] * 51 for _ in range(8)]
        for t in range(8):
            for r in range(3):
                for j in range(17):
                    v = dual_in[t][r * 17 + j]
                    dual_out[t][r * 17 + perm_fi[j]] = gf.mul(v, v)
        erased_out = sorted([((e // 17) * 17 + perm_fi[e % 17]) for e in erased_in])
        target_out = (target_in // 17) * 17 + perm_fi[target_in % 17]
        return dual_out, erased_out, target_out

    # Also apply U-shift to verify Phi^4 + shift hits target (0, col_d) of the exact same 4-cycle
    semilinear_transport = {}
    phi4_col_swap_verified = {}
    for orb_name, start_dual, start_col_d in [
        ("Orbit_A_QR", d1_dual_51, col_d1),
        ("Orbit_B_QNR", d3_dual_51, col_d3),
    ]:
        cur_d = start_dual
        cur_e = [0, start_col_d, 17, 17 + start_col_d]
        cur_t = 0
        steps = []
        # Verify ALL 8 powers Phi^0 .. Phi^7 (order 8)
        for step_idx in range(8):
            cols_step = sorted({e % 17 for e in cur_e})
            k1, k2 = dlog[U[cols_step[0]]], dlog[U[cols_step[1]]]
            dist = min((k2 - k1) % 17, (k1 - k2) % 17)
            verify_multi_erasure_trace_repair(gf, H_mat, cur_e, cur_t, cur_d, trials=4)
            p2_s = evaluate_phase2_and_verify_4cycle(
                gf, G_mat, basis_cws, cur_e, local_row=0, dual_51=cur_d, target_idx=cur_t, trials=4
            )
            assert p2_s["p1_wan_bits"] == 60 and p2_s["total_4cycle_wan_bits"] == 68
            steps.append({
                "phi_power": step_idx,
                "orbit_d": dist,
                "cols": cols_step,
                "target": cur_t,
                "p1_wan_bits": p2_s["p1_wan_bits"],
                "min_ext_bits": p2_s["min_ext_bits"],
                "total_4cycle_wan_bits": p2_s["total_4cycle_wan_bits"],
            })
            if step_idx == 4:
                # Phi^4 sends x -> x^{(-2)^4} = x^{16} = x^{-1}, mapping {1, g^d} -> {1, g^{-d}}.
                # Composing with U-shift by g^d maps {1, g^{-d}} -> {g^d, 1} with target at col_d!
                u_shift = U[start_col_d]
                perm_u = [u_to_idx[gf.mul(u_shift, x)] for x in U]
                dual_swapped = [[0] * 51 for _ in range(8)]
                for t in range(8):
                    for r in range(3):
                        for j in range(17):
                            dual_swapped[t][r * 17 + perm_u[j]] = cur_d[t][r * 17 + j]
                erased_swapped = sorted([((e // 17) * 17 + perm_u[e % 17]) for e in cur_e])
                target_swapped = (cur_t // 17) * 17 + perm_u[cur_t % 17]
                assert erased_swapped == sorted([0, start_col_d, 17, 17 + start_col_d])
                assert target_swapped == start_col_d
                verify_multi_erasure_trace_repair(gf, H_mat, erased_swapped, target_swapped, dual_swapped, trials=4)
                p2_sw = evaluate_phase2_and_verify_4cycle(
                    gf, G_mat, basis_cws, erased_swapped, local_row=0,
                    dual_51=dual_swapped, target_idx=target_swapped, trials=4
                )
                assert p2_sw["p1_wan_bits"] == 60 and p2_sw["total_4cycle_wan_bits"] == 68
                phi4_col_swap_verified[orb_name] = {
                    "erased_4cycle": erased_swapped,
                    "original_target": 0,
                    "transported_target": target_swapped,
                    "p1_wan_bits": p2_sw["p1_wan_bits"],
                    "total_4cycle_wan_bits": p2_sw["total_4cycle_wan_bits"],
                    "verified_bit_exact": True,
                }
            cur_d, cur_e, cur_t = apply_phi(cur_d, cur_e, cur_t)
        # Confirm Phi^8 returns to the exact starting dual, 4-cycle, and target
        assert cur_e == sorted([0, start_col_d, 17, 17 + start_col_d])
        assert cur_t == 0
        assert cur_d == start_dual
        semilinear_transport[orb_name] = steps

    return {
        "group_order": 17 * 6 * 8,
        "total_4cycle_target_pairs": 408 * 4,
        "independent_semilinear_orbits": 2,
        "orbit_sizes_4cycle_target_pairs": [816, 816],
        "cyclic_u_shift_order17": {
            "preserves_rowspace_all_17": rowspace_u_ok,
            "orbit_d1_all_17_pairs_verified_bit_exact": True,
            "num_distinct_pairs_verified": len(orbit1_pairs_verified),
            "all_17_p1_wan_bits": 60,
            "all_17_total_4cycle_wan_bits": 68,
        },
        "row_pair_s3_symmetry": {
            "all_6_s3_perms_preserve_rowspace": True,
            "s3_group_actions": s3_results,
            "explicit_6_directed_row_pair_transports": row_pair_transport,
        },
        "frobenius_inversion_semilinear_automorphism": {
            "map_formula": "v'_{i, x^{-2}} = (v_{i, x})^2 (order 8, fixes all 3 rows individually)",
            "preserves_cperp": fi_preserves_cperp,
            "action_on_orbit_d": "d -> +/- 2d (mod 17)",
            "semilinear_orbits": {
                "A_QR": [1, 2, 4, 8],
                "B_QNR": [3, 5, 6, 7],
            },
            "all_8_phi_powers_verified": semilinear_transport,
            "phi4_plus_ushift_same_4cycle_target_swap": phi4_col_swap_verified,
        },
    }


def main():
    t0 = time.time()
    gf = GF2m(8, 0x11d)
    layers, U, omega = build_c22_norm_one_t3x17(gf)
    H_mat = build_full_mr_grid_H(3, 17, layers)
    G_mat, basis_cws = build_generator_and_binary_basis(gf, H_mat)

    g = U[1]  # 15: primitive 17th root of unity in GF(256)[0x11d]
    assert g == 15 and gf.pow(g, 17) == 1
    u_to_idx = {u: i for i, u in enumerate(U)}
    dlog = {gf.pow(g, k): k for k in range(17)}
    assert len(dlog) == 17

    # Verify exact partition of all C(17, 2) = 136 column pairs into 8 disjoint orbits of size 17
    orbit_reps = []
    covered_pairs = set()
    for d in range(1, 9):
        g_d = gf.pow(g, d)
        col_d = u_to_idx[g_d]
        orbit_pairs = set()
        for k in range(17):
            u = gf.pow(g, k)
            j1 = u_to_idx[gf.mul(u, U[0])]
            j2 = u_to_idx[gf.mul(u, U[col_d])]
            orbit_pairs.add((min(j1, j2), max(j1, j2)))
        assert len(orbit_pairs) == 17
        assert covered_pairs.isdisjoint(orbit_pairs)
        covered_pairs |= orbit_pairs
        orbit_reps.append((d, col_d, g_d))
    all_136 = set(combinations(range(17), 2))
    assert covered_pairs == all_136 and len(covered_pairs) == 136

    print("=" * 112)
    print("NORM-ONE T_{3x17}(1, 1, 2) OVER GF(256)[0x11d]: ALL-8-ORBIT SWEEP (136/136 PAIRS, 408/408 4-CYCLES)")
    print(f"Generator g = {g} | |U| = 17 | 8 cyclic orbits (2 independent semilinear orbits: QR & QNR)")
    print("=" * 112)

    # Run all 8 cyclic orbits + 2 direct-4-cycle-objective runs in parallel
    p1_tasks = [(d, col_d, g_d, 6, 16, 80) for (d, col_d, g_d) in orbit_reps]
    col_d1 = orbit_reps[0][1]
    col_d3 = orbit_reps[2][1]
    direct4c_tasks = [
        (1, col_d1, "Orbit_A_QR (d=1)", 10, 10, 60),
        (3, col_d3, "Orbit_B_QNR (d=3)", 10, 10, 60),
    ]

    orbit_results = []
    direct4c_results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=min(10, os.cpu_count() or 8)) as ex:
        f_p1 = [ex.submit(_sweep_single_orbit, task) for task in p1_tasks]
        f_4c = [ex.submit(_optimize_direct_4cycle_objective, task) for task in direct4c_tasks]
        for fut in f_p1:
            orbit_results.append(fut.result())
        for fut in f_4c:
            direct4c_results.append(fut.result())

    orbit_results.sort(key=lambda r: r["orbit_d"])
    direct4c_results.sort(key=lambda r: r["orbit_d"])

    # Derive counting lower bounds dynamically from exhaustive min_2g across all 8 orbits
    min2g_syms = {r["exact_min_2g_symbols"] for r in orbit_results}
    assert len(min2g_syms) == 1
    min_2g = next(iter(min2g_syms))
    max_zeros = 17 - min_2g
    p1_lb_f2 = gw_counting_lb(num_cols=17, max_zeros=max_zeros, ell=8)
    untouched_15_lb_f2 = gw_counting_lb(num_cols=15, max_zeros=max_zeros, ell=8)
    completed_4c_twostage_lb = untouched_15_lb_f2 + 16
    assert p1_lb_f2 == 53 and untouched_15_lb_f2 == 44 and completed_4c_twostage_lb == 60

    # Extract explicit compact witnesses for d=1 (QR) and d=3 (QNR)
    d1_res = orbit_results[0]
    d3_res = orbit_results[2]
    d1_dual = d1_res["dual_51"]
    d3_dual = d3_res["dual_51"]

    t_auto = time.time()
    auto_cert = verify_automorphisms_and_transport(
        gf, H_mat, U, g, G_mat, basis_cws, d1_dual, d3_dual
    )
    auto_sec = round(time.time() - t_auto, 2)

    witnesses = {
        "d1_qr": {
            "orbit_d": 1,
            "semilinear_orbit": "A (QR: {1,2,4,8})",
            "rep_cols": d1_res["rep_cols"],
            "erased_4cycle": d1_res["erased_4cycle"],
            "target_idx": 0,
            "p1_wan_bits": d1_res["p1_wan_bits"],
            "min_ext_bits": d1_res["min_ext_bits"],
            "total_4cycle_wan_bits": d1_res["total_4cycle_wan_bits"],
            "dual_51": d1_dual,
            "p1_specs": d1_res["p1_specs"],
            "p2_specs": d1_res["ext_witness"],
        },
        "d3_qnr": {
            "orbit_d": 3,
            "semilinear_orbit": "B (QNR: {3,5,6,7})",
            "rep_cols": d3_res["rep_cols"],
            "erased_4cycle": d3_res["erased_4cycle"],
            "target_idx": 0,
            "p1_wan_bits": d3_res["p1_wan_bits"],
            "min_ext_bits": d3_res["min_ext_bits"],
            "total_4cycle_wan_bits": d3_res["total_4cycle_wan_bits"],
            "dual_51": d3_dual,
            "p1_specs": d3_res["p1_specs"],
            "p2_specs": d3_res["ext_witness"],
        },
    }

    # Strip raw duals/p1_specs from per-orbit summary list (retained cleanly under `witnesses`)
    for r in orbit_results:
        del r["dual_51"]
        del r["p1_specs"]

    # Print summary table across d = 1..8
    print(
        f"{'d':>2} | {'ColPair':>7} | {'g^d':>3} | {'SemiOrb':>5} | "
        f"{'2gMin':>5} | {'P1 WAN':>6} | {'S1/S2':>5} | "
        f"{'rkP1':>4} | {'+ext':>4} | {'4C WAN':>6} | {'4C+Del':>6} | {'P1 vs120':>8} | {'4C vs120':>8} | {'Time':>5}"
    )
    print("-" * 112)
    for r in orbit_results:
        so = "A(QR)" if r["orbit_d"] in (1, 2, 4, 8) else "B(QN)"
        cp = f"(0,{r['rep_cols'][1]:2d})"
        s1s2 = f"{r['p1_site1_bits']}/{r['p1_site2_bits']}"
        print(
            f"{r['orbit_d']:>2} | {cp:>7} | {r['rep_u_elems'][1]:>3} | {so:>5} | "
            f"{r['exact_min_2g_wan_bits']:>4}b | "
            f"{r['p1_wan_bits']:>5}b | {s1s2:>5} | "
            f"{r['rk_p1']:>4} | +{r['min_ext_bits']:>2}b | {r['total_4cycle_wan_bits']:>5}b | "
            f"{r['total_4cycle_including_site1_delivery_bits']:>5}b | "
            f"{r['p1_savings_vs_120b_pct']:>7.2f}% | {r['total_4cycle_savings_vs_120b_pct']:>7.2f}% | "
            f"{r['elapsed_sec']:>4.1f}s"
        )
    print("-" * 112)

    print("Direct Completed-4-Cycle Objective (wts = 0 on erased cols, 100 on 15 untouched cols):")
    for d4 in direct4c_results:
        print(
            f"  {d4['label']:>18} | untouched15={d4['best_untouched_15col_bits']}b (LB={untouched_15_lb_f2}b) | "
            f"erased_s2={d4['erased_col_s2_ranks']} | P1={d4['p1_wan_bits']}b | +ext={d4['min_ext_bits']}b | "
            f"4C={d4['total_4cycle_wan_bits']}b (LB={completed_4c_twostage_lb}b) | "
            f"4C+del={d4['total_4cycle_including_site1_delivery_bits']}b | {d4['elapsed_sec']}s"
        )

    p1_vals = [r["p1_wan_bits"] for r in orbit_results]
    tot_vals = [r["total_4cycle_wan_bits"] for r in orbit_results]
    min2g_vals = [r["exact_min_2g_wan_bits"] for r in orbit_results]
    min1g_vals = [r["reference_different_code_1g_k31"]["exact_min_1g_wan_bits"] for r in orbit_results]

    print(
        f"\nBOUNDS & ACHIEVED UPPER BOUNDS (2 independent semilinear orbits -> 408/408 4-cycles):"
    )
    print(
        f"  Phase-1 (F_2-linear):   {p1_lb_f2}b <= P1 <= {max(p1_vals)}b (vs 120b exact 2g full-symbol min = k-15; -50.00%)"
    )
    print(
        f"  4-Cycle (2-stage S2):   {completed_4c_twostage_lb}b <= Total_2stage <= {max(tot_vals)}b "
        f"(vs 120b exact 2g min; -43.33%) | +16b Site-1 delivery: {max(tot_vals)+16}b vs 136b (-38.24%)"
    )
    print(
        f"  Local Site-0 read I/O:  120b (all 15 surviving local shards read in full; not minimized)"
    )
    print(
        f"  Automorphism checks ({auto_sec}s): 17/17 U-shifts | 6/6 S_3 | 8/8 Phi powers (incl. Phi^4 col-swap) PASS"
    )

    total_elapsed = round(time.time() - t0, 2)
    receipt = {
        "code": "Norm-One T_{3x17}(1, 1, 2) over GF(256)[0x11d]",
        "parameters": {"m": 3, "n": 17, "N": 51, "k": 30, "r": 21, "h": 2, "field": "GF(2^8)[0x11d]"},
        "subgroup_U_sorted": U,
        "generator_g": g,
        "omega": omega,
        "indexing_note": (
            "U is stored in ascending integer order, not cyclic power order. "
            "The 8 disjoint cyclic orbits of C(17,2)=136 unordered column pairs under U are {1, g^d} "
            "for d=1..8, corresponding to sorted-U column indices (0, col_d) = "
            "(0,1), (0,7), (0,3), (0,15), (0,6), (0,10), (0,4), (0,16). "
            "Under the order-8 Frobenius-inversion semilinear automorphism Phi, these 8 cyclic orbits "
            "collapse into exactly 2 independent semilinear orbits: QR = {1,2,4,8} and QNR = {3,5,6,7}."
        ),
        "exact_dimensional_reduction_note": (
            "For any 4-cycle E_d = {(0,0),(0,col_d),(1,0),(1,col_d)}, every dual codeword isolating (0,0) "
            "has column-parity-invariant remote difference d_j = v_{1,j} ^ v_{2,j} across all 17 columns. "
            "Across all 256^(15*8) choices of the 15 free untouched column parities (2 column parities "
            "are pinned by vanishing on (1,0) and (1,col_d)), WAN cost satisfies "
            "rank_F2(v_{1,j}) + rank_F2(v_{2,j}) >= rank_F2(d_j) with equality at v_{1,j} = 0 "
            "(Site-1 WAN = 0b, pure Site-2 WAN). This reduction is exact for WAN bandwidth assuming "
            "local Site-0 reads are free; Site 0 reads all 15 surviving local shards (120 local bits), "
            "and local I/O is not minimized."
        ),
        "optimality_status": (
            "Heuristic upper bounds from GL(8,2)-rotated Joint-2 ILS (not certified globally optimal). "
            "For F_2-linear single-target Phase-1 schemes: 53 <= P1 <= 60 (7-bit gap open). "
            "For two-stage Site-2-absorbed F_2-linear 4-cycle schemes: 60 <= Total_{2-stage} <= 68 (8-bit gap open). "
            "Agreement across all 8 cyclic orbits constitutes 2 independent semilinear orbit data points (QR and QNR)."
        ),
        "total_column_pairs_covered": 136,
        "total_4cycles_covered_incl_s3_rows": 408,
        "independent_semilinear_orbits": 2,
        "derived_max_zeros_17col": max_zeros,
        "p1_lower_bound_f2_linear_bits": p1_lb_f2,
        "untouched_15col_lb_f2_linear_bits": untouched_15_lb_f2,
        "completed_4cycle_twostage_lb_bits": completed_4c_twostage_lb,
        "local_site0_read_bits": 120,
        "site1_delivery_bits": 16,
        "completed_4cycle_with_site1_delivery_bits": max(tot_vals) + 16,
        "baseline_2g_full_symbol_bits": 8 * min_2g,
        "baseline_2g_with_site1_delivery_bits": 8 * min_2g + 16,
        "baseline_2g_note": "Exact full-symbol minimum for this k=30, h=2 code (= k - 15 local-free baseline)",
        "reference_different_code_1g_k31_bits": sorted(set(min1g_vals)),
        "summary": {
            "all_8_orbits_exact_2g_min_bits": sorted(set(min2g_vals)),
            "p1_lower_bound_f2_linear_bits": p1_lb_f2,
            "p1_achieved_upper_bound_min_bits": min(p1_vals),
            "p1_achieved_upper_bound_max_bits": max(p1_vals),
            "p1_achieved_mean_bits": round(sum(p1_vals) / len(p1_vals), 2),
            "completed_4cycle_twostage_lb_bits": completed_4c_twostage_lb,
            "total_4cycle_achieved_upper_bound_min_bits": min(tot_vals),
            "total_4cycle_achieved_upper_bound_max_bits": max(tot_vals),
            "total_4cycle_achieved_mean_bits": round(sum(tot_vals) / len(tot_vals), 2),
            "completed_4cycle_with_site1_delivery_bits": max(tot_vals) + 16,
            "local_site0_read_bits": 120,
            "p1_savings_vs_120b_pct": round(100.0 * (120 - max(p1_vals)) / 120.0, 2),
            "total_4cycle_savings_vs_120b_pct": round(100.0 * (120 - max(tot_vals)) / 120.0, 2),
            "total_4cycle_with_delivery_savings_vs_136b_pct": round(
                100.0 * (136 - (max(tot_vals) + 16)) / 136.0, 2
            ),
        },
        "direct_completed_4cycle_objective_search": direct4c_results,
        "orbits": orbit_results,
        "witnesses": witnesses,
        "automorphism_certifications": auto_cert,
        "elapsed_sec": total_elapsed,
    }

    out_path = BASE_DIR / "normone_all_8_orbits_receipt.json"
    with open(out_path, "w") as f:
        json.dump(receipt, f, indent=2)
    print(f"\nVerified receipt written to {out_path} in {total_elapsed:.2f}s.")


if __name__ == "__main__":
    main()
