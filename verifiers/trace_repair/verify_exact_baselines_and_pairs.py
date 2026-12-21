#!/usr/bin/env python3
"""
Trace-Repair Exact Baselines, All-Pair Sweeps, and 86b/89b C11 SIMD Verifier:
  1. Exact Minimum Full-Symbol Remote-Support & In-Site Gateway Certification on
     Norm-One T_{3x17}(1,1,2) under the 4-cycle erasure E = {(0,0),(0,1),(1,0),(1,1)}:
       - Proves algebraically AND certifies exhaustively over all dual equations
         in RowSpace(H) isolating (0,0) that:
           * 1-global full-symbol recovery minimum remote support = 16 symbols (128 WAN bits)
           * 2-global full-symbol recovery minimum remote support = 15 symbols (120 WAN bits)
       - Certifies completed 4-cycle full-symbol recoverability at 15 symbols (120b, 2g)
         and 16 symbols (128b, 1g), and exact in-site gateway aggregation minima:
           * Single-target c_{0,0}: 8 bits (Site-1 15-symbol aggregate alone via [R0,R1,G1,G2])
           * Completed 4-cycle E:  24 bits (exact cut-set minimum H(E | Site-0) = 24 bits)
       - Dynamically certifies the 86-WAN-bit (78 + 8) joint 4-cycle binary observation rank:
           * Rejects nonzero erased-helper widths explicitly
           * Rank(Site-0 120b) = 120, Rank(Site-0 + P1 WAN 78b) = 198,
             Rank(P1 + E) = 206 => +8 bits is exact necessary minimum for Phase 1
           * Adjoining {1,4,8,64} on shard 34 & {1,4,8,64} on shard 35 reaches rank 206,
             jointly recovering all 4 erased shards (0,0),(0,1),(1,0),(1,1) and shards 34,35!
       - Verifies exact single-dual min remote support 8(2n-3) vs drop-1 16(n-1) on
         MR-LRC T_{3xn}(0,1,2) for n in {6,8,12,16}.
  2. All C(n,2) Same-Site Failure Pairs Evaluation for MR-LRC T_{3xn}(0,1,2):
       - Runs the exact Joint-3 + GL(8,2) C optimizer across ALL C(n,2) same-site
         double-failure pairs inside Site 0 for n=6 (15 pairs), n=8 (28 pairs),
         and n=12 (66 pairs), verifying bit-exact end-to-end recovery on every pair.
       - Certifies exact pair-invariance at 154b for n=16 across all 120 pairs via the
         2-transitive affine automorphism group z -> a*z + b of GF(16) (certifying pair
         invariance of the achieved 154b scheme without claiming global trace optimality).
  3. Runs live compiled `bench_c22_stateful_89b.c` (16 MiB, 20 iters, 1T/4T/10T)
     for BOTH Mode A (89b independent basis-extension) and Mode B (86b optimal joint
     4-cycle completion), dynamically parsing ALL bandwidth, rank, airgap, SHA-256,
     and throughput fields from live stdout, and writes:
       verifiers/trace_repair/knockout2_stateful_and_exact_baselines.json
"""

import argparse
import concurrent.futures
import json
import os
import platform
import re
import subprocess
import sys
import tempfile
import time
from itertools import combinations
from pathlib import Path

if not __debug__:
    sys.exit("Verification requires Python assertions enabled (do not pass -O).")

from rs_trace_repair_optimizer import GF2m, f2_rank
from mr_grid_trace_repair import (
    analytical_mr_lrc_h2_duals,
    build_c22_norm_one_t3x17,
    build_full_mr_grid_H,
    build_mr_lrc_h2,
    mr_lrc_h2_wan_lower_bound,
    reduce_H_for_erasure_set,
    verify_multi_erasure_trace_repair,
)
from optimality_push import compile_c_engine, run_c_opt

BASE_DIR = Path(__file__).resolve().parent


# ============================================================================
# Part 1: Exact Minimum Full-Symbol Remote-Support Certification
# ============================================================================

def gf_rank(gf: GF2m, M):
    """Exact rank of a matrix over GF(256)."""
    if not M:
        return 0
    rows = len(M)
    cols = len(M[0])
    A = [r[:] for r in M]
    rk = 0
    for c in range(cols):
        piv = next((r for r in range(rk, rows) if A[r][c] != 0), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        invp = gf.inv(A[rk][c])
        for j in range(c, cols):
            A[rk][j] = gf.mul(A[rk][j], invp)
        for r in range(rk + 1, rows):
            if A[r][c]:
                fac = A[r][c]
                for j in range(c, cols):
                    A[r][j] ^= gf.mul(fac, A[rk][j])
        rk += 1
        if rk == rows:
            break
    return rk


def certify_c22_exact_full_symbol_baselines(gf: GF2m):
    """
    Certify exact minimum full-symbol remote support size on C22 Norm-One T_{3x17}(1,1,2)
    for recovering (0,0) (and for completed 4-cycle recovery) under E = {(0,0),(0,1),(1,0),(1,1)}.

    Exact reduction theorem:
      Every dual codeword v in RowSpace(H_c22) is parametrized by
        v_{0,j} = r0 + c_j + alpha * x_j + beta * x_j^{-1}
        v_{1,j} = r1 + c_j + alpha * omega * x_j + beta * omega^2 * x_j^{-1}
        v_{2,j} = r2 + c_j
      Enforcing v_{0,0}=1, v_{0,1}=v_{1,0}=v_{1,1}=0 determines:
        alpha * omega^2 * (x_0 + x_1) + beta * omega * (x_0^{-1} + x_1^{-1}) = 1
      and leaves s = r1 + r2 in GF(256) and c_2..c_{16} in GF(256) completely free!
      For every column j in {2..16}, adding c_j shifts BOTH v_{1,j} and v_{2,j} equally,
      leaving d_j = v_{1,j} + v_{2,j} = s + alpha*omega*x_j + beta*omega^2*x_j^{-1} invariant.
      Hence min_{c_j} (1[v_{1,j}!=0] + 1[v_{2,j}!=0]) = 1[d_j != 0].
      For j in {0,1}, v_{1,j}=0 is fixed and v_{2,j} = r2 + c_j = d_j!
      Therefore across ALL dual codewords isolating (0,0), the minimum remote support size is
      EXACTLY:
        w_rem(alpha, beta, s) = 17 - #{x in U : alpha*omega*x^2 + s*x + beta*omega^2 = 0}.
    """
    layers, U, omega = build_c22_norm_one_t3x17(gf)
    omega2 = gf.mul(omega, omega)
    H_c22 = build_full_mr_grid_H(3, 17, layers)
    erased4 = [0, 1, 17, 18]

    # Cross-check H_c22 dimension & rank on erased4
    assert len(H_c22) == 21 and len(H_c22[0]) == 51
    H_red_2g = reduce_H_for_erasure_set(gf, H_c22, erased4, 0)
    assert len(H_red_2g) == 18  # 1 base + 17 free rows

    # 1-global submatrix (using layer 1 only: rows 0..19)
    H_c22_1g = H_c22[:-1]
    H_red_1g = reduce_H_for_erasure_set(gf, H_c22_1g, erased4, 0)
    assert len(H_red_1g) == 17  # 1 base + 16 free rows

    # Verify the algebraic reduction directly on H_red_2g!
    # Look at the remote-difference vector d_j = v_{1,j} + v_{2,j} for j=2..16 and v_{2,j} for j=0,1
    # for every row of H_red_2g:
    def remote_diff_vec(row):
        # For j=0,1: v_{1,j}=0 so v_{1,j}+v_{2,j} = v_{2,j} = row[34+j]
        return [row[17 + j] ^ row[34 + j] for j in range(17)]

    d0 = remote_diff_vec(H_red_2g[0])
    d_free_raw = [remote_diff_vec(H_red_2g[u]) for u in range(1, len(H_red_2g))]
    # Deduplicate to an F_{256}-basis of the span of d_free_raw!
    # MUST have dimension EXACTLY 2 (spanned by s=1 and the 1-dim kernel of the (alpha,beta) constraint)!
    d_free_basis = []
    for vec in d_free_raw:
        if any(vec) and gf_rank(gf, d_free_basis + [vec]) > len(d_free_basis):
            d_free_basis.append(vec)
    assert len(d_free_basis) == 2, f"Expected dim 2 remote-diff free space for 2-global, got {len(d_free_basis)}"

    # Same for 1-global: remote-diff free space MUST have dimension EXACTLY 1 (spanned by s=1)!
    d0_1g = remote_diff_vec(H_red_1g[0])
    d_free_1g_basis = []
    for u in range(1, len(H_red_1g)):
        vec = remote_diff_vec(H_red_1g[u])
        if any(vec) and gf_rank(gf, d_free_1g_basis + [vec]) > len(d_free_1g_basis):
            d_free_1g_basis.append(vec)
    assert len(d_free_1g_basis) == 1, f"Expected dim 1 remote-diff free space for 1-global, got {len(d_free_1g_basis)}"

    # Exhaustive search over ALL 256^1 = 256 remote-diff vectors for 1-global!
    min_1g = 18
    min_1g_count = 0
    witness_1g = None
    for c0 in range(256):
        vec = [d0_1g[j] ^ gf.mul(c0, d_free_1g_basis[0][j]) for j in range(17)]
        wt = sum(1 for x in vec if x != 0)
        if wt < min_1g:
            min_1g = wt
            min_1g_count = 1
            witness_1g = (c0, [j for j in range(17) if vec[j] == 0])
        elif wt == min_1g:
            min_1g_count += 1

    # Exhaustive search over ALL 256^2 = 65,536 remote-diff vectors for 2-global!
    min_2g = 18
    min_2g_count = 0
    witness_2g = None
    b0, b1 = d_free_basis[0], d_free_basis[1]
    mul_tbl = gf.mul_tbl
    for c0 in range(256):
        m0 = mul_tbl[c0]
        base = [d0[j] ^ m0[b0[j]] for j in range(17)]
        for c1 in range(256):
            m1 = mul_tbl[c1]
            wt = 0
            for j in range(17):
                if base[j] ^ m1[b1[j]]:
                    wt += 1
            if wt < min_2g:
                min_2g = wt
                min_2g_count = 1
                zeros = [j for j in range(17) if (base[j] ^ m1[b1[j]]) == 0]
                witness_2g = (c0, c1, zeros)
            elif wt == min_2g:
                min_2g_count += 1

    # Verify completed 4-cycle full-symbol recoverability directly via exact matrix rank:
    # A subset R of remote shards (together with all 15 surviving Site-0 shards) uniquely
    # recovers ALL 4 erased shards E iff the submatrix of H on unknowns U = E U (Rem \ R)
    # has full column rank |U| (equivalently, no nonzero codeword vanishes on S0 U R and
    # is nonzero on E).
    site0_surv = list(range(2, 17))
    rem_all = list(range(19, 51))  # 32 remote surviving shards

    # 2-global witness of size 15: all 15 surviving Site-1 shards {(1,2)..(1,16)}
    # (0 Site-2 shards needed because Lambda_2 = 0!)
    R_2g_15 = list(range(19, 34))
    assert len(R_2g_15) == 15
    unk_2g = erased4 + [j for j in rem_all if j not in R_2g_15]  # 4 + 17 = 21 unknowns
    sub_2g = [[H_c22[r][c] for c in unk_2g] for r in range(len(H_c22))]
    rk_2g = gf_rank(gf, sub_2g)
    assert rk_2g == len(unk_2g) == 21, f"2-global 15-symbol completed 4-cycle rank {rk_2g} != 21"

    # 1-global witness of size 16: drop column 2, download (2,0),(2,1) + (2,3)..(2,16).
    # Verify rank of the 20 unknowns on the 20-row parity-check submatrix H_c22_1g.
    R_1g_16 = [34, 35] + list(range(37, 51))  # 2 + 14 = 16 Site-2 shards (column 2 omitted)
    assert len(R_1g_16) == 16
    unk_1g = erased4 + [j for j in rem_all if j not in R_1g_16]  # 4 + 16 = 20 unknowns
    sub_1g = [[H_c22_1g[r][c] for c in unk_1g] for r in range(len(H_c22_1g))]
    rk_1g = gf_rank(gf, sub_1g)
    assert rk_1g == len(unk_1g) == 20, f"1-global 16-symbol completed 4-cycle rank {rk_1g} != 20"

    # Also verify exact minimum full-symbol remote support on Frobenius-Moore T_{3xn}(1,1,2)
    # and MR-LRC T_{3xn}(0,1,2) for completeness!
    sf_nz = [x for x in gf.subfield if x != 0]
    cosets = []
    seen = {0}
    for x in range(1, 256):
        if x not in seen:
            cosets.append(x)
            for s in sf_nz:
                seen.add(gf.mul(x, s))
    d_site = [cosets[0], cosets[1], cosets[2]]

    mrlrc_exact_baselines = {}
    for n in [6, 8, 12, 16]:
        H_mr, _ = build_mr_lrc_h2(gf, 3, n, d_site)
        H_red_mr = reduce_H_for_erasure_set(gf, H_mr, [0, 1], 0)
        # Rows of H_red_mr: row 0 base, rows 1..3 free (Site-1 local, Site-2 local, global2).
        # Factoring out the Site-1 and Site-2 local parities reduces the exhaustive 256^3
        # search to 256 global shifts c_g: for each c_g, adding c_1 * 1 zeroes as many
        # entries in Site 1 as the mode frequency of u_1(j).
        h_s1 = [1 if n <= j < 2 * n else 0 for j in range(3 * n)]
        h_s2 = [1 if 2 * n <= j < 3 * n else 0 for j in range(3 * n)]
        h_glob = next(row for row in H_red_mr[1:] if any(row[j] != 0 for j in range(n)))
        min_rem_mr = 2 * n
        max_zeros_mr = 0
        for cg in range(256):
            s1_vals = [H_red_mr[0][j] ^ gf.mul(cg, h_glob[j]) for j in range(n, 2 * n)]
            s2_vals = [H_red_mr[0][j] ^ gf.mul(cg, h_glob[j]) for j in range(2 * n, 3 * n)]
            # Max zeros achievable in Site 1 by shifting by constant c1 = max frequency in s1_vals
            z1 = max(s1_vals.count(v) for v in set(s1_vals))
            z2 = max(s2_vals.count(v) for v in set(s2_vals))
            if z1 + z2 > max_zeros_mr:
                max_zeros_mr = z1 + z2
            rem_wt = 2 * n - (z1 + z2)
            if rem_wt < min_rem_mr:
                min_rem_mr = rem_wt
        mrlrc_exact_baselines[f"T_{{3x{n}}}(0,1,2)"] = {
            "n": n,
            "drop1_symbols": 2 * (n - 1),
            "drop1_bits": 16 * (n - 1),
            "exact_min_remote_symbols": min_rem_mr,
            "exact_min_remote_bits": 8 * min_rem_mr,
            "max_remote_zeros_in_single_dual": max_zeros_mr,
        }

    # Certify exact C22 in-site gateway aggregation minimum (8b single-target / 24b completed 4-cycle)
    # and dynamic 86b joint binary observation rank (198 -> 206, exact +8b necessary minimum)
    sub_gw = [[H_c22[r][c] for c in erased4] for r in [0, 1, 19, 20]]
    rk_gw_r0r1g1g2 = gf_rank(gf, sub_gw)
    assert rk_gw_r0r1g1g2 == 4, f"Expected [R0,R1,G1,G2] rank 4 on erased4, got {rk_gw_r0r1g1g2}"
    # Verify [R0, R1, G1, G2] have identically zero support on Site 2 (cols 34..50)
    assert all(H_c22[r][c] == 0 for r in [0, 1, 19, 20] for c in range(34, 51))

    # Build 240-dim binary basis of C22 codeword space from RREF(H_c22)
    A = [row[:] for row in H_c22]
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
    G_c22 = []
    for fc in free_cols:
        cw = [0] * 51
        cw[fc] = 1
        for pi, pc in enumerate(piv_cols):
            cw[pc] = A[pi][fc]
        G_c22.append(cw)
    basis_cws = [[gf.mul(1 << bit, G_c22[fi][c]) for c in range(51)] for fi in range(30) for bit in range(8)]

    def f2_rank_ints(rows):
        basis = []
        for x in rows:
            for b in basis:
                if (x ^ b) < x:
                    x ^= b
            if x:
                basis.append(x)
                basis.sort(reverse=True)
        return len(basis)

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

    # Parse SIMD_SCHEMES[4] from bench_trace_repair_simd_tables.h and reject nonzero erased widths
    hdr_txt = (BASE_DIR / "bench_trace_repair_simd_tables.h").read_text()
    c22_hdr = hdr_txt.split('"C22 Norm-One T_{3x17}(1,1,2)"')[1]
    hdr_arrays = re.findall(r"\{([0-9,\s]+)\}", c22_hdr)
    hdr_erased = [int(x) for x in hdr_arrays[0].split(",")]
    hdr_H = [[int(x) for x in hdr_arrays[1 + r].split(",")] for r in range(21)]
    hdr_b_bits = [int(x) for x in hdr_arrays[22].split(",")]
    hdr_betas = [[int(x) for x in hdr_arrays[23 + j].split(",")] for j in range(51)]
    assert hdr_erased == erased4 and hdr_H == H_c22
    for e in erased4:
        if hdr_b_bits[e] != 0:
            raise ValueError(f"Rejected nonzero erased-helper width b_bits[{e}] = {hdr_b_bits[e]}")

    obs_s0 = [bit_row(j, k) for j in range(2, 17) for k in range(8)]
    obs_p1_wan = [trace_row(j, hdr_betas[j][s]) for j in range(19, 51) for s in range(hdr_b_bits[j])]
    obs_e4 = [bit_row(e, k) for e in erased4 for k in range(8)]
    obs_c00 = [bit_row(0, k) for k in range(8)]
    obs_3435 = [bit_row(34, k) for k in range(8)] + [bit_row(35, k) for k in range(8)]
    ext_86_betas = [1, 4, 8, 64]
    obs_p2_8b = [trace_row(34, b) for b in ext_86_betas] + [trace_row(35, b) for b in ext_86_betas]

    rk_s0 = f2_rank_ints(obs_s0)
    rk_s0_c00 = f2_rank_ints(obs_s0 + obs_c00)
    rk_s0_e4 = f2_rank_ints(obs_s0 + obs_e4)
    gw_single_target_bits = rk_s0_c00 - rk_s0
    gw_completed_4cycle_bits = rk_s0_e4 - rk_s0
    assert gw_single_target_bits == 8 and gw_completed_4cycle_bits == 24

    rk_p1 = f2_rank_ints(obs_s0 + obs_p1_wan)
    rk_p1_e4 = f2_rank_ints(obs_s0 + obs_p1_wan + obs_e4)
    rk_86 = f2_rank_ints(obs_s0 + obs_p1_wan + obs_p2_8b)
    rk_86_e4 = f2_rank_ints(obs_s0 + obs_p1_wan + obs_p2_8b + obs_e4)
    rk_86_3435 = f2_rank_ints(obs_s0 + obs_p1_wan + obs_p2_8b + obs_3435)
    assert rk_s0 == 120 and rk_p1 == 198 and rk_p1_e4 == 206
    assert rk_86 == 206 and rk_86_e4 == 206 and rk_86_3435 == 206

    return {
        "c22_norm_one_t3x17": {
            "grid": "C22 Norm-One T_{3x17}(1,1,2)",
            "erased_4cycle": [0, 1, 17, 18],
            "target": 0,
            "algebraic_proof_summary": (
                "Every dual codeword isolating (0,0) has invariant column difference "
                "d_j = v_{1,j} + v_{2,j} = s + alpha*omega*x_j + beta*omega^2*x_j^{-1} "
                "across all 17 columns j=0..16 (with v_{1,0}=v_{1,1}=0 => v_{2,0}=d_0, v_{2,1}=d_1). "
                "Minimizing over free column parities c_2..c_{16} gives exact remote support "
                "17 - #{x in U : alpha*omega*x^2 + s*x + beta*omega^2 = 0}. "
                "For 1-global (beta=0, alpha!=0), degree-1 polynomial has <=1 root => >=16 symbols (128b). "
                "For 2-global ((alpha,beta)!=(0,0)), degree-<=2 polynomial has <=2 roots => >=15 symbols (120b)."
            ),
            "remote_diff_free_dim_1glob": len(d_free_1g_basis),
            "remote_diff_free_dim_2glob": len(d_free_basis),
            "exhaustive_space_size_1glob": 256,
            "exhaustive_space_size_2glob": 65536,
            "exact_min_1glob_symbols": min_1g,
            "exact_min_1glob_wan_bits": 8 * min_1g,
            "min_1glob_achieving_count": min_1g_count,
            "min_1glob_witness_zero_cols": witness_1g[1],
            "completed_4cycle_1glob_16sym_rank_verified": (rk_1g == 20),
            "exact_min_2glob_symbols": min_2g,
            "exact_min_2glob_wan_bits": 8 * min_2g,
            "min_2glob_achieving_count": min_2g_count,
            "min_2glob_witness_zero_cols": witness_2g[2],
            "completed_4cycle_2glob_15sym_rank_verified": (rk_2g == 21),
            "certifies_128b_1glob_global_min": (8 * min_1g == 128),
            "certifies_120b_2glob_global_min": (8 * min_2g == 120),
            "in_site_gateway_exact_min": {
                "r0_r1_g1_g2_rank_on_erased4": rk_gw_r0r1g1g2,
                "site2_support_zero_on_r0_r1_g1_g2": True,
                "single_target_c00_gateway_min_bits": gw_single_target_bits,
                "completed_4cycle_gateway_min_bits": gw_completed_4cycle_bits,
                "note": "Since Lambda_2=(0,0), [R0,R1,G1,G2] has rank 4 on E with 0 Site-2 support, so Site 1 alone supplies an 8-bit linear aggregate recovering c_{0,0} (and 24 bits recovers all 4 erased shards, matching H(E|Site-0)=24b).",
            },
            "joint_86b_binary_rank_cert": {
                "erased_helper_widths_zero": all(hdr_b_bits[e] == 0 for e in erased4),
                "phase1_wan_bits": sum(hdr_b_bits[19:]),
                "rank_site0_local": rk_s0,
                "rank_site0_plus_p1_wan": rk_p1,
                "rank_p1_plus_erased4": rk_p1_e4,
                "necessary_min_ext_bits_for_p1": rk_p1_e4 - rk_p1,
                "phase2_ext_betas_shard34": ext_86_betas,
                "phase2_ext_betas_shard35": ext_86_betas,
                "phase2_ext_wan_bits": len(obs_p2_8b),
                "total_joint_wan_bits": sum(hdr_b_bits[19:]) + len(obs_p2_8b),
                "rank_after_86b_ext": rk_86,
                "rank_86b_plus_erased4": rk_86_e4,
                "rank_86b_plus_shards_34_35": rk_86_3435,
                "joint_4cycle_fully_determined": (rk_86 == rk_86_e4 == rk_86_3435 == 206),
            },
        },
        "mrlrc_t3xn_exact_full_symbol_baselines": mrlrc_exact_baselines,
    }


# ============================================================================
# Part 2: All C(n,2) Same-Site Failure Pairs for T_{3xn}(0,1,2)
# ============================================================================

def _optimize_single_mrlrc_pair(args):
    """Worker function to optimize one Site-0 double-failure pair (j1, j2) on T_{3xn}(0,1,2)."""
    n, j1, j2, d_site, gl_rounds, ils_restarts, seed_base = args
    gf = GF2m(8, 0x11d)
    lib, tmpdir = compile_c_engine()
    try:
        H, zs = build_mr_lrc_h2(gf, 3, n, d_site)
        erased = [j1, j2]
        target = j1
        H_red = reduce_H_for_erasure_set(gf, H, erased, target)
        h_s1 = [1 if n <= j < 2 * n else 0 for j in range(3 * n)]
        h_s2 = [1 if 2 * n <= j < 3 * n else 0 for j in range(3 * n)]
        h_glob = next(row for row in H_red[1:] if any(row[j] != 0 for j in range(n)))
        H_free_ordered = [h_s1, h_s2, h_glob]

        weights_wan = [0 if j in erased else (1 if j < n else 1000) for j in range(3 * n)]
        ana_duals = analytical_mr_lrc_h2_duals(gf, 3, n, zs, d_site, 0, j1, j2)
        base_seed = [[gf.mul(1 << t, H_red[0][j]) for j in range(3 * n)] for t in range(8)]

        best_w = 10**9
        best_d = None
        for si, sd in enumerate([ana_duals, base_seed]):
            w, opt_d = run_c_opt(
                lib, sd, H_free_ordered, weights_wan, mode=1, n_per_site=n,
                gl_rounds=gl_rounds, ils_restarts=ils_restarts, use_joint2=0,
                seed=seed_base + 1009 * j1 + 37 * j2 + si
            )
            if w < best_w:
                best_w = w
                best_d = opt_d

        verify_multi_erasure_trace_repair(gf, H, erased, target, best_d, trials=6)
        # Explicitly reject any nonzero dual coefficient on erased non-target helpers
        for e in erased:
            if e != target:
                rk_e = f2_rank([best_d[t][e] for t in range(8)])
                assert rk_e == 0, f"Rejected nonzero erased-helper width {rk_e} at erased coord {e}"
        ranks = [0 if j in erased else f2_rank([best_d[t][j] for t in range(8)]) for j in range(3 * n)]
        wan_bits = sum(ranks[n:])
        loc_bits = sum(ranks[:n])
        s1_bits = sum(ranks[n:2 * n])
        s2_bits = sum(ranks[2 * n:])
        return {
            "pair": [j1, j2],
            "wan_bits": wan_bits,
            "site1_bits": s1_bits,
            "site2_bits": s2_bits,
            "local_bits": loc_bits,
            "verified": True,
        }
    finally:
        for fn in os.listdir(tmpdir):
            os.remove(os.path.join(tmpdir, fn))
        os.rmdir(tmpdir)


def verify_n16_affine_pair_invariance(gf: GF2m, d_site):
    """
    Explicitly verify that for n=16 (where evaluation set zs = GF(16)), the 2-transitive
    affine automorphism group z -> a*z + b (a in GF(16)^*, b in GF(16)) maps the achieved
    154-bit WAN dual scheme for pair (0,1) onto a bit-exact verified 154-bit WAN scheme
    for EVERY ONE of the C(16,2) = 120 same-site double-failure pairs.
    This certifies exact pair-invariance at 154b across all 120 pairs (without claiming
    global trace-repair optimality of 154b over all linear schemes).
    """
    n = 16
    H, zs = build_mr_lrc_h2(gf, 3, n, d_site)
    z_to_idx = {z: idx for idx, z in enumerate(zs)}
    assert len(z_to_idx) == 16

    # Obtain a 154-bit dual scheme for pair (0, 1) using the exact same parameters as optimality_push.py
    lib, tmpdir = compile_c_engine()
    try:
        erased = [0, 1]
        H_red = reduce_H_for_erasure_set(gf, H, erased, 0)
        h_s1 = [1 if n <= j < 2 * n else 0 for j in range(3 * n)]
        h_s2 = [1 if 2 * n <= j < 3 * n else 0 for j in range(3 * n)]
        h_glob = next(row for row in H_red[1:] if any(row[j] != 0 for j in range(n)))
        H_free_ordered = [h_s1, h_s2, h_glob]
        weights_wan = [0 if j in erased else (1 if j < n else 1000) for j in range(3 * n)]
        ana_duals = analytical_mr_lrc_h2_duals(gf, 3, n, zs, d_site, 0, 0, 1)
        base_seed = [[gf.mul(1 << t, H_red[0][j]) for j in range(3 * n)] for t in range(8)]
        best_w = 10**9
        dual_01 = None
        for si, sd in enumerate([ana_duals, base_seed]):
            w, opt_d = run_c_opt(
                lib, sd, H_free_ordered, weights_wan, mode=1, n_per_site=n,
                gl_rounds=10, ils_restarts=80, use_joint2=0, seed=70000 + 31 * 16 + si
            )
            if w < best_w:
                best_w = w
                dual_01 = opt_d
    finally:
        for fn in os.listdir(tmpdir):
            os.remove(os.path.join(tmpdir, fn))
        os.rmdir(tmpdir)

    ranks_01 = [0 if j in (0, 1) else f2_rank([dual_01[t][j] for t in range(8)]) for j in range(48)]
    wan_01 = sum(ranks_01[16:])
    assert wan_01 == 154, f"Expected 154b on T_{{3x16}} pair (0,1), got {wan_01}"

    # Transport dual_01 across all 120 pairs (j1, j2) via the affine permutation pi(z) = a*z + b
    # mapping (zs[0], zs[1]) -> (zs[j1], zs[j2]): b = zs[j1], a = (zs[j2] ^ zs[j1]) / (zs[1] ^ zs[0]).
    # Substituting z_j = a^{-1}*(z_{j'} + b) preserves the dual span of R_i, gamma^(1), gamma^(2).
    inv_diff01 = gf.inv(zs[1] ^ zs[0])
    pairs_verified = 0
    for j1, j2 in combinations(range(16), 2):
        b_aff = zs[j1]
        a_aff = gf.mul(zs[j2] ^ zs[j1], inv_diff01)
        perm = [z_to_idx[gf.mul(a_aff, zs[j]) ^ b_aff] for j in range(16)]
        assert perm[0] == j1 and perm[1] == j2 and len(set(perm)) == 16
        dual_p = [[0] * 48 for _ in range(8)]
        for t in range(8):
            for site in range(3):
                for j in range(16):
                    dual_p[t][site * 16 + perm[j]] = dual_01[t][site * 16 + j]
        # Verify exact bit-exact recovery + zero erased non-target width + exact 154 WAN bits
        verify_multi_erasure_trace_repair(gf, H, [j1, j2], j1, dual_p, trials=2)
        assert f2_rank([dual_p[t][j2] for t in range(8)]) == 0
        wan_p = sum(f2_rank([dual_p[t][j] for t in range(8)]) for j in range(16, 48))
        assert wan_p == 154, f"Pair ({j1},{j2}) got {wan_p} != 154"
        pairs_verified += 1

    return {
        "n": 16,
        "num_pairs": 120,
        "pairs_verified_bit_exact": pairs_verified,
        "min_wan_bits": 154,
        "mean_wan_bits": 154.0,
        "max_wan_bits": 154,
        "drop1_wan_bits": 240,
        "exact_min_full_symbol_wan_bits": 232,
        "note": (
            "Exact pair-invariance at 154 WAN bits across all 120 pairs certified by the "
            "2-transitive affine group AGL(1, GF(16)) + explicit 120/120 bit-exact transport check "
            "(proves pair invariance of the achieved 154b scheme without claiming global trace optimality)."
        ),
    }


def evaluate_all_pairs_n_lt_16(gf: GF2m, d_site):
    """Evaluate Joint-3 + GL(8,2) across ALL C(n,2) same-site failure pairs for n in {6, 8, 12}."""
    results = {}
    configs = [
        # (n, gl_rounds, ils_restarts)
        (6,  10, 80),
        (8,  10, 80),
        (12, 12, 100),
    ]
    n_workers = min(10, os.cpu_count() or 4)
    for n, gl_r, ils_r in configs:
        t0 = time.time()
        pairs = list(combinations(range(n), 2))
        tasks = [(n, j1, j2, d_site, gl_r, ils_r, 90000 + 53 * n) for (j1, j2) in pairs]
        pair_rows = []
        with concurrent.futures.ProcessPoolExecutor(max_workers=n_workers) as ex:
            for row in ex.map(_optimize_single_mrlrc_pair, tasks):
                pair_rows.append(row)
        wans = [r["wan_bits"] for r in pair_rows]
        drop1 = 16 * (n - 1)
        raw = 16 * n
        min_w = min(wans)
        max_w = max(wans)
        mean_w = sum(wans) / len(wans)
        p01_row = next(r for r in pair_rows if r["pair"] == [0, 1])
        hist = {}
        for w in sorted(set(wans)):
            hist[str(w)] = wans.count(w)
        elapsed = round(time.time() - t0, 2)
        print(
            f"  T_{{3x{n}}}(0,1,2) ALL {len(pairs)} pairs ({elapsed}s): "
            f"min={min_w}b, mean={mean_w:.2f}b, max={max_w}b, pair(0,1)={p01_row['wan_bits']}b | "
            f"mean cut={100*(drop1-mean_w)/drop1:.2f}% vs drop-1 ({drop1}b) | hist={hist}"
        )
        results[f"T_{{3x{n}}}(0,1,2)"] = {
            "n": n,
            "num_pairs": len(pairs),
            "pairs_verified_bit_exact": sum(1 for r in pair_rows if r["verified"]),
            "drop1_wan_bits": drop1,
            "raw_wan_bits": raw,
            "counting_lb_bits": mr_lrc_h2_wan_lower_bound(n, 8),
            "analytical_12nm1_bits": 12 * (n - 1),
            "pair_0_1_wan_bits": p01_row["wan_bits"],
            "min_wan_bits": min_w,
            "mean_wan_bits": round(mean_w, 2),
            "max_wan_bits": max_w,
            "min_savings_vs_drop1_pct": round(100.0 * (drop1 - max_w) / drop1, 2),
            "mean_savings_vs_drop1_pct": round(100.0 * (drop1 - mean_w) / drop1, 2),
            "max_savings_vs_drop1_pct": round(100.0 * (drop1 - min_w) / drop1, 2),
            "wan_histogram": hist,
            "elapsed_sec": elapsed,
            "per_pair": pair_rows,
        }
    return results


# ============================================================================
# Part 3: Compile & Run Live Airgapped 89b Independent & 86b Optimal Joint Verifier
# ============================================================================

def _get_cpu_brand() -> str:
    """Best-effort cross-platform CPU model string; never fails verification."""
    if sys.platform == "darwin":
        try:
            out = subprocess.check_output(
                ["sysctl", "-n", "machdep.cpu.brand_string"], text=True, stderr=subprocess.DEVNULL
            ).strip()
            if out:
                return out
        except Exception:
            pass
    elif sys.platform.startswith("linux"):
        try:
            with open("/proc/cpuinfo", "r", encoding="utf-8", errors="ignore") as f:
                for line in f:
                    if line.lower().startswith("model name"):
                        _, _, val = line.partition(":")
                        val = val.strip()
                        if val:
                            return val
        except Exception:
            pass
    return platform.processor() or platform.machine() or "unknown"


def run_live_stateful_89b_benchmark(exact_min_2g_bits: int, exact_min_1g_bits: int):
    """
    Compile bench_c22_stateful_89b.c with -O3 -Wall -Wextra -Werror
    and dynamically parse bandwidth, binary rank, buffer-isolation, SHA-256 (1T + post-MT),
    and throughput fields for Mode A (89b independent) and Mode B (86b joint).
    """
    cc_bin = os.environ.get("CC", "cc")
    arch_flags = []
    if os.environ.get("PORTABLE", "0") != "1":
        arch_flags = ["-march=native"]
    compile_flags_str = " ".join(["-O3", *arch_flags, "-Wall", "-Wextra", "-Werror", "-std=c11", "-pthread"])
    src_path = str(BASE_DIR / "bench_c22_stateful_89b.c")
    with tempfile.TemporaryDirectory(prefix="c22_stateful89b_") as tmpdir:
        bin_path = os.path.join(tmpdir, "bench_c22_stateful_89b")
        cmd_compile = [
            cc_bin, "-O3", *arch_flags, "-Wall", "-Wextra", "-Werror",
            "-std=c11", "-pthread", f"-I{BASE_DIR}", src_path, "-o", bin_path
        ]
        subprocess.run(cmd_compile, check=True)
        proc = subprocess.run([bin_path, "16", "20", "10"], capture_output=True, text=True, check=True)
        out = proc.stdout
    print("\n" + out)

    def grab(pattern, cast=float):
        m = re.search(pattern, out)
        assert m is not None, f"Failed to parse pattern: {pattern}"
        return cast(m.group(1))

    # Dynamically verify erased-helper width rejection & airgap invariant from live output
    m_ew = re.search(
        r"Erased-helper width check: b\[0\]=(\d+), b\[1\]=(\d+), b\[17\]=(\d+), b\[18\]=(\d+) \(PASS\)",
        out,
    )
    assert m_ew is not None, "Missing live erased-helper width check!"
    erased_widths = [int(m_ew.group(i)) for i in range(1, 5)]
    if any(w != 0 for w in erased_widths):
        raise ValueError(f"Rejected nonzero erased-helper widths from C binary: {erased_widths}")

    m_ag = re.search(
        r"Airgap invariant: (\d+)/51 non-Site-0 shard pointers NULL \(shards\[0,1,17,18,34,35\]=NULL\) PASS",
        out,
    )
    assert m_ag is not None, "Missing live airgap invariant line!"
    airgap_null_cnt = int(m_ag.group(1))
    assert airgap_null_cnt == 36, f"Expected 36/51 NULL non-Site-0 pointers, got {airgap_null_cnt}"

    m_hdr = re.search(
        r"Backend: ([^|]+)\|\s*Shard: (\d+) MiB \|\s*Iters: (\d+) \|\s*MT: (\d+) threads",
        out,
    )
    assert m_hdr is not None
    backend_str = m_hdr.group(1).strip()
    shard_mib = int(m_hdr.group(2))
    iters = int(m_hdr.group(3))
    mt_threads = int(m_hdr.group(4))

    m_p1 = re.search(
        r"Shared Phase 1\s*:\s*(\d+) WAN bits/byte \(Site 1=(\d+)b, Site 2=(\d+)b; shard 34=(\d+)b, shard 35=(\d+)b\) \+ (\d+)b local \| ([\d.]+) MiB WAN",
        out,
    )
    assert m_p1 is not None
    p1_wan = int(m_p1.group(1))
    p1_s1 = int(m_p1.group(2))
    p1_s2 = int(m_p1.group(3))
    s34_p1 = int(m_p1.group(4))
    s35_p1 = int(m_p1.group(5))
    p1_loc = int(m_p1.group(6))
    assert p1_wan == p1_s1 + p1_s2

    # --- Mode A (89b independent basis-extension) ---
    m_89_p2 = re.search(
        r"Phase 2 WAN ext\s*:\s*\+(\d+) bits/byte \(shard 34=\+(\d+)b, shard 35=\+(\d+)b complementary basis\) \| ([\d.]+) MiB",
        out,
    )
    m_89_tot = re.search(
        r"Total 4-Cycle WAN:\s*(\d+) bits/byte \(([\d.]+) MiB\) \| Saved: ([\d.]+)% vs 120b \(2g\), ([\d.]+)% vs 128b \(1g\)",
        out,
    )
    assert m_89_p2 and m_89_tot
    p2_89 = int(m_89_p2.group(1))
    s34_ext89 = int(m_89_p2.group(2))
    s35_ext89 = int(m_89_p2.group(3))
    tot_89 = int(m_89_tot.group(1))
    tot_89_mib = float(m_89_tot.group(2))
    assert p2_89 == s34_ext89 + s35_ext89 and tot_89 == p1_wan + p2_89 and tot_89 == 89, (
        f"Expected 89b independent total, got {tot_89}b"
    )

    sha89_matches = re.findall(r"PASS89 (\([^)]+\) \[shard \d+\s*\]) : ([0-9a-f]{16})\.\.\.", out)
    assert len(sha89_matches) == 6, f"Expected 6 PASS89 lines, got {len(sha89_matches)}"

    def parse_full(prefix, threads):
        m = re.search(
            rf"{prefix} {threads}T Full 4-Cycle Comp\s*:\s*([\d.]+) GB/s 4-shard out \|\s*([\d.]+) GB/s wire \|\s*([\d.]+) GB/s WAN-eq \|\s*([\d.]+) GB/s tot-in \(([\d.]+) ms\)",
            out,
        )
        assert m is not None, f"Failed to parse {prefix} {threads}T Full 4-Cycle Comp"
        return {
            "recovered_4shard_out_gbs": float(m.group(1)),
            "wire_ingest_gbs": float(m.group(2)),
            "wan_equiv_gbs": float(m.group(3)),
            "total_in_incl_local_xor_gbs": float(m.group(4)),
            "latency_ms": float(m.group(5)),
        }

    # --- Mode B (86b optimal joint 4-cycle completion) ---
    m_86_rk = re.search(
        r"Joint Binary Rank: Site0=(\d+) \| P1\(S0\+78b\)=(\d+) \| P1\+E4=(\d+) \(exact min ext=\+(\d+)b\) \| 86b=(\d+) \| 86b\+E4=(\d+) \| 86b\+34,35=(\d+)",
        out,
    )
    m_86_p2 = re.search(
        r"86b Phase 2 WAN\s*:\s*\+(\d+) bits/byte \(shard 34=\+(\d+)b \{([0-9,]+)\}, shard 35=\+(\d+)b \{([0-9,]+)\}\) \| ([\d.]+) MiB",
        out,
    )
    m_86_tot = re.search(
        r"86b Total WAN\s*:\s*(\d+) bits/byte \(([\d.]+) MiB\) \| Saved: ([\d.]+)% vs 120b \(2g\), ([\d.]+)% vs 128b \(1g\)",
        out,
    )
    assert m_86_rk and m_86_p2 and m_86_tot
    rk_s0_c = int(m_86_rk.group(1))
    rk_p1_c = int(m_86_rk.group(2))
    rk_p1_e4_c = int(m_86_rk.group(3))
    min_ext_c = int(m_86_rk.group(4))
    rk_86_c = int(m_86_rk.group(5))
    rk_86_e4_c = int(m_86_rk.group(6))
    rk_86_3435_c = int(m_86_rk.group(7))
    assert (rk_s0_c, rk_p1_c, rk_p1_e4_c, min_ext_c, rk_86_c, rk_86_e4_c, rk_86_3435_c) == (120, 198, 206, 8, 206, 206, 206)

    p2_86 = int(m_86_p2.group(1))
    s34_ext86 = int(m_86_p2.group(2))
    s34_betas86 = [int(x) for x in m_86_p2.group(3).split(",")]
    s35_ext86 = int(m_86_p2.group(4))
    s35_betas86 = [int(x) for x in m_86_p2.group(5).split(",")]
    tot_86 = int(m_86_tot.group(1))
    tot_86_mib = float(m_86_tot.group(2))
    assert p2_86 == s34_ext86 + s35_ext86 and tot_86 == p1_wan + p2_86 and tot_86 == 86, (
        f"Expected 86b joint total, got {tot_86}b"
    )

    sha86_matches = re.findall(r"PASS86 (\([^)]+\) \[shard \d+\s*\]) : ([0-9a-f]{16})\.\.\.", out)
    assert len(sha86_matches) == 6, f"Expected 6 PASS86 lines, got {len(sha86_matches)}"
    assert sha86_matches == sha89_matches, "86b and 89b SHA-256 outputs must be bit-identical!"

    post_mt_ok = ("PASSED 100% FIPS 180-4 SHA-256 (1T + POST-MT" in out)
    assert post_mt_ok, "Missing post-MT SHA-256 confirmation!"

    cpu_brand = _get_cpu_brand()

    res_89 = {
        "source_file": "verifiers/trace_repair/bench_c22_stateful_89b.c",
        "compile_flags": compile_flags_str,
        "host_cpu": cpu_brand,
        "backend": backend_str,
        "shard_mib": shard_mib,
        "iters": iters,
        "mt_threads": mt_threads,
        "erased_helper_widths": erased_widths,
        "erased_helper_widths_zero": all(w == 0 for w in erased_widths),
        "phase1_wan_bits": p1_wan,
        "phase1_site1_bits": p1_s1,
        "phase1_site2_bits": p1_s2,
        "phase1_local_bits": p1_loc,
        "phase2_complementary_wan_bits": p2_89,
        "shard34_retained_plus_ext": [s34_p1, s34_ext89],
        "shard35_retained_plus_ext": [s35_p1, s35_ext89],
        "total_completed_4cycle_wan_bits": tot_89,
        "total_completed_4cycle_wan_mib": tot_89_mib,
        "savings_vs_120b_2glob_pct": round(100.0 * (exact_min_2g_bits - tot_89) / exact_min_2g_bits, 2),
        "savings_vs_128b_1glob_pct": round(100.0 * (exact_min_1g_bits - tot_89) / exact_min_1g_bits, 2),
        "airgap_null_non_site0_shards": airgap_null_cnt,
        "airgapped_reconstructor": (airgap_null_cnt == 36),
        "all_6_sha256_pass": (len(sha89_matches) == 6),
        "post_mt_sha256_verified": post_mt_ok,
        "sha256_prefixes": {lbl.strip(): hx for lbl, hx in sha89_matches},
        "helper_ext_1t_gbs": grab(r"89b 1T Helper Ext \(P1\+P2\)\s*:\s*([\d.]+) GB/s"),
        "helper_ext_4t_gbs": grab(r"89b 4T Helper Ext \(P1\+P2\)\s*:\s*([\d.]+) GB/s"),
        "helper_ext_10t_gbs": grab(rf"89b {mt_threads}T Helper Ext \(P1\+P2\)\s*:\s*([\d.]+) GB/s"),
        "phase2_base_ext_1t_gbs": grab(r"89b 1T Phase-2 Base-Ext\s*:\s*([\d.]+) GB/s"),
        "phase2_base_ext_10t_gbs": grab(rf"89b {mt_threads}T Phase-2 Base-Ext\s*:\s*([\d.]+) GB/s"),
        "full_4cycle_1t": parse_full("89b", 1),
        "full_4cycle_4t": parse_full("89b", 4),
        "full_4cycle_10t": parse_full("89b", mt_threads),
    }

    res_86 = {
        "source_file": "verifiers/trace_repair/bench_c22_stateful_89b.c",
        "compile_flags": compile_flags_str,
        "host_cpu": cpu_brand,
        "backend": backend_str,
        "shard_mib": shard_mib,
        "iters": iters,
        "mt_threads": mt_threads,
        "erased_helper_widths": erased_widths,
        "erased_helper_widths_zero": all(w == 0 for w in erased_widths),
        "rank_site0": rk_s0_c,
        "rank_p1_s0_plus_78b": rk_p1_c,
        "rank_p1_plus_e4": rk_p1_e4_c,
        "exact_necessary_min_ext_bits": min_ext_c,
        "rank_86b": rk_86_c,
        "rank_86b_plus_e4": rk_86_e4_c,
        "rank_86b_plus_34_35": rk_86_3435_c,
        "phase1_wan_bits": p1_wan,
        "phase1_site1_bits": p1_s1,
        "phase1_site2_bits": p1_s2,
        "phase1_local_bits": p1_loc,
        "phase2_complementary_wan_bits": p2_86,
        "shard34_retained_impl_ext": [s34_p1, 1, s34_ext86],
        "shard35_retained_impl_ext": [s35_p1, 2, s35_ext86],
        "shard34_ext_betas": s34_betas86,
        "shard35_ext_betas": s35_betas86,
        "total_completed_4cycle_wan_bits": tot_86,
        "total_completed_4cycle_wan_mib": tot_86_mib,
        "savings_vs_120b_2glob_pct": round(100.0 * (exact_min_2g_bits - tot_86) / exact_min_2g_bits, 2),
        "savings_vs_128b_1glob_pct": round(100.0 * (exact_min_1g_bits - tot_86) / exact_min_1g_bits, 2),
        "airgap_null_non_site0_shards": airgap_null_cnt,
        "airgapped_reconstructor": (airgap_null_cnt == 36),
        "all_6_sha256_pass": (len(sha86_matches) == 6),
        "post_mt_sha256_verified": post_mt_ok,
        "sha256_prefixes": {lbl.strip(): hx for lbl, hx in sha86_matches},
        "helper_ext_1t_gbs": grab(r"86b 1T Helper Ext \(P1\+P2\)\s*:\s*([\d.]+) GB/s"),
        "helper_ext_4t_gbs": grab(r"86b 4T Helper Ext \(P1\+P2\)\s*:\s*([\d.]+) GB/s"),
        "helper_ext_10t_gbs": grab(rf"86b {mt_threads}T Helper Ext \(P1\+P2\)\s*:\s*([\d.]+) GB/s"),
        "phase2_joint_rec_1t_gbs": grab(r"86b 1T Phase-2 Joint Rec\s*:\s*([\d.]+) GB/s"),
        "phase2_joint_rec_10t_gbs": grab(rf"86b {mt_threads}T Phase-2 Joint Rec\s*:\s*([\d.]+) GB/s"),
        "full_4cycle_1t": parse_full("86b", 1),
        "full_4cycle_4t": parse_full("86b", 4),
        "full_4cycle_10t": parse_full("86b", mt_threads),
    }

    return res_89, res_86


def main():
    parser = argparse.ArgumentParser(description="Verify exact baselines, binary ranks, all-pair MR-LRC sweeps, and live 86b/89b C11 SIMD.")
    parser.add_argument("--baselines-only", action="store_true", help="Run live exact baselines (120b/128b), gateway (8b/24b), binary ranks (120->198->206), and MR-LRC exact single-dual minima without re-running the full 200s pair sweep or overwriting JSON.")
    parser.add_argument("--no-write", action="store_true", help="Run full verification without overwriting knockout2_stateful_and_exact_baselines.json.")
    args = parser.parse_args()

    t0 = time.time()
    gf = GF2m(8, 0x11d)
    sf_nz = [x for x in gf.subfield if x != 0]
    cosets = []
    seen = {0}
    for x in range(1, 256):
        if x not in seen:
            cosets.append(x)
            for s in sf_nz:
                seen.add(gf.mul(x, s))
    d_site = [cosets[0], cosets[1], cosets[2]]

    print("=" * 86)
    print("STAGE 1: EXACT MINIMUM FULL-SYMBOL REMOTE-SUPPORT CERTIFICATION")
    print("=" * 86)
    baselines = certify_c22_exact_full_symbol_baselines(gf)
    c22b = baselines["c22_norm_one_t3x17"]
    print(f"Norm-One T_{{3x17}}(1,1,2) 4-cycle E={{(0,0),(0,1),(1,0),(1,1)}}:")
    print(f"  1-global exact min remote support: {c22b['exact_min_1glob_symbols']} symbols = {c22b['exact_min_1glob_wan_bits']}b "
          f"(exhaustive over {c22b['exhaustive_space_size_1glob']} duals, {c22b['min_1glob_achieving_count']} optima, 4-cycle rank=20 PASS)")
    print(f"  2-global exact min remote support: {c22b['exact_min_2glob_symbols']} symbols = {c22b['exact_min_2glob_wan_bits']}b "
          f"(exhaustive over {c22b['exhaustive_space_size_2glob']:,} duals, {c22b['min_2glob_achieving_count']} optima, 4-cycle rank=21 PASS)")
    print(f"  In-site gateway exact min: {c22b['in_site_gateway_exact_min']['single_target_c00_gateway_min_bits']}b single-target (Site-1 agg. alone) / "
          f"{c22b['in_site_gateway_exact_min']['completed_4cycle_gateway_min_bits']}b completed 4-cycle (exact cut-set min)")
    j86c = c22b["joint_86b_binary_rank_cert"]
    print(f"  86b joint binary rank cert: Site0={j86c['rank_site0_local']} -> P1={j86c['rank_site0_plus_p1_wan']} -> "
          f"P1+E4={j86c['rank_p1_plus_erased4']} (min ext=+{j86c['necessary_min_ext_bits_for_p1']}b) -> "
          f"86b={j86c['rank_after_86b_ext']} (4-cycle determined={j86c['joint_4cycle_fully_determined']})")
    print("MR-LRC T_{3xn}(0,1,2) exact single-dual min remote support:")
    for k, v in baselines["mrlrc_t3xn_exact_full_symbol_baselines"].items():
        print(f"  {k}: drop-1={v['drop1_symbols']} sym ({v['drop1_bits']}b) | "
              f"exact min={v['exact_min_remote_symbols']} sym ({v['exact_min_remote_bits']}b, max zeros={v['max_remote_zeros_in_single_dual']})")

    if args.baselines_only:
        print(f"\nPASS --baselines-only live verification ({round(time.time() - t0, 2)}s)")
        return

    print("\n" + "=" * 86)
    print("STAGE 2: ALL C(n,2) SAME-SITE FAILURE PAIRS ON T_{3xn}(0,1,2)")
    print("=" * 86)
    all_pairs_lt16 = evaluate_all_pairs_n_lt_16(gf, d_site)
    n16_inv = verify_n16_affine_pair_invariance(gf, d_site)
    print(f"  T_{{3x16}}(0,1,2) ALL 120 pairs affine-invariant check: "
          f"min=mean=max={n16_inv['min_wan_bits']}b ({n16_inv['pairs_verified_bit_exact']}/120 bit-exact PASS)")

    print("\n" + "=" * 86)
    print("STAGE 3: BUFFER-ISOLATED 89b INDEPENDENT & 86b JOINT C11/SIMD BENCHMARK")
    print("=" * 86)
    stateful_89b, joint_86b = run_live_stateful_89b_benchmark(
        c22b["exact_min_2glob_wan_bits"], c22b["exact_min_1glob_wan_bits"]
    )

    receipt = {
        "description": "Paper 2: Buffer-isolated 86b Joint & 89b Independent C11/SIMD + Exact Baselines + All n<16 Pairs",
        "field": "GF(2^8)",
        "polynomial": "0x11d",
        "knockout_2a_live_joint_86b": joint_86b,
        "knockout_2a_live_stateful_89b": stateful_89b,
        "knockout_2b_exact_baselines": baselines,
        "knockout_2b_mrlrc_all_same_site_pairs": {
            **all_pairs_lt16,
            "T_{3x16}(0,1,2)": n16_inv,
        },
        "total_elapsed_sec": round(time.time() - t0, 2),
    }

    if args.no_write:
        print(f"\nPASS --no-write full live verification ({receipt['total_elapsed_sec']}s)")
        return

    out_path = BASE_DIR / "knockout2_stateful_and_exact_baselines.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"\nSaved additive companion receipt: {out_path} ({receipt['total_elapsed_sec']}s)")


if __name__ == "__main__":
    main()
