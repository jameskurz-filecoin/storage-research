#!/usr/bin/env python3
"""
Standalone Independent Verifier for the 60b Phase-1 / 68b Completed 4-Cycle
Trace-Repair Scheme on Norm-One T_{3x17}(1, 1, 2) over GF(256) [0x11d].

ZERO imports from any local repository script (pure Python stdlib only).

Independently reconstructs from mathematical first principles:
  1. GF(256) with primitive polynomial x^8 + x^4 + x^3 + x^2 + 1 (0x11d),
     the norm-one subgroup U = {x in GF(256)^* : x^17 = 1}, and primitive cube
     root of unity omega = 214 (omega^2 + omega + 1 = 0).
  2. The 21 x 51 parity-check matrix H from the mathematical definition:
     3 row parities, 16 independent column parities, and 2 global parities
     omega^i * x_j and omega^{-i} * x_j^{-1}; verifies equivalence with the
     row-2-eliminated form ([x_j, omega*x_j, 0], [x_j^{-1}, omega^2*x_j^{-1}, 0]).
  3. Exact 30 x 51 generator matrix G with H * G^T == 0 (rank(H) = 21, rank(G) = 30).
  4. For both independent semilinear orbit representatives d=1 (QR) and d=3 (QNR)
     loaded from normone_all_8_orbits_receipt.json:
       - Every row of dual_51 lies in RowSpace(H).
       - Non-vacuous dual-column ranks: target rank == 8, other 3 erased columns
         rank == 0, all 17 Site-1 columns identically 0 (Site-1 WAN == 0b).
       - Exact Phase-1 WAN == 60b (Site 1 = 0b, Site 2 = 60b), Phase-2 extension
         == 8b strictly on (2, j1) and (2, j2), Total == 68b (+16b Site-1 delivery
         = 84b vs 136b baseline, -38.24%), local Site-0 reads == 120b.
       - Independent F_2 linear span proof over the 240-dim binary code space:
           * Phase-1-only: target (0, j1) lies in span(local_S0 + P1) BEFORE P2.
           * Joint 4-cycle: all 4 erased shards lie in span(local_S0 + P1 + P2).
       - Bit-exact Phase-1 and 4-shard reconstruction on 32 independent random codewords.
  5. Order-816 semilinear automorphism group (17 U-shifts x 6 S_3 row perms x 8 Phi powers):
       - Verifies RowSpace(H) invariance of every generator.
       - Exhaustively enumerates the group action on all 408 * 4 = 1,632
         (4-cycle, target) pairs, proving exact partition into 2 disjoint orbits
         of size 816 each (816 + 816 = 1,632) represented by d=1 and d=3.
       - Verifies bit-exact transported recovery across all 3 row pairs, all 8
         powers of Phi, and random group elements.
  6. Exhaustive check over all 65,536 coset vectors (and 65,535 nonzero homogeneous
     subspace vectors) of the 17-column remote-difference plane for both d=1 and d=3:
     proves max zeros <= 2, exact full-symbol remote minimum = 15 symbols (120b),
     F_2-linear Phase-1 counting LB = 53b (53 <= P1 <= 60), and two-stage
     Site-2-absorbed 4-cycle counting LB = 44 + 16 = 60b (60 <= 4C <= 68).
"""

import json
import random
import time
from itertools import combinations, permutations
from pathlib import Path


# ============================================================================
# 1. Self-Contained GF(256)[0x11d] Arithmetic
# ============================================================================

class GF256:
    def __init__(self, poly: int = 0x11d):
        self.poly = poly
        self.mul_tbl = [[0] * 256 for _ in range(256)]
        for a in range(256):
            for b in range(256):
                res = 0
                aa, bb = a, b
                for _ in range(8):
                    if bb & 1:
                        res ^= aa
                    hi = aa & 0x80
                    aa = (aa << 1) & 0xff
                    if hi:
                        aa ^= (poly & 0xff)
                    bb >>= 1
                self.mul_tbl[a][b] = res

        self.inv_tbl = [0] * 256
        for a in range(1, 256):
            for b in range(1, 256):
                if self.mul_tbl[a][b] == 1:
                    self.inv_tbl[a] = b
                    break
            assert self.inv_tbl[a] != 0

        self.tr_tbl = [0] * 256
        for a in range(256):
            s = 0
            cur = a
            for _ in range(8):
                s ^= cur
                cur = self.mul_tbl[cur][cur]
            assert s in (0, 1)
            self.tr_tbl[a] = s

    def mul(self, a: int, b: int) -> int:
        return self.mul_tbl[a][b]

    def inv(self, a: int) -> int:
        assert a != 0
        return self.inv_tbl[a]

    def pow(self, a: int, e: int) -> int:
        if e < 0:
            a = self.inv(a)
            e = -e
        res = 1
        base = a
        while e > 0:
            if e & 1:
                res = self.mul_tbl[res][base]
            base = self.mul_tbl[base][base]
            e >>= 1
        return res

    def trace(self, a: int) -> int:
        return self.tr_tbl[a]


# ============================================================================
# 2. Self-Contained Linear Algebra over GF(256) and F_2
# ============================================================================

def gf_rank(gf: GF256, mat) -> int:
    A = [row[:] for row in mat]
    if not A:
        return 0
    rows, cols = len(A), len(A[0])
    rk = 0
    for c in range(cols):
        piv = next((r for r in range(rk, rows) if A[r][c] != 0), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        invp = gf.inv(A[rk][c])
        prow = [gf.mul(x, invp) for x in A[rk]]
        A[rk] = prow
        for r in range(rk + 1, rows):
            fac = A[r][c]
            if fac:
                A[r] = [A[r][j] ^ gf.mul(fac, prow[j]) for j in range(cols)]
        rk += 1
        if rk == rows:
            break
    return rk


def gf_rref(gf: GF256, mat):
    A = [row[:] for row in mat]
    rows, cols = len(A), len(A[0])
    piv_cols = []
    rk = 0
    for c in range(cols):
        piv = next((r for r in range(rk, rows) if A[r][c] != 0), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        invp = gf.inv(A[rk][c])
        A[rk] = [gf.mul(x, invp) for x in A[rk]]
        for r in range(rows):
            if r != rk and A[r][c] != 0:
                fac = A[r][c]
                A[r] = [A[r][j] ^ gf.mul(fac, A[rk][j]) for j in range(cols)]
        piv_cols.append(c)
        rk += 1
    return A, piv_cols


def f2_rank_bytes(vals) -> int:
    basis = []
    for x in vals:
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def f2_basis_bytes(vals):
    basis = []
    for x in vals:
        v = x
        for b in basis:
            if (v ^ b) < v:
                v ^= b
        if v:
            basis.append(v)
            basis.sort(reverse=True)
    return basis


def f2_rank_ints(rows) -> int:
    basis = []
    for x in rows:
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def f2_solve_combinations(obs_rows, target_rows):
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
        assert x == 0, "Target bit vector is NOT in F_2 span of observations!"
        combos.append(m)
    return combos


# ============================================================================
# 3. Code Reconstruction from First Principles
# ============================================================================

def construct_normone_t3x17(gf: GF256):
    U = [x for x in range(1, 256) if gf.pow(x, 17) == 1]
    assert len(U) == 17
    g = U[1]
    assert g == 15 and len({gf.pow(g, k) for k in range(17)}) == 17

    # Primitive cube root of unity omega in GF(4)^* \ {1}: omega^2 + omega + 1 = 0
    omega = 214
    assert gf.pow(omega, 3) == 1 and (gf.mul(omega, omega) ^ omega ^ 1) == 0
    omega2 = gf.mul(omega, omega)

    # Mathematical definition with symmetric global rows:
    #   g1_{i,j} = omega^{-i} * x_j   (equiv. omega_sym^i * x_j for omega_sym = omega^2 = 215)
    #   g2_{i,j} = omega^{i}  * x_j^{-1}
    # Adding omega*x_j*[1,1,1] to g1 and scaling by omega yields the row-2-zeroed form
    # [x_j, omega*x_j, 0], and adding omega^2*x_j^{-1}*[1,1,1] to g2 and scaling by omega^2
    # yields [x_j^{-1}, omega^2*x_j^{-1}, 0].
    H_sym = []
    for i in range(3):
        row = [0] * 51
        for j in range(17):
            row[i * 17 + j] = 1
        H_sym.append(row)
    for j in range(16):
        row = [0] * 51
        for i in range(3):
            row[i * 17 + j] = 1
        H_sym.append(row)
    g1_sym = [0] * 51
    g2_sym = [0] * 51
    w_inv_pows = [1, omega2, omega]   # omega^{-i}
    w_pows = [1, omega, omega2]       # omega^{+i}
    for i in range(3):
        for j, x in enumerate(U):
            g1_sym[i * 17 + j] = gf.mul(w_inv_pows[i], x)
            g2_sym[i * 17 + j] = gf.mul(w_pows[i], gf.inv(x))
    H_sym.append(g1_sym)
    H_sym.append(g2_sym)

    # Row-2-zeroed form: ([x, omega*x, 0], [x^{-1}, omega^2*x^{-1}, 0])
    # Note: omega*g1_sym[i,j] + x_j = [omega*x+x, omega^2*x+x, x+x] = [omega^2*x, omega*x, 0]
    # and scaling by omega gives [x, omega^2*x, 0]; swapping omega <-> omega^2 matches exactly!
    H_r2z = H_sym[:19]
    g1_r2z = [0] * 51
    g2_r2z = [0] * 51
    for j, x in enumerate(U):
        g1_r2z[j] = x
        g1_r2z[17 + j] = gf.mul(omega, x)
        g2_r2z[j] = gf.inv(x)
        g2_r2z[17 + j] = gf.mul(omega2, gf.inv(x))
    H_r2z = H_r2z + [g1_r2z, g2_r2z]

    # Verify exact equality of RowSpace(H_sym) and RowSpace(H_r2z)
    assert gf_rank(gf, H_sym) == 21
    assert gf_rank(gf, H_r2z) == 21
    assert gf_rank(gf, H_sym + H_r2z) == 21

    # Build exact 30 x 51 generator matrix G from H_sym and check H * G^T == 0
    A, piv_cols = gf_rref(gf, H_sym)
    assert len(piv_cols) == 21
    free_cols = [c for c in range(51) if c not in piv_cols]
    assert len(free_cols) == 30
    G = []
    for fc in free_cols:
        cw = [0] * 51
        cw[fc] = 1
        for pi, pc in enumerate(piv_cols):
            cw[pc] = A[pi][fc]
        G.append(cw)
    assert gf_rank(gf, G) == 30

    for r in range(21):
        for fi in range(30):
            acc = 0
            for c in range(51):
                if H_sym[r][c] and G[fi][c]:
                    acc ^= gf.mul(H_sym[r][c], G[fi][c])
            assert acc == 0, f"H * G^T != 0 at ({r}, {fi})"

    basis_cws = [
        [gf.mul(1 << bit, G[fi][c]) for c in range(51)]
        for fi in range(30)
        for bit in range(8)
    ]
    return U, g, omega, H_sym, G, basis_cws


# ============================================================================
# 4. Witness Verification (Dual, Phase-1 Span, 4-Cycle Span, 32 Random Trials)
# ============================================================================

def verify_dual_and_4cycle(
    gf: GF256, H, G, basis_cws, erased4, local_row: int, target_idx: int,
    dual_51, expected_p1_bits: int, expected_p2_bits: int,
    p2_specs_given=None, trials: int = 32, seed: int = 12345
):
    erased_set = set(erased4)
    erased_rows = sorted({e // 17 for e in erased4})
    erased_cols = sorted({e % 17 for e in erased4})
    assert len(erased_rows) == 2 and len(erased_cols) == 2
    assert local_row in erased_rows
    other_erased_row = next(r for r in erased_rows if r != local_row)
    untouched_row = next(r for r in range(3) if r not in erased_rows)

    # 1. Every row of dual_51 lies in RowSpace(H) (check orthogonality to G AND rank(H + [row]) == 21)
    assert len(dual_51) == 8 and all(len(row) == 51 for row in dual_51)
    for t in range(8):
        for fi in range(30):
            acc = 0
            for c in range(51):
                if dual_51[t][c] and G[fi][c]:
                    acc ^= gf.mul(dual_51[t][c], G[fi][c])
            assert acc == 0, f"dual_51[{t}] not orthogonal to G[{fi}]!"
        assert gf_rank(gf, H + [dual_51[t]]) == 21, f"dual_51[{t}] not in RowSpace(H)!"

    # 2. Non-vacuous erased-column and damaged-remote-site checks
    assert f2_rank_bytes([dual_51[t][target_idx] for t in range(8)]) == 8
    for e in erased4:
        if e != target_idx:
            assert f2_rank_bytes([dual_51[t][e] for t in range(8)]) == 0
    for j in range(17):
        assert f2_rank_bytes([dual_51[t][other_erased_row * 17 + j] for t in range(8)]) == 0

    # 3. Extract exact F_2 trace basis on every surviving remote shard directly from dual_51
    local_shards = [local_row * 17 + j for j in range(17) if j not in erased_cols]
    remote_shards = [
        r * 17 + j
        for r in range(3)
        if r != local_row
        for j in range(17)
        if (r * 17 + j) not in erased_set
    ]
    p1_specs = []
    site_wan = {r: 0 for r in range(3) if r != local_row}
    for s in remote_shards:
        b = f2_basis_bytes([dual_51[t][s] for t in range(8)])
        site_wan[s // 17] += len(b)
        for beta in b:
            p1_specs.append((s, beta))

    assert site_wan[other_erased_row] == 0
    assert site_wan[untouched_row] == expected_p1_bits
    assert len(p1_specs) == expected_p1_bits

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

    obs_local = [bit_row(s, k) for s in local_shards for k in range(8)]
    obs_p1 = [trace_row(s, beta) for (s, beta) in p1_specs]
    obs_target = [bit_row(target_idx, k) for k in range(8)]
    obs_e4 = [bit_row(e, k) for e in erased4 for k in range(8)]

    rk_local = f2_rank_ints(obs_local)
    rk_p1 = f2_rank_ints(obs_local + obs_p1)
    rk_p1_e4 = f2_rank_ints(obs_local + obs_p1 + obs_e4)
    assert rk_local == 120
    assert rk_p1_e4 - rk_p1 == expected_p2_bits

    # 4. Phase-1-only span proof: target lies in span(local + P1) BEFORE adding P2
    p1_combos = f2_solve_combinations(obs_local + obs_p1, obs_target)
    assert len(p1_combos) == 8

    # 5. Phase-2 extension (use provided p2_specs if given, else greedy basis extension)
    ext_shards = [untouched_row * 17 + j for j in erased_cols]
    if p2_specs_given is not None:
        p2_specs = [(sp["shard"], sp["beta"]) for sp in p2_specs_given]
        assert len(p2_specs) == expected_p2_bits
        for s, _ in p2_specs:
            assert s in ext_shards, f"P2 shard {s} not in untouched erased-column shards {ext_shards}"
    else:
        cur_basis = []
        for x in obs_local + obs_p1:
            v = x
            for b in cur_basis:
                if (v ^ b) < v:
                    v ^= b
            if v:
                cur_basis.append(v)
                cur_basis.sort(reverse=True)
        p2_specs = []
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
                    if len(cur_basis) == rk_p1_e4:
                        break
            if len(cur_basis) == rk_p1_e4:
                break
        assert len(p2_specs) == expected_p2_bits

    obs_p2 = [trace_row(s, beta) for (s, beta) in p2_specs]
    assert f2_rank_ints(obs_local + obs_p1 + obs_p2) == rk_p1_e4
    assert f2_rank_ints(obs_local + obs_p1 + obs_p2 + obs_e4) == rk_p1_e4

    # 6. Full 4-cycle span proof: all 32 erased bits lie in span(local + P1 + P2)
    full_combos = f2_solve_combinations(obs_local + obs_p1 + obs_p2, obs_e4)
    assert len(full_combos) == 32

    # 7. Bit-exact random codeword verification (both Phase-1-only and full 4-cycle)
    rng = random.Random(seed)
    for _ in range(trials):
        msg = [rng.randrange(256) for _ in range(30)]
        cw = [0] * 51
        for fi in range(30):
            mv = msg[fi]
            if mv:
                gr = G[fi]
                for c in range(51):
                    if gr[c]:
                        cw[c] ^= gf.mul(mv, gr[c])

        # Verify H * cw == 0
        for row in H:
            acc = 0
            for c in range(51):
                if row[c] and cw[c]:
                    acc ^= gf.mul(row[c], cw[c])
            assert acc == 0

        obs_bits = []
        for s in local_shards:
            val = cw[s]
            for k in range(8):
                obs_bits.append((val >> k) & 1)
        for s, beta in p1_specs:
            obs_bits.append(gf.trace(gf.mul(beta, cw[s])))
        obs_p1_int = 0
        for idx, b in enumerate(obs_bits):
            if b:
                obs_p1_int |= (1 << idx)

        # Phase-1-only recovery of target_idx
        rec_t = 0
        for k in range(8):
            if bin(obs_p1_int & p1_combos[k]).count("1") & 1:
                rec_t |= (1 << k)
        assert rec_t == cw[target_idx]

        # Append P2 bits and recover all 4 erased shards
        base_len = len(obs_bits)
        obs_all_int = obs_p1_int
        for off, (s, beta) in enumerate(p2_specs):
            if gf.trace(gf.mul(beta, cw[s])):
                obs_all_int |= (1 << (base_len + off))

        for ei, e in enumerate(erased4):
            rec_e = 0
            for k in range(8):
                if bin(obs_all_int & full_combos[ei * 8 + k]).count("1") & 1:
                    rec_e |= (1 << k)
            assert rec_e == cw[e]

    return {
        "rk_local": rk_local,
        "rk_p1": rk_p1,
        "rk_p1_e4": rk_p1_e4,
        "p1_wan_bits": len(p1_specs),
        "p2_wan_bits": len(p2_specs),
        "total_4c_wan_bits": len(p1_specs) + len(p2_specs),
        "trials_passed": trials,
    }


# ============================================================================
# 5. Independent Counting Bound & Exhaustive 65,536-Coset / 65,535-Subspace Check
# ============================================================================

def verify_bounds_and_full_symbol_min(gf: GF256, H, col_d: int):
    erased4 = [0, col_d, 17, 17 + col_d]
    target = 0
    other_erased = [col_d, 17, 17 + col_d]

    # Row-reduce H on the 3 non-target erased columns
    A = [row[:] for row in H]
    used = 0
    for col in other_erased:
        piv = next(r for r in range(used, len(A)) if A[r][col] != 0)
        A[used], A[piv] = A[piv], A[used]
        invp = gf.inv(A[used][col])
        A[used] = [gf.mul(x, invp) for x in A[used]]
        for r in range(len(A)):
            if r != used and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][c] ^ gf.mul(fac, A[used][c]) for c in range(51)]
        used += 1
    rem = A[used:]
    piv = next(r for r in range(len(rem)) if rem[r][target] != 0)
    rem[0], rem[piv] = rem[piv], rem[0]
    invp = gf.inv(rem[0][target])
    rem[0] = [gf.mul(x, invp) for x in rem[0]]
    for r in range(1, len(rem)):
        fac = rem[r][target]
        if fac:
            rem[r] = [rem[r][c] ^ gf.mul(fac, rem[0][c]) for c in range(51)]

    def rdiff(row):
        return [row[17 + j] ^ row[34 + j] for j in range(17)]

    d0 = rdiff(rem[0])
    bvecs = []
    for row in rem[1:]:
        rv = rdiff(row)
        if any(rv) and gf_rank(gf, bvecs + [rv]) > len(bvecs):
            bvecs.append(rv)
    assert len(bvecs) == 2

    # Exhaustively enumerate all 65,536 coset vectors d0 + c0*b0 + c1*b1
    b0, b1 = bvecs[0], bvecs[1]
    min_wt = 18
    max_zeros_coset = -1
    min_wt_count = 0
    for c0 in range(256):
        m0 = gf.mul_tbl[c0]
        base = [d0[j] ^ m0[b0[j]] for j in range(17)]
        for c1 in range(256):
            m1 = gf.mul_tbl[c1]
            wt = 0
            for j in range(17):
                if base[j] ^ m1[b1[j]]:
                    wt += 1
            if wt < min_wt:
                min_wt = wt
                min_wt_count = 1
            elif wt == min_wt:
                min_wt_count += 1
            z = 17 - wt
            if z > max_zeros_coset:
                max_zeros_coset = z

    # Also check ALL 65,535 nonzero vectors in the linear span {c0*b0 + c1*b1}
    # AND all 255 * 65,536 coset multiples a*d0 + c0*b0 + c1*b1 (scaling by a != 0 preserves zero pattern!)
    max_zeros_subspace = -1
    for c0 in range(256):
        m0 = gf.mul_tbl[c0]
        for c1 in range(256):
            if c0 == 0 and c1 == 0:
                continue
            m1 = gf.mul_tbl[c1]
            z = 0
            for j in range(17):
                if (m0[b0[j]] ^ m1[b1[j]]) == 0:
                    z += 1
            if z > max_zeros_subspace:
                max_zeros_subspace = z

    assert min_wt == 15 and min_wt_count == 136
    assert max_zeros_coset == 2 and max_zeros_subspace <= 2
    max_zeros = max(max_zeros_coset, max_zeros_subspace)

    def counting_lb(num_cols: int, max_z: int) -> int:
        rhs = max_z * 255
        best = 8 * num_cols
        for b_low in range(9):
            for c_low in range(num_cols + 1):
                c_hi = num_cols - c_low
                b_hi = min(8, b_low + 1)
                lhs = c_low * ((1 << (8 - b_low)) - 1) + c_hi * ((1 << (8 - b_hi)) - 1)
                if lhs <= rhs:
                    best = min(best, c_low * b_low + c_hi * b_hi)
        return best

    lb_p1 = counting_lb(17, max_zeros)
    lb_u15 = counting_lb(15, max_zeros)
    assert lb_p1 == 53 and lb_u15 == 44 and lb_u15 + 16 == 60
    return {
        "exact_min_2g_symbols": min_wt,
        "exact_min_2g_bits": 8 * min_wt,
        "min_wt_count": min_wt_count,
        "max_zeros_all_nonzero": max_zeros,
        "p1_lb_f2_linear_bits": lb_p1,
        "untouched_15_lb_bits": lb_u15,
        "twostage_4c_lb_bits": lb_u15 + 16,
    }


# ============================================================================
# 6. Full Order-816 Automorphism Group Verification on All 1,632 Pairs
# ============================================================================

def verify_automorphism_group_816(gf: GF256, H, G, basis_cws, U, g, d1_dual, d3_dual, col_d1, col_d3):
    u_to_idx = {u: i for i, u in enumerate(U)}
    perm_inv = [u_to_idx[gf.inv(x)] for x in U]
    perm_phi = [u_to_idx[gf.inv(gf.mul(x, x))] for x in U]

    def in_rowspace(vec):
        return gf_rank(gf, H + [vec]) == 21

    # Check generators preserve RowSpace(H):
    # (a) U-shift by g (order 17)
    perm_g = [u_to_idx[gf.mul(g, x)] for x in U]
    for row in H:
        nr = [0] * 51
        for r in range(3):
            for j in range(17):
                nr[r * 17 + perm_g[j]] = row[r * 17 + j]
        assert in_rowspace(nr)

    # (b) All 6 S_3 row permutations (even pure, odd + x -> x^{-1})
    for rperm in permutations([0, 1, 2]):
        invs = sum(1 for a in range(3) for b in range(a + 1, 3) if rperm[a] > rperm[b])
        cperm = list(range(17)) if (invs % 2 == 0) else perm_inv
        for row in H:
            nr = [0] * 51
            for r in range(3):
                for j in range(17):
                    nr[rperm[r] * 17 + cperm[j]] = row[r * 17 + j]
            assert in_rowspace(nr)

    # (c) Frobenius-inversion Phi: v'_{i, x^{-2}} = (v_{i, x})^2 (order 8)
    for row in H:
        nr = [0] * 51
        for r in range(3):
            for j in range(17):
                v = row[r * 17 + j]
                nr[r * 17 + perm_phi[j]] = gf.mul(v, v)
        assert in_rowspace(nr)

    # Precompute all 17 U-shift perms, 6 S_3 (rperm, cperm), and 8 Phi powers
    u_perms = [[u_to_idx[gf.mul(gf.pow(g, k), x)] for x in U] for k in range(17)]
    s3_actions = []
    for rperm in permutations([0, 1, 2]):
        invs = sum(1 for a in range(3) for b in range(a + 1, 3) if rperm[a] > rperm[b])
        cperm = list(range(17)) if (invs % 2 == 0) else perm_inv
        s3_actions.append((rperm, cperm))
    phi_perms = [list(range(17))]
    for _ in range(7):
        prev = phi_perms[-1]
        phi_perms.append([perm_phi[j] for j in prev])
    # Verify Phi^8 == identity
    assert [perm_phi[j] for j in phi_perms[7]] == list(range(17))

    # Build the complete universe of 408 * 4 = 1,632 (4-cycle, target) pairs
    all_pairs = set()
    for r1, r2 in combinations(range(3), 2):
        for j1, j2 in combinations(range(17), 2):
            e4 = tuple(sorted([r1 * 17 + j1, r1 * 17 + j2, r2 * 17 + j1, r2 * 17 + j2]))
            for tgt in e4:
                all_pairs.add((e4, tgt))
    assert len(all_pairs) == 1632

    def act_pair(e4, tgt, u_k, s3_idx, phi_p):
        rperm, cperm = s3_actions[s3_idx]
        up = u_perms[u_k]
        pp = phi_perms[phi_p]

        def map_shard(s):
            r, j = s // 17, s % 17
            # Apply Phi^phi_p, then S_3, then U-shift
            j1 = pp[j]
            r2 = rperm[r]
            j2 = cperm[j1]
            j3 = up[j2]
            return r2 * 17 + j3

        new_e4 = tuple(sorted(map_shard(s) for s in e4))
        new_tgt = map_shard(tgt)
        return (new_e4, new_tgt)

    start_d1 = (tuple(sorted([0, col_d1, 17, 17 + col_d1])), 0)
    start_d3 = (tuple(sorted([0, col_d3, 17, 17 + col_d3])), 0)

    orbit_d1 = set()
    orbit_d3 = set()
    for u_k in range(17):
        for s3_idx in range(6):
            for phi_p in range(8):
                orbit_d1.add(act_pair(start_d1[0], start_d1[1], u_k, s3_idx, phi_p))
                orbit_d3.add(act_pair(start_d3[0], start_d3[1], u_k, s3_idx, phi_p))

    assert len(orbit_d1) == 816, f"Expected 816, got {len(orbit_d1)}"
    assert len(orbit_d3) == 816, f"Expected 816, got {len(orbit_d3)}"
    assert orbit_d1.isdisjoint(orbit_d3)
    assert (orbit_d1 | orbit_d3) == all_pairs

    # Transport dual_51 by (u_k, s3_idx, phi_p) and verify bit-exact recovery on 24 diverse samples
    # covering ALL 3 row pairs, ALL 8 Phi powers, ALL 4 targets, and BOTH d=1 and d=3!
    def transport_dual(dual_in, u_k, s3_idx, phi_p):
        rperm, cperm = s3_actions[s3_idx]
        up = u_perms[u_k]
        pp = phi_perms[phi_p]
        dual_out = [[0] * 51 for _ in range(8)]
        for t in range(8):
            for r in range(3):
                for j in range(17):
                    v = dual_in[t][r * 17 + j]
                    for _ in range(phi_p):
                        v = gf.mul(v, v)
                    j1 = pp[j]
                    r2 = rperm[r]
                    j2 = cperm[j1]
                    j3 = up[j2]
                    dual_out[t][r2 * 17 + j3] = v
        return dual_out

    rng = random.Random(20261221)
    sample_specs = []
    # Explicit sweep of all 8 Phi powers across all 3 row pairs (both d=1 and d=3)
    for phi_p in range(8):
        s3_idx = phi_p % 6
        u_k = (3 * phi_p + 1) % 17
        sample_specs.append(("d1", d1_dual, start_d1, u_k, s3_idx, phi_p))
        sample_specs.append(("d3", d3_dual, start_d3, (u_k + 5) % 17, (s3_idx + 1) % 6, phi_p))
    # Plus 8 additional random group elements
    for _ in range(4):
        sample_specs.append(("d1", d1_dual, start_d1, rng.randrange(17), rng.randrange(6), rng.randrange(8)))
        sample_specs.append(("d3", d3_dual, start_d3, rng.randrange(17), rng.randrange(6), rng.randrange(8)))

    seen_row_pairs = set()
    seen_phi_powers = set()
    for idx, (tag, base_dual, start_pair, u_k, s3_idx, phi_p) in enumerate(sample_specs):
        new_e4, new_tgt = act_pair(start_pair[0], start_pair[1], u_k, s3_idx, phi_p)
        td = transport_dual(base_dual, u_k, s3_idx, phi_p)
        local_row = new_tgt // 17
        seen_row_pairs.add(tuple(sorted({e // 17 for e in new_e4})))
        seen_phi_powers.add(phi_p)
        verify_dual_and_4cycle(
            gf, H, G, basis_cws, list(new_e4), local_row=local_row, target_idx=new_tgt,
            dual_51=td, expected_p1_bits=60, expected_p2_bits=8,
            p2_specs_given=None, trials=4, seed=90000 + idx
        )

    assert seen_row_pairs == {(0, 1), (0, 2), (1, 2)}
    assert seen_phi_powers == set(range(8))
    return {
        "group_order": 816,
        "orbit_d1_size": len(orbit_d1),
        "orbit_d3_size": len(orbit_d3),
        "total_pairs_covered": len(orbit_d1 | orbit_d3),
        "transported_samples_verified": len(sample_specs),
        "row_pairs_tested": sorted(list(seen_row_pairs)),
        "phi_powers_tested": sorted(list(seen_phi_powers)),
    }


def main():
    t0 = time.time()
    base_dir = Path(__file__).resolve().parent
    receipt_path = base_dir / "normone_all_8_orbits_receipt.json"
    with open(receipt_path) as f:
        receipt = json.load(f)

    gf = GF256(0x11d)
    U, g, omega, H, G, basis_cws = construct_normone_t3x17(gf)
    assert U == receipt["subgroup_U_sorted"]
    assert g == receipt["generator_g"]
    assert omega == receipt["omega"]

    print("=" * 96)
    print("STANDALONE INDEPENDENT VERIFIER: NORM-ONE T_{3x17}(1, 1, 2) OVER GF(256)[0x11d] (60b / 68b)")
    print("Zero local imports | Pure Python stdlib | Reconstructed from first principles")
    print("=" * 96)
    print("[PASS] 1. Code reconstruction: rank(H)=21, rank(G)=30, H*G^T=0, RowSpace(H_sym)==RowSpace(H_r2z)")

    # Verify both independent semilinear orbit representatives (d=1 QR and d=3 QNR)
    w_d1 = receipt["witnesses"]["d1_qr"]
    w_d3 = receipt["witnesses"]["d3_qnr"]

    res_d1 = verify_dual_and_4cycle(
        gf, H, G, basis_cws, w_d1["erased_4cycle"], local_row=0, target_idx=w_d1["target_idx"],
        dual_51=w_d1["dual_51"], expected_p1_bits=60, expected_p2_bits=8,
        p2_specs_given=w_d1["p2_specs"], trials=32, seed=202601
    )
    res_d3 = verify_dual_and_4cycle(
        gf, H, G, basis_cws, w_d3["erased_4cycle"], local_row=0, target_idx=w_d3["target_idx"],
        dual_51=w_d3["dual_51"], expected_p1_bits=60, expected_p2_bits=8,
        p2_specs_given=w_d3["p2_specs"], trials=32, seed=202603
    )
    print(
        f"[PASS] 2. Witness d=1 (QR, pair {w_d1['rep_cols']}): RowSpace(H) OK | "
        f"P1={res_d1['p1_wan_bits']}b (S1=0b, S2=60b) | P1-only span OK | "
        f"4C={res_d1['total_4c_wan_bits']}b (+{res_d1['p2_wan_bits']}b) | "
        f"32/32 random trials bit-exact"
    )
    print(
        f"[PASS] 3. Witness d=3 (QNR, pair {w_d3['rep_cols']}): RowSpace(H) OK | "
        f"P1={res_d3['p1_wan_bits']}b (S1=0b, S2=60b) | P1-only span OK | "
        f"4C={res_d3['total_4c_wan_bits']}b (+{res_d3['p2_wan_bits']}b) | "
        f"32/32 random trials bit-exact"
    )

    # Verify counting bounds & exhaustive 65,536-coset / 65,535-subspace check on both d=1 and d=3
    b_d1 = verify_bounds_and_full_symbol_min(gf, H, w_d1["rep_cols"][1])
    b_d3 = verify_bounds_and_full_symbol_min(gf, H, w_d3["rep_cols"][1])
    print(
        f"[PASS] 4. Exhaustive 65,536 coset vectors (and 65,535 nonzero homogeneous subspace vectors) (d=1 & d=3): "
        f"max_zeros={b_d1['max_zeros_all_nonzero']} | exact_2g_min={b_d1['exact_min_2g_bits']}b (15 remote sym) | "
        f"P1 F_2-linear LB={b_d1['p1_lb_f2_linear_bits']}b (53<=P1<=60) | "
        f"2-stage 4C LB={b_d1['twostage_4c_lb_bits']}b (60<=4C<=68)"
    )
    assert b_d1 == b_d3

    # Verify full order-816 automorphism group & 1,632/1,632 coverage + 24 transported bit-exact checks
    auto_res = verify_automorphism_group_816(
        gf, H, G, basis_cws, U, g,
        w_d1["dual_51"], w_d3["dual_51"],
        w_d1["rep_cols"][1], w_d3["rep_cols"][1],
    )
    print(
        f"[PASS] 5. Full automorphism group |G|={auto_res['group_order']}: "
        f"orbits {auto_res['orbit_d1_size']} + {auto_res['orbit_d3_size']} = "
        f"{auto_res['total_pairs_covered']}/1632 (4-cycle, target) pairs | "
        f"{auto_res['transported_samples_verified']}/24 transported bit-exact checks "
        f"(all 3 row pairs, all 8 Phi powers) PASS"
    )

    elapsed = time.time() - t0
    print("=" * 96)
    print(f"ALL INDEPENDENT VERIFICATION CHECKS PASSED in {elapsed:.2f}s.")
    print("=" * 96)


if __name__ == "__main__":
    main()
