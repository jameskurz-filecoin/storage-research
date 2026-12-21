#!/usr/bin/env python3
"""
Exact GF(2^8) Reed-Solomon Trace-Repair Optimizer & Verifier.

Computes and verifies:
1. Exact Guruswami-Wootters / Dau-Milenkovic counting lower bounds and MSR
   cut-set bounds for [n, k] RS codes over GF(2^8) and GF(16).
2. Exact exhaustive optimum on small-field verification cases over GF(16):
   RS(6,4), RS(8,6), RS(16,14), plus optimizer checks on RS(9,6), RS(14,10), RS(16,12).
3. Exact binary-linear-system solver (Berman-Buzaglo-Dor-Shany-Tamo 2021/2022
   subspace-polynomial construction) for arbitrary F_2-subspaces U_d subset GF(2^8),
   applied directly to:
   - Subfield/subspace-aligned RS codes (A subset GF(16) or U_5),
   - Deployed Intel ISA-L Cauchy RS matrices (gf_gen_cauchy1_matrix, evaluated on
     {0, 1, ..., n-1} subset U_{ceil(log2 n)} with ZERO change to on-disk shards!),
   - Deployed Intel ISA-L Vandermonde RS matrices (gf_gen_rs_matrix),
   followed by coordinate-descent refinement over all m*(r-1) free dual variables.
4. Full bit-exact end-to-end encode -> trace-extract -> decode verification across
   all n failure positions for RS(10,6), RS(12,9), RS(14,10), RS(14,12),
   RS(16,12), and RS(20,16) over GF(256) (poly 0x11d).
"""

import json
import math
import os
import random
import time


# ============================================================================
# GF(2^m) Exact Arithmetic
# ============================================================================

class GF2m:
    def __init__(self, m: int, poly: int):
        self.m = m
        self.q = 1 << m
        self.poly = poly
        self.exp = [0] * (2 * self.q)
        self.log = [0] * self.q
        self.mul_tbl = [[0] * self.q for _ in range(self.q)]
        self.inv_tbl = [0] * self.q

        for a in range(self.q):
            for b in range(self.q):
                res = 0
                aa, bb = a, b
                while bb:
                    if bb & 1:
                        res ^= aa
                    aa <<= 1
                    if aa & self.q:
                        aa ^= poly
                    bb >>= 1
                self.mul_tbl[a][b] = res

        prim = None
        for g in range(2, self.q):
            x = 1
            seen = set()
            for _ in range(self.q - 1):
                seen.add(x)
                x = self.mul_tbl[x][g]
            if len(seen) == self.q - 1:
                prim = g
                break
        assert prim is not None
        self.prim = prim

        x = 1
        for i in range(self.q - 1):
            self.exp[i] = x
            self.exp[i + self.q - 1] = x
            self.log[x] = i
            x = self.mul_tbl[x][prim]
        self.inv_tbl[0] = 0
        for a in range(1, self.q):
            self.inv_tbl[a] = self.exp[(self.q - 1) - self.log[a]]

        # Absolute trace Tr_{GF(2^m)/GF(2)}(x) = sum_{i=0}^{m-1} x^{2^i}
        self.tr = [0] * self.q
        for a in range(self.q):
            s = 0
            cur = a
            for _ in range(m):
                s ^= cur
                cur = self.mul_tbl[cur][cur]
            assert s in (0, 1)
            self.tr[a] = s

        # Subfield GF(2^(m/2)) if m even
        self.subfield = []
        if m % 2 == 0:
            sub_q = 1 << (m // 2)
            for a in range(self.q):
                if a == 0 or self.pow(a, sub_q - 1) == 1:
                    self.subfield.append(a)
            assert len(self.subfield) == sub_q

    def mul(self, a: int, b: int) -> int:
        return self.mul_tbl[a][b]

    def inv(self, a: int) -> int:
        assert a != 0
        return self.inv_tbl[a]

    def div(self, a: int, b: int) -> int:
        assert b != 0
        return 0 if a == 0 else self.mul_tbl[a][self.inv_tbl[b]]

    def pow(self, a: int, e: int) -> int:
        if e == 0:
            return 1
        if a == 0:
            return 0
        return self.exp[(self.log[a] * e) % (self.q - 1)]

    def trace(self, a: int) -> int:
        return self.tr[a]

    def dual_basis(self, basis):
        m = self.m
        assert len(basis) == m
        mat = []
        for i in range(m):
            row = 0
            for k in range(m):
                if self.tr[self.mul_tbl[basis[i]][1 << k]]:
                    row |= (1 << k)
            mat.append(row)
        inv = [1 << i for i in range(m)]
        for col in range(m):
            piv = next(r for r in range(col, m) if (mat[r] >> col) & 1)
            mat[col], mat[piv] = mat[piv], mat[col]
            inv[col], inv[piv] = inv[piv], inv[col]
            for r in range(m):
                if r != col and ((mat[r] >> col) & 1):
                    mat[r] ^= mat[col]
                    inv[r] ^= inv[col]
        dual = []
        for j in range(m):
            dj = 0
            for k in range(m):
                if (inv[k] >> j) & 1:
                    dj |= (1 << k)
            dual.append(dj)
        for i in range(m):
            for j in range(m):
                assert self.tr[self.mul_tbl[basis[i]][dual[j]]] == (1 if i == j else 0)
        return dual


def f2_rank(vals) -> int:
    basis = []
    for v in vals:
        x = v
        for b in basis:
            if x ^ b < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def f2_nullspace(rows, num_vars: int):
    """Exact nullspace basis of a binary matrix given as list of int bitmasks."""
    mat = rows[:]
    piv_cols = []
    r_idx = 0
    for col in range(num_vars):
        piv = None
        for r in range(r_idx, len(mat)):
            if (mat[r] >> col) & 1:
                piv = r
                break
        if piv is None:
            continue
        mat[r_idx], mat[piv] = mat[piv], mat[r_idx]
        for r in range(len(mat)):
            if r != r_idx and ((mat[r] >> col) & 1):
                mat[r] ^= mat[r_idx]
        piv_cols.append(col)
        r_idx += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(num_vars) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = 1 << fc
        for i, pc in enumerate(piv_cols):
            if (mat[i] >> fc) & 1:
                vec |= (1 << pc)
        basis.append(vec)
    # Verify
    for v in basis:
        for row in rows:
            assert (bin(row & v).count("1") & 1) == 0
    return basis


# ============================================================================
# Lower Bounds (Guruswami-Wootters / Dau-Milenkovic & MSR Cut-Set)
# ============================================================================

def gw_lower_bound(n: int, k: int, ell: int) -> int:
    r = n - k
    rhs = ((1 << ell) - 1) * (r - 1)
    h_cnt = n - 1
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


def msr_cut_set_bound(n: int, k: int, ell: int) -> int:
    return math.ceil((n - 1) * ell / (n - k))


# ============================================================================
# Matrix / GRS Dual Construction
# ============================================================================

def gf_mat_inv(gf: GF2m, mat):
    n = len(mat)
    A = [row[:] for row in mat]
    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        I[col], I[piv] = I[piv], I[col]
        invp = gf.inv(A[col][col])
        for c in range(n):
            A[col][c] = gf.mul(A[col][c], invp)
            I[col][c] = gf.mul(I[col][c], invp)
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                for c in range(n):
                    A[r][c] ^= gf.mul(fac, A[col][c])
                    I[r][c] ^= gf.mul(fac, I[col][c])
    return I


def gf_mat_mul(gf: GF2m, A, B):
    m, p, n = len(A), len(B), len(B[0])
    out = [[0] * n for _ in range(m)]
    for i in range(m):
        for t in range(p):
            a = A[i][t]
            if a:
                for j in range(n):
                    if B[t][j]:
                        out[i][j] ^= gf.mul(a, B[t][j])
    return out


def grs_parity_check(gf: GF2m, eval_pts, r: int, col_mults=None):
    n = len(eval_pts)
    if col_mults is None:
        col_mults = []
        for j in range(n):
            prod = 1
            for l in range(n):
                if l != j:
                    prod = gf.mul(prod, eval_pts[j] ^ eval_pts[l])
            col_mults.append(gf.inv(prod))
    H = [[0] * n for _ in range(r)]
    for j in range(n):
        xp = 1
        for deg in range(r):
            H[deg][j] = gf.mul(col_mults[j], xp)
            xp = gf.mul(xp, eval_pts[j])
    return H, col_mults


def isal_cauchy_parity_check(gf: GF2m, n: int, k: int):
    """
    Exact Intel ISA-L gf_gen_cauchy1_matrix(a, n, k):
      H = [P | I_r], P[i][j] = 1 / ((k + i) ^ j) for i=0..r-1, j=0..k-1.
    Also returns its exact GRS representation (eval_pts=[0..n-1], col_mults).
    """
    r = n - k
    H = [[0] * n for _ in range(r)]
    for i in range(r):
        for j in range(k):
            H[i][j] = gf.inv((k + i) ^ j)
        H[i][k + i] = 1

    # Exact GRS column multipliers:
    # A(x) = prod_{i=0}^{r-1} (x + (k+i))
    # v_j = 1 / A(j) for j < k, v_{k+i} = 1 / A'(k+i) for i < r
    eval_pts = list(range(n))
    col_mults = []
    for j in range(k):
        prod = 1
        for i in range(r):
            prod = gf.mul(prod, j ^ (k + i))
        col_mults.append(gf.inv(prod))
    for i in range(r):
        prod = 1
        for t in range(r):
            if t != i:
                prod = gf.mul(prod, (k + i) ^ (k + t))
        col_mults.append(gf.inv(prod))

    # Sanity check: GRS(eval_pts, r, col_mults) spans the EXACT same row space as H!
    H_grs, _ = grs_parity_check(gf, eval_pts, r, col_mults)
    # Verify every row of H_grs is in rowspace(H) by checking H_grs * G^T == 0
    # where G = [I_k | P^T]
    for deg in range(r):
        for j in range(k):
            s = H_grs[deg][j]
            for i in range(r):
                s ^= gf.mul(H_grs[deg][k + i], H[i][j])
            assert s == 0, "ISA-L Cauchy GRS equivalence check failed!"
    return H, eval_pts, col_mults


def isal_vandermonde_parity_check(gf: GF2m, n: int, k: int):
    r = n - k
    eval_pts = [0] + [gf.pow(gf.prim, i) for i in range(n - 1)]
    V = [[gf.pow(eval_pts[i], j) if j > 0 else 1 for j in range(k)] for i in range(n)]
    Vk_inv = gf_mat_inv(gf, V[:k])
    G = gf_mat_mul(gf, V, Vk_inv)
    H = [[0] * n for _ in range(r)]
    for i in range(r):
        for j in range(k):
            H[i][j] = G[k + i][j]
        H[i][k + i] = 1
    return H, eval_pts


def check_dual_scheme(gf: GF2m, H, erased_idx: int, dual_rows):
    n = len(H[0])
    m = gf.m
    if f2_rank([dual_rows[t][erased_idx] for t in range(m)]) != m:
        return None
    per_helper = []
    total = 0
    for j in range(n):
        if j == erased_idx:
            per_helper.append(0)
        else:
            b = f2_rank([dual_rows[t][j] for t in range(m)])
            per_helper.append(b)
            total += b
    return total, per_helper


def verify_end_to_end_repair(gf: GF2m, H, erased_idx: int, dual_rows, trials: int = 16):
    r = len(H)
    n = len(H[0])
    k = n - r
    m = gf.m

    # RREF of H to get generator G of ker(H)
    A = [row[:] for row in H]
    piv_cols = []
    row_idx = 0
    for col in range(n):
        piv = next((rr for rr in range(row_idx, r) if A[rr][col] != 0), None)
        if piv is None:
            continue
        A[row_idx], A[piv] = A[piv], A[row_idx]
        invp = gf.inv(A[row_idx][col])
        for c in range(n):
            A[row_idx][c] = gf.mul(A[row_idx][c], invp)
        for rr in range(r):
            if rr != row_idx and A[rr][col] != 0:
                fac = A[rr][col]
                for c in range(n):
                    A[rr][c] ^= gf.mul(fac, A[row_idx][c])
        piv_cols.append(col)
        row_idx += 1
    free_cols = [c for c in range(n) if c not in piv_cols]
    G = [[0] * n for _ in range(k)]
    for fi, fc in enumerate(free_cols):
        G[fi][fc] = 1
        for pi, pc in enumerate(piv_cols):
            G[fi][pc] = A[pi][fc]

    # Check dual_rows are actually orthogonal to G (in C^perp!)
    for t in range(m):
        for fi in range(k):
            s = 0
            for j in range(n):
                s ^= gf.mul(dual_rows[t][j], G[fi][j])
            assert s == 0, "Dual codeword not orthogonal to code!"

    # Helper bases & linear combinations
    helper_bases = {}
    helper_combos = {}
    for j in range(n):
        if j == erased_idx:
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

    db = gf.dual_basis([dual_rows[t][erased_idx] for t in range(m)])
    rng = random.Random(9991 + erased_idx)
    for _ in range(trials):
        msg = [rng.randrange(gf.q) for _ in range(k)]
        cw = [0] * n
        for fi in range(k):
            if msg[fi]:
                for j in range(n):
                    cw[j] ^= gf.mul(msg[fi], G[fi][j])
        sent = {j: [gf.trace(gf.mul(beta, cw[j])) for beta in helper_bases[j]]
                for j in range(n) if j != erased_idx}
        rec = 0
        for t in range(m):
            tv = 0
            for j in range(n):
                if j == erased_idx:
                    continue
                mask = helper_combos[j][t]
                sb = sent[j]
                for bi in range(len(sb)):
                    if (mask >> bi) & 1:
                        tv ^= sb[bi]
            if tv:
                rec ^= db[t]
        assert rec == cw[erased_idx]
    return True


# ============================================================================
# EXACT Berman-Buzaglo-Dor-Shany-Tamo Linearized-Polynomial Solver
# Works on ANY F_2-subspace U_d subset GF(2^m): INCLUDING Intel ISA-L Cauchy!
# ============================================================================

def solve_berman_subspace_scheme(gf: GF2m, eval_pts, col_mults, r: int,
                                 erased_idx: int, target_b: int,
                                 max_tries: int = 80, seed: int = 7):
    """
    Find m linearized polynomials Q_t(y) = sum_{i=0}^{s} c_{t,i} y^{2^i}
    (with 2^s <= r, so deg(Q_t(y)/y) = 2^s - 1 < r) such that:
      - Letting U = span_{F_2}{a_j ^ a* : j != erased_idx}, Q_t(U) subset S
        for a target_b-dimensional subspace S subset GF(2^m),
      - {c_{t,0} : t = 0..m-1} spans GF(2^m) (full rank m at erased_idx!).

    Then p_t(x) = Q_t(x ^ a*) / (x ^ a*) has deg < r, p_t(a*) = c_{t,0},
    and for EVERY helper j, p_t(a_j) in (a_j ^ a*)^{-1} S => rank <= target_b!
    """
    m = gf.m
    s = r.bit_length() - 1  # max s with 2^s <= r
    num_terms = s + 1       # terms y^1, y^2, ..., y^{2^s}
    num_vars = num_terms * m

    a_star = eval_pts[erased_idx]
    # Compute F_2-basis of U = span{a_j ^ a*}
    u_basis = []
    for j, a in enumerate(eval_pts):
        if j == erased_idx:
            continue
        diff = a ^ a_star
        if f2_rank(u_basis + [diff]) > len(u_basis):
            u_basis.append(diff)
    d = len(u_basis)
    # Check dimension count: num_vars - d * (m - target_b) >= m
    if num_vars - d * (m - target_b) < m:
        return None

    # Precompute for each basis element u in u_basis and each variable (term_i, bit_b):
    # val(u, term_i, bit_b) = (1 << bit_b) * u^{2^term_i}
    eval_table = []
    for u in u_basis:
        u_pows = [gf.pow(u, 1 << i) for i in range(num_terms)]
        row_vals = []
        for i in range(num_terms):
            for b in range(m):
                row_vals.append(gf.mul(1 << b, u_pows[i]))
        eval_table.append(row_vals)

    rng = random.Random(seed)
    codim = m - target_b

    # Try structured duals of S first (e.g., standard trace duals, subfield duals), then random
    candidate_annihilators = []
    # Standard coordinate projections (S = span{1<<0 .. 1<<(target_b-1)} => annihilate top codim bits)
    # Represent S^perp by codim linearly independent masks in F_2^m (using inner product Tr(alpha * y) == 0!)
    # Even simpler: dot product in standard bit representation!
    candidate_annihilators.append([1 << (m - 1 - c) for c in range(codim)])
    candidate_annihilators.append([1 << c for c in range(codim)])
    for _ in range(max_tries):
        ann = []
        while len(ann) < codim:
            v = rng.randrange(1, gf.q)
            if f2_rank(ann + [v]) > len(ann):
                ann.append(v)
        candidate_annihilators.append(ann)

    n = len(eval_pts)
    for ann in candidate_annihilators:
        # Build d * codim homogeneous linear equations in num_vars bits:
        # for each u in u_basis and each w in ann: <w, Q(u)>_2 = 0
        eqs = []
        for u_idx in range(d):
            rv = eval_table[u_idx]
            for w in ann:
                mask = 0
                for var_idx in range(num_vars):
                    if bin(rv[var_idx] & w).count("1") & 1:
                        mask |= (1 << var_idx)
                eqs.append(mask)
        null_basis = f2_nullspace(eqs, num_vars)
        if len(null_basis) < m:
            continue
        # Check if projection onto c_0 (first m bits) has rank m!
        c0_vals = [v & ((1 << m) - 1) for v in null_basis]
        if f2_rank(c0_vals) < m:
            continue
        # Select m basis vectors whose c0 values are linearly independent!
        chosen = []
        chosen_c0 = []
        for v, c0 in zip(null_basis, c0_vals):
            if f2_rank(chosen_c0 + [c0]) > len(chosen_c0):
                chosen.append(v)
                chosen_c0.append(c0)
                if len(chosen) == m:
                    break
        assert len(chosen) == m
        # Build the m dual codewords directly:
        # At erased_idx: col_mults[erased_idx] * c_{t,0}
        # At j != erased_idx: col_mults[j] * Q_t(a_j ^ a*) / (a_j ^ a*)
        dual_rows = [[0] * n for _ in range(m)]
        for t, vec in enumerate(chosen):
            coeffs = [(vec >> (i * m)) & ((1 << m) - 1) for i in range(num_terms)]
            for j in range(n):
                if j == erased_idx:
                    val = coeffs[0]
                else:
                    y = eval_pts[j] ^ a_star
                    q_val = 0
                    yp = y
                    for i in range(num_terms):
                        if coeffs[i]:
                            q_val ^= gf.mul(coeffs[i], yp)
                        yp = gf.mul(yp, yp)
                    val = gf.div(q_val, y)
                dual_rows[t][j] = gf.mul(col_mults[j], val)
        return dual_rows
    return None


# ============================================================================
# General Matrix-Level Optimizer (Coordinate Descent over Free Variables)
# ============================================================================

def pivot_H_on_erased(gf: GF2m, H, erased_idx: int):
    r = len(H)
    n = len(H[0])
    A = [row[:] for row in H]
    piv = next(i for i in range(r) if A[i][erased_idx] != 0)
    A[0], A[piv] = A[piv], A[0]
    invp = gf.inv(A[0][erased_idx])
    for j in range(n):
        A[0][j] = gf.mul(A[0][j], invp)
    for i in range(1, r):
        fac = A[i][erased_idx]
        if fac:
            for j in range(n):
                A[i][j] ^= gf.mul(fac, A[0][j])
    return A


def optimize_general_H(gf: GF2m, H, erased_idx: int, init_duals=None,
                       restarts: int = 8, seed: int = 42):
    Hp = pivot_H_on_erased(gf, H, erased_idx)
    m = gf.m
    r = len(Hp)
    n = len(Hp[0])
    helpers = [j for j in range(n) if j != erased_idx]
    rng = random.Random(seed)
    mul_tbl = gf.mul_tbl
    base = [[mul_tbl[1 << t][Hp[0][j]] for j in range(n)] for t in range(m)]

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
        dual = [[0] * n for _ in range(m)]
        for t in range(m):
            for j in range(n):
                v = base[t][j]
                for u in range(r - 1):
                    c = C[t][u]
                    if c:
                        v ^= mul_tbl[c][Hp[u + 1][j]]
                dual[t][j] = v
        ranks = [0] * n
        tot = 0
        for j in helpers:
            rk = rank_col(dual, j)
            ranks[j] = rk
            tot += rk
        return tot, ranks, dual

    best_C = [[0] * (r - 1) for _ in range(m)]
    best_tot, best_ranks, best_dual = full_eval(best_C)

    # Naive k-helper seed (kills r-1 helpers completely)
    if r >= 2:
        chosen = helpers[:r - 1]
        M = [[Hp[u + 1][j] for u in range(r - 1)] for j in chosen]
        try:
            Minv = gf_mat_inv(gf, M)
            rhs = [Hp[0][j] for j in chosen]
            sol = [0] * (r - 1)
            for u in range(r - 1):
                s = 0
                for ii in range(r - 1):
                    s ^= mul_tbl[Minv[u][ii]][rhs[ii]]
                sol[u] = s
            C_naive = [[mul_tbl[1 << t][sol[u]] for u in range(r - 1)] for t in range(m)]
            tot, ranks, dual = full_eval(C_naive)
            if tot < best_tot:
                best_tot, best_ranks, best_dual, best_C = tot, ranks, dual, C_naive
        except (AssertionError, StopIteration):
            pass

    # Optional initial dual_rows seed
    if init_duals is not None:
        e_vals = [init_duals[t][erased_idx] for t in range(m)]
        if f2_rank(e_vals) == m:
            M_f2 = e_vals[:]
            T_f2 = [1 << t for t in range(m)]
            for col in range(m):
                piv = next(rr for rr in range(col, m) if (M_f2[rr] >> col) & 1)
                M_f2[col], M_f2[piv] = M_f2[piv], M_f2[col]
                T_f2[col], T_f2[piv] = T_f2[piv], T_f2[col]
                for rr in range(m):
                    if rr != col and ((M_f2[rr] >> col) & 1):
                        M_f2[rr] ^= M_f2[col]
                        T_f2[rr] ^= T_f2[col]
            norm_duals = [[0] * n for _ in range(m)]
            for t in range(m):
                for s in range(m):
                    if (T_f2[t] >> s) & 1:
                        for j in range(n):
                            norm_duals[t][j] ^= init_duals[s][j]
            sub_cols = []
            for j in helpers:
                cand = sub_cols + [j]
                if len(cand) <= r - 1:
                    tmp = [[Hp[u + 1][jj] for jj in cand] for u in range(r - 1)]
                    rk = 0
                    for cc in range(len(cand)):
                        piv = next((rr for rr in range(rk, r - 1) if tmp[rr][cc] != 0), None)
                        if piv is None:
                            continue
                        tmp[rk], tmp[piv] = tmp[piv], tmp[rk]
                        invp = gf.inv(tmp[rk][cc])
                        for rr in range(rk + 1, r - 1):
                            if tmp[rr][cc]:
                                fac = gf.mul(tmp[rr][cc], invp)
                                for c2 in range(cc, len(cand)):
                                    tmp[rr][c2] ^= gf.mul(fac, tmp[rk][c2])
                        rk += 1
                    if rk == len(cand):
                        sub_cols = cand
                        if len(sub_cols) == r - 1:
                            break
            if len(sub_cols) == r - 1:
                M_sub = [[Hp[u + 1][jj] for u in range(r - 1)] for jj in sub_cols]
                M_sub_inv = gf_mat_inv(gf, M_sub)
                C_init = [[0] * (r - 1) for _ in range(m)]
                for t in range(m):
                    rhs = [norm_duals[t][jj] ^ base[t][jj] for jj in sub_cols]
                    for u in range(r - 1):
                        s = 0
                        for ii in range(r - 1):
                            s ^= mul_tbl[M_sub_inv[u][ii]][rhs[ii]]
                        C_init[t][u] = s
                tot, ranks, dual = full_eval(C_init)
                if tot < best_tot:
                    best_tot, best_ranks, best_dual, best_C = tot, ranks, dual, C_init

    def coordinate_descent(C_start):
        C = [row[:] for row in C_start]
        tot, ranks, dual = full_eval(C)
        improved = True
        while improved:
            improved = False
            order = [(t, u) for t in range(m) for u in range(r - 1)]
            rng.shuffle(order)
            for t, u in order:
                old_c = C[t][u]
                h_u = Hp[u + 1]
                row_without = [dual[t][j] ^ mul_tbl[old_c][h_u[j]] for j in range(n)]
                other_basis = {}
                base_tot = 0
                for j in helpers:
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
                    base_tot += len(ob)
                best_local_c = old_c
                best_local_tot = tot
                for cand_c in range(gf.q):
                    cand_tot = base_tot
                    for j in helpers:
                        x = row_without[j] ^ mul_tbl[cand_c][h_u[j]]
                        for b in other_basis[j]:
                            if x ^ b < x:
                                x ^= b
                        if x:
                            cand_tot += 1
                            if cand_tot >= best_local_tot:
                                break
                    if cand_tot < best_local_tot:
                        best_local_tot = cand_tot
                        best_local_c = cand_c
                if best_local_c != old_c:
                    C[t][u] = best_local_c
                    for j in range(n):
                        dual[t][j] = row_without[j] ^ mul_tbl[best_local_c][h_u[j]]
                    tot = best_local_tot
                    improved = True
        tot, ranks, dual = full_eval(C)
        return tot, ranks, dual, C

    tot, ranks, dual, C_cd = coordinate_descent(best_C)
    if tot < best_tot:
        best_tot, best_ranks, best_dual, best_C = tot, ranks, dual, C_cd

    for rs in range(restarts):
        if rs == 0:
            C_cur = [row[:] for row in best_C]
            for _ in range(max(2, (m * (r - 1)) // 4)):
                C_cur[rng.randrange(m)][rng.randrange(r - 1)] = rng.randrange(gf.q)
        else:
            C_cur = [[rng.randrange(gf.q) for _ in range(r - 1)] for _ in range(m)]
        tot, ranks, dual, C_cd = coordinate_descent(C_cur)
        if tot < best_tot:
            best_tot, best_ranks, best_dual, best_C = tot, ranks, dual, C_cd

    return best_tot, best_ranks, best_dual, best_C


# ============================================================================
# Exact Exhaustive Search for Small Field GF(16) Verification Cases
# ============================================================================

def exhaustive_gf16_r2(n: int, eval_pts, erased_idx: int = 0):
    gf = GF2m(4, 0x13)
    H, _ = grs_parity_check(gf, eval_pts, 2)
    Hp = pivot_H_on_erased(gf, H, erased_idx)
    helpers = [j for j in range(n) if j != erased_idx]
    mul_tbl = gf.mul_tbl
    base = [[mul_tbl[1 << t][Hp[0][j]] for j in range(n)] for t in range(4)]
    h1 = Hp[1]
    row_opt = [[[base[t][j] ^ mul_tbl[c][h1[j]] for j in helpers] for c in range(16)] for t in range(4)]

    rk4 = [0] * (1 << 16)
    for v0 in range(16):
        for v1 in range(16):
            b1 = [v0] if v0 else []
            x = v1
            if b1 and (x ^ b1[0] < x):
                x ^= b1[0]
            if x:
                b1.append(x)
                b1.sort(reverse=True)
            for v2 in range(16):
                b2 = b1[:]
                x = v2
                for b in b2:
                    if x ^ b < x:
                        x ^= b
                if x:
                    b2.append(x)
                    b2.sort(reverse=True)
                base_idx = (v0 << 12) | (v1 << 8) | (v2 << 4)
                lb2 = len(b2)
                for v3 in range(16):
                    x = v3
                    for b in b2:
                        if x ^ b < x:
                            x ^= b
                    rk4[base_idx | v3] = lb2 + (1 if x else 0)

    best_tot = 4 * len(helpers)
    best_c = None
    nh = len(helpers)
    for c0 in range(16):
        r0 = row_opt[0][c0]
        for c1 in range(16):
            r1 = row_opt[1][c1]
            p01 = [(r0[idx] << 12) | (r1[idx] << 8) for idx in range(nh)]
            for c2 in range(16):
                r2 = row_opt[2][c2]
                p012 = [p01[idx] | (r2[idx] << 4) for idx in range(nh)]
                for c3 in range(16):
                    r3 = row_opt[3][c3]
                    tot = 0
                    for idx in range(nh):
                        tot += rk4[p012[idx] | r3[idx]]
                        if tot >= best_tot:
                            break
                    if tot < best_tot:
                        best_tot = tot
                        best_c = (c0, c1, c2, c3)
    return best_tot, best_c


def main():
    t0 = time.time()
    print("=" * 82)
    print("PART 1: EXACT SMALL-FIELD VERIFICATION OVER GF(16) (0x13)")
    print("=" * 82)
    gf16 = GF2m(4, 0x13)
    small_results = []
    for name, n, k, pts in [
        ("RS(6,4) GF(16) subspace", 6, 4, [0, 1, 2, 3, 4, 5]),
        ("RS(6,4) GF(16) prim-powers", 6, 4, [gf16.pow(2, i) for i in range(6)]),
        ("RS(8,6) GF(16) 3-dim subspace", 8, 6, list(range(8))),
        ("RS(16,14) GF(16) full-length", 16, 14, list(range(16))),
    ]:
        best_tot, _ = exhaustive_gf16_r2(n, pts, 0)
        naive = 4 * k
        gw = gw_lower_bound(n, k, 4)
        msr = msr_cut_set_bound(n, k, 4)
        sub_bw = 3 * (n - 1)
        print(f"{name:32s}: exact_opt={best_tot:2d} | GW_lb={gw:2d} | MSR_lb={msr:2d} | "
              f"subspace_poly={sub_bw:2d} | naive={naive:2d} | saved={100*(naive-best_tot)/naive:.1f}%")
        small_results.append({
            "name": name, "n": n, "k": k, "q": 16,
            "exact_opt_bits": best_tot, "gw_lb_bits": gw, "msr_lb_bits": msr,
            "subspace_poly_bits": sub_bw, "naive_bits": naive,
            "savings_pct": round(100 * (naive - best_tot) / naive, 2),
        })

    for name, n, k, pts in [
        ("RS(9,6) GF(16) subset", 9, 6, list(range(9))),
        ("RS(14,10) GF(16) subset", 14, 10, list(range(14))),
        ("RS(16,12) GF(16) full-length", 16, 12, list(range(16))),
    ]:
        H, cm = grs_parity_check(gf16, pts, n - k)
        # Try Berman solver for lowest feasible target_b
        init_duals = None
        for tb in range(1, 4):
            cand = solve_berman_subspace_scheme(gf16, pts, cm, n - k, 0, tb, seed=11)
            if cand is not None:
                init_duals = cand
                break
        sp_tot = check_dual_scheme(gf16, H, 0, init_duals)[0] if init_duals else 4 * k
        opt_tot, opt_ranks, opt_dual, _ = optimize_general_H(
            gf16, H, 0, init_duals=init_duals, restarts=16, seed=101
        )
        verify_end_to_end_repair(gf16, H, 0, opt_dual, trials=10)
        naive = 4 * k
        gw = gw_lower_bound(n, k, 4)
        msr = msr_cut_set_bound(n, k, 4)
        print(f"{name:32s}: opt={opt_tot:2d} (berman={sp_tot:2d}) | GW_lb={gw:2d} | MSR_lb={msr:2d} | "
              f"naive={naive:2d} | saved={100*(naive-opt_tot)/naive:.1f}% | helpers={opt_ranks}")
        small_results.append({
            "name": name, "n": n, "k": k, "q": 16,
            "opt_bits": opt_tot, "berman_bits": sp_tot,
            "gw_lb_bits": gw, "msr_lb_bits": msr, "naive_bits": naive,
            "savings_pct": round(100 * (naive - opt_tot) / naive, 2),
        })

    print("\n" + "=" * 82)
    print("PART 2: GF(256) OPERATOR REED-SOLOMON CODES (0x11d): ALL n FAILURE POSITIONS")
    print("Including ZERO-CHANGE Legacy Intel ISA-L Cauchy (gf_gen_cauchy1_matrix)!")
    print("=" * 82)
    gf256 = GF2m(8, 0x11d)
    sf16 = gf256.subfield
    gamma = next(x for x in range(1, 256) if x not in set(sf16))
    U5 = sf16 + [x ^ gamma for x in sf16]

    rs_cases = [
        ("RS(10,6)", 10, 6),
        ("RS(12,9)", 12, 9),
        ("RS(14,10)", 14, 10),
        ("RS(14,12)", 14, 12),
        ("RS(16,12)", 16, 12),
        ("RS(20,16)", 20, 16),
    ]

    rs_summary = []
    exported_schemes = {}

    for label, n, k in rs_cases:
        r = n - k
        naive = 8 * k
        gw = gw_lower_bound(n, k, 8)
        msr = msr_cut_set_bound(n, k, 8)

        # (A) Legacy Intel ISA-L Cauchy: EXACT on-disk format!
        H_cauchy, pts_c, cm_c = isal_cauchy_parity_check(gf256, n, k)
        # Solve Berman linearized system for EVERY erased position i* = 0..n-1!
        cauchy_all_pos = []
        cauchy_best_b = None
        cauchy_dual_pos0 = None
        for pos in range(n):
            berman_d = None
            for tb in range(1, 8):
                cand = solve_berman_subspace_scheme(gf256, pts_c, cm_c, r, pos, tb, seed=50 + pos)
                if cand is not None:
                    berman_d = cand
                    if pos == 0:
                        cauchy_best_b = tb
                    break
            if pos == 0:
                opt_c_tot, opt_c_ranks, opt_c_dual, _ = optimize_general_H(
                    gf256, H_cauchy, pos, init_duals=berman_d, restarts=8, seed=303
                )
                verify_end_to_end_repair(gf256, H_cauchy, pos, opt_c_dual, trials=12)
                cauchy_dual_pos0 = opt_c_dual
                cauchy_all_pos.append(opt_c_tot)
            else:
                if berman_d is not None:
                    tot_p, _ = check_dual_scheme(gf256, H_cauchy, pos, berman_d)
                    verify_end_to_end_repair(gf256, H_cauchy, pos, berman_d, trials=4)
                    # Also run fast CD refinement if r is not power of 2 or n is shortened
                    if r not in (2, 4) or tot_p > opt_c_tot:
                        tot_p, _, d_p, _ = optimize_general_H(
                            gf256, H_cauchy, pos, init_duals=berman_d, restarts=2, seed=303 + pos
                        )
                        verify_end_to_end_repair(gf256, H_cauchy, pos, d_p, trials=4)
                else:
                    tot_p, _, d_p, _ = optimize_general_H(
                        gf256, H_cauchy, pos, restarts=4, seed=303 + pos
                    )
                    verify_end_to_end_repair(gf256, H_cauchy, pos, d_p, trials=4)
                cauchy_all_pos.append(tot_p)

        # (B) Subfield / Subspace-aligned RS (A subset GF(16) or U_5)
        pts_sub = sf16[:n] if n <= 16 else U5[:n]
        H_sub, cm_sub = grs_parity_check(gf256, pts_sub, r)
        berman_sub = None
        for tb in range(1, 8):
            cand = solve_berman_subspace_scheme(gf256, pts_sub, cm_sub, r, 0, tb, seed=77)
            if cand is not None:
                berman_sub = cand
                break
        opt_sub_tot, opt_sub_ranks, opt_sub_dual, _ = optimize_general_H(
            gf256, H_sub, 0, init_duals=berman_sub, restarts=8, seed=202
        )
        verify_end_to_end_repair(gf256, H_sub, 0, opt_sub_dual, trials=12)

        # (C) Legacy Intel ISA-L Vandermonde (powers of primitive element 2)
        H_vand, pts_v = isal_vandermonde_parity_check(gf256, n, k)
        H_v_grs, cm_v = grs_parity_check(gf256, pts_v, r)
        berman_v = None
        for tb in range(1, 8):
            cand = solve_berman_subspace_scheme(gf256, pts_v, cm_v, r, 0, tb, seed=88)
            if cand is not None:
                berman_v = cand
                break
        opt_v_tot, opt_v_ranks, opt_v_dual, _ = optimize_general_H(
            gf256, H_vand, 0, init_duals=berman_v, restarts=8, seed=404
        )
        verify_end_to_end_repair(gf256, H_vand, 0, opt_v_dual, trials=12)

        c_min, c_max = min(cauchy_all_pos), max(cauchy_all_pos)
        c_avg = sum(cauchy_all_pos) / len(cauchy_all_pos)
        print(f"\n{label} (r={r}, naive={naive}b, GW_lb={gw}b, MSR_lb={msr}b):")
        print(f"  [Legacy ISA-L Cauchy ] pos0={opt_c_tot:3d}b (all {n} pos: min={c_min}b, avg={c_avg:.1f}b, max={c_max}b) | "
              f"saved={100*(naive-c_avg)/naive:5.1f}% | helpers_p0={opt_c_ranks}")
        print(f"  [Subfield/Subspace RS] pos0={opt_sub_tot:3d}b | "
              f"saved={100*(naive-opt_sub_tot)/naive:5.1f}% | helpers_p0={opt_sub_ranks}")
        print(f"  [Legacy ISA-L Vand.  ] pos0={opt_v_tot:3d}b | "
              f"saved={100*(naive-opt_v_tot)/naive:5.1f}% | helpers_p0={opt_v_ranks}")

        rs_summary.append({
            "code": label, "n": n, "k": k, "r": r,
            "naive_bits": naive, "gw_lb_bits": gw, "msr_lb_bits": msr,
            "isal_cauchy_pos0_bits": opt_c_tot,
            "isal_cauchy_all_pos_bits": cauchy_all_pos,
            "isal_cauchy_avg_bits": round(c_avg, 2),
            "isal_cauchy_savings_pct": round(100 * (naive - c_avg) / naive, 2),
            "isal_cauchy_per_helper_pos0": opt_c_ranks,
            "subspace_pos0_bits": opt_sub_tot,
            "subspace_savings_pct": round(100 * (naive - opt_sub_tot) / naive, 2),
            "subspace_per_helper_pos0": opt_sub_ranks,
            "isal_vand_pos0_bits": opt_v_tot,
            "isal_vand_savings_pct": round(100 * (naive - opt_v_tot) / naive, 2),
            "isal_vand_per_helper_pos0": opt_v_ranks,
        })
        if label in ("RS(14,10)", "RS(16,12)", "RS(20,16)", "RS(12,9)"):
            exported_schemes[label] = {
                "n": n, "k": k, "r": r, "poly": "0x11d",
                "matrix_type": "isal_cauchy",
                "erased_idx": 0,
                "H": H_cauchy,
                "dual_rows": cauchy_dual_pos0,
                "per_helper_bits": opt_c_ranks,
                "total_bits": opt_c_tot,
            }

    print(f"\nAll schemes verified bit-exact! Completed in {time.time() - t0:.2f}s")
    base_dir = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(base_dir, "rs_trace_results.json"), "w") as f:
        json.dump({
            "small_gf16": small_results,
            "gf256_rs": rs_summary,
            "exported_schemes": exported_schemes,
        }, f, indent=2)


if __name__ == "__main__":
    main()
