#!/usr/bin/env python3
"""
Trace-Repair Dual-Space Optimizer & Drop-In Multi-Position Table Generator for GF(256) (0x11d)
ISA-L Cauchy Reed-Solomon Codes & Multi-Site MR Grid Codes.

Key algorithmic upgrades over baseline coordinate descent:
  1. Partial-subspace (U_4-targeted) Berman linearized seeds for n > 16 (RS(20,16)),
     compressing all 15 helpers inside U_4 = {0..15} to 3-4 bits before optimizing
     the remaining 4 coset helpers {16..19}.
  2. GL(8, 2) basis-rotated coordinate descent: applying random invertible 8x8
     F_2 row mixes T to the dual codewords preserves every helper's F_2-span while
     turning single-row updates into simultaneous multi-row moves across the
     Grassmannian of 8-dim dual subspaces.
  3. Exact separable 3-tuple joint moves for MR-LRC T_{3 x n}(0, 1, 2): for each
     row t and all 256 global-parity coefficients c_glob, finds the exact joint
     optimum of (alpha_site1, alpha_site2, c_glob) simultaneously using O(1)
     256-byte span-membership lookup tables in compiled C.
  4. Full-stripe all-n-position tabulation for drop-in Intel ISA-L Cauchy
     replacement libraries (RS(10,6), RS(12,9), RS(14,10), RS(14,12), RS(16,12),
     RS(20,16)) plus exact C header export for SIMD benchmarking (including
     unmodified Norm-One T_{3x17}(1,1,2)).
"""

import ctypes
import json
import os
import random
import subprocess
import tempfile
import time

from rs_trace_repair_optimizer import (
    GF2m,
    check_dual_scheme,
    f2_nullspace,
    f2_rank,
    grs_parity_check,
    gw_lower_bound,
    isal_cauchy_parity_check,
    msr_cut_set_bound,
    solve_berman_subspace_scheme,
    verify_end_to_end_repair,
)
from mr_grid_trace_repair import (
    analytical_mr_lrc_h2_duals,
    build_c22_norm_one_t3x17,
    build_full_mr_grid_H,
    build_mr_lrc_h2,
    mr_lrc_h2_wan_lower_bound,
    optimize_weighted_dual,
    reduce_H_for_erasure_set,
    verify_multi_erasure_trace_repair,
)


C_ENGINE_SRC = r"""
#include <stdint.h>
#include <string.h>
#include <stdlib.h>

static uint8_t gf_mul[256][256];
static int gf_ready = 0;

static void init_gf(void) {
    if (gf_ready) return;
    for (int a = 0; a < 256; a++) {
        for (int b = 0; b < 256; b++) {
            uint8_t res = 0, aa = (uint8_t)a, bb = (uint8_t)b;
            for (int i = 0; i < 8; i++) {
                if (bb & 1) res ^= aa;
                uint8_t hi = (uint8_t)(aa & 0x80u);
                aa = (uint8_t)(aa << 1);
                if (hi) aa ^= 0x1du;
                bb >>= 1;
            }
            gf_mul[a][b] = res;
        }
    }
    gf_ready = 1;
}

static inline uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
}

/* Build 256-byte membership table: not_in_span[v] = 0 if v in span(vals), else 1.
 * Returns rank of vals. */
static inline int build_span_lut(const uint8_t *vals, int count, uint8_t not_in_span[256]) {
    uint8_t basis[8];
    int rk = 0;
    for (int i = 0; i < count; i++) {
        uint8_t x = vals[i];
        for (int b = 0; b < rk; b++) {
            if ((x ^ basis[b]) < x) x ^= basis[b];
        }
        if (x) {
            basis[rk++] = x;
            for (int b = rk - 1; b > 0 && basis[b] > basis[b - 1]; b--) {
                uint8_t tmp = basis[b]; basis[b] = basis[b - 1]; basis[b - 1] = tmp;
            }
        }
    }
    memset(not_in_span, 1, 256);
    uint8_t span[256];
    int sz = 1;
    span[0] = 0;
    not_in_span[0] = 0;
    for (int b = 0; b < rk; b++) {
        uint8_t bv = basis[b];
        for (int i = 0; i < sz; i++) {
            uint8_t nv = (uint8_t)(span[i] ^ bv);
            span[sz + i] = nv;
            not_in_span[nv] = 0;
        }
        sz <<= 1;
    }
    return rk;
}

static int col_rank8(const uint8_t dual[8][64], int col) {
    uint8_t basis[8];
    int rk = 0;
    for (int t = 0; t < 8; t++) {
        uint8_t x = dual[t][col];
        for (int b = 0; b < rk; b++) {
            if ((x ^ basis[b]) < x) x ^= basis[b];
        }
        if (x) {
            basis[rk++] = x;
            for (int b = rk - 1; b > 0 && basis[b] > basis[b - 1]; b--) {
                uint8_t tmp = basis[b]; basis[b] = basis[b - 1]; basis[b - 1] = tmp;
            }
        }
    }
    return rk;
}

static int eval_weighted(const uint8_t dual[8][64], int N, const int *weights) {
    int tot = 0;
    for (int j = 0; j < N; j++) {
        if (weights[j] > 0) {
            tot += weights[j] * col_rank8(dual, j);
        }
    }
    return tot;
}

/* Apply random invertible GL(8,2) row mix to dual (preserves every column's F_2 span!) */
static void apply_gl8_mix(uint8_t dual[8][64], int N, uint64_t *rng, int ops) {
    for (int k = 0; k < ops; k++) {
        int r1 = (int)(xorshift64(rng) & 7u);
        int r2 = (int)(xorshift64(rng) & 7u);
        if (r1 == r2) r2 = (r1 + 1) & 7;
        for (int j = 0; j < N; j++) {
            dual[r1][j] ^= dual[r2][j];
        }
    }
}

/* Single-coordinate descent sweep in current GL(8,2) basis */
static int cd_sweep(uint8_t dual[8][64], const uint8_t H_free[32][64], int num_free,
                    int N, const int *weights, uint64_t *rng) {
    int improved = 0;
    uint8_t not_in_span[64][256];
    int active[64];

    int n_pairs = 8 * num_free;
    int order[256];
    for (int i = 0; i < n_pairs; i++) order[i] = i;
    for (int i = n_pairs - 1; i > 0; i--) {
        int j = (int)(xorshift64(rng) % (uint64_t)(i + 1));
        int tmp = order[i]; order[i] = order[j]; order[j] = tmp;
    }

    for (int idx = 0; idx < n_pairs; idx++) {
        int t = order[idx] / num_free;
        int u = order[idx] % num_free;
        const uint8_t *hu = H_free[u];
        int n_act = 0;
        for (int j = 0; j < N; j++) {
            if (weights[j] > 0 && hu[j] != 0) active[n_act++] = j;
        }
        if (n_act == 0) continue;

        int base_w = 0;
        int cur_w = 0;
        for (int ai = 0; ai < n_act; ai++) {
            int j = active[ai];
            uint8_t others[7];
            int oi = 0;
            for (int tt = 0; tt < 8; tt++) {
                if (tt != t) others[oi++] = dual[tt][j];
            }
            int rk = build_span_lut(others, 7, not_in_span[ai]);
            base_w += weights[j] * rk;
            cur_w += weights[j] * (rk + not_in_span[ai][dual[t][j]]);
        }

        int best_dc = 0;
        int best_w = cur_w;
        for (int dc = 1; dc < 256; dc++) {
            int cw = base_w;
            const uint8_t *mul_dc = gf_mul[dc];
            for (int ai = 0; ai < n_act; ai++) {
                int j = active[ai];
                uint8_t nv = (uint8_t)(dual[t][j] ^ mul_dc[hu[j]]);
                cw += weights[j] * not_in_span[ai][nv];
                if (cw >= best_w) break;
            }
            if (cw < best_w) {
                best_w = cw;
                best_dc = dc;
            }
        }
        if (best_dc != 0) {
            const uint8_t *mul_dc = gf_mul[best_dc];
            for (int j = 0; j < N; j++) {
                if (hu[j]) dual[t][j] ^= mul_dc[hu[j]];
            }
            improved = 1;
        }
    }
    return improved;
}

/* Exact separable 3-tuple sweep for MR-LRC T_{3xn}(0,1,2):
 * H_free[0] = Site-1 local parity (active on site1 only)
 * H_free[1] = Site-2 local parity (active on site2 only)
 * H_free[2] = Global parity 2 (active on all sites)
 * Simultaneously optimizes (d_s1, d_s2, d_glob) in 256*(256+256) O(1) lookups per row t!
 */
static int joint3_mrlrc_sweep(uint8_t dual[8][64], const uint8_t H_free[32][64],
                              int N, int n_per_site, const int *weights, uint64_t *rng) {
    int improved = 0;
    uint8_t not_in_span[64][256];
    int t_order[8] = {0, 1, 2, 3, 4, 5, 6, 7};
    for (int i = 7; i > 0; i--) {
        int j = (int)(xorshift64(rng) % (uint64_t)(i + 1));
        int tmp = t_order[i]; t_order[i] = t_order[j]; t_order[j] = tmp;
    }

    const uint8_t *h_s1 = H_free[0];
    const uint8_t *h_s2 = H_free[1];
    const uint8_t *h_g  = H_free[2];

    for (int ti = 0; ti < 8; ti++) {
        int t = t_order[ti];
        int base_w = 0;
        int cur_w = 0;
        for (int j = 0; j < N; j++) {
            if (weights[j] <= 0) continue;
            uint8_t others[7];
            int oi = 0;
            for (int tt = 0; tt < 8; tt++) {
                if (tt != t) others[oi++] = dual[tt][j];
            }
            int rk = build_span_lut(others, 7, not_in_span[j]);
            base_w += weights[j] * rk;
            cur_w += weights[j] * (rk + not_in_span[j][dual[t][j]]);
        }

        int best_dg = 0, best_d1 = 0, best_d2 = 0;
        int best_w = cur_w;

        for (int dg = 0; dg < 256; dg++) {
            const uint8_t *mul_g = gf_mul[dg];
            /* Site 0 contribution (local tie-break, unaffected by h_s1, h_s2) */
            int w0 = base_w;
            for (int j = 0; j < n_per_site; j++) {
                if (weights[j] > 0) {
                    uint8_t nv = (uint8_t)(dual[t][j] ^ mul_g[h_g[j]]);
                    w0 += weights[j] * not_in_span[j][nv];
                }
            }
            if (w0 >= best_w) continue;

            /* Exact optimal d1 for Site 1 */
            uint8_t s1_base[24];
            for (int k = 0; k < n_per_site; k++) {
                int j = n_per_site + k;
                s1_base[k] = (uint8_t)(dual[t][j] ^ mul_g[h_g[j]]);
            }
            int b1_w = 1000000000;
            int b1_d = 0;
            for (int d1 = 0; d1 < 256; d1++) {
                int cw = 0;
                const uint8_t *m1 = gf_mul[d1];
                for (int k = 0; k < n_per_site; k++) {
                    int j = n_per_site + k;
                    cw += weights[j] * not_in_span[j][(uint8_t)(s1_base[k] ^ m1[h_s1[j]])];
                    if (cw >= b1_w) break;
                }
                if (cw < b1_w) {
                    b1_w = cw;
                    b1_d = d1;
                    if (b1_w == 0) break;
                }
            }
            if (w0 + b1_w >= best_w) continue;

            /* Exact optimal d2 for Site 2 */
            uint8_t s2_base[24];
            for (int k = 0; k < n_per_site; k++) {
                int j = 2 * n_per_site + k;
                s2_base[k] = (uint8_t)(dual[t][j] ^ mul_g[h_g[j]]);
            }
            int b2_w = best_w - (w0 + b1_w);
            int b2_d = -1;
            for (int d2 = 0; d2 < 256; d2++) {
                int cw = 0;
                const uint8_t *m2 = gf_mul[d2];
                for (int k = 0; k < n_per_site; k++) {
                    int j = 2 * n_per_site + k;
                    cw += weights[j] * not_in_span[j][(uint8_t)(s2_base[k] ^ m2[h_s2[j]])];
                    if (cw >= b2_w) break;
                }
                if (cw < b2_w) {
                    b2_w = cw;
                    b2_d = d2;
                }
            }
            if (b2_d >= 0) {
                best_w = w0 + b1_w + b2_w;
                best_dg = dg;
                best_d1 = b1_d;
                best_d2 = b2_d;
            }
        }

        if (best_w < cur_w) {
            const uint8_t *mg = gf_mul[best_dg];
            const uint8_t *m1 = gf_mul[best_d1];
            const uint8_t *m2 = gf_mul[best_d2];
            for (int j = 0; j < N; j++) {
                dual[t][j] ^= mg[h_g[j]] ^ m1[h_s1[j]] ^ m2[h_s2[j]];
            }
            improved = 1;
        }
    }
    return improved;
}

/* Joint 2-variable move for general H (e.g. RS(20,16) with num_free=3):
 * For row t and pair (u1, u2), checks all 256x256 = 65536 pairs? Fast!
 * Only 19 helpers -> 65536 * 19 ~ 1.2M ops = 1ms per (t, u1, u2)! */
static int joint2_general_sweep(uint8_t dual[8][64], const uint8_t H_free[32][64], int num_free,
                                int N, const int *weights, uint64_t *rng) {
    if (num_free < 2) return 0;
    int improved = 0;
    uint8_t not_in_span[64][256];
    int active[64];

    for (int t = 0; t < 8; t++) {
        for (int u1 = 0; u1 < num_free; u1++) {
            for (int u2 = u1 + 1; u2 < num_free; u2++) {
                const uint8_t *h1 = H_free[u1];
                const uint8_t *h2 = H_free[u2];
                int n_act = 0;
                for (int j = 0; j < N; j++) {
                    if (weights[j] > 0 && (h1[j] != 0 || h2[j] != 0)) active[n_act++] = j;
                }
                if (n_act == 0) continue;

                int base_w = 0, cur_w = 0;
                for (int ai = 0; ai < n_act; ai++) {
                    int j = active[ai];
                    uint8_t others[7];
                    int oi = 0;
                    for (int tt = 0; tt < 8; tt++) {
                        if (tt != t) others[oi++] = dual[tt][j];
                    }
                    int rk = build_span_lut(others, 7, not_in_span[ai]);
                    base_w += weights[j] * rk;
                    cur_w += weights[j] * (rk + not_in_span[ai][dual[t][j]]);
                }
                int best_w = cur_w, best_c1 = 0, best_c2 = 0;
                uint8_t tmp_base[64];
                for (int c1 = 0; c1 < 256; c1++) {
                    const uint8_t *m1 = gf_mul[c1];
                    for (int ai = 0; ai < n_act; ai++) {
                        int j = active[ai];
                        tmp_base[ai] = (uint8_t)(dual[t][j] ^ m1[h1[j]]);
                    }
                    for (int c2 = 0; c2 < 256; c2++) {
                        int cw = base_w;
                        const uint8_t *m2 = gf_mul[c2];
                        for (int ai = 0; ai < n_act; ai++) {
                            int j = active[ai];
                            cw += weights[j] * not_in_span[ai][(uint8_t)(tmp_base[ai] ^ m2[h2[j]])];
                            if (cw >= best_w) break;
                        }
                        if (cw < best_w) {
                            best_w = cw;
                            best_c1 = c1;
                            best_c2 = c2;
                        }
                    }
                }
                if (best_w < cur_w) {
                    const uint8_t *m1 = gf_mul[best_c1];
                    const uint8_t *m2 = gf_mul[best_c2];
                    for (int j = 0; j < N; j++) {
                        dual[t][j] ^= m1[h1[j]] ^ m2[h2[j]];
                    }
                    improved = 1;
                }
            }
        }
    }
    (void)rng;
    return improved;
}

/* Main exported optimizer:
 * mode == 0: general GL(8,2)-rotated CD + ILS + optional joint2
 * mode == 1: MR-LRC T_{3xn}(0,1,2) exact joint-3-tuple + GL(8,2)-rotated ILS
 */
int optimize_dual_c(
    uint8_t *dual_io,       /* 8 * N bytes: input seed, overwritten with best dual */
    const uint8_t *H_free_in, /* num_free * N bytes */
    int num_free,
    int N,
    const int *weights,     /* N ints */
    int mode,
    int n_per_site,
    int gl_rounds,
    int ils_restarts,
    int use_joint2,
    uint64_t seed
) {
    init_gf();
    uint64_t rng = seed ? seed : 0x9e3779b97f4a7c15ULL;

    uint8_t H_free[32][64];
    memset(H_free, 0, sizeof(H_free));
    for (int u = 0; u < num_free; u++) {
        for (int j = 0; j < N; j++) H_free[u][j] = H_free_in[u * N + j];
    }

    uint8_t best_dual[8][64], cur_dual[8][64];
    memset(best_dual, 0, sizeof(best_dual));
    for (int t = 0; t < 8; t++) {
        for (int j = 0; j < N; j++) best_dual[t][j] = dual_io[t * N + j];
    }
    int best_w = eval_weighted(best_dual, N, weights);

    for (int rs = 0; rs < ils_restarts; rs++) {
        memcpy(cur_dual, best_dual, sizeof(cur_dual));
        if (rs > 0) {
            /* Mix basis then kick 1..3 random (t, u) directions */
            apply_gl8_mix(cur_dual, N, &rng, 16);
            int kicks = 1 + (int)(xorshift64(&rng) % 4u);
            if (rs % 5 == 0) kicks = 6;
            for (int k = 0; k < kicks; k++) {
                int t = (int)(xorshift64(&rng) & 7u);
                int u = (int)(xorshift64(&rng) % (uint64_t)num_free);
                uint8_t dc = (uint8_t)(1u + (xorshift64(&rng) % 255u));
                const uint8_t *md = gf_mul[dc];
                for (int j = 0; j < N; j++) cur_dual[t][j] ^= md[H_free[u][j]];
            }
        }

        /* Alternating GL(8,2) basis rotations + sweeps */
        for (int gr = 0; gr < gl_rounds; gr++) {
            if (gr > 0) apply_gl8_mix(cur_dual, N, &rng, 12);
            int chg = 1;
            int guard = 0;
            while (chg && guard < 20) {
                if (mode == 1) {
                    chg = joint3_mrlrc_sweep(cur_dual, H_free, N, n_per_site, weights, &rng);
                } else {
                    chg = cd_sweep(cur_dual, H_free, num_free, N, weights, &rng);
                }
                guard++;
            }
            if (mode == 0 && use_joint2 && (gr == 0 || gr == gl_rounds - 1)) {
                if (joint2_general_sweep(cur_dual, H_free, num_free, N, weights, &rng)) {
                    while (cd_sweep(cur_dual, H_free, num_free, N, weights, &rng)) {}
                }
            }
        }

        int cw = eval_weighted(cur_dual, N, weights);
        if (cw < best_w) {
            best_w = cw;
            memcpy(best_dual, cur_dual, sizeof(best_dual));
        }
    }

    for (int t = 0; t < 8; t++) {
        for (int j = 0; j < N; j++) dual_io[t * N + j] = best_dual[t][j];
    }
    return best_w;
}
"""


def compile_c_engine():
    tmpdir = tempfile.mkdtemp(prefix="trace_repair_opt_")
    c_path = os.path.join(tmpdir, "opt_engine.c")
    so_path = os.path.join(tmpdir, "opt_engine.so")
    with open(c_path, "w") as f:
        f.write(C_ENGINE_SRC)
    cc_bin = os.environ.get("CC", "cc")
    subprocess.run(
        [cc_bin, "-O3", "-shared", "-fPIC", c_path, "-o", so_path],
        check=True,
    )
    lib = ctypes.CDLL(so_path)
    lib.optimize_dual_c.argtypes = [
        ctypes.POINTER(ctypes.c_uint8),
        ctypes.POINTER(ctypes.c_uint8),
        ctypes.c_int,
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_int),
        ctypes.c_int,
        ctypes.c_int,
        ctypes.c_int,
        ctypes.c_int,
        ctypes.c_int,
        ctypes.c_uint64,
    ]
    lib.optimize_dual_c.restype = ctypes.c_int
    return lib, tmpdir


def run_c_opt(lib, init_dual, H_free, weights, mode=0, n_per_site=0,
              gl_rounds=10, ils_restarts=40, use_joint2=0, seed=12345):
    N = len(init_dual[0])
    num_free = len(H_free)
    dual_buf = (ctypes.c_uint8 * (8 * N))()
    for t in range(8):
        for j in range(N):
            dual_buf[t * N + j] = init_dual[t][j]
    hf_buf = (ctypes.c_uint8 * (num_free * N))()
    for u in range(num_free):
        for j in range(N):
            hf_buf[u * N + j] = H_free[u][j]
    w_buf = (ctypes.c_int * N)(*weights)
    best_w = lib.optimize_dual_c(
        dual_buf, hf_buf, num_free, N, w_buf,
        mode, n_per_site, gl_rounds, ils_restarts, use_joint2, seed
    )
    out_dual = [[dual_buf[t * N + j] for j in range(N)] for t in range(8)]
    return best_w, out_dual


def solve_partial_subspace_berman(gf: GF2m, eval_pts, col_mults, r: int,
                                  erased_idx: int, u_basis, target_b: int,
                                  tries: int = 200, seed: int = 777):
    """
    Solve Q_t(U) subset S_{target_b} ONLY for a chosen d-dim subspace U (e.g., U_4
    for RS(20,16), where 16 of the 20 evaluation points live in U_4!), then pick
    the subspace S_{target_b} that minimizes total rank across ALL n-1 helpers
    (including the 4 helpers outside U_4!).
    """
    m = gf.m
    s = r.bit_length() - 1
    num_terms = s + 1
    num_vars = num_terms * m
    a_star = eval_pts[erased_idx]
    d = len(u_basis)
    codim = m - target_b
    if num_vars - d * codim < m:
        return None

    eval_table = []
    for u in u_basis:
        u_pows = [gf.pow(u, 1 << i) for i in range(num_terms)]
        rv = []
        for i in range(num_terms):
            for b in range(m):
                rv.append(gf.mul(1 << b, u_pows[i]))
        eval_table.append(rv)

    rng = random.Random(seed)
    n = len(eval_pts)
    best_tot = 10**9
    best_dual = None

    ann_list = [
        [1 << (m - 1 - c) for c in range(codim)],
        [1 << c for c in range(codim)],
    ]
    for _ in range(tries):
        ann = []
        while len(ann) < codim:
            v = rng.randrange(1, gf.q)
            if f2_rank(ann + [v]) > len(ann):
                ann.append(v)
        ann_list.append(ann)

    for ann in ann_list:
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
        c0_vals = [v & 0xff for v in null_basis]
        if f2_rank(c0_vals) < m:
            continue
        chosen = []
        chosen_c0 = []
        for v, c0 in zip(null_basis, c0_vals):
            if f2_rank(chosen_c0 + [c0]) > len(chosen_c0):
                chosen.append(v)
                chosen_c0.append(c0)
                if len(chosen) == m:
                    break
        dual_rows = [[0] * n for _ in range(m)]
        for t, vec in enumerate(chosen):
            coeffs = [(vec >> (i * m)) & 0xff for i in range(num_terms)]
            for j in range(n):
                if j == erased_idx:
                    val = coeffs[0]
                else:
                    y = eval_pts[j] ^ a_star
                    qv = 0
                    yp = y
                    for i in range(num_terms):
                        if coeffs[i]:
                            qv ^= gf.mul(coeffs[i], yp)
                        yp = gf.mul(yp, yp)
                    val = gf.div(qv, y)
                dual_rows[t][j] = gf.mul(col_mults[j], val)
        tot = sum(f2_rank([dual_rows[t][j] for t in range(m)]) for j in range(n) if j != erased_idx)
        if tot < best_tot:
            best_tot = tot
            best_dual = dual_rows
    return best_dual


def extract_helper_betas_and_weights(gf: GF2m, dual_rows, erased_indices, target_idx):
    """Extract per-helper basis betas and fused dual-basis reconstruction weights W."""
    N = len(dual_rows[0])
    erased_set = set(erased_indices)
    db = gf.dual_basis([dual_rows[t][target_idx] for t in range(8)])
    b_bits = [0] * N
    betas = [[0] * 8 for _ in range(N)]
    weights = [[0] * 8 for _ in range(N)]
    for j in range(N):
        if j in erased_set:
            continue
        vals = [dual_rows[t][j] for t in range(8)]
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
        b_cnt = len(basis)
        b_bits[j] = b_cnt
        for bi in range(b_cnt):
            betas[j][bi] = basis[bi]
        # Combo mask per t -> fuse weights[j][bi] = XOR_{t: bit bi in combo[t]} db[t]
        for t in range(8):
            x = vals[t]
            mask = 0
            for bi, b in enumerate(basis):
                if (x >> piv_bits[bi]) & 1:
                    x ^= b
                    mask |= (1 << bi)
            assert x == 0
            for bi in range(b_cnt):
                if (mask >> bi) & 1:
                    weights[j][bi] ^= db[t]
    return b_bits, betas, weights


def main():
    t0 = time.time()
    lib, tmpdir = compile_c_engine()
    gf = GF2m(8, 0x11d)

    print("=" * 86)
    print("PART 1: EXACT OPTIMALITY PUSH & ALL-POSITION DROP-IN TABLE FOR ISA-L CAUCHY RS")
    print("=" * 86)

    rs_specs = [
        ("RS(10,6)", 10, 6),
        ("RS(12,9)", 12, 9),
        ("RS(14,10)", 14, 10),
        ("RS(14,12)", 14, 12),
        ("RS(16,12)", 16, 12),
        ("RS(20,16)", 20, 16),
    ]

    rs_results = []
    simd_exports = {}

    for label, n, k in rs_specs:
        r = n - k
        naive = 8 * k
        gw = gw_lower_bound(n, k, 8)
        msr = msr_cut_set_bound(n, k, 8)
        H, pts, cm = isal_cauchy_parity_check(gf, n, k)

        all_pos_bits = []
        all_pos_per_helper = []
        pos0_dual = None
        pos0_bits = None

        for pos in range(n):
            H_red = reduce_H_for_erasure_set(gf, H, [pos], pos)
            H_free = H_red[1:]
            weights = [0 if j == pos else 1 for j in range(n)]

            # Collect diverse seeds:
            # 1) Standard full-subspace Berman seed
            seeds = []
            for tb in range(1, 8):
                bd = solve_berman_subspace_scheme(gf, pts, cm, r, pos, tb, max_tries=60, seed=100 + pos)
                if bd is not None:
                    seeds.append(bd)
                    break

            # 2) For RS(20,16) (n > 16, r = 4): U_4 partial-subspace Berman seeds!
            if n == 20 and r == 4:
                # U_4 = span{1, 2, 4, 8} covers 16 of the 20 evaluation points!
                u4_seed = solve_partial_subspace_berman(
                    gf, pts, cm, r, pos, [1, 2, 4, 8], target_b=4, tries=120, seed=500 + pos
                )
                if u4_seed is not None:
                    seeds.append(u4_seed)

            # 3) Standard unoptimized seed from H_red[0]
            base_seed = [[gf.mul(1 << t, H_red[0][j]) for j in range(n)] for t in range(8)]
            seeds.append(base_seed)

            best_tot = 10**9
            best_d = None
            is_deep = (label in ("RS(20,16)", "RS(12,9)", "RS(10,6)")) or (pos == 0)
            gl_r = 14 if is_deep else 8
            ils_r = 100 if (label == "RS(20,16)" and pos == 0) else (60 if (label == "RS(20,16)" and pos >= 16) else (35 if is_deep else 16))
            use_j2 = 1 if (label in ("RS(20,16)", "RS(10,6)", "RS(12,9)") or (pos == 0 and r >= 3)) else 0

            for si, sd in enumerate(seeds):
                tot, opt_d = run_c_opt(
                    lib, sd, H_free, weights, mode=0,
                    gl_rounds=gl_r, ils_restarts=ils_r, use_joint2=use_j2,
                    seed=10000 + 97 * pos + 13 * si + n
                )
                if tot < best_tot:
                    best_tot = tot
                    best_d = opt_d

            verify_end_to_end_repair(gf, H, pos, best_d, trials=6 if pos > 0 else 16)
            ranks = [0 if j == pos else f2_rank([best_d[t][j] for t in range(8)]) for j in range(n)]
            assert sum(ranks) == best_tot
            all_pos_bits.append(best_tot)
            all_pos_per_helper.append(ranks)
            if pos == 0:
                pos0_dual = best_d
                pos0_bits = best_tot

        avg_b = sum(all_pos_bits) / n
        min_b, max_b = min(all_pos_bits), max(all_pos_bits)
        sav_avg = 100.0 * (naive - avg_b) / naive
        sav_p0 = 100.0 * (naive - pos0_bits) / naive
        print(f"\n{label} ISA-L Cauchy (naive={naive}b, GW_lb={gw}b, MSR_lb={msr}b):")
        print(f"  pos0 = {pos0_bits:3d}b ({sav_p0:5.2f}% cut) | all-{n}-pos: min={min_b}b, avg={avg_b:.2f}b ({sav_avg:5.2f}% cut), max={max_b}b")
        print(f"  all-pos bits : {all_pos_bits}")
        print(f"  pos0 helpers : {all_pos_per_helper[0]}")

        rs_results.append({
            "code": label,
            "n": n,
            "k": k,
            "r": r,
            "naive_bits": naive,
            "gw_lb_bits": gw,
            "msr_lb_bits": msr,
            "pos0_bits": pos0_bits,
            "pos0_savings_pct": round(sav_p0, 2),
            "all_pos_bits": all_pos_bits,
            "min_bits": min_b,
            "max_bits": max_b,
            "avg_bits": round(avg_b, 2),
            "avg_savings_pct": round(sav_avg, 2),
            "pos0_per_helper": all_pos_per_helper[0],
        })
        if label in ("RS(14,10)", "RS(16,12)", "RS(20,16)"):
            b_bits, betas, weights_rec = extract_helper_betas_and_weights(gf, pos0_dual, [0], 0)
            simd_exports[label] = {
                "name": f"{label} ISA-L Cauchy",
                "n": n, "k": k, "r": r,
                "num_erased": 1, "erased": [0, 0, 0, 0], "target": 0, "wan_start": 0,
                "naive_bits": naive, "naive_wan_bits": naive,
                "H": H, "b_bits": b_bits, "betas": betas, "weights": weights_rec,
            }

    print("\n" + "=" * 86)
    print("PART 2: Joint-3-tuple + GL(8,2) optimization on MR-LRC T_{3 x n}(0, 1, 2)")
    print("=" * 86)

    sf_nz = [x for x in gf.subfield if x != 0]
    cosets = []
    seen = {0}
    for x in range(1, 256):
        if x not in seen:
            cosets.append(x)
            for s in sf_nz:
                seen.add(gf.mul(x, s))
    d_site = [cosets[0], cosets[1], cosets[2]]

    mrlrc_results = []
    for n in [6, 8, 12, 16]:
        H, zs = build_mr_lrc_h2(gf, 3, n, d_site)
        erased = [0, 1]
        target = 0
        # Build explicit H_free = [Site-1 local parity, Site-2 local parity, Global parity 2_red]
        H_red = reduce_H_for_erasure_set(gf, H, erased, target)
        # Reorder H_red[1:] so row 0 is pure Site-1 local, row 1 is pure Site-2 local, row 2 is global!
        h_s1 = [1 if n <= j < 2 * n else 0 for j in range(3 * n)]
        h_s2 = [1 if 2 * n <= j < 3 * n else 0 for j in range(3 * n)]
        # Find the row in H_red[1:] that is NOT in span(h_s1, h_s2) (it has nonzero entries in Site 0!)
        h_glob = None
        for row in H_red[1:]:
            if any(row[j] != 0 for j in range(n)):
                h_glob = row[:]
                break
        assert h_glob is not None
        H_free_ordered = [h_s1, h_s2, h_glob]

        weights_wan = [0 if j in erased else (1 if j < n else 1000) for j in range(3 * n)]
        ana_duals = analytical_mr_lrc_h2_duals(gf, 3, n, zs, d_site, 0, 0, 1)
        base_seed = [[gf.mul(1 << t, H_red[0][j]) for j in range(3 * n)] for t in range(8)]

        best_w = 10**9
        best_d = None
        ils_r = 250 if n == 12 else 80
        gl_r = 16 if n == 12 else 10
        for si, sd in enumerate([ana_duals, base_seed]):
            w, opt_d = run_c_opt(
                lib, sd, H_free_ordered, weights_wan, mode=1, n_per_site=n,
                gl_rounds=gl_r, ils_restarts=ils_r, use_joint2=0,
                seed=70000 + 31 * n + si
            )
            if w < best_w:
                best_w = w
                best_d = opt_d

        verify_multi_erasure_trace_repair(gf, H, erased, target, best_d, trials=16)
        ranks = [0 if j in erased else f2_rank([best_d[t][j] for t in range(8)]) for j in range(3 * n)]
        wan_bits = sum(ranks[n:])
        loc_bits = sum(ranks[:n])
        naive_drop = 16 * (n - 1)
        naive_raw = 16 * n
        lb = mr_lrc_h2_wan_lower_bound(n, 8)
        sav_drop = 100.0 * (naive_drop - wan_bits) / naive_drop
        sav_raw = 100.0 * (naive_raw - wan_bits) / naive_raw
        print(f"\nT_{{3x{n}}}(0,1,2): WAN={wan_bits}b (local={loc_bits}b) | naive_drop={naive_drop}b, LB={lb}b | "
              f"saved={sav_drop:.2f}% vs drop ({sav_raw:.2f}% vs raw)")
        print(f"  Site 1: {ranks[n:2*n]} (sum={sum(ranks[n:2*n])})")
        print(f"  Site 2: {ranks[2*n:]} (sum={sum(ranks[2*n:])})")

        mrlrc_results.append({
            "grid": f"T_{{3x{n}}}(0,1,2)",
            "n": n,
            "naive_wan_drop_bits": naive_drop,
            "naive_wan_raw_bits": naive_raw,
            "counting_lb_bits": lb,
            "wan_bits": wan_bits,
            "local_bits": loc_bits,
            "savings_vs_drop_pct": round(sav_drop, 2),
            "savings_vs_raw_pct": round(sav_raw, 2),
            "site1_bits": ranks[n:2 * n],
            "site2_bits": ranks[2 * n:],
        })
        if n == 12:
            b_bits, betas, weights_rec = extract_helper_betas_and_weights(gf, best_d, erased, target)
            simd_exports["MR-LRC T_{3x12}(0,1,2)"] = {
                "name": "MR-LRC T_{3x12}(0,1,2)",
                "n": 36, "k": 31, "r": 5,
                "num_erased": 2, "erased": [0, 1, 0, 0], "target": 0, "wan_start": 12,
                "naive_bits": 176, "naive_wan_bits": 176,
                "H": H, "b_bits": b_bits, "betas": betas, "weights": weights_rec,
            }

    print("\n" + "=" * 86)
    print("PART 3: UNMODIFIED C22 NORM-ONE T_{3x17}(1,1,2) 4-CYCLE OPTIMALITY PUSH")
    print("=" * 86)
    c22_layers, _, _ = build_c22_norm_one_t3x17(gf)
    H_c22 = build_full_mr_grid_H(3, 17, c22_layers)
    n_g = 17
    N_g = 51
    erased4 = [0, 1, n_g, n_g + 1]
    target4 = 0
    H_red4 = reduce_H_for_erasure_set(gf, H_c22, erased4, target4)

    # Pre-sparsify remote columns as in mr_grid_trace_repair.py
    rem_cols_pref = [j for j in range(n_g, N_g) if j not in erased4] + [j for j in range(n_g) if j not in erased4]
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

    weights_c22 = [0 if j in erased4 else (1 if j < n_g else 1000) for j in range(N_g)]
    weights_wan4_py = [1 if j < n_g else 1000 for j in range(N_g)]
    # Start from the exact 90b WAN basin found by mr_grid_trace_repair's weighted optimizer,
    # then unleash GL(8,2)-rotated C ILS to shatter the 90b barrier!
    _, _, d90_c22, _ = optimize_weighted_dual(
        gf, [vec_h2] + F2, erased4, target4, weights_wan4_py, restarts=10, seed=900 + n_g
    )
    _, opt_d_c22 = run_c_opt(
        lib, d90_c22, F2, weights_c22, mode=0,
        gl_rounds=28, ils_restarts=250, use_joint2=0, seed=77717
    )
    verify_multi_erasure_trace_repair(gf, H_c22, erased4, target4, opt_d_c22, trials=16)
    ranks_c22 = [0 if j in erased4 else f2_rank([opt_d_c22[t][j] for t in range(8)]) for j in range(N_g)]
    c22_wan = sum(ranks_c22[n_g:])
    c22_tot = sum(ranks_c22)
    c22_sav_1g = 100.0 * (128 - c22_wan) / 128.0
    c22_sav_2g = 100.0 * (120 - c22_wan) / 120.0
    print(f"C22 T_{{3x17}}(1,1,2) Norm-One: WAN={c22_wan}b (Total={c22_tot}b) | "
          f"saved={c22_sav_1g:.2f}% vs 1-glob (128b), {c22_sav_2g:.2f}% vs 2-glob (120b)")
    print(f"  Site 0 (local): {ranks_c22[:17]} (sum={sum(ranks_c22[:17])})")
    print(f"  Site 1 (WAN)  : {ranks_c22[17:34]} (sum={sum(ranks_c22[17:34])})")
    print(f"  Site 2 (WAN)  : {ranks_c22[34:51]} (sum={sum(ranks_c22[34:51])})")

    b_bits, betas, weights_rec = extract_helper_betas_and_weights(gf, opt_d_c22, erased4, target4)
    simd_exports["C22 Norm-One T_{3x17}(1,1,2)"] = {
        "name": "C22 Norm-One T_{3x17}(1,1,2)",
        "n": 51, "k": 30, "r": 21,
        "num_erased": 4, "erased": [0, 1, 17, 18], "target": 0, "wan_start": 17,
        "naive_bits": 248, "naive_wan_bits": 128,
        "H": H_c22, "b_bits": b_bits, "betas": betas, "weights": weights_rec,
    }

    # Export C header bench_trace_repair_simd_tables.h with all 5 schemes!
    base_dir = os.path.dirname(os.path.abspath(__file__))
    hdr_path = os.path.join(base_dir, "bench_trace_repair_simd_tables.h")
    scheme_order = [
        "RS(14,10)",
        "RS(16,12)",
        "RS(20,16)",
        "MR-LRC T_{3x12}(0,1,2)",
        "C22 Norm-One T_{3x17}(1,1,2)",
    ]
    with open(hdr_path, "w") as f:
        f.write("#ifndef BENCH_TRACE_REPAIR_SIMD_TABLES_H\n")
        f.write("#define BENCH_TRACE_REPAIR_SIMD_TABLES_H\n")
        f.write("#include <stdint.h>\n\n")
        f.write("#define SIMD_MAX_N 52\n")
        f.write("#define SIMD_MAX_R 22\n")
        f.write("#define NUM_SIMD_SCHEMES 5\n\n")
        f.write("typedef struct {\n")
        f.write("    const char *name;\n")
        f.write("    int n;\n")
        f.write("    int k;\n")
        f.write("    int r;\n")
        f.write("    int num_erased;\n")
        f.write("    int erased[4];\n")
        f.write("    int target;\n")
        f.write("    int wan_start;\n")
        f.write("    int naive_bits;\n")
        f.write("    int naive_wan_bits;\n")
        f.write("    uint8_t H[SIMD_MAX_R][SIMD_MAX_N];\n")
        f.write("    uint8_t b_bits[SIMD_MAX_N];\n")
        f.write("    uint8_t betas[SIMD_MAX_N][8];\n")
        f.write("    uint8_t weights[SIMD_MAX_N][8];\n")
        f.write("} SimdTraceScheme;\n\n")
        f.write("static const SimdTraceScheme SIMD_SCHEMES[NUM_SIMD_SCHEMES] = {\n")
        for key in scheme_order:
            sc = simd_exports[key]
            er = sc["erased"]
            f.write("  {\n")
            f.write(f"    \"{sc['name']}\", {sc['n']}, {sc['k']}, {sc['r']}, {sc['num_erased']}, "
                    f"{{{er[0]}, {er[1]}, {er[2]}, {er[3]}}}, {sc['target']}, {sc['wan_start']}, "
                    f"{sc['naive_bits']}, {sc['naive_wan_bits']},\n")
            f.write("    {\n")
            for row in sc["H"]:
                f.write("      {" + ", ".join(str(x) for x in row) + "},\n")
            f.write("    },\n")
            f.write("    {" + ", ".join(str(x) for x in sc["b_bits"]) + "},\n")
            f.write("    {\n")
            for b_row in sc["betas"]:
                f.write("      {" + ", ".join(str(x) for x in b_row) + "},\n")
            f.write("    },\n")
            f.write("    {\n")
            for w_row in sc["weights"]:
                f.write("      {" + ", ".join(str(x) for x in w_row) + "},\n")
            f.write("    },\n")
            f.write("  },\n")
        f.write("};\n#endif\n")

    opt_json_path = os.path.join(base_dir, "optimality_push_results.json")
    with open(opt_json_path, "w") as f:
        json.dump({
            "rs_isal_cauchy_all_pos": rs_results,
            "mr_lrc_h2_joint3": mrlrc_results,
            "c22_norm_one_t3x17": {
                "grid": "C22 Norm-One T_{3x17}(1,1,2)",
                "naive_1glob_wan_bits": 128,
                "naive_2glob_wan_bits": 120,
                "wan_bits": c22_wan,
                "total_bits": c22_tot,
                "savings_vs_1glob_pct": round(c22_sav_1g, 2),
                "savings_vs_2glob_pct": round(c22_sav_2g, 2),
                "site0_bits": ranks_c22[:17],
                "site1_bits": ranks_c22[17:34],
                "site2_bits": ranks_c22[34:51],
            },
            "elapsed_sec": round(time.time() - t0, 2),
        }, f, indent=2)

    # Clean up temp build dir
    for fn in os.listdir(tmpdir):
        os.remove(os.path.join(tmpdir, fn))
    os.rmdir(tmpdir)
    print(f"\nOptimality push completed in {time.time() - t0:.2f}s. Exported bench_trace_repair_simd_tables.h")


if __name__ == "__main__":
    main()
