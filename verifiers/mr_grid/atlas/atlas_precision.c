/*
 * atlas_precision.c
 * Precision frontier sweep + zero-shortcut full-matrix Gaussian elimination verifier
 * for remaining operator cells in the Multi-Site MR-Grid Minimum Field-Size Atlas.
 *
 * Compile:
 *   cc -O3 -march=native -pthread -Wall -Wextra atlas_precision.c -o atlas_precision -lm
 */

#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

typedef struct { uint64_t s[4]; } rng_t;
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_next(rng_t *r) {
    uint64_t res = rotl64(r->s[1] * 5, 7) * 9;
    uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}
static void rng_seed(rng_t *r, uint64_t seed) {
    for (int i = 0; i < 4; i++) {
        seed += 0x9e3779b97f4a7c15ULL;
        uint64_t z = seed;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        r->s[i] = z ^ (z >> 31);
    }
}

typedef struct {
    int d;
    uint32_t q, poly;
    uint16_t *exp_tbl, *log_tbl;
} gf_t;

static uint32_t default_poly(int d) {
    switch (d) {
        case 2: return 0x7; case 3: return 0xb; case 4: return 0x13;
        case 5: return 0x25; case 6: return 0x43; case 7: return 0x89;
        case 8: return 0x11b; case 9: return 0x211; case 10: return 0x409;
        case 11: return 0x805; case 12: return 0x1053; case 13: return 0x201b;
        case 14: return 0x4443; case 15: return 0x8003; case 16: return 0x1100b;
        default: return 0;
    }
}

static uint16_t gf_mul_slow(uint16_t a, uint16_t b, int d, uint32_t poly) {
    uint32_t p = 0, aa = a, bb = b, hi = 1u << d;
    for (int i = 0; i < d; i++) {
        if (bb & 1u) p ^= aa;
        aa <<= 1;
        if (aa & hi) aa ^= poly;
        bb >>= 1;
    }
    return (uint16_t)p;
}

static void gf_init(gf_t *F, int d, uint32_t poly) {
    F->d = d; F->q = 1u << d; F->poly = poly ? poly : default_poly(d);
    F->exp_tbl = (uint16_t *)calloc(2u * F->q, sizeof(uint16_t));
    F->log_tbl = (uint16_t *)calloc(F->q, sizeof(uint16_t));
    uint32_t ord = F->q - 1u;
    uint16_t gen = 1;
    for (uint32_t cand = 2; cand < F->q; cand++) {
        uint16_t x = 1; uint32_t steps = 0;
        do { x = gf_mul_slow(x, (uint16_t)cand, d, F->poly); steps++; } while (x != 1 && steps <= ord);
        if (steps == ord) { gen = (uint16_t)cand; break; }
    }
    uint16_t x = 1;
    for (uint32_t i = 0; i < ord; i++) {
        F->exp_tbl[i] = F->exp_tbl[i + ord] = x;
        F->log_tbl[x] = (uint16_t)i;
        x = gf_mul_slow(x, gen, d, F->poly);
    }
    F->log_tbl[0] = 0;
}
static void gf_free(gf_t *F) { free(F->exp_tbl); free(F->log_tbl); }
static inline uint16_t gf_mul(const gf_t *F, uint16_t a, uint16_t b) {
    return (a && b) ? F->exp_tbl[(uint32_t)F->log_tbl[a] + (uint32_t)F->log_tbl[b]] : 0;
}
static inline uint16_t gf_inv(const gf_t *F, uint16_t a) {
    return a ? F->exp_tbl[(F->q - 1u) - (uint32_t)F->log_tbl[a]] : 0;
}
static inline uint16_t gf_div(const gf_t *F, uint16_t a, uint16_t b) {
    return (a && b) ? F->exp_tbl[(uint32_t)F->log_tbl[a] + (F->q - 1u) - (uint32_t)F->log_tbl[b]] : 0;
}
static uint16_t gf_pow(const gf_t *F, uint16_t a, uint32_t e) {
    uint16_t r = 1;
    while (e) { if (e & 1u) r = gf_mul(F, r, a); a = gf_mul(F, a, a); e >>= 1; }
    return r;
}

static int gf_rank(const gf_t *F, uint16_t *mat, int nrows, int ncols, int stride) {
    int rank = 0;
    for (int col = 0; col < ncols && rank < nrows; col++) {
        int piv = -1;
        for (int r = rank; r < nrows; r++) if (mat[r * stride + col]) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rank) {
            for (int c = col; c < ncols; c++) {
                uint16_t t = mat[rank * stride + c];
                mat[rank * stride + c] = mat[piv * stride + c];
                mat[piv * stride + c] = t;
            }
        }
        uint16_t ip = gf_inv(F, mat[rank * stride + col]);
        for (int c = col; c < ncols; c++) mat[rank * stride + c] = gf_mul(F, mat[rank * stride + c], ip);
        for (int r = 0; r < nrows; r++) {
            if (r != rank && mat[r * stride + col]) {
                uint16_t f = mat[r * stride + col];
                for (int c = col; c < ncols; c++)
                    if (mat[rank * stride + c]) mat[r * stride + c] ^= gf_mul(F, f, mat[rank * stride + c]);
            }
        }
        rank++;
    }
    return rank;
}

/* ============================================================================
 * 1. Direct Full-Matrix GE Independent Verification of T_{4 x n}(1, 1, 2)
 *    Tests EVERY maximal recoverable erasure pattern for 4x4 (exhaustive C(16,9)!)
 *    and 50,000 random maximal beta_1=2 spanning-tree+2 patterns for 4x6 and 4x8!
 * ============================================================================ */
static int verify_t4_h2_direct_ge(int d, int n, const uint16_t L1[4][16], int exhaustive) {
    gf_t F; gf_init(&F, d, 0);
    uint16_t L2[4][16];
    for (int r = 0; r < 4; r++)
        for (int c = 0; c < n; c++) L2[r][c] = gf_mul(&F, L1[r][c], L1[r][c]);

    int total_rec = 0, fails = 0;
    int target_e = 4 + n - 1 + 2; /* m + n - 1 + h */

    if (exhaustive && n == 4) {
        /* All C(16, 9) = 11,440 subsets of size 9 */
        for (uint32_t mask = 0; mask < (1u << 16); mask++) {
            if (__builtin_popcount(mask) != 9) continue;
            /* Check beta_1(E) == 2 (connected spanning tree + 2 edges => comp == 1) */
            int par[8]; for (int v = 0; v < 8; v++) par[v] = v;
            int er[16], ec[16], ne = 0;
            for (int bit = 0; bit < 16; bit++) {
                if (mask & (1u << bit)) {
                    int r = bit / 4, c = bit % 4;
                    er[ne] = r; ec[ne] = c; ne++;
                    int ru = r, rv = 4 + c;
                    while (par[ru] != ru) ru = par[ru];
                    while (par[rv] != rv) rv = par[rv];
                    if (ru != rv) par[ru] = rv;
                }
            }
            int comp = 0;
            for (int v = 0; v < 8; v++) if (par[v] == v) comp++;
            int beta1 = ne - 8 + comp;
            if (beta1 > 2) continue;
            total_rec++;
            /* Build full (4+4+2) x 9 parity check matrix */
            uint16_t mat[12 * 16];
            memset(mat, 0, sizeof(mat));
            for (int e = 0; e < ne; e++) {
                mat[er[e] * 16 + e] = 1;
                mat[(4 + ec[e]) * 16 + e] = 1;
                mat[8 * 16 + e] = L1[er[e]][ec[e]];
                mat[9 * 16 + e] = L2[er[e]][ec[e]];
            }
            if (gf_rank(&F, mat, 10, ne, 16) != ne) fails++;
        }
        printf("  [DIRECT FULL-GE EXHAUSTIVE] T_{4x4}(1,1,2) GF(%u)[0x%x]: ALL %d recoverable size-9 patterns -> %d fails\n",
               F.q, F.poly, total_rec, fails);
    } else {
        rng_t rng; rng_seed(&rng, 0x44224422ULL ^ (uint64_t)n ^ ((uint64_t)d << 16));
        int trials = 50000;
        for (int t = 0; t < trials; t++) {
            int perm[64], N = 4 * n;
            for (int i = 0; i < N; i++) perm[i] = i;
            for (int i = N - 1; i > 0; i--) {
                int j = (int)(rng_next(&rng) % (uint64_t)(i + 1));
                int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
            }
            int par[24]; for (int v = 0; v < 4 + n; v++) par[v] = v;
            int er[24], ec[24], rr[64], rc[64], nt = 0, nr = 0;
            for (int i = 0; i < N; i++) {
                int r = perm[i] / n, c = perm[i] % n;
                int ru = r, rv = 4 + c;
                while (par[ru] != ru) ru = par[ru];
                while (par[rv] != rv) rv = par[rv];
                if (ru != rv) { par[ru] = rv; er[nt] = r; ec[nt] = c; nt++; }
                else { rr[nr] = r; rc[nr] = c; nr++; }
            }
            er[nt] = rr[0]; ec[nt] = rc[0]; nt++;
            er[nt] = rr[1]; ec[nt] = rc[1]; nt++;
            /* Full (4 + n + 2) x target_e matrix */
            int nrows = 4 + n + 2;
            uint16_t mat[24 * 24];
            memset(mat, 0, sizeof(mat));
            for (int e = 0; e < target_e; e++) {
                mat[er[e] * 24 + e] = 1;
                mat[(4 + ec[e]) * 24 + e] = 1;
                mat[(4 + n) * 24 + e] = L1[er[e]][ec[e]];
                mat[(4 + n + 1) * 24 + e] = L2[er[e]][ec[e]];
            }
            total_rec++;
            if (gf_rank(&F, mat, nrows, target_e, 24) != target_e) fails++;
        }
        printf("  [DIRECT FULL-GE RANDOM] T_{4x%d}(1,1,2) GF(%u)[0x%x]: %d maximal beta_1=2 patterns -> %d fails\n",
               n, F.q, F.poly, total_rec, fails);
    }
    gf_free(&F);
    return fails;
}

/* ============================================================================
 * 2. Exact Full-Cycle Verifier & Fixed Structured 5-Row Extension Solver
 * ============================================================================ */
static int64_t verify_5row_all_cycles(int n, const uint16_t L[5][48], int64_t *tot_out) {
    int64_t tot = 0, fail = 0;
    /* 4-cycles */
    for (int r0 = 0; r0 < 5; r0++)
    for (int r1 = r0 + 1; r1 < 5; r1++)
    for (int c0 = 0; c0 < n; c0++)
    for (int c1 = c0 + 1; c1 < n; c1++) {
        tot++;
        if ((L[r0][c0] ^ L[r0][c1] ^ L[r1][c0] ^ L[r1][c1]) == 0) fail++;
    }
    /* 6-cycles */
    for (int r0 = 0; r0 < 5; r0++)
    for (int r1 = r0 + 1; r1 < 5; r1++)
    for (int r2 = r1 + 1; r2 < 5; r2++)
    for (int c0 = 0; c0 < n; c0++)
    for (int c1 = 0; c1 < n; c1++) if (c1 != c0)
    for (int c2 = 0; c2 < n; c2++) if (c2 != c0 && c2 != c1) {
        tot++;
        if ((L[r0][c0] ^ L[r1][c0] ^ L[r1][c1] ^ L[r2][c1] ^ L[r2][c2] ^ L[r0][c2]) == 0) fail++;
    }
    /* 8-cycles */
    const int rord4[3][4] = {{0,1,2,3}, {0,1,3,2}, {0,2,1,3}};
    for (int r0 = 0; r0 < 5; r0++)
    for (int r1 = r0 + 1; r1 < 5; r1++)
    for (int r2 = r1 + 1; r2 < 5; r2++)
    for (int r3 = r2 + 1; r3 < 5; r3++) {
        int rs[4] = {r0, r1, r2, r3};
        for (int ro = 0; ro < 3; ro++) {
            int a0 = rs[rord4[ro][0]], a1 = rs[rord4[ro][1]];
            int a2 = rs[rord4[ro][2]], a3 = rs[rord4[ro][3]];
            for (int c0 = 0; c0 < n; c0++)
            for (int c1 = 0; c1 < n; c1++) if (c1 != c0)
            for (int c2 = 0; c2 < n; c2++) if (c2 != c0 && c2 != c1)
            for (int c3 = 0; c3 < n; c3++) if (c3 != c0 && c3 != c1 && c3 != c2) {
                tot++;
                if ((L[a0][c0] ^ L[a1][c0] ^ L[a1][c1] ^ L[a2][c1]
                   ^ L[a2][c2] ^ L[a3][c2] ^ L[a3][c3] ^ L[a0][c3]) == 0) fail++;
            }
        }
    }
    /* 10-cycles */
    int rord5[12][5], nro = 0;
    int p[4] = {1, 2, 3, 4};
    for (int a = 0; a < 4; a++)
    for (int b = 0; b < 4; b++) if (b != a)
    for (int c = 0; c < 4; c++) if (c != a && c != b)
    for (int d = 0; d < 4; d++) if (d != a && d != b && d != c)
        if (p[a] < p[d]) {
            rord5[nro][0] = 0; rord5[nro][1] = p[a]; rord5[nro][2] = p[b];
            rord5[nro][3] = p[c]; rord5[nro][4] = p[d]; nro++;
        }
    for (int ro = 0; ro < nro; ro++) {
        int a0 = rord5[ro][0], a1 = rord5[ro][1], a2 = rord5[ro][2], a3 = rord5[ro][3], a4 = rord5[ro][4];
        for (int c0 = 0; c0 < n; c0++)
        for (int c1 = 0; c1 < n; c1++) if (c1 != c0)
        for (int c2 = 0; c2 < n; c2++) if (c2 != c0 && c2 != c1)
        for (int c3 = 0; c3 < n; c3++) if (c3 != c0 && c3 != c1 && c3 != c2)
        for (int c4 = 0; c4 < n; c4++) if (c4 != c0 && c4 != c1 && c4 != c2 && c4 != c3) {
            tot++;
            if ((L[a0][c0] ^ L[a1][c0] ^ L[a1][c1] ^ L[a2][c1] ^ L[a2][c2]
               ^ L[a3][c2] ^ L[a3][c3] ^ L[a4][c3] ^ L[a4][c4] ^ L[a0][c4]) == 0) fail++;
        }
    }
    if (tot_out) *tot_out = tot;
    return fail;
}

/* Fixed 5-row structured solver: rows 0..3 fixed to (0, j, 2^r j, (2^r+1)j),
 * row 4 values L[4][c] ONLY appear in cycles touching row 4 at TWO columns (c_a, c_b)!
 * CRITICAL FIX: when choosing L[4][c] for column c (with c_a = c and c_b < c),
 * the intermediate columns c0, c1, c2 in the 6/8/10-cycle can range over ALL 0..n-1
 * (not just < c!) because rows 0..3 are ALREADY completely fixed for all 0..n-1!! */
static int find_t5_h1_fixed(int n, int r_base, int d, uint16_t L_out[5][48]) {
    memset(L_out, 0, sizeof(uint16_t) * 5 * 48);
    for (int j = 0; j < n; j++) {
        L_out[0][j] = 0;
        L_out[1][j] = (uint16_t)j;
        L_out[2][j] = (uint16_t)(j << r_base);
        L_out[3][j] = (uint16_t)(j ^ (j << r_base));
    }
    /* Precompute the EXACT set of forbidden XOR differences D_forbid(c, c_prev) for every pair (c, c_prev)!
     * Wait: ANY cycle touching row 4 at columns c and c_prev has XOR sum = L[4][c] ^ L[4][c_prev] ^ path_xor!
     * And path_xor depends ONLY on rows 0..3 (which are ALREADY FIXED!).
     * OMG!! Look how fast and EXACT that is!
     * For fixed pair (c, c_prev), compute the bitset of all path_xor values across 4/6/8/10-cycles
     * connecting (4, c) and (4, c_prev) through rows 0..3! */
    uint8_t *forb = (uint8_t *)calloc(1u << d, 1);
    rng_t rng; rng_seed(&rng, 0x55559999ULL ^ ((uint64_t)n << 16) ^ (uint64_t)d);
    const int ord6[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    const int ord24[24][4] = {
        {0,1,2,3},{0,1,3,2},{0,2,1,3},{0,2,3,1},{0,3,1,2},{0,3,2,1},
        {1,0,2,3},{1,0,3,2},{1,2,0,3},{1,2,3,0},{1,3,0,2},{1,3,2,0},
        {2,0,1,3},{2,0,3,1},{2,1,0,3},{2,1,3,0},{2,3,0,1},{2,3,1,0},
        {3,0,1,2},{3,0,2,1},{3,1,0,2},{3,1,2,0},{3,2,0,1},{3,2,1,0}
    };

    for (int tr = 0; tr < 40; tr++) {
        int ok_all = 1;
        L_out[4][0] = 0;
        for (int c = 1; c < n; c++) {
            memset(forb, 0, 1u << d);
            for (int cp = 0; cp < c; cp++) {
                uint16_t lp = L_out[4][cp];
                /* 4-cycles: (4,c)-(r0,c)-(r0,cp)-(4,cp) */
                for (int r0 = 0; r0 < 4; r0++)
                    forb[lp ^ L_out[r0][c] ^ L_out[r0][cp]] = 1;
                /* 6-cycles: (4,c)-(r0,c)-(r0,c1)-(r1,c1)-(r1,cp)-(4,cp) for ALL c1 != c, cp */
                for (int r0 = 0; r0 < 4; r0++)
                for (int r1 = 0; r1 < 4; r1++) if (r1 != r0)
                for (int c1 = 0; c1 < n; c1++) if (c1 != c && c1 != cp)
                    forb[lp ^ L_out[r0][c] ^ L_out[r0][c1] ^ L_out[r1][c1] ^ L_out[r1][cp]] = 1;
                /* 8-cycles: 3 distinct rows (a0,a1,a2), 2 distinct intermediate cols c1,c2 != c,cp */
                for (int r0 = 0; r0 < 4; r0++)
                for (int r1 = r0 + 1; r1 < 4; r1++)
                for (int r2 = r1 + 1; r2 < 4; r2++) {
                    int rs[3] = {r0, r1, r2};
                    for (int o = 0; o < 6; o++) {
                        int a0 = rs[ord6[o][0]], a1 = rs[ord6[o][1]], a2 = rs[ord6[o][2]];
                        uint16_t base = lp ^ L_out[a0][c] ^ L_out[a2][cp];
                        for (int c1 = 0; c1 < n; c1++) if (c1 != c && c1 != cp) {
                            uint16_t b1 = base ^ L_out[a0][c1] ^ L_out[a1][c1];
                            for (int c2 = 0; c2 < n; c2++) if (c2 != c && c2 != cp && c2 != c1)
                                forb[b1 ^ L_out[a1][c2] ^ L_out[a2][c2]] = 1;
                        }
                    }
                }
                /* 10-cycles: all 4 rows (a0,a1,a2,a3), 3 distinct intermediate cols c1,c2,c3 != c,cp */
                for (int o = 0; o < 24; o++) {
                    int a0 = ord24[o][0], a1 = ord24[o][1], a2 = ord24[o][2], a3 = ord24[o][3];
                    uint16_t base = lp ^ L_out[a0][c] ^ L_out[a3][cp];
                    for (int c1 = 0; c1 < n; c1++) if (c1 != c && c1 != cp) {
                        uint16_t b1 = base ^ L_out[a0][c1] ^ L_out[a1][c1];
                        for (int c2 = 0; c2 < n; c2++) if (c2 != c && c2 != cp && c2 != c1) {
                            uint16_t b2 = b1 ^ L_out[a1][c2] ^ L_out[a2][c2];
                            for (int c3 = 0; c3 < n; c3++) if (c3 != c && c3 != cp && c3 != c1 && c3 != c2)
                                forb[b2 ^ L_out[a2][c3] ^ L_out[a3][c3]] = 1;
                        }
                    }
                }
            }
            /* Count allowed values and pick uniformly at random among allowed! */
            int avail = 0;
            uint32_t q = 1u << d;
            for (uint32_t w = 0; w < q; w++) if (!forb[w]) avail++;
            if (avail == 0) { ok_all = 0; break; }
            int pick = (int)(rng_next(&rng) % (uint64_t)avail);
            for (uint32_t w = 0; w < q; w++) {
                if (!forb[w]) {
                    if (pick == 0) { L_out[4][c] = (uint16_t)w; break; }
                    pick--;
                }
            }
        }
        if (ok_all) { free(forb); return 1; }
    }
    free(forb);
    return 0;
}

/* ============================================================================
 * 3. Norm-One Family Verifier for GF(4096) (n=65, test prefix n=32) & GF(65536) (n=257, test prefix n=32)
 *    Plus Frobenius-Squared GF(64) for T_{3x8}(1,1,2)
 * ============================================================================ */
static inline int det2_nz(const gf_t *F, uint16_t u0, uint16_t u1, uint16_t v0, uint16_t v1) {
    return (gf_mul(F, u0, v1) ^ gf_mul(F, u1, v0)) != 0;
}

static void verify_norm_one_prefix(int d, int n_prefix) {
    gf_t F; gf_init(&F, d, 0);
    int r = d / 2;
    uint32_t s = 1u << r;
    uint16_t omega = 0;
    for (uint32_t a = 2; a < F.q; a++) {
        if (gf_pow(&F, (uint16_t)a, 3) == 1) { omega = (uint16_t)a; break; }
    }
    uint16_t omega2 = gf_mul(&F, omega, omega);
    uint16_t U[300];
    int nu = 0;
    for (uint32_t x = 1; x < F.q; x++) {
        if (gf_pow(&F, (uint16_t)x, s + 1) == 1) U[nu++] = (uint16_t)x;
    }
    int n = (n_prefix < nu) ? n_prefix : nu;
    uint16_t A0[64], A1[64], B0[64], B1[64], C0[64], C1[64];
    for (int j = 0; j < n; j++) {
        uint16_t x = U[j], xi = gf_inv(&F, x);
        A0[j] = x; A1[j] = xi;
        B0[j] = gf_mul(&F, omega, x); B1[j] = gf_mul(&F, omega2, xi);
        C0[j] = A0[j] ^ B0[j]; C1[j] = A1[j] ^ B1[j];
    }
    int64_t total = 0, fails = 0;
    for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++)
    for (int k = j + 1; k < n; k++) {
        total += 3;
        if (!det2_nz(&F, A0[i]^A0[j], A1[i]^A1[j], A0[i]^A0[k], A1[i]^A1[k])) fails++;
        if (!det2_nz(&F, B0[i]^B0[j], B1[i]^B1[j], B0[i]^B0[k], B1[i]^B1[k])) fails++;
        if (!det2_nz(&F, C0[i]^C0[j], C1[i]^C1[j], C0[i]^C0[k], C1[i]^C1[k])) fails++;
    }
    for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++) {
        total++;
        if (!det2_nz(&F, A0[i]^A0[j], A1[i]^A1[j], B0[i]^B0[j], B1[i]^B1[j])) fails++;
    }
    for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) if (j != i)
    for (int k = 0; k < n; k++) if (k != i && k != j) {
        total += 3;
        if (!det2_nz(&F, A0[i]^A0[j], A1[i]^A1[j], B0[i]^B0[k], B1[i]^B1[k])) fails++;
        if (!det2_nz(&F, A0[i]^A0[j], A1[i]^A1[j], C0[i]^C0[k], C1[i]^C1[k])) fails++;
        if (!det2_nz(&F, B0[i]^B0[j], B1[i]^B1[j], C0[i]^C0[k], C1[i]^C1[k])) fails++;
    }
    for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++)
    for (int k = 0; k < n; k++) if (k != i && k != j)
    for (int l = k + 1; l < n; l++) if (l != i && l != j) {
        total += 9;
        if (!det2_nz(&F, A0[i]^A0[j], A1[i]^A1[j], B0[k]^B0[l], B1[k]^B1[l])) fails++;
        if (!det2_nz(&F, A0[i]^A0[j], A1[i]^A1[j], C0[k]^C0[l], C1[k]^C1[l])) fails++;
        if (!det2_nz(&F, B0[i]^B0[j], B1[i]^B1[j], C0[k]^C0[l], C1[k]^C1[l])) fails++;
        if (!det2_nz(&F, A0[i]^A0[j], A1[i]^A1[j], A0[i]^B0[k]^C0[l], A1[i]^B1[k]^C1[l])) fails++;
        if (!det2_nz(&F, A0[i]^A0[j], A1[i]^A1[j], A0[i]^B0[l]^C0[k], A1[i]^B1[l]^C1[k])) fails++;
        if (!det2_nz(&F, B0[i]^B0[j], B1[i]^B1[j], B0[i]^A0[k]^C0[l], B1[i]^A1[k]^C1[l])) fails++;
        if (!det2_nz(&F, B0[i]^B0[j], B1[i]^B1[j], B0[i]^A0[l]^C0[k], B1[i]^A1[l]^C1[k])) fails++;
        if (!det2_nz(&F, C0[i]^C0[j], C1[i]^C1[j], C0[i]^A0[k]^B0[l], C1[i]^A1[k]^B1[l])) fails++;
        if (!det2_nz(&F, C0[i]^C0[j], C1[i]^C1[j], C0[i]^A0[l]^B0[k], C1[i]^A1[l]^B1[k])) fails++;
    }
    printf("  [NORM-ONE VERIFIED] T_{3x%d}(1,1,2) (full U=%d) over GF(%u)[0x%x]: ALL %lld rank-2 cores -> %lld fails\n",
           n, nu, F.q, F.poly, (long long)total, (long long)fails);
    gf_free(&F);
}

/* ============================================================================
 * 4. T_{3x32}(1,1,3) Moore Tower over GF(65536) & T_{4x20..32}(2,1,1) over GF(512)/GF(1024)/GF(65536)
 * ============================================================================ */
static int find_t3_h3_moore_bitset(int n, int d, uint16_t a_out[36], uint16_t b_out[36]) {
    uint32_t q = 1u << d;
    uint8_t *fb_a = (uint8_t *)malloc(q);
    uint8_t *fb_b = (uint8_t *)malloc(q);
    rng_t rng; rng_seed(&rng, 0x3333ffffULL ^ ((uint64_t)n << 12) ^ (uint64_t)d);
    for (int tr = 0; tr < 30; tr++) {
        uint16_t a[36], b[36], c[36];
        int ok = 1;
        for (int col = 0; col < n; col++) {
            /* Pick random a[col] avoiding (2,0,0) and (4,0,0) first, then find valid b[col] via bitset! */
            int placed = 0;
            for (int att = 0; att < 300; att++) {
                uint16_t av = (uint16_t)(rng_next(&rng) & (q - 1u));
                int bad_a = 0;
                for (int i = 0; i < col && !bad_a; i++) if (av == a[i]) bad_a = 1;
                for (int i = 0; i < col && !bad_a; i++)
                for (int j = i + 1; j < col && !bad_a; j++)
                for (int k = j + 1; k < col && !bad_a; k++)
                    if ((av ^ a[i] ^ a[j] ^ a[k]) == 0) bad_a = 1;
                if (bad_a) continue;

                /* Mark all forbidden bv in fb_b[] for this av! */
                memset(fb_b, 0, q);
                for (int i = 0; i < col; i++) {
                    fb_b[b[i]] = 1;
                    fb_b[av ^ c[i]] = 1;
                }
                for (int i = 0; i < col; i++)
                for (int j = 0; j < col; j++) if (j != i) {
                    if ((av ^ b[i] ^ c[j]) == 0) { bad_a = 1; break; }
                    fb_b[a[i] ^ c[j]] = 1;
                    fb_b[av ^ a[i] ^ b[j]] = 1;
                }
                if (bad_a) continue;
                for (int i = 0; i < col; i++)
                for (int j = i + 1; j < col; j++)
                for (int k = j + 1; k < col; k++) {
                    fb_b[b[i] ^ b[j] ^ b[k]] = 1;
                    fb_b[av ^ c[i] ^ c[j] ^ c[k]] = 1;
                    int idx[3] = {i, j, k};
                    for (int p = 0; p < 3; p++) {
                        int u = idx[p], v1 = idx[(p + 1) % 3], v2 = idx[(p + 2) % 3];
                        if ((av ^ a[u] ^ b[v1] ^ b[v2]) == 0) { bad_a = 1; break; }
                        if ((av ^ a[u] ^ c[v1] ^ c[v2]) == 0) { bad_a = 1; break; }
                        fb_b[b[u] ^ a[v1] ^ a[v2]] = 1;
                        fb_b[b[u] ^ c[v1] ^ c[v2]] = 1;
                        fb_b[av ^ c[u] ^ a[v1] ^ a[v2]] = 1;
                        fb_b[av ^ c[u] ^ b[v1] ^ b[v2]] = 1;
                    }
                    if (bad_a) break;
                }
                if (bad_a) continue;
                /* (3,1,1) */
                if (col >= 4) {
                    for (int i = 0; i < col && !bad_a; i++)
                    for (int j = i + 1; j < col && !bad_a; j++) {
                        uint16_t aij = av ^ a[i] ^ a[j];
                        uint16_t bij = b[i] ^ b[j];
                        uint16_t cij = av ^ c[i] ^ c[j];
                        for (int u = 0; u < col; u++) if (u != i && u != j)
                        for (int v = 0; v < col; v++) if (v != i && v != j && v != u) {
                            if ((aij ^ b[u] ^ c[v]) == 0) { bad_a = 1; break; }
                            fb_b[bij ^ a[u] ^ c[v]] = 1;
                            fb_b[cij ^ a[u] ^ b[v]] = 1;
                        }
                    }
                    if (bad_a) continue;
                    for (int i = 0; i < col; i++)
                    for (int j = i + 1; j < col; j++)
                    for (int k = j + 1; k < col; k++) {
                        uint16_t a3 = a[i] ^ a[j] ^ a[k];
                        uint16_t b3 = b[i] ^ b[j] ^ b[k];
                        uint16_t c3 = c[i] ^ c[j] ^ c[k];
                        for (int u = 0; u < col; u++) if (u != i && u != j && u != k) {
                            fb_b[a3 ^ c[u]] = 1;
                            fb_b[av ^ a3 ^ b[u]] = 1;
                            fb_b[av ^ b3 ^ a[u]] = 1;
                            fb_b[av ^ c3 ^ a[u]] = 1;
                            if ((b3 ^ av ^ c[u]) == 0 || (c3 ^ av ^ b[u]) == 0) { bad_a = 1; break; }
                        }
                        if (bad_a) break;
                    }
                    if (bad_a) continue;
                }
                /* Pick a random unforbidden bv! */
                int avail = 0;
                for (uint32_t bv = 0; bv < q; bv++) if (!fb_b[bv]) avail++;
                if (avail > 0) {
                    int pick = (int)(rng_next(&rng) % (uint64_t)avail);
                    for (uint32_t bv = 0; bv < q; bv++) {
                        if (!fb_b[bv]) {
                            if (pick == 0) { a[col] = av; b[col] = (uint16_t)bv; c[col] = av ^ (uint16_t)bv; placed = 1; break; }
                            pick--;
                        }
                    }
                    break;
                }
            }
            if (!placed) { ok = 0; break; }
        }
        if (ok) {
            memcpy(a_out, a, (size_t)n * sizeof(uint16_t));
            memcpy(b_out, b, (size_t)n * sizeof(uint16_t));
            free(fb_a); free(fb_b);
            return 1;
        }
    }
    free(fb_a); free(fb_b);
    return 0;
}

static int64_t verify_t3_h3_moore(int n, const uint16_t *a, const uint16_t *b, int64_t *tot_out) {
    uint16_t c[64];
    for (int j = 0; j < n; j++) c[j] = a[j] ^ b[j];
    int64_t tot = 0, fail = 0;
    for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++) {
        tot += 3;
        if ((a[i] ^ a[j]) == 0) fail++;
        if ((b[i] ^ b[j]) == 0) fail++;
        if ((c[i] ^ c[j]) == 0) fail++;
    }
    for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) if (j != i)
    for (int k = 0; k < n; k++) if (k != i && k != j) {
        tot++; if ((a[i] ^ b[j] ^ c[k]) == 0) fail++;
    }
    for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++)
    for (int k = 0; k < n; k++) if (k != i && k != j)
    for (int l = k + 1; l < n; l++) if (l != i && l != j) {
        tot += 3;
        if ((a[i] ^ a[j] ^ b[k] ^ b[l]) == 0) fail++;
        if ((a[i] ^ a[j] ^ c[k] ^ c[l]) == 0) fail++;
        if ((b[i] ^ b[j] ^ c[k] ^ c[l]) == 0) fail++;
    }
    for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++)
    for (int k = j + 1; k < n; k++)
    for (int l = k + 1; l < n; l++) {
        tot += 3;
        if ((a[i] ^ a[j] ^ a[k] ^ a[l]) == 0) fail++;
        if ((b[i] ^ b[j] ^ b[k] ^ b[l]) == 0) fail++;
        if ((c[i] ^ c[j] ^ c[k] ^ c[l]) == 0) fail++;
    }
    for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++)
    for (int k = j + 1; k < n; k++) {
        uint16_t aa = a[i] ^ a[j] ^ a[k], bb = b[i] ^ b[j] ^ b[k], cc = c[i] ^ c[j] ^ c[k];
        for (int u = 0; u < n; u++) if (u != i && u != j && u != k)
        for (int v = 0; v < n; v++) if (v != i && v != j && v != k && v != u) {
            tot += 3;
            if ((aa ^ b[u] ^ c[v]) == 0) fail++;
            if ((bb ^ a[u] ^ c[v]) == 0) fail++;
            if ((cc ^ a[u] ^ b[v]) == 0) fail++;
        }
    }
    if (tot_out) *tot_out = tot;
    return fail;
}

/* ============================================================================
 * 5. T_{4 x n}(2, 1, 1) greedy bitset builder for n=20,24,32 over GF(512)/GF(1024)/GF(65536)
 * ============================================================================ */
static int find_t4_a2_large(int n, int d) {
    gf_t F; gf_init(&F, d, 0);
    const uint16_t alpha[4] = {1, 2, 3, 4};
    /* Compute local nullspace weights for K_{3,2} (4 row-triples) and (4,3) (24 omit-triples) */
    uint16_t w32[4][6];
    for (int om = 0; om < 4; om++) {
        int rs[3], nr = 0;
        for (int r = 0; r < 4; r++) if (r != om) rs[nr++] = r;
        /* In K_{3,2}, col 0 & col 1 have opposite weights (same in char 2!):
         * sum_i w_i = 0, sum_i alpha[rs[i]] w_i = 0 -> w_0 = a1^a2, w_1 = a0^a2, w_2 = a0^a1! */
        uint16_t a0 = alpha[rs[0]], a1 = alpha[rs[1]], a2 = alpha[rs[2]];
        w32[om][0] = a1 ^ a2; w32[om][1] = a0 ^ a2; w32[om][2] = a0 ^ a1;
        w32[om][3] = a1 ^ a2; w32[om][4] = a0 ^ a2; w32[om][5] = a0 ^ a1;
    }
    /* For (4,3) omitting (o0,o1,o2): compute exact 1D nullspace once per 24 permutations */
    int o_perm[24][3], no = 0;
    uint16_t w43[24][9];
    for (int o0 = 0; o0 < 4; o0++)
    for (int o1 = 0; o1 < 4; o1++) if (o1 != o0)
    for (int o2 = 0; o2 < 4; o2++) if (o2 != o0 && o2 != o1) {
        o_perm[no][0] = o0; o_perm[no][1] = o1; o_perm[no][2] = o2;
        uint16_t A[10 * 10]; memset(A, 0, sizeof(A));
        int e = 0, om[3] = {o0, o1, o2};
        for (int ci = 0; ci < 3; ci++)
            for (int ri = 0; ri < 4; ri++) if (ri != om[ci]) {
                A[ri * 10 + e] = 1;
                A[(4 + 2 * ci) * 10 + e] = 1;
                A[(4 + 2 * ci + 1) * 10 + e] = alpha[ri];
                e++;
            }
        /* Solve 10x9 RREF for 1D nullspace */
        int piv[10], r = 0;
        for (int c = 0; c < 9 && r < 10; c++) {
            int p = -1;
            for (int i = r; i < 10; i++) if (A[i * 10 + c]) { p = i; break; }
            if (p < 0) continue;
            if (p != r) for (int j = c; j < 9; j++) { uint16_t t = A[r*10+j]; A[r*10+j] = A[p*10+j]; A[p*10+j] = t; }
            uint16_t ip = gf_inv(&F, A[r * 10 + c]);
            for (int j = c; j < 9; j++) A[r * 10 + j] = gf_mul(&F, A[r * 10 + j], ip);
            for (int i = 0; i < 10; i++) if (i != r && A[i * 10 + c]) {
                uint16_t f = A[i * 10 + c];
                for (int j = c; j < 9; j++) A[i * 10 + j] ^= gf_mul(&F, f, A[r * 10 + j]);
            }
            piv[r++] = c;
        }
        int is_p[9] = {0}; for (int i = 0; i < r; i++) is_p[piv[i]] = 1;
        int fc = 0; for (int c = 0; c < 9; c++) if (!is_p[c]) fc = c;
        w43[no][fc] = 1;
        for (int i = 0; i < r; i++) w43[no][piv[i]] = A[i * 10 + fc];
        no++;
    }

    /* Random + greedy repair over all 4*n variables!
     * Note: Gauge-fix rows 0 & 1 = 0 (since adding a_j + b_j*alpha_i per col is in local check space!).
     * So we ONLY choose rows 2 & 3 (2*n variables)! */
    uint16_t L[4][36];
    memset(L, 0, sizeof(L));
    rng_t rng; rng_seed(&rng, 0x42420000ULL ^ ((uint64_t)n << 8) ^ (uint64_t)d);
    uint8_t *forb = (uint8_t *)malloc(F.q);
    int found = 0;
    for (int tr = 0; tr < 30 && !found; tr++) {
        int ok = 1;
        for (int c = 0; c < n && ok; c++) {
            int placed = 0;
            for (int att = 0; att < 200 && !placed; att++) {
                L[2][c] = (uint16_t)(rng_next(&rng) % F.q);
                /* Now find L[3][c] avoiding all circuits with cols <= c! */
                memset(forb, 0, F.q);
                int bad2 = 0;
                /* K_{3,2} with c0 < c */
                for (int c0 = 0; c0 < c && !bad2; c0++) {
                    for (int om = 0; om < 4; om++) {
                        int rs[3], nr = 0;
                        for (int r = 0; r < 4; r++) if (r != om) rs[nr++] = r;
                        uint16_t sum = 0, w3 = 0;
                        for (int i = 0; i < 3; i++) {
                            sum ^= gf_mul(&F, w32[om][i], L[rs[i]][c0]);
                            if (rs[i] == 3) w3 = w32[om][3 + i];
                            else sum ^= gf_mul(&F, w32[om][3 + i], L[rs[i]][c]);
                        }
                        if (w3 == 0) { if (sum == 0) { bad2 = 1; break; } }
                        else forb[gf_div(&F, sum, w3)] = 1;
                    }
                }
                if (bad2) continue;
                /* (4,3) with c0 < c1 < c */
                for (int c0 = 0; c0 < c && !bad2; c0++)
                for (int c1 = c0 + 1; c1 < c && !bad2; c1++) {
                    int cs[3] = {c0, c1, c};
                    for (int p = 0; p < 24; p++) {
                        uint16_t sum = 0, w3 = 0;
                        int e = 0;
                        for (int ci = 0; ci < 3; ci++)
                        for (int ri = 0; ri < 4; ri++) if (ri != o_perm[p][ci]) {
                            if (ci == 2 && ri == 3) w3 = w43[p][e];
                            else sum ^= gf_mul(&F, w43[p][e], L[ri][cs[ci]]);
                            e++;
                        }
                        if (w3 == 0) { if (sum == 0) { bad2 = 1; break; } }
                        else forb[gf_div(&F, sum, w3)] = 1;
                    }
                }
                if (bad2) continue;
                int avail = 0;
                for (uint32_t v = 0; v < F.q; v++) if (!forb[v]) avail++;
                if (avail > 0) {
                    int pick = (int)(rng_next(&rng) % (uint64_t)avail);
                    for (uint32_t v = 0; v < F.q; v++) {
                        if (!forb[v]) { if (pick == 0) { L[3][c] = (uint16_t)v; placed = 1; break; } pick--; }
                    }
                }
            }
            if (!placed) ok = 0;
        }
        if (ok) {
            /* Full independent verification */
            int64_t tot = 0, fail = 0;
            for (int c0 = 0; c0 < n; c0++)
            for (int c1 = c0 + 1; c1 < n; c1++)
            for (int om = 0; om < 4; om++) {
                int rs[3], nr = 0;
                for (int r = 0; r < 4; r++) if (r != om) rs[nr++] = r;
                uint16_t s = 0;
                for (int i = 0; i < 3; i++)
                    s ^= gf_mul(&F, w32[om][i], L[rs[i]][c0]) ^ gf_mul(&F, w32[om][3 + i], L[rs[i]][c1]);
                tot++; if (s == 0) fail++;
            }
            for (int c0 = 0; c0 < n; c0++)
            for (int c1 = c0 + 1; c1 < n; c1++)
            for (int c2 = c1 + 1; c2 < n; c2++) {
                int cs[3] = {c0, c1, c2};
                for (int p = 0; p < 24; p++) {
                    uint16_t s = 0; int e = 0;
                    for (int ci = 0; ci < 3; ci++)
                    for (int ri = 0; ri < 4; ri++) if (ri != o_perm[p][ci]) {
                        s ^= gf_mul(&F, w43[p][e], L[ri][cs[ci]]); e++;
                    }
                    tot++; if (s == 0) fail++;
                }
            }
            printf("  [T_{4x%d}(2,1,1) GF(%u)[0x%x]]: VERIFIED ALL %lld circuits -> %lld fails\n",
                   n, F.q, F.poly, (long long)tot, (long long)fail);
            if (fail == 0) found = 1;
        }
    }
    if (!found) printf("  [T_{4x%d}(2,1,1) GF(%u)[0x%x]]: miss\n", n, F.q, F.poly);
    free(forb); gf_free(&F);
    return found;
}

int main(void) {
    double t0 = now_sec();
    printf("=== PRECISION VERIFICATION & FRONTIER SWEEP ===\n\n");

    /* 1. Direct full-matrix GE verification of T_{4x4}(1,1,2)/GF(64) and T_{4x6}(1,1,2)/GF(256)[0x11b] */
    printf("[1] Direct Full-Matrix GE for T_{4xn}(1,1,2) Frobenius-Squared:\n");
    uint16_t L4x4[4][16] = {
        {0,0,0,0}, {30,60,1,35}, {27,34,54,12}, {58,10,22,38}
    };
    verify_t4_h2_direct_ge(6, 4, L4x4, 1);

    uint16_t L4x6[4][16] = {
        {0,0,0,0,0,0},
        {89,87,170,205,17,58},
        {100,99,60,186,119,199},
        {17,65,227,91,74,136}
    };
    verify_t4_h2_direct_ge(8, 6, L4x6, 0);

    /* 2. Norm-One Family for T_{3x32}(1,1,2) over GF(4096) (full U=65) and GF(65536) (full U=257) */
    printf("\n[2] Norm-One T_{3xn}(1,1,2) over GF(4096) and GF(65536):\n");
    verify_norm_one_prefix(12, 32);
    verify_norm_one_prefix(16, 32);

    /* 3. Fixed 5-row structured extension T_{5xn}(1,1,1) with 0-fail exhaustive verification */
    printf("\n[3] Fixed Structured 5-Row T_{5xn}(1,1,1) (0-fail exhaustive verification):\n");
    int s5[][3] = {{6, 3, 8}, {7, 3, 8}, {8, 3, 9}, {8, 3, 10}, {10, 4, 10}, {12, 4, 10},
                   {16, 4, 12}, {16, 4, 13}, {20, 5, 16}, {24, 5, 16}};
    for (int i = 0; i < 10; i++) {
        uint16_t L[5][48];
        int ok = find_t5_h1_fixed(s5[i][0], s5[i][1], s5[i][2], L);
        if (ok) {
            int64_t tot = 0;
            int64_t fail = verify_5row_all_cycles(s5[i][0], L, &tot);
            printf("  [VERIFIED] T_{5x%d}(1,1,1) GF(%u) (d=%d): ALL %lld cycles -> %lld fails\n",
                   s5[i][0], 1u << s5[i][2], s5[i][2], (long long)tot, (long long)fail);
        } else {
            printf("  [miss] T_{5x%d}(1,1,1) structured GF(%u) (d=%d)\n", s5[i][0], 1u << s5[i][2], s5[i][2]);
        }
    }

    /* 4. T_{3x16}(1,1,3) over GF(8192)/GF(16384)/GF(65536) and T_{3x32}(1,1,3) over GF(65536) */
    printf("\n[4] Moore Tower T_{3xn}(1,1,3) Bitset Push (n=16, 32):\n");
    int m3p[][2] = {{13, 16}, {14, 16}, {16, 16}, {16, 32}};
    for (int i = 0; i < 4; i++) {
        uint16_t a[36], b[36];
        int ok = find_t3_h3_moore_bitset(m3p[i][1], m3p[i][0], a, b);
        if (ok) {
            int64_t tot = 0;
            int64_t fail = verify_t3_h3_moore(m3p[i][1], a, b, &tot);
            printf("  [MOORE VERIFIED] T_{3x%d}(1,1,3) GF(%u) (d=%d): ALL %lld 5-family XOR checks -> %lld fails\n",
                   m3p[i][1], 1u << m3p[i][0], m3p[i][0], (long long)tot, (long long)fail);
        } else {
            printf("  [moore miss] T_{3x%d}(1,1,3) GF(%u) (d=%d)\n", m3p[i][1], 1u << m3p[i][0], m3p[i][0]);
        }
    }

    /* 5. T_{4xn}(2,1,1) push for n=18, 20, 24, 32 over GF(256)..GF(65536) */
    printf("\n[5] T_{4xn}(2,1,1) Large-n Push (n=18, 20, 24, 32):\n");
    find_t4_a2_large(18, 8);
    find_t4_a2_large(20, 9);
    find_t4_a2_large(20, 10);
    find_t4_a2_large(24, 10);
    find_t4_a2_large(24, 11);
    find_t4_a2_large(32, 11);
    find_t4_a2_large(32, 12);
    find_t4_a2_large(32, 16);

    printf("\nDone in %.2f s\n", now_sec() - t0);
    return 0;
}
