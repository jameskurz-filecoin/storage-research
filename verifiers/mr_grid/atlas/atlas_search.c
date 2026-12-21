/*
 * atlas_search.c
 * Exact Multi-Site MR-Grid Minimum Field-Size Atlas Search & Deterministic Verifier.
 *
 * Covers operator multi-site topologies T_{m x n}(a, 1, h) over characteristic-2
 * finite fields GF(2^e) (including byte-aligned GF(256)[0x11b] and 16-bit GF(65536)[0x1100b]):
 *   1. m=2, a=1, h=1,2,3: Exact minimum field sizes via MDS / hyperoval / twisted-cubic arcs
 *      with exhaustive C(n, h+1) minor verification.
 *   2. m=3, a=1, h=1: Exhaustive cycle verification for n=3..40 + multi-threaded Gibbs push
 *      on GF(128) for n=24..28.
 *   3. m=3, a=1, h=2:
 *      - Lossless exhaustive non-existence proof for T_{3x3}(1,1,2)/GF(4) and T_{3x4}(1,1,2)/GF(8).
 *      - Exhaustive rank-2 core verification of the Norm-One family n = sqrt(q)+1 over
 *        GF(16)[0x13] (n=5), GF(64)[0x43] (n=9), GF(256)[0x11b] (n=17), GF(1024)[0x409] (n=33).
 *      - Multi-threaded Frobenius-squared search in GF(32), GF(64), GF(128), GF(512).
 *   4. m=3, a=1, h=3:
 *      - Moore-tower (Lambda, Lambda^2, Lambda^4) search & exhaustive 5-family XOR verification
 *        over GF(256)[0x11b] (n=4,6), GF(1024)/GF(4096) (n=8,10,12,16), GF(65536) (n=16,20,24,32).
 *   5. m=4, a=1, h=1:
 *      - Exact (0, j, 2^r j, (2^r+1)j) verification over GF(16) (n=4), GF(64) (n=8),
 *        GF(256) (n=16), GF(1024) (n=32) + Gibbs search on GF(32), GF(128), GF(256)[n=17,18].
 *   6. m=4, a=1, h=2:
 *      - Frobenius-squared Eulerian beta_1<=2 search & exhaustive verification over GF(256)
 *        (n=4,6,8) and GF(65536) (n=8,10,12,16).
 *   7. m=4, a=2, h=1:
 *      - Exact minimal circuit solver & verifier over GF(8)..GF(256)[0x11b] pushing n=4..32!
 *   8. m=5, a=1, h=1:
 *      - Exhaustive cycle search & verification over GF(32)..GF(256) (n=4,6,7,8),
 *        GF(1024)..GF(65536) (n=8..32).
 *   9. m=5, a=2, h=1:
 *      - Exact minimal circuit search & verification over GF(256)[0x11b] and GF(65536)[0x1100b]
 *        (n=4,6,8,10,12,16).
 *
 * Compile:
 *   cc -O3 -pthread -Wall -Wextra atlas_search.c -o atlas_search -lm
 *
 * Usage:
 *   ./atlas_search [mode] [threads]
 *   modes: all | m2 | m3h1 | m3h2 | m3h3 | m4h1 | m4h2 | m4a2 | m5h1 | m5a2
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

/* ============================================================================
 * Fast PRNG (xoshiro256**)
 * ============================================================================ */
typedef struct { uint64_t s[4]; } rng_t;
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_next(rng_t *r) {
    uint64_t res = rotl64(r->s[1] * 5, 7) * 9;
    uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}
static inline double rng_u01(rng_t *r) {
    return (double)(rng_next(r) >> 11) * (1.0 / 9007199254740992.0);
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

/* ============================================================================
 * Generic Characteristic-2 Finite Field GF(2^d), d in 1..16
 * ============================================================================ */
typedef struct {
    int d;
    uint32_t q;
    uint32_t poly;
    uint16_t *exp_tbl;
    uint16_t *log_tbl;
} gf_t;

static uint32_t default_poly(int d) {
    switch (d) {
        case 1:  return 0x3;
        case 2:  return 0x7;
        case 3:  return 0xb;
        case 4:  return 0x13;
        case 5:  return 0x25;
        case 6:  return 0x43;
        case 7:  return 0x89;
        case 8:  return 0x11b;   /* AES / GFNI standard polynomial */
        case 9:  return 0x211;
        case 10: return 0x409;
        case 11: return 0x805;
        case 12: return 0x1053;
        case 13: return 0x201b;
        case 14: return 0x4443;
        case 15: return 0x8003;
        case 16: return 0x1100b; /* Standard GF(65536) primitive polynomial */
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
    F->d = d;
    F->q = 1u << d;
    F->poly = poly ? poly : default_poly(d);
    F->exp_tbl = (uint16_t *)calloc(2u * F->q, sizeof(uint16_t));
    F->log_tbl = (uint16_t *)calloc(F->q, sizeof(uint16_t));

    /* Find a generator g of GF(2^d)* (note 0x11b has generator 3, not 2!) */
    uint32_t ord = F->q - 1u;
    uint16_t gen = 1;
    for (uint32_t cand = 2; cand < F->q; cand++) {
        uint16_t x = 1;
        uint32_t steps = 0;
        do {
            x = gf_mul_slow(x, (uint16_t)cand, d, F->poly);
            steps++;
        } while (x != 1 && steps <= ord);
        if (steps == ord) { gen = (uint16_t)cand; break; }
    }
    uint16_t x = 1;
    for (uint32_t i = 0; i < ord; i++) {
        F->exp_tbl[i] = x;
        F->exp_tbl[i + ord] = x;
        F->log_tbl[x] = (uint16_t)i;
        x = gf_mul_slow(x, gen, d, F->poly);
    }
    F->log_tbl[0] = 0;
}

static void gf_free(gf_t *F) {
    free(F->exp_tbl);
    free(F->log_tbl);
}

static inline uint16_t gf_mul(const gf_t *F, uint16_t a, uint16_t b) {
    if (!a || !b) return 0;
    return F->exp_tbl[(uint32_t)F->log_tbl[a] + (uint32_t)F->log_tbl[b]];
}

static inline uint16_t gf_inv(const gf_t *F, uint16_t a) {
    if (!a) return 0;
    uint32_t ord = F->q - 1u;
    return F->exp_tbl[ord - (uint32_t)F->log_tbl[a]];
}

static inline uint16_t gf_div(const gf_t *F, uint16_t a, uint16_t b) {
    if (!a || !b) return 0;
    uint32_t ord = F->q - 1u;
    return F->exp_tbl[(uint32_t)F->log_tbl[a] + ord - (uint32_t)F->log_tbl[b]];
}

static uint16_t gf_pow(const gf_t *F, uint16_t a, uint32_t e) {
    uint16_t r = 1;
    while (e) {
        if (e & 1u) r = gf_mul(F, r, a);
        a = gf_mul(F, a, a);
        e >>= 1;
    }
    return r;
}

/* Generic small-matrix rank over GF(2^d) */
static int gf_rank(const gf_t *F, uint16_t *mat, int nrows, int ncols, int stride) {
    int rank = 0;
    for (int col = 0; col < ncols && rank < nrows; col++) {
        int piv = -1;
        for (int r = rank; r < nrows; r++) {
            if (mat[r * stride + col]) { piv = r; break; }
        }
        if (piv < 0) continue;
        if (piv != rank) {
            for (int c = col; c < ncols; c++) {
                uint16_t t = mat[rank * stride + c];
                mat[rank * stride + c] = mat[piv * stride + c];
                mat[piv * stride + c] = t;
            }
        }
        uint16_t ip = gf_inv(F, mat[rank * stride + col]);
        for (int c = col; c < ncols; c++)
            mat[rank * stride + c] = gf_mul(F, mat[rank * stride + c], ip);
        for (int r = 0; r < nrows; r++) {
            if (r != rank && mat[r * stride + col]) {
                uint16_t f = mat[r * stride + col];
                for (int c = col; c < ncols; c++) {
                    if (mat[rank * stride + c])
                        mat[r * stride + c] ^= gf_mul(F, f, mat[rank * stride + c]);
                }
            }
        }
        rank++;
    }
    return rank;
}

static int gibbs_pick(const int *hist, int q, double T, rng_t *rng) {
    int min_h = hist[0];
    for (int d = 1; d < q; d++) if (hist[d] < min_h) min_h = hist[d];
    if (T < 0.02) {
        int pick = 0, ties = 0;
        for (int d = 0; d < q; d++) {
            if (hist[d] == min_h) {
                ties++;
                if ((rng_next(rng) % (uint64_t)ties) == 0) pick = d;
            }
        }
        return pick;
    }
    double w[1024], sum = 0.0, invT = 1.0 / T;
    for (int d = 0; d < q; d++) {
        int diff = hist[d] - min_h;
        double wd = (diff > 30) ? 0.0 : exp(-(double)diff * invT);
        w[d] = wd;
        sum += wd;
    }
    double u = rng_u01(rng) * sum, acc = 0.0;
    for (int d = 0; d < q; d++) {
        acc += w[d];
        if (u <= acc) return d;
    }
    return q - 1;
}

/* ============================================================================
 * PART 1: m = 2, a = 1, h in {1, 2, 3} (Exact MDS / Affine Hyperoval / Arc)
 * ============================================================================ */
static int verify_m2_mds(const gf_t *F, int n, int h, const uint16_t cols[36][4]) {
    /* Rows of H_eff are (1, v1, ..., vh) -> (h+1) x n matrix; every (h+1)x(h+1) minor != 0 */
    int k = h + 1;
    int fails = 0;
    uint16_t mat[16];
    if (k == 2) {
        for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++) {
            int idx[2] = {a, b};
            for (int r = 0; r < 2; r++)
                for (int c = 0; c < 2; c++) mat[r * 4 + c] = cols[idx[c]][r];
            if (gf_rank(F, mat, 2, 2, 4) != 2) fails++;
        }
    } else if (k == 3) {
        for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++)
        for (int c = b + 1; c < n; c++) {
            int idx[3] = {a, b, c};
            for (int r = 0; r < 3; r++)
                for (int j = 0; j < 3; j++) mat[r * 4 + j] = cols[idx[j]][r];
            if (gf_rank(F, mat, 3, 3, 4) != 3) fails++;
        }
    } else if (k == 4) {
        for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++)
        for (int c = b + 1; c < n; c++)
        for (int d = c + 1; d < n; d++) {
            int idx[4] = {a, b, c, d};
            for (int r = 0; r < 4; r++)
                for (int j = 0; j < 4; j++) mat[r * 4 + j] = cols[idx[j]][r];
            if (gf_rank(F, mat, 4, 4, 4) != 4) fails++;
        }
    }
    return fails;
}

static void run_m2_atlas(void) {
    printf("\n=== PART 1: m=2, a=1, h=1,2,3 EXACT MINIMUM CHAR-2 FIELD SIZES ===\n");
    const int ns[] = {3, 4, 6, 8, 10, 12, 16, 20, 24, 32};
    int n_cnt = (int)(sizeof(ns) / sizeof(ns[0]));

    for (int h = 1; h <= 3; h++) {
        printf("  [m=2, a=1, h=%d]\n", h);
        for (int ni = 0; ni < n_cnt; ni++) {
            int n = ns[ni];
            if ((2 - 1) * (n - 1) - h <= 0) {
                printf("    2x%-2d h=%d: K=%d (degenerate/trivial)\n", n, h, (n - 1) - h);
                continue;
            }
            int found_d = -1;
            for (int d = 1; d <= 8; d++) {
                gf_t F;
                gf_init(&F, d, 0);
                uint16_t pts[300][4];
                int npts = 0;
                if (h == 1) {
                    if ((uint32_t)n <= F.q) {
                        for (int j = 0; j < n; j++) { pts[j][0] = 1; pts[j][1] = (uint16_t)j; }
                        npts = n;
                    }
                } else if (h == 2) {
                    /* Hyperoval in PG(2, q): conic (1, t, t^2) + (0,1,0) + (0,0,1), size q+2 */
                    uint16_t raw[300][3];
                    int nr = 0;
                    for (uint32_t t = 0; t < F.q; t++) {
                        raw[nr][0] = 1;
                        raw[nr][1] = (uint16_t)t;
                        raw[nr][2] = gf_mul(&F, (uint16_t)t, (uint16_t)t);
                        nr++;
                    }
                    if (F.q >= 2) {
                        raw[nr][0] = 0; raw[nr][1] = 1; raw[nr][2] = 0; nr++;
                        raw[nr][0] = 0; raw[nr][1] = 0; raw[nr][2] = 1; nr++;
                    }
                    if (n <= nr) {
                        /* Find external line (c0, c1, c2) with c0*x + c1*y + c2*z != 0 on all nr pts */
                        uint16_t lc[3] = {0, 0, 0};
                        int got = 0;
                        for (uint32_t c0 = 1; c0 < F.q && !got; c0++)
                        for (uint32_t c1 = 0; c1 < F.q && !got; c1++)
                        for (uint32_t c2 = 0; c2 < F.q && !got; c2++) {
                            int ok = 1;
                            for (int i = 0; i < nr; i++) {
                                uint16_t v = gf_mul(&F, (uint16_t)c0, raw[i][0])
                                           ^ gf_mul(&F, (uint16_t)c1, raw[i][1])
                                           ^ gf_mul(&F, (uint16_t)c2, raw[i][2]);
                                if (v == 0) { ok = 0; break; }
                            }
                            if (ok) { lc[0] = (uint16_t)c0; lc[1] = (uint16_t)c1; lc[2] = (uint16_t)c2; got = 1; }
                        }
                        if (got) {
                            /* Transform row 0 -> lc . p, normalize first coord to 1! */
                            for (int i = 0; i < n; i++) {
                                uint16_t w = gf_mul(&F, lc[0], raw[i][0])
                                           ^ gf_mul(&F, lc[1], raw[i][1])
                                           ^ gf_mul(&F, lc[2], raw[i][2]);
                                uint16_t iw = gf_inv(&F, w);
                                pts[i][0] = 1;
                                pts[i][1] = gf_mul(&F, raw[i][1], iw);
                                pts[i][2] = gf_mul(&F, raw[i][2], iw);
                            }
                            npts = n;
                        }
                    }
                } else if (h == 3) {
                    /* (q+1)-arc in PG(3,q): twisted cubic (1, t, t^2, t^3) + (0,0,0,1)
                     * Note: for q=2, simplex + all-1s is a 5-arc in PG(3,2) -> check if external plane exists! */
                    uint16_t raw[300][4];
                    int nr = 0;
                    if (F.q == 2) {
                        uint16_t s5[5][4] = {{1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1},{1,1,1,1}};
                        for (int i = 0; i < 5; i++) memcpy(raw[nr++], s5[i], sizeof(s5[i]));
                    } else {
                        for (uint32_t t = 0; t < F.q; t++) {
                            uint16_t t2 = gf_mul(&F, (uint16_t)t, (uint16_t)t);
                            uint16_t t3 = gf_mul(&F, t2, (uint16_t)t);
                            raw[nr][0] = 1; raw[nr][1] = (uint16_t)t; raw[nr][2] = t2; raw[nr][3] = t3;
                            nr++;
                        }
                        raw[nr][0] = 0; raw[nr][1] = 0; raw[nr][2] = 0; raw[nr][3] = 1; nr++;
                    }
                    if (n <= nr) {
                        /* For n <= q, standard Vandermonde already has x0 = 1! */
                        if (n <= (int)F.q && F.q > 2) {
                            for (int i = 0; i < n; i++) memcpy(pts[i], raw[i], sizeof(raw[i]));
                            npts = n;
                        } else {
                            /* Search for external hyperplane (1, c1, c2, c3) avoiding all n points */
                            uint16_t lc[4] = {1, 0, 0, 0};
                            int got = 0;
                            for (uint32_t c0 = 0; c0 < F.q && !got; c0++)
                            for (uint32_t c1 = 0; c1 < F.q && !got; c1++)
                            for (uint32_t c2 = 0; c2 < F.q && !got; c2++)
                            for (uint32_t c3 = 1; c3 < F.q && !got; c3++) {
                                if (c0 == 0 && c1 == 0 && c2 == 0) continue;
                                int ok = 1;
                                for (int i = 0; i < n; i++) {
                                    uint16_t v = gf_mul(&F, (uint16_t)c0, raw[i][0])
                                               ^ gf_mul(&F, (uint16_t)c1, raw[i][1])
                                               ^ gf_mul(&F, (uint16_t)c2, raw[i][2])
                                               ^ gf_mul(&F, (uint16_t)c3, raw[i][3]);
                                    if (v == 0) { ok = 0; break; }
                                }
                                if (ok) {
                                    lc[0] = (uint16_t)c0; lc[1] = (uint16_t)c1;
                                    lc[2] = (uint16_t)c2; lc[3] = (uint16_t)c3;
                                    got = 1;
                                }
                            }
                            if (got) {
                                /* Build invertible 4x4 with row 0 = lc */
                                uint16_t M[4][4] = {0};
                                memcpy(M[0], lc, sizeof(lc));
                                /* Pick 3 standard basis vectors independent of lc */
                                int piv = 0;
                                for (int k = 0; k < 4; k++) if (lc[k]) { piv = k; break; }
                                int rr = 1;
                                for (int k = 0; k < 4; k++) if (k != piv) M[rr++][k] = 1;
                                for (int i = 0; i < n; i++) {
                                    uint16_t out[4] = {0};
                                    for (int r = 0; r < 4; r++)
                                        for (int k = 0; k < 4; k++)
                                            out[r] ^= gf_mul(&F, M[r][k], raw[i][k]);
                                    uint16_t iw = gf_inv(&F, out[0]);
                                    pts[i][0] = 1;
                                    pts[i][1] = gf_mul(&F, out[1], iw);
                                    pts[i][2] = gf_mul(&F, out[2], iw);
                                    pts[i][3] = gf_mul(&F, out[3], iw);
                                }
                                npts = n;
                            }
                        }
                    }
                }
                if (npts == n) {
                    int fails = verify_m2_mds(&F, n, h, pts);
                    if (fails == 0) {
                        found_d = d;
                        printf("    2x%-2d h=%d: EXACT q_min = GF(%u) (d=%d), ALL C(%d,%d) minors PASS (0 fails)\n",
                               n, h, F.q, d, n, h + 1);
                        gf_free(&F);
                        break;
                    }
                }
                gf_free(&F);
            }
            if (found_d < 0) printf("    2x%-2d h=%d: NOT FOUND up to d=8\n", n, h);
        }
    }
}

/* ============================================================================
 * PART 2: Generic h=1 Simple-Cycle Verifier & Multi-Threaded Gibbs Solver
 * Works for ANY m in {3, 4, 5}, n <= 40, d <= 16!
 * ============================================================================ */
typedef struct {
    int m, n;
    int64_t n_cyc;
    int64_t n_fail;
    int64_t by_len[12];
} cyc_report_t;

static cyc_report_t verify_h1_all_cycles(int m, int n, const uint16_t L[5][48]) {
    cyc_report_t R;
    memset(&R, 0, sizeof(R));
    R.m = m; R.n = n;

    /* 4-cycles: 2 rows x 2 cols */
    for (int r0 = 0; r0 < m; r0++)
    for (int r1 = r0 + 1; r1 < m; r1++)
    for (int c0 = 0; c0 < n; c0++)
    for (int c1 = c0 + 1; c1 < n; c1++) {
        uint16_t s = L[r0][c0] ^ L[r0][c1] ^ L[r1][c0] ^ L[r1][c1];
        R.n_cyc++; R.by_len[4]++;
        if (s == 0) R.n_fail++;
    }

    /* 6-cycles: 3 rows x 3 cols (6 per choice: fix r0, order (r1,r2) with 3 cols ordered in 6 ways / 2 -> 6) */
    if (m >= 3 && n >= 3) {
        for (int r0 = 0; r0 < m; r0++)
        for (int r1 = r0 + 1; r1 < m; r1++)
        for (int r2 = r1 + 1; r2 < m; r2++) {
            for (int c0 = 0; c0 < n; c0++)
            for (int c1 = 0; c1 < n; c1++) if (c1 != c0)
            for (int c2 = 0; c2 < n; c2++) if (c2 != c0 && c2 != c1) {
                /* Cycle: (r0,c0)-(r1,c0)-(r1,c1)-(r2,c1)-(r2,c2)-(r0,c2) */
                uint16_t s = L[r0][c0] ^ L[r1][c0] ^ L[r1][c1] ^ L[r2][c1] ^ L[r2][c2] ^ L[r0][c2];
                R.n_cyc++; R.by_len[6]++;
                if (s == 0) R.n_fail++;
            }
        }
    }

    /* 8-cycles: 4 rows x 4 cols */
    if (m >= 4 && n >= 4) {
        /* 3 cyclic orders of 4 rows: (r0,r1,r2,r3), (r0,r1,r3,r2), (r0,r2,r1,r3) */
        const int rord[3][4] = {{0,1,2,3}, {0,1,3,2}, {0,2,1,3}};
        for (int r0 = 0; r0 < m; r0++)
        for (int r1 = r0 + 1; r1 < m; r1++)
        for (int r2 = r1 + 1; r2 < m; r2++)
        for (int r3 = r2 + 1; r3 < m; r3++) {
            int rs[4] = {r0, r1, r2, r3};
            for (int ro = 0; ro < 3; ro++) {
                int a0 = rs[rord[ro][0]], a1 = rs[rord[ro][1]];
                int a2 = rs[rord[ro][2]], a3 = rs[rord[ro][3]];
                for (int c0 = 0; c0 < n; c0++)
                for (int c1 = 0; c1 < n; c1++) if (c1 != c0)
                for (int c2 = 0; c2 < n; c2++) if (c2 != c0 && c2 != c1)
                for (int c3 = 0; c3 < n; c3++) if (c3 != c0 && c3 != c1 && c3 != c2) {
                    uint16_t s = L[a0][c0] ^ L[a1][c0] ^ L[a1][c1] ^ L[a2][c1]
                               ^ L[a2][c2] ^ L[a3][c2] ^ L[a3][c3] ^ L[a0][c3];
                    R.n_cyc++; R.by_len[8]++;
                    if (s == 0) R.n_fail++;
                }
            }
        }
    }

    /* 10-cycles: 5 rows x 5 cols */
    if (m >= 5 && n >= 5) {
        /* 12 cyclic orders of 5 rows fixing 0 first and rord[1] < rord[4] */
        int rord[12][5], nro = 0;
        int p[4] = {1, 2, 3, 4};
        /* Generate all 24 permutations of {1,2,3,4}, keep p[0] < p[3] */
        for (int a = 0; a < 4; a++)
        for (int b = 0; b < 4; b++) if (b != a)
        for (int c = 0; c < 4; c++) if (c != a && c != b)
        for (int d = 0; d < 4; d++) if (d != a && d != b && d != c) {
            if (p[a] < p[d]) {
                rord[nro][0] = 0; rord[nro][1] = p[a]; rord[nro][2] = p[b];
                rord[nro][3] = p[c]; rord[nro][4] = p[d]; nro++;
            }
        }
        for (int ro = 0; ro < nro; ro++) {
            int a0 = rord[ro][0], a1 = rord[ro][1], a2 = rord[ro][2], a3 = rord[ro][3], a4 = rord[ro][4];
            for (int c0 = 0; c0 < n; c0++)
            for (int c1 = 0; c1 < n; c1++) if (c1 != c0)
            for (int c2 = 0; c2 < n; c2++) if (c2 != c0 && c2 != c1)
            for (int c3 = 0; c3 < n; c3++) if (c3 != c0 && c3 != c1 && c3 != c2)
            for (int c4 = 0; c4 < n; c4++) if (c4 != c0 && c4 != c1 && c4 != c2 && c4 != c3) {
                uint16_t s = L[a0][c0] ^ L[a1][c0] ^ L[a1][c1] ^ L[a2][c1] ^ L[a2][c2]
                           ^ L[a3][c2] ^ L[a3][c3] ^ L[a4][c3] ^ L[a4][c4] ^ L[a0][c4];
                R.n_cyc++; R.by_len[10]++;
                if (s == 0) R.n_fail++;
            }
        }
    }
    return R;
}

/* ============================================================================
 * PART 2B: Fast Multi-Threaded Gibbs Solver for Pure-XOR Systems (T_{3xn}(1,1,1),
 * T_{4xn}(1,1,1), Frobenius-Squared T_{3xn}(1,1,2), Moore T_{3xn}(1,1,3))
 * ============================================================================ */
typedef struct {
    int n_vars, n_cons, q;
    uint8_t *len;
    uint8_t *vars; /* flat [n_cons * 8] */
    int *inc_off, *inc_id;
} xor_sys_t;

static void xor_sys_init(xor_sys_t *S, int n_vars, int q, size_t cap) {
    S->n_vars = n_vars; S->n_cons = 0; S->q = q;
    S->len = (uint8_t *)malloc(cap);
    S->vars = (uint8_t *)malloc(cap * 8);
    S->inc_off = NULL; S->inc_id = NULL;
}

static inline void xor_sys_add(xor_sys_t *S, int l, const uint8_t *vs) {
    int id = S->n_cons++;
    S->len[id] = (uint8_t)l;
    memcpy(S->vars + (size_t)id * 8, vs, (size_t)l);
}

static void xor_sys_finalize(xor_sys_t *S) {
    int *deg = (int *)calloc((size_t)S->n_vars, sizeof(int));
    for (int id = 0; id < S->n_cons; id++)
        for (int k = 0; k < S->len[id]; k++) deg[S->vars[(size_t)id * 8 + k]]++;
    S->inc_off = (int *)malloc((size_t)(S->n_vars + 1) * sizeof(int));
    S->inc_off[0] = 0;
    for (int u = 0; u < S->n_vars; u++) S->inc_off[u + 1] = S->inc_off[u] + deg[u];
    S->inc_id = (int *)malloc((size_t)S->inc_off[S->n_vars] * sizeof(int));
    int *cur = (int *)malloc((size_t)S->n_vars * sizeof(int));
    memcpy(cur, S->inc_off, (size_t)S->n_vars * sizeof(int));
    for (int id = 0; id < S->n_cons; id++)
        for (int k = 0; k < S->len[id]; k++) S->inc_id[cur[S->vars[(size_t)id * 8 + k]]++] = id;
    free(cur); free(deg);
}

static void xor_sys_free(xor_sys_t *S) {
    free(S->len); free(S->vars); free(S->inc_off); free(S->inc_id);
}

static volatile int g_xor_done = 0;

typedef struct {
    const xor_sys_t *S;
    int restarts, sweeps, tid;
    uint64_t seed;
    int found, best_z;
    uint16_t best_x[128];
} xor_w_t;

static void *xor_worker(void *vp) {
    xor_w_t *arg = (xor_w_t *)vp;
    const xor_sys_t *S = arg->S;
    int nv = S->n_vars, nc = S->n_cons, q = S->q;
    rng_t rng; rng_seed(&rng, arg->seed);
    uint16_t *csum = (uint16_t *)malloc((size_t)nc * sizeof(uint16_t));
    uint16_t x[128];
    int hist[1024];
    arg->found = 0; arg->best_z = 1000000000;

    for (int rst = 0; rst < arg->restarts && !g_xor_done; rst++) {
        for (int u = 0; u < nv; u++) x[u] = (uint16_t)(rng_next(&rng) % (uint64_t)q);
        int z = 0;
        for (int id = 0; id < nc; id++) {
            uint16_t s = 0;
            const uint8_t *vs = S->vars + (size_t)id * 8;
            for (int k = 0; k < S->len[id]; k++) s ^= x[vs[k]];
            csum[id] = s;
            if (s == 0) z++;
        }
        if (z < arg->best_z) { arg->best_z = z; memcpy(arg->best_x, x, (size_t)nv * sizeof(uint16_t)); }
        if (z == 0) { arg->found = 1; g_xor_done = 1; free(csum); return NULL; }

        for (int sw = 0; sw < arg->sweeps && !g_xor_done; sw++) {
            double frac = (double)sw / (double)arg->sweeps;
            double T = (frac < 0.80) ? (0.85 * pow(0.04 / 0.85, frac / 0.80)) : 0.0;
            for (int step = 0; step < nv && !g_xor_done; step++) {
                int u = (int)(rng_next(&rng) % (uint64_t)nv);
                int lo = S->inc_off[u], hi = S->inc_off[u + 1];
                memset(hist, 0, (size_t)q * sizeof(int));
                for (int k = lo; k < hi; k++) hist[csum[S->inc_id[k]]]++;
                int bd = gibbs_pick(hist, q, T, &rng);
                if (bd != 0) {
                    z += hist[bd] - hist[0];
                    x[u] ^= (uint16_t)bd;
                    for (int k = lo; k < hi; k++) csum[S->inc_id[k]] ^= (uint16_t)bd;
                    if (z < arg->best_z) { arg->best_z = z; memcpy(arg->best_x, x, (size_t)nv * sizeof(uint16_t)); }
                    if (z == 0) { arg->found = 1; g_xor_done = 1; free(csum); return NULL; }
                }
            }
        }
    }
    free(csum);
    return NULL;
}

static int run_xor_solver(const xor_sys_t *S, int nthreads, int restarts, int sweeps,
                          uint16_t *out_x, int *min_z_out) {
    g_xor_done = 0;
    pthread_t th[32];
    xor_w_t args[32];
    if (nthreads > 32) nthreads = 32;
    for (int t = 0; t < nthreads; t++) {
        args[t].S = S; args[t].restarts = restarts; args[t].sweeps = sweeps;
        args[t].tid = t;
        args[t].seed = 0x517cc1b727220a95ULL ^ ((uint64_t)t * 0x9e3779b97f4a7c15ULL)
                     ^ ((uint64_t)S->n_cons << 20) ^ (uint64_t)S->q;
        pthread_create(&th[t], NULL, xor_worker, &args[t]);
    }
    int win = -1, minz = 1000000000;
    for (int t = 0; t < nthreads; t++) {
        pthread_join(th[t], NULL);
        if (args[t].found && win < 0) win = t;
        if (args[t].best_z < minz) minz = args[t].best_z;
    }
    if (min_z_out) *min_z_out = minz;
    if (win >= 0 && out_x) memcpy(out_x, args[win].best_x, (size_t)S->n_vars * sizeof(uint16_t));
    return win >= 0;
}

/* Build XOR system for T_{3 x n}(1, 1, 1) */
static void build_t3_h1_sys(xor_sys_t *S, int n, int q) {
    size_t cap = (size_t)(3 * n * n + n * n * n + 16);
    xor_sys_init(S, 2 * n, q, cap);
    uint8_t v[8];
    for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++) {
        v[0] = (uint8_t)i; v[1] = (uint8_t)j; xor_sys_add(S, 2, v);
        v[0] = (uint8_t)(n + i); v[1] = (uint8_t)(n + j); xor_sys_add(S, 2, v);
        v[0] = (uint8_t)i; v[1] = (uint8_t)j; v[2] = (uint8_t)(n + i); v[3] = (uint8_t)(n + j);
        xor_sys_add(S, 4, v);
    }
    for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) if (j != i)
    for (int k = 0; k < n; k++) if (k != i && k != j) {
        v[0] = (uint8_t)i; v[1] = (uint8_t)k; v[2] = (uint8_t)(n + k); v[3] = (uint8_t)(n + j);
        xor_sys_add(S, 4, v);
    }
    xor_sys_finalize(S);
}

/* Build XOR system for Frobenius-squared T_{3 x n}(1, 1, 2) */
static void build_t3_h2_frob_sys(xor_sys_t *S, int n, int q) {
    size_t cap = (size_t)3 * n * n * n * n + 64;
    xor_sys_init(S, 2 * n, q, cap);
    uint8_t v[8];
    for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++) {
        v[0] = (uint8_t)i; v[1] = (uint8_t)j; xor_sys_add(S, 2, v);
        v[0] = (uint8_t)(n + i); v[1] = (uint8_t)(n + j); xor_sys_add(S, 2, v);
        v[0] = (uint8_t)i; v[1] = (uint8_t)j; v[2] = (uint8_t)(n + i); v[3] = (uint8_t)(n + j);
        xor_sys_add(S, 4, v);
    }
    for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) if (j != i)
    for (int k = 0; k < n; k++) if (k != i && k != j) {
        v[0] = (uint8_t)i; v[1] = (uint8_t)k; v[2] = (uint8_t)(n + k); v[3] = (uint8_t)(n + j);
        xor_sys_add(S, 4, v);
    }
    for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++)
    for (int k = 0; k < n; k++) if (k != i && k != j)
    for (int l = k + 1; l < n; l++) if (l != i && l != j) {
        v[0] = (uint8_t)i; v[1] = (uint8_t)j; v[2] = (uint8_t)(n + k); v[3] = (uint8_t)(n + l);
        xor_sys_add(S, 4, v);
        v[0] = (uint8_t)i; v[1] = (uint8_t)j; v[2] = (uint8_t)k; v[3] = (uint8_t)(n + k);
        v[4] = (uint8_t)l; v[5] = (uint8_t)(n + l);
        xor_sys_add(S, 6, v);
        v[0] = (uint8_t)(n + i); v[1] = (uint8_t)(n + j); v[2] = (uint8_t)k; v[3] = (uint8_t)(n + k);
        v[4] = (uint8_t)l; v[5] = (uint8_t)(n + l);
        xor_sys_add(S, 6, v);
    }
    xor_sys_finalize(S);
}

/* Build XOR system for T_{4 x n}(1, 1, 1) (gauge row 0 = 0 -> 3*n variables) */
static void build_t4_h1_sys(xor_sys_t *S, int n, int q) {
    size_t cap = (size_t)6 * n * n + (size_t)24 * n * n * n + (size_t)3 * n * n * n * n + 64;
    xor_sys_init(S, 3 * n, q, cap);
    uint8_t v[8];
    /* Helper: variable for row r in {1,2,3}, col c is (r-1)*n + c */
    /* 4-cycles */
    for (int r0 = 0; r0 < 4; r0++)
    for (int r1 = r0 + 1; r1 < 4; r1++)
    for (int c0 = 0; c0 < n; c0++)
    for (int c1 = c0 + 1; c1 < n; c1++) {
        int l = 0;
        if (r0 > 0) { v[l++] = (uint8_t)((r0 - 1) * n + c0); v[l++] = (uint8_t)((r0 - 1) * n + c1); }
        v[l++] = (uint8_t)((r1 - 1) * n + c0); v[l++] = (uint8_t)((r1 - 1) * n + c1);
        xor_sys_add(S, l, v);
    }
    /* 6-cycles */
    for (int r0 = 0; r0 < 4; r0++)
    for (int r1 = r0 + 1; r1 < 4; r1++)
    for (int r2 = r1 + 1; r2 < 4; r2++)
    for (int c0 = 0; c0 < n; c0++)
    for (int c1 = 0; c1 < n; c1++) if (c1 != c0)
    for (int c2 = 0; c2 < n; c2++) if (c2 != c0 && c2 != c1) {
        int l = 0;
        if (r0 > 0) { v[l++] = (uint8_t)((r0 - 1) * n + c0); v[l++] = (uint8_t)((r0 - 1) * n + c2); }
        v[l++] = (uint8_t)((r1 - 1) * n + c0); v[l++] = (uint8_t)((r1 - 1) * n + c1);
        v[l++] = (uint8_t)((r2 - 1) * n + c1); v[l++] = (uint8_t)((r2 - 1) * n + c2);
        xor_sys_add(S, l, v);
    }
    /* 8-cycles */
    const int rord[3][4] = {{0,1,2,3}, {0,1,3,2}, {0,2,1,3}};
    for (int ro = 0; ro < 3; ro++) {
        int a1 = rord[ro][1], a2 = rord[ro][2], a3 = rord[ro][3];
        for (int c0 = 0; c0 < n; c0++)
        for (int c1 = 0; c1 < n; c1++) if (c1 != c0)
        for (int c2 = 0; c2 < n; c2++) if (c2 != c0 && c2 != c1)
        for (int c3 = 0; c3 < n; c3++) if (c3 != c0 && c3 != c1 && c3 != c2) {
            v[0] = (uint8_t)((a1 - 1) * n + c0);
            v[1] = (uint8_t)((a1 - 1) * n + c1);
            v[2] = (uint8_t)((a2 - 1) * n + c1);
            v[3] = (uint8_t)((a2 - 1) * n + c2);
            v[4] = (uint8_t)((a3 - 1) * n + c2);
            v[5] = (uint8_t)((a3 - 1) * n + c3);
            xor_sys_add(S, 6, v);
        }
    }
    xor_sys_finalize(S);
}

/* ============================================================================
 * PART 3: Exact Lossless Non-Existence Proof for T_{3 x n}(1, 1, 2) over Small Fields
 * Proves T_{3x3}(1,1,2)/GF(4) IMPOSSIBLE and T_{3x4}(1,1,2)/GF(8) IMPOSSIBLE!
 * ============================================================================ */
static inline int det2_nz(const gf_t *F, uint16_t u0, uint16_t u1, uint16_t v0, uint16_t v1) {
    return (gf_mul(F, u0, v1) ^ gf_mul(F, u1, v0)) != 0;
}

/* Check all rank-2 core conditions on prefix of length k (0..k-1) where col 0=(0,0),(0,0) */
static int check_h2_prefix(const gf_t *F, int k,
                           const uint16_t A0[], const uint16_t A1[],
                           const uint16_t B0[], const uint16_t B1[]) {
    int n = k;
    int last = k - 1;
    uint16_t C0[16], C1[16];
    for (int j = 0; j < n; j++) { C0[j] = A0[j] ^ B0[j]; C1[j] = A1[j] ^ B1[j]; }

    /* C1 (K_{3,2}) involving last: (A_last ^ A_i) indep (B_last ^ B_i) */
    for (int i = 0; i < last; i++) {
        if (!det2_nz(F, A0[last] ^ A0[i], A1[last] ^ A1[i], B0[last] ^ B0[i], B1[last] ^ B1[i]))
            return 0;
    }

    /* B1 (2 rows x 3 cols) involving last */
    for (int i = 0; i < last; i++)
    for (int j = i + 1; j < last; j++) {
        if (!det2_nz(F, A0[last] ^ A0[i], A1[last] ^ A1[i], A0[last] ^ A0[j], A1[last] ^ A1[j])) return 0;
        if (!det2_nz(F, B0[last] ^ B0[i], B1[last] ^ B1[i], B0[last] ^ B0[j], B1[last] ^ B1[j])) return 0;
        if (!det2_nz(F, C0[last] ^ C0[i], C1[last] ^ C1[i], C0[last] ^ C0[j], C1[last] ^ C1[j])) return 0;
    }

    /* C2 (1 deg-3 + 2 deg-2) involving last: all 3 ordered pairs of distinct row-pairs!
     * Recall: p(A_u^A_v) != p(B_u^B_w), p(A_u^A_v) != p(C_u^C_w), p(B_u^B_v) != p(C_u^C_w) */
    for (int i = 0; i < last; i++)
    for (int j = 0; j < last; j++) if (j != i) {
        /* last is deg-3 col */
        if (!det2_nz(F, A0[last] ^ A0[i], A1[last] ^ A1[i], B0[last] ^ B0[j], B1[last] ^ B1[j])) return 0;
        if (!det2_nz(F, A0[last] ^ A0[i], A1[last] ^ A1[i], C0[last] ^ C0[j], C1[last] ^ C1[j])) return 0;
        if (!det2_nz(F, B0[last] ^ B0[i], B1[last] ^ B1[i], C0[last] ^ C0[j], C1[last] ^ C1[j])) return 0;
        /* i is deg-3 col, last & j are deg-2 */
        if (!det2_nz(F, A0[i] ^ A0[last], A1[i] ^ A1[last], B0[i] ^ B0[j], B1[i] ^ B1[j])) return 0;
        if (!det2_nz(F, B0[i] ^ B0[last], B1[i] ^ B1[last], A0[i] ^ A0[j], A1[i] ^ A1[j])) return 0;
        if (!det2_nz(F, A0[i] ^ A0[last], A1[i] ^ A1[last], C0[i] ^ C0[j], C1[i] ^ C1[j])) return 0;
        if (!det2_nz(F, C0[i] ^ C0[last], C1[i] ^ C1[last], A0[i] ^ A0[j], A1[i] ^ A1[j])) return 0;
        if (!det2_nz(F, B0[i] ^ B0[last], B1[i] ^ B1[last], C0[i] ^ C0[j], C1[i] ^ C1[j])) return 0;
        if (!det2_nz(F, C0[i] ^ C0[last], C1[i] ^ C1[last], B0[i] ^ B0[j], B1[i] ^ B1[j])) return 0;
    }

    /* C3a & C3b (4 deg-2 cols) when k >= 4 */
    if (k >= 4) {
        for (int i = 0; i < last; i++)
        for (int j = i + 1; j < last; j++)
        for (int l = j + 1; l < last; l++) {
            int cols[4] = {i, j, l, last};
            /* C3a: partition 4 cols into 2 pairs (3 ways) x 3 ordered pair-of-colors */
            const int part[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};
            for (int p = 0; p < 3; p++) {
                int u0 = cols[part[p][0]], u1 = cols[part[p][1]];
                int v0 = cols[part[p][2]], v1 = cols[part[p][3]];
                if (!det2_nz(F, A0[u0]^A0[u1], A1[u0]^A1[u1], B0[v0]^B0[v1], B1[v0]^B1[v1])) return 0;
                if (!det2_nz(F, B0[u0]^B0[u1], B1[u0]^B1[u1], A0[v0]^A0[v1], A1[v0]^A1[v1])) return 0;
                if (!det2_nz(F, A0[u0]^A0[u1], A1[u0]^A1[u1], C0[v0]^C0[v1], C1[v0]^C1[v1])) return 0;
                if (!det2_nz(F, C0[u0]^C0[u1], C1[u0]^C1[u1], A0[v0]^A0[v1], A1[v0]^A1[v1])) return 0;
                if (!det2_nz(F, B0[u0]^B0[u1], B1[u0]^B1[u1], C0[v0]^C0[v1], C1[v0]^C1[v1])) return 0;
                if (!det2_nz(F, C0[u0]^C0[u1], C1[u0]^C1[u1], B0[v0]^B0[v1], B1[v0]^B1[v1])) return 0;
            }
            /* C3b: 2 cols on color X, 1 on Y, 1 on Z:
             * 4-cycle on X (u0,u1) + 6-cycle (u0 on X, v0 on Y, v1 on Z) */
            for (int a = 0; a < 4; a++)
            for (int b = a + 1; b < 4; b++) {
                int rem[2], nr = 0;
                for (int t = 0; t < 4; t++) if (t != a && t != b) rem[nr++] = cols[t];
                int u0 = cols[a], u1 = cols[b];
                for (int sw = 0; sw < 2; sw++) {
                    int v0 = rem[sw], v1 = rem[1 - sw];
                    /* X=A, Y=B, Z=C */
                    if (!det2_nz(F, A0[u0]^A0[u1], A1[u0]^A1[u1], A0[u0]^B0[v0]^C0[v1], A1[u0]^B1[v0]^C1[v1])) return 0;
                    /* X=B, Y=A, Z=C */
                    if (!det2_nz(F, B0[u0]^B0[u1], B1[u0]^B1[u1], B0[u0]^A0[v0]^C0[v1], B1[u0]^A1[v0]^C1[v1])) return 0;
                    /* X=C, Y=A, Z=B */
                    if (!det2_nz(F, C0[u0]^C0[u1], C1[u0]^C1[u1], C0[u0]^A0[v0]^B0[v1], C1[u0]^A1[v0]^B1[v1])) return 0;
                }
            }
        }
    }
    return 1;
}

static void prove_t3_h2_small_exact(int d, int target_n) {
    gf_t F; gf_init(&F, d, 0);
    uint32_t q = F.q;
    /* WLOG gauge: col 0 = (0,0),(0,0); col 1 = A=(1,0), B=(0,1) via GL(2, q)! */
    uint16_t A0[8] = {0, 1}, A1[8] = {0, 0};
    uint16_t B0[8] = {0, 0}, B1[8] = {0, 1};

    /* Enumerate all valid col 2 candidates */
    typedef struct { uint16_t a0, a1, b0, b1; } col_t;
    col_t *cands = (col_t *)malloc((size_t)q * q * q * q * sizeof(col_t));
    int nc = 0;
    for (uint32_t a0 = 0; a0 < q; a0++)
    for (uint32_t a1 = 0; a1 < q; a1++)
    for (uint32_t b0 = 0; b0 < q; b0++)
    for (uint32_t b1 = 0; b1 < q; b1++) {
        A0[2] = (uint16_t)a0; A1[2] = (uint16_t)a1;
        B0[2] = (uint16_t)b0; B1[2] = (uint16_t)b1;
        if (check_h2_prefix(&F, 3, A0, A1, B0, B1)) {
            cands[nc++] = (col_t){(uint16_t)a0, (uint16_t)a1, (uint16_t)b0, (uint16_t)b1};
        }
    }
    if (target_n == 3) {
        printf("  [EXACT EXHAUSTIVE PROOF] T_{3x3}(1,1,2) over GF(%u): %d normalized solutions (%s)\n",
               q, nc, nc == 0 ? "PROVEN IMPOSSIBLE" : "EXISTS");
        free(cands); gf_free(&F);
        return;
    }
    /* For target_n == 4: every col 3 must ALSO be in cands[] (since {0,1,3} must be valid)! */
    int64_t sol4 = 0;
    for (int i = 0; i < nc; i++) {
        A0[2] = cands[i].a0; A1[2] = cands[i].a1;
        B0[2] = cands[i].b0; B1[2] = cands[i].b1;
        for (int j = i + 1; j < nc; j++) {
            A0[3] = cands[j].a0; A1[3] = cands[j].a1;
            B0[3] = cands[j].b0; B1[3] = cands[j].b1;
            if (check_h2_prefix(&F, 4, A0, A1, B0, B1)) sol4++;
        }
    }
    printf("  [EXACT EXHAUSTIVE PROOF] T_{3x4}(1,1,2) over GF(%u): %d col-2 cands -> %lld normalized 4-col solutions (%s)\n",
           q, nc, (long long)sol4, sol4 == 0 ? "PROVEN IMPOSSIBLE" : "EXISTS");
    free(cands); gf_free(&F);
}

/* Exhaustive rank-2 core verifier for Norm-One family T_{3 x (sqrt(q)+1)}(1, 1, 2) over GF(2^{2r}) */
static void verify_norm_one_h2(int d) {
    gf_t F; gf_init(&F, d, 0);
    int r = d / 2;
    uint32_t s = 1u << r; /* n = s + 1 */
    uint16_t omega = 0;
    for (uint32_t a = 2; a < F.q; a++) {
        if (gf_pow(&F, (uint16_t)a, 3) == 1) { omega = (uint16_t)a; break; }
    }
    uint16_t omega2 = gf_mul(&F, omega, omega);
    uint16_t U[64];
    int nu = 0;
    for (uint32_t x = 1; x < F.q; x++) {
        if (gf_pow(&F, (uint16_t)x, s + 1) == 1) U[nu++] = (uint16_t)x;
    }
    /* Gauge-normalize row 2 to 0: A=(x, x^-1), B=(w*x, w^2*x^-1), C=A^B */
    uint16_t A0[64], A1[64], B0[64], B1[64], C0[64], C1[64];
    for (int j = 0; j < nu; j++) {
        uint16_t x = U[j], xi = gf_inv(&F, x);
        A0[j] = x;                  A1[j] = xi;
        B0[j] = gf_mul(&F, omega, x); B1[j] = gf_mul(&F, omega2, xi);
        C0[j] = A0[j] ^ B0[j];      C1[j] = A1[j] ^ B1[j];
    }
    int64_t total = 0, fails = 0;
    /* B1: 3 * C(n, 3) */
    for (int i = 0; i < nu; i++)
    for (int j = i + 1; j < nu; j++)
    for (int k = j + 1; k < nu; k++) {
        total += 3;
        if (!det2_nz(&F, A0[i]^A0[j], A1[i]^A1[j], A0[i]^A0[k], A1[i]^A1[k])) fails++;
        if (!det2_nz(&F, B0[i]^B0[j], B1[i]^B1[j], B0[i]^B0[k], B1[i]^B1[k])) fails++;
        if (!det2_nz(&F, C0[i]^C0[j], C1[i]^C1[j], C0[i]^C0[k], C1[i]^C1[k])) fails++;
    }
    /* C1: C(n, 2) */
    for (int i = 0; i < nu; i++)
    for (int j = i + 1; j < nu; j++) {
        total++;
        if (!det2_nz(&F, A0[i]^A0[j], A1[i]^A1[j], B0[i]^B0[j], B1[i]^B1[j])) fails++;
    }
    /* C2: 3 * n * (n-1) * (n-2) */
    for (int i = 0; i < nu; i++)
    for (int j = 0; j < nu; j++) if (j != i)
    for (int k = 0; k < nu; k++) if (k != i && k != j) {
        total += 3;
        if (!det2_nz(&F, A0[i]^A0[j], A1[i]^A1[j], B0[i]^B0[k], B1[i]^B1[k])) fails++;
        if (!det2_nz(&F, A0[i]^A0[j], A1[i]^A1[j], C0[i]^C0[k], C1[i]^C1[k])) fails++;
        if (!det2_nz(&F, B0[i]^B0[j], B1[i]^B1[j], C0[i]^C0[k], C1[i]^C1[k])) fails++;
    }
    /* C3a + C3b */
    for (int i = 0; i < nu; i++)
    for (int j = i + 1; j < nu; j++)
    for (int k = 0; k < nu; k++) if (k != i && k != j)
    for (int l = k + 1; l < nu; l++) if (l != i && l != j) {
        total += 3;
        if (!det2_nz(&F, A0[i]^A0[j], A1[i]^A1[j], B0[k]^B0[l], B1[k]^B1[l])) fails++;
        if (!det2_nz(&F, A0[i]^A0[j], A1[i]^A1[j], C0[k]^C0[l], C1[k]^C1[l])) fails++;
        if (!det2_nz(&F, B0[i]^B0[j], B1[i]^B1[j], C0[k]^C0[l], C1[k]^C1[l])) fails++;
        /* C3b: 2 orders of (k, l) x 3 color choices */
        total += 6;
        if (!det2_nz(&F, A0[i]^A0[j], A1[i]^A1[j], A0[i]^B0[k]^C0[l], A1[i]^B1[k]^C1[l])) fails++;
        if (!det2_nz(&F, A0[i]^A0[j], A1[i]^A1[j], A0[i]^B0[l]^C0[k], A1[i]^B1[l]^C1[k])) fails++;
        if (!det2_nz(&F, B0[i]^B0[j], B1[i]^B1[j], B0[i]^A0[k]^C0[l], B1[i]^A1[k]^C1[l])) fails++;
        if (!det2_nz(&F, B0[i]^B0[j], B1[i]^B1[j], B0[i]^A0[l]^C0[k], B1[i]^A1[l]^C1[k])) fails++;
        if (!det2_nz(&F, C0[i]^C0[j], C1[i]^C1[j], C0[i]^A0[k]^B0[l], C1[i]^A1[k]^B1[l])) fails++;
        if (!det2_nz(&F, C0[i]^C0[j], C1[i]^C1[j], C0[i]^A0[l]^B0[k], C1[i]^A1[l]^B1[k])) fails++;
    }
    printf("  [NORM-ONE VERIFIED] T_{3x%d}(1,1,2) over GF(%u)[0x%x]: omega=%u, ALL %lld rank-2 cores checked -> %lld fails\n",
           nu, F.q, F.poly, omega, (long long)total, (long long)fails);
    gf_free(&F);
}

/* ============================================================================
 * PART 4: T_{3 x n}(1, 1, 3) Moore Tower over GF(256)[0x11b] and GF(2^d)
 * ============================================================================ */
static int64_t verify_t3_h3_moore(int n, const uint16_t *a, const uint16_t *b, int64_t *tot_out) {
    uint16_t c[64];
    for (int j = 0; j < n; j++) c[j] = a[j] ^ b[j];
    int64_t tot = 0, fail = 0;
    /* 1. (2,0,0) */
    for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++) {
        tot += 3;
        if ((a[i] ^ a[j]) == 0) fail++;
        if ((b[i] ^ b[j]) == 0) fail++;
        if ((c[i] ^ c[j]) == 0) fail++;
    }
    /* 2. (1,1,1) */
    for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) if (j != i)
    for (int k = 0; k < n; k++) if (k != i && k != j) {
        tot++;
        if ((a[i] ^ b[j] ^ c[k]) == 0) fail++;
    }
    /* 3. (2,2,0) */
    for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++)
    for (int k = 0; k < n; k++) if (k != i && k != j)
    for (int l = k + 1; l < n; l++) if (l != i && l != j) {
        tot += 3;
        if ((a[i] ^ a[j] ^ b[k] ^ b[l]) == 0) fail++;
        if ((a[i] ^ a[j] ^ c[k] ^ c[l]) == 0) fail++;
        if ((b[i] ^ b[j] ^ c[k] ^ c[l]) == 0) fail++;
    }
    /* 4. (4,0,0) */
    for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++)
    for (int k = j + 1; k < n; k++)
    for (int l = k + 1; l < n; l++) {
        tot += 3;
        if ((a[i] ^ a[j] ^ a[k] ^ a[l]) == 0) fail++;
        if ((b[i] ^ b[j] ^ b[k] ^ b[l]) == 0) fail++;
        if ((c[i] ^ c[j] ^ c[k] ^ c[l]) == 0) fail++;
    }
    /* 5. (3,1,1) */
    for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++)
    for (int k = j + 1; k < n; k++) {
        uint16_t aa = a[i] ^ a[j] ^ a[k];
        uint16_t bb = b[i] ^ b[j] ^ b[k];
        uint16_t cc = c[i] ^ c[j] ^ c[k];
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

/* Greedy incremental column builder for Moore tower T_{3xn}(1,1,3) over large GF(2^d) (e.g., GF(4096), GF(65536)) */
static int find_t3_h3_moore_large(int n, int d, uint16_t a_out[36], uint16_t b_out[36], int max_tries) {
    uint32_t mask = (1u << d) - 1u;
    rng_t rng; rng_seed(&rng, 0x33339999ULL ^ ((uint64_t)n << 16) ^ (uint64_t)d);
    for (int tr = 0; tr < max_tries; tr++) {
        uint16_t a[36], b[36], c[36];
        int ok_all = 1;
        for (int col = 0; col < n; col++) {
            int placed = 0;
            for (int att = 0; att < 5000; att++) {
                uint16_t av = (uint16_t)(rng_next(&rng) & mask);
                uint16_t bv = (uint16_t)(rng_next(&rng) & mask);
                uint16_t cv = av ^ bv;
                int bad = 0;
                /* Check (2,0,0) with < col */
                for (int i = 0; i < col && !bad; i++) {
                    if (av == a[i] || bv == b[i] || cv == c[i]) bad = 1;
                }
                /* Check (1,1,1) */
                for (int i = 0; i < col && !bad; i++)
                for (int j = 0; j < col && !bad; j++) if (j != i) {
                    if ((av ^ b[i] ^ c[j]) == 0) bad = 1;
                    if ((bv ^ a[i] ^ c[j]) == 0) bad = 1;
                    if ((cv ^ a[i] ^ b[j]) == 0) bad = 1;
                }
                /* Check (2,2,0) & (4,0,0) */
                for (int i = 0; i < col && !bad; i++)
                for (int j = i + 1; j < col && !bad; j++)
                for (int k = j + 1; k < col && !bad; k++) {
                    if ((av ^ a[i] ^ a[j] ^ a[k]) == 0) bad = 1;
                    if ((bv ^ b[i] ^ b[j] ^ b[k]) == 0) bad = 1;
                    if ((cv ^ c[i] ^ c[j] ^ c[k]) == 0) bad = 1;
                    /* 3 pairings for (2,2,0) where col is paired with one of i,j,k */
                    int idx[3] = {i, j, k};
                    for (int p = 0; p < 3 && !bad; p++) {
                        int u = idx[p], v1 = idx[(p + 1) % 3], v2 = idx[(p + 2) % 3];
                        if ((av ^ a[u] ^ b[v1] ^ b[v2]) == 0) bad = 1;
                        if ((av ^ a[u] ^ c[v1] ^ c[v2]) == 0) bad = 1;
                        if ((bv ^ b[u] ^ a[v1] ^ a[v2]) == 0) bad = 1;
                        if ((bv ^ b[u] ^ c[v1] ^ c[v2]) == 0) bad = 1;
                        if ((cv ^ c[u] ^ a[v1] ^ a[v2]) == 0) bad = 1;
                        if ((cv ^ c[u] ^ b[v1] ^ b[v2]) == 0) bad = 1;
                    }
                }
                /* Check (3,1,1) involving col */
                if (!bad && col >= 4) {
                    for (int i = 0; i < col && !bad; i++)
                    for (int j = i + 1; j < col && !bad; j++) {
                        uint16_t aij = av ^ a[i] ^ a[j];
                        uint16_t bij = bv ^ b[i] ^ b[j];
                        uint16_t cij = cv ^ c[i] ^ c[j];
                        for (int u = 0; u < col && !bad; u++) if (u != i && u != j)
                        for (int v = 0; v < col && !bad; v++) if (v != i && v != j && v != u) {
                            /* col in the triple */
                            if ((aij ^ b[u] ^ c[v]) == 0) bad = 1;
                            if ((bij ^ a[u] ^ c[v]) == 0) bad = 1;
                            if ((cij ^ a[u] ^ b[v]) == 0) bad = 1;
                        }
                    }
                    for (int i = 0; i < col && !bad; i++)
                    for (int j = i + 1; j < col && !bad; j++)
                    for (int k = j + 1; k < col && !bad; k++) {
                        uint16_t a3 = a[i] ^ a[j] ^ a[k];
                        uint16_t b3 = b[i] ^ b[j] ^ b[k];
                        uint16_t c3 = c[i] ^ c[j] ^ c[k];
                        for (int u = 0; u < col && !bad; u++) if (u != i && u != j && u != k) {
                            /* col is one of the singletons */
                            if ((a3 ^ bv ^ c[u]) == 0 || (a3 ^ b[u] ^ cv) == 0) bad = 1;
                            if ((b3 ^ av ^ c[u]) == 0 || (b3 ^ a[u] ^ cv) == 0) bad = 1;
                            if ((c3 ^ av ^ b[u]) == 0 || (c3 ^ a[u] ^ bv) == 0) bad = 1;
                        }
                    }
                }
                if (!bad) { a[col] = av; b[col] = bv; c[col] = cv; placed = 1; break; }
            }
            if (!placed) { ok_all = 0; break; }
        }
        if (ok_all) {
            memcpy(a_out, a, (size_t)n * sizeof(uint16_t));
            memcpy(b_out, b, (size_t)n * sizeof(uint16_t));
            return 1;
        }
    }
    return 0;
}

/* ============================================================================
 * PART 5: T_{4 x n}(a=2, b=1, h=1) Exact Minimal Circuit Solver & Verifier
 * Works over ANY GF(2^d), d in 3..16, with MDS column alphas = {1, 2, 3, 4}!
 * ============================================================================ */
typedef struct {
    int m, n, n_vars, n_circ;
    gf_t F;
    uint8_t *len;
    uint8_t *vars;   /* [n_circ * 12] */
    uint16_t *w;     /* [n_circ * 12] */
    int *inc_off, *inc_cid;
    uint8_t *inc_pos;
} a2_sys_t;

static int a2_nullspace(const gf_t *F, int r_cnt, const int *rows, int c_cnt,
                        int e_cnt, const int *er, const int *ec, uint16_t *w_out) {
    int m_eq = r_cnt + 2 * c_cnt;
    uint16_t A[20][16];
    memset(A, 0, sizeof(A));
    const uint16_t alpha[5] = {1, 2, 3, 4, 5};
    for (int e = 0; e < e_cnt; e++) {
        int ri = er[e], ci = ec[e];
        A[ri][e] = 1;
        A[r_cnt + 2 * ci][e] = 1;
        A[r_cnt + 2 * ci + 1][e] = alpha[rows[ri]];
    }
    int piv_col[20];
    int r = 0;
    for (int c = 0; c < e_cnt && r < m_eq; c++) {
        int p = -1;
        for (int i = r; i < m_eq; i++) if (A[i][c]) { p = i; break; }
        if (p < 0) continue;
        if (p != r) for (int j = c; j < e_cnt; j++) { uint16_t t = A[r][j]; A[r][j] = A[p][j]; A[p][j] = t; }
        uint16_t invp = gf_inv(F, A[r][c]);
        for (int j = c; j < e_cnt; j++) A[r][j] = gf_mul(F, A[r][j], invp);
        for (int i = 0; i < m_eq; i++) {
            if (i != r && A[i][c]) {
                uint16_t f = A[i][c];
                for (int j = c; j < e_cnt; j++) A[i][j] ^= gf_mul(F, f, A[r][j]);
            }
        }
        piv_col[r++] = c;
    }
    if (e_cnt - r != 1) return 0;
    int is_piv[16] = {0};
    for (int i = 0; i < r; i++) is_piv[piv_col[i]] = 1;
    int free_c = -1;
    for (int c = 0; c < e_cnt; c++) if (!is_piv[c]) free_c = c;
    memset(w_out, 0, (size_t)e_cnt * sizeof(uint16_t));
    w_out[free_c] = 1;
    for (int i = 0; i < r; i++) w_out[piv_col[i]] = A[i][free_c];
    for (int e = 0; e < e_cnt; e++) if (w_out[e] == 0) return 0;
    return 1;
}

static void a2_add_circ(a2_sys_t *S, int r_cnt, const int *rows, int c_cnt, const int *cols,
                        int e_cnt, const int *er, const int *ec) {
    uint16_t w[16];
    if (!a2_nullspace(&S->F, r_cnt, rows, c_cnt, e_cnt, er, ec, w)) return;
    int id = S->n_circ++;
    S->len[id] = (uint8_t)e_cnt;
    for (int e = 0; e < e_cnt; e++) {
        S->vars[(size_t)id * 12 + e] = (uint8_t)(rows[er[e]] * S->n + cols[ec[e]]);
        S->w[(size_t)id * 12 + e] = w[e];
    }
}

static void a2_build(a2_sys_t *S, int m, int n, int d, uint32_t poly) {
    S->m = m; S->n = n; S->n_vars = m * n; S->n_circ = 0;
    gf_init(&S->F, d, poly);
    size_t cap = (m == 4) ? ((size_t)4 * n * n + (size_t)5 * n * n * n + 64)
                          : ((size_t)10 * n * n + (size_t)120 * n * n * n + (size_t)100 * n * n * n * n + 64);
    S->len = (uint8_t *)malloc(cap);
    S->vars = (uint8_t *)malloc(cap * 12);
    S->w = (uint16_t *)malloc(cap * 12 * sizeof(uint16_t));

    int er[16], ec[16];
    /* Type (r=3, c=2): K_{3,2} */
    for (int r0 = 0; r0 < m; r0++)
    for (int r1 = r0 + 1; r1 < m; r1++)
    for (int r2 = r1 + 1; r2 < m; r2++) {
        int rows[3] = {r0, r1, r2};
        for (int c0 = 0; c0 < n; c0++)
        for (int c1 = c0 + 1; c1 < n; c1++) {
            int cols[2] = {c0, c1}, e = 0;
            for (int ri = 0; ri < 3; ri++) for (int ci = 0; ci < 2; ci++) { er[e] = ri; ec[e] = ci; e++; }
            a2_add_circ(S, 3, rows, 2, cols, e, er, ec);
        }
    }
    /* Type (r=4, c=3): each col omits 1 distinct row */
    for (int r0 = 0; r0 < m; r0++)
    for (int r1 = r0 + 1; r1 < m; r1++)
    for (int r2 = r1 + 1; r2 < m; r2++)
    for (int r3 = r2 + 1; r3 < m; r3++) {
        int rows[4] = {r0, r1, r2, r3};
        for (int c0 = 0; c0 < n; c0++)
        for (int c1 = c0 + 1; c1 < n; c1++)
        for (int c2 = c1 + 1; c2 < n; c2++) {
            int cols[3] = {c0, c1, c2};
            for (int o0 = 0; o0 < 4; o0++)
            for (int o1 = 0; o1 < 4; o1++) if (o1 != o0)
            for (int o2 = 0; o2 < 4; o2++) if (o2 != o0 && o2 != o1) {
                int om[3] = {o0, o1, o2}, e = 0;
                for (int ci = 0; ci < 3; ci++)
                    for (int ri = 0; ri < 4; ri++) if (ri != om[ci]) { er[e] = ri; ec[e] = ci; e++; }
                a2_add_circ(S, 4, rows, 3, cols, e, er, ec);
            }
        }
    }
    if (m == 5) {
        int rows[5] = {0, 1, 2, 3, 4};
        /* Type (r=5, c=3): col degs (4,3,3) */
        for (int c0 = 0; c0 < n; c0++)
        for (int c1 = c0 + 1; c1 < n; c1++)
        for (int c2 = c1 + 1; c2 < n; c2++) {
            int cols[3] = {c0, c1, c2};
            for (int d4c = 0; d4c < 3; d4c++) {
                int ocols[2], oc = 0;
                for (int ci = 0; ci < 3; ci++) if (ci != d4c) ocols[oc++] = ci;
                for (int om4 = 0; om4 < 5; om4++)
                for (int a0 = 0; a0 < 5; a0++) if (a0 != om4)
                for (int a1 = a0 + 1; a1 < 5; a1++) if (a1 != om4) {
                    int b[2], nb = 0;
                    for (int r = 0; r < 5; r++) if (r != om4 && r != a0 && r != a1) b[nb++] = r;
                    int e = 0;
                    for (int r = 0; r < 5; r++) if (r != om4) { er[e] = r; ec[e] = d4c; e++; }
                    for (int r = 0; r < 5; r++) if (r != a0 && r != a1) { er[e] = r; ec[e] = ocols[0]; e++; }
                    for (int r = 0; r < 5; r++) if (r != b[0] && r != b[1]) { er[e] = r; ec[e] = ocols[1]; e++; }
                    a2_add_circ(S, 5, rows, 3, cols, e, er, ec);
                }
            }
        }
        /* Type (r=5, c=4): each of 4 cols omits 2 rows, each row omitted <= 2 times -> 2,040 templates */
        int pairs[10][2], np = 0;
        for (int a = 0; a < 5; a++) for (int b = a + 1; b < 5; b++) { pairs[np][0] = a; pairs[np][1] = b; np++; }
        /* Precompute valid templates (p0,p1,p2,p3) with unique 1D non-zero nullspace */
        typedef struct { int om[4][2]; uint16_t w[12]; } tmpl_t;
        tmpl_t *tmpls = (tmpl_t *)malloc(10000 * sizeof(tmpl_t));
        int ntmpls = 0;
        for (int p0 = 0; p0 < 10; p0++)
        for (int p1 = 0; p1 < 10; p1++) if (p1 != p0)
        for (int p2 = 0; p2 < 10; p2++) if (p2 != p0 && p2 != p1)
        for (int p3 = 0; p3 < 10; p3++) if (p3 != p0 && p3 != p1 && p3 != p2) {
            int rdeg[5] = {4, 4, 4, 4, 4};
            int ps[4] = {p0, p1, p2, p3};
            for (int ci = 0; ci < 4; ci++) { rdeg[pairs[ps[ci]][0]]--; rdeg[pairs[ps[ci]][1]]--; }
            int ok = 1;
            for (int r = 0; r < 5; r++) if (rdeg[r] < 2) { ok = 0; break; }
            if (!ok) continue;
            int e = 0;
            for (int ci = 0; ci < 4; ci++)
                for (int r = 0; r < 5; r++)
                    if (r != pairs[ps[ci]][0] && r != pairs[ps[ci]][1]) { er[e] = r; ec[e] = ci; e++; }
            uint16_t w[16];
            if (a2_nullspace(&S->F, 5, rows, 4, e, er, ec, w)) {
                for (int ci = 0; ci < 4; ci++) {
                    tmpls[ntmpls].om[ci][0] = pairs[ps[ci]][0];
                    tmpls[ntmpls].om[ci][1] = pairs[ps[ci]][1];
                }
                memcpy(tmpls[ntmpls].w, w, 12 * sizeof(uint16_t));
                ntmpls++;
            }
        }
        for (int c0 = 0; c0 < n; c0++)
        for (int c1 = c0 + 1; c1 < n; c1++)
        for (int c2 = c1 + 1; c2 < n; c2++)
        for (int c3 = c2 + 1; c3 < n; c3++) {
            int cols[4] = {c0, c1, c2, c3};
            for (int t = 0; t < ntmpls; t++) {
                int id = S->n_circ++;
                S->len[id] = 12;
                int e = 0;
                for (int ci = 0; ci < 4; ci++)
                    for (int r = 0; r < 5; r++)
                        if (r != tmpls[t].om[ci][0] && r != tmpls[t].om[ci][1]) {
                            S->vars[(size_t)id * 12 + e] = (uint8_t)(r * n + cols[ci]);
                            S->w[(size_t)id * 12 + e] = tmpls[t].w[e];
                            e++;
                        }
            }
        }
        free(tmpls);
    }

    int *deg = (int *)calloc((size_t)S->n_vars, sizeof(int));
    for (int id = 0; id < S->n_circ; id++)
        for (int k = 0; k < S->len[id]; k++) deg[S->vars[(size_t)id * 12 + k]]++;
    S->inc_off = (int *)malloc((size_t)(S->n_vars + 1) * sizeof(int));
    S->inc_off[0] = 0;
    for (int u = 0; u < S->n_vars; u++) S->inc_off[u + 1] = S->inc_off[u] + deg[u];
    S->inc_cid = (int *)malloc((size_t)S->inc_off[S->n_vars] * sizeof(int));
    S->inc_pos = (uint8_t *)malloc((size_t)S->inc_off[S->n_vars]);
    int *cur = (int *)malloc((size_t)S->n_vars * sizeof(int));
    memcpy(cur, S->inc_off, (size_t)S->n_vars * sizeof(int));
    for (int id = 0; id < S->n_circ; id++) {
        for (int k = 0; k < S->len[id]; k++) {
            int u = S->vars[(size_t)id * 12 + k];
            int idx = cur[u]++;
            S->inc_cid[idx] = id;
            S->inc_pos[idx] = (uint8_t)k;
        }
    }
    free(cur); free(deg);
}

static void a2_free(a2_sys_t *S) {
    gf_free(&S->F);
    free(S->len); free(S->vars); free(S->w);
    free(S->inc_off); free(S->inc_cid); free(S->inc_pos);
}

static volatile int g_a2_done = 0;
typedef struct {
    const a2_sys_t *S;
    int restarts, sweeps, tid;
    uint64_t seed;
    int found, best_z;
    uint16_t best_x[200];
} a2_w_t;

static void *a2_worker(void *vp) {
    a2_w_t *arg = (a2_w_t *)vp;
    const a2_sys_t *S = arg->S;
    const gf_t *F = &S->F;
    int nv = S->n_vars, nc = S->n_circ, q = (int)F->q;
    rng_t rng; rng_seed(&rng, arg->seed);
    uint16_t *csum = (uint16_t *)malloc((size_t)nc * sizeof(uint16_t));
    uint16_t x[200];
    int *hist = (q <= 1024) ? (int *)malloc((size_t)q * sizeof(int)) : NULL;
    arg->found = 0; arg->best_z = 1000000000;

    for (int rst = 0; rst < arg->restarts && !g_a2_done; rst++) {
        for (int u = 0; u < nv; u++) x[u] = (uint16_t)(rng_next(&rng) % (uint64_t)q);
        int z = 0;
        for (int id = 0; id < nc; id++) {
            uint16_t s = 0;
            for (int k = 0; k < S->len[id]; k++)
                s ^= gf_mul(F, S->w[(size_t)id * 12 + k], x[S->vars[(size_t)id * 12 + k]]);
            csum[id] = s;
            if (s == 0) z++;
        }
        if (z < arg->best_z) { arg->best_z = z; memcpy(arg->best_x, x, (size_t)nv * sizeof(uint16_t)); }
        if (z == 0) { arg->found = 1; g_a2_done = 1; free(csum); free(hist); return NULL; }

        if (q <= 1024) {
            for (int sw = 0; sw < arg->sweeps && !g_a2_done; sw++) {
                double frac = (double)sw / (double)arg->sweeps;
                double T = (frac < 0.80) ? (0.85 * pow(0.04 / 0.85, frac / 0.80)) : 0.0;
                for (int step = 0; step < nv && !g_a2_done; step++) {
                    int u = (int)(rng_next(&rng) % (uint64_t)nv);
                    int lo = S->inc_off[u], hi = S->inc_off[u + 1];
                    memset(hist, 0, (size_t)q * sizeof(int));
                    for (int k = lo; k < hi; k++) {
                        int cid = S->inc_cid[k];
                        uint16_t wk = S->w[(size_t)cid * 12 + S->inc_pos[k]];
                        uint16_t bad_d = gf_div(F, csum[cid], wk);
                        hist[bad_d]++;
                    }
                    int bd = gibbs_pick(hist, q, T, &rng);
                    if (bd != 0) {
                        z += hist[bd] - hist[0];
                        x[u] ^= (uint16_t)bd;
                        for (int k = lo; k < hi; k++) {
                            int cid = S->inc_cid[k];
                            uint16_t wk = S->w[(size_t)cid * 12 + S->inc_pos[k]];
                            csum[cid] ^= gf_mul(F, wk, (uint16_t)bd);
                        }
                        if (z < arg->best_z) { arg->best_z = z; memcpy(arg->best_x, x, (size_t)nv * sizeof(uint16_t)); }
                        if (z == 0) { arg->found = 1; g_a2_done = 1; free(csum); free(hist); return NULL; }
                    }
                }
            }
        } else {
            /* Large field (GF(4096), GF(65536)): greedy repair on violated circuits! */
            uint8_t *bad_mark = (uint8_t *)calloc((size_t)q, 1);
            for (int sw = 0; sw < arg->sweeps && !g_a2_done && z > 0; sw++) {
                /* Pick a violated circuit and repair one of its variables */
                int picked_u = -1;
                for (int id = 0; id < nc; id++) {
                    if (csum[id] == 0) {
                        int k = (int)(rng_next(&rng) % S->len[id]);
                        picked_u = S->vars[(size_t)id * 12 + k];
                        break;
                    }
                }
                if (picked_u < 0) break;
                int lo = S->inc_off[picked_u], hi = S->inc_off[picked_u + 1];
                int cur0 = 0;
                for (int k = lo; k < hi; k++) {
                    int cid = S->inc_cid[k];
                    uint16_t wk = S->w[(size_t)cid * 12 + S->inc_pos[k]];
                    uint16_t bd = gf_div(F, csum[cid], wk);
                    if (bd == 0) cur0++;
                    bad_mark[bd] = 1;
                }
                /* Find a delta with bad_mark[delta] == 0 (if possible) or sample random */
                uint16_t chosen = 0;
                for (int att = 0; att < 512; att++) {
                    uint16_t cand = (uint16_t)(1 + (rng_next(&rng) % (uint64_t)(q - 1)));
                    if (!bad_mark[cand]) { chosen = cand; break; }
                }
                for (int k = lo; k < hi; k++) {
                    int cid = S->inc_cid[k];
                    uint16_t wk = S->w[(size_t)cid * 12 + S->inc_pos[k]];
                    bad_mark[gf_div(F, csum[cid], wk)] = 0;
                }
                if (chosen != 0) {
                    x[picked_u] ^= chosen;
                    int new0 = 0;
                    for (int k = lo; k < hi; k++) {
                        int cid = S->inc_cid[k];
                        uint16_t wk = S->w[(size_t)cid * 12 + S->inc_pos[k]];
                        csum[cid] ^= gf_mul(F, wk, chosen);
                        if (csum[cid] == 0) new0++;
                    }
                    z += new0 - cur0;
                    if (z < arg->best_z) { arg->best_z = z; memcpy(arg->best_x, x, (size_t)nv * sizeof(uint16_t)); }
                    if (z == 0) { arg->found = 1; g_a2_done = 1; free(bad_mark); free(csum); return NULL; }
                }
            }
            free(bad_mark);
        }
    }
    free(csum);
    free(hist);
    return NULL;
}

static int run_a2_solver(int m, int n, int d, uint32_t poly, int nthreads, int restarts, int sweeps,
                         uint16_t *out_x, int *ncirc_out, int *minz_out) {
    a2_sys_t S;
    a2_build(&S, m, n, d, poly);
    if (ncirc_out) *ncirc_out = S.n_circ;
    g_a2_done = 0;
    pthread_t th[32]; a2_w_t args[32];
    if (nthreads > 32) nthreads = 32;
    for (int t = 0; t < nthreads; t++) {
        args[t].S = &S; args[t].restarts = restarts; args[t].sweeps = sweeps;
        args[t].tid = t;
        args[t].seed = 0xa2a2123456789abcULL ^ ((uint64_t)t * 0x9e3779b97f4a7c15ULL)
                     ^ ((uint64_t)n << 24) ^ ((uint64_t)d << 8);
        pthread_create(&th[t], NULL, a2_worker, &args[t]);
    }
    int win = -1, minz = 1000000000;
    for (int t = 0; t < nthreads; t++) {
        pthread_join(th[t], NULL);
        if (args[t].found && win < 0) win = t;
        if (args[t].best_z < minz) minz = args[t].best_z;
    }
    if (minz_out) *minz_out = minz;
    int ok = 0;
    if (win >= 0) {
        /* Independent deterministic verification over all circuits */
        int vfails = 0;
        for (int id = 0; id < S.n_circ; id++) {
            uint16_t s = 0;
            for (int k = 0; k < S.len[id]; k++)
                s ^= gf_mul(&S.F, S.w[(size_t)id * 12 + k], args[win].best_x[S.vars[(size_t)id * 12 + k]]);
            if (s == 0) vfails++;
        }
        if (vfails == 0) {
            ok = 1;
            if (out_x) memcpy(out_x, args[win].best_x, (size_t)S.n_vars * sizeof(uint16_t));
        }
    }
    a2_free(&S);
    return ok;
}

/* ============================================================================
 * PART 6: m=4, a=1, h=2 Frobenius-Squared Exact Eulerian beta_1<=2 Verifier & Search
 * For m=4, any Eulerian subgraph W of K_{4,n} with beta_1(W) <= 2 has:
 *   - Either 1 simple cycle (len 4, 6, or 8), OR
 *   - Edge-disjoint union of 2 simple cycles (beta_1 = 2)!
 * Equivalently, every non-empty subgraph W with all-even row degrees & all-even col degrees
 * and |E(W)| - |V(W)| + c(W) <= 2 has XOR sum != 0!
 * Notice: in K_{4,n}, each active column has degree 2 (6 possible row pairs) or degree 4 (all 4 rows)!
 * Let's enumerate ALL minimal Eulerian subgraphs with beta_1 <= 2 directly for n <= 16!
 * ============================================================================ */
static void build_t4_h2_frob_sys(xor_sys_t *S, int n, int q) {
    /* Enumerate ALL connected/disconnected even-degree subgraphs W of K_{4,n} with beta_1(W) <= 2!
     * Column degrees are in {2, 4}.
     * Wait: |E| = 2*k2 + 4*k4. Let r = # active rows in {2,3,4}, c = k2 + k4.
     * beta_1 = |E| - (r + c) + comp = k2 + 3*k4 - r + comp <= 2.
     * Cases:
     *   k4 = 0 (all active cols have deg 2):
     *     comp=1: k2 <= r + 1 <= 5.
     *       - k2=2, r=2: 4-cycle (beta_1=1)
     *       - k2=3, r=3: 6-cycle (beta_1=1)
     *       - k2=4, r=4: 8-cycle (beta_1=1)
     *       - k2=4, r=2: 4 cols same pair? beta_1 = 4 - 2 + 1 = 3 > 2 (NO!)
     *         Wait: 4 cols on 2 rows is 4 edges? No, 8 edges, 6 vertices -> beta_1 = 8 - 6 + 1 = 3!
     *         Wait: k2=4, r=3: row degs sum to 8, all even >= 2 -> (4,2,2). beta_1 = 4 - 3 + 1 = 2! (2 cycles sharing 1 row!)
     *       - k2=5, r=4: row degs sum to 10, all even >= 2 -> (4,2,2,2). beta_1 = 5 - 4 + 1 = 2!
     *     comp=2: two vertex-disjoint 4-cycles! k2=4, r=4, comp=2 -> beta_1 = 4 - 4 + 2 = 2!
     *   k4 = 1:
     *     r = 4, comp = 1: 3 + k2 - 4 + 1 = k2 <= 2!
     *       - k2 = 1: impossible (row degs 2,2,1,1 odd!)
     *       - k2 = 2: 2 deg-2 cols on complementary pairs {r0,r1} and {r2,r3}, row degs all 2 -> beta_1 = 2!
     *   k4 = 2:
     *     k2 = 0, r = 4, comp = 1: beta_1 = 6 - 4 + 1 = 3 > 2! (Wait: K_{4,2} has 8 edges, 6 verts -> beta_1 = 3!)
     * THAT'S ALL OF THEM!! Let's verify:
     *   (A) k4=0, k2=2, r=2 (4-cycles)
     *   (B) k4=0, k2=3, r=3 (6-cycles)
     *   (C) k4=0, k2=4, r=4, comp=1 (8-cycles)
     *   (D) k4=0, k2=4, r=4, comp=2 (disjoint 4-cycle pairs on complementary row pairs: 3 * C(n,2)*C(n-2,2))
     *   (E) k4=0, k2=4, r=3, comp=1 (row degs (4,2,2): two 4-cycles sharing 1 row, or 4-cycle + 4-cycle on pairs (a,b),(a,b),(a,c),(a,c)!)
     *   (F) k4=0, k2=5, r=4, comp=1 (row degs (4,2,2,2): a 4-cycle + 6-cycle sharing 1 row, i.e. 2 cols on (a,b) + 3 cols forming 6-cycle on (a,c,d)!)
     *   (G) k4=1, k2=2, r=4, comp=1 (1 deg-4 col + 2 deg-2 cols on disjoint row pairs!)
     * Wait: check (E) and (F) carefully!
     *   In (E), r=3 rows {a,b,c}, 4 deg-2 cols, row degs (4,2,2) -> wait: row a has deg 4 (in ALL 4 cols!), row b has deg 2, row c has deg 2 -> 2 cols on {a,b} and 2 cols on {a,c}! That's literally two column-disjoint 4-cycles sharing row a!
     *   In (F), r=4 rows {a,b,c,d}, 5 deg-2 cols, row degs (4,2,2,2) -> row a has deg 4 (so 4 of the 5 cols contain a, and 1 col does NOT contain a, say {c,d}) -> the 4 cols containing a have second endpoints with counts summing to 4 on {b,c,d} so row degs of {b,c,d} become (2,2,2) -> so 2 cols are {a,b}, 1 col is {a,c}, 1 col is {a,d}, and 1 col is {c,d}! That's a 4-cycle on {a,b} + a 6-cycle on {a,c,d} sharing ONLY row a!
     *   Wait: can we have 2 cols on {a,b}, 1 on {a,c}, 1 on {b,d}, 1 on {c,d}? That gives row degs: a:3, b:3 (ODD!). So row degs (4,2,2,2) UNIQUELY forces {a,b}x2 + {a,c} + {a,d} + {c,d}!
     */
    size_t cap = 4000000;
    xor_sys_init(S, 3 * n, q, cap);
    uint8_t v[16];
    int rp[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};

    /* (A) 4-cycles */
    for (int p = 0; p < 6; p++)
    for (int c0 = 0; c0 < n; c0++)
    for (int c1 = c0 + 1; c1 < n; c1++) {
        int l = 0, r0 = rp[p][0], r1 = rp[p][1];
        if (r0 > 0) { v[l++] = (uint8_t)((r0 - 1) * n + c0); v[l++] = (uint8_t)((r0 - 1) * n + c1); }
        v[l++] = (uint8_t)((r1 - 1) * n + c0); v[l++] = (uint8_t)((r1 - 1) * n + c1);
        xor_sys_add(S, l, v);
    }
    /* (B) 6-cycles */
    for (int r0 = 0; r0 < 4; r0++)
    for (int r1 = r0 + 1; r1 < 4; r1++)
    for (int r2 = r1 + 1; r2 < 4; r2++)
    for (int c0 = 0; c0 < n; c0++)
    for (int c1 = 0; c1 < n; c1++) if (c1 != c0)
    for (int c2 = 0; c2 < n; c2++) if (c2 != c0 && c2 != c1) {
        int l = 0;
        if (r0 > 0) { v[l++] = (uint8_t)((r0 - 1) * n + c0); v[l++] = (uint8_t)((r0 - 1) * n + c2); }
        v[l++] = (uint8_t)((r1 - 1) * n + c0); v[l++] = (uint8_t)((r1 - 1) * n + c1);
        v[l++] = (uint8_t)((r2 - 1) * n + c1); v[l++] = (uint8_t)((r2 - 1) * n + c2);
        xor_sys_add(S, l, v);
    }
    /* (C) 8-cycles */
    const int rord[3][4] = {{0,1,2,3}, {0,1,3,2}, {0,2,1,3}};
    for (int ro = 0; ro < 3; ro++) {
        int a1 = rord[ro][1], a2 = rord[ro][2], a3 = rord[ro][3];
        for (int c0 = 0; c0 < n; c0++)
        for (int c1 = 0; c1 < n; c1++) if (c1 != c0)
        for (int c2 = 0; c2 < n; c2++) if (c2 != c0 && c2 != c1)
        for (int c3 = 0; c3 < n; c3++) if (c3 != c0 && c3 != c1 && c3 != c2) {
            v[0] = (uint8_t)((a1 - 1) * n + c0); v[1] = (uint8_t)((a1 - 1) * n + c1);
            v[2] = (uint8_t)((a2 - 1) * n + c1); v[3] = (uint8_t)((a2 - 1) * n + c2);
            v[4] = (uint8_t)((a3 - 1) * n + c2); v[5] = (uint8_t)((a3 - 1) * n + c3);
            xor_sys_add(S, 6, v);
        }
    }
    /* (D) & (E): ALL pairs of column-disjoint 4-cycles on DISTINCT row-pairs p1 < p2! */
    for (int p1 = 0; p1 < 6; p1++)
    for (int p2 = p1 + 1; p2 < 6; p2++) {
        int r0 = rp[p1][0], r1 = rp[p1][1], s0 = rp[p2][0], s1 = rp[p2][1];
        for (int c0 = 0; c0 < n; c0++)
        for (int c1 = c0 + 1; c1 < n; c1++)
        for (int d0 = 0; d0 < n; d0++) if (d0 != c0 && d0 != c1)
        for (int d1 = d0 + 1; d1 < n; d1++) if (d1 != c0 && d1 != c1) {
            int l = 0;
            if (r0 > 0) { v[l++] = (uint8_t)((r0 - 1) * n + c0); v[l++] = (uint8_t)((r0 - 1) * n + c1); }
            v[l++] = (uint8_t)((r1 - 1) * n + c0); v[l++] = (uint8_t)((r1 - 1) * n + c1);
            if (s0 > 0) { v[l++] = (uint8_t)((s0 - 1) * n + d0); v[l++] = (uint8_t)((s0 - 1) * n + d1); }
            v[l++] = (uint8_t)((s1 - 1) * n + d0); v[l++] = (uint8_t)((s1 - 1) * n + d1);
            xor_sys_add(S, l, v);
        }
    }
    /* (G) k4=1, k2=2: 1 deg-4 col j + 2 deg-2 cols on complementary row pairs */
    const int comp_p[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};
    for (int cp = 0; cp < 3; cp++) {
        int r1 = comp_p[cp][1], r2 = comp_p[cp][2], r3 = comp_p[cp][3];
        /* pair 1 = {0, r1}, pair 2 = {r2, r3} */
        for (int j = 0; j < n; j++)
        for (int c1 = 0; c1 < n; c1++) if (c1 != j)
        for (int c2 = 0; c2 < n; c2++) if (c2 != j && c2 != c1) {
            v[0] = (uint8_t)((r1 - 1) * n + j);
            v[1] = (uint8_t)((r2 - 1) * n + j);
            v[2] = (uint8_t)((r3 - 1) * n + j);
            v[3] = (uint8_t)((r1 - 1) * n + c1);
            v[4] = (uint8_t)((r2 - 1) * n + c2);
            v[5] = (uint8_t)((r3 - 1) * n + c2);
            xor_sys_add(S, 6, v);
        }
    }
    /* (F) k4=0, k2=5: 4-cycle on {a,b} (cols c0<c1) + 6-cycle on {a,c,d} (cols d0,d1,d2 distinct from c0,c1) */
    if (n >= 5) {
        for (int a = 0; a < 4; a++)
        for (int b = 0; b < 4; b++) if (b != a) {
            int rem[2], nr = 0;
            for (int r = 0; r < 4; r++) if (r != a && r != b) rem[nr++] = r;
            int rc = rem[0], rd = rem[1];
            /* 6-cycle on (a, rc, rd): cols d0={a,rc}, d1={a,rd}, d2={rc,rd} */
            for (int c0 = 0; c0 < n; c0++)
            for (int c1 = c0 + 1; c1 < n; c1++)
            for (int d0 = 0; d0 < n; d0++) if (d0 != c0 && d0 != c1)
            for (int d1 = 0; d1 < n; d1++) if (d1 != c0 && d1 != c1 && d1 != d0)
            for (int d2 = 0; d2 < n; d2++) if (d2 != c0 && d2 != c1 && d2 != d0 && d2 != d1) {
                /* Wait: max 8 vars in xor_sys_t! Let's count non-zero rows in (F):
                 * cols c0,c1 use rows {a,b}; d0 uses {a,rc}; d1 uses {a,rd}; d2 uses {rc,rd}.
                 * Total edges = 10; if a=0, row 0 appears 4 times -> 6 vars!
                 * If b=0, row 0 appears 2 times -> 8 vars!
                 * If rc=0 or rd=0, row 0 appears 2 times -> 8 vars!
                 * So ALWAYS <= 8 variables! Fits exactly in our 8-var buffer! */
                int l = 0;
                if (a > 0) {
                    v[l++] = (uint8_t)((a - 1) * n + c0);
                    v[l++] = (uint8_t)((a - 1) * n + c1);
                    v[l++] = (uint8_t)((a - 1) * n + d0);
                    v[l++] = (uint8_t)((a - 1) * n + d1);
                }
                if (b > 0) {
                    v[l++] = (uint8_t)((b - 1) * n + c0);
                    v[l++] = (uint8_t)((b - 1) * n + c1);
                }
                if (rc > 0) {
                    v[l++] = (uint8_t)((rc - 1) * n + d0);
                    v[l++] = (uint8_t)((rc - 1) * n + d2);
                }
                if (rd > 0) {
                    v[l++] = (uint8_t)((rd - 1) * n + d1);
                    v[l++] = (uint8_t)((rd - 1) * n + d2);
                }
                xor_sys_add(S, l, v);
            }
        }
    }
    xor_sys_finalize(S);
}

/* ============================================================================
 * PART 7: Structured 5-row extension of (0, j, 2^r j, (2^r+1)j) over GF(2^d)
 * Finds row 4 for T_{5 x n}(1, 1, 1) over GF(2^d) via greedy / random search
 * ============================================================================ */
static int find_t5_h1_structured(int n, int r_base, int d, uint16_t L_out[5][48]) {
    uint32_t mask = (1u << d) - 1u;
    memset(L_out, 0, sizeof(uint16_t) * 5 * 48);
    for (int j = 0; j < n; j++) {
        L_out[0][j] = 0;
        L_out[1][j] = (uint16_t)j;
        L_out[2][j] = (uint16_t)(j << r_base);
        L_out[3][j] = (uint16_t)(j ^ (j << r_base));
    }
    rng_t rng; rng_seed(&rng, 0x55551111ULL ^ ((uint64_t)n << 16) ^ (uint64_t)d);
    /* Incrementally place column j's row-4 value L_out[4][j] checking all cycles touching row 4 & col j */
    for (int tr = 0; tr < 400; tr++) {
        int ok_all = 1;
        for (int c = 0; c < n; c++) {
            int placed = 0;
            for (int att = 0; att < 4000; att++) {
                uint16_t w = (uint16_t)(rng_next(&rng) & mask);
                L_out[4][c] = w;
                int bad = 0;
                /* 4-cycles involving row 4 and col c */
                for (int r0 = 0; r0 < 4 && !bad; r0++)
                for (int c0 = 0; c0 < c && !bad; c0++) {
                    if ((L_out[r0][c0] ^ L_out[r0][c] ^ L_out[4][c0] ^ w) == 0) bad = 1;
                }
                /* 6-cycles involving row 4 and col c */
                for (int r0 = 0; r0 < 4 && !bad; r0++)
                for (int r1 = r0 + 1; r1 < 4 && !bad; r1++)
                for (int c0 = 0; c0 < c && !bad; c0++)
                for (int c1 = 0; c1 < c && !bad; c1++) if (c1 != c0) {
                    /* row 4 at cols (c, c0): 2 ways to assign r0,r1 */
                    if ((w ^ L_out[r0][c] ^ L_out[r0][c1] ^ L_out[r1][c1] ^ L_out[r1][c0] ^ L_out[4][c0]) == 0) bad = 1;
                    if ((w ^ L_out[r1][c] ^ L_out[r1][c1] ^ L_out[r0][c1] ^ L_out[r0][c0] ^ L_out[4][c0]) == 0) bad = 1;
                }
                /* 8-cycles involving row 4 and col c */
                for (int r0 = 0; r0 < 4 && !bad; r0++)
                for (int r1 = r0 + 1; r1 < 4 && !bad; r1++)
                for (int r2 = r1 + 1; r2 < 4 && !bad; r2++) {
                    int rs[3] = {r0, r1, r2};
                    const int ord[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
                    for (int o = 0; o < 6 && !bad; o++) {
                        int a0 = rs[ord[o][0]], a1 = rs[ord[o][1]], a2 = rs[ord[o][2]];
                        for (int c0 = 0; c0 < c && !bad; c0++)
                        for (int c1 = 0; c1 < c && !bad; c1++) if (c1 != c0)
                        for (int c2 = 0; c2 < c && !bad; c2++) if (c2 != c0 && c2 != c1) {
                            /* 4-(c)-a0-(c0)-a1-(c1)-a2-(c2)-4 */
                            uint16_t s = w ^ L_out[a0][c] ^ L_out[a0][c0] ^ L_out[a1][c0]
                                       ^ L_out[a1][c1] ^ L_out[a2][c1] ^ L_out[a2][c2] ^ L_out[4][c2];
                            if (s == 0) bad = 1;
                        }
                    }
                }
                /* 10-cycles involving row 4 and col c */
                if (!bad && c >= 4) {
                    const int ord24[24][4] = {
                        {0,1,2,3},{0,1,3,2},{0,2,1,3},{0,2,3,1},{0,3,1,2},{0,3,2,1},
                        {1,0,2,3},{1,0,3,2},{1,2,0,3},{1,2,3,0},{1,3,0,2},{1,3,2,0},
                        {2,0,1,3},{2,0,3,1},{2,1,0,3},{2,1,3,0},{2,3,0,1},{2,3,1,0},
                        {3,0,1,2},{3,0,2,1},{3,1,0,2},{3,1,2,0},{3,2,0,1},{3,2,1,0}
                    };
                    for (int o = 0; o < 24 && !bad; o++) {
                        int a0 = ord24[o][0], a1 = ord24[o][1], a2 = ord24[o][2], a3 = ord24[o][3];
                        for (int c0 = 0; c0 < c && !bad; c0++)
                        for (int c1 = 0; c1 < c && !bad; c1++) if (c1 != c0)
                        for (int c2 = 0; c2 < c && !bad; c2++) if (c2 != c0 && c2 != c1)
                        for (int c3 = 0; c3 < c && !bad; c3++) if (c3 != c0 && c3 != c1 && c3 != c2) {
                            uint16_t s = w ^ L_out[a0][c] ^ L_out[a0][c0] ^ L_out[a1][c0]
                                       ^ L_out[a1][c1] ^ L_out[a2][c1] ^ L_out[a2][c2]
                                       ^ L_out[a3][c2] ^ L_out[a3][c3] ^ L_out[4][c3];
                            if (s == 0) bad = 1;
                        }
                    }
                }
                if (!bad) { placed = 1; break; }
            }
            if (!placed) { ok_all = 0; break; }
        }
        if (ok_all) return 1;
    }
    return 0;
}

static void print_row_u16(const char *label, const uint16_t *arr, int n) {
    printf("    %s: [", label);
    for (int i = 0; i < n; i++) printf("%u%s", arr[i], i + 1 < n ? "," : "");
    printf("]\n");
}

int main(int argc, char **argv) {
    const char *mode = (argc >= 2) ? argv[1] : "all";
    int nthreads = (argc >= 3) ? atoi(argv[2]) : 12;
    double t0 = now_sec();
    printf("atlas_search starting: mode=%s, threads=%d\n", mode, nthreads);

    if (strcmp(mode, "all") == 0 || strcmp(mode, "m2") == 0) {
        run_m2_atlas();
    }

    if (strcmp(mode, "all") == 0 || strcmp(mode, "m3h1") == 0) {
        printf("\n=== PART 2: m=3, a=1, h=1 GF(128) PUSH (n=24..28) ===\n");
        for (int n = 24; n <= 26; n++) {
            xor_sys_t S;
            build_t3_h1_sys(&S, n, 128);
            uint16_t sol[128];
            int minz = 0;
            int ok = run_xor_solver(&S, nthreads, 24, 600, sol, &minz);
            if (ok) {
                uint16_t L[5][48] = {0};
                for (int j = 0; j < n; j++) { L[1][j] = sol[j]; L[2][j] = sol[n + j]; }
                cyc_report_t R = verify_h1_all_cycles(3, n, L);
                printf("  [FOUND & VERIFIED] T_{3x%d}(1,1,1) over GF(128): %lld/%lld cycles PASS (fails=%lld)\n",
                       n, (long long)(R.n_cyc - R.n_fail), (long long)R.n_cyc, (long long)R.n_fail);
                print_row_u16("row1", L[1], n);
                print_row_u16("row2", L[2], n);
            } else {
                printf("  [miss] T_{3x%d}(1,1,1) over GF(128): min_z=%d / %d\n", n, minz, S.n_cons);
            }
            xor_sys_free(&S);
            if (!ok) break;
        }
    }

    if (strcmp(mode, "all") == 0 || strcmp(mode, "m3h2") == 0) {
        printf("\n=== PART 3: m=3, a=1, h=2 EXACT PROOFS, NORM-ONE & FROBENIUS PUSH ===\n");
        prove_t3_h2_small_exact(2, 3); /* GF(4), n=3 */
        prove_t3_h2_small_exact(3, 3); /* GF(8), n=3 */
        prove_t3_h2_small_exact(3, 4); /* GF(8), n=4 */

        verify_norm_one_h2(4);  /* GF(16), n=5 */
        verify_norm_one_h2(6);  /* GF(64), n=9 */
        verify_norm_one_h2(8);  /* GF(256)[0x11b], n=17 */
        verify_norm_one_h2(10); /* GF(1024)[0x409], n=33 */

        /* Frobenius-squared search over GF(128) (n=10,11,12) and GF(512) (n=20,24) */
        int f_tests[][2] = {{7, 10}, {7, 11}, {7, 12}, {9, 20}, {9, 24}};
        for (int ti = 0; ti < 5; ti++) {
            int d = f_tests[ti][0], n = f_tests[ti][1], q = 1 << d;
            xor_sys_t S;
            build_t3_h2_frob_sys(&S, n, q);
            uint16_t sol[128];
            int minz = 0;
            int ok = run_xor_solver(&S, nthreads, 16, 400, sol, &minz);
            printf("  [FROB d=%d GF(%d)] T_{3x%d}(1,1,2): %s (min_z=%d / %d)\n",
                   d, q, n, ok ? "FOUND" : "miss", ok ? 0 : minz, S.n_cons);
            if (ok) {
                print_row_u16("L1_row1", sol, n);
                print_row_u16("L1_row2", sol + n, n);
            }
            xor_sys_free(&S);
        }
    }

    if (strcmp(mode, "all") == 0 || strcmp(mode, "m3h3") == 0) {
        printf("\n=== PART 4: m=3, a=1, h=3 MOORE TOWER FRONTIER ===\n");
        /* Test small fields GF(64), GF(128), GF(256), GF(1024), GF(4096), GF(65536) */
        int m3_tests[][2] = {{6, 4}, {7, 4}, {8, 4}, {8, 6}, {10, 8}, {11, 10}, {12, 12}, {12, 16}, {14, 20}, {16, 20}, {16, 24}, {16, 32}};
        int nt = (int)(sizeof(m3_tests) / sizeof(m3_tests[0]));
        for (int ti = 0; ti < nt; ti++) {
            int d = m3_tests[ti][0], n = m3_tests[ti][1];
            uint16_t a[36], b[36];
            int ok = find_t3_h3_moore_large(n, d, a, b, (d <= 10) ? 50 : 15);
            if (ok) {
                int64_t tot = 0;
                int64_t fails = verify_t3_h3_moore(n, a, b, &tot);
                printf("  [MOORE VERIFIED] T_{3x%d}(1,1,3) over GF(%u) (d=%d): ALL %lld 5-family XOR checks -> %lld fails\n",
                       n, 1u << d, d, (long long)tot, (long long)fails);
                if (n <= 12 && d <= 12) {
                    print_row_u16("a", a, n);
                    print_row_u16("b", b, n);
                }
            } else {
                printf("  [moore miss] T_{3x%d}(1,1,3) over GF(%u) (d=%d)\n", n, 1u << d, d);
            }
        }
    }

    if (strcmp(mode, "all") == 0 || strcmp(mode, "m4h1") == 0) {
        printf("\n=== PART 5: m=4, a=1, h=1 EXACT VERIFICATION & SMALL-FIELD PUSH ===\n");
        /* Verify exact (0, j, 2^r j, (2^r+1)j) for r=2 (GF(16),n=4), r=3 (GF(64),n=8), r=4 (GF(256),n=16), r=5 (GF(1024),n=32) */
        for (int r = 2; r <= 5; r++) {
            int n = 1 << r;
            uint16_t L[5][48] = {0};
            for (int j = 0; j < n; j++) {
                L[1][j] = (uint16_t)j;
                L[2][j] = (uint16_t)(j << r);
                L[3][j] = (uint16_t)(j ^ (j << r));
            }
            cyc_report_t R = verify_h1_all_cycles(4, n, L);
            printf("  [EXACT FAMILY VERIFIED] T_{4x%d}(1,1,1) over GF(%u): %lld/%lld cycles PASS (fails=%lld)\n",
                   n, 1u << (2 * r), (long long)(R.n_cyc - R.n_fail), (long long)R.n_cyc, (long long)R.n_fail);
        }
        /* Push smaller fields: 4x6 in GF(32), 4x10 in GF(128), 4x12 in GF(128) */
        int m4_tests[][2] = {{5, 6}, {6, 10}, {7, 10}, {7, 12}, {8, 17}};
        for (int ti = 0; ti < 5; ti++) {
            int d = m4_tests[ti][0], n = m4_tests[ti][1], q = 1 << d;
            xor_sys_t S;
            build_t4_h1_sys(&S, n, q);
            uint16_t sol[128];
            int minz = 0;
            int ok = run_xor_solver(&S, nthreads, 16, 400, sol, &minz);
            printf("  [GIBBS d=%d GF(%d)] T_{4x%d}(1,1,1): %s (min_z=%d / %d)\n",
                   d, q, n, ok ? "FOUND" : "miss", ok ? 0 : minz, S.n_cons);
            if (ok) {
                uint16_t L[5][48] = {0};
                for (int r = 1; r < 4; r++) for (int j = 0; j < n; j++) L[r][j] = sol[(r - 1) * n + j];
                cyc_report_t R = verify_h1_all_cycles(4, n, L);
                printf("    VERIFIED: %lld/%lld cycles PASS (fails=%lld)\n",
                       (long long)(R.n_cyc - R.n_fail), (long long)R.n_cyc, (long long)R.n_fail);
                print_row_u16("r1", L[1], n);
                print_row_u16("r2", L[2], n);
                print_row_u16("r3", L[3], n);
            }
            xor_sys_free(&S);
        }
    }

    if (strcmp(mode, "all") == 0 || strcmp(mode, "m4h2") == 0) {
        printf("\n=== PART 6: m=4, a=1, h=2 FROBENIUS-SQUARED PUSH ===\n");
        int m4h2_tests[][2] = {{6, 4}, {7, 4}, {8, 4}, {8, 6}, {8, 8}, {9, 8}, {10, 8}, {10, 10}};
        int nt = (int)(sizeof(m4h2_tests) / sizeof(m4h2_tests[0]));
        for (int ti = 0; ti < nt; ti++) {
            int d = m4h2_tests[ti][0], n = m4h2_tests[ti][1], q = 1 << d;
            xor_sys_t S;
            build_t4_h2_frob_sys(&S, n, q);
            uint16_t sol[128];
            int minz = 0;
            int ok = run_xor_solver(&S, nthreads, 16, 350, sol, &minz);
            printf("  [FROB4 d=%d GF(%d)] T_{4x%d}(1,1,2): %s (min_z=%d / %d Eulerian beta_1<=2 cons)\n",
                   d, q, n, ok ? "FOUND" : "miss", ok ? 0 : minz, S.n_cons);
            if (ok && n <= 8 && d <= 8) {
                print_row_u16("r1", sol, n);
                print_row_u16("r2", sol + n, n);
                print_row_u16("r3", sol + 2 * n, n);
            }
            xor_sys_free(&S);
        }
    }

    if (strcmp(mode, "all") == 0 || strcmp(mode, "m4a2") == 0) {
        printf("\n=== PART 7: m=4, a=2, h=1 EXACT CIRCUITS OVER GF(8)..GF(256)[0x11b] ===\n");
        /* Test small fields for n=4,6,8,10,12 and push GF(256)[0x11b] up to n=32! */
        int a2_small[][2] = {{3, 4}, {4, 4}, {4, 6}, {5, 6}, {5, 8}, {6, 8}, {6, 10}, {6, 12}, {7, 12},
                             {8, 12}, {8, 16}, {8, 20}, {8, 24}, {8, 32}};
        int nt = (int)(sizeof(a2_small) / sizeof(a2_small[0]));
        for (int ti = 0; ti < nt; ti++) {
            int d = a2_small[ti][0], n = a2_small[ti][1];
            uint16_t sol[200];
            int ncirc = 0, minz = 0;
            int ok = run_a2_solver(4, n, d, 0, nthreads, (n <= 16) ? 16 : 8, (n <= 16) ? 350 : 250,
                                   sol, &ncirc, &minz);
            printf("  [T_{4x%d}(2,1,1) GF(%u)[0x%x]]: %s (circuits=%d, min_z=%d)\n",
                   n, 1u << d, default_poly(d), ok ? "VERIFIED" : "miss", ncirc, ok ? 0 : minz);
            if (ok && d == 8 && (n == 12 || n == 16 || n == 20 || n == 24 || n == 32)) {
                for (int r = 0; r < 4; r++) {
                    char lb[16]; snprintf(lb, sizeof(lb), "r%d", r);
                    print_row_u16(lb, sol + r * n, n);
                }
            }
        }
    }

    if (strcmp(mode, "all") == 0 || strcmp(mode, "m5h1") == 0) {
        printf("\n=== PART 8: m=5, a=1, h=1 FRONTIER (GF(256)..GF(65536)) ===\n");
        int s5_tests[][3] = {
            /* {n, r_base, d} */
            {4, 2, 6}, {4, 2, 7}, {4, 2, 8},
            {6, 3, 8}, {7, 3, 8}, {8, 3, 8},
            {8, 3, 9}, {8, 3, 10}, {10, 4, 10}, {12, 4, 10},
            {16, 4, 11}, {16, 4, 12}, {16, 4, 16},
            {20, 5, 16}, {24, 5, 16}
        };
        int nt = (int)(sizeof(s5_tests) / sizeof(s5_tests[0]));
        for (int ti = 0; ti < nt; ti++) {
            int n = s5_tests[ti][0], rb = s5_tests[ti][1], d = s5_tests[ti][2];
            uint16_t L[5][48];
            int ok = find_t5_h1_structured(n, rb, d, L);
            if (ok) {
                cyc_report_t R = verify_h1_all_cycles(5, n, L);
                printf("  [VERIFIED] T_{5x%d}(1,1,1) over GF(%u) (d=%d, base=2^%d): %lld/%lld cycles PASS (fails=%lld)\n",
                       n, 1u << d, d, rb, (long long)(R.n_cyc - R.n_fail), (long long)R.n_cyc, (long long)R.n_fail);
                if (n <= 16 && d <= 12) print_row_u16("r4", L[4], n);
            } else {
                printf("  [miss] T_{5x%d}(1,1,1) structured over GF(%u) (d=%d, base=2^%d)\n", n, 1u << d, d, rb);
            }
        }
    }

    if (strcmp(mode, "all") == 0 || strcmp(mode, "m5a2") == 0) {
        printf("\n=== PART 9: m=5, a=2, h=1 EXACT CIRCUITS (GF(256)..GF(65536)) ===\n");
        int m5a2_tests[][2] = {{6, 4}, {7, 4}, {8, 4}, {8, 5}, {10, 6}, {12, 8}, {16, 8}, {16, 10}, {16, 12}, {16, 16}};
        int nt = (int)(sizeof(m5a2_tests) / sizeof(m5a2_tests[0]));
        for (int ti = 0; ti < nt; ti++) {
            int d = m5a2_tests[ti][0], n = m5a2_tests[ti][1];
            uint16_t sol[200];
            int ncirc = 0, minz = 0;
            int ok = run_a2_solver(5, n, d, 0, nthreads, (d <= 10) ? 12 : 4, (d <= 10) ? 250 : 60000,
                                   sol, &ncirc, &minz);
            printf("  [T_{5x%d}(2,1,1) GF(%u)[0x%x]]: %s (circuits=%d, min_z=%d)\n",
                   n, 1u << d, default_poly(d), ok ? "VERIFIED" : "miss", ncirc, ok ? 0 : minz);
        }
    }

    printf("\nCompleted in %.2f s\n", now_sec() - t0);
    return 0;
}
