/*
 * verify_grid_constructions.c
 *
 * Independent, zero-dependency C99 verifier for characteristic-2 and odd-prime
 * MR grid code constructions in Paper 001b, using direct full parity-check
 * matrix H_E Gaussian elimination plus explicit negative and positive controls:
 *
 *   (a) t(7) >= 28 witness: T_{3x28}(1,1,1) / GF(128) [0x89]
 *       - Loaded from data/v2_witnesses.json with strict < 128 range checks
 *       - All 20,790 canonical simple cycles verified via full-H_E GE (0 fails)
 *       - Prefix n=24 verified (12,972 cycles, 0 fails) -> settles T_{3x24}=128*
 *       - Single-entry perturbation negative control (7 GE fails)
 *
 *   (b) Cycle-Bisection Tensor h=1 constructions beating BDG n^{m-1}:
 *       - U_4 = [0,1,2,3] (k=2): 13/13 row-cycles bisected;
 *         T_{4x16}(1,1,1)/GF(256) [0x11d]: all 145,200 cycles full-H_E GE (0 fails)
 *       - U_6 = [0,1,2,3,4,5] (k=3): 212/212 row-cycles bisected;
 *         T_{6x4}(1,1,1)/GF(64) [0x43]: all 1,650 canonical cycles full-H_E GE (0 fails);
 *         T_{6x8}(1,1,1)/GF(512) [0x211]: all 1,776,180 cycles XOR (0 fails) +
 *         stratified 12,000-cycle full-H_E GE over GF(512) (0 fails)
 *       - U_8 = [0,1,2,3,4,5,8,9] (k=4): 8,046/8,046 row-cycles bisected (proving
 *         q = N^4 works for ALL N = 2^r simultaneously);
 *         T_{8x4}(1,1,1)/GF(256) [0x11d]: all 6,552 canonical cycles full-H_E GE (0 fails)
 *       - Negative controls on bisection (U_8_bad) and matrix perturbation
 *
 *   (c) Norm-One T_{3x17}(1,1,2) / GF(256) [0x11d] exhaustive 256^4 completeness:
 *       - Lossless 2-stage slope-filtered scan over all 256^4 = 4,294,967,296
 *         candidate 18th columns -> 0 valid extensions
 *       - Positive sanity control: 16-column prefix finds valid 17th column
 *         (and 4-column GF(16) prefix recovers 5th column)
 *
 *   (d) Odd-characteristic witnesses via full-H_E GE over prime fields F_p:
 *       - T_{4x6}(1,1,1) / F_257 rank-1 witness (R=(0,4,8,9), X=(0,1,3,10,24,73)):
 *         all 1,650 canonical simple cycles via full-H_E GE over F_257 (0 fails)
 *         + perturbation negative control
 *       - T_{3x5}(1,1,2) / F_29 witness (row0=B, row1=-C mod 29, row2=0, A=B+C):
 *         all 90 1-cycles + 490 2-cores = 580 total via full-H_E GE over F_29 (0 fails)
 *         + sign-flip negative control (16 fails) & single-entry perturbation
 *
 *   (e) Non-Moore M-companion T_{3x6}(1,1,2) / GF(32) [0x25]:
 *       - All 165 1-cycles + 1,245 2-cores = 1,410 total via full-H_E GE (0 fails)
 *         + perturbation negative control (11 fails), certifying T_{3x6}(1,1,2) = 32*
 *
 * Compile & run:
 *   cc -O3 -Wall -Wextra -Werror verify_v2_breakthroughs.c -o verify_v2_breakthroughs
 *   ./verify_v2_breakthroughs <path-to-verifiers/mr_grid>
 */

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

/* ============================================================================
 * Minimal JSON Helpers (for loading data/v2_witnesses.json with range checks)
 * ============================================================================ */

static char *read_entire_file(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) {
        fprintf(stderr, "FATAL: cannot open %s\n", path);
        exit(1);
    }
    if (fseek(f, 0, SEEK_END) != 0) {
        fprintf(stderr, "FATAL: fseek failed on %s\n", path);
        exit(1);
    }
    long sz = ftell(f);
    if (sz < 0) {
        fprintf(stderr, "FATAL: ftell failed on %s\n", path);
        exit(1);
    }
    rewind(f);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) {
        fprintf(stderr, "FATAL: malloc failed\n");
        exit(1);
    }
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) {
        fprintf(stderr, "FATAL: fread failed on %s\n", path);
        exit(1);
    }
    buf[sz] = '\0';
    fclose(f);
    return buf;
}

static const char *find_key(const char *start, const char *key) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = strstr(start, pat);
    if (!p) {
        fprintf(stderr, "FATAL: missing JSON key %s\n", pat);
        exit(1);
    }
    p += strlen(pat);
    while (*p && (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n' || *p == ':')) p++;
    return p;
}

static const char *parse_int_array(const char *p, int *out, int expected_len, int max_val_excl) {
    while (*p && *p != '[') p++;
    if (*p != '[') {
        fprintf(stderr, "FATAL: expected '[' in JSON array\n");
        exit(1);
    }
    p++;
    for (int i = 0; i < expected_len; i++) {
        while (*p && !isdigit((unsigned char)*p) && *p != '-') p++;
        if (!*p) {
            fprintf(stderr, "FATAL: unexpected EOF in JSON array at index %d\n", i);
            exit(1);
        }
        char *end = NULL;
        long v = strtol(p, &end, 10);
        if (v < 0 || v >= max_val_excl) {
            fprintf(stderr, "FATAL: JSON value %ld out of field range [0, %d)\n", v, max_val_excl);
            exit(1);
        }
        out[i] = (int)v;
        p = end;
    }
    while (*p && *p != ']') p++;
    if (*p == ']') p++;
    return p;
}

/* ============================================================================
 * Characteristic-2 Finite Field GF(2^d), d <= 9 (q <= 512)
 * ============================================================================ */

typedef struct {
    int d;
    int q;
    uint16_t poly;
    uint16_t inv[512];
    uint8_t mul_small[256][256];
    uint16_t slope[256][256]; /* populated only for q <= 256 */
} GF2;

static inline uint16_t gf2_mul_raw(int d, uint16_t poly, uint16_t a, uint16_t b) {
    uint16_t p = 0;
    uint16_t hi = (uint16_t)(1u << d);
    for (int i = 0; i < d; i++) {
        if (b & 1u) p ^= a;
        a = (uint16_t)(a << 1);
        if (a & hi) a ^= poly;
        b >>= 1;
    }
    return p;
}

static inline uint16_t gf2_mul(const GF2 *F, uint16_t a, uint16_t b) {
    if (F->q <= 256) return F->mul_small[a][b];
    return gf2_mul_raw(F->d, F->poly, a, b);
}

static uint16_t gf2_pow(const GF2 *F, uint16_t a, int e) {
    uint16_t r = 1;
    while (e > 0) {
        if (e & 1) r = gf2_mul(F, r, a);
        a = gf2_mul(F, a, a);
        e >>= 1;
    }
    return r;
}

static void gf2_init(GF2 *F, int d, uint16_t poly) {
    memset(F, 0, sizeof(*F));
    F->d = d;
    F->q = 1 << d;
    F->poly = poly;
    if (F->q <= 256) {
        for (int a = 0; a < F->q; a++)
            for (int b = 0; b < F->q; b++)
                F->mul_small[a][b] = (uint8_t)gf2_mul_raw(d, poly, (uint16_t)a, (uint16_t)b);
    }
    F->inv[0] = 0;
    for (int a = 1; a < F->q; a++) {
        for (int b = 1; b < F->q; b++) {
            if (gf2_mul(F, (uint16_t)a, (uint16_t)b) == 1) {
                F->inv[a] = (uint16_t)b;
                break;
            }
        }
        if (F->inv[a] == 0) {
            fprintf(stderr, "FATAL: poly 0x%x not irreducible for d=%d\n", poly, d);
            exit(1);
        }
    }
    if (F->q <= 256) {
        /* slope(x, y): 0..q-1 for y/x when x != 0; q for x==0, y!=0; q+1 for (0,0) */
        for (int x = 0; x < F->q; x++) {
            for (int y = 0; y < F->q; y++) {
                if (x == 0 && y == 0) F->slope[x][y] = (uint16_t)(F->q + 1);
                else if (x == 0) F->slope[x][y] = (uint16_t)F->q;
                else F->slope[x][y] = F->mul_small[y][F->inv[x]];
            }
        }
    }
}

/* Direct Gaussian elimination rank of nrows x ncols matrix over GF(2^d) */
static int gf2_rank(const GF2 *F, uint16_t mat[20][16], int nrows, int ncols) {
    int rk = 0;
    for (int col = 0; col < ncols && rk < nrows; col++) {
        int piv = -1;
        for (int r = rk; r < nrows; r++) {
            if (mat[r][col] != 0) { piv = r; break; }
        }
        if (piv < 0) continue;
        if (piv != rk) {
            for (int c = col; c < ncols; c++) {
                uint16_t t = mat[rk][c]; mat[rk][c] = mat[piv][c]; mat[piv][c] = t;
            }
        }
        uint16_t pv = mat[rk][col];
        if (pv != 1) {
            uint16_t ip = F->inv[pv];
            for (int c = col; c < ncols; c++)
                if (mat[rk][c]) mat[rk][c] = gf2_mul(F, mat[rk][c], ip);
        }
        for (int r = rk + 1; r < nrows; r++) {
            uint16_t f = mat[r][col];
            if (!f) continue;
            if (f == 1) {
                for (int c = col; c < ncols; c++) mat[r][c] ^= mat[rk][c];
            } else {
                for (int c = col; c < ncols; c++)
                    if (mat[rk][c]) mat[r][c] ^= gf2_mul(F, f, mat[rk][c]);
            }
        }
        rk++;
    }
    return rk;
}

/* ============================================================================
 * Odd-Prime Field F_p (p <= 512)
 * ============================================================================ */

typedef struct {
    int p;
    uint16_t inv[512];
} Fp;

static void fp_init(Fp *P, int p) {
    memset(P, 0, sizeof(*P));
    P->p = p;
    P->inv[0] = 0;
    for (int a = 1; a < p; a++) {
        for (int b = 1; b < p; b++) {
            if ((a * b) % p == 1) { P->inv[a] = (uint16_t)b; break; }
        }
        if (P->inv[a] == 0) {
            fprintf(stderr, "FATAL: %d is not prime\n", p);
            exit(1);
        }
    }
}

static int fp_rank(const Fp *P, int mat[16][12], int nrows, int ncols) {
    int p = P->p;
    int rk = 0;
    for (int col = 0; col < ncols && rk < nrows; col++) {
        int piv = -1;
        for (int r = rk; r < nrows; r++) {
            int v = mat[r][col] % p;
            if (v < 0) v += p;
            mat[r][col] = v;
            if (v != 0) { piv = r; break; }
        }
        if (piv < 0) continue;
        if (piv != rk) {
            for (int c = col; c < ncols; c++) {
                int t = mat[rk][c]; mat[rk][c] = mat[piv][c]; mat[piv][c] = t;
            }
        }
        int ip = P->inv[mat[rk][col]];
        for (int c = col; c < ncols; c++) mat[rk][c] = (mat[rk][c] * ip) % p;
        for (int r = rk + 1; r < nrows; r++) {
            int f = mat[r][col] % p;
            if (f < 0) f += p;
            if (!f) continue;
            for (int c = col; c < ncols; c++) {
                int v = (mat[r][c] - f * mat[rk][c]) % p;
                if (v < 0) v += p;
                mat[r][c] = v;
            }
        }
        rk++;
    }
    return rk;
}

/* ============================================================================
 * General h=1 Simple-Cycle Full-H_E GE Verifier (char 2, m <= 8, n <= 32)
 * ============================================================================ */

#define MAX_M 8
#define MAX_N 32

static int check_cycle_he_ge_gf2(const GF2 *F, const uint16_t M[MAX_M][MAX_N],
                                 int L, const int *rv, const int *cv) {
    int ne = 2 * L;
    int nrows = 2 * L + 1;
    uint16_t mat[20][16];
    memset(mat, 0, sizeof(mat));
    for (int t = 0; t < L; t++) {
        int e0 = 2 * t;
        int e1 = 2 * t + 1;
        int r0 = t;
        int r1 = (t + 1) % L;
        mat[r0][e0] = 1;
        mat[r1][e1] = 1;
        mat[L + t][e0] = 1;
        mat[L + t][e1] = 1;
        mat[2 * L][e0] = M[rv[r0]][cv[t]];
        mat[2 * L][e1] = M[rv[r1]][cv[t]];
    }
    return gf2_rank(F, mat, nrows, ne) == ne;
}

typedef struct {
    const GF2 *F;
    const uint16_t (*M)[MAX_N];
    int m, n;
    int L;
    int rv[MAX_M];
    int cv[MAX_M];
    int used_r[MAX_M];
    int used_c[MAX_N];
    uint64_t total_cycles;
    uint64_t four_cycles;
    uint64_t xor_fails;
    uint64_t ge_checked;
    uint64_t ge_fails;
    int ge_stride; /* 1 = all cycles; >1 = deterministic stratified sample */
} CycleCtxGF2;

static void enum_cols_gf2(CycleCtxGF2 *ctx, int step) {
    if (step == ctx->L) {
        ctx->total_cycles++;
        uint16_t acc = 0;
        for (int t = 0; t < ctx->L; t++) {
            int r0 = ctx->rv[t];
            int r1 = ctx->rv[(t + 1) % ctx->L];
            int c = ctx->cv[t];
            acc ^= ctx->M[r0][c] ^ ctx->M[r1][c];
        }
        if (acc == 0) ctx->xor_fails++;
        if (ctx->ge_stride == 1 || (ctx->total_cycles % (uint64_t)ctx->ge_stride) == 0) {
            ctx->ge_checked++;
            if (!check_cycle_he_ge_gf2(ctx->F, ctx->M, ctx->L, ctx->rv, ctx->cv)) {
                ctx->ge_fails++;
            }
        }
        return;
    }
    if (step < 0 || step >= MAX_M) return;
    for (int c = 0; c < ctx->n; c++) {
        if (ctx->used_c[c]) continue;
        ctx->used_c[c] = 1;
        ctx->cv[step] = c;
        enum_cols_gf2(ctx, step + 1);
        ctx->used_c[c] = 0;
    }
}

static void enum_rows_gf2(CycleCtxGF2 *ctx, int step) {
    if (step == ctx->L) {
        if (ctx->L > 2 && ctx->rv[1] > ctx->rv[ctx->L - 1]) return;
        if (ctx->L == 2) {
            for (int c0 = 0; c0 < ctx->n; c0++) {
                ctx->cv[0] = c0;
                for (int c1 = c0 + 1; c1 < ctx->n; c1++) {
                    ctx->cv[1] = c1;
                    ctx->total_cycles++;
                    ctx->four_cycles++;
                    uint16_t acc = ctx->M[ctx->rv[0]][c0] ^ ctx->M[ctx->rv[1]][c0] ^
                                   ctx->M[ctx->rv[1]][c1] ^ ctx->M[ctx->rv[0]][c1];
                    if (acc == 0) ctx->xor_fails++;
                    if (ctx->ge_stride == 1 || (ctx->total_cycles % (uint64_t)ctx->ge_stride) == 0) {
                        ctx->ge_checked++;
                        if (!check_cycle_he_ge_gf2(ctx->F, ctx->M, 2, ctx->rv, ctx->cv)) {
                            ctx->ge_fails++;
                        }
                    }
                }
            }
            return;
        }
        enum_cols_gf2(ctx, 0);
        return;
    }
    int start = (step == 0) ? 0 : ctx->rv[0] + 1;
    for (int r = start; r < ctx->m; r++) {
        if (ctx->used_r[r]) continue;
        ctx->used_r[r] = 1;
        ctx->rv[step] = r;
        enum_rows_gf2(ctx, step + 1);
        ctx->used_r[r] = 0;
    }
}

static void run_h1_gf2(const GF2 *F, int m, int n, const uint16_t M[MAX_M][MAX_N],
                       int ge_stride, CycleCtxGF2 *out) {
    memset(out, 0, sizeof(*out));
    out->F = F;
    out->M = M;
    out->m = m;
    out->n = n;
    out->ge_stride = ge_stride;
    int maxL = (m < n) ? m : n;
    for (int L = 2; L <= maxL; L++) {
        out->L = L;
        memset(out->used_r, 0, sizeof(out->used_r));
        memset(out->used_c, 0, sizeof(out->used_c));
        enum_rows_gf2(out, 0);
    }
}

/* ============================================================================
 * Exhaustive Row-Cycle Bisection Verifier (proves q = N^k for ALL N = 2^r)
 * ============================================================================ */

typedef struct {
    int m, k;
    const uint8_t *U;
    int L;
    int rv[MAX_M];
    int used_r[MAX_M];
    uint64_t total_row_cycles;
    uint64_t unbisected_cycles;
} BisectCtx;

static void enum_bisect_rows(BisectCtx *ctx, int step) {
    if (step == ctx->L) {
        if (ctx->L > 2 && ctx->rv[1] > ctx->rv[ctx->L - 1]) return;
        ctx->total_row_cycles++;
        uint8_t diffs[MAX_M];
        for (int t = 0; t < ctx->L; t++) {
            diffs[t] = (uint8_t)(ctx->U[ctx->rv[t]] ^ ctx->U[ctx->rv[(t + 1) % ctx->L]]);
        }
        int bisected = 0;
        int nphi = (1 << ctx->k) - 1;
        for (int phi = 1; phi <= nphi; phi++) {
            int wt = 0;
            for (int t = 0; t < ctx->L; t++) {
                uint8_t x = (uint8_t)(phi & diffs[t]);
                int par = 0;
                while (x) { par ^= (x & 1); x >>= 1; }
                wt += par;
            }
            if (wt == 2) { bisected = 1; break; }
        }
        if (!bisected) ctx->unbisected_cycles++;
        return;
    }
    if (step < 0 || step >= MAX_M) return;
    int start = (step == 0) ? 0 : ctx->rv[0] + 1;
    for (int r = start; r < ctx->m; r++) {
        if (ctx->used_r[r]) continue;
        ctx->used_r[r] = 1;
        ctx->rv[step] = r;
        enum_bisect_rows(ctx, step + 1);
        ctx->used_r[r] = 0;
    }
}

static void check_row_cycle_bisection(int m, int k, const uint8_t *U,
                                      uint64_t *total_out, uint64_t *unbisected_out) {
    BisectCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.m = m;
    ctx.k = k;
    ctx.U = U;
    for (int L = 2; L <= m; L++) {
        ctx.L = L;
        memset(ctx.used_r, 0, sizeof(ctx.used_r));
        enum_bisect_rows(&ctx, 0);
    }
    *total_out = ctx.total_row_cycles;
    *unbisected_out = ctx.unbisected_cycles;
}

static void build_tensor_matrix(int m, int k, const uint8_t *U, int r, int n,
                                uint16_t M[MAX_M][MAX_N]) {
    memset(M, 0, sizeof(uint16_t) * MAX_M * MAX_N);
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < n; j++) {
            uint16_t val = 0;
            for (int s = 0; s < k; s++) {
                if ((U[i] >> s) & 1u) {
                    val ^= (uint16_t)((uint16_t)j << (s * r));
                }
            }
            M[i][j] = val;
        }
    }
}

/* ============================================================================
 * Part (c): Norm-One T_{3x17}(1,1,2)/GF(256) Exhaustive 256^4 Extension Proof
 * ============================================================================ */

static void build_norm_one(const GF2 *F, int s, uint8_t *a1, uint8_t *a2,
                           uint8_t *b1, uint8_t *b2, int *n_out) {
    uint8_t omega = 0;
    for (int a = 2; a < F->q; a++) {
        if (gf2_pow(F, (uint16_t)a, 3) == 1) { omega = (uint8_t)a; break; }
    }
    uint8_t omega2 = F->mul_small[omega][omega];
    int nu = 0;
    for (int x = 1; x < F->q; x++) {
        if (gf2_pow(F, (uint16_t)x, s + 1) == 1) {
            uint8_t xi = (uint8_t)F->inv[x];
            a1[nu] = (uint8_t)x;
            a2[nu] = xi;
            b1[nu] = F->mul_small[omega][x];
            b2[nu] = F->mul_small[omega2][xi];
            nu++;
        }
    }
    *n_out = nu;
}

static int is_valid_h2_fast(const GF2 *F, int n,
                            const uint8_t *a1, const uint8_t *a2,
                            const uint8_t *b1, const uint8_t *b2) {
    uint8_t r1[3][24], r2[3][24];
    for (int j = 0; j < n; j++) {
        r1[0][j] = a1[j]; r2[0][j] = a2[j];
        r1[1][j] = b1[j]; r2[1][j] = b2[j];
        r1[2][j] = (uint8_t)(a1[j] ^ b1[j]);
        r2[2][j] = (uint8_t)(a2[j] ^ b2[j]);
    }
    int q = F->q;
    int zero_sl = q + 1;
    uint8_t owner[260];
    memset(owner, 0, (size_t)(q + 2));
    uint16_t pair_sl[3][24][24];

    for (int p = 0; p < 3; p++) {
        uint8_t bit = (uint8_t)(1u << p);
        for (int i = 0; i < n; i++) {
            uint8_t seen[260];
            memset(seen, 0, (size_t)(q + 2));
            for (int j = 0; j < n; j++) {
                if (j == i) continue;
                uint16_t sl = F->slope[r1[p][i] ^ r1[p][j]][r2[p][i] ^ r2[p][j]];
                if (sl == zero_sl) return 0;
                if (seen[sl]) return 0;
                seen[sl] = 1;
                if (owner[sl] & ~bit) return 0;
                owner[sl] |= bit;
                pair_sl[p][i][j] = sl;
            }
        }
    }
    for (int i = 0; i < n; i++) {
        uint8_t x0 = r1[0][i], y0 = r2[0][i];
        for (int j = 0; j < n; j++) {
            if (j == i) continue;
            uint8_t x01 = (uint8_t)(x0 ^ r1[1][j]);
            uint8_t y01 = (uint8_t)(y0 ^ r2[1][j]);
            for (int k = 0; k < n; k++) {
                if (k == i || k == j) continue;
                uint16_t sl6 = F->slope[x01 ^ r1[2][k]][y01 ^ r2[2][k]];
                if (sl6 == zero_sl) return 0;
                for (int m = 0; m < n; m++) {
                    if (m == i || m == j || m == k) continue;
                    if (pair_sl[0][i][m] == sl6 || pair_sl[1][j][m] == sl6 || pair_sl[2][k][m] == sl6)
                        return 0;
                }
            }
        }
    }
    return 1;
}

typedef struct {
    int cand0;
    int cand1;
    uint64_t pairs_tested;
    int extensions_found;
    uint8_t first_col[4];
} ExtReport;

static ExtReport exhaustive_1col_ext(const GF2 *F, int n_base,
                                     const uint8_t *a1, const uint8_t *a2,
                                     const uint8_t *b1, const uint8_t *b2,
                                     int stop_on_first) {
    ExtReport rep;
    memset(&rep, 0, sizeof(rep));
    int q = F->q;
    int zero_sl = q + 1;
    uint8_t r1[3][24], r2[3][24];
    for (int j = 0; j < n_base; j++) {
        r1[0][j] = a1[j]; r2[0][j] = a2[j];
        r1[1][j] = b1[j]; r2[1][j] = b2[j];
        r1[2][j] = (uint8_t)(a1[j] ^ b1[j]);
        r2[2][j] = (uint8_t)(a2[j] ^ b2[j]);
    }
    uint8_t used_sl[3][260];
    uint8_t vsl[3][24][260];
    memset(used_sl, 0, sizeof(used_sl));
    memset(vsl, 0, sizeof(vsl));
    for (int p = 0; p < 3; p++) {
        for (int i = 0; i < n_base; i++) {
            for (int j = 0; j < n_base; j++) {
                if (i == j) continue;
                uint16_t sl = F->slope[r1[p][i] ^ r1[p][j]][r2[p][i] ^ r2[p][j]];
                used_sl[p][sl] = 1;
                vsl[p][i][sl] = 1;
            }
        }
    }

    uint16_t *cand0 = (uint16_t *)malloc((size_t)(q * q) * sizeof(uint16_t));
    uint16_t *cand1 = (uint16_t *)malloc((size_t)(q * q) * sizeof(uint16_t));
    int nc0 = 0, nc1 = 0;

    for (int x = 0; x < q; x++) {
        for (int y = 0; y < q; y++) {
            int ok0 = 1, ok1 = 1;
            uint8_t seen[260];
            memset(seen, 0, (size_t)(q + 2));
            for (int j = 0; j < n_base; j++) {
                uint16_t sl = F->slope[x ^ r1[0][j]][y ^ r2[0][j]];
                if (sl == zero_sl || seen[sl] || vsl[0][j][sl] || used_sl[1][sl] || used_sl[2][sl]) {
                    ok0 = 0; break;
                }
                seen[sl] = 1;
            }
            if (ok0) cand0[nc0++] = (uint16_t)((x << 8) | y);

            memset(seen, 0, (size_t)(q + 2));
            for (int j = 0; j < n_base; j++) {
                uint16_t sl = F->slope[x ^ r1[1][j]][y ^ r2[1][j]];
                if (sl == zero_sl || seen[sl] || vsl[1][j][sl] || used_sl[0][sl] || used_sl[2][sl]) {
                    ok1 = 0; break;
                }
                seen[sl] = 1;
            }
            if (ok1) cand1[nc1++] = (uint16_t)((x << 8) | y);
        }
    }

    rep.cand0 = nc0;
    rep.cand1 = nc1;
    uint8_t ta1[24], ta2[24], tb1[24], tb2[24];
    memcpy(ta1, a1, (size_t)n_base); memcpy(ta2, a2, (size_t)n_base);
    memcpy(tb1, b1, (size_t)n_base); memcpy(tb2, b2, (size_t)n_base);

    for (int i0 = 0; i0 < nc0; i0++) {
        if (stop_on_first && rep.extensions_found > 0) break;
        uint8_t x0 = (uint8_t)(cand0[i0] >> 8), y0 = (uint8_t)(cand0[i0] & 0xff);
        uint8_t sl0[260];
        memset(sl0, 0, (size_t)(q + 2));
        for (int j = 0; j < n_base; j++) sl0[F->slope[x0 ^ r1[0][j]][y0 ^ r2[0][j]]] = 1;

        for (int i1 = 0; i1 < nc1; i1++) {
            rep.pairs_tested++;
            uint8_t x1 = (uint8_t)(cand1[i1] >> 8), y1 = (uint8_t)(cand1[i1] & 0xff);
            uint8_t x2 = (uint8_t)(x0 ^ x1), y2 = (uint8_t)(y0 ^ y1);
            int ok = 1;
            uint8_t sl1[260], sl2[260];
            memset(sl1, 0, (size_t)(q + 2));
            memset(sl2, 0, (size_t)(q + 2));
            for (int j = 0; j < n_base; j++) {
                uint16_t s1 = F->slope[x1 ^ r1[1][j]][y1 ^ r2[1][j]];
                if (sl0[s1]) { ok = 0; break; }
                sl1[s1] = 1;
            }
            if (!ok) continue;
            for (int j = 0; j < n_base; j++) {
                uint16_t s2 = F->slope[x2 ^ r1[2][j]][y2 ^ r2[2][j]];
                if (s2 == zero_sl || sl2[s2] || vsl[2][j][s2] ||
                    used_sl[0][s2] || used_sl[1][s2] || sl0[s2] || sl1[s2]) {
                    ok = 0; break;
                }
                sl2[s2] = 1;
            }
            if (!ok) continue;
            ta1[n_base] = x0; ta2[n_base] = y0;
            tb1[n_base] = x1; tb2[n_base] = y1;
            if (is_valid_h2_fast(F, n_base + 1, ta1, ta2, tb1, tb2)) {
                if (rep.extensions_found == 0) {
                    rep.first_col[0] = x0; rep.first_col[1] = y0;
                    rep.first_col[2] = x1; rep.first_col[3] = y1;
                }
                rep.extensions_found++;
                if (stop_on_first) break;
            }
        }
    }
    free(cand0);
    free(cand1);
    return rep;
}

/* ============================================================================
 * Part (d) & (e): Direct Full-H_E GE for h=1/h=2 over F_p and h=2 over GF(2^d)
 * ============================================================================ */

static int check_cycle_he_ge_fp(const Fp *P, const int M[4][8],
                                int L, const int *rv, const int *cv) {
    int ne = 2 * L;
    int nrows = 2 * L + 1;
    int mat[16][12];
    memset(mat, 0, sizeof(mat));
    for (int t = 0; t < L; t++) {
        int e0 = 2 * t;
        int e1 = 2 * t + 1;
        int r0 = t;
        int r1 = (t + 1) % L;
        mat[r0][e0] = 1;
        mat[r1][e1] = 1;
        mat[L + t][e0] = 1;
        mat[L + t][e1] = 1;
        mat[2 * L][e0] = M[rv[r0]][cv[t]];
        mat[2 * L][e1] = M[rv[r1]][cv[t]];
    }
    return fp_rank(P, mat, nrows, ne) == ne;
}

typedef struct {
    const Fp *P;
    const int (*M)[8];
    int m, n, L;
    int rv[4], cv[4], used_r[4], used_c[8];
    int total_cycles;
    int ge_fails;
} CycleCtxFp;

static void enum_cols_fp(CycleCtxFp *ctx, int step) {
    if (step == ctx->L) {
        ctx->total_cycles++;
        if (!check_cycle_he_ge_fp(ctx->P, ctx->M, ctx->L, ctx->rv, ctx->cv)) ctx->ge_fails++;
        return;
    }
    if (step < 0 || step >= 4) return;
    for (int c = 0; c < ctx->n; c++) {
        if (ctx->used_c[c]) continue;
        ctx->used_c[c] = 1;
        ctx->cv[step] = c;
        enum_cols_fp(ctx, step + 1);
        ctx->used_c[c] = 0;
    }
}

static void enum_rows_fp(CycleCtxFp *ctx, int step) {
    if (step == ctx->L) {
        if (ctx->L > 2 && ctx->rv[1] > ctx->rv[ctx->L - 1]) return;
        if (ctx->L == 2) {
            for (int c0 = 0; c0 < ctx->n; c0++) {
                ctx->cv[0] = c0;
                for (int c1 = c0 + 1; c1 < ctx->n; c1++) {
                    ctx->cv[1] = c1;
                    ctx->total_cycles++;
                    if (!check_cycle_he_ge_fp(ctx->P, ctx->M, 2, ctx->rv, ctx->cv)) ctx->ge_fails++;
                }
            }
            return;
        }
        enum_cols_fp(ctx, 0);
        return;
    }
    if (step < 0 || step >= 4) return;
    int start = (step == 0) ? 0 : ctx->rv[0] + 1;
    for (int r = start; r < ctx->m; r++) {
        if (ctx->used_r[r]) continue;
        ctx->used_r[r] = 1;
        ctx->rv[step] = r;
        enum_rows_fp(ctx, step + 1);
        ctx->used_r[r] = 0;
    }
}

static void run_h1_fp(const Fp *P, int m, int n, const int M[4][8], int *cyc_out, int *fail_out) {
    CycleCtxFp ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.P = P; ctx.M = M; ctx.m = m; ctx.n = n;
    int maxL = (m < n) ? m : n;
    for (int L = 2; L <= maxL; L++) {
        ctx.L = L;
        memset(ctx.used_r, 0, sizeof(ctx.used_r));
        memset(ctx.used_c, 0, sizeof(ctx.used_c));
        enum_rows_fp(&ctx, 0);
    }
    *cyc_out = ctx.total_cycles;
    *fail_out = ctx.ge_fails;
}

static int check_h2_core_fp(const Fp *P, const int L0[3][8], const int L1[3][8],
                            const int *er, const int *ec, int ne) {
    int mat[16][12];
    memset(mat, 0, sizeof(mat));
    int cols[8], nc = 0;
    for (int e = 0; e < ne; e++) {
        int seen = 0;
        for (int k = 0; k < nc; k++) if (cols[k] == ec[e]) { seen = 1; break; }
        if (!seen) cols[nc++] = ec[e];
    }
    int nr = 0;
    for (int r = 0; r < 3; r++) {
        for (int e = 0; e < ne; e++) mat[nr][e] = (er[e] == r) ? 1 : 0;
        nr++;
    }
    for (int k = 0; k < nc; k++) {
        for (int e = 0; e < ne; e++) mat[nr][e] = (ec[e] == cols[k]) ? 1 : 0;
        nr++;
    }
    for (int e = 0; e < ne; e++) mat[nr][e] = L0[er[e]][ec[e]];
    nr++;
    for (int e = 0; e < ne; e++) mat[nr][e] = L1[er[e]][ec[e]];
    nr++;
    return fp_rank(P, mat, nr, ne) == ne;
}

static void verify_h2_3xn_fp(const Fp *P, int n, const int L0[3][8], const int L1[3][8],
                             int *c1_out, int *f1_out, int *c2_out, int *f2_out) {
    const int rp[3][2] = {{0, 1}, {0, 2}, {1, 2}};
    int c1 = 0, f1 = 0, c2 = 0, f2 = 0;
    for (int p = 0; p < 3; p++)
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                int er[4] = {rp[p][0], rp[p][1], rp[p][0], rp[p][1]};
                int ec[4] = {i, i, j, j};
                c1++; if (!check_h2_core_fp(P, L0, L1, er, ec, 4)) f1++;
            }
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) if (j != i)
            for (int k = 0; k < n; k++) if (k != i && k != j) {
                int er[6] = {0, 1, 0, 2, 1, 2};
                int ec[6] = {i, i, j, j, k, k};
                c1++; if (!check_h2_core_fp(P, L0, L1, er, ec, 6)) f1++;
            }
    for (int p = 0; p < 3; p++)
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                for (int k = j + 1; k < n; k++) {
                    int er[6] = {rp[p][0], rp[p][1], rp[p][0], rp[p][1], rp[p][0], rp[p][1]};
                    int ec[6] = {i, i, j, j, k, k};
                    c2++; if (!check_h2_core_fp(P, L0, L1, er, ec, 6)) f2++;
                }
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) {
            int er[6] = {0, 1, 2, 0, 1, 2};
            int ec[6] = {i, i, i, j, j, j};
            c2++; if (!check_h2_core_fp(P, L0, L1, er, ec, 6)) f2++;
        }
    for (int j0 = 0; j0 < n; j0++)
        for (int p1 = 0; p1 < 3; p1++)
            for (int p2 = p1 + 1; p2 < 3; p2++)
                for (int j1 = 0; j1 < n; j1++) if (j1 != j0)
                    for (int j2 = 0; j2 < n; j2++) if (j2 != j0 && j2 != j1) {
                        int er[7] = {0, 1, 2, rp[p1][0], rp[p1][1], rp[p2][0], rp[p2][1]};
                        int ec[7] = {j0, j0, j0, j1, j1, j2, j2};
                        c2++; if (!check_h2_core_fp(P, L0, L1, er, ec, 7)) f2++;
                    }
    for (int p1 = 0; p1 < 3; p1++)
        for (int p2 = p1 + 1; p2 < 3; p2++)
            for (int i0 = 0; i0 < n; i0++)
                for (int i1 = i0 + 1; i1 < n; i1++)
                    for (int j0 = 0; j0 < n; j0++) if (j0 != i0 && j0 != i1)
                        for (int j1 = j0 + 1; j1 < n; j1++) if (j1 != i0 && j1 != i1) {
                            int er[8] = {rp[p1][0], rp[p1][1], rp[p1][0], rp[p1][1],
                                         rp[p2][0], rp[p2][1], rp[p2][0], rp[p2][1]};
                            int ec[8] = {i0, i0, i1, i1, j0, j0, j1, j1};
                            c2++; if (!check_h2_core_fp(P, L0, L1, er, ec, 8)) f2++;
                        }
    for (int p0 = 0; p0 < 3; p0++) {
        int p1 = (p0 + 1) % 3, p2 = (p0 + 2) % 3;
        for (int i0 = 0; i0 < n; i0++)
            for (int i1 = i0 + 1; i1 < n; i1++)
                for (int b = 0; b < n; b++) if (b != i0 && b != i1)
                    for (int c = 0; c < n; c++) if (c != i0 && c != i1 && c != b) {
                        int er[8] = {rp[p0][0], rp[p0][1], rp[p0][0], rp[p0][1],
                                     rp[p1][0], rp[p1][1], rp[p2][0], rp[p2][1]};
                        int ec[8] = {i0, i0, i1, i1, b, b, c, c};
                        c2++; if (!check_h2_core_fp(P, L0, L1, er, ec, 8)) f2++;
                    }
    }
    *c1_out = c1; *f1_out = f1; *c2_out = c2; *f2_out = f2;
}

static int check_h2_core_gf2(const GF2 *F, const uint16_t L0[3][8], const uint16_t L1[3][8],
                             const int *er, const int *ec, int ne) {
    uint16_t mat[20][16];
    memset(mat, 0, sizeof(mat));
    int cols[8], nc = 0;
    for (int e = 0; e < ne; e++) {
        int seen = 0;
        for (int k = 0; k < nc; k++) if (cols[k] == ec[e]) { seen = 1; break; }
        if (!seen) cols[nc++] = ec[e];
    }
    int nr = 0;
    for (int r = 0; r < 3; r++) {
        for (int e = 0; e < ne; e++) mat[nr][e] = (er[e] == r) ? 1 : 0;
        nr++;
    }
    for (int k = 0; k < nc; k++) {
        for (int e = 0; e < ne; e++) mat[nr][e] = (ec[e] == cols[k]) ? 1 : 0;
        nr++;
    }
    for (int e = 0; e < ne; e++) mat[nr][e] = L0[er[e]][ec[e]];
    nr++;
    for (int e = 0; e < ne; e++) mat[nr][e] = L1[er[e]][ec[e]];
    nr++;
    return gf2_rank(F, mat, nr, ne) == ne;
}

static void verify_h2_3xn_gf2(const GF2 *F, int n, const uint16_t L0[3][8], const uint16_t L1[3][8],
                              int *c1_out, int *f1_out, int *c2_out, int *f2_out) {
    const int rp[3][2] = {{0, 1}, {0, 2}, {1, 2}};
    int c1 = 0, f1 = 0, c2 = 0, f2 = 0;
    for (int p = 0; p < 3; p++)
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                int er[4] = {rp[p][0], rp[p][1], rp[p][0], rp[p][1]};
                int ec[4] = {i, i, j, j};
                c1++; if (!check_h2_core_gf2(F, L0, L1, er, ec, 4)) f1++;
            }
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) if (j != i)
            for (int k = 0; k < n; k++) if (k != i && k != j) {
                int er[6] = {0, 1, 0, 2, 1, 2};
                int ec[6] = {i, i, j, j, k, k};
                c1++; if (!check_h2_core_gf2(F, L0, L1, er, ec, 6)) f1++;
            }
    for (int p = 0; p < 3; p++)
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                for (int k = j + 1; k < n; k++) {
                    int er[6] = {rp[p][0], rp[p][1], rp[p][0], rp[p][1], rp[p][0], rp[p][1]};
                    int ec[6] = {i, i, j, j, k, k};
                    c2++; if (!check_h2_core_gf2(F, L0, L1, er, ec, 6)) f2++;
                }
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) {
            int er[6] = {0, 1, 2, 0, 1, 2};
            int ec[6] = {i, i, i, j, j, j};
            c2++; if (!check_h2_core_gf2(F, L0, L1, er, ec, 6)) f2++;
        }
    for (int j0 = 0; j0 < n; j0++)
        for (int p1 = 0; p1 < 3; p1++)
            for (int p2 = p1 + 1; p2 < 3; p2++)
                for (int j1 = 0; j1 < n; j1++) if (j1 != j0)
                    for (int j2 = 0; j2 < n; j2++) if (j2 != j0 && j2 != j1) {
                        int er[7] = {0, 1, 2, rp[p1][0], rp[p1][1], rp[p2][0], rp[p2][1]};
                        int ec[7] = {j0, j0, j0, j1, j1, j2, j2};
                        c2++; if (!check_h2_core_gf2(F, L0, L1, er, ec, 7)) f2++;
                    }
    for (int p1 = 0; p1 < 3; p1++)
        for (int p2 = p1 + 1; p2 < 3; p2++)
            for (int i0 = 0; i0 < n; i0++)
                for (int i1 = i0 + 1; i1 < n; i1++)
                    for (int j0 = 0; j0 < n; j0++) if (j0 != i0 && j0 != i1)
                        for (int j1 = j0 + 1; j1 < n; j1++) if (j1 != i0 && j1 != i1) {
                            int er[8] = {rp[p1][0], rp[p1][1], rp[p1][0], rp[p1][1],
                                         rp[p2][0], rp[p2][1], rp[p2][0], rp[p2][1]};
                            int ec[8] = {i0, i0, i1, i1, j0, j0, j1, j1};
                            c2++; if (!check_h2_core_gf2(F, L0, L1, er, ec, 8)) f2++;
                        }
    for (int p0 = 0; p0 < 3; p0++) {
        int p1 = (p0 + 1) % 3, p2 = (p0 + 2) % 3;
        for (int i0 = 0; i0 < n; i0++)
            for (int i1 = i0 + 1; i1 < n; i1++)
                for (int b = 0; b < n; b++) if (b != i0 && b != i1)
                    for (int c = 0; c < n; c++) if (c != i0 && c != i1 && c != b) {
                        int er[8] = {rp[p0][0], rp[p0][1], rp[p0][0], rp[p0][1],
                                     rp[p1][0], rp[p1][1], rp[p2][0], rp[p2][1]};
                        int ec[8] = {i0, i0, i1, i1, b, b, c, c};
                        c2++; if (!check_h2_core_gf2(F, L0, L1, er, ec, 8)) f2++;
                    }
    }
    *c1_out = c1; *f1_out = f1; *c2_out = c2; *f2_out = f2;
}

/* ============================================================================
 * Main Driver
 * ============================================================================ */

int main(int argc, char **argv) {
    double t0 = now_sec();
    const char *b10_dir = (argc >= 2) ? argv[1] : ".";
    char wpath[1024];
    snprintf(wpath, sizeof(wpath), "%s/data/v2_witnesses.json", b10_dir);
    char *json = read_entire_file(wpath);

    /* Initialize finite fields */
    GF2 f16, f32, f64, f128, f256, f512;
    gf2_init(&f16, 4, 0x13);
    gf2_init(&f32, 5, 0x25);
    gf2_init(&f64, 6, 0x43);
    gf2_init(&f128, 7, 0x89);
    gf2_init(&f256, 8, 0x11d);
    gf2_init(&f512, 9, 0x211);

    Fp fp257, fp29;
    fp_init(&fp257, 257);
    fp_init(&fp29, 29);

    /* ------------------------------------------------------------------
     * (a) New t(7) >= 28 witness: T_{3x28}(1,1,1) / GF(128) [0x89]
     * ------------------------------------------------------------------ */
    const char *p_t28 = find_key(json, "T_3x28_h1_GF128");
    const char *p_rows = find_key(p_t28, "rows");
    while (*p_rows && *p_rows != '[') p_rows++;
    p_rows++; /* enter outer array */
    uint16_t M28[MAX_M][MAX_N];
    memset(M28, 0, sizeof(M28));
    for (int r = 0; r < 3; r++) {
        int rowbuf[28];
        p_rows = parse_int_array(p_rows, rowbuf, 28, 128);
        for (int c = 0; c < 28; c++) M28[r][c] = (uint16_t)rowbuf[c];
    }

    CycleCtxGF2 c28, c24, c28_neg;
    run_h1_gf2(&f128, 3, 28, M28, 1, &c28);
    run_h1_gf2(&f128, 3, 24, M28, 1, &c24);

    uint16_t M28_neg[MAX_M][MAX_N];
    memcpy(M28_neg, M28, sizeof(M28));
    M28_neg[1][1] = M28_neg[1][0];
    run_h1_gf2(&f128, 3, 28, M28_neg, 1, &c28_neg);

    if (c28.total_cycles != 20790 || c28.xor_fails != 0 || c28.ge_fails != 0 ||
        c24.total_cycles != 12972 || c24.xor_fails != 0 || c24.ge_fails != 0 ||
        c28_neg.ge_fails == 0 || c28_neg.ge_fails != c28_neg.xor_fails) {
        fprintf(stderr, "FATAL: Part (a) T_{3x28}/GF(128) verification failed!\n");
        return 1;
    }

    /* ------------------------------------------------------------------
     * (b) Cycle-Bisection Tensor h=1 constructions (m=4, 6, 8)
     * ------------------------------------------------------------------ */
    const char *p_cb = find_key(json, "cycle_bisection_tensor_h1");
    int u4_i[4], u6_i[6], u8_i[8];
    parse_int_array(find_key(find_key(p_cb, "U4_k2"), "row_vectors"), u4_i, 4, 4);
    parse_int_array(find_key(find_key(p_cb, "U6_k3"), "row_vectors"), u6_i, 6, 8);
    parse_int_array(find_key(find_key(p_cb, "U8_k4"), "row_vectors"), u8_i, 8, 16);
    uint8_t U4[4], U6[6], U8[8];
    for (int i = 0; i < 4; i++) U4[i] = (uint8_t)u4_i[i];
    for (int i = 0; i < 6; i++) U6[i] = (uint8_t)u6_i[i];
    for (int i = 0; i < 8; i++) U8[i] = (uint8_t)u8_i[i];

    uint64_t rc4, ub4, rc6, ub6, rc8, ub8, rc8_bad, ub8_bad;
    check_row_cycle_bisection(4, 2, U4, &rc4, &ub4);
    check_row_cycle_bisection(6, 3, U6, &rc6, &ub6);
    check_row_cycle_bisection(8, 4, U8, &rc8, &ub8);
    /* Negative control: U_8_bad = [0..7] spans only 3-space inside F_2^4 -> fails bisection! */
    const uint8_t U8_bad[8] = {0, 1, 2, 3, 4, 5, 6, 7};
    check_row_cycle_bisection(8, 4, U8_bad, &rc8_bad, &ub8_bad);

    uint16_t M4x16[MAX_M][MAX_N], M6x4[MAX_M][MAX_N], M6x8[MAX_M][MAX_N], M8x4[MAX_M][MAX_N];
    build_tensor_matrix(4, 2, U4, 4, 16, M4x16);
    build_tensor_matrix(6, 3, U6, 2, 4, M6x4);
    build_tensor_matrix(6, 3, U6, 3, 8, M6x8);
    build_tensor_matrix(8, 4, U8, 2, 4, M8x4);

    CycleCtxGF2 c4x16, c4x16_neg, c6x4, c6x8, c8x4, c8x4_neg;
    run_h1_gf2(&f256, 4, 16, M4x16, 1, &c4x16);
    uint16_t M4x16_neg[MAX_M][MAX_N];
    memcpy(M4x16_neg, M4x16, sizeof(M4x16));
    M4x16_neg[1][1] = 0;
    run_h1_gf2(&f256, 4, 16, M4x16_neg, 1, &c4x16_neg);

    run_h1_gf2(&f64, 6, 4, M6x4, 1, &c6x4);
    /* For T_{6x8}/GF(512): ALL 1,776,180 cycles XOR + stride-148 full-H_E GE (~12,001 cycles) */
    run_h1_gf2(&f512, 6, 8, M6x8, 148, &c6x8);

    run_h1_gf2(&f256, 8, 4, M8x4, 1, &c8x4);
    uint16_t M8x4_neg[MAX_M][MAX_N];
    memcpy(M8x4_neg, M8x4, sizeof(M8x4));
    M8x4_neg[7][3] ^= 1;
    run_h1_gf2(&f256, 8, 4, M8x4_neg, 1, &c8x4_neg);

    if (rc4 != 13 || ub4 != 0 || rc6 != 212 || ub6 != 0 || rc8 != 8046 || ub8 != 0 ||
        ub8_bad == 0 ||
        c4x16.total_cycles != 145200 || c4x16.ge_fails != 0 || c4x16_neg.ge_fails == 0 ||
        c6x4.total_cycles != 1650 || c6x4.ge_fails != 0 ||
        c6x8.total_cycles != 1776180 || c6x8.xor_fails != 0 || c6x8.ge_fails != 0 ||
        c8x4.total_cycles != 6552 || c8x4.ge_fails != 0 || c8x4_neg.ge_fails == 0) {
        fprintf(stderr, "FATAL: Part (b) Cycle-Bisection Tensor verification failed!\n");
        return 1;
    }

    /* ------------------------------------------------------------------
     * (c) Norm-One T_{3x17}(1,1,2)/GF(256) exhaustive 256^4 completeness
     * ------------------------------------------------------------------ */
    double t_ext0 = now_sec();
    uint8_t n1_a1[24], n1_a2[24], n1_b1[24], n1_b2[24];
    int n_u17 = 0;
    build_norm_one(&f256, 16, n1_a1, n1_a2, n1_b1, n1_b2, &n_u17);
    if (n_u17 != 17) {
        fprintf(stderr, "FATAL: expected 17 norm-one elements in GF(256), got %d\n", n_u17);
        return 1;
    }
    ExtReport ext17 = exhaustive_1col_ext(&f256, 17, n1_a1, n1_a2, n1_b1, n1_b2, 0);
    double ext17_wall = now_sec() - t_ext0;

    /* Positive sanity control: 4-col prefix of T_{3x5}/GF(16) recovers 5th col,
     * and 16-col prefix of T_{3x17}/GF(256) recovers a valid 17th col! */
    uint8_t n5_a1[24], n5_a2[24], n5_b1[24], n5_b2[24];
    int n_u5 = 0;
    build_norm_one(&f16, 4, n5_a1, n5_a2, n5_b1, n5_b2, &n_u5);
    ExtReport ext5_pos = exhaustive_1col_ext(&f16, 4, n5_a1, n5_a2, n5_b1, n5_b2, 1);
    ExtReport ext16_pos = exhaustive_1col_ext(&f256, 16, n1_a1, n1_a2, n1_b1, n1_b2, 1);

    if (ext17.extensions_found != 0 || ext17.cand0 != 3571 || ext17.cand1 != 3571 ||
        ext17.pairs_tested != 12752041ULL ||
        ext5_pos.extensions_found == 0 || ext16_pos.extensions_found == 0) {
        fprintf(stderr, "FATAL: Part (c) Norm-One exhaustive 256^4 completeness failed!\n");
        return 1;
    }

    /* ------------------------------------------------------------------
     * (d1) Odd-char rank-1 h=1 witness: T_{4x6}(1,1,1) / F_257
     * ------------------------------------------------------------------ */
    const char *p_f257 = find_key(json, "T_4x6_h1_F257_rank1");
    int R257[4], X257[6];
    parse_int_array(find_key(p_f257, "R"), R257, 4, 257);
    parse_int_array(find_key(p_f257, "X"), X257, 6, 257);
    int M257[4][8];
    memset(M257, 0, sizeof(M257));
    for (int r = 0; r < 4; r++)
        for (int c = 0; c < 6; c++)
            M257[r][c] = (R257[r] * X257[c]) % 257;

    int cyc257 = 0, fail257 = 0, cyc257_neg = 0, fail257_neg = 0;
    run_h1_fp(&fp257, 4, 6, M257, &cyc257, &fail257);
    int M257_neg[4][8];
    memcpy(M257_neg, M257, sizeof(M257));
    M257_neg[1][1] = M257_neg[1][0]; /* collapse col 1 into col 0 on row 1 */
    run_h1_fp(&fp257, 4, 6, M257_neg, &cyc257_neg, &fail257_neg);

    if (cyc257 != 1650 || fail257 != 0 || fail257_neg == 0) {
        fprintf(stderr, "FATAL: Part (d1) T_{4x6}(1,1,1)/F_257 verification failed!\n");
        return 1;
    }

    /* ------------------------------------------------------------------
     * (d2) Odd-prime h=2 witness: T_{3x5}(1,1,2) / F_29
     * ------------------------------------------------------------------ */
    const char *p_f29 = find_key(json, "T_3x5_h2_F29");
    int B29[2][5], C29[2][5];
    const char *p_b = find_key(p_f29, "B");
    while (*p_b && *p_b != '[') p_b++;
    p_b++;
    p_b = parse_int_array(p_b, B29[0], 5, 29);
    parse_int_array(p_b, B29[1], 5, 29);

    const char *p_c = find_key(p_f29, "C");
    while (*p_c && *p_c != '[') p_c++;
    p_c++;
    p_c = parse_int_array(p_c, C29[0], 5, 29);
    parse_int_array(p_c, C29[1], 5, 29);

    /* row0 = B, row1 = -C mod 29, row2 = 0 => diffs (row0-row2)=B, (row2-row1)=C, (row0-row1)=B+C=A */
    int L0_29[3][8] = {{0}}, L1_29[3][8] = {{0}};
    int L0_29_flip[3][8] = {{0}}, L1_29_flip[3][8] = {{0}};
    for (int j = 0; j < 5; j++) {
        L0_29[0][j] = B29[0][j];
        L1_29[0][j] = B29[1][j];
        L0_29[1][j] = (29 - C29[0][j]) % 29;
        L1_29[1][j] = (29 - C29[1][j]) % 29;
        L0_29[2][j] = 0;
        L1_29[2][j] = 0;

        L0_29_flip[0][j] = B29[0][j];
        L1_29_flip[0][j] = B29[1][j];
        L0_29_flip[1][j] = C29[0][j]; /* wrong sign negative control */
        L1_29_flip[1][j] = C29[1][j];
        L0_29_flip[2][j] = 0;
        L1_29_flip[2][j] = 0;
    }

    int c1_29, f1_29, c2_29, f2_29;
    verify_h2_3xn_fp(&fp29, 5, L0_29, L1_29, &c1_29, &f1_29, &c2_29, &f2_29);
    int c1_29f, f1_29f, c2_29f, f2_29f;
    verify_h2_3xn_fp(&fp29, 5, L0_29_flip, L1_29_flip, &c1_29f, &f1_29f, &c2_29f, &f2_29f);

    if (c1_29 != 90 || f1_29 != 0 || c2_29 != 490 || f2_29 != 0 || f2_29f == 0) {
        fprintf(stderr, "FATAL: Part (d2) T_{3x5}(1,1,2)/F_29 verification failed!\n");
        return 1;
    }

    /* ------------------------------------------------------------------
     * (e) Non-Moore M-companion T_{3x6}(1,1,2) / GF(32) [0x25]
     * ------------------------------------------------------------------ */
    const char *p_f32 = find_key(json, "T_3x6_h2_GF32_companion");
    const char *p_lay = find_key(p_f32, "layers");
    while (*p_lay && *p_lay != '[') p_lay++;
    p_lay++;
    uint16_t L0_32[3][8] = {{0}}, L1_32[3][8] = {{0}};
    for (int lay = 0; lay < 2; lay++) {
        while (*p_lay && *p_lay != '[') p_lay++;
        p_lay++;
        for (int r = 0; r < 3; r++) {
            int rb[6];
            p_lay = parse_int_array(p_lay, rb, 6, 32);
            for (int c = 0; c < 6; c++) {
                if (lay == 0) L0_32[r][c] = (uint16_t)rb[c];
                else L1_32[r][c] = (uint16_t)rb[c];
            }
        }
        while (*p_lay && *p_lay != ']') p_lay++;
        if (*p_lay == ']') p_lay++;
    }

    int c1_32, f1_32, c2_32, f2_32;
    verify_h2_3xn_gf2(&f32, 6, L0_32, L1_32, &c1_32, &f1_32, &c2_32, &f2_32);
    uint16_t L0_32_neg[3][8];
    memcpy(L0_32_neg, L0_32, sizeof(L0_32));
    L0_32_neg[0][5] ^= 1;
    int c1_32n, f1_32n, c2_32n, f2_32n;
    verify_h2_3xn_gf2(&f32, 6, L0_32_neg, L1_32, &c1_32n, &f1_32n, &c2_32n, &f2_32n);

    if (c1_32 != 165 || f1_32 != 0 || c2_32 != 1245 || f2_32 != 0 || f2_32n == 0) {
        fprintf(stderr, "FATAL: Part (e) T_{3x6}(1,1,2)/GF(32) verification failed!\n");
        return 1;
    }

    free(json);
    double total_wall = now_sec() - t0;

    /* Emit clean machine-readable JSON receipt */
    printf("{\n");
    printf("  \"verifier\": \"verifiers/mr_grid/verify_v2_breakthroughs.c\",\n");
    printf("  \"witness_source\": \"verifiers/mr_grid/data/v2_witnesses.json\",\n");
    printf("  \"all_passed\": true,\n");
    printf("  \"wall_s\": %.3f,\n", total_wall);

    printf("  \"part_a_t7_ge_28_record\": {\n");
    printf("    \"topology\": \"T_{3x28}(1,1,1)\",\n");
    printf("    \"field\": \"GF(128)\",\n");
    printf("    \"poly\": \"0x89\",\n");
    printf("    \"cycles_checked\": %llu,\n", (unsigned long long)c28.total_cycles);
    printf("    \"xor_fails\": %llu,\n", (unsigned long long)c28.xor_fails);
    printf("    \"full_he_ge_fails\": %llu,\n", (unsigned long long)c28.ge_fails);
    printf("    \"prefix_n24_cycles_checked\": %llu,\n", (unsigned long long)c24.total_cycles);
    printf("    \"prefix_n24_full_he_ge_fails\": %llu,\n", (unsigned long long)c24.ge_fails);
    printf("    \"certifies_atlas_cell\": \"T_{3x24}(1,1,1) = GF(128)* exact (with t(6)=16)\",\n");
    printf("    \"negative_control_perturbation_xor_fails\": %llu,\n", (unsigned long long)c28_neg.xor_fails);
    printf("    \"negative_control_perturbation_ge_fails\": %llu\n", (unsigned long long)c28_neg.ge_fails);
    printf("  },\n");

    printf("  \"part_b_cycle_bisection_tensor_h1\": {\n");
    printf("    \"T_4x16_GF256_q_eq_N2\": {\n");
    printf("      \"U4\": [0, 1, 2, 3], \"k\": 2, \"poly\": \"0x11d\",\n");
    printf("      \"row_cycles_checked\": %llu, \"unbisected_row_cycles\": %llu,\n",
           (unsigned long long)rc4, (unsigned long long)ub4);
    printf("      \"simple_cycles_canonical\": %llu, \"full_he_ge_checked\": %llu, \"full_he_ge_fails\": %llu,\n",
           (unsigned long long)c4x16.total_cycles, (unsigned long long)c4x16.ge_checked,
           (unsigned long long)c4x16.ge_fails);
    printf("      \"negative_control_perturbation_ge_fails\": %llu\n",
           (unsigned long long)c4x16_neg.ge_fails);
    printf("    },\n");
    printf("    \"T_6x8_GF512_and_T_6x4_GF64_q_eq_N3\": {\n");
    printf("      \"U6\": [0, 1, 2, 3, 4, 5], \"k\": 3,\n");
    printf("      \"row_cycles_checked\": %llu, \"unbisected_row_cycles\": %llu,\n",
           (unsigned long long)rc6, (unsigned long long)ub6);
    printf("      \"T_6x4_GF64_poly\": \"0x43\",\n");
    printf("      \"T_6x4_simple_cycles_canonical\": %llu, \"T_6x4_four_cycles_canonical\": %llu,\n",
           (unsigned long long)c6x4.total_cycles, (unsigned long long)c6x4.four_cycles);
    printf("      \"T_6x4_full_he_ge_checked\": %llu, \"T_6x4_full_he_ge_fails\": %llu,\n",
           (unsigned long long)c6x4.ge_checked, (unsigned long long)c6x4.ge_fails);
    printf("      \"T_6x8_GF512_poly\": \"0x211\",\n");
    printf("      \"T_6x8_simple_cycles_canonical\": %llu, \"T_6x8_xor_fails\": %llu,\n",
           (unsigned long long)c6x8.total_cycles, (unsigned long long)c6x8.xor_fails);
    printf("      \"T_6x8_sampled_full_he_ge_checked\": %llu, \"T_6x8_sampled_full_he_ge_fails\": %llu\n",
           (unsigned long long)c6x8.ge_checked, (unsigned long long)c6x8.ge_fails);
    printf("    },\n");
    printf("    \"T_8x4_GF256_q_eq_N4\": {\n");
    printf("      \"U8\": [0, 1, 2, 3, 4, 5, 8, 9], \"k\": 4, \"poly\": \"0x11d\",\n");
    printf("      \"row_cycles_checked\": %llu, \"unbisected_row_cycles\": %llu,\n",
           (unsigned long long)rc8, (unsigned long long)ub8);
    printf("      \"proves_all_N_eq_2_pow_r\": true,\n");
    printf("      \"simple_cycles_canonical\": %llu, \"four_cycles_canonical\": %llu,\n",
           (unsigned long long)c8x4.total_cycles, (unsigned long long)c8x4.four_cycles);
    printf("      \"full_he_ge_checked\": %llu, \"full_he_ge_fails\": %llu,\n",
           (unsigned long long)c8x4.ge_checked, (unsigned long long)c8x4.ge_fails);
    printf("      \"negative_control_U8_bad_unbisected\": %llu,\n",
           (unsigned long long)ub8_bad);
    printf("      \"negative_control_perturbation_ge_fails\": %llu\n",
           (unsigned long long)c8x4_neg.ge_fails);
    printf("    }\n");
    printf("  },\n");

    printf("  \"part_c_norm_one_T3x17_GF256_exhaustive_completeness\": {\n");
    printf("    \"topology\": \"T_{3x17}(1,1,2) -> T_{3x18}(1,1,2)\",\n");
    printf("    \"field\": \"GF(256)\", \"poly\": \"0x11d\",\n");
    printf("    \"total_candidate_18th_columns\": 4294967296,\n");
    printf("    \"stage1_cand0_survivors\": %d,\n", ext17.cand0);
    printf("    \"stage2_cand1_survivors\": %d,\n", ext17.cand1);
    printf("    \"stage3_pairs_tested\": %llu,\n", (unsigned long long)ext17.pairs_tested);
    printf("    \"valid_18th_column_extensions\": %d,\n", ext17.extensions_found);
    printf("    \"scan_wall_s\": %.3f,\n", ext17_wall);
    printf("    \"positive_control_T3x4_GF16_found\": %d,\n", ext5_pos.extensions_found);
    printf("    \"positive_control_T3x16_GF256_found\": %d\n", ext16_pos.extensions_found);
    printf("  },\n");

    printf("  \"part_d_odd_characteristic_witnesses\": {\n");
    printf("    \"T_4x6_h1_F257_rank1\": {\n");
    printf("      \"p\": 257, \"R\": [0, 4, 8, 9], \"X\": [0, 1, 3, 10, 24, 73],\n");
    printf("      \"simple_cycles_canonical\": %d, \"full_he_ge_fails\": %d,\n",
           cyc257, fail257);
    printf("      \"negative_control_perturbation_ge_fails\": %d\n", fail257_neg);
    printf("    },\n");
    printf("    \"T_3x5_h2_F29\": {\n");
    printf("      \"p\": 29,\n");
    printf("      \"gauge\": \"row0 = B, row1 = -C mod 29, row2 = 0 (pair diffs B, C, A = B + C mod 29)\",\n");
    printf("      \"cycles_1_checked\": %d, \"cycles_1_fails\": %d,\n", c1_29, f1_29);
    printf("      \"cores_2_checked\": %d, \"cores_2_fails\": %d,\n", c2_29, f2_29);
    printf("      \"total_cores_checked\": %d, \"total_fails\": %d,\n", c1_29 + c2_29, f1_29 + f2_29);
    printf("      \"negative_control_sign_flip_2core_fails\": %d\n", f2_29f);
    printf("    }\n");
    printf("  },\n");

    printf("  \"part_e_non_moore_companion_T3x6_GF32\": {\n");
    printf("    \"topology\": \"T_{3x6}(1,1,2)\", \"field\": \"GF(32)\", \"poly\": \"0x25\",\n");
    printf("    \"cycles_1_checked\": %d, \"cycles_1_fails\": %d,\n", c1_32, f1_32);
    printf("    \"cores_2_checked\": %d, \"cores_2_fails\": %d,\n", c2_32, f2_32);
    printf("    \"total_cores_checked\": %d, \"total_fails\": %d,\n", c1_32 + c2_32, f1_32 + f2_32);
    printf("    \"negative_control_perturbation_2core_fails\": %d,\n", f2_32n);
    printf("    \"certifies_atlas_cell\": \"T_{3x6}(1,1,2) = GF(32)* exact (with 4n-6=18>16)\"\n");
    printf("  }\n");
    printf("}\n");
    return 0;
}
