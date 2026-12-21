/*
 * verify_saved_witnesses.c
 *
 * Independent, zero-dependency C99 witness verifier for 10 saved-JSON
 * characteristic-2 MR grid witnesses (covering 7 rows of Paper 001b Table 6
 * plus 3 archived intermediate witnesses T_{3x23}, T_{3x36}, T_{4x12}; see
 * verifiers/README.md for the full per-row Table 6 checker mapping):
 *
 *   Row  1: T_{3x6}(1,1,1)  / GF(16)   [sol_t3x6_gf16.json]       165 cycles
 *   Row  2: T_{3x12}(1,1,1) / GF(64)   [sol_t3x12_gf64.json]    1,518 cycles
 *   Row  3: T_{3x16}(1,1,1) / GF(64)   [witnesses_extra.json]   3,720 cycles
 *   Row  4: T_{3x23}(1,1,1) / GF(128)  [witnesses_extra.json]  11,385 cycles
 *   Row  5: T_{3x36}(1,1,1) / GF(256)  [sol_t3x36_gf256.json]  44,730 cycles
 *   Row  6: T_{3x40}(1,1,1) / GF(256)  [witnesses_extra.json]  61,620 cycles
 *   Row  7: T_{4x12}(1,1,1) / GF(256)  [sol_t4x12_gf256.json]  41,316 cycles
 *   Row  8: T_{4x16}(1,1,1) / GF(256)  [witnesses_extra.json] 145,200 cycles
 *   Row  9: T_{5x12}(1,1,1) / GF(1024) [witnesses_extra.json] 1,332,540 cycles
 *   Row 10: T_{3x12}(1,1,2) / GF(256)  [sol_t3x12_h2_frob_gf256.json (0x11d)
 *                                       + witnesses_extra.json (0x11b)]
 *                                       1,518 1-cycles + 31,416 rank-2 cores
 *
 * Every h=1 witness is checked BOTH by exhaustive simple-cycle XOR sum AND
 * by direct full-matrix H_E Gaussian elimination over GF(2^d) on every simple
 * cycle! Every h=2 witness is checked on ALL 1,518 single cycles and ALL
 * 31,416 minimal beta_1=2 2-cores by direct full-matrix H_E Gaussian
 * elimination over GF(256), plus negative controls (field-representation
 * rigidity of 0x11b under 0x11d, and single-entry perturbation of T_{3x23}
 * and T_{5x12}).
 *
 * Usage:
 *   cc -O3 -Wall -Wextra -Werror verify_table2_witnesses.c -o verify_table2_witnesses
 *   ./verify_table2_witnesses <path-to-verifiers/mr_grid>
 */

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_M 5
#define MAX_N 48
#define MAX_Q 1024

typedef struct {
    int d;
    int q;
    uint16_t poly;
    uint16_t inv[MAX_Q];
    uint16_t mul_small[256][256]; /* used when q <= 256 */
} GF;

static uint16_t gf_mul_raw(int d, uint16_t poly, uint16_t a, uint16_t b) {
    uint16_t p = 0;
    uint16_t hi_bit = (uint16_t)(1u << d);
    for (int i = 0; i < d; i++) {
        if (b & 1u) p ^= a;
        a = (uint16_t)(a << 1);
        if (a & hi_bit) a ^= poly;
        b >>= 1;
    }
    return p;
}

static inline uint16_t gf_mul(const GF *F, uint16_t a, uint16_t b) {
    if (F->q <= 256) return F->mul_small[a][b];
    return gf_mul_raw(F->d, F->poly, a, b);
}

static void gf_init(GF *F, int d, uint16_t poly) {
    memset(F, 0, sizeof(*F));
    F->d = d;
    F->q = 1 << d;
    F->poly = poly;
    if (F->q <= 256) {
        for (int a = 0; a < F->q; a++) {
            for (int b = 0; b < F->q; b++) {
                F->mul_small[a][b] = gf_mul_raw(d, poly, (uint16_t)a, (uint16_t)b);
            }
        }
    }
    F->inv[0] = 0;
    for (int a = 1; a < F->q; a++) {
        for (int b = 1; b < F->q; b++) {
            if (gf_mul(F, (uint16_t)a, (uint16_t)b) == 1) {
                F->inv[a] = (uint16_t)b;
                break;
            }
        }
        if (F->inv[a] == 0) {
            fprintf(stderr, "FATAL: poly 0x%x not irreducible for d=%d (no inv for %d)\n",
                    poly, d, a);
            exit(1);
        }
    }
}

/* Direct Gaussian elimination rank of nrows x ncols matrix over GF(2^d) */
static int gf_rank(const GF *F, uint16_t mat[16][12], int nrows, int ncols) {
    int rk = 0;
    for (int col = 0; col < ncols && rk < nrows; col++) {
        int piv = -1;
        for (int r = rk; r < nrows; r++) {
            if (mat[r][col] != 0) {
                piv = r;
                break;
            }
        }
        if (piv < 0) continue;
        if (piv != rk) {
            for (int c = col; c < ncols; c++) {
                uint16_t tmp = mat[rk][c];
                mat[rk][c] = mat[piv][c];
                mat[piv][c] = tmp;
            }
        }
        uint16_t pv = mat[rk][col];
        if (pv != 1) {
            uint16_t ip = F->inv[pv];
            for (int c = col; c < ncols; c++) {
                if (mat[rk][c]) mat[rk][c] = gf_mul(F, mat[rk][c], ip);
            }
        }
        for (int r = rk + 1; r < nrows; r++) {
            uint16_t f = mat[r][col];
            if (!f) continue;
            if (f == 1) {
                for (int c = col; c < ncols; c++) mat[r][c] ^= mat[rk][c];
            } else {
                for (int c = col; c < ncols; c++) {
                    if (mat[rk][c]) mat[r][c] ^= gf_mul(F, f, mat[rk][c]);
                }
            }
        }
        rk++;
    }
    return rk;
}

/* Direct full parity-check matrix H_E GE for a simple cycle of length 2*L */
static int check_cycle_he_ge(const GF *F, const uint16_t M[MAX_M][MAX_N],
                             int L, const int *rv, const int *cv) {
    /*
     * Edges of simple cycle:
     *   e = 2*t     : (rv[t], cv[t])
     *   e = 2*t + 1 : (rv[(t+1)%L], cv[t])
     * Active rows: rv[0..L-1] (L rows), active cols: cv[0..L-1] (L cols),
     * plus 1 global parity row -> (2*L + 1) x (2*L) matrix over GF(2^d).
     */
    int ne = 2 * L;
    int nrows = 2 * L + 1;
    uint16_t mat[16][12];
    memset(mat, 0, sizeof(mat));
    for (int t = 0; t < L; t++) {
        int e0 = 2 * t;
        int e1 = 2 * t + 1;
        int r0 = t;
        int r1 = (t + 1) % L;
        /* Row equations */
        mat[r0][e0] = 1;
        mat[r1][e1] = 1;
        /* Column equations */
        mat[L + t][e0] = 1;
        mat[L + t][e1] = 1;
        /* Global parity equation */
        mat[2 * L][e0] = M[rv[r0]][cv[t]];
        mat[2 * L][e1] = M[rv[r1]][cv[t]];
    }
    return gf_rank(F, mat, nrows, ne) == ne;
}

/* Exhaustive simple-cycle enumeration for T_{m x n}(1, 1, 1) (m in {3,4,5}) */
typedef struct {
    const GF *F;
    const uint16_t (*M)[MAX_N];
    int m, n;
    int L;
    int rv[MAX_M];
    int cv[MAX_M];
    int used_r[MAX_M];
    int used_c[MAX_N];
    uint64_t total_cycles;
    uint64_t xor_fails;
    uint64_t ge_fails;
    int do_ge;
} CycleCtx;

static void enum_cols(CycleCtx *ctx, int step) {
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
        if (ctx->do_ge && !check_cycle_he_ge(ctx->F, ctx->M, ctx->L, ctx->rv, ctx->cv)) {
            ctx->ge_fails++;
        }
        return;
    }
    for (int c = 0; c < ctx->n; c++) {
        if (ctx->used_c[c]) continue;
        ctx->used_c[c] = 1;
        ctx->cv[step] = c;
        enum_cols(ctx, step + 1);
        ctx->used_c[c] = 0;
    }
}

static void enum_rows(CycleCtx *ctx, int step) {
    if (step == ctx->L) {
        /* Canonical orientation: rv[0] is min, rv[1] < rv[L-1] (eliminates reversal duplicates) */
        if (ctx->L > 2 && ctx->rv[1] > ctx->rv[ctx->L - 1]) return;
        if (ctx->L == 2) {
            /* For 4-cycles, rv[0] < rv[1]; require cv[0] < cv[1] to avoid double counting */
            for (int c0 = 0; c0 < ctx->n; c0++) {
                ctx->cv[0] = c0;
                for (int c1 = c0 + 1; c1 < ctx->n; c1++) {
                    ctx->cv[1] = c1;
                    ctx->total_cycles++;
                    uint16_t acc = ctx->M[ctx->rv[0]][c0] ^ ctx->M[ctx->rv[1]][c0] ^
                                   ctx->M[ctx->rv[1]][c1] ^ ctx->M[ctx->rv[0]][c1];
                    if (acc == 0) ctx->xor_fails++;
                    if (ctx->do_ge && !check_cycle_he_ge(ctx->F, ctx->M, 2, ctx->rv, ctx->cv)) {
                        ctx->ge_fails++;
                    }
                }
            }
            return;
        }
        enum_cols(ctx, 0);
        return;
    }
    int start = (step == 0) ? 0 : ctx->rv[0] + 1;
    for (int r = start; r < ctx->m; r++) {
        if (ctx->used_r[r]) continue;
        ctx->used_r[r] = 1;
        ctx->rv[step] = r;
        enum_rows(ctx, step + 1);
        ctx->used_r[r] = 0;
    }
}

static void verify_h1_matrix(const char *name, const GF *F, int m, int n,
                             const uint16_t M[MAX_M][MAX_N], uint64_t expected_cycles,
                             int do_ge, uint64_t *out_cycles, uint64_t *out_xor_fails,
                             uint64_t *out_ge_fails) {
    for (int r = 0; r < m; r++) {
        for (int c = 0; c < n; c++) {
            if (M[r][c] >= (uint16_t)F->q) {
                fprintf(stderr, "FATAL %s: entry M[%d][%d]=%u out of field range [0, %d)\n",
                        name, r, c, (unsigned)M[r][c], F->q);
                exit(1);
            }
        }
    }
    CycleCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.F = F;
    ctx.M = M;
    ctx.m = m;
    ctx.n = n;
    ctx.do_ge = do_ge;
    for (int L = 2; L <= m; L++) {
        ctx.L = L;
        enum_rows(&ctx, 0);
    }
    *out_cycles = ctx.total_cycles;
    *out_xor_fails = ctx.xor_fails;
    *out_ge_fails = ctx.ge_fails;
    if (expected_cycles > 0 && ctx.total_cycles != expected_cycles) {
        fprintf(stderr, "FATAL %s: cycle count mismatch got %llu expected %llu\n",
                name, (unsigned long long)ctx.total_cycles, (unsigned long long)expected_cycles);
        exit(1);
    }
}

/* Direct full parity-check matrix H_E GE for h=2 2-cores in K_{3,n} */
static int check_h2_core_ge(const GF *F, const uint16_t L0[3][MAX_N], const uint16_t L1[3][MAX_N],
                            int ne, const int *er, const int *ec) {
    int col_list[4];
    int ncols_act = 0;
    for (int e = 0; e < ne; e++) {
        int found = 0;
        for (int k = 0; k < ncols_act; k++) {
            if (col_list[k] == ec[e]) {
                found = 1;
                break;
            }
        }
        if (!found) col_list[ncols_act++] = ec[e];
    }
    int nrows = 3 + ncols_act + 2;
    uint16_t mat[16][12];
    memset(mat, 0, sizeof(mat));
    for (int e = 0; e < ne; e++) {
        mat[er[e]][e] = 1;
        for (int k = 0; k < ncols_act; k++) {
            if (col_list[k] == ec[e]) {
                mat[3 + k][e] = 1;
                break;
            }
        }
        mat[3 + ncols_act][e] = L0[er[e]][ec[e]];
        mat[3 + ncols_act + 1][e] = L1[er[e]][ec[e]];
    }
    return gf_rank(F, mat, nrows, ne) == ne;
}

static void verify_h2_3xn(const GF *F, int n,
                          const uint16_t L0[3][MAX_N], const uint16_t L1[3][MAX_N],
                          uint64_t *out_1cyc, uint64_t *out_1cyc_fails,
                          uint64_t *out_cores, uint64_t *out_core_fails) {
    for (int r = 0; r < 3; r++) {
        for (int c = 0; c < n; c++) {
            if (L0[r][c] >= (uint16_t)F->q || L1[r][c] >= (uint16_t)F->q) {
                fprintf(stderr, "FATAL: h=2 witness entry (%u, %u) at (%d,%d) out of field range [0, %d)\n",
                        (unsigned)L0[r][c], (unsigned)L1[r][c], r, c, F->q);
                exit(1);
            }
        }
    }
    static const int rp[3][2] = {{0, 1}, {0, 2}, {1, 2}};
    uint64_t c1 = 0, f1 = 0, c2 = 0, f2 = 0;

    /* 1. Single 4-cycles and 6-cycles (beta_1 = 1) */
    for (int p = 0; p < 3; p++) {
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                int er[4] = {rp[p][0], rp[p][1], rp[p][0], rp[p][1]};
                int ec[4] = {i, i, j, j};
                c1++;
                if (!check_h2_core_ge(F, L0, L1, 4, er, ec)) f1++;
            }
        }
    }
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            if (j == i) continue;
            for (int k = 0; k < n; k++) {
                if (k == i || k == j) continue;
                int er[6] = {0, 1, 0, 2, 1, 2};
                int ec[6] = {i, i, j, j, k, k};
                c1++;
                if (!check_h2_core_ge(F, L0, L1, 6, er, ec)) f1++;
            }
        }
    }

    /* 2. Type B1: K_{2,3} */
    for (int p = 0; p < 3; p++) {
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                for (int k = j + 1; k < n; k++) {
                    int er[6] = {rp[p][0], rp[p][1], rp[p][0], rp[p][1], rp[p][0], rp[p][1]};
                    int ec[6] = {i, i, j, j, k, k};
                    c2++;
                    if (!check_h2_core_ge(F, L0, L1, 6, er, ec)) f2++;
                }
            }
        }
    }

    /* 3. Type C1: K_{3,2} */
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            int er[6] = {0, 1, 2, 0, 1, 2};
            int ec[6] = {i, i, i, j, j, j};
            c2++;
            if (!check_h2_core_ge(F, L0, L1, 6, er, ec)) f2++;
        }
    }

    /* 4. Type C2: c3=1, c2=2 on distinct row pairs */
    for (int j0 = 0; j0 < n; j0++) {
        for (int p1 = 0; p1 < 3; p1++) {
            for (int p2 = p1 + 1; p2 < 3; p2++) {
                for (int j1 = 0; j1 < n; j1++) {
                    if (j1 == j0) continue;
                    for (int j2 = 0; j2 < n; j2++) {
                        if (j2 == j0 || j2 == j1) continue;
                        int er[7] = {0, 1, 2, rp[p1][0], rp[p1][1], rp[p2][0], rp[p2][1]};
                        int ec[7] = {j0, j0, j0, j1, j1, j2, j2};
                        c2++;
                        if (!check_h2_core_ge(F, L0, L1, 7, er, ec)) f2++;
                    }
                }
            }
        }
    }

    /* 5. Type C3a: c2=4, partition (2,2,0) */
    for (int p1 = 0; p1 < 3; p1++) {
        for (int p2 = p1 + 1; p2 < 3; p2++) {
            for (int i0 = 0; i0 < n; i0++) {
                for (int i1 = i0 + 1; i1 < n; i1++) {
                    for (int j0 = 0; j0 < n; j0++) {
                        if (j0 == i0 || j0 == i1) continue;
                        for (int j1 = j0 + 1; j1 < n; j1++) {
                            if (j1 == i0 || j1 == i1) continue;
                            int er[8] = {rp[p1][0], rp[p1][1], rp[p1][0], rp[p1][1],
                                         rp[p2][0], rp[p2][1], rp[p2][0], rp[p2][1]};
                            int ec[8] = {i0, i0, i1, i1, j0, j0, j1, j1};
                            c2++;
                            if (!check_h2_core_ge(F, L0, L1, 8, er, ec)) f2++;
                        }
                    }
                }
            }
        }
    }

    /* 6. Type C3b: c2=4, partition (2,1,1) theta graph */
    for (int p0 = 0; p0 < 3; p0++) {
        int p1 = (p0 + 1) % 3;
        int p2 = (p0 + 2) % 3;
        for (int i0 = 0; i0 < n; i0++) {
            for (int i1 = i0 + 1; i1 < n; i1++) {
                for (int b = 0; b < n; b++) {
                    if (b == i0 || b == i1) continue;
                    for (int c = 0; c < n; c++) {
                        if (c == i0 || c == i1 || c == b) continue;
                        int er[8] = {rp[p0][0], rp[p0][1], rp[p0][0], rp[p0][1],
                                     rp[p1][0], rp[p1][1], rp[p2][0], rp[p2][1]};
                        int ec[8] = {i0, i0, i1, i1, b, b, c, c};
                        c2++;
                        if (!check_h2_core_ge(F, L0, L1, 8, er, ec)) f2++;
                    }
                }
            }
        }
    }

    *out_1cyc = c1;
    *out_1cyc_fails = f1;
    *out_cores = c2;
    *out_core_fails = f2;
}

/* Minimal self-contained JSON helpers for reading witness arrays from disk */
static char *read_entire_file(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        fprintf(stderr, "FATAL: cannot open %s\n", path);
        exit(1);
    }
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) exit(1);
    if (fread(buf, 1, (size_t)sz, fp) != (size_t)sz) {
        fprintf(stderr, "FATAL: short read on %s\n", path);
        exit(1);
    }
    buf[sz] = '\0';
    fclose(fp);
    return buf;
}

static const char *skip_ws(const char *p) {
    while (*p && isspace((unsigned char)*p)) p++;
    return p;
}

static const char *parse_int_array(const char *p, uint16_t *out, int expected_len, int q) {
    p = skip_ws(p);
    if (*p != '[') { fprintf(stderr, "JSON parse error: expected '['\n"); exit(1); }
    p++;
    for (int i = 0; i < expected_len; i++) {
        p = skip_ws(p);
        char *end = NULL;
        long val = strtol(p, &end, 10);
        if (end == p) { fprintf(stderr, "JSON parse error: expected int at idx %d\n", i); exit(1); }
        if (val < 0 || val >= q) {
            fprintf(stderr, "JSON field-range error: entry %ld out of [0, %d) at idx %d\n",
                    val, q, i);
            exit(1);
        }
        out[i] = (uint16_t)val;
        p = skip_ws(end);
        if (i + 1 < expected_len) {
            if (*p != ',') { fprintf(stderr, "JSON parse error: expected ','\n"); exit(1); }
            p++;
        }
    }
    p = skip_ws(p);
    if (*p != ']') { fprintf(stderr, "JSON parse error: expected ']'\n"); exit(1); }
    return p + 1;
}

static const char *parse_matrix(const char *p, uint16_t M[MAX_M][MAX_N], int m, int n, int q) {
    p = skip_ws(p);
    if (*p != '[') { fprintf(stderr, "JSON parse error: expected '[' for matrix\n"); exit(1); }
    p++;
    for (int r = 0; r < m; r++) {
        p = parse_int_array(p, M[r], n, q);
        p = skip_ws(p);
        if (r + 1 < m) {
            if (*p != ',') { fprintf(stderr, "JSON parse error: expected ',' between rows\n"); exit(1); }
            p++;
        }
    }
    p = skip_ws(p);
    if (*p != ']') { fprintf(stderr, "JSON parse error: expected ']' after matrix\n"); exit(1); }
    return p + 1;
}

static const char *find_key_after(const char *start, const char *key) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = strstr(start, pat);
    if (!p) { fprintf(stderr, "JSON key not found: %s\n", key); exit(1); }
    p += strlen(pat);
    p = skip_ws(p);
    if (*p != ':') { fprintf(stderr, "JSON expected ':' after %s\n", key); exit(1); }
    return skip_ws(p + 1);
}

static void load_single_h1_file(const char *path, int m, int n, int q, uint16_t M[MAX_M][MAX_N]) {
    char *txt = read_entire_file(path);
    const char *p = find_key_after(txt, "rows");
    parse_matrix(p, M, m, n, q);
    free(txt);
}

static void load_named_h1(const char *extra_txt, const char *name, int m, int n, int q,
                          uint16_t M[MAX_M][MAX_N]) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", name);
    const char *anchor = strstr(extra_txt, pat);
    if (!anchor) { fprintf(stderr, "Witness %s not found in witnesses_extra.json\n", name); exit(1); }
    const char *p = find_key_after(anchor, "rows");
    parse_matrix(p, M, m, n, q);
}

static void load_h2_layers(const char *anchor, int n, int q,
                           uint16_t L0[3][MAX_N], uint16_t L1[3][MAX_N]) {
    const char *p = find_key_after(anchor, "layers");
    p = skip_ws(p);
    if (*p != '[') { fprintf(stderr, "JSON expected '[' for layers\n"); exit(1); }
    p++;
    uint16_t tmp0[MAX_M][MAX_N], tmp1[MAX_M][MAX_N];
    p = parse_matrix(p, tmp0, 3, n, q);
    p = skip_ws(p);
    if (*p != ',') { fprintf(stderr, "JSON expected ',' between layers\n"); exit(1); }
    p++;
    parse_matrix(p, tmp1, 3, n, q);
    for (int r = 0; r < 3; r++) {
        memcpy(L0[r], tmp0[r], (size_t)n * sizeof(uint16_t));
        memcpy(L1[r], tmp1[r], (size_t)n * sizeof(uint16_t));
    }
}

static double now_s(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "Usage: %s <path-to-verifiers/mr_grid>\n", argv[0]);
        return 2;
    }
    const char *b10 = argv[1];
    double t0 = now_s();

    char path[1024];
    snprintf(path, sizeof(path), "%s/data/witnesses_extra.json", b10);
    char *extra_txt = read_entire_file(path);

    GF f16, f64, f128, f256_11d, f256_11b, f1024;
    gf_init(&f16, 4, 0x13);
    gf_init(&f64, 6, 0x43);
    gf_init(&f128, 7, 0x89);
    gf_init(&f256_11d, 8, 0x11d);
    gf_init(&f256_11b, 8, 0x11b);
    gf_init(&f1024, 10, 0x409);

    typedef struct {
        const char *label;
        const char *source; /* NULL => from witnesses_extra.json */
        const char *extra_name;
        const GF *F;
        int m, n;
        uint64_t expected_cycles;
    } H1Spec;

    H1Spec specs[9] = {
        {"T_{3x6}(1,1,1)/GF(16)",    "sol_t3x6_gf16.json",   NULL,              &f16,      3,  6,     165},
        {"T_{3x12}(1,1,1)/GF(64)",   "sol_t3x12_gf64.json",  NULL,              &f64,      3, 12,    1518},
        {"T_{3x16}(1,1,1)/GF(64)",   NULL,                   "T_3x16_h1_GF64",  &f64,      3, 16,    3720},
        {"T_{3x23}(1,1,1)/GF(128)",  NULL,                   "T_3x23_h1_GF128", &f128,     3, 23,   11385},
        {"T_{3x36}(1,1,1)/GF(256)",  "sol_t3x36_gf256.json", NULL,              &f256_11d, 3, 36,   44730},
        {"T_{3x40}(1,1,1)/GF(256)",  NULL,                   "T_3x40_h1_GF256", &f256_11d, 3, 40,   61620},
        {"T_{4x12}(1,1,1)/GF(256)",  "sol_t4x12_gf256.json", NULL,              &f256_11d, 4, 12,   41316},
        {"T_{4x16}(1,1,1)/GF(256)",  NULL,                   "T_4x16_h1_GF256", &f256_11d, 4, 16,  145200},
        {"T_{5x12}(1,1,1)/GF(1024)", NULL,                   "T_5x12_h1_GF1024",&f1024,    5, 12, 1332540},
    };

    uint16_t M[MAX_M][MAX_N];
    uint16_t M_3x23[MAX_M][MAX_N];
    uint16_t M_5x12[MAX_M][MAX_N];
    int all_ok = 1;

    for (int i = 0; i < 9; i++) {
        memset(M, 0, sizeof(M));
        if (specs[i].source) {
            snprintf(path, sizeof(path), "%s/data/%s", b10, specs[i].source);
            load_single_h1_file(path, specs[i].m, specs[i].n, specs[i].F->q, M);
        } else {
            load_named_h1(extra_txt, specs[i].extra_name, specs[i].m, specs[i].n, specs[i].F->q, M);
        }
        if (i == 3) memcpy(M_3x23, M, sizeof(M));
        if (i == 8) memcpy(M_5x12, M, sizeof(M));

        uint64_t cyc = 0, xf = 0, gf = 0;
        double ts = now_s();
        verify_h1_matrix(specs[i].label, specs[i].F, specs[i].m, specs[i].n, M,
                         specs[i].expected_cycles, 1, &cyc, &xf, &gf);
        double dt = now_s() - ts;
        int row_ok = (cyc == specs[i].expected_cycles && xf == 0 && gf == 0);
        if (!row_ok) all_ok = 0;
        printf("  %s %-25s : %9llu simple cycles (XOR fails=%llu, full H_E GE fails=%llu) [%.3fs]\n",
               row_ok ? "PASS" : "FAIL",
               specs[i].label, (unsigned long long)cyc, (unsigned long long)xf,
               (unsigned long long)gf, dt);
    }

    /* Negative controls for newly wired h=1 witnesses (T_{3x23} and T_{5x12}) with full H_E GE */
    {
        uint64_t cyc = 0, xf1 = 0, gf1 = 0, xf2 = 0, gf2 = 0;
        double ts_neg = now_s();
        M_3x23[1][1] = M_3x23[1][0]; /* inject duplicate in row 1 -> 4-cycle zero */
        verify_h1_matrix("NEG_3x23", &f128, 3, 23, M_3x23, 11385, 1, &cyc, &xf1, &gf1);
        M_5x12[4][1] = M_5x12[4][0];
        verify_h1_matrix("NEG_5x12", &f1024, 5, 12, M_5x12, 1332540, 1, &cyc, &xf2, &gf2);
        double dt_neg = now_s() - ts_neg;
        int neg_ok = (xf1 > 0 && gf1 == xf1 && xf2 > 0 && gf2 == xf2);
        printf("  %s %-25s : perturbed T_3x23 (XOR=%llu, GE=%llu), T_5x12 (XOR=%llu, GE=%llu) [%.3fs]\n",
               neg_ok ? "PASS" : "FAIL",
               "Negative controls (h=1)",
               (unsigned long long)xf1, (unsigned long long)gf1,
               (unsigned long long)xf2, (unsigned long long)gf2, dt_neg);
        if (!neg_ok) {
            fprintf(stderr, "FATAL: h=1 negative controls failed full H_E GE singularity check!\n");
            return 1;
        }
    }

    /* Saved witness 10: T_{3x12}(1,1,2) / GF(256) Frobenius-squared under both 0x11d and 0x11b */
    uint16_t L0_11d[3][MAX_N], L1_11d[3][MAX_N];
    uint16_t L0_11b[3][MAX_N], L1_11b[3][MAX_N];
    snprintf(path, sizeof(path), "%s/data/sol_t3x12_h2_frob_gf256.json", b10);
    char *h2_11d_txt = read_entire_file(path);
    load_h2_layers(h2_11d_txt, 12, f256_11d.q, L0_11d, L1_11d);
    free(h2_11d_txt);

    const char *anchor_11b = strstr(extra_txt, "\"T_3x12_h2_GF256_0x11b\"");
    if (!anchor_11b) { fprintf(stderr, "FATAL: missing T_3x12_h2_GF256_0x11b\n"); return 1; }
    load_h2_layers(anchor_11b, 12, f256_11b.q, L0_11b, L1_11b);

    uint64_t c1 = 0, f1 = 0, c2 = 0, f2 = 0;
    double ts = now_s();
    verify_h2_3xn(&f256_11d, 12, L0_11d, L1_11d, &c1, &f1, &c2, &f2);
    double dt1 = now_s() - ts;
    int h2_11d_ok = (c1 == 1518 && c2 == 31416 && f1 == 0 && f2 == 0);
    if (!h2_11d_ok) all_ok = 0;
    printf("  %s %-25s : %llu 1-cycles + %llu rank-2 cores (full H_E GE fails=%llu+%llu) [%.3fs]\n",
           h2_11d_ok ? "PASS" : "FAIL",
           "T_{3x12}(1,1,2)/0x11d", (unsigned long long)c1, (unsigned long long)c2,
           (unsigned long long)f1, (unsigned long long)f2, dt1);

    ts = now_s();
    verify_h2_3xn(&f256_11b, 12, L0_11b, L1_11b, &c1, &f1, &c2, &f2);
    double dt2 = now_s() - ts;
    int h2_11b_ok = (c1 == 1518 && c2 == 31416 && f1 == 0 && f2 == 0);
    if (!h2_11b_ok) all_ok = 0;
    printf("  %s %-25s : %llu 1-cycles + %llu rank-2 cores (full H_E GE fails=%llu+%llu) [%.3fs]\n",
           h2_11b_ok ? "PASS" : "FAIL",
           "T_{3x12}(1,1,2)/0x11b", (unsigned long long)c1, (unsigned long long)c2,
           (unsigned long long)f1, (unsigned long long)f2, dt2);

    /* Field-representation rigidity negative control: 0x11b witness evaluated under 0x11d must fail */
    verify_h2_3xn(&f256_11d, 12, L0_11b, L1_11b, &c1, &f1, &c2, &f2);
    int rig_ok = (c1 == 1518 && c2 == 31416 && f2 > 0);
    printf("  %s %-25s : 0x11b witness under 0x11d triggered %llu singular rank-2 cores\n",
           rig_ok ? "PASS" : "FAIL",
           "Rigidity neg. control", (unsigned long long)f2);
    if (!rig_ok) {
        fprintf(stderr, "FATAL: Field-representation rigidity negative control did not fail!\n");
        return 1;
    }

    free(extra_txt);

    if (!all_ok) {
        fprintf(stderr, "FATAL: One or more saved witnesses failed verification!\n");
        return 1;
    }
    printf("  ALL 10/10 SAVED WITNESSES VERIFIED LIVE BY FULL H_E GE IN %.3fs\n",
           now_s() - t0);
    return 0;
}
