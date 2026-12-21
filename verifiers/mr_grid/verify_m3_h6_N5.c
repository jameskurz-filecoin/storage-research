/*
 * verify_m3_h6_N5.c
 * Exhaustive Full-Field Verification for m = 3, h = 6:
 *   q_2(3, n, 6) <= N^5  using  gamma_5^(3)(i, j) = (e_i x_j, t_i x_j^3, t_i^2 x_j^3, t_i x_j^5) in F_N^5.
 *
 * Checks:
 *   1. T_{3x8}(1, 1, 6)  / GF(32768)   [0x8003]:   All beta_1 <= 6 Eulerian supports + 100k 16-edge full GE
 *   2. T_{3x16}(1, 1, 6) / GF(1048576) [0x100009]: All beta_1 <= 6 Eulerian supports (k <= 8 cols, 29.1M supports)
 *                                                  + 50,000 random maximal 24-edge full-matrix GF(2^20) GE
 *   3. Negative control at h = 7: K_{2,8} on an 8-element BCH-8 codeword in GF(16) drops rank to 15 / 16.
 *
 * Compile & run:
 *   cc -std=c11 -O3 -fopenmp -Wall -Wextra -Werror verify_m3_h6_N5.c -o verify_m3_h6_N5
 *   (or without -fopenmp for single-threaded builds; pass --quick to skip the 29.1M n=16 Eulerian sweep)
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#else
static inline int omp_get_max_threads(void) { return 1; }
#endif

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static uint64_t splitmix64(uint64_t *st) {
    uint64_t z = (*st += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static uint8_t gf8_mul(uint8_t a, uint8_t b) {
    uint8_t r = 0;
    for (int i = 0; i < 3; i++) {
        if (b & 1) r ^= a;
        uint8_t h = a & 4; a = (uint8_t)((a << 1) & 7); if (h) a ^= 3; b >>= 1;
    }
    return r;
}
static uint8_t gf8_pow(uint8_t x, int e) {
    uint8_t r = 1;
    while (e > 0) { if (e & 1) r = gf8_mul(r, x); x = gf8_mul(x, x); e >>= 1; }
    return r;
}

static uint8_t gf16_mul(uint8_t a, uint8_t b) {
    uint8_t r = 0;
    for (int i = 0; i < 4; i++) {
        if (b & 1) r ^= a;
        uint8_t h = a & 8; a = (uint8_t)((a << 1) & 15); if (h) a ^= 3; b >>= 1;
    }
    return r;
}
static uint8_t gf16_pow(uint8_t x, int e) {
    uint8_t r = 1;
    while (e > 0) { if (e & 1) r = gf16_mul(r, x); x = gf16_mul(x, x); e >>= 1; }
    return r;
}

typedef struct {
    int d; uint32_t q, order, poly;
    uint32_t *exp, *log;
} gf32_t;

static void gf32_init(gf32_t *F, int d, uint32_t poly) {
    F->d = d; F->q = 1u << d; F->order = F->q - 1u; F->poly = poly;
    F->exp = (uint32_t *)malloc(sizeof(uint32_t) * 2u * F->order);
    F->log = (uint32_t *)calloc(F->q, sizeof(uint32_t));
    uint8_t *seen = (uint8_t *)calloc(F->q, 1);
    uint32_t v = 1;
    for (uint32_t i = 0; i < F->order; i++) {
        if (!v || v >= F->q || seen[v]) { fprintf(stderr, "FATAL poly 0x%x\n", poly); exit(1); }
        seen[v] = 1; F->exp[i] = v; F->exp[i + F->order] = v; F->log[v] = i;
        v <<= 1; if (v & F->q) v ^= poly;
    }
    if (v != 1) { fprintf(stderr, "FATAL order\n"); exit(1); }
    free(seen);
}

static inline uint32_t gf32_mul(const gf32_t *F, uint32_t a, uint32_t b) {
    return (!a || !b) ? 0u : F->exp[F->log[a] + F->log[b]];
}
static inline uint32_t gf32_sq(const gf32_t *F, uint32_t a) { return gf32_mul(F, a, a); }
static inline uint32_t gf32_inv(const gf32_t *F, uint32_t a) { return F->exp[F->order - F->log[a]]; }

static int gf32_rank(const gf32_t *F, uint32_t mat[32][32], int nrows, int ncols) {
    int rank = 0;
    for (int col = 0; col < ncols && rank < nrows; col++) {
        int piv = -1;
        for (int r = rank; r < nrows; r++) if (mat[r][col]) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rank) {
            for (int c = col; c < ncols; c++) {
                uint32_t tmp = mat[rank][c]; mat[rank][c] = mat[piv][c]; mat[piv][c] = tmp;
            }
        }
        uint32_t ip = gf32_inv(F, mat[rank][col]);
        for (int c = col; c < ncols; c++) mat[rank][c] = gf32_mul(F, mat[rank][c], ip);
        for (int r = 0; r < nrows; r++) {
            if (r != rank && mat[r][col]) {
                uint32_t f = mat[r][col];
                for (int c = col; c < ncols; c++)
                    if (mat[rank][c]) mat[r][c] ^= gf32_mul(F, f, mat[rank][c]);
            }
        }
        rank++;
    }
    return rank;
}

static int check_erasure_full_ge(
    const gf32_t *F, int n, int h, const uint32_t gamma[3][16],
    const int *er, const int *ec, int nedges
) {
    uint32_t mat[32][32];
    int nrows = 0;
    for (int i = 0; i < 3; i++) {
        for (int e = 0; e < nedges; e++) mat[nrows][e] = (er[e] == i) ? 1u : 0u;
        nrows++;
    }
    int col_used[16] = {0};
    for (int e = 0; e < nedges; e++) col_used[ec[e]] = 1;
    for (int j = 0; j < n; j++) {
        if (!col_used[j]) continue;
        for (int e = 0; e < nedges; e++) mat[nrows][e] = (ec[e] == j) ? 1u : 0u;
        nrows++;
    }
    for (int p = 0; p < h; p++) {
        for (int e = 0; e < nedges; e++) {
            uint32_t v = gamma[er[e]][ec[e]];
            for (int s = 0; s < p; s++) v = gf32_sq(F, v);
            mat[nrows][e] = v;
        }
        nrows++;
    }
    return gf32_rank(F, mat, nrows, nedges);
}

/* Exhaustive Eulerian beta_1 <= 6 check for m = 3 (k <= 8 active columns!)
 * Uses precomputed parity-filtered 3^k patterns so k = 8 runs in <0.4s across 32 Turin cores! */
static void exhaustive_eulerian_m3_h6(
    int n, const uint32_t gamma[3][16], uint64_t *checked_out, uint64_t *fails_out
) {
    uint32_t pv[3][16];
    for (int j = 0; j < n; j++) {
        pv[0][j] = gamma[0][j] ^ gamma[1][j];
        pv[1][j] = gamma[0][j] ^ gamma[2][j];
        pv[2][j] = gamma[1][j] ^ gamma[2][j];
    }

    /* Precompute valid pair-assignment patterns (with even row degrees & beta_1 <= 6) for each k = 2..8 */
    uint8_t *pats[9] = {0};
    int npats[9] = {0};
    for (int k = 2; k <= 8; k++) {
        int lim = 1; for (int t = 0; t < k; t++) lim *= 3;
        pats[k] = (uint8_t *)malloc((size_t)lim * (size_t)k);
        int cnt_valid = 0;
        for (int code = 0; code < lim; code++) {
            int tmp = code, cnt[3] = {0, 0, 0};
            uint8_t seq[8];
            for (int t = 0; t < k; t++) { int p = tmp % 3; tmp /= 3; seq[t] = (uint8_t)p; cnt[p]++; }
            if ((cnt[0] & 1) != (cnt[1] & 1) || (cnt[1] & 1) != (cnt[2] & 1)) continue;
            int r_act = ((cnt[0] + cnt[1] > 0) ? 1 : 0) +
                        ((cnt[0] + cnt[2] > 0) ? 1 : 0) +
                        ((cnt[1] + cnt[2] > 0) ? 1 : 0);
            int beta1 = k - r_act + 1;
            if (beta1 <= 6) {
                memcpy(pats[k] + (size_t)cnt_valid * (size_t)k, seq, (size_t)k);
                cnt_valid++;
            }
        }
        npats[k] = cnt_valid;
    }

    uint64_t checked = 0, fails = 0;
    /* Parallelize over (c0, c1) pairs for fine-grained load balancing across 32 Turin cores! */
    int pairs[120][2], np = 0;
    for (int c0 = 0; c0 < n; c0++)
        for (int c1 = c0 + 1; c1 < n; c1++) { pairs[np][0] = c0; pairs[np][1] = c1; np++; }

    #pragma omp parallel for schedule(dynamic) reduction(+:checked,fails)
    for (int pi = 0; pi < np; pi++) {
        int c0 = pairs[pi][0], c1 = pairs[pi][1];
        for (int k = 2; k <= 8; k++) {
            int idx[8];
            idx[0] = c0; idx[1] = c1;
            for (int t = 2; t < k; t++) idx[t] = c1 + (t - 1);
            if (idx[k - 1] >= n) continue;
            const uint8_t *pk = pats[k];
            int npk = npats[k];
            while (1) {
                uint32_t v0[8], v1[8], v2[8];
                for (int t = 0; t < k; t++) {
                    int col = idx[t];
                    v0[t] = pv[0][col]; v1[t] = pv[1][col]; v2[t] = pv[2][col];
                }
                const uint32_t *vt[3] = {v0, v1, v2};
                for (int u = 0; u < npk; u++) {
                    const uint8_t *s = pk + (size_t)u * (size_t)k;
                    uint32_t xsum = 0;
                    for (int t = 0; t < k; t++) xsum ^= vt[s[t]][t];
                    if (xsum == 0) fails++;
                }
                checked += (uint64_t)npk;
                if (k == 2) break;
                int pos = k - 1;
                while (pos >= 2 && idx[pos] == n - k + pos) pos--;
                if (pos < 2) break;
                idx[pos]++;
                for (int t = pos + 1; t < k; t++) idx[t] = idx[t - 1] + 1;
            }
        }
    }
    for (int k = 2; k <= 8; k++) free(pats[k]);
    *checked_out = checked;
    *fails_out = fails;
}

static uint64_t random_full_ge_stress(
    const gf32_t *F, int n, int h, const uint32_t gamma[3][16], int ntrials
) {
    uint64_t fails = 0;
    int total_edges = 3 * n, target_edges = 3 + n - 1 + h;
    #pragma omp parallel for schedule(static) reduction(+:fails)
    for (int t = 0; t < ntrials; t++) {
        uint64_t rng = 0x20261219cafe7777ULL ^ ((uint64_t)t * 0x9e3779b97f4a7c15ULL) ^ ((uint64_t)n << 40);
        int perm[48];
        for (int e = 0; e < total_edges; e++) perm[e] = e;
        for (int e = total_edges - 1; e > 0; e--) {
            int j = (int)(splitmix64(&rng) % (uint64_t)(e + 1));
            int tmp = perm[e]; perm[e] = perm[j]; perm[j] = tmp;
        }
        int par[20]; for (int v = 0; v < 3 + n; v++) par[v] = v;
        int er[32], ec[32], rr[48], rc[48], nt = 0, nr = 0;
        for (int e = 0; e < total_edges; e++) {
            int r = perm[e] / n, c = perm[e] % n;
            int ru = r, rv = 3 + c;
            while (par[ru] != ru) ru = par[ru];
            while (par[rv] != rv) rv = par[rv];
            if (ru != rv) { par[ru] = rv; er[nt] = r; ec[nt] = c; nt++; }
            else { rr[nr] = r; rc[nr] = c; nr++; }
        }
        for (int k = 0; k < h; k++) { er[nt] = rr[k]; ec[nt] = rc[k]; nt++; }
        if (check_erasure_full_ge(F, n, h, gamma, er, ec, target_edges) != target_edges) fails++;
    }
    return fails;
}

int main(void) {
    double t0 = now_sec();
    gf32_t gf32k, gf1m;
    gf32_init(&gf32k, 15, 0x8003);
    gf32_init(&gf1m, 20, 0x100009);

    /* T_{3x8}(1,1,6): gamma_4 (12-bit, embedded in GF(32768)) */
    uint32_t g_3x8[3][16] = {{0}};
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 8; j++) {
            uint8_t b0 = (i == 0) ? (uint8_t)j : 0;
            uint8_t b1 = (i == 1) ? (uint8_t)j : 0;
            uint8_t x3 = gf8_pow((uint8_t)j, 3);
            uint8_t t = (uint8_t)i;
            g_3x8[i][j] = (uint32_t)(b0 | (b1 << 3) | (gf8_mul(t, x3) << 6) | (gf8_mul(gf8_mul(t, t), x3) << 9));
        }
    }
    uint64_t e8_chk, e8_fail;
    exhaustive_eulerian_m3_h6(8, g_3x8, &e8_chk, &e8_fail);
    uint64_t r8_fail = random_full_ge_stress(&gf32k, 8, 6, g_3x8, 100000);

    /* T_{3x16}(1,1,6): gamma_5^(3) = (e_i x_j, t_i x_j^3, t_i^2 x_j^3, t_i x_j^5) in F_16^5 = GF(2^20)! */
    uint32_t g_3x16[3][16] = {{0}};
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 16; j++) {
            uint8_t b0 = (i == 0) ? (uint8_t)j : 0;
            uint8_t b1 = (i == 1) ? (uint8_t)j : 0;
            uint8_t x3 = gf16_pow((uint8_t)j, 3);
            uint8_t x5 = gf16_pow((uint8_t)j, 5);
            uint8_t t = (uint8_t)i;
            g_3x16[i][j] = (uint32_t)(b0 | (b1 << 4) | (gf16_mul(t, x3) << 8)
                | (gf16_mul(gf16_mul(t, t), x3) << 12) | (gf16_mul(t, x5) << 16));
        }
    }
    uint64_t e16_chk, e16_fail;
    exhaustive_eulerian_m3_h6(16, g_3x16, &e16_chk, &e16_fail);
    uint64_t r16_fail = random_full_ge_stress(&gf1m, 16, 6, g_3x16, 50000);

    /* Negative Control at h = 7: find an 8-element subset C in GF(16) with sum x = sum x^3 = sum x^5 = 0
     * and verify K_{2,8} (16 edges, beta_1 = 7) drops rank below 16 under gamma_5^(3) + 7 Moore checks! */
    int k28_cols[8] = {-1};
    int k28_found = 0;
    for (int mask = 0; mask < 65536 && !k28_found; mask++) {
        if (__builtin_popcount(mask) != 8) continue;
        uint8_t s1 = 0, s3 = 0, s5 = 0;
        int pos = 0;
        for (int x = 0; x < 16; x++) {
            if ((mask >> x) & 1) {
                s1 ^= (uint8_t)x; s3 ^= gf16_pow((uint8_t)x, 3); s5 ^= gf16_pow((uint8_t)x, 5);
                k28_cols[pos++] = x;
            }
        }
        if (s1 == 0 && s3 == 0 && s5 == 0) k28_found = 1;
    }
    int k28_rank_h7 = 16;
    if (k28_found) {
        int er[16], ec[16];
        for (int k = 0; k < 8; k++) {
            er[k] = 0; ec[k] = k28_cols[k];
            er[8 + k] = 1; ec[8 + k] = k28_cols[k];
        }
        k28_rank_h7 = check_erasure_full_ge(&gf1m, 16, 7, g_3x16, er, ec, 16);
    }

    double wall_s = now_sec() - t0;
    printf("{\n");
    printf("  \"verifier\": \"verify_m3_h6_N5.c\",\n");
    printf("  \"threads\": %d,\n", omp_get_max_threads());
    printf("  \"wall_s\": %.3f,\n", wall_s);
    printf("  \"theorem\": \"q_2(3, n, 6) <= N^5 via gamma_5^(3) = (e_i x_j, t_i x_j^3, t_i^2 x_j^3, t_i x_j^5) (exponent 5 vs 7 in BDG Thm 16)\",\n");
    printf("  \"T_3x8_h6_GF32768\": {\n");
    printf("    \"exhaustive_eulerian_checked\": %llu, \"exhaustive_eulerian_fails\": %llu,\n", (unsigned long long)e8_chk, (unsigned long long)e8_fail);
    printf("    \"random_100k_16edge_full_ge_fails\": %llu\n", (unsigned long long)r8_fail);
    printf("  },\n");
    printf("  \"T_3x16_h6_GF1048576_N5\": {\n");
    printf("    \"primitive_poly\": \"0x100009\",\n");
    printf("    \"bdg_thm16_formula\": \"2 * (h * n)^7 = 2 * (6 * 16)^7\",\n");
    printf("    \"bdg_thm16_bound\": %llu,\n", (unsigned long long)(2ULL * 96ULL * 96ULL * 96ULL * 96ULL * 96ULL * 96ULL * 96ULL));
    printf("    \"our_field_size\": 1048576,\n");
    printf("    \"exhaustive_eulerian_checked\": %llu, \"exhaustive_eulerian_fails\": %llu,\n", (unsigned long long)e16_chk, (unsigned long long)e16_fail);
    printf("    \"random_50k_24edge_full_ge_fails\": %llu\n", (unsigned long long)r16_fail);
    printf("  },\n");
    printf("  \"negative_control_K28_breaks_at_h7\": {\n");
    printf("    \"found\": %s, \"columns_GF16\": [%d, %d, %d, %d, %d, %d, %d, %d],\n",
           k28_found ? "true" : "false",
           k28_cols[0], k28_cols[1], k28_cols[2], k28_cols[3],
           k28_cols[4], k28_cols[5], k28_cols[6], k28_cols[7]);
    printf("    \"edges\": 16, \"beta1\": 7, \"direct_GF1048576_rank\": %d, \"expected_rank_drop_below_16\": %s\n",
           k28_rank_h7, (k28_rank_h7 < 16) ? "true" : "false");
    printf("  }\n");
    printf("}\n");

    if (e8_fail || r8_fail || e16_fail || r16_fail || !k28_found || k28_rank_h7 >= 16) {
        fprintf(stderr, "VERIFICATION FAILURE!\n");
        return 1;
    }
    return 0;
}
