/*
 * verify_t6_eq_16.c
 *
 * Zero-dependency, exact, lossless C99 verifier proving:
 *   1. t(4) = 6 in F_2^4 (GF(16)):  exact normalized counts [1, 16, 6, 2, 0]
 *   2. t(5) = 7 in F_2^5 (GF(32)):  exact normalized counts [1, 352, 20166, 148418, 43680, 0]
 *   3. t(6) = 16 in F_2^6 (GF(64)):
 *      - Lower bound: explicit size-16 AG(3,4) cap witness verified on all 3,720 simple cycles.
 *      - Upper bound (t(6) < 17):
 *        Suppose a size-17 tricolored sum-free set S exists in F_2^6.
 *        Each of the 63 nonzero linear functionals f : F_2^6 -> F_2 partitions S into
 *        4 classes (f(x), f(y), f(z)) in {000, 011, 101, 110}, each an affine copy of
 *        a TCSF in F_2^5 and hence of size <= t(5) = 7.
 *        For every pair of distinct triples (x1,y1,z1) != (x2,y2,z2) in S, the differences
 *        x1^x2 and y1^y2 are nonzero and distinct (since z1^z2 != 0), so span(x1^x2, y1^y2)
 *        has dimension 2 and exactly 2^(6-2) - 1 = 15 nonzero functionals put the pair
 *        in the same class. Hence
 *            sum_{f != 0} sum_{r=1}^4 C(n_r(f), 2) = 15 * C(17, 2) = 2040.
 *        By averaging, some f* satisfies sum_r C(n_r(f*), 2) >= ceil(2040 / 63) = 33,
 *        forcing max_r n_r(f*) in {6, 7} (only 14 sorted partitions of 17 with parts <= 7
 *        satisfy the inequality).
 *        Translating the largest class to class 000 with (0,0,0) in it and applying GL(5,2)
 *        to map the first three triples to {(0,0,0), (1,2,3), (4,8,12)} (100% lossless since
 *        x1, y1, x2, y2 are always F_2-linearly independent, and every subsequent triple has
 *        x >= 5 > 4), the base class M is one of the 148,418 size-6 or 43,680 size-7
 *        normalized TCSFs in F_2^5 enumerated in Part 2.
 *        For the other three classes (011, 101, 110), their coordinates lying in ker(f*) = F_2^5
 *        must form distinct-element subsets A_0 <= F_0 = F_2^5 \ (P_1 ^ P_2),
 *        A_1 <= F_1 = F_2^5 \ (P_0 ^ P_2), A_2 <= F_2 = F_2^5 \ (P_0 ^ P_1),
 *        and cross-class TCSF forbids A_j from intersecting A_i ^ P_k (for {i,j,k}={0,1,2}).
 *        Exhaustively testing all 148,418 size-6 and 43,680 size-7 base matchings across
 *        all 14 valid class-size patterns and all 6 color permutations yields 0 survivors!
 *      - Positive sanity control: running the exact same necessary obstruction filter at
 *        target size N = 16 (threshold ceil(15*C(16,2)/63) = 29, min largest class size 5
 *        via partition (5,5,5,1)) DOES find survivors across sizes {5,6,7} (29,766 inclusive;
 *        9,600 restricted to sizes {6,7}).
 *
 * Compile & run:
 *   cc -O3 -Wall -Wextra -Werror verify_t6_eq_16.c -o verify_t6_eq_16
 *   ./verify_t6_eq_16
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static inline int popcnt32(uint32_t x) {
    return __builtin_popcount(x);
}

static inline int ctz32(uint32_t x) {
    return __builtin_ctz(x);
}

typedef struct {
    int t, a, b, c;
    int pairs;
} Pattern;

static int build_patterns(int target_n, Pattern *out, int max_out) {
    int rhs = 15 * (target_n * (target_n - 1) / 2);
    int cnt = 0;
    for (int t = 7; t >= 0; t--) {
        for (int a = t; a >= 0; a--) {
            for (int b = a; b >= 0; b--) {
                int c = target_n - t - a - b;
                if (c < 0 || c > b) continue;
                int pairs = t * (t - 1) / 2 + a * (a - 1) / 2 +
                            b * (b - 1) / 2 + c * (c - 1) / 2;
                if (63 * pairs >= rhs) {
                    if (cnt < max_out) {
                        out[cnt].t = t;
                        out[cnt].a = a;
                        out[cnt].b = b;
                        out[cnt].c = c;
                        out[cnt].pairs = pairs;
                    }
                    cnt++;
                }
            }
        }
    }
    return cnt;
}

typedef struct {
    int a_need, b_need, c_need;
    int n_cand;
    uint32_t kill_j[32];
    uint32_t kill_k[32];
} SubsetCtx;

static int find_compatible_subset(const SubsetCtx *sc, int idx, int chosen,
                                  uint32_t rem_j, uint32_t rem_k) {
    if (chosen == sc->a_need) {
        return 1;
    }
    if (sc->n_cand - idx < sc->a_need - chosen) return 0;
    for (int p = idx; p <= sc->n_cand - (sc->a_need - chosen); p++) {
        uint32_t nj = rem_j & ~sc->kill_j[p];
        if (popcnt32(nj) < sc->b_need) continue;
        uint32_t nk = rem_k & ~sc->kill_k[p];
        if (popcnt32(nk) < sc->c_need) continue;
        if (find_compatible_subset(sc, p + 1, chosen + 1, nj, nk)) return 1;
    }
    return 0;
}

static const int PERMS6[6][3] = {
    {0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}
};

static int survives_target(int target_n, int k,
                           const uint8_t P[3][8], const uint32_t F[3],
                           const Pattern *pats, int npats) {
    int fcnt[3] = {popcnt32(F[0]), popcnt32(F[1]), popcnt32(F[2])};
    int sum_f = fcnt[0] + fcnt[1] + fcnt[2];
    if (sum_f < target_n - k) return 0;

    for (int pi = 0; pi < npats; pi++) {
        if (pats[pi].t != k) continue;
        int a = pats[pi].a;
        int b = pats[pi].b;
        int c = pats[pi].c;
        for (int perm = 0; perm < 6; perm++) {
            int ci = PERMS6[perm][0];
            int cj = PERMS6[perm][1];
            int ck = PERMS6[perm][2];
            if (fcnt[ci] < a || fcnt[cj] < b || fcnt[ck] < c) continue;

            SubsetCtx sc;
            sc.a_need = a;
            sc.b_need = b;
            sc.c_need = c;
            sc.n_cand = 0;

            uint32_t m = F[ci];
            while (m) {
                int u = ctz32(m);
                m &= m - 1u;
                uint32_t kj = 0, kk = 0;
                for (int r = 0; r < k; r++) {
                    kj |= 1u << (u ^ P[ck][r]);
                    kk |= 1u << (u ^ P[cj][r]);
                }
                sc.kill_j[sc.n_cand] = kj;
                sc.kill_k[sc.n_cand] = kk;
                sc.n_cand++;
            }
            if (find_compatible_subset(&sc, 0, 0, F[cj], F[ck])) {
                return 1;
            }
        }
    }
    return 0;
}

typedef struct {
    int q;
    uint32_t full_mask;
    uint64_t counts[10];
    uint8_t P[3][8];
    /* For d=5 obstruction check of t(6) < 17 and sanity check at N=16 */
    int check_t6;
    Pattern pats17[32];
    int npats17;
    uint64_t checked_k5;
    uint64_t checked_k6;
    uint64_t checked_k7;
    uint64_t survivors_n17;
    Pattern pats16[32];
    int npats16;
    uint64_t survivors_n16_control;
    uint64_t survivors_n16_k5;
    uint64_t survivors_n16_k67;
} EnumCtx;

static void dfs_enum(EnumCtx *ctx, int k, int last_a,
                     uint32_t forb_x, uint32_t forb_y, uint32_t forb_z) {
    ctx->counts[k]++;

    uint32_t fx = ctx->full_mask & ~forb_x;
    uint32_t fy = ctx->full_mask & ~forb_y;
    uint32_t fz = ctx->full_mask & ~forb_z;

    if (ctx->check_t6 && k >= 5) {
        uint32_t F[3] = {fx, fy, fz};
        if (k == 5) ctx->checked_k5++;
        if (k == 6) ctx->checked_k6++;
        if (k == 7) ctx->checked_k7++;
        if (k >= 6 && survives_target(17, k, ctx->P, F, ctx->pats17, ctx->npats17)) {
            ctx->survivors_n17++;
        }
        if (survives_target(16, k, ctx->P, F, ctx->pats16, ctx->npats16)) {
            ctx->survivors_n16_control++;
            if (k == 5) {
                ctx->survivors_n16_k5++;
            } else {
                ctx->survivors_n16_k67++;
            }
        }
    }

    if (k >= 8) return;

    /* Enumerate next triple (a, b, c=a^b) with a > last_a */
    uint32_t cand_a = fx & ~((last_a >= 31) ? 0xFFFFFFFFu : ((1u << (last_a + 1)) - 1u));
    while (cand_a) {
        int a = ctz32(cand_a);
        cand_a &= cand_a - 1u;

        uint32_t cand_b = fy;
        while (cand_b) {
            int b = ctz32(cand_b);
            cand_b &= cand_b - 1u;
            int c = a ^ b;
            if (!((fz >> c) & 1u)) continue;

            uint32_t nfx = forb_x | (1u << a);
            uint32_t nfy = forb_y | (1u << b);
            uint32_t nfz = forb_z | (1u << c);
            for (int r = 0; r < k; r++) {
                uint8_t xr = ctx->P[0][r];
                uint8_t yr = ctx->P[1][r];
                uint8_t zr = ctx->P[2][r];
                nfx |= (1u << (b ^ zr)) | (1u << (yr ^ c));
                nfy |= (1u << (c ^ xr)) | (1u << (zr ^ a));
                nfz |= (1u << (a ^ yr)) | (1u << (xr ^ b));
            }
            ctx->P[0][k] = (uint8_t)a;
            ctx->P[1][k] = (uint8_t)b;
            ctx->P[2][k] = (uint8_t)c;
            dfs_enum(ctx, k + 1, a, nfx, nfy, nfz);
        }
    }
}

static void run_enum(EnumCtx *ctx, int d, int check_t6) {
    memset(ctx, 0, sizeof(*ctx));
    ctx->q = 1 << d;
    ctx->full_mask = (ctx->q == 32) ? 0xFFFFFFFFu : ((1u << ctx->q) - 1u);
    ctx->check_t6 = check_t6;
    if (check_t6) {
        ctx->npats17 = build_patterns(17, ctx->pats17, 32);
        ctx->npats16 = build_patterns(16, ctx->pats16, 32);
    }

    /* Seed normalized base T = [(0,0,0), (1,2,3), (4,8,12)] */
    const uint8_t init_x[3] = {0, 1, 4};
    const uint8_t init_y[3] = {0, 2, 8};
    const uint8_t init_z[3] = {0, 3, 12};
    uint32_t fx = 0, fy = 0, fz = 0;
    for (int i = 0; i < 3; i++) {
        ctx->P[0][i] = init_x[i];
        ctx->P[1][i] = init_y[i];
        ctx->P[2][i] = init_z[i];
    }
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            fx |= 1u << (init_y[i] ^ init_z[j]);
            fy |= 1u << (init_z[i] ^ init_x[j]);
            fz |= 1u << (init_x[i] ^ init_y[j]);
        }
    }
    dfs_enum(ctx, 3, 4, fx, fy, fz);
}

static int verify_size16_witness_gf64(uint64_t *out_cycles) {
    static const uint8_t X[16] = {
        0, 4, 8, 12, 16, 21, 26, 31, 32, 38, 43, 45, 48, 55, 57, 62
    };
    static const uint8_t Y[16] = {
        0, 14, 5, 11, 50, 63, 54, 59, 17, 30, 22, 25, 35, 47, 37, 41
    };
    uint8_t Z[16];
    for (int i = 0; i < 16; i++) {
        if (X[i] >= 64 || Y[i] >= 64) return 0;
        Z[i] = X[i] ^ Y[i];
    }
    uint64_t cyc = 0;
    /* All 4-cycles */
    for (int i = 0; i < 16; i++) {
        for (int j = i + 1; j < 16; j++) {
            cyc += 3;
            if ((X[i] ^ X[j]) == 0) return 0;
            if ((Y[i] ^ Y[j]) == 0) return 0;
            if ((Z[i] ^ Z[j]) == 0) return 0;
        }
    }
    /* All 6-cycles */
    for (int i = 0; i < 16; i++) {
        for (int j = 0; j < 16; j++) {
            if (j == i) continue;
            for (int k = 0; k < 16; k++) {
                if (k == i || k == j) continue;
                cyc++;
                if ((X[i] ^ Y[j] ^ Z[k]) == 0) return 0;
            }
        }
    }
    *out_cycles = cyc;
    return 1;
}

static double now_s(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

int main(void) {
    double t0 = now_s();

    uint64_t witness_cycles = 0;
    int witness_ok = verify_size16_witness_gf64(&witness_cycles);
    if (!witness_ok || witness_cycles != 3720) {
        fprintf(stderr, "FATAL: size-16 GF(64) witness verification failed!\n");
        return 1;
    }

    EnumCtx c4, c5;
    run_enum(&c4, 4, 0);
    run_enum(&c5, 5, 1);
    double wall = now_s() - t0;

    /* Sanity assertions on exact counts and zero survivors */
    int min_t17 = 99;
    for (int i = 0; i < c5.npats17; i++) {
        if (c5.pats17[i].t < min_t17) min_t17 = c5.pats17[i].t;
    }
    int min_t16 = 99;
    for (int i = 0; i < c5.npats16; i++) {
        if (c5.pats16[i].t < min_t16) min_t16 = c5.pats16[i].t;
    }
    if (c4.counts[6] != 2 || c4.counts[7] != 0) {
        fprintf(stderr, "FATAL: unexpected F_2^4 counts!\n");
        return 1;
    }
    if (c5.counts[5] != 20166 || c5.counts[6] != 148418 || c5.counts[7] != 43680 || c5.counts[8] != 0) {
        fprintf(stderr, "FATAL: unexpected F_2^5 counts!\n");
        return 1;
    }
    if (min_t17 != 6) {
        fprintf(stderr, "FATAL: expected min_t17 == 6, got %d!\n", min_t17);
        return 1;
    }
    if (min_t16 != 5) {
        fprintf(stderr, "FATAL: expected min_t16 == 5, got %d!\n", min_t16);
        return 1;
    }
    if (c5.survivors_n17 != 0) {
        fprintf(stderr, "FATAL: found %llu survivors for N=17!\n",
                (unsigned long long)c5.survivors_n17);
        return 1;
    }
    if (c5.survivors_n16_control == 0 || c5.survivors_n16_k67 == 0) {
        fprintf(stderr, "FATAL: positive sanity control at N=16 found 0 survivors!\n");
        return 1;
    }

    printf("{\n");
    printf("  \"theorem\": \"Exact t(6) = 16 in F_2^6 (GF(64)) -> q_min^(2)(3, 20, 1, 1, 1) = 128\",\n");
    printf("  \"verifier\": \"verify_t6_eq_16.c (zero-dependency C99 exact enumeration + 63-functional hyperplane obstruction)\",\n");
    printf("  \"wall_s\": %.4f,\n", wall);
    printf("  \"lower_bound_witness\": {\n");
    printf("    \"d\": 6,\n");
    printf("    \"q\": 64,\n");
    printf("    \"size\": 16,\n");
    printf("    \"construction\": \"AG(3,4) 16-cap\",\n");
    printf("    \"simple_cycles_verified\": %llu,\n", (unsigned long long)witness_cycles);
    printf("    \"all_cycles_nonzero\": true,\n");
    printf("    \"X\": [0, 4, 8, 12, 16, 21, 26, 31, 32, 38, 43, 45, 48, 55, 57, 62],\n");
    printf("    \"Y\": [0, 14, 5, 11, 50, 63, 54, 59, 17, 30, 22, 25, 35, 47, 37, 41]\n");
    printf("  },\n");
    printf("  \"exact_subspace_classification\": {\n");
    printf("    \"F2_4_normalized_counts\": {\"3\": %llu, \"4\": %llu, \"5\": %llu, \"6\": %llu, \"7\": %llu},\n",
           (unsigned long long)c4.counts[3], (unsigned long long)c4.counts[4],
           (unsigned long long)c4.counts[5], (unsigned long long)c4.counts[6],
           (unsigned long long)c4.counts[7]);
    printf("    \"t4_exact\": 6,\n");
    printf("    \"F2_5_normalized_counts\": {\"3\": %llu, \"4\": %llu, \"5\": %llu, \"6\": %llu, \"7\": %llu, \"8\": %llu},\n",
           (unsigned long long)c5.counts[3], (unsigned long long)c5.counts[4],
           (unsigned long long)c5.counts[5], (unsigned long long)c5.counts[6],
           (unsigned long long)c5.counts[7], (unsigned long long)c5.counts[8]);
    printf("    \"t5_exact\": 7\n");
    printf("  },\n");
    printf("  \"hyperplane_obstruction_n17\": {\n");
    printf("    \"nonzero_functionals\": 63,\n");
    printf("    \"same_class_functionals_per_pair\": 15,\n");
    printf("    \"double_count_total_pairs\": 2040,\n");
    printf("    \"pigeonhole_min_pairs_per_functional\": 33,\n");
    printf("    \"min_largest_class_size\": %d,\n", min_t17);
    printf("    \"valid_class_size_patterns_count\": %d,\n", c5.npats17);
    printf("    \"valid_class_size_patterns\": [");
    for (int i = 0; i < c5.npats17; i++) {
        printf("%s[%d,%d,%d,%d]", i ? ", " : "",
               c5.pats17[i].t, c5.pats17[i].a, c5.pats17[i].b, c5.pats17[i].c);
    }
    printf("],\n");
    printf("    \"base_matchings_checked_size6\": %llu,\n", (unsigned long long)c5.checked_k6);
    printf("    \"base_matchings_checked_size7\": %llu,\n", (unsigned long long)c5.checked_k7);
    printf("    \"total_base_matchings_checked\": %llu,\n",
           (unsigned long long)(c5.checked_k6 + c5.checked_k7));
    printf("    \"surviving_size17_configurations\": %llu,\n",
           (unsigned long long)c5.survivors_n17);
    printf("    \"t6_exact\": 16\n");
    printf("  },\n");
    printf("  \"positive_sanity_control_n16\": {\n");
    printf("    \"double_count_total_pairs\": 1800,\n");
    printf("    \"pigeonhole_min_pairs_per_functional\": 29,\n");
    printf("    \"min_largest_class_size\": %d,\n", min_t16);
    printf("    \"valid_class_size_patterns_count\": %d,\n", c5.npats16);
    printf("    \"valid_class_size_patterns\": [");
    for (int i = 0; i < c5.npats16; i++) {
        printf("%s[%d,%d,%d,%d]", i ? ", " : "",
               c5.pats16[i].t, c5.pats16[i].a, c5.pats16[i].b, c5.pats16[i].c);
    }
    printf("],\n");
    printf("    \"base_matchings_checked_size5\": %llu,\n", (unsigned long long)c5.checked_k5);
    printf("    \"base_matchings_checked_size6\": %llu,\n", (unsigned long long)c5.checked_k6);
    printf("    \"base_matchings_checked_size7\": %llu,\n", (unsigned long long)c5.checked_k7);
    printf("    \"total_base_matchings_checked\": %llu,\n",
           (unsigned long long)(c5.checked_k5 + c5.checked_k6 + c5.checked_k7));
    printf("    \"surviving_size16_configurations_size5\": %llu,\n",
           (unsigned long long)c5.survivors_n16_k5);
    printf("    \"surviving_size16_configurations_sizes6_7\": %llu,\n",
           (unsigned long long)c5.survivors_n16_k67);
    printf("    \"surviving_size16_configurations\": %llu\n",
           (unsigned long long)c5.survivors_n16_control);
    printf("  }\n");
    printf("}\n");
    return 0;
}
