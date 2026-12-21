/*
 * test_and_bench_codec.c
 * Exhaustive Bit-Exact Verification Suite & Anti-DSE Hardware Throughput Benchmark
 * for mr_grid_gf256_codec (GF(256)[0x11b] Multi-Site MR-Grid Erasure Codec).
 *
 * SPDX-License-Identifier: MIT
 *
 * Compile (ARM64 Apple Silicon):
 *   clang -O3 -march=native -pthread -Wall -Wextra mr_grid_gf256_codec.c test_and_bench_codec.c -o test_and_bench_codec
 *
 * Compile (x86-64 Zen 5 / AVX-512 + GFNI):
 *   gcc -O3 -march=native -mgfni -mavx512f -mavx512bw -mavx512vl -pthread -Wall -Wextra mr_grid_gf256_codec.c test_and_bench_codec.c -o test_and_bench_codec
 */

#include "mr_grid_gf256_codec.h"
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

static uint64_t splitmix64(uint64_t *st) {
    uint64_t z = (*st += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static volatile uint64_t g_anti_dse_sink = 0;

static void *alloc_aligned(size_t align, size_t size) {
    void *p = NULL;
    if (posix_memalign(&p, align, size) != 0) return NULL;
    return p;
}

/* ============================================================================
 * PART 1: Exhaustive & Adversarial Bit-Exact Verification Suite
 * ============================================================================ */
typedef struct {
    int m, n, a, h;
} topo_t;

static int run_topology_tests(const topo_t *T, int rand_trials, int *checks_out) {
    mr_grid_ctx_t ctx;
    mr_grid_status_t st = mr_grid_init(&ctx, T->m, T->n, T->a, T->h);
    if (st != MR_GRID_OK) {
        fprintf(stderr, "FAIL: mr_grid_init(%d,%d,%d,%d) returned %d\n", T->m, T->n, T->a, T->h, st);
        return 1;
    }

    const size_t CHUNK = 4117; /* Intentionally unaligned tail (4096 + 21) to test SIMD + scalar tail */
    int ncells = T->m * T->n;
    uint8_t *orig[MR_GRID_MAX_CELLS];
    uint8_t *work[MR_GRID_MAX_CELLS];
    uint64_t rng = 0x20261220cafe0001ULL ^ ((uint64_t)T->m << 24) ^ ((uint64_t)T->n << 16)
                 ^ ((uint64_t)T->a << 8) ^ (uint64_t)T->h;

    for (int i = 0; i < ncells; i++) {
        orig[i] = (uint8_t *)malloc(CHUNK);
        work[i] = (uint8_t *)malloc(CHUNK);
        for (size_t b = 0; b < CHUNK; b++) orig[i][b] = (uint8_t)(splitmix64(&rng) & 0xffu);
    }

    /* Systematic encode + verify codeword */
    if (mr_grid_encode(&ctx, orig, CHUNK) != MR_GRID_OK ||
        mr_grid_verify_codeword(&ctx, (const uint8_t * const *)orig, CHUNK) != MR_GRID_OK) {
        fprintf(stderr, "FAIL: encode/verify failed on T_{%dx%d}(%d,1,%d)\n", T->m, T->n, T->a, T->h);
        return 1;
    }

    int checks = 1, fails = 0;
    uint8_t erased[MR_GRID_MAX_CELLS];
    mr_grid_decode_stats_t dstats;

    /* Helper macro to run one decode test */
    #define RUN_DECODE_TEST(expect_ok, tag) do { \
        for (int _i = 0; _i < ncells; _i++) { \
            if (erased[_i]) memset(work[_i], 0xAA, CHUNK); \
            else memcpy(work[_i], orig[_i], CHUNK); \
        } \
        mr_grid_status_t _rc = mr_grid_decode(&ctx, work, erased, CHUNK, &dstats); \
        checks++; \
        if (expect_ok) { \
            if (_rc != MR_GRID_OK) { \
                fprintf(stderr, "FAIL [%s] T_{%dx%d}(%d,1,%d): decode returned %d\n", tag, T->m, T->n, T->a, T->h, _rc); \
                fails++; \
            } else { \
                for (int _i = 0; _i < ncells; _i++) { \
                    if (memcmp(work[_i], orig[_i], CHUNK) != 0) { \
                        fprintf(stderr, "FAIL [%s] T_{%dx%d}(%d,1,%d): byte mismatch at cell %d\n", tag, T->m, T->n, T->a, T->h, _i); \
                        fails++; break; \
                    } \
                } \
            } \
        } else { \
            if (_rc != MR_GRID_ERR_UNRECOVERABLE) { \
                fprintf(stderr, "FAIL [%s] T_{%dx%d}(%d,1,%d): expected UNRECOVERABLE, got %d\n", tag, T->m, T->n, T->a, T->h, _rc); \
                fails++; \
            } \
        } \
    } while (0)

    /* 1. Every single-drive failure (must use 0 WAN local row repair!) */
    for (int i = 0; i < ncells; i++) {
        memset(erased, 0, (size_t)ncells);
        erased[i] = 1;
        RUN_DECODE_TEST(1, "single_drive");
        if (dstats.local_row_repairs != 1 || dstats.local_col_repairs != 0 || dstats.global_core_repairs != 0) {
            fprintf(stderr, "FAIL [single_drive_wan]: expected 1 local_row_repair only\n");
            fails++;
        }
    }

    /* 2. Full site outage (1 full site for a=1; 2 full sites for a=2) */
    for (int r0 = 0; r0 < T->m; r0++) {
        memset(erased, 0, (size_t)ncells);
        for (int c = 0; c < T->n; c++) erased[r0 * T->n + c] = 1;
        RUN_DECODE_TEST(1, "1_full_site");
        if (T->a == 2) {
            for (int r1 = r0 + 1; r1 < T->m; r1++) {
                memset(erased, 0, (size_t)ncells);
                for (int c = 0; c < T->n; c++) { erased[r0 * T->n + c] = 1; erased[r1 * T->n + c] = 1; }
                RUN_DECODE_TEST(1, "2_full_sites");
            }
        }
    }

    /* 3. Catastrophic cross-site: full a sites down + (h+1) drives in a surviving site.
     *    When a sites are down plus (h+1) drives in 1 surviving site, the core is K_{a+1, h+1}
     *    with exact excess h (recoverable). */
    {
        memset(erased, 0, (size_t)ncells);
        for (int s = 0; s < T->a; s++)
            for (int c = 0; c < T->n; c++) {
                int idx = s * T->n + c;
                if (idx < MR_GRID_MAX_CELLS) erased[idx] = 1;
            }
        for (int c = 0; c < T->h + 1 && c < T->n; c++) {
            int idx = T->a * T->n + c;
            if (idx < MR_GRID_MAX_CELLS) erased[idx] = 1;
        }
        RUN_DECODE_TEST(1, "sites_plus_h1_drives");
        if (dstats.global_core_repairs == 0) {
            fprintf(stderr, "FAIL [sites_plus_h1]: expected global core solve\n");
            fails++;
        }
    }

    /* 4. Adversarial negative control: a full sites + (h+2) drives in surviving site (unrecoverable). */
    if (T->h + 2 <= T->n) {
        memset(erased, 0, (size_t)ncells);
        for (int s = 0; s < T->a; s++)
            for (int c = 0; c < T->n; c++) {
                int idx = s * T->n + c;
                if (idx < MR_GRID_MAX_CELLS) erased[idx] = 1;
            }
        for (int c = 0; c < T->h + 2; c++) {
            int idx = T->a * T->n + c;
            if (idx < MR_GRID_MAX_CELLS) erased[idx] = 1;
        }
        RUN_DECODE_TEST(0, "neg_control_excess_h1");
    }

    /* 5. Random maximal recoverable patterns */
    if (T->a == 1) {
        /* Spanning tree of K_{m,n} + h random extra edges => exact maximal beta_1 = h pattern! */
        for (int t = 0; t < rand_trials; t++) {
            int perm[MR_GRID_MAX_CELLS];
            for (int i = 0; i < ncells; i++) perm[i] = i;
            for (int i = ncells - 1; i > 0; i--) {
                int j = (int)(splitmix64(&rng) % (uint64_t)(i + 1));
                int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
            }
            int par[MR_GRID_MAX_M + MR_GRID_MAX_N];
            for (int v = 0; v < T->m + T->n; v++) par[v] = v;
            memset(erased, 0, (size_t)ncells);
            int extra[MR_GRID_MAX_CELLS], ne = 0;
            for (int i = 0; i < ncells; i++) {
                int r = perm[i] / T->n, c = perm[i] % T->n;
                int ru = r, rv = T->m + c;
                while (par[ru] != ru) ru = par[ru];
                while (par[rv] != rv) rv = par[rv];
                if (ru != rv) { par[ru] = rv; erased[perm[i]] = 1; }
                else extra[ne++] = perm[i];
            }
            for (int q = 0; q < T->h; q++) erased[extra[q]] = 1;
            RUN_DECODE_TEST(1, "rand_maximal_beta_h");
        }
    } else {
        /* a=2, m=4, h=1: random minimal circuits of type (3,2) and (4,3) plus extra peelable erasures */
        for (int t = 0; t < rand_trials; t++) {
            memset(erased, 0, (size_t)ncells);
            if ((t & 1) == 0) {
                /* Type (3,2): 3 rows x 2 cols */
                int om_r = (int)(splitmix64(&rng) % 4);
                int c0 = (int)(splitmix64(&rng) % (uint64_t)T->n);
                int c1 = (int)(splitmix64(&rng) % (uint64_t)(T->n - 1));
                if (c1 >= c0) c1++;
                for (int r = 0; r < 4; r++) if (r != om_r) {
                    erased[r * T->n + c0] = 1;
                    erased[r * T->n + c1] = 1;
                }
            } else {
                /* Type (4,3): 3 cols omitting 3 distinct rows */
                int cols[3];
                cols[0] = (int)(splitmix64(&rng) % (uint64_t)T->n);
                do { cols[1] = (int)(splitmix64(&rng) % (uint64_t)T->n); } while (cols[1] == cols[0]);
                do { cols[2] = (int)(splitmix64(&rng) % (uint64_t)T->n); } while (cols[2] == cols[0] || cols[2] == cols[1]);
                int om[4] = {0, 1, 2, 3};
                for (int i = 3; i > 0; i--) {
                    int j = (int)(splitmix64(&rng) % (uint64_t)(i + 1));
                    int tmp = om[i]; om[i] = om[j]; om[j] = tmp;
                }
                for (int ci = 0; ci < 3; ci++)
                    for (int r = 0; r < 4; r++) if (r != om[ci]) erased[r * T->n + cols[ci]] = 1;
            }
            RUN_DECODE_TEST(1, "rand_a2_circuit");
        }
    }

    #undef RUN_DECODE_TEST

    for (int i = 0; i < ncells; i++) { free(orig[i]); free(work[i]); }
    if (checks_out) *checks_out = checks;
    return fails;
}

/* ============================================================================
 * PART 2: Anti-DSE Hardware Throughput Benchmarks (1T and Multi-Thread)
 * ============================================================================ */
typedef struct {
    const mr_grid_ctx_t *ctx;
    size_t chunk_bytes;
    int reps;
    int mode; /* 0=encode, 1=local_repair, 2=global_repair */
    uint8_t *cells[2][MR_GRID_MAX_CELLS];
    uint8_t er_glob[MR_GRID_MAX_CELLS];
    uint64_t checksum;
} bench_arg_t;

static void *bench_worker(void *vp) {
    bench_arg_t *arg = (bench_arg_t *)vp;
    const mr_grid_ctx_t *ctx = arg->ctx;
    size_t cb = arg->chunk_bytes;
    uint64_t acc = 0;

    for (int r = 0; r < arg->reps; r++) {
        int buf = r & 1;
        /* Mutate 1 data byte per rep so compiler cannot hoist across reps */
        arg->cells[buf][0][r & 4095] ^= (uint8_t)(r + 1);
        if (arg->mode == 0) {
            mr_grid_encode(ctx, arg->cells[buf], cb);
            acc ^= arg->cells[buf][(ctx->m - 1) * ctx->n + (ctx->n - 1)][r & 4095];
            acc ^= arg->cells[buf][ctx->gp_r[0] * ctx->n + ctx->gp_c[0]][(r * 7) & 4095];
        } else if (arg->mode == 1) {
            mr_grid_repair_local_drive(ctx, arg->cells[buf], 0, 0, cb);
            acc ^= arg->cells[buf][0][r & 4095];
        } else {
            mr_grid_decode(ctx, arg->cells[buf], arg->er_glob, cb, NULL);
            acc ^= arg->cells[buf][0][r & 4095];
            acc ^= arg->cells[buf][ctx->n + 1][(r * 3) & 4095];
        }
    }
    arg->checksum = acc;
    return NULL;
}

static double run_bench(const mr_grid_ctx_t *ctx, int nthreads, int reps_per_thread,
                        size_t chunk_bytes, int mode, double bytes_per_op) {
    pthread_t th[32];
    bench_arg_t args[32];
    if (nthreads > 32) nthreads = 32;
    int ncells = ctx->m * ctx->n;

    /* Pre-allocate and pre-touch all rotating stripe buffers BEFORE starting timer */
    for (int t = 0; t < nthreads; t++) {
        args[t].ctx = ctx; args[t].chunk_bytes = chunk_bytes;
        args[t].reps = reps_per_thread; args[t].mode = mode;
        args[t].checksum = 0;
        memset(args[t].er_glob, 0, (size_t)ncells);
        if (ctx->a == 1) {
            args[t].er_glob[0 * ctx->n + 0] = 1; args[t].er_glob[0 * ctx->n + 1] = 1;
            args[t].er_glob[1 * ctx->n + 0] = 1; args[t].er_glob[1 * ctx->n + 1] = 1;
        } else {
            args[t].er_glob[0 * ctx->n + 0] = 1; args[t].er_glob[0 * ctx->n + 1] = 1;
            args[t].er_glob[1 * ctx->n + 0] = 1; args[t].er_glob[1 * ctx->n + 1] = 1;
            args[t].er_glob[2 * ctx->n + 0] = 1; args[t].er_glob[2 * ctx->n + 1] = 1;
        }
        uint64_t seed = 0x12345678ULL + (uint64_t)t * 101;
        for (int b = 0; b < 2; b++) {
            for (int i = 0; i < ncells; i++) {
                args[t].cells[b][i] = (uint8_t *)alloc_aligned(64, chunk_bytes);
                memset(args[t].cells[b][i], (int)((seed + (uint64_t)b * 37 + (uint64_t)i * 13) & 0xff), chunk_bytes);
            }
            mr_grid_encode(ctx, args[t].cells[b], chunk_bytes);
        }
    }

    double t0 = now_sec();
    if (nthreads == 1) {
        bench_worker(&args[0]);
    } else {
        for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, bench_worker, &args[t]);
        for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);
    }
    double dt = now_sec() - t0;

    uint64_t sink = 0;
    for (int t = 0; t < nthreads; t++) {
        sink ^= args[t].checksum;
        for (int b = 0; b < 2; b++)
            for (int i = 0; i < ncells; i++) free(args[t].cells[b][i]);
    }
    g_anti_dse_sink ^= sink;
    double total_gb = ((double)nthreads * (double)reps_per_thread * bytes_per_op) / 1e9;
    return total_gb / dt;
}

int main(int argc, char **argv) {
    int verify_only = 0;
    int mt_threads = 8;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--verify-only") == 0) {
            verify_only = 1;
        } else {
            mt_threads = atoi(argv[i]);
            if (mt_threads < 1) mt_threads = 1;
        }
    }
    printf("=== MR-GRID GF(256)[0x11b] CODEC VERIFICATION & BENCHMARK ===\n");
    printf("Active SIMD Backend: %s | MT Threads: %d\n\n", mr_grid_simd_backend(), mt_threads);

    /* 1. Exhaustive + Randomized Bit-Exact Verification across all 30 operator presets */
    const topo_t presets[] = {
        /* 3-site h=1 */
        {3, 4, 1, 1}, {3, 6, 1, 1}, {3, 8, 1, 1}, {3, 10, 1, 1}, {3, 12, 1, 1},
        {3, 16, 1, 1}, {3, 20, 1, 1}, {3, 24, 1, 1}, {3, 32, 1, 1},
        /* 3-site h=2 */
        {3, 4, 1, 2}, {3, 6, 1, 2}, {3, 8, 1, 2}, {3, 10, 1, 2}, {3, 12, 1, 2},
        {3, 16, 1, 2}, {3, 17, 1, 2},
        /* 4-site h=1 */
        {4, 4, 1, 1}, {4, 6, 1, 1}, {4, 8, 1, 1}, {4, 10, 1, 1}, {4, 12, 1, 1}, {4, 16, 1, 1},
        /* 4-site a=2 (2-site tolerant) */
        {4, 4, 2, 1}, {4, 6, 2, 1}, {4, 8, 2, 1}, {4, 10, 2, 1}, {4, 12, 2, 1}, {4, 16, 2, 1},
        /* 5-site h=1 */
        {5, 4, 1, 1}, {5, 6, 1, 1}
    };
    int npresets = (int)(sizeof(presets) / sizeof(presets[0]));
    int total_checks = 0, total_fails = 0;
    double t_ver0 = now_sec();
    for (int i = 0; i < npresets; i++) {
        int c = 0;
        int f = run_topology_tests(&presets[i], 60, &c);
        total_checks += c;
        total_fails += f;
    }
    printf("[BIT-EXACT TEST SUITE] %d / %d operator presets PASSED | %d recovery/neg-control checks | %d fails (%.2f s)\n\n",
           total_fails == 0 ? npresets : -1, npresets, total_checks, total_fails, now_sec() - t_ver0);
    if (total_fails != 0) return 1;
    if (verify_only) return 0;

    /* 2. Hardware Throughput Benchmarks (1 MiB chunks, anti-DSE rotating stripes) */
    const topo_t bench_topos[] = {
        {3, 12, 1, 1},
        {3, 12, 1, 2},
        {3, 16, 1, 1},
        {3, 32, 1, 1},
        {4, 12, 1, 1},
        {4, 12, 2, 1},
        {4, 16, 2, 1}
    };
    int nb = (int)(sizeof(bench_topos) / sizeof(bench_topos[0]));
    const size_t CHUNK = 1024 * 1024; /* 1 MiB per drive chunk */

    printf("%-16s | %4s | %6s | %11s | %11s | %13s | %13s | %11s\n",
           "Topology", "K/N", "OH", "Enc 1T GB/s", "Enc MT GB/s",
           "LocRep 1T out", "LocRep 1T rd", "GlobMR 1T");
    printf("-------------------------------------------------------------------------------------------------------------\n");
    for (int i = 0; i < nb; i++) {
        mr_grid_ctx_t ctx;
        mr_grid_init(&ctx, bench_topos[i].m, bench_topos[i].n, bench_topos[i].a, bench_topos[i].h);
        int N = ctx.m * ctx.n;
        double logical_bytes = (double)ctx.k * (double)CHUNK;
        double enc_1t = run_bench(&ctx, 1, 20, CHUNK, 0, logical_bytes);
        double enc_mt = run_bench(&ctx, mt_threads, 16, CHUNK, 0, logical_bytes);
        double loc_out_1t = run_bench(&ctx, 1, 60, CHUNK, 1, (double)CHUNK);
        double loc_rd_1t = loc_out_1t * (double)(ctx.n - 1);
        double core_cells = (ctx.a == 1) ? 4.0 : 6.0;
        double glob_1t = run_bench(&ctx, 1, 15, CHUNK, 2, core_cells * (double)CHUNK);

        char name[32];
        snprintf(name, sizeof(name), "T_{%dx%d}(%d,1,%d)", ctx.m, ctx.n, ctx.a, ctx.h);
        printf("%-16s | %2d/%-2d | %.3fx | %11.2f | %11.2f | %10.2f GB/s | %10.2f GB/s | %8.2f GB/s\n",
               name, ctx.k, N, (double)N / (double)ctx.k,
               enc_1t, enc_mt, loc_out_1t, loc_rd_1t, glob_1t);
    }
    printf("\nAnti-DSE volatile checksum: 0x%016llx\n", (unsigned long long)g_anti_dse_sink);
    return 0;
}
