/*
 * bench_bakeoff_rsrepair.c — Same-Box Head-to-Head Bakeoff:
 *   libtrace_repair.h (AVX-512 GFNI / ARM64 NEON Split-Slice)
 *   vs. vignesh07/rs-repair (lib/rsrepair.c AVX-512 GFNI Bit-Plane / Portable)
 *   vs. Full-Symbol GF(256) SIMD Baseline
 *
 * Benchmarks matched 16 MiB shards on ISA-L Cauchy RS(14,10) [50b] and RS(16,12) [57b]
 * (plus RS(20,16) [84b], where rsrepair.c reports unsupported) at 1T and MT (8T Zen 5 / 10T M4 Pro),
 * 30 trials each, reporting mean +/- SD, p50, p99.
 */

#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define LIBTRACE_REPAIR_IMPLEMENTATION
#include "libtrace_repair.h"
#include "rsrepair.h"

static volatile uint64_t g_sink = 0;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static void *alloc64(size_t sz) {
    void *p = NULL;
    if (posix_memalign(&p, 64, sz ? sz : 64) != 0) { perror("posix_memalign"); exit(1); }
    memset(p, 0, sz ? sz : 64);
    return p;
}

typedef struct {
    double mean_ms, std_ms, p50_ms, p99_ms;
    double mean_gbps, std_gbps, p50_gbps, p99_gbps;
} Stats;

static int cmp_dbl(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static Stats calc_stats(const double *ms, int n, double bytes) {
    Stats s; memset(&s, 0, sizeof(s));
    double *cp = (double *)malloc((size_t)n * sizeof(double));
    memcpy(cp, ms, (size_t)n * sizeof(double));
    qsort(cp, (size_t)n, sizeof(double), cmp_dbl);

    double sum = 0, gsum = 0;
    for (int i = 0; i < n; i++) { sum += ms[i]; gsum += bytes / (ms[i] * 1e6); }
    s.mean_ms = sum / n; s.mean_gbps = gsum / n;
    double v = 0, gv = 0;
    for (int i = 0; i < n; i++) {
        double d = ms[i] - s.mean_ms; v += d * d;
        double g = bytes / (ms[i] * 1e6) - s.mean_gbps; gv += g * g;
    }
    s.std_ms = (n > 1) ? sqrt(v / (n - 1)) : 0.0;
    s.std_gbps = (n > 1) ? sqrt(gv / (n - 1)) : 0.0;
    s.p50_ms = cp[n / 2];
    int p99i = (int)ceil(0.99 * n) - 1;
    if (p99i < 0) p99i = 0;
    if (p99i >= n) p99i = n - 1;
    s.p99_ms = cp[p99i];
    s.p50_gbps = bytes / (s.p50_ms * 1e6);
    s.p99_gbps = bytes / (s.p99_ms * 1e6);
    free(cp);
    return s;
}

/* Encode exact Intel ISA-L Cauchy RS(n, k) over GF(256)[0x11d]: parity[i] = sum_j (1/((k+i)^j)) * data[j] */
static void encode_isal_cauchy(int n, int k, uint8_t **shards, size_t L, uint64_t seed) {
    int r = n - k;
    uint64_t rng = seed;
    for (int j = 0; j < k; j++) {
        for (size_t i = 0; i < L; i++) {
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            shards[j][i] = (uint8_t)(rng & 0xffu);
        }
    }
    for (int p = 0; p < r; p++) {
        memset(shards[k + p], 0, L);
        for (int j = 0; j < k; j++) {
            uint8_t c = ltr_gf_inv((uint8_t)((k + p) ^ j));
            for (size_t i = 0; i < L; i++) shards[k + p][i] ^= ltr_gf_mul(c, shards[j][i]);
        }
    }
}

/* Solve full-symbol reconstruction coefficients for failed node 0 using nodes 1..k */
static void solve_rs_fullsym_node0(int n, int k, uint8_t *coeffs_1_to_k) {
    /* H = [P | I_r], P[p][j] = 1/((k+p)^j); we have 1 parity row p=0:
       H[0][0]*c[0] + sum_{j=1..k-1} H[0][j]*c[j] + c[k] = 0!
       So c[0] = (1/H[0][0]) * (sum_{j=1..k-1} H[0][j]*c[j] + c[k])! */
    (void)n;
    uint8_t inv0 = ltr_gf_inv(ltr_gf_inv((uint8_t)(k ^ 0))); /* = k */
    for (int j = 1; j < k; j++) {
        coeffs_1_to_k[j - 1] = ltr_gf_mul(inv0, ltr_gf_inv((uint8_t)(k ^ j)));
    }
    coeffs_1_to_k[k - 1] = inv0;
}

/* Convert an rsr_plan directly into an equivalent ltr_repair_plan_t (exact same math!) */
static void convert_rsr_to_ltr(const rsr_plan *rp, ltr_repair_plan_t *lp) {
    memset(lp, 0, sizeof(*lp));
    lp->n_shards = rp->n;
    lp->target = rp->failed;
    lp->total_bits = rp->total_bits;

    /* Invert map beta -> dot_mask(beta) once over GF(256) */
    uint8_t mask_to_beta[256];
    memset(mask_to_beta, 0, sizeof(mask_to_beta));
    for (int beta = 0; beta < 256; beta++) {
        uint8_t m = 0;
        for (int bit = 0; bit < 8; bit++) {
            if (ltr_gf_trace(ltr_gf_mul((uint8_t)beta, (uint8_t)(1u << bit)))) m |= (uint8_t)(1u << bit);
        }
        mask_to_beta[m] = (uint8_t)beta;
    }

    for (int j = 0; j < rp->n; j++) {
        int b = rp->bits[j];
        lp->b_bits[j] = (uint8_t)b;
        uint8_t betas[8] = {0}, weights[8] = {0};
        for (int s = 0; s < b; s++) {
            betas[s] = mask_to_beta[rp->hmask[j][s]];
            uint8_t w = 0;
            for (int bit = 0; bit < 8; bit++) {
                if ((rp->dmask[j][s] >> bit) & 1u) w ^= rp->fin[bit];
            }
            weights[s] = w;
        }
        ltr_build_helper_table(&lp->helpers[j], b, betas, weights);
    }
}

typedef void (*slice_fn_t)(const void *ctx, size_t b0, size_t b1);
typedef struct { slice_fn_t fn; const void *ctx; size_t b0, b1; } SliceJob;
static void *slice_worker(void *arg) { SliceJob *j = (SliceJob *)arg; j->fn(j->ctx, j->b0, j->b1); return NULL; }

static void run_par(int nt, slice_fn_t fn, const void *ctx, size_t nblks) {
    if (nt <= 1) { fn(ctx, 0, nblks); return; }
    pthread_t th[32]; SliceJob jobs[32];
    if (nt > 32) nt = 32;
    for (int t = 0; t < nt; t++) {
        jobs[t].fn = fn; jobs[t].ctx = ctx;
        jobs[t].b0 = (nblks * (size_t)t) / (size_t)nt;
        jobs[t].b1 = (nblks * (size_t)(t + 1)) / (size_t)nt;
        pthread_create(&th[t], NULL, slice_worker, &jobs[t]);
    }
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
}

static Stats bench_fn(int nt, int trials, slice_fn_t fn, const void *ctx, size_t nblks, double bytes, const uint8_t *sink) {
    double *ms = (double *)malloc((size_t)trials * sizeof(double));
    run_par(nt, fn, ctx, nblks);
    run_par(nt, fn, ctx, nblks);
    for (int i = 0; i < trials; i++) {
        double t0 = now_sec();
        run_par(nt, fn, ctx, nblks);
        ms[i] = (now_sec() - t0) * 1000.0;
        if (sink) g_sink ^= sink[(size_t)(i * 64) % 512u];
    }
    Stats s = calc_stats(ms, trials, bytes);
    free(ms);
    return s;
}

typedef struct {
    int n, k;
    size_t L;
    const rsr_plan *rp;
    const ltr_repair_plan_t *lp;
    const uint8_t *shards[32];
    uint8_t *rsr_pay[32];
    const uint8_t *rsr_pay_ro[32];
    uint8_t *ltr_wire[32];
    const uint8_t *ltr_wire_ro[32];
    uint8_t *out;
    ltr_fullsym_mul_t fs_muls[32];
    const uint8_t *fs_in[32];
} BakeCtx;

static void fn_rsr_ext(const void *p, size_t b0, size_t b1) {
    const BakeCtx *c = (const BakeCtx *)p;
    size_t off = b0 * 512u, len = (b1 - b0) * 512u;
    for (int j = 0; j < c->n; j++) {
        if (c->rp->bits[j] > 0) {
            size_t poff = b0 * (size_t)c->rp->bits[j] * 64u;
            rsr_helper(c->rp, j, c->shards[j] + off, len, c->rsr_pay[j] + poff);
        }
    }
}
static void fn_rsr_rec(const void *p, size_t b0, size_t b1) {
    const BakeCtx *c = (const BakeCtx *)p;
    size_t off = b0 * 512u, len = (b1 - b0) * 512u;
    const uint8_t *sub[32] = {0};
    for (int j = 0; j < c->n; j++) {
        if (c->rp->bits[j] > 0) sub[j] = c->rsr_pay_ro[j] + b0 * (size_t)c->rp->bits[j] * 64u;
    }
    rsr_rebuild(c->rp, sub, len, c->out + off);
}
static void fn_ltr_ext(const void *p, size_t b0, size_t b1) {
    const BakeCtx *c = (const BakeCtx *)p;
    for (int j = 0; j < c->n; j++) {
        if (c->lp->b_bits[j] > 0) {
            ltr_extract_blocks(0, &c->lp->helpers[j], c->shards[j], c->ltr_wire[j], b0, b1);
        }
    }
}
static void fn_ltr_rec(const void *p, size_t b0, size_t b1) {
    const BakeCtx *c = (const BakeCtx *)p;
    ltr_reconstruct_blocks(0, c->lp->helpers, c->ltr_wire_ro, c->n, c->out, b0, b1);
}
static void fn_fs_rec(const void *p, size_t b0, size_t b1) {
    const BakeCtx *c = (const BakeCtx *)p;
    ltr_fullsym_reconstruct_blocks(0, c->fs_muls, c->fs_in, c->k, c->out, b0, b1);
}

static void print_json_st(FILE *fp, const Stats *s) {
    fprintf(fp, "{\"mean_ms\": %.4f, \"std_ms\": %.4f, \"p50_ms\": %.4f, \"p99_ms\": %.4f, "
                "\"mean_gbps\": %.3f, \"std_gbps\": %.3f, \"p50_gbps\": %.3f, \"p99_gbps\": %.3f}",
            s->mean_ms, s->std_ms, s->p50_ms, s->p99_ms,
            s->mean_gbps, s->std_gbps, s->p50_gbps, s->p99_gbps);
}

int main(int argc, char **argv) {
    int shard_mib = 16, trials = 30, mt = 8;
    const char *json_path = NULL;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--shard-mib") == 0 && i + 1 < argc) shard_mib = atoi(argv[++i]);
        else if (strcmp(argv[i], "--trials") == 0 && i + 1 < argc) trials = atoi(argv[++i]);
        else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) mt = atoi(argv[++i]);
        else if (strcmp(argv[i], "--json") == 0 && i + 1 < argc) json_path = argv[++i];
    }
    ltr_init();
    rsr_set_backend(RSR_BACKEND_AUTO);
    size_t L = (size_t)shard_mib * 1024u * 1024u;
    size_t nblks = L / 512u;

    printf("====================================================================================================\n");
    printf("Head-to-Head Bakeoff: libtrace_repair.h (%s) vs vignesh07/rs-repair (%s)\n",
           ltr_backend_name(0), rsr_backend_name());
    printf("Shard: %d MiB | Trials: %d | MT: %dT | rsr_supported(20,16)=%d\n",
           shard_mib, trials, mt, rsr_supported(20, 16));
    printf("====================================================================================================\n");

    FILE *jfp = json_path ? fopen(json_path, "w") : NULL;
    if (jfp) {
        fprintf(jfp, "{\n  \"ltr_backend\": \"%s\",\n  \"rsr_backend\": \"%s\",\n",
                ltr_backend_name(0), rsr_backend_name());
        fprintf(jfp, "  \"shard_mib\": %d, \"trials\": %d, \"mt_threads\": %d,\n", shard_mib, trials, mt);
        fprintf(jfp, "  \"rsr_supported_20_16\": %s,\n  \"codes\": {\n",
                rsr_supported(20, 16) ? "true" : "false");
    }

    int cases[2][2] = { {14, 10}, {16, 12} };
    for (int ci = 0; ci < 2; ci++) {
        int n = cases[ci][0], k = cases[ci][1];
        rsr_plan rp;
        if (rsr_plan_init(&rp, n, k, 0, RSR_CAUCHY) != 0) { fprintf(stderr, "rsr_plan_init fail\n"); exit(2); }
        ltr_repair_plan_t lp;
        convert_rsr_to_ltr(&rp, &lp);

        uint8_t *shards[32];
        for (int i = 0; i < n; i++) shards[i] = (uint8_t *)alloc64(L);
        encode_isal_cauchy(n, k, shards, L, 0x123456789abcdef0ULL ^ (uint64_t)(n * 97));

        BakeCtx ctx; memset(&ctx, 0, sizeof(ctx));
        ctx.n = n; ctx.k = k; ctx.L = L; ctx.rp = &rp; ctx.lp = &lp;
        ctx.out = (uint8_t *)alloc64(L);
        for (int j = 0; j < n; j++) {
            ctx.shards[j] = shards[j];
            if (rp.bits[j] > 0) {
                size_t psz = rsr_payload_len(&rp, j, L);
                ctx.rsr_pay[j] = (uint8_t *)alloc64(psz); ctx.rsr_pay_ro[j] = ctx.rsr_pay[j];
                ctx.ltr_wire[j] = (uint8_t *)alloc64(psz); ctx.ltr_wire_ro[j] = ctx.ltr_wire[j];
            }
        }
        uint8_t fs_c[32];
        solve_rs_fullsym_node0(n, k, fs_c);
        for (int i = 0; i < k; i++) {
            ltr_build_fullsym_mul(&ctx.fs_muls[i], fs_c[i]);
            ctx.fs_in[i] = shards[i + 1];
        }

        /* Bit-exact verification across all 3 engines */
        fn_rsr_ext(&ctx, 0, nblks); memset(ctx.out, 0xA5, L); fn_rsr_rec(&ctx, 0, nblks);
        if (memcmp(ctx.out, shards[0], L) != 0) { fprintf(stderr, "FATAL rsr mismatch RS(%d,%d)\n", n, k); exit(3); }
        fn_ltr_ext(&ctx, 0, nblks); memset(ctx.out, 0xA5, L); fn_ltr_rec(&ctx, 0, nblks);
        if (memcmp(ctx.out, shards[0], L) != 0) { fprintf(stderr, "FATAL ltr mismatch RS(%d,%d)\n", n, k); exit(4); }
        memset(ctx.out, 0xA5, L); fn_fs_rec(&ctx, 0, nblks);
        if (memcmp(ctx.out, shards[0], L) != 0) { fprintf(stderr, "FATAL fs mismatch RS(%d,%d)\n", n, k); exit(5); }

        double out_b = (double)L, ext_b = (double)L * (double)(n - 1);
        Stats fs_1t  = bench_fn(1,  trials, fn_fs_rec,  &ctx, nblks, out_b, ctx.out);
        Stats fs_mt  = bench_fn(mt, trials, fn_fs_rec,  &ctx, nblks, out_b, ctx.out);
        Stats rsr_rec_1t = bench_fn(1,  trials, fn_rsr_rec, &ctx, nblks, out_b, ctx.out);
        Stats rsr_rec_mt = bench_fn(mt, trials, fn_rsr_rec, &ctx, nblks, out_b, ctx.out);
        Stats rsr_ext_1t = bench_fn(1,  trials, fn_rsr_ext, &ctx, nblks, ext_b, ctx.rsr_pay[1]);
        Stats rsr_ext_mt = bench_fn(mt, trials, fn_rsr_ext, &ctx, nblks, ext_b, ctx.rsr_pay[1]);
        Stats ltr_rec_1t = bench_fn(1,  trials, fn_ltr_rec, &ctx, nblks, out_b, ctx.out);
        Stats ltr_rec_mt = bench_fn(mt, trials, fn_ltr_rec, &ctx, nblks, out_b, ctx.out);
        Stats ltr_ext_1t = bench_fn(1,  trials, fn_ltr_ext, &ctx, nblks, ext_b, ctx.ltr_wire[1]);
        Stats ltr_ext_mt = bench_fn(mt, trials, fn_ltr_ext, &ctx, nblks, ext_b, ctx.ltr_wire[1]);

        printf("\n[PASS] ISA-L Cauchy RS(%d,%d) Node 0 (%db WAN vs %db full-sym, bit-exact match across all 3):\n",
               n, k, rp.total_bits, 8 * k);
        printf("  1T Rebuild : FullSym=%.2f+/-%.2f | rsrepair.c=%.2f+/-%.2f | libtrace_repair=%.2f+/-%.2f GB/s\n",
               fs_1t.mean_gbps, fs_1t.std_gbps, rsr_rec_1t.mean_gbps, rsr_rec_1t.std_gbps, ltr_rec_1t.mean_gbps, ltr_rec_1t.std_gbps);
        printf("  %dT Rebuild : FullSym=%.2f+/-%.2f | rsrepair.c=%.2f+/-%.2f | libtrace_repair=%.2f+/-%.2f GB/s\n",
               mt, fs_mt.mean_gbps, fs_mt.std_gbps, rsr_rec_mt.mean_gbps, rsr_rec_mt.std_gbps, ltr_rec_mt.mean_gbps, ltr_rec_mt.std_gbps);
        printf("  1T Extract : rsrepair.c=%.2f+/-%.2f | libtrace_repair=%.2f+/-%.2f GB/s scan\n",
               rsr_ext_1t.mean_gbps, rsr_ext_1t.std_gbps, ltr_ext_1t.mean_gbps, ltr_ext_1t.std_gbps);
        printf("  %dT Extract : rsrepair.c=%.2f+/-%.2f | libtrace_repair=%.2f+/-%.2f GB/s scan\n",
               mt, rsr_ext_mt.mean_gbps, rsr_ext_mt.std_gbps, ltr_ext_mt.mean_gbps, ltr_ext_mt.std_gbps);

        if (jfp) {
            fprintf(jfp, "    \"RS(%d,%d)\": {\n", n, k);
            fprintf(jfp, "      \"wan_bits\": %d, \"fullsym_bits\": %d,\n", rp.total_bits, 8 * k);
            fprintf(jfp, "      \"fs_rec_1t\": "); print_json_st(jfp, &fs_1t); fprintf(jfp, ",\n");
            fprintf(jfp, "      \"fs_rec_mt\": "); print_json_st(jfp, &fs_mt); fprintf(jfp, ",\n");
            fprintf(jfp, "      \"rsr_rec_1t\": "); print_json_st(jfp, &rsr_rec_1t); fprintf(jfp, ",\n");
            fprintf(jfp, "      \"rsr_rec_mt\": "); print_json_st(jfp, &rsr_rec_mt); fprintf(jfp, ",\n");
            fprintf(jfp, "      \"rsr_ext_1t\": "); print_json_st(jfp, &rsr_ext_1t); fprintf(jfp, ",\n");
            fprintf(jfp, "      \"rsr_ext_mt\": "); print_json_st(jfp, &rsr_ext_mt); fprintf(jfp, ",\n");
            fprintf(jfp, "      \"ltr_rec_1t\": "); print_json_st(jfp, &ltr_rec_1t); fprintf(jfp, ",\n");
            fprintf(jfp, "      \"ltr_rec_mt\": "); print_json_st(jfp, &ltr_rec_mt); fprintf(jfp, ",\n");
            fprintf(jfp, "      \"ltr_ext_1t\": "); print_json_st(jfp, &ltr_ext_1t); fprintf(jfp, ",\n");
            fprintf(jfp, "      \"ltr_ext_mt\": "); print_json_st(jfp, &ltr_ext_mt); fprintf(jfp, "\n");
            fprintf(jfp, "    }%s\n", ci == 0 ? "," : "");
        }

        for (int j = 0; j < n; j++) { free(shards[j]); free(ctx.rsr_pay[j]); free(ctx.ltr_wire[j]); }
        free(ctx.out);
    }

    if (jfp) { fprintf(jfp, "  }\n}\n"); fclose(jfp); printf("Saved bakeoff receipt: %s\n", json_path); }
    printf("DONE (sink=0x%llx)\n", (unsigned long long)g_sink);
    return 0;
}
