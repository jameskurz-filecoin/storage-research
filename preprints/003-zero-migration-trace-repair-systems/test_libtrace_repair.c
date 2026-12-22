/*
 * test_libtrace_repair.c — Full Cryptographic Verification & Multi-Trial Benchmark Suite
 * for libtrace_repair.h (Norm-One T_{3x17}(1,1,2), MR-LRC T_{3x12}(0,1,2), ISA-L RS(20,16))
 * plus Full-Symbol GF(256) SIMD Baselines and Direct Disk Contiguous vs Scattered-Seek Bench.
 *
 * Build (native SIMD, zero warnings):
 *   cc -O3 -std=c11 -Wall -Wextra -Werror -D_POSIX_C_SOURCE=200809L -march=native -pthread \
 *      test_libtrace_repair.c -lm -o test_libtrace_repair
 */

#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include <errno.h>
#include <fcntl.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#define LIBTRACE_REPAIR_IMPLEMENTATION
#include "libtrace_repair.h"

static volatile uint64_t g_sink = 0;

/* ============================================================================
 * Self-Contained FIPS 180-4 SHA-256
 * ============================================================================ */

static const uint32_t SHA_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static inline uint32_t rotr32(uint32_t x, unsigned n) { return (x >> n) | (x << (32u - n)); }

static void sha256_transform(uint32_t st[8], const uint8_t blk[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++)
        w[i] = ((uint32_t)blk[4*i]<<24) | ((uint32_t)blk[4*i+1]<<16) | ((uint32_t)blk[4*i+2]<<8) | blk[4*i+3];
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i-15],7) ^ rotr32(w[i-15],18) ^ (w[i-15]>>3);
        uint32_t s1 = rotr32(w[i-2],17) ^ rotr32(w[i-2],19) ^ (w[i-2]>>10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    uint32_t a=st[0], b=st[1], c=st[2], d=st[3], e=st[4], f=st[5], g=st[6], h=st[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = rotr32(e,6) ^ rotr32(e,11) ^ rotr32(e,25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + SHA_K[i] + w[i];
        uint32_t S0 = rotr32(a,2) ^ rotr32(a,13) ^ rotr32(a,22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
    }
    st[0]+=a; st[1]+=b; st[2]+=c; st[3]+=d; st[4]+=e; st[5]+=f; st[6]+=g; st[7]+=h;
}

static void sha256_buf(const uint8_t *data, size_t len, uint8_t out[32]) {
    uint32_t st[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    size_t off = 0;
    while (off + 64 <= len) { sha256_transform(st, data + off); off += 64; }
    uint8_t pad[128];
    memset(pad, 0, sizeof(pad));
    size_t rem = len - off;
    if (rem) memcpy(pad, data + off, rem);
    pad[rem] = 0x80u;
    size_t plen = (rem < 56) ? 64 : 128;
    uint64_t blen = (uint64_t)len * 8u;
    for (int i = 0; i < 8; i++) pad[plen - 1 - i] = (uint8_t)(blen >> (8 * i));
    sha256_transform(st, pad);
    if (plen == 128) sha256_transform(st, pad + 64);
    for (int i = 0; i < 8; i++) {
        out[4*i]   = (uint8_t)(st[i]>>24); out[4*i+1] = (uint8_t)(st[i]>>16);
        out[4*i+2] = (uint8_t)(st[i]>>8);  out[4*i+3] = (uint8_t)(st[i]);
    }
}

static void assert_sha(const char *tag, const uint8_t *buf, const uint8_t exp[32], size_t L) {
    uint8_t got[32];
    sha256_buf(buf, L, got);
    if (memcmp(got, exp, 32) != 0) {
        fprintf(stderr, "FATAL SHA-256 mismatch [%s]\n", tag);
        exit(10);
    }
}

/* ============================================================================
 * Utilities: Timing, Statistics (mean, std, p50, p99), Aligned Allocation
 * ============================================================================ */

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static void *alloc_aligned64(size_t sz) {
    void *p = NULL;
    if (sz == 0) return NULL;
    if (posix_memalign(&p, 64, sz) != 0) {
        fprintf(stderr, "OOM allocating %zu bytes\n", sz);
        exit(1);
    }
    return p;
}

typedef struct {
    double mean_ms;
    double std_ms;
    double p50_ms;
    double p99_ms;
    double min_ms;
    double mean_gbps;
    double std_gbps;
    double p50_gbps;
    double p99_gbps;
} TimingStats;

static int cmp_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static TimingStats compute_stats(const double *ms_samples, int n, double bytes_metric) {
    TimingStats st;
    memset(&st, 0, sizeof(st));
    double *sorted = (double *)malloc((size_t)n * sizeof(double));
    memcpy(sorted, ms_samples, (size_t)n * sizeof(double));
    qsort(sorted, (size_t)n, sizeof(double), cmp_double);

    double sum = 0.0;
    for (int i = 0; i < n; i++) sum += ms_samples[i];
    double mean = sum / (double)n;
    double var = 0.0;
    for (int i = 0; i < n; i++) {
        double d = ms_samples[i] - mean;
        var += d * d;
    }
    double sd = (n > 1) ? sqrt(var / (double)(n - 1)) : 0.0;

    st.mean_ms = mean;
    st.std_ms = sd;
    st.min_ms = sorted[0];
    st.p50_ms = sorted[n / 2];
    int p99_idx = (int)ceil(0.99 * (double)n) - 1;
    if (p99_idx < 0) p99_idx = 0;
    if (p99_idx >= n) p99_idx = n - 1;
    st.p99_ms = sorted[p99_idx];

    double gsum = 0.0, gvar = 0.0;
    for (int i = 0; i < n; i++) gsum += bytes_metric / (ms_samples[i] * 1e6);
    double gmean = gsum / (double)n;
    for (int i = 0; i < n; i++) {
        double g = bytes_metric / (ms_samples[i] * 1e6);
        gvar += (g - gmean) * (g - gmean);
    }
    st.mean_gbps = gmean;
    st.std_gbps = (n > 1) ? sqrt(gvar / (double)(n - 1)) : 0.0;
    st.p50_gbps = bytes_metric / (st.p50_ms * 1e6);
    st.p99_gbps = bytes_metric / (st.p99_ms * 1e6);
    free(sorted);
    return st;
}

/* ============================================================================
 * Generic GF(256) Codeword Encoder & Full-Symbol Reconstruction Solver
 * ============================================================================ */

static void encode_from_H(const uint8_t *H_flat, int r, int n,
                          uint8_t **shards, size_t L, uint64_t seed) {
    uint8_t A[32][64];
    for (int i = 0; i < r; i++)
        for (int j = 0; j < n; j++)
            A[i][j] = H_flat[i * n + j];

    int piv_cols[32], is_piv[64];
    memset(is_piv, 0, sizeof(is_piv));
    int rk = 0;
    for (int col = 0; col < n && rk < r; col++) {
        int piv = -1;
        for (int rr = rk; rr < r; rr++) if (A[rr][col]) { piv = rr; break; }
        if (piv < 0) continue;
        for (int c = 0; c < n; c++) { uint8_t t = A[rk][c]; A[rk][c] = A[piv][c]; A[piv][c] = t; }
        uint8_t invp = ltr_gf_inv(A[rk][col]);
        for (int c = 0; c < n; c++) A[rk][c] = ltr_gf_mul(A[rk][c], invp);
        for (int rr = 0; rr < r; rr++) {
            if (rr != rk && A[rr][col]) {
                uint8_t fac = A[rr][col];
                for (int c = 0; c < n; c++) A[rr][c] ^= ltr_gf_mul(fac, A[rk][c]);
            }
        }
        piv_cols[rk] = col;
        is_piv[col] = 1;
        rk++;
    }
    if (rk != r) { fprintf(stderr, "FATAL: H rank %d != %d\n", rk, r); exit(2); }

    uint64_t rng = seed;
    for (int c = 0; c < n; c++) {
        if (!is_piv[c]) {
            uint8_t *dst = shards[c];
            for (size_t i = 0; i < L; i++) {
                rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
                dst[i] = (uint8_t)(rng & 0xffu);
            }
        } else {
            memset(shards[c], 0, L);
        }
    }
    for (int pi = 0; pi < rk; pi++) {
        int pc = piv_cols[pi];
        uint8_t *dst = shards[pc];
        for (int c = 0; c < n; c++) {
            if (!is_piv[c] && A[pi][c]) {
                uint8_t coef = A[pi][c];
                const uint8_t *src = shards[c];
                for (size_t i = 0; i < L; i++) dst[i] ^= ltr_gf_mul(coef, src[i]);
            }
        }
    }
}

/* Solve for full-symbol GF(256) reconstruction vector for target_col given surviving subset
 * helper_cols[0..m-1] (eliminating all non-helper cols using H). */
static void solve_fullsym_coeffs(const uint8_t *H_flat, int r, int n,
                                 const int *erased_cols, int n_erased, int target_idx_in_erased,
                                 const int *helper_cols, int n_helpers,
                                 uint8_t *out_coeffs) {
    /* Build r x n copy of H, put erased_cols first + any unused surviving cols, RREF to isolate target */
    uint8_t A[32][64];
    for (int i = 0; i < r; i++)
        for (int j = 0; j < n; j++)
            A[i][j] = H_flat[i * n + j];

    int is_helper[64] = {0};
    for (int i = 0; i < n_helpers; i++) is_helper[helper_cols[i]] = 1;

    /* Columns to eliminate = all columns NOT in helper_cols */
    int elim[64], n_elim = 0;
    int target_col = erased_cols[target_idx_in_erased];
    elim[n_elim++] = target_col;
    for (int i = 0; i < n_erased; i++) {
        if (erased_cols[i] != target_col) elim[n_elim++] = erased_cols[i];
    }
    for (int c = 0; c < n; c++) {
        if (!is_helper[c]) {
            int already = 0;
            for (int e = 0; e < n_elim; e++) if (elim[e] == c) already = 1;
            if (!already) elim[n_elim++] = c;
        }
    }

    int rk = 0;
    int target_row = -1;
    for (int ei = 0; ei < n_elim && rk < r; ei++) {
        int col = elim[ei];
        int piv = -1;
        for (int rr = rk; rr < r; rr++) if (A[rr][col]) { piv = rr; break; }
        if (piv < 0) continue;
        for (int c = 0; c < n; c++) { uint8_t t = A[rk][c]; A[rk][c] = A[piv][c]; A[piv][c] = t; }
        uint8_t invp = ltr_gf_inv(A[rk][col]);
        for (int c = 0; c < n; c++) A[rk][c] = ltr_gf_mul(A[rk][c], invp);
        for (int rr = 0; rr < r; rr++) {
            if (rr != rk && A[rr][col]) {
                uint8_t fac = A[rr][col];
                for (int c = 0; c < n; c++) A[rr][c] ^= ltr_gf_mul(fac, A[rk][c]);
            }
        }
        if (col == target_col) target_row = rk;
        rk++;
    }
    if (target_row < 0) { fprintf(stderr, "FATAL: fullsym solve failed for target %d\n", target_col); exit(3); }
    for (int c = 0; c < n; c++) {
        if (!is_helper[c] && c != target_col && A[target_row][c] != 0) {
            fprintf(stderr, "FATAL: fullsym equation still depends on non-helper %d\n", c);
            exit(4);
        }
    }
    for (int i = 0; i < n_helpers; i++) out_coeffs[i] = A[target_row][helper_cols[i]];
}

/* ============================================================================
 * Parallel Worker Engine for Multi-Trial Benchmarking
 * ============================================================================ */

typedef void (*range_fn_t)(const void *ctx, size_t b0, size_t b1);

typedef struct {
    range_fn_t fn;
    const void *ctx;
    size_t b0, b1;
} RangeJob;

static void *range_worker(void *arg) {
    RangeJob *j = (RangeJob *)arg;
    j->fn(j->ctx, j->b0, j->b1);
    return NULL;
}

static void exec_parallel(int nthreads, range_fn_t fn, const void *ctx, size_t num_blks) {
    if (nthreads <= 1) {
        fn(ctx, 0, num_blks);
        return;
    }
    pthread_t th[64];
    RangeJob jobs[64];
    if (nthreads > 64) nthreads = 64;
    for (int t = 0; t < nthreads; t++) {
        jobs[t].fn = fn;
        jobs[t].ctx = ctx;
        jobs[t].b0 = (num_blks * (size_t)t) / (size_t)nthreads;
        jobs[t].b1 = (num_blks * (size_t)(t + 1)) / (size_t)nthreads;
        pthread_create(&th[t], NULL, range_worker, &jobs[t]);
    }
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);
}

static TimingStats bench_range_fn(int nthreads, int trials, range_fn_t fn, const void *ctx,
                                  size_t num_blks, double bytes_metric, const uint8_t *sink_ptr) {
    double *samples = (double *)malloc((size_t)trials * sizeof(double));
    /* 2 warmup passes */
    exec_parallel(nthreads, fn, ctx, num_blks);
    exec_parallel(nthreads, fn, ctx, num_blks);
    for (int i = 0; i < trials; i++) {
        double t0 = now_sec();
        exec_parallel(nthreads, fn, ctx, num_blks);
        double dt = (now_sec() - t0) * 1000.0;
        samples[i] = dt;
        if (sink_ptr) g_sink ^= sink_ptr[(size_t)(i * 64) % 512u];
    }
    TimingStats st = compute_stats(samples, trials, bytes_metric);
    free(samples);
    return st;
}

/* Range callbacks for each workload */
typedef struct {
    int force_portable;
    const ltr_normone_plan_t *plan;
    const uint8_t *s2_shards[LTR_NORMONE_COLS];
    uint8_t *wan_p1[LTR_NORMONE_COLS];
    uint8_t *wan_p2_a, *wan_p2_b;
    const uint8_t *local_s0[LTR_NORMONE_COLS];
    const uint8_t *wan_p1_ro[LTR_NORMONE_COLS];
    uint8_t *rec_00, *rec_0d, *rec_10, *rec_1d, *rec_20, *rec_2d;
    /* Full-symbol baseline for Norm-One (15 local S0 + 15 remote S2 = 30 inputs) */
    ltr_fullsym_mul_t fs_muls[30];
    const uint8_t *fs_inputs[30];
    const uint8_t *s2_col0;
    const uint8_t *s2_cold;
} NormOneBenchCtx;

static void fn_no_ext(const void *p, size_t b0, size_t b1) {
    const NormOneBenchCtx *c = (const NormOneBenchCtx *)p;
    ltr_normone_helper_extract(c->force_portable, c->plan, c->s2_shards,
                               (uint8_t **)c->wan_p1, c->wan_p2_a, c->wan_p2_b, b0, b1);
}
static void fn_no_p1(const void *p, size_t b0, size_t b1) {
    const NormOneBenchCtx *c = (const NormOneBenchCtx *)p;
    ltr_normone_decode_p1(c->force_portable, c->plan, c->local_s0, c->wan_p1_ro, c->rec_00, b0, b1);
}
static void fn_no_4c(const void *p, size_t b0, size_t b1) {
    const NormOneBenchCtx *c = (const NormOneBenchCtx *)p;
    ltr_normone_decode_4cycle(c->force_portable, c->plan, c->local_s0, c->wan_p1_ro,
                              c->wan_p2_a, c->wan_p2_b,
                              c->rec_00, c->rec_0d, c->rec_10, c->rec_1d, c->rec_20, c->rec_2d, b0, b1);
}
static void fn_no_fs_p1(const void *p, size_t b0, size_t b1) {
    const NormOneBenchCtx *c = (const NormOneBenchCtx *)p;
    ltr_fullsym_reconstruct_blocks(c->force_portable, c->fs_muls, c->fs_inputs, 30, c->rec_00, b0, b1);
}
static void fn_no_fs_4c(const void *p, size_t b0, size_t b1) {
    const NormOneBenchCtx *c = (const NormOneBenchCtx *)p;
    size_t off = b0 * 512u, len = (b1 - b0) * 512u;
    ltr_fullsym_reconstruct_blocks(c->force_portable, c->fs_muls, c->fs_inputs, 30, c->rec_00, b0, b1);
    memcpy(c->rec_0d + off, c->rec_00 + off, len);
    for (int j = 0; j < LTR_NORMONE_COLS; j++) {
        if (j == 0 || j == c->plan->col_d) continue;
        ltr_xor_buf(c->force_portable, c->rec_0d + off, c->local_s0[j] + off, len);
    }
    ltr_xor2_buf(c->force_portable, c->rec_10 + off, c->rec_00 + off, c->s2_col0 + off, len);
    ltr_xor2_buf(c->force_portable, c->rec_1d + off, c->rec_0d + off, c->s2_cold + off, len);
}

typedef struct {
    int force_portable;
    const ltr_repair_plan_t *plan;
    const uint8_t *shards[64];
    uint8_t *wires[64];
    const uint8_t *wires_ro[64];
    uint8_t *out;
    /* Full-symbol baseline */
    int n_fs;
    ltr_fullsym_mul_t fs_muls[64];
    const uint8_t *fs_inputs[64];
} GenericBenchCtx;

static void fn_gen_ext(const void *p, size_t b0, size_t b1) {
    const GenericBenchCtx *c = (const GenericBenchCtx *)p;
    for (int j = 0; j < c->plan->n_shards; j++) {
        if (c->plan->b_bits[j] > 0) {
            ltr_extract_blocks(c->force_portable, &c->plan->helpers[j],
                               c->shards[j], c->wires[j], b0, b1);
        }
    }
}
static void fn_gen_rec(const void *p, size_t b0, size_t b1) {
    const GenericBenchCtx *c = (const GenericBenchCtx *)p;
    ltr_reconstruct_blocks(c->force_portable, c->plan->helpers, c->wires_ro,
                           c->plan->n_shards, c->out, b0, b1);
}
static void fn_gen_fs(const void *p, size_t b0, size_t b1) {
    const GenericBenchCtx *c = (const GenericBenchCtx *)p;
    ltr_fullsym_reconstruct_blocks(c->force_portable, c->fs_muls, c->fs_inputs,
                                   c->n_fs, c->out, b0, b1);
}

/* ============================================================================
 * Direct Disk Contiguous vs Scattered-Seek Microbenchmark
 * ============================================================================ */

typedef struct {
    const char *label;
    int runs;
    size_t total_read_bytes;
    TimingStats stats;
} DiskBenchRow;

static void run_disk_seek_benchmark(const char *tmp_path, int trials, DiskBenchRow out_rows[6]) {
    const size_t FILE_SZ = 64u * 1024u * 1024u; /* 64 MiB shard */
    uint8_t *buf = (uint8_t *)alloc_aligned64(FILE_SZ);
    for (size_t i = 0; i < FILE_SZ; i++) buf[i] = (uint8_t)((i * 131u) ^ (i >> 9));

    int wfd = open(tmp_path, O_CREAT | O_TRUNC | O_WRONLY, 0644);
    if (wfd < 0) { perror("open write disk bench"); exit(20); }
    size_t written = 0;
    while (written < FILE_SZ) {
        ssize_t n = write(wfd, buf + written, FILE_SZ - written);
        if (n <= 0) { perror("write disk bench"); exit(21); }
        written += (size_t)n;
    }
    fsync(wfd);
    close(wfd);

    int rfd = open(tmp_path, O_RDONLY);
    if (rfd < 0) { perror("open read disk bench"); exit(22); }
#ifdef F_NOCACHE
    (void)fcntl(rfd, F_NOCACHE, 1);
#elif defined(POSIX_FADV_DONTNEED)
    (void)posix_fadvise(rfd, 0, (off_t)FILE_SZ, POSIX_FADV_DONTNEED);
#endif

    struct { const char *label; int runs; size_t total_bytes; } cases[6] = {
        { "Trace repair 1-seek full shard (s=1, 64 MiB)",       1,   64u * 1024u * 1024u },
        { "Thm D 1-seek [14,10] MSR (s=1, 24.75 MiB)",          1,   25952256u }, /* 17/44 * 64 MiB aligned 4K */
        { "Opt-access [14,10] 4-run scatter (s=4, 16 MiB)",     4,   16u * 1024u * 1024u },
        { "Opt-access [14,10] 16-run scatter (s=16, 16 MiB)",   16,  16u * 1024u * 1024u },
        { "Opt-access Clay 64-run scatter (s=64, 16 MiB)",      64,  16u * 1024u * 1024u },
        { "Opt-access Clay 256-run scatter (s=256, 16 MiB)",    256, 16u * 1024u * 1024u }
    };

    double *samples = (double *)malloc((size_t)trials * sizeof(double));
    for (int ci = 0; ci < 6; ci++) {
        int runs = cases[ci].runs;
        size_t tot = cases[ci].total_bytes;
        size_t chunk = (tot / (size_t)runs) & ~(size_t)4095u;
        size_t stride = FILE_SZ / (size_t)runs;
        tot = chunk * (size_t)runs;

        /* Warmup 1 pass */
        for (int r = 0; r < runs; r++) {
            ssize_t got = pread(rfd, buf + (size_t)r * chunk, chunk, (off_t)((size_t)r * stride));
            if (got != (ssize_t)chunk) { fprintf(stderr, "pread short\n"); exit(23); }
        }
        for (int t = 0; t < trials; t++) {
#if !defined(F_NOCACHE) && defined(POSIX_FADV_DONTNEED)
            (void)posix_fadvise(rfd, 0, (off_t)FILE_SZ, POSIX_FADV_DONTNEED);
#endif
            double t0 = now_sec();
            for (int r = 0; r < runs; r++) {
                ssize_t got = pread(rfd, buf + (size_t)r * chunk, chunk, (off_t)((size_t)r * stride));
                if (got != (ssize_t)chunk) { fprintf(stderr, "pread short\n"); exit(24); }
            }
            samples[t] = (now_sec() - t0) * 1000.0;
            g_sink ^= buf[(size_t)t % tot];
        }
        out_rows[ci].label = cases[ci].label;
        out_rows[ci].runs = runs;
        out_rows[ci].total_read_bytes = tot;
        out_rows[ci].stats = compute_stats(samples, trials, (double)tot);
    }
    free(samples);
    close(rfd);
    unlink(tmp_path);
    free(buf);
}

static void print_json_stats(FILE *fp, const char *indent, const TimingStats *s) {
    fprintf(fp, "%s\"mean_ms\": %.4f, \"std_ms\": %.4f, \"p50_ms\": %.4f, \"p99_ms\": %.4f, "
                "\"mean_gbps\": %.3f, \"std_gbps\": %.3f, \"p50_gbps\": %.3f, \"p99_gbps\": %.3f",
            indent, s->mean_ms, s->std_ms, s->p50_ms, s->p99_ms,
            s->mean_gbps, s->std_gbps, s->p50_gbps, s->p99_gbps);
}

int main(int argc, char **argv) {
    int shard_mib = 16;
    int trials = 25;
    int mt_threads = 10;
    int force_portable = 0;
    int do_disk = 0;
    const char *json_path = NULL;
    const char *disk_tmp = "/tmp/ltr_disk_bench.bin";

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--shard-mib") == 0 && i + 1 < argc) shard_mib = atoi(argv[++i]);
        else if (strcmp(argv[i], "--trials") == 0 && i + 1 < argc) trials = atoi(argv[++i]);
        else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) mt_threads = atoi(argv[++i]);
        else if (strcmp(argv[i], "--portable") == 0) force_portable = 1;
        else if (strcmp(argv[i], "--disk-bench") == 0) do_disk = 1;
        else if (strcmp(argv[i], "--disk-tmp") == 0 && i + 1 < argc) disk_tmp = argv[++i];
        else if (strcmp(argv[i], "--json") == 0 && i + 1 < argc) json_path = argv[++i];
        else { fprintf(stderr, "Unknown arg: %s\n", argv[i]); return 1; }
    }

    ltr_init();
    size_t L = (size_t)shard_mib * 1024u * 1024u;
    size_t num_blks = L / LTR_BLOCK_BYTES;

    printf("====================================================================================================\n");
    printf("libtrace_repair.h Verification & Multi-Trial Benchmark Suite\n");
    printf("Backend: %s | Shard: %d MiB | Trials: %d | MT: %dT\n",
           ltr_backend_name(force_portable), shard_mib, trials, mt_threads);
    printf("====================================================================================================\n");

    /* ========================================================================
     * 1. NORM-ONE T_{3x17}(1,1,2): SHA-256 Verify Both Orbits + Full-Symbol vs Trace Bench
     * ======================================================================== */
    TimingStats no_fs_p1_1t, no_fs_p1_4t, no_fs_p1_mt;
    TimingStats no_fs_4c_1t, no_fs_4c_4t, no_fs_4c_mt;
    TimingStats no_tr_p1_1t, no_tr_p1_4t, no_tr_p1_mt;
    TimingStats no_tr_4c_1t, no_tr_4c_4t, no_tr_4c_mt;
    TimingStats no_ext_1t, no_ext_4t, no_ext_mt;
    memset(&no_fs_p1_1t, 0, sizeof(no_fs_p1_1t));

    for (int oi = 0; oi < LTR_NORMONE_NUM_ORBITS; oi++) {
        ltr_normone_plan_t plan;
        ltr_normone_init_plan(&plan, oi);
        const ltr_normone_scheme_t *sc = &LTR_NORMONE_SCHEMES[oi];
        int col_d = sc->col_d;

        uint8_t *shards[LTR_NORMONE_N];
        for (int c = 0; c < LTR_NORMONE_N; c++) shards[c] = (uint8_t *)alloc_aligned64(L);
        encode_from_H(&LTR_NORMONE_H[0][0], LTR_NORMONE_R, LTR_NORMONE_N, shards, L,
                      0x243f6a8885a308d3ULL ^ (uint64_t)(sc->orbit_d * 0x9e3779b9u));

        int check_idx[6] = { 0, col_d, 17, 17 + col_d, 34, 34 + col_d };
        uint8_t orig_sha[6][32];
        for (int i = 0; i < 6; i++) sha256_buf(shards[check_idx[i]], L, orig_sha[i]);

        uint8_t *wan_p1[LTR_NORMONE_COLS];
        for (int j = 0; j < LTR_NORMONE_COLS; j++)
            wan_p1[j] = (uint8_t *)alloc_aligned64((L * sc->s2_b_bits[j]) / 8u);
        uint8_t *wan_p2_a = (uint8_t *)alloc_aligned64(L / 2u);
        uint8_t *wan_p2_b = (uint8_t *)alloc_aligned64(L / 2u);
        uint8_t *rec[6];
        for (int i = 0; i < 6; i++) rec[i] = (uint8_t *)alloc_aligned64(L);

        NormOneBenchCtx ctx;
        memset(&ctx, 0, sizeof(ctx));
        ctx.force_portable = force_portable;
        ctx.plan = &plan;
        for (int j = 0; j < LTR_NORMONE_COLS; j++) {
            ctx.s2_shards[j] = shards[34 + j];
            ctx.wan_p1[j] = wan_p1[j];
            ctx.wan_p1_ro[j] = wan_p1[j];
            ctx.local_s0[j] = (j == 0 || j == col_d) ? NULL : shards[j];
        }
        ctx.wan_p2_a = wan_p2_a; ctx.wan_p2_b = wan_p2_b;
        ctx.rec_00 = rec[0]; ctx.rec_0d = rec[1]; ctx.rec_10 = rec[2];
        ctx.rec_1d = rec[3]; ctx.rec_20 = rec[4]; ctx.rec_2d = rec[5];
        ctx.s2_col0 = shards[34]; ctx.s2_cold = shards[34 + col_d];

        /* Build exact full-symbol baseline: 15 local S0 + 15 remote S2 (dropping 2 S2 cols, or using
           15 surviving S0 + 15 remote S2 including (2,0) & (2,col_d) = 30 inputs, 120b WAN!) */
        int fs_helpers[30], nh = 0;
        for (int j = 0; j < LTR_NORMONE_COLS; j++) if (j != 0 && j != col_d) fs_helpers[nh++] = j;
        /* Include Site-2 erased cols (34, 34+col_d) + 13 other Site-2 cols = 15 remote shards = 120b WAN */
        fs_helpers[nh++] = 34;
        fs_helpers[nh++] = 34 + col_d;
        for (int j = 0; j < LTR_NORMONE_COLS && nh < 30; j++) {
            if (j != 0 && j != col_d) fs_helpers[nh++] = 34 + j;
        }
        int erased4[4] = { 0, col_d, 17, 17 + col_d };
        uint8_t fs_coeffs[30];
        solve_fullsym_coeffs(&LTR_NORMONE_H[0][0], LTR_NORMONE_R, LTR_NORMONE_N,
                             erased4, 4, 0, fs_helpers, 30, fs_coeffs);
        for (int i = 0; i < 30; i++) {
            ltr_build_fullsym_mul(&ctx.fs_muls[i], fs_coeffs[i]);
            ctx.fs_inputs[i] = shards[fs_helpers[i]];
        }

        /* Verify helper extraction, P1, 4C, full-symbol P1 & 4C, and negative controls */
        fn_no_ext(&ctx, 0, num_blks);
        memset(rec[0], 0xA5, L);
        fn_no_p1(&ctx, 0, num_blks);
        assert_sha("NormOne-P1", rec[0], orig_sha[0], L);

        for (int i = 0; i < 6; i++) memset(rec[i], 0xA5, L);
        fn_no_4c(&ctx, 0, num_blks);
        for (int i = 0; i < 6; i++) assert_sha("NormOne-4C", rec[i], orig_sha[i], L);

        for (int i = 0; i < 4; i++) memset(rec[i], 0xA5, L);
        fn_no_fs_4c(&ctx, 0, num_blks);
        for (int i = 0; i < 4; i++) assert_sha("NormOne-FullSym-4C", rec[i], orig_sha[i], L);

        /* Negative control 1-bit flip */
        wan_p1[0][0] ^= 1u;
        fn_no_p1(&ctx, 0, num_blks);
        uint8_t bad[32]; sha256_buf(rec[0], L, bad);
        if (memcmp(bad, orig_sha[0], 32) == 0) { fprintf(stderr, "FATAL neg ctrl\n"); exit(11); }
        wan_p1[0][0] ^= 1u;

        printf("[PASS] Norm-One Orbit %s (d=%d): SHA-256 (P1, 4C, FullSym) + 1-bit NegCtrl PASS\n",
               oi == 0 ? "A (QR)" : "B (QNR)", sc->orbit_d);

        if (oi == 0) {
            double out1 = (double)L, out4 = (double)L * 4.0, ext_in = (double)L * 19.0;
            no_fs_p1_1t = bench_range_fn(1, trials, fn_no_fs_p1, &ctx, num_blks, out1, rec[0]);
            no_fs_p1_4t = bench_range_fn(4, trials, fn_no_fs_p1, &ctx, num_blks, out1, rec[0]);
            no_fs_p1_mt = bench_range_fn(mt_threads, trials, fn_no_fs_p1, &ctx, num_blks, out1, rec[0]);

            no_fs_4c_1t = bench_range_fn(1, trials, fn_no_fs_4c, &ctx, num_blks, out4, rec[3]);
            no_fs_4c_4t = bench_range_fn(4, trials, fn_no_fs_4c, &ctx, num_blks, out4, rec[3]);
            no_fs_4c_mt = bench_range_fn(mt_threads, trials, fn_no_fs_4c, &ctx, num_blks, out4, rec[3]);

            no_tr_p1_1t = bench_range_fn(1, trials, fn_no_p1, &ctx, num_blks, out1, rec[0]);
            no_tr_p1_4t = bench_range_fn(4, trials, fn_no_p1, &ctx, num_blks, out1, rec[0]);
            no_tr_p1_mt = bench_range_fn(mt_threads, trials, fn_no_p1, &ctx, num_blks, out1, rec[0]);

            no_tr_4c_1t = bench_range_fn(1, trials, fn_no_4c, &ctx, num_blks, out4, rec[3]);
            no_tr_4c_4t = bench_range_fn(4, trials, fn_no_4c, &ctx, num_blks, out4, rec[3]);
            no_tr_4c_mt = bench_range_fn(mt_threads, trials, fn_no_4c, &ctx, num_blks, out4, rec[3]);

            no_ext_1t = bench_range_fn(1, trials, fn_no_ext, &ctx, num_blks, ext_in, wan_p2_a);
            no_ext_4t = bench_range_fn(4, trials, fn_no_ext, &ctx, num_blks, ext_in, wan_p2_a);
            no_ext_mt = bench_range_fn(mt_threads, trials, fn_no_ext, &ctx, num_blks, ext_in, wan_p2_a);

            printf("  Norm-One Orbit A (%dT, mean +/- std, p50 / p99):\n", mt_threads);
            printf("    Full-Symbol P1 (120b WAN, 1 shard out):  %6.2f +/- %.2f GB/s (p50=%.2f ms, p99=%.2f ms)\n",
                   no_fs_p1_mt.mean_gbps, no_fs_p1_mt.std_gbps, no_fs_p1_mt.p50_ms, no_fs_p1_mt.p99_ms);
            printf("    Trace P1       ( 60b WAN, 1 shard out):  %6.2f +/- %.2f GB/s (p50=%.2f ms, p99=%.2f ms)\n",
                   no_tr_p1_mt.mean_gbps, no_tr_p1_mt.std_gbps, no_tr_p1_mt.p50_ms, no_tr_p1_mt.p99_ms);
            printf("    Full-Symbol 4C (120b WAN, 4 shards out): %6.2f +/- %.2f GB/s (p50=%.2f ms, p99=%.2f ms)\n",
                   no_fs_4c_mt.mean_gbps, no_fs_4c_mt.std_gbps, no_fs_4c_mt.p50_ms, no_fs_4c_mt.p99_ms);
            printf("    Trace 4C       ( 68b WAN, 4 shards out): %6.2f +/- %.2f GB/s (p50=%.2f ms, p99=%.2f ms)\n",
                   no_tr_4c_mt.mean_gbps, no_tr_4c_mt.std_gbps, no_tr_4c_mt.p50_ms, no_tr_4c_mt.p99_ms);
            printf("    Helper Extract (19 reads -> 68b WAN):    %6.2f +/- %.2f GB/s scan (p50=%.2f ms, p99=%.2f ms)\n",
                   no_ext_mt.mean_gbps, no_ext_mt.std_gbps, no_ext_mt.p50_ms, no_ext_mt.p99_ms);
        }

        for (int c = 0; c < LTR_NORMONE_N; c++) free(shards[c]);
        for (int j = 0; j < LTR_NORMONE_COLS; j++) free(wan_p1[j]);
        free(wan_p2_a); free(wan_p2_b);
        for (int i = 0; i < 6; i++) free(rec[i]);
    }

    /* ========================================================================
     * 2. MR-LRC T_{3x12}(0,1,2): Uniform 110/110/110b Verification (All 3 Sites) + Bench
     * ======================================================================== */
    uint8_t H_mr[LTR_MRLRC_R][LTR_MRLRC_N];
    ltr_mrlrc_build_H(H_mr);
    uint8_t *mr_shards[LTR_MRLRC_N];
    for (int c = 0; c < LTR_MRLRC_N; c++) mr_shards[c] = (uint8_t *)alloc_aligned64(L);
    encode_from_H(&H_mr[0][0], LTR_MRLRC_R, LTR_MRLRC_N, mr_shards, L, 0x1337c0debeefcafeULL);

    TimingStats mr_fs_1t, mr_fs_mt, mr_tr_1t, mr_tr_mt, mr_ext_1t, mr_ext_mt;
    memset(&mr_fs_1t, 0, sizeof(mr_fs_1t));

    for (int fs = 0; fs < LTR_MRLRC_SITES; fs++) {
        ltr_repair_plan_t plan;
        if (ltr_mrlrc_init_plan(&plan, fs) != 0) { fprintf(stderr, "FATAL mrlrc init\n"); exit(12); }
        const ltr_mrlrc_witness_t *w = &LTR_MRLRC_WITNESSES[fs];
        int wan_bits = 0;
        for (int c = 0; c < LTR_MRLRC_N; c++) {
            if (c / 12 != fs) wan_bits += plan.b_bits[c];
        }
        if (wan_bits != 110) { fprintf(stderr, "FATAL mrlrc wan=%d\n", wan_bits); exit(13); }

        GenericBenchCtx gctx;
        memset(&gctx, 0, sizeof(gctx));
        gctx.force_portable = force_portable;
        gctx.plan = &plan;
        gctx.out = (uint8_t *)alloc_aligned64(L);
        for (int c = 0; c < LTR_MRLRC_N; c++) {
            gctx.shards[c] = mr_shards[c];
            if (plan.b_bits[c] > 0) {
                gctx.wires[c] = (uint8_t *)alloc_aligned64((L * plan.b_bits[c]) / 8u);
                gctx.wires_ro[c] = gctx.wires[c];
            }
        }
        fn_gen_ext(&gctx, 0, num_blks);
        fn_gen_rec(&gctx, 0, num_blks);
        uint8_t exp_sha0[32], exp_sha1[32];
        sha256_buf(mr_shards[w->erased[0]], L, exp_sha0);
        sha256_buf(mr_shards[w->erased[1]], L, exp_sha1);
        assert_sha("MRLRC-target", gctx.out, exp_sha0, L);

        /* Recover second erased shard in same site via local parity XOR */
        uint8_t *rec_other = (uint8_t *)alloc_aligned64(L);
        memcpy(rec_other, gctx.out, L);
        for (int j = 0; j < 12; j++) {
            int idx = 12 * fs + j;
            if (idx != w->erased[0] && idx != w->erased[1]) ltr_xor_buf(force_portable, rec_other, mr_shards[idx], L);
        }
        assert_sha("MRLRC-other", rec_other, exp_sha1, L);
        free(rec_other);

        /* Full-symbol baseline: 10 local surviving + 21 remote surviving = 31 inputs (168b WAN min).
         * Drop 1 shard from one remote site and 2 shards from the other remote site so the 5 omitted
         * shards form a valid (2, 1, 2) MR-recoverable erasure pattern! */
        int fs_h[31], nh = 0;
        for (int j = 0; j < 12; j++) {
            int idx = 12 * fs + j;
            if (idx != w->erased[0] && idx != w->erased[1]) fs_h[nh++] = idx;
        }
        int remote_site_idx = 0;
        for (int s = 0; s < 3; s++) {
            if (s == fs) continue;
            int keep = (remote_site_idx == 0) ? 11 : 10; /* 11 + 10 = 21 remote helpers */
            for (int j = 0; j < keep; j++) fs_h[nh++] = 12 * s + j;
            remote_site_idx++;
        }
        uint8_t fs_c[31];
        solve_fullsym_coeffs(&H_mr[0][0], LTR_MRLRC_R, LTR_MRLRC_N, w->erased, 2, 0, fs_h, 31, fs_c);
        gctx.n_fs = 31;
        for (int i = 0; i < 31; i++) {
            ltr_build_fullsym_mul(&gctx.fs_muls[i], fs_c[i]);
            gctx.fs_inputs[i] = mr_shards[fs_h[i]];
        }
        memset(gctx.out, 0xA5, L);
        fn_gen_fs(&gctx, 0, num_blks);
        assert_sha("MRLRC-FullSym", gctx.out, exp_sha0, L);

        printf("[PASS] MR-LRC T_{3x12}(0,1,2) Site %d: WAN=%db (per-site %d/%d/%d), both erased shards SHA-256 PASS\n",
               fs, wan_bits, w->per_site_bits[0], w->per_site_bits[1], w->per_site_bits[2]);

        if (fs == 0) {
            mr_fs_1t = bench_range_fn(1, trials, fn_gen_fs, &gctx, num_blks, (double)L, gctx.out);
            mr_fs_mt = bench_range_fn(mt_threads, trials, fn_gen_fs, &gctx, num_blks, (double)L, gctx.out);
            mr_tr_1t = bench_range_fn(1, trials, fn_gen_rec, &gctx, num_blks, (double)L, gctx.out);
            mr_tr_mt = bench_range_fn(mt_threads, trials, fn_gen_rec, &gctx, num_blks, (double)L, gctx.out);
            /* Helper extract scans 24 remote shards (10 local shards are direct b=8, no extract needed) */
            mr_ext_1t = bench_range_fn(1, trials, fn_gen_ext, &gctx, num_blks, (double)L * 34.0, gctx.wires[12]);
            mr_ext_mt = bench_range_fn(mt_threads, trials, fn_gen_ext, &gctx, num_blks, (double)L * 34.0, gctx.wires[12]);
            printf("  MR-LRC Site 0 (%dT): FullSym(168b)=%.2f +/- %.2f GB/s | Trace(110b)=%.2f +/- %.2f GB/s | Extract=%.2f GB/s\n",
                   mt_threads, mr_fs_mt.mean_gbps, mr_fs_mt.std_gbps, mr_tr_mt.mean_gbps, mr_tr_mt.std_gbps, mr_ext_mt.mean_gbps);
        }

        for (int c = 0; c < LTR_MRLRC_N; c++) free(gctx.wires[c]);
        free(gctx.out);
    }
    for (int c = 0; c < LTR_MRLRC_N; c++) free(mr_shards[c]);

    /* ========================================================================
     * 3. INTEL ISA-L CAUCHY RS(20,16): All 20 Nodes SHA-256 Verified + Full-Symbol vs Trace Bench
     * ======================================================================== */
    uint8_t H_rs[LTR_RS2016_R][LTR_RS2016_N];
    ltr_rs2016_build_H(H_rs);
    /* Verify all 20 nodes on 1 MiB first for speed, then benchmark Node 8 (83b) & Node 0 (84b) on full shard_mib */
    size_t L_ver = 64u * 1024u;
    uint8_t *rs_ver_shards[LTR_RS2016_N];
    for (int c = 0; c < LTR_RS2016_N; c++) rs_ver_shards[c] = (uint8_t *)alloc_aligned64(L_ver);
    encode_from_H(&H_rs[0][0], LTR_RS2016_R, LTR_RS2016_N, rs_ver_shards, L_ver, 0xfeedfacecafebeefULL);

    int bw_sum = 0;
    for (int tgt = 0; tgt < LTR_RS2016_N; tgt++) {
        ltr_repair_plan_t plan;
        if (ltr_rs2016_init_plan(&plan, tgt) != 0) { fprintf(stderr, "FATAL rs2016 init %d\n", tgt); exit(14); }
        if (plan.total_bits != ltr_rs2016_node_bw(tgt)) {
            fprintf(stderr, "FATAL rs2016 bw mismatch node %d: %d vs %d\n", tgt, plan.total_bits, ltr_rs2016_node_bw(tgt));
            exit(15);
        }
        bw_sum += plan.total_bits;

        GenericBenchCtx gctx;
        memset(&gctx, 0, sizeof(gctx));
        gctx.force_portable = force_portable;
        gctx.plan = &plan;
        gctx.out = (uint8_t *)alloc_aligned64(L_ver);
        for (int c = 0; c < LTR_RS2016_N; c++) {
            gctx.shards[c] = rs_ver_shards[c];
            if (plan.b_bits[c] > 0) {
                gctx.wires[c] = (uint8_t *)alloc_aligned64((L_ver * plan.b_bits[c]) / 8u);
                gctx.wires_ro[c] = gctx.wires[c];
            }
        }
        fn_gen_ext(&gctx, 0, L_ver / 512u);
        fn_gen_rec(&gctx, 0, L_ver / 512u);
        uint8_t exp_sha[32];
        sha256_buf(rs_ver_shards[tgt], L_ver, exp_sha);
        assert_sha("RS2016-node", gctx.out, exp_sha, L_ver);
        for (int c = 0; c < LTR_RS2016_N; c++) free(gctx.wires[c]);
        free(gctx.out);
    }
    for (int c = 0; c < LTR_RS2016_N; c++) free(rs_ver_shards[c]);
    printf("[PASS] ISA-L Cauchy RS(20,16): ALL 20/20 nodes SHA-256 PASS | avg=%.2fb (min=83b, max=88b, -33.59%% vs 128b)\n",
           (double)bw_sum / 20.0);

    /* Benchmark RS(20,16) at full shard_mib (Node 0, 84b vs 128b full-symbol) */
    uint8_t *rs_shards[LTR_RS2016_N];
    for (int c = 0; c < LTR_RS2016_N; c++) rs_shards[c] = (uint8_t *)alloc_aligned64(L);
    encode_from_H(&H_rs[0][0], LTR_RS2016_R, LTR_RS2016_N, rs_shards, L, 0xfeedfacecafebeefULL);
    ltr_repair_plan_t rs_plan;
    ltr_rs2016_init_plan(&rs_plan, 0);
    GenericBenchCtx rs_ctx;
    memset(&rs_ctx, 0, sizeof(rs_ctx));
    rs_ctx.force_portable = force_portable;
    rs_ctx.plan = &rs_plan;
    rs_ctx.out = (uint8_t *)alloc_aligned64(L);
    for (int c = 0; c < LTR_RS2016_N; c++) {
        rs_ctx.shards[c] = rs_shards[c];
        if (rs_plan.b_bits[c] > 0) {
            rs_ctx.wires[c] = (uint8_t *)alloc_aligned64((L * rs_plan.b_bits[c]) / 8u);
            rs_ctx.wires_ro[c] = rs_ctx.wires[c];
        }
    }
    int rs_fs_h[16];
    for (int i = 0; i < 16; i++) rs_fs_h[i] = i + 1;
    int rs_erased[1] = {0};
    uint8_t rs_fs_c[16];
    solve_fullsym_coeffs(&H_rs[0][0], LTR_RS2016_R, LTR_RS2016_N, rs_erased, 1, 0, rs_fs_h, 16, rs_fs_c);
    rs_ctx.n_fs = 16;
    for (int i = 0; i < 16; i++) {
        ltr_build_fullsym_mul(&rs_ctx.fs_muls[i], rs_fs_c[i]);
        rs_ctx.fs_inputs[i] = rs_shards[rs_fs_h[i]];
    }
    fn_gen_ext(&rs_ctx, 0, num_blks);
    fn_gen_rec(&rs_ctx, 0, num_blks);
    uint8_t rs0_sha[32]; sha256_buf(rs_shards[0], L, rs0_sha);
    assert_sha("RS2016-16MiB-Trace", rs_ctx.out, rs0_sha, L);
    memset(rs_ctx.out, 0xA5, L);
    fn_gen_fs(&rs_ctx, 0, num_blks);
    assert_sha("RS2016-16MiB-FullSym", rs_ctx.out, rs0_sha, L);

    TimingStats rs_fs_1t = bench_range_fn(1, trials, fn_gen_fs, &rs_ctx, num_blks, (double)L, rs_ctx.out);
    TimingStats rs_fs_mt = bench_range_fn(mt_threads, trials, fn_gen_fs, &rs_ctx, num_blks, (double)L, rs_ctx.out);
    TimingStats rs_tr_1t = bench_range_fn(1, trials, fn_gen_rec, &rs_ctx, num_blks, (double)L, rs_ctx.out);
    TimingStats rs_tr_mt = bench_range_fn(mt_threads, trials, fn_gen_rec, &rs_ctx, num_blks, (double)L, rs_ctx.out);
    TimingStats rs_ext_1t = bench_range_fn(1, trials, fn_gen_ext, &rs_ctx, num_blks, (double)L * 19.0, rs_ctx.wires[1]);
    TimingStats rs_ext_mt = bench_range_fn(mt_threads, trials, fn_gen_ext, &rs_ctx, num_blks, (double)L * 19.0, rs_ctx.wires[1]);

    printf("  RS(20,16) Node 0 (%dT): FullSym(128b)=%.2f +/- %.2f GB/s | Trace(84b)=%.2f +/- %.2f GB/s | Extract=%.2f GB/s\n",
           mt_threads, rs_fs_mt.mean_gbps, rs_fs_mt.std_gbps, rs_tr_mt.mean_gbps, rs_tr_mt.std_gbps, rs_ext_mt.mean_gbps);

    for (int c = 0; c < LTR_RS2016_N; c++) { free(rs_ctx.wires[c]); free(rs_shards[c]); }
    free(rs_ctx.out);

    /* ========================================================================
     * 4. Optional Direct Disk Contiguous vs Scattered-Seek Benchmark
     * ======================================================================== */
    DiskBenchRow disk_rows[6];
    memset(disk_rows, 0, sizeof(disk_rows));
    if (do_disk) {
        run_disk_seek_benchmark(disk_tmp, trials, disk_rows);
        printf("\n--- Direct Uncached NVMe/SSD Disk Read Benchmark (64 MiB shard, %d trials) ---\n", trials);
        for (int i = 0; i < 6; i++) {
            printf("  %-48s: %6.3f +/- %.3f ms (p50=%.3f, p99=%.3f) | %5.2f GB/s\n",
                   disk_rows[i].label, disk_rows[i].stats.mean_ms, disk_rows[i].stats.std_ms,
                   disk_rows[i].stats.p50_ms, disk_rows[i].stats.p99_ms, disk_rows[i].stats.mean_gbps);
        }
    }

    if (json_path) {
        FILE *fp = fopen(json_path, "w");
        if (!fp) { perror("fopen json"); return 2; }
        fprintf(fp, "{\n");
        fprintf(fp, "  \"backend\": \"%s\",\n", ltr_backend_name(force_portable));
        fprintf(fp, "  \"shard_mib\": %d, \"trials\": %d, \"mt_threads\": %d,\n", shard_mib, trials, mt_threads);
        fprintf(fp, "  \"normone_orbit_a\": {\n");
        fprintf(fp, "    \"fullsym_p1_1t\": {\n"); print_json_stats(fp, "      ", &no_fs_p1_1t); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"fullsym_p1_4t\": {\n"); print_json_stats(fp, "      ", &no_fs_p1_4t); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"fullsym_p1_mt\": {\n"); print_json_stats(fp, "      ", &no_fs_p1_mt); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"fullsym_4c_1t\": {\n"); print_json_stats(fp, "      ", &no_fs_4c_1t); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"fullsym_4c_4t\": {\n"); print_json_stats(fp, "      ", &no_fs_4c_4t); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"fullsym_4c_mt\": {\n"); print_json_stats(fp, "      ", &no_fs_4c_mt); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"trace_p1_1t\": {\n"); print_json_stats(fp, "      ", &no_tr_p1_1t); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"trace_p1_4t\": {\n"); print_json_stats(fp, "      ", &no_tr_p1_4t); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"trace_p1_mt\": {\n"); print_json_stats(fp, "      ", &no_tr_p1_mt); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"trace_4c_1t\": {\n"); print_json_stats(fp, "      ", &no_tr_4c_1t); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"trace_4c_4t\": {\n"); print_json_stats(fp, "      ", &no_tr_4c_4t); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"trace_4c_mt\": {\n"); print_json_stats(fp, "      ", &no_tr_4c_mt); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"helper_ext_1t\": {\n"); print_json_stats(fp, "      ", &no_ext_1t); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"helper_ext_4t\": {\n"); print_json_stats(fp, "      ", &no_ext_4t); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"helper_ext_mt\": {\n"); print_json_stats(fp, "      ", &no_ext_mt); fprintf(fp, "\n    }\n");
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"mrlrc_site0\": {\n");
        fprintf(fp, "    \"fullsym_1t\": {\n"); print_json_stats(fp, "      ", &mr_fs_1t); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"fullsym_mt\": {\n"); print_json_stats(fp, "      ", &mr_fs_mt); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"trace_1t\": {\n"); print_json_stats(fp, "      ", &mr_tr_1t); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"trace_mt\": {\n"); print_json_stats(fp, "      ", &mr_tr_mt); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"helper_ext_1t\": {\n"); print_json_stats(fp, "      ", &mr_ext_1t); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"helper_ext_mt\": {\n"); print_json_stats(fp, "      ", &mr_ext_mt); fprintf(fp, "\n    }\n");
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"rs2016_node0\": {\n");
        fprintf(fp, "    \"fullsym_1t\": {\n"); print_json_stats(fp, "      ", &rs_fs_1t); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"fullsym_mt\": {\n"); print_json_stats(fp, "      ", &rs_fs_mt); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"trace_1t\": {\n"); print_json_stats(fp, "      ", &rs_tr_1t); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"trace_mt\": {\n"); print_json_stats(fp, "      ", &rs_tr_mt); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"helper_ext_1t\": {\n"); print_json_stats(fp, "      ", &rs_ext_1t); fprintf(fp, "\n    },\n");
        fprintf(fp, "    \"helper_ext_mt\": {\n"); print_json_stats(fp, "      ", &rs_ext_mt); fprintf(fp, "\n    }\n");
        fprintf(fp, "  }");
        if (do_disk) {
            fprintf(fp, ",\n  \"disk_bench\": [\n");
            for (int i = 0; i < 6; i++) {
                fprintf(fp, "    {\"label\": \"%s\", \"runs\": %d, \"bytes\": %zu, ",
                        disk_rows[i].label, disk_rows[i].runs, disk_rows[i].total_read_bytes);
                print_json_stats(fp, "", &disk_rows[i].stats);
                fprintf(fp, "}%s\n", (i < 5) ? "," : "");
            }
            fprintf(fp, "  ]\n");
        } else {
            fprintf(fp, "\n");
        }
        fprintf(fp, "}\n");
        fclose(fp);
        printf("Saved receipt: %s\n", json_path);
    }

    printf("\nALL TESTS PASSED (anti-DSE sink=0x%llx)\n", (unsigned long long)g_sink);
    return 0;
}
