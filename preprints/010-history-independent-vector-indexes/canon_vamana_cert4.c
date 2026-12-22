/*
 * Bet #1 (History-Independent Vector Indexes — Cert4/Cert8-Accelerated Canonical Vamana)
 * High-performance ARM64 Apple M4 Pro SME2 Vertical-ZA (svmopa_za32_s8_m, 3.03 TMAC/s)
 * + NEON + Accelerate engine.
 *
 * Preserves 100% FIPS 180-4 SHA-256 BYTE-IDENTITY (both serialized graph AND full
 * (G, C_L, A_L) state) and 100% STRONG HISTORY INDEPENDENCE while accelerating
 * zero-slack exact refill scans and RobustPrune repairs:
 *
 *   1. Persistent Canonical Per-Vector Cert8 Index (100% SHI — function of (v, K) only):
 *        - Fixed key-seeded exact orthogonal SRHT (2-round WHT + Householder block mix)
 *        - Symmetric int8 quantization in 32-column SME2 tiles (shared tile scale S_bt)
 *        - Exact FP64 per-vector residual norm bound eps_i = ||r_i - S_bt * q_i||_2
 *   2. 2-Hop Tight Initial Upper Bound tau_init(u):
 *        - Exact canon_sqdist on 2-hop neighbors of topL[u][0..1] + top-16 of saved topL[x]
 *   3. Adaptive Dual-Path Vertical-ZA SME2 Exact Lower-Bound Pruning (0% False Negatives):
 *        - Path A (m < 480 or d < 512): Persistent full-dim rotated Cert8 Vertical-ZA SME2
 *          (32x32 outer products, 16-wide SVE vectorized itau, 1 svptest_any per 1,024 dots)
 *          -> exact FP32 canon_sqdist on ~0.35% survivors (>99.6% pruned!)
 *        - Path B (m >= 480 and d >= 512): Ephemeral 2-stage progressive subspace-Cert8
 *          (exact FP32 q_0 = mean(U) + top-256 WHT-Cert8 + next-128 WHT-Cert8 = 385 dims),
 *          built via AMX LAPACK (ssyevd + sgeqrf/sorgqr),
 *          256-bucket O(N) counting sort by (p_0 desc, p_perp1 asc) into 32-col SME2 tiles,
 *          Vertical-ZA SME2 Stage 1 -> 128d NEON vdotq_s32 Stage 2 -> exact FP32 Stage 3
 *          (>99.7% exact fp32 evaluations pruned!). All ephemeral buffers freed before return!
 *   4. Exact Incremental RobustPrune:
 *        - Skips full prune whenever x was NOT in N_old(p) (0 evals if deg==R, <=R-1 if deg<R)
 */

#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#include <arm_neon.h>
#include <arm_sme.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static inline double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec * 1e-6;
}

static void *aligned_alloc_64(size_t nbytes) {
    size_t sz = (nbytes + 63u) & ~(size_t)63u;
    if (sz == 0) sz = 64;
    void *ptr = NULL;
    if (posix_memalign(&ptr, 64, sz) != 0) return NULL;
    return ptr;
}

static void *aligned_calloc_64(size_t nbytes) {
    size_t sz = (nbytes + 63u) & ~(size_t)63u;
    if (sz == 0) sz = 64;
    void *ptr = aligned_alloc_64(sz);
    if (ptr) memset(ptr, 0, sz);
    return ptr;
}

/* =========================================================================
 * SipHash-2-4
 * ========================================================================= */
#define ROTL64(x, b) (uint64_t)(((x) << (b)) | ((x) >> (64 - (b))))
#define SIPROUND            \
    do {                    \
        v0 += v1;           \
        v1 = ROTL64(v1, 13);\
        v1 ^= v0;           \
        v0 = ROTL64(v0, 32);\
        v2 += v3;           \
        v3 = ROTL64(v3, 16);\
        v3 ^= v2;           \
        v0 += v3;           \
        v3 = ROTL64(v3, 21);\
        v3 ^= v0;           \
        v2 += v1;           \
        v1 = ROTL64(v1, 17);\
        v1 ^= v2;           \
        v2 = ROTL64(v2, 32);\
    } while (0)

uint64_t siphash24_u64(uint64_t k0, uint64_t k1, uint64_t msg) {
    uint64_t v0 = 0x736f6d6570736575ULL ^ k0;
    uint64_t v1 = 0x646f72616e646f6dULL ^ k1;
    uint64_t v2 = 0x6c7967656e657261ULL ^ k0;
    uint64_t v3 = 0x7465646279746573ULL ^ k1;
    uint64_t b = ((uint64_t)8) << 56;
    v3 ^= msg; SIPROUND; SIPROUND; v0 ^= msg;
    v3 ^= b;   SIPROUND; SIPROUND; v0 ^= b;
    v2 ^= 0xffULL; SIPROUND; SIPROUND; SIPROUND; SIPROUND;
    return v0 ^ v1 ^ v2 ^ v3;
}

/* =========================================================================
 * FIPS 180-4 SHA-256
 * ========================================================================= */
typedef struct { uint32_t state[8]; uint64_t bitlen; uint8_t buf[64]; size_t buflen; } Sha256Ctx;

static const uint32_t SHA256_K[64] = {
    0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
    0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
    0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
    0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
    0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
    0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
    0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
    0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) { return (x >> n) | (x << (32 - n)); }

static void sha256_transform(Sha256Ctx *ctx, const uint8_t block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++)
        w[i] = ((uint32_t)block[i*4] << 24) | ((uint32_t)block[i*4+1] << 16) |
               ((uint32_t)block[i*4+2] << 8) | ((uint32_t)block[i*4+3]);
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i-15], 7) ^ rotr32(w[i-15], 18) ^ (w[i-15] >> 3);
        uint32_t s1 = rotr32(w[i-2], 17) ^ rotr32(w[i-2], 19) ^ (w[i-2] >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    uint32_t a=ctx->state[0], b=ctx->state[1], c=ctx->state[2], d=ctx->state[3];
    uint32_t e=ctx->state[4], f=ctx->state[5], g=ctx->state[6], h=ctx->state[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + SHA256_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;
        h = g; g = f; f = e; e = d + temp1;
        d = c; c = b; b = a; a = temp1 + temp2;
    }
    ctx->state[0]+=a; ctx->state[1]+=b; ctx->state[2]+=c; ctx->state[3]+=d;
    ctx->state[4]+=e; ctx->state[5]+=f; ctx->state[6]+=g; ctx->state[7]+=h;
}

static void sha256_init(Sha256Ctx *ctx) {
    ctx->state[0]=0x6a09e667u; ctx->state[1]=0xbb67ae85u; ctx->state[2]=0x3c6ef372u; ctx->state[3]=0xa54ff53au;
    ctx->state[4]=0x510e527fu; ctx->state[5]=0x9b05688cu; ctx->state[6]=0x1f83d9abu; ctx->state[7]=0x5be0cd19u;
    ctx->bitlen = 0; ctx->buflen = 0;
}

static void sha256_update(Sha256Ctx *ctx, const void *data_ptr, size_t len) {
    const uint8_t *data = (const uint8_t *)data_ptr;
    size_t i = 0;
    if (ctx->buflen > 0) {
        while (i < len && ctx->buflen < 64) ctx->buf[ctx->buflen++] = data[i++];
        if (ctx->buflen == 64) { sha256_transform(ctx, ctx->buf); ctx->bitlen += 512; ctx->buflen = 0; }
    }
    while (i + 64 <= len) { sha256_transform(ctx, data + i); ctx->bitlen += 512; i += 64; }
    while (i < len) ctx->buf[ctx->buflen++] = data[i++];
}

static void sha256_final(Sha256Ctx *ctx, uint8_t out[32]) {
    uint64_t total_bits = ctx->bitlen + (uint64_t)ctx->buflen * 8ULL;
    ctx->buf[ctx->buflen++] = 0x80;
    if (ctx->buflen > 56) {
        while (ctx->buflen < 64) ctx->buf[ctx->buflen++] = 0;
        sha256_transform(ctx, ctx->buf); ctx->buflen = 0;
    }
    while (ctx->buflen < 56) ctx->buf[ctx->buflen++] = 0;
    for (int i = 0; i < 8; i++) ctx->buf[56 + i] = (uint8_t)(total_bits >> (56 - 8 * i));
    sha256_transform(ctx, ctx->buf);
    for (int i = 0; i < 8; i++) {
        out[i*4]   = (uint8_t)(ctx->state[i] >> 24);
        out[i*4+1] = (uint8_t)(ctx->state[i] >> 16);
        out[i*4+2] = (uint8_t)(ctx->state[i] >> 8);
        out[i*4+3] = (uint8_t)(ctx->state[i]);
    }
}

void sha256_bytes_hex(const uint8_t *data, size_t len, char hex_out[65]) {
    Sha256Ctx ctx; uint8_t digest[32];
    sha256_init(&ctx); sha256_update(&ctx, data, len); sha256_final(&ctx, digest);
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 32; i++) { hex_out[i*2] = HEX[digest[i] >> 4]; hex_out[i*2+1] = HEX[digest[i] & 0xF]; }
    hex_out[64] = '\0';
}

/* =========================================================================
 * Canonical Deterministic NEON Dot Product & Squared L2 Distance
 * BIT-IDENTICAL to canon_vamana.c!
 * ========================================================================= */
static inline float canon_dot(const float *a, const float *b, int d) {
    float32x4_t s0 = vdupq_n_f32(0.0f), s1 = vdupq_n_f32(0.0f);
    float32x4_t s2 = vdupq_n_f32(0.0f), s3 = vdupq_n_f32(0.0f);
    int i = 0;
    for (; i + 16 <= d; i += 16) {
        s0 = vfmaq_f32(s0, vld1q_f32(a + i),      vld1q_f32(b + i));
        s1 = vfmaq_f32(s1, vld1q_f32(a + i + 4),  vld1q_f32(b + i + 4));
        s2 = vfmaq_f32(s2, vld1q_f32(a + i + 8),  vld1q_f32(b + i + 8));
        s3 = vfmaq_f32(s3, vld1q_f32(a + i + 12), vld1q_f32(b + i + 12));
    }
    s0 = vaddq_f32(vaddq_f32(s0, s1), vaddq_f32(s2, s3));
    float sum = vaddvq_f32(s0);
    for (; i < d; i++) sum += a[i] * b[i];
    return sum;
}

static inline float canon_sqdist(const float *a, const float *b, int d) {
    float d2 = 2.0f - 2.0f * canon_dot(a, b, d);
    return (d2 > 0.0f) ? d2 : 0.0f;
}

static inline int32_t neon_dot_s8(const int8_t *a, const int8_t *b, int d) {
    int32x4_t s0 = vdupq_n_s32(0), s1 = vdupq_n_s32(0);
    int32x4_t s2 = vdupq_n_s32(0), s3 = vdupq_n_s32(0);
    int i = 0;
    for (; i + 64 <= d; i += 64) {
        s0 = vdotq_s32(s0, vld1q_s8(a + i),      vld1q_s8(b + i));
        s1 = vdotq_s32(s1, vld1q_s8(a + i + 16), vld1q_s8(b + i + 16));
        s2 = vdotq_s32(s2, vld1q_s8(a + i + 32), vld1q_s8(b + i + 32));
        s3 = vdotq_s32(s3, vld1q_s8(a + i + 48), vld1q_s8(b + i + 48));
    }
    for (; i + 16 <= d; i += 16) s0 = vdotq_s32(s0, vld1q_s8(a + i), vld1q_s8(b + i));
    s0 = vaddq_s32(vaddq_s32(s0, s1), vaddq_s32(s2, s3));
    return vaddvq_s32(s0);
}

/* =========================================================================
 * Orthonormal Fast Walsh-Hadamard & SRHT Transforms
 * ========================================================================= */
static inline void wht_f64_inplace(double *x, int n) {
    for (int h = 1; h < n; h <<= 1) {
        for (int i = 0; i < n; i += (h << 1)) {
            for (int j = i; j < i + h; j++) {
                double a = x[j], b = x[j + h];
                x[j] = a + b; x[j + h] = a - b;
            }
        }
    }
    double inv = 1.0 / sqrt((double)n);
    for (int i = 0; i < n; i++) x[i] *= inv;
}

static inline void wht_f32_inplace(float *x, int n) {
    /* h = 1 */
    for (int i = 0; i < n; i += 2) {
        float a = x[i], b = x[i + 1];
        x[i] = a + b; x[i + 1] = a - b;
    }
    /* h = 2 */
    for (int i = 0; i < n; i += 4) {
        float a0 = x[i], b0 = x[i + 2], a1 = x[i + 1], b1 = x[i + 3];
        x[i] = a0 + b0; x[i + 2] = a0 - b0;
        x[i + 1] = a1 + b1; x[i + 3] = a1 - b1;
    }
    /* h >= 4: NEON vectorized! */
    for (int h = 4; h < n; h <<= 1) {
        int step = h << 1;
        for (int i = 0; i < n; i += step) {
            for (int j = i; j < i + h; j += 4) {
                float32x4_t a = vld1q_f32(x + j);
                float32x4_t b = vld1q_f32(x + j + h);
                vst1q_f32(x + j,     vaddq_f32(a, b));
                vst1q_f32(x + j + h, vsubq_f32(a, b));
            }
        }
    }
    float32x4_t vinv = vdupq_n_f32(1.0f / sqrtf((float)n));
    for (int i = 0; i < n; i += 4) vst1q_f32(x + i, vmulq_f32(vld1q_f32(x + i), vinv));
}

static void srht_transform_f64(
    const float *v_in, double *out, int d, int block_H,
    const int8_t *signs1, const int8_t *signs2
) {
    int n_blocks = d / block_H;
    for (int j = 0; j < d; j++) out[j] = (double)v_in[j] * (double)signs1[j];
    for (int b = 0; b < n_blocks; b++) wht_f64_inplace(out + b * block_H, block_H);
    if (n_blocks > 1) {
        double coeff = 2.0 / (double)n_blocks;
        for (int j = 0; j < block_H; j++) {
            double s = 0.0;
            for (int b = 0; b < n_blocks; b++) s += out[b * block_H + j];
            double t = coeff * s;
            for (int b = 0; b < n_blocks; b++) out[b * block_H + j] -= t;
        }
    }
    for (int j = 0; j < d; j++) out[j] *= (double)signs2[j];
    for (int b = 0; b < n_blocks; b++) wht_f64_inplace(out + b * block_H, block_H);
}

static inline void quantize_cert8_f64_with_scale(
    const double *r, int K, float sc_f, int8_t *q_out,
    float *eps_out, float *norm_hat_out, float *norm_raw_out
) {
    double sc_exact = (double)sc_f, inv_sc = 1.0 / sc_exact;
    double res_sq = 0.0, hat_sq = 0.0, raw_sq = 0.0;
    for (int j = 0; j < K; j++) {
        double v = r[j]; raw_sq += v * v;
        long qi = llround(v * inv_sc);
        if (qi > 127) qi = 127; if (qi < -127) qi = -127;
        q_out[j] = (int8_t)qi;
        double vh = (double)qi * sc_exact, diff = v - vh;
        res_sq += diff * diff; hat_sq += vh * vh;
    }
    *eps_out      = (float)(sqrt(res_sq) * (1.0 + 1e-5) + 1e-7);
    *norm_hat_out = (float)(sqrt(hat_sq) * (1.0 + 1e-5));
    *norm_raw_out = (float)(sqrt(raw_sq) * (1.0 + 1e-5));
}

static inline void quantize_cert8_f32_with_scale(
    const float *r, int K, float sc_f, int8_t *q_out,
    float *eps_out, float *norm_hat_out, float *norm_raw_out
) {
    float inv_sc = 1.0f / sc_f;
    float res_sq = 0.0f, hat_sq = 0.0f, raw_sq = 0.0f;
    for (int j = 0; j < K; j++) {
        float v = r[j]; raw_sq += v * v;
        int qi = (int)lrintf(v * inv_sc);
        if (qi > 127) qi = 127; if (qi < -127) qi = -127;
        q_out[j] = (int8_t)qi;
        float vh = (float)qi * sc_f, diff = v - vh;
        res_sq += diff * diff; hat_sq += vh * vh;
    }
    *eps_out      = sqrtf(res_sq) * 1.0002f + 1e-6f;
    *norm_hat_out = sqrtf(hat_sq) * 1.0002f;
    *norm_raw_out = sqrtf(raw_sq) * 1.0002f;
}

static inline void quantize_cert8_f32_auto(
    const float *r, int K, int8_t *q_out,
    float *scale_out, float *eps_out, float *norm_hat_out, float *norm_raw_out
) {
    float ma = 0.0f;
    for (int j = 0; j < K; j++) { float a = fabsf(r[j]); if (a > ma) ma = a; }
    float sc_f = (ma > 1e-12f) ? (ma / 127.0f) : 1e-12f;
    if (sc_f < 1e-12f) sc_f = 1e-12f;
    *scale_out = sc_f;
    quantize_cert8_f32_with_scale(r, K, sc_f, q_out, eps_out, norm_hat_out, norm_raw_out);
}

static inline void pack_sme32_tile(const int8_t *src32_rowmajor, int8_t *dst_tile, int K) {
    int k4_n = K >> 2;
    for (int k4 = 0; k4 < k4_n; k4++) {
        int8_t *out0 = dst_tile + (size_t)k4 * 128, *out1 = out0 + 64;
        for (int r = 0; r < 16; r++) {
            memcpy(out0 + r * 4, src32_rowmajor + (size_t)r * K + k4 * 4, 4);
            memcpy(out1 + r * 4, src32_rowmajor + (size_t)(r + 16) * K + k4 * 4, 4);
        }
    }
}

static void pack_sme32_matrix(const int8_t *src, int8_t *dst, int M, int K) {
    int n_tiles = (M + 31) / 32, k4_n = K >> 2;
    for (int t = 0; t < n_tiles; t++) {
        int8_t *tdst = dst + (size_t)t * K * 32;
        for (int k4 = 0; k4 < k4_n; k4++) {
            int8_t *out0 = tdst + (size_t)k4 * 128, *out1 = out0 + 64;
            for (int r = 0; r < 16; r++) {
                int r0 = t * 32 + r, r1 = r0 + 16;
                if (r0 < M) memcpy(out0 + r * 4, src + (size_t)r0 * K + k4 * 4, 4); else memset(out0 + r * 4, 0, 4);
                if (r1 < M) memcpy(out1 + r * 4, src + (size_t)r1 * K + k4 * 4, 4); else memset(out1 + r * 4, 0, 4);
            }
        }
    }
}

static void pack_queries_from_sme32(const int8_t *B_pack, const int *q_slots, int M, int K, int8_t *A_pack) {
    int n_atiles = (M + 31) / 32, k4_n = K >> 2;
    for (int at = 0; at < n_atiles; at++) {
        int8_t *tdst = A_pack + (size_t)at * K * 32;
        const int8_t *src_ptrs[32];
        for (int r = 0; r < 32; r++) {
            int qr = at * 32 + r;
            if (qr < M) {
                int s = q_slots[qr], bt = s >> 5, sub = s & 31;
                src_ptrs[r] = B_pack + (size_t)bt * K * 32 + (sub >> 4) * 64 + (sub & 15) * 4;
            } else src_ptrs[r] = NULL;
        }
        for (int k4 = 0; k4 < k4_n; k4++) {
            int8_t *out0 = tdst + (size_t)k4 * 128, *out1 = out0 + 64;
            size_t koff = (size_t)k4 * 128;
            for (int r = 0; r < 16; r++) {
                if (src_ptrs[r]) memcpy(out0 + r * 4, src_ptrs[r] + koff, 4); else memset(out0 + r * 4, 0, 4);
                if (src_ptrs[r + 16]) memcpy(out1 + r * 4, src_ptrs[r + 16] + koff, 4); else memset(out1 + r * 4, 0, 4);
            }
        }
    }
}

/* =========================================================================
 * Data Structures
 * ========================================================================= */
typedef struct { int slot; float dist; uint64_t pi; uint64_t ext_id; } Cand;

static inline int cand_less(const Cand *a, const Cand *b) {
    if (a->dist != b->dist) return a->dist < b->dist;
    if (a->pi != b->pi) return a->pi < b->pi;
    return a->ext_id < b->ext_id;
}

static int cmp_cand_qsort(const void *pa, const void *pb) {
    const Cand *a = (const Cand *)pa, *b = (const Cand *)pb;
    if (a->dist < b->dist) return -1; if (a->dist > b->dist) return 1;
    if (a->pi < b->pi) return -1;     if (a->pi > b->pi) return 1;
    if (a->ext_id < b->ext_id) return -1; if (a->ext_id > b->ext_id) return 1;
    return 0;
}

typedef struct { int slot; uint64_t pi; uint64_t ext_id; } PiEntry;

static int cmp_pi_entry(const void *pa, const void *pb) {
    const PiEntry *a = (const PiEntry *)pa, *b = (const PiEntry *)pb;
    if (a->pi < b->pi) return -1; if (a->pi > b->pi) return 1;
    if (a->ext_id < b->ext_id) return -1; if (a->ext_id > b->ext_id) return 1;
    return 0;
}

typedef struct { int *data; int len; int cap; } IntVec;

static inline void ivec_push(IntVec *v, int val) {
    if (v->len == v->cap) {
        int nc = (v->cap == 0) ? 16 : v->cap * 2;
        v->data = (int *)realloc(v->data, (size_t)nc * sizeof(int));
        v->cap = nc;
    }
    v->data[v->len++] = val;
}

static inline void ivec_remove_swap(IntVec *v, int val) {
    for (int i = 0; i < v->len; i++) if (v->data[i] == val) { v->data[i] = v->data[--v->len]; return; }
}

typedef struct {
    int N_cap, N_alive, dim, R, skip_r, R_tot, L, slack, L_buf;
    float alpha;
    uint64_t key0, key1;
    int entry_mode, entry_count, entries[32], n_threads;

    float *vecs;
    uint64_t *ext_ids;
    uint64_t *pis;
    uint8_t *alive;
    int64_t *centroid_fp;

    int *topL_slots;
    float *topL_dists;
    int *topL_len;
    IntVec *rev_pool;

    int *adj, *deg;
    PiEntry *pi_order;
    int *slot_to_pirank;

    int cert8_block_H;
    int8_t *srht_s1, *srht_s2;
    int n_btiles32, N_pad32;
    int8_t *cert8_B_pack;
    float *cert8_scale, *cert8_eps, *cert8_norm_hat, *cert8_norm_raw, *vec_sqnorm;
    float *tile_scale, *tile_inv_scale, *tile_max_ep, *tile_max_vn;
} CanonVamanaCert4;

typedef struct {
    int64_t nodes_in_topL_affected;
    int64_t nodes_with_graph_edge_to_x;
    int64_t nodes_adj_changed;
    int64_t edges_touched;
    int64_t scans_performed;
    int64_t total_pairs_considered;
    int64_t stage1_survivors;
    int64_t exact_fp32_evals;
    int64_t used_subspace_path;
    double wall_ms;
    double scan_ms;
    double prune_ms;
} DeleteStatsCert4;

typedef struct { float val; int idx; } HeapItem;

static inline void minheap_sift_down(HeapItem *h, int k, int i) {
    while (1) {
        int l = 2 * i + 1, r = l + 1, sm = i;
        if (l < k && h[l].val < h[sm].val) sm = l;
        if (r < k && h[r].val < h[sm].val) sm = r;
        if (sm == i) break;
        HeapItem tmp = h[i]; h[i] = h[sm]; h[sm] = tmp; i = sm;
    }
}

typedef struct { CanonVamanaCert4 *cv; int tid, nt; } Cert8BuildArg;

static void *cert8_build_worker(void *arg) {
    Cert8BuildArg *a = (Cert8BuildArg *)arg;
    CanonVamanaCert4 *cv = a->cv;
    int n_bt = cv->n_btiles32, dim = cv->dim;
    int bt_s = (n_bt * a->tid) / a->nt, bt_e = (n_bt * (a->tid + 1)) / a->nt;
    double *r_vec = (double *)malloc((size_t)dim * sizeof(double));
    int8_t *q_tile = (int8_t *)malloc((size_t)32 * dim);
    /* Fixed canonical per-vector scale (4.4*sigma / 127) -> 100% strict per-vector SHI
     * AND tight tile32_max_eps (~0.0128, mean_eps=0.0101) with <0.001% coord clipping! */
    float S_fixed = (4.4f / sqrtf((float)dim)) / 127.0f;
    float inv_S_fixed = 1.0f / S_fixed;

    for (int bt = bt_s; bt < bt_e; bt++) {
        cv->tile_scale[bt] = S_fixed;
        cv->tile_inv_scale[bt] = inv_S_fixed;
        float mep = 0.0f, mvn = 0.0f;
        for (int sub = 0; sub < 32; sub++) {
            int slot = bt * 32 + sub;
            int8_t *qrow = q_tile + (size_t)sub * dim;
            if (slot < cv->N_cap) {
                const float *vi = cv->vecs + (size_t)slot * dim;
                cv->vec_sqnorm[slot] = canon_dot(vi, vi, dim);
                srht_transform_f64(vi, r_vec, dim, cv->cert8_block_H, cv->srht_s1, cv->srht_s2);
                quantize_cert8_f64_with_scale(
                    r_vec, dim, S_fixed, qrow,
                    &cv->cert8_eps[slot], &cv->cert8_norm_hat[slot], &cv->cert8_norm_raw[slot]
                );
                cv->cert8_scale[slot] = S_fixed;
                if (cv->cert8_eps[slot] > mep) mep = cv->cert8_eps[slot];
                if (cv->cert8_norm_raw[slot] > mvn) mvn = cv->cert8_norm_raw[slot];
            } else {
                memset(qrow, 0, (size_t)dim);
                cv->cert8_scale[slot] = S_fixed;
                cv->cert8_eps[slot] = 0.0f; cv->cert8_norm_hat[slot] = 0.0f; cv->cert8_norm_raw[slot] = 0.0f;
            }
        }
        cv->tile_max_ep[bt] = mep; cv->tile_max_vn[bt] = mvn;
        pack_sme32_tile(q_tile, cv->cert8_B_pack + (size_t)bt * dim * 32, dim);
    }
    free(r_vec); free(q_tile);
    return NULL;
}

/* =========================================================================
 * Canonical RobustPrune + Exact Incremental RobustPrune
 * ========================================================================= */
static void canonical_robust_prune_slot(CanonVamanaCert4 *cv, int p) {
    int L_use = cv->topL_len[p]; if (L_use > cv->L) L_use = cv->L;
    const int *cslots = cv->topL_slots + (size_t)p * cv->L_buf;
    const float *cdists = cv->topL_dists + (size_t)p * cv->L_buf;

    uint8_t pruned_stack[2048];
    uint8_t *pruned = (L_use <= 2048) ? pruned_stack : (uint8_t *)malloc((size_t)L_use);
    if (L_use > 0) memset(pruned, 0, (size_t)L_use);

    int out_stack[256];
    int *out_slots = (cv->R_tot <= 256) ? out_stack : (int *)malloc((size_t)cv->R_tot * sizeof(int));
    int out_deg = 0, R = cv->R, dim = cv->dim;
    float alpha2 = cv->alpha * cv->alpha;
    const float *vecs = cv->vecs;

    for (int i = 0; i < L_use && out_deg < R; i++) {
        if (pruned[i]) continue;
        int pstar = cslots[i];
        out_slots[out_deg++] = pstar;
        const float *vpstar = vecs + (size_t)pstar * dim;
        for (int j = i + 1; j < L_use; j++) {
            if (pruned[j]) continue;
            if (alpha2 * canon_sqdist(vpstar, vecs + (size_t)cslots[j] * dim, dim) <= cdists[j]) pruned[j] = 1;
        }
    }
    if (cv->skip_r > 0 && cv->N_alive > 1) {
        int pr = cv->slot_to_pirank[p], na = cv->N_alive, stride = 1;
        for (int s = 0; s < cv->skip_r; s++) {
            int step = (int)((int64_t)stride * (na / (1 << (cv->skip_r > 12 ? 12 : cv->skip_r)) + 1));
            if (step < stride) step = stride;
            int target_slot = cv->pi_order[(pr + step) % na].slot;
            if (target_slot != p) {
                int dup = 0;
                for (int k = 0; k < out_deg; k++) if (out_slots[k] == target_slot) { dup = 1; break; }
                if (!dup && out_deg < cv->R_tot) out_slots[out_deg++] = target_slot;
            }
            stride *= 2;
            if (stride >= na) stride = (stride % (na - 1)) + 1;
        }
    }
    PiEntry pe_stack[256];
    PiEntry *pe = (out_deg <= 256) ? pe_stack : (PiEntry *)malloc((size_t)out_deg * sizeof(PiEntry));
    for (int i = 0; i < out_deg; i++) { int s = out_slots[i]; pe[i] = (PiEntry){ s, cv->pis[s], cv->ext_ids[s] }; }
    qsort(pe, (size_t)out_deg, sizeof(PiEntry), cmp_pi_entry);
    int *adj_row = cv->adj + (size_t)p * cv->R_tot;
    for (int i = 0; i < out_deg; i++) adj_row[i] = pe[i].slot;
    cv->deg[p] = out_deg;

    if (pe != pe_stack) free(pe);
    if (out_slots != out_stack) free(out_slots);
    if (pruned != pruned_stack) free(pruned);
}

static inline void canonical_incremental_prune_no_edge(CanonVamanaCert4 *cv, int p) {
    int dp = cv->deg[p];
    if (dp >= cv->R || cv->topL_len[p] < cv->L) return;
    int y = cv->topL_slots[(size_t)p * cv->L_buf + (cv->L - 1)];
    float dy = cv->topL_dists[(size_t)p * cv->L_buf + (cv->L - 1)];
    int *adj_row = cv->adj + (size_t)p * cv->R_tot;
    const float *vy = cv->vecs + (size_t)y * cv->dim;
    float alpha2 = cv->alpha * cv->alpha; int dim = cv->dim;
    for (int k = 0; k < dp; k++) {
        if (alpha2 * canon_sqdist(cv->vecs + (size_t)adj_row[k] * dim, vy, dim) <= dy) return;
    }
    uint64_t y_pi = cv->pis[y], y_id = cv->ext_ids[y];
    int pos = dp;
    while (pos > 0) {
        int prev = adj_row[pos - 1]; uint64_t p_pi = cv->pis[prev];
        if (p_pi > y_pi || (p_pi == y_pi && cv->ext_ids[prev] > y_id)) { adj_row[pos] = prev; pos--; }
        else break;
    }
    adj_row[pos] = y; cv->deg[p] = dp + 1;
}

static void update_canonical_pi_order(CanonVamanaCert4 *cv) {
    int k = 0;
    for (int i = 0; i < cv->N_cap; i++) if (cv->alive[i]) cv->pi_order[k++] = (PiEntry){ i, cv->pis[i], cv->ext_ids[i] };
    qsort(cv->pi_order, (size_t)k, sizeof(PiEntry), cmp_pi_entry);
    for (int i = 0; i < k; i++) cv->slot_to_pirank[cv->pi_order[i].slot] = i;
}

typedef struct { const CanonVamanaCert4 *cv; const float *mu; int tid, nt; Cand best; int has_best; } MedoidArg;
static void *medoid_worker(void *arg) {
    MedoidArg *a = (MedoidArg *)arg; const CanonVamanaCert4 *cv = a->cv;
    int s = (int)((int64_t)cv->N_cap * a->tid / a->nt), e = (int)((int64_t)cv->N_cap * (a->tid + 1) / a->nt);
    a->has_best = 0;
    for (int i = s; i < e; i++) {
        if (!cv->alive[i]) continue;
        Cand c = { i, canon_sqdist(cv->vecs + (size_t)i * cv->dim, a->mu, cv->dim), cv->pis[i], cv->ext_ids[i] };
        if (!a->has_best || cand_less(&c, &a->best)) { a->best = c; a->has_best = 1; }
    }
    return NULL;
}

static void update_canonical_entries(CanonVamanaCert4 *cv) {
    if (cv->N_alive <= 0) { cv->entry_count = 0; return; }
    if (cv->entry_mode == 1) {
        int ec = cv->entry_count; if (ec > cv->N_alive) ec = cv->N_alive;
        for (int i = 0; i < ec; i++) cv->entries[i] = cv->pi_order[i].slot;
        cv->entry_count = ec; return;
    }
    float *mu = (float *)malloc((size_t)cv->dim * sizeof(float));
    double norm2 = 0.0, inv_scale = 1.0 / (1073741824.0 * (double)cv->N_alive);
    for (int k = 0; k < cv->dim; k++) { double v = (double)cv->centroid_fp[k] * inv_scale; norm2 += v * v; }
    double inv_n = (norm2 > 1e-24) ? (1.0 / sqrt(norm2)) : 1.0;
    for (int k = 0; k < cv->dim; k++) mu[k] = (float)((double)cv->centroid_fp[k] * inv_scale * inv_n);
    int nt = (cv->N_cap < 4096) ? 1 : cv->n_threads;
    pthread_t th[32]; MedoidArg args[32];
    for (int t = 0; t < nt; t++) {
        args[t] = (MedoidArg){ cv, mu, t, nt, {-1, 1e30f, UINT64_MAX, UINT64_MAX}, 0 };
        if (nt > 1) pthread_create(&th[t], NULL, medoid_worker, &args[t]); else medoid_worker(&args[t]);
    }
    Cand gb = { -1, 1e30f, UINT64_MAX, UINT64_MAX }; int ha = 0;
    for (int t = 0; t < nt; t++) {
        if (nt > 1) pthread_join(th[t], NULL);
        if (args[t].has_best && (!ha || cand_less(&args[t].best, &gb))) { gb = args[t].best; ha = 1; }
    }
    free(mu); cv->entry_count = 1; cv->entries[0] = gb.slot;
}

typedef struct { CanonVamanaCert4 *cv; const float *tile_dots; const int *row_slots, *col_slots; int B, N_cols, tid, nt; float margin; } TileTopKArg;
static void *tile_topk_worker(void *arg) {
    TileTopKArg *a = (TileTopKArg *)arg; CanonVamanaCert4 *cv = a->cv;
    int K = cv->L_buf; if (K > cv->N_alive - 1) K = cv->N_alive - 1;
    int dim = cv->dim, s = (a->B * a->tid) / a->nt, e = (a->B * (a->tid + 1)) / a->nt;
    const float *vecs = cv->vecs;
    HeapItem *heap = (HeapItem *)malloc((size_t)(K + 1) * sizeof(HeapItem));
    int ccap = K + 512; Cand *cands = (Cand *)malloc((size_t)ccap * sizeof(Cand));
    for (int r = s; r < e; r++) {
        int p = a->row_slots[r]; const float *dots = a->tile_dots + (size_t)r * a->N_cols;
        int hsz = 0;
        for (int c = 0; c < a->N_cols; c++) {
            int q = a->col_slots[c]; if (q == p || !cv->alive[q]) continue;
            float v = dots[c];
            if (hsz < K) {
                heap[hsz++] = (HeapItem){ v, q };
                if (hsz == K) for (int i = K / 2 - 1; i >= 0; i--) minheap_sift_down(heap, K, i);
            } else if (v > heap[0].val) { heap[0] = (HeapItem){ v, q }; minheap_sift_down(heap, K, 0); }
        }
        float tau = (hsz == K) ? (heap[0].val - a->margin) : -1e30f;
        int nc = 0; const float *vp = vecs + (size_t)p * dim;
        for (int c = 0; c < a->N_cols; c++) {
            if (dots[c] < tau) continue;
            int q = a->col_slots[c]; if (q == p || !cv->alive[q]) continue;
            if (nc == ccap) { ccap *= 2; cands = (Cand *)realloc(cands, (size_t)ccap * sizeof(Cand)); }
            cands[nc++] = (Cand){ q, canon_sqdist(vp, vecs + (size_t)q * dim, dim), cv->pis[q], cv->ext_ids[q] };
        }
        qsort(cands, (size_t)nc, sizeof(Cand), cmp_cand_qsort);
        int keep = (nc < K) ? nc : K;
        int *os = cv->topL_slots + (size_t)p * cv->L_buf; float *od = cv->topL_dists + (size_t)p * cv->L_buf;
        for (int i = 0; i < keep; i++) { os[i] = cands[i].slot; od[i] = cands[i].dist; }
        cv->topL_len[p] = keep;
    }
    free(heap); free(cands); return NULL;
}

typedef struct { CanonVamanaCert4 *cv; const int *slots; const uint8_t *had_edge; int count; atomic_int *next_i; } PruneDynArg;
static void *prune_dyn_worker(void *arg) {
    PruneDynArg *a = (PruneDynArg *)arg;
    while (1) {
        int i0 = atomic_fetch_add(a->next_i, 32); if (i0 >= a->count) break;
        int i1 = i0 + 32; if (i1 > a->count) i1 = a->count;
        for (int i = i0; i < i1; i++) {
            if (a->had_edge && !a->had_edge[i]) canonical_incremental_prune_no_edge(a->cv, a->slots[i]);
            else canonical_robust_prune_slot(a->cv, a->slots[i]);
        }
    }
    return NULL;
}

CanonVamanaCert4 *canon_vamana_cert4_build(
    const float *vecs, const uint64_t *ext_ids,
    int N, int dim, int R, int L, float alpha,
    int slack, int skip_r, int entry_mode, int entry_count,
    uint64_t key0, uint64_t key1, int n_threads, double *build_ms_out
) {
    double t0 = now_ms();
    /* Explicit input domain validation (reject invalid/overflowing parameters cleanly) */
    if (!vecs || !ext_ids || N <= 0 || dim <= 0 || (dim & 3) != 0 ||
        R <= 0 || L <= 0 || alpha < 1.0f || slack < 0 || skip_r < 0 ||
        (int64_t)R + (int64_t)skip_r > INT32_MAX / 4 ||
        (int64_t)L + (int64_t)slack > INT32_MAX / 4 ||
        (entry_mode != 0 && entry_mode != 1)) {
        return NULL;
    }
    if (n_threads < 1) n_threads = 1; if (n_threads > 32) n_threads = 32;

    CanonVamanaCert4 *cv = (CanonVamanaCert4 *)calloc(1, sizeof(CanonVamanaCert4));
    cv->N_cap = N; cv->N_alive = N; cv->dim = dim;
    cv->R = R; cv->skip_r = skip_r; cv->R_tot = R + skip_r;
    cv->L = L; cv->slack = slack; cv->L_buf = L + slack;
    cv->alpha = alpha; cv->key0 = key0; cv->key1 = key1;
    cv->entry_mode = entry_mode;
    cv->entry_count = (entry_mode == 0) ? 1 : (entry_count < 1 ? 1 : (entry_count > 32 ? 32 : entry_count));
    cv->n_threads = n_threads;

    cv->vecs = (float *)aligned_alloc_64((size_t)N * dim * sizeof(float));
    memcpy(cv->vecs, vecs, (size_t)N * dim * sizeof(float));
    cv->ext_ids = (uint64_t *)malloc((size_t)N * sizeof(uint64_t));
    memcpy(cv->ext_ids, ext_ids, (size_t)N * sizeof(uint64_t));
    cv->pis = (uint64_t *)malloc((size_t)N * sizeof(uint64_t));
    cv->alive = (uint8_t *)malloc((size_t)N); memset(cv->alive, 1, (size_t)N);
    cv->centroid_fp = (int64_t *)calloc((size_t)dim, sizeof(int64_t));

    for (int i = 0; i < N; i++) {
        cv->pis[i] = siphash24_u64(key0, key1, ext_ids[i]);
        const float *v = cv->vecs + (size_t)i * dim;
        for (int k = 0; k < dim; k++) cv->centroid_fp[k] += (int64_t)llround((double)v[k] * 1073741824.0);
    }

    cv->topL_slots = (int *)malloc((size_t)N * cv->L_buf * sizeof(int));
    cv->topL_dists = (float *)malloc((size_t)N * cv->L_buf * sizeof(float));
    cv->topL_len   = (int *)calloc((size_t)N, sizeof(int));
    cv->rev_pool   = (IntVec *)calloc((size_t)N, sizeof(IntVec));
    cv->adj        = (int *)malloc((size_t)N * cv->R_tot * sizeof(int));
    cv->deg        = (int *)calloc((size_t)N, sizeof(int));
    cv->pi_order   = (PiEntry *)malloc((size_t)N * sizeof(PiEntry));
    cv->slot_to_pirank = (int *)malloc((size_t)N * sizeof(int));

    int H = 1; while ((dim % (H * 2)) == 0 && (H * 2) <= 256) H *= 2;
    cv->cert8_block_H = H;
    cv->srht_s1 = (int8_t *)malloc((size_t)dim);
    cv->srht_s2 = (int8_t *)malloc((size_t)dim);
    for (int j = 0; j < dim; j++) {
        cv->srht_s1[j] = (siphash24_u64(key0 ^ 0x517CC1B727220A95ULL, key1, (uint64_t)j) & 1ULL) ? 1 : -1;
        cv->srht_s2[j] = (siphash24_u64(key0 ^ 0x9E3779B97F4A7C15ULL, key1, (uint64_t)(j + 1000000)) & 1ULL) ? 1 : -1;
    }
    cv->n_btiles32 = (N + 31) / 32; cv->N_pad32 = cv->n_btiles32 * 32;
    cv->cert8_B_pack   = (int8_t *)aligned_calloc_64((size_t)cv->n_btiles32 * dim * 32);
    cv->cert8_scale    = (float *)aligned_calloc_64((size_t)cv->N_pad32 * sizeof(float));
    cv->cert8_eps      = (float *)aligned_calloc_64((size_t)cv->N_pad32 * sizeof(float));
    cv->cert8_norm_hat = (float *)aligned_calloc_64((size_t)cv->N_pad32 * sizeof(float));
    cv->cert8_norm_raw = (float *)aligned_calloc_64((size_t)cv->N_pad32 * sizeof(float));
    cv->vec_sqnorm     = (float *)aligned_calloc_64((size_t)cv->N_pad32 * sizeof(float));
    cv->tile_scale     = (float *)aligned_calloc_64((size_t)cv->n_btiles32 * sizeof(float));
    cv->tile_inv_scale = (float *)aligned_calloc_64((size_t)cv->n_btiles32 * sizeof(float));
    cv->tile_max_ep    = (float *)aligned_calloc_64((size_t)cv->n_btiles32 * sizeof(float));
    cv->tile_max_vn    = (float *)aligned_calloc_64((size_t)cv->n_btiles32 * sizeof(float));

    {
        int nt = n_threads; if (cv->n_btiles32 < nt) nt = cv->n_btiles32;
        pthread_t th[32]; Cert8BuildArg cargs[32];
        for (int t = 0; t < nt; t++) {
            cargs[t] = (Cert8BuildArg){ cv, t, nt };
            if (nt > 1) pthread_create(&th[t], NULL, cert8_build_worker, &cargs[t]); else cert8_build_worker(&cargs[t]);
        }
        for (int t = 0; t < nt; t++) if (nt > 1) pthread_join(th[t], NULL);
    }

    update_canonical_pi_order(cv);
    update_canonical_entries(cv);

    int B = (N >= 20000) ? 512 : 256; if (B > N) B = N;
    float *tile_dots = (float *)aligned_alloc_64((size_t)B * N * sizeof(float));
    int *all_slots = (int *)malloc((size_t)N * sizeof(int));
    for (int i = 0; i < N; i++) all_slots[i] = i;

    for (int off = 0; off < N; off += B) {
        int curB = (off + B <= N) ? B : (N - off);
        cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasTrans, curB, N, dim, 1.0f,
                    cv->vecs + (size_t)off * dim, dim, cv->vecs, dim, 0.0f, tile_dots, N);
        int nt = n_threads; if (curB < nt) nt = curB;
        pthread_t th[32]; TileTopKArg targs[32];
        for (int t = 0; t < nt; t++) {
            targs[t] = (TileTopKArg){ cv, tile_dots, all_slots + off, all_slots, curB, N, t, nt, 5e-4f };
            if (nt > 1) pthread_create(&th[t], NULL, tile_topk_worker, &targs[t]); else tile_topk_worker(&targs[t]);
        }
        for (int t = 0; t < nt; t++) if (nt > 1) pthread_join(th[t], NULL);
    }
    free(tile_dots);

    for (int p = 0; p < N; p++) {
        int len = cv->topL_len[p]; const int *row = cv->topL_slots + (size_t)p * cv->L_buf;
        for (int j = 0; j < len; j++) ivec_push(&cv->rev_pool[row[j]], p);
    }

    {
        atomic_int next_i = 0; int nt = (N < 256) ? 1 : n_threads;
        pthread_t th[32]; PruneDynArg pargs[32];
        for (int t = 0; t < nt; t++) {
            pargs[t] = (PruneDynArg){ cv, all_slots, NULL, N, &next_i };
            if (nt > 1) pthread_create(&th[t], NULL, prune_dyn_worker, &pargs[t]); else prune_dyn_worker(&pargs[t]);
        }
        for (int t = 0; t < nt; t++) if (nt > 1) pthread_join(th[t], NULL);
    }
    free(all_slots);
    if (build_ms_out) *build_ms_out = now_ms() - t0;
    return cv;
}

void canon_vamana_cert4_free(CanonVamanaCert4 *cv) {
    if (!cv) return;
    if (cv->rev_pool) { for (int i = 0; i < cv->N_cap; i++) free(cv->rev_pool[i].data); free(cv->rev_pool); }
    free(cv->vecs); free(cv->ext_ids); free(cv->pis); free(cv->alive); free(cv->centroid_fp);
    free(cv->topL_slots); free(cv->topL_dists); free(cv->topL_len);
    free(cv->adj); free(cv->deg); free(cv->pi_order); free(cv->slot_to_pirank);
    free(cv->srht_s1); free(cv->srht_s2);
    free(cv->cert8_B_pack); free(cv->cert8_scale); free(cv->cert8_eps);
    free(cv->cert8_norm_hat); free(cv->cert8_norm_raw); free(cv->vec_sqnorm);
    free(cv->tile_scale); free(cv->tile_inv_scale); free(cv->tile_max_ep); free(cv->tile_max_vn);
    free(cv);
}

/* =========================================================================
 * 2-Hop Tight Initial Upper Bound tau_init(u)
 * ========================================================================= */
typedef struct {
    const CanonVamanaCert4 *cv; const int *refill_slots; int m;
    const int *saved_x_topL; int saved_x_len;
    Cand *bests; float *tau_dots; atomic_int *next_r; int64_t exact_evals;
} InitBoundArg;

static void *init_bound_worker(void *arg) {
    InitBoundArg *a = (InitBoundArg *)arg;
    const CanonVamanaCert4 *cv = a->cv;
    int N_cap = cv->N_cap, dim = cv->dim;
    const float *vecs = cv->vecs;
    uint32_t *seen = (uint32_t *)calloc((size_t)N_cap, sizeof(uint32_t));
    uint32_t stamp = 0; int64_t evals = 0;

    while (1) {
        int r0 = atomic_fetch_add(a->next_r, 32); if (r0 >= a->m) break;
        int r1 = r0 + 32; if (r1 > a->m) r1 = a->m;
        for (int r = r0; r < r1; r++) {
            int p = a->refill_slots[r];
            stamp++; if (stamp == 0) { memset(seen, 0, (size_t)N_cap * sizeof(uint32_t)); stamp = 1; }
            seen[p] = stamp;
            const int *trow = cv->topL_slots + (size_t)p * cv->L_buf;
            int tlen = cv->topL_len[p];
            for (int j = 0; j < tlen; j++) seen[trow[j]] = stamp;

            Cand best = { -1, 1e30f, UINT64_MAX, UINT64_MAX }; int has_best = 0;
            const float *vp = vecs + (size_t)p * dim;
            int lim2 = (tlen < 2) ? tlen : 2;
            for (int h = 0; h < lim2; h++) {
                int nb = trow[h], dnb = cv->deg[nb];
                const int *ar = cv->adj + (size_t)nb * cv->R_tot;
                for (int k = 0; k < dnb; k++) {
                    int q = ar[k]; if (!cv->alive[q] || seen[q] == stamp) continue;
                    seen[q] = stamp;
                    float d2 = canon_sqdist(vp, vecs + (size_t)q * dim, dim); evals++;
                    Cand c = { q, d2, cv->pis[q], cv->ext_ids[q] };
                    if (!has_best || cand_less(&c, &best)) { best = c; has_best = 1; }
                }
            }
            int xlim = (a->saved_x_len < 16) ? a->saved_x_len : 16;
            for (int j = 0; j < xlim; j++) {
                int q = a->saved_x_topL[j]; if (!cv->alive[q] || seen[q] == stamp) continue;
                seen[q] = stamp;
                float d2 = canon_sqdist(vp, vecs + (size_t)q * dim, dim); evals++;
                Cand c = { q, d2, cv->pis[q], cv->ext_ids[q] };
                if (!has_best || cand_less(&c, &best)) { best = c; has_best = 1; }
            }
            a->bests[r] = best;
            a->tau_dots[r] = has_best ? (1.0f - 0.5f * best.dist) : -1e30f;
        }
    }
    free(seen); a->exact_evals = evals; return NULL;
}

static inline int is_excluded_slot(int p, const int *cur_list, int cur_len, int q) {
    if (q == p) return 1;
    for (int i = 0; i < cur_len; i++) if (cur_list[i] == q) return 1;
    return 0;
}

typedef struct { int32_t r, q, idot; } SurvHit;
typedef struct __attribute__((aligned(64))) { int32_t vals[16]; } Row16;
typedef struct { int32_t r, cbase, clim, thr; } RowMeta;

static inline int neon_extract_rows(
    const Row16 *vals, const RowMeta *meta, int n_rows, SurvHit *hits
) {
    static const uint32_t M4[4] = { 1, 2, 4, 8 };
    uint32x4_t vm = vld1q_u32(M4);
    int nh = 0;
    for (int i = 0; i < n_rows; i++) {
        int32x4_t vt = vdupq_n_s32(meta[i].thr);
        const int32_t *v = vals[i].vals;
        uint32_t m0 = vaddvq_u32(vandq_u32(vcgeq_s32(vld1q_s32(v +  0), vt), vm));
        uint32_t m1 = vaddvq_u32(vandq_u32(vcgeq_s32(vld1q_s32(v +  4), vt), vm));
        uint32_t m2 = vaddvq_u32(vandq_u32(vcgeq_s32(vld1q_s32(v +  8), vt), vm));
        uint32_t m3 = vaddvq_u32(vandq_u32(vcgeq_s32(vld1q_s32(v + 12), vt), vm));
        uint32_t mask = m0 | (m1 << 4) | (m2 << 8) | (m3 << 12);
        int clim = meta[i].clim;
        if (clim < 16) mask &= ((1u << clim) - 1u);
        int r = meta[i].r, cbase = meta[i].cbase;
        while (mask) {
            int c = __builtin_ctz(mask); mask &= mask - 1;
            hits[nh++] = (SurvHit){ r, cbase + c, v[c] };
        }
    }
    return nh;
}

/* =========================================================================
 * PATH A: Vertical-ZA SME2 + L1D Row-Dump -> NEON Extract (3.03 TMAC/s!)
 * ========================================================================= */
__arm_locally_streaming __arm_new("za")
static int sme_vert_pathA_dump(
    const int8_t *A_pack, int at0, int at1, int m,
    const int8_t *B_pack, int bt0, int bt1, int dim, int N_cap,
    const float *inv_su_pad, const float *eu_pad, const float *nhu_pad, const float *tau_pad,
    const float *tile_inv_scale, const float *tile_max_ep, const float *tile_max_vn,
    Row16 *out_vals, RowMeta *out_meta
) {
    svbool_t pg8 = svptrue_b8(), pg32 = svptrue_b32();
    svfloat32_t vcush = svdup_f32(6e-5f);
    svfloat32_t vmin_clamp = svdup_f32(-2.0e9f), vmax_clamp = svdup_f32(2.0e9f);
    svint32_t vtwo = svdup_s32(2), vzer = svdup_s32(0);
    static const int32_t BIT_LO[16] = {
        1<<0,1<<1,1<<2,1<<3,1<<4,1<<5,1<<6,1<<7,
        1<<8,1<<9,1<<10,1<<11,1<<12,1<<13,1<<14,1<<15
    };
    static const int32_t BIT_HI[16] = {
        1<<16,1<<17,1<<18,1<<19,1<<20,1<<21,1<<22,1<<23,
        1<<24,1<<25,1<<26,1<<27,1<<28,1<<29,1<<30,(int32_t)(1u<<31)
    };
    svint32_t vbit_lo = svld1_s32(pg32, BIT_LO);
    svint32_t vbit_hi = svld1_s32(pg32, BIT_HI);
    int k4_n = dim >> 2;
    int n_rows = 0;
    int32_t itau0_arr[16], itau1_arr[16];

    for (int at = at0; at < at1; at++) {
        int rbase = at * 32;
        int rlim = m - rbase; if (rlim > 32) rlim = 32;
        uint32_t rlo_mask = (rlim >= 16) ? 0xFFFFu : ((1u << rlim) - 1u);
        uint32_t rhi_mask = (rlim > 16) ? ((rlim >= 32) ? 0xFFFFu : ((1u << (rlim - 16)) - 1u)) : 0u;
        const int8_t *pa_base = A_pack + (size_t)at * dim * 32;

        svfloat32_t vis_0 = svld1_f32(pg32, inv_su_pad + rbase),      vis_1 = svld1_f32(pg32, inv_su_pad + rbase + 16);
        svfloat32_t veu_0 = svld1_f32(pg32, eu_pad + rbase),          veu_1 = svld1_f32(pg32, eu_pad + rbase + 16);
        svfloat32_t vnh_0 = svld1_f32(pg32, nhu_pad + rbase),         vnh_1 = svld1_f32(pg32, nhu_pad + rbase + 16);
        svfloat32_t vta_0 = svsub_f32_x(pg32, svld1_f32(pg32, tau_pad + rbase), vcush);
        svfloat32_t vta_1 = svsub_f32_x(pg32, svld1_f32(pg32, tau_pad + rbase + 16), vcush);

        for (int bt = bt0; bt < bt1; bt++) {
            const int8_t *pa = pa_base, *pb = B_pack + (size_t)bt * dim * 32;
            svzero_za();
            for (int k = 0; k < k4_n; k += 2) {
                svint8_t a0 = svld1_s8(pg8, pa),     a1 = svld1_s8(pg8, pa + 64);
                svint8_t b0 = svld1_s8(pg8, pb),     b1 = svld1_s8(pg8, pb + 64);
                svmopa_za32_s8_m(0, pg8, pg8, a0, b0); svmopa_za32_s8_m(1, pg8, pg8, a0, b1);
                svmopa_za32_s8_m(2, pg8, pg8, a1, b0); svmopa_za32_s8_m(3, pg8, pg8, a1, b1);
                svint8_t a2 = svld1_s8(pg8, pa + 128), a3 = svld1_s8(pg8, pa + 192);
                svint8_t b2 = svld1_s8(pg8, pb + 128), b3 = svld1_s8(pg8, pb + 192);
                pa += 256; pb += 256;
                svmopa_za32_s8_m(0, pg8, pg8, a2, b2); svmopa_za32_s8_m(1, pg8, pg8, a2, b3);
                svmopa_za32_s8_m(2, pg8, pg8, a3, b2); svmopa_za32_s8_m(3, pg8, pg8, a3, b3);
            }

            svfloat32_t viS = svdup_f32(tile_inv_scale[bt]), vmep = svdup_f32(tile_max_ep[bt]), vmvn = svdup_f32(tile_max_vn[bt]);
            svfloat32_t q0 = svmul_f32_x(pg32, svmls_f32_x(pg32, svmls_f32_x(pg32, vta_0, vnh_0, vmep), veu_0, vmvn), svmul_f32_x(pg32, vis_0, viS));
            svint32_t itau0 = svsub_s32_x(pg32, svcvt_s32_f32_x(pg32, svmax_f32_x(pg32, vmin_clamp, svmin_f32_x(pg32, vmax_clamp, q0))), vtwo);
            svfloat32_t q1 = svmul_f32_x(pg32, svmls_f32_x(pg32, svmls_f32_x(pg32, vta_1, vnh_1, vmep), veu_1, vmvn), svmul_f32_x(pg32, vis_1, viS));
            svint32_t itau1 = svsub_s32_x(pg32, svcvt_s32_f32_x(pg32, svmax_f32_x(pg32, vmin_clamp, svmin_f32_x(pg32, vmax_clamp, q1))), vtwo);

            svint32_t mx0 = svread_ver_za32_s32_m(svundef_s32(), pg32, 0, 0);
            svint32_t mx1 = svread_ver_za32_s32_m(svundef_s32(), pg32, 1, 0);
            svint32_t mx2 = svread_ver_za32_s32_m(svundef_s32(), pg32, 2, 0);
            svint32_t mx3 = svread_ver_za32_s32_m(svundef_s32(), pg32, 3, 0);
            for (int c = 1; c < 16; c++) {
                mx0 = svmax_s32_x(pg32, mx0, svread_ver_za32_s32_m(svundef_s32(), pg32, 0, c));
                mx1 = svmax_s32_x(pg32, mx1, svread_ver_za32_s32_m(svundef_s32(), pg32, 1, c));
                mx2 = svmax_s32_x(pg32, mx2, svread_ver_za32_s32_m(svundef_s32(), pg32, 2, c));
                mx3 = svmax_s32_x(pg32, mx3, svread_ver_za32_s32_m(svundef_s32(), pg32, 3, c));
            }

            svbool_t p0 = svcmpge_s32(pg32, mx0, itau0);
            svbool_t p1 = svcmpge_s32(pg32, mx1, itau0);
            svbool_t p2 = svcmpge_s32(pg32, mx2, itau1);
            svbool_t p3 = svcmpge_s32(pg32, mx3, itau1);
            svbool_t any_all = svorr_b_z(pg32, svorr_b_z(pg32, p0, p1), svorr_b_z(pg32, p2, p3));
            if (__builtin_expect(svptest_any(pg32, any_all), 0)) {
                uint32_t m01 = (uint32_t)svorv_s32(pg32, svorr_s32_x(pg32, svsel_s32(p0, vbit_lo, vzer), svsel_s32(p1, vbit_hi, vzer)));
                uint32_t m23 = (uint32_t)svorv_s32(pg32, svorr_s32_x(pg32, svsel_s32(p2, vbit_lo, vzer), svsel_s32(p3, vbit_hi, vzer)));
                int cbase = bt * 32;
                int clim = N_cap - cbase; if (clim > 32) clim = 32;
                int clo = (clim < 16) ? clim : 16;
                int chi = (clim > 16) ? (clim - 16) : 0;
                if (m01) {
                    svst1_s32(pg32, itau0_arr, itau0);
                    uint32_t mk = (m01 & 0xFFFFu) & rlo_mask;
                    while (mk) {
                        int r = __builtin_ctz(mk); mk &= mk - 1;
                        svst1_hor_za32(0, r, pg32, out_vals[n_rows].vals);
                        out_meta[n_rows++] = (RowMeta){ rbase + r, cbase, clo, itau0_arr[r] };
                    }
                    if (chi > 0) {
                        mk = (m01 >> 16) & rlo_mask;
                        while (mk) {
                            int r = __builtin_ctz(mk); mk &= mk - 1;
                            svst1_hor_za32(1, r, pg32, out_vals[n_rows].vals);
                            out_meta[n_rows++] = (RowMeta){ rbase + r, cbase + 16, chi, itau0_arr[r] };
                        }
                    }
                }
                if (m23 && rhi_mask) {
                    svst1_s32(pg32, itau1_arr, itau1);
                    uint32_t mk = (m23 & 0xFFFFu) & rhi_mask;
                    while (mk) {
                        int r = __builtin_ctz(mk); mk &= mk - 1;
                        svst1_hor_za32(2, r, pg32, out_vals[n_rows].vals);
                        out_meta[n_rows++] = (RowMeta){ rbase + 16 + r, cbase, clo, itau1_arr[r] };
                    }
                    if (chi > 0) {
                        mk = (m23 >> 16) & rhi_mask;
                        while (mk) {
                            int r = __builtin_ctz(mk); mk &= mk - 1;
                            svst1_hor_za32(3, r, pg32, out_vals[n_rows].vals);
                            out_meta[n_rows++] = (RowMeta){ rbase + 16 + r, cbase + 16, chi, itau1_arr[r] };
                        }
                    }
                }
            }
        }
    }
    return n_rows;
}

typedef struct {
    const CanonVamanaCert4 *cv;
    const int8_t *A_pack;
    const int *refill_slots;
    const float *su_pad, *inv_su_pad, *eu_pad, *nhu_pad;
    int m, n_atiles, par_over_m;
    atomic_int *next_chunk;
    Cand *bests;
    float *tau_pad;
    int64_t stage1_surv, exact_evals;
} PathAArg;

static inline void pathA_process_hits(
    const PathAArg *a, const SurvHit *hits, int nh, int64_t *s1_surv, int64_t *exact_ev
) {
    const CanonVamanaCert4 *cv = a->cv;
    for (int h = 0; h < nh; h++) {
        int r = hits[h].r, q = hits[h].q;
        if (!cv->alive[q]) continue;
        int sp = a->refill_slots[r]; if (q == sp) continue;
        float ub = a->su_pad[r] * cv->cert8_scale[q] * (float)hits[h].idot
                 + a->nhu_pad[r] * cv->cert8_eps[q]
                 + a->eu_pad[r] * cv->cert8_norm_raw[q] + 5e-5f;
        if (ub < a->tau_pad[r]) continue;
        (*s1_surv)++;
        const int *cl = cv->topL_slots + (size_t)sp * cv->L_buf;
        if (is_excluded_slot(sp, cl, cv->topL_len[sp], q)) continue;
        float d2 = canon_sqdist(cv->vecs + (size_t)sp * cv->dim, cv->vecs + (size_t)q * cv->dim, cv->dim);
        (*exact_ev)++;
        Cand c = { q, d2, cv->pis[q], cv->ext_ids[q] };
        if (a->bests[r].slot < 0 || cand_less(&c, &a->bests[r])) {
            a->bests[r] = c;
            a->tau_pad[r] = 1.0f - 0.5f * d2;
        }
    }
}

static void *pathA_worker(void *arg) {
    PathAArg *a = (PathAArg *)arg;
    const CanonVamanaCert4 *cv = a->cv;
    int n_bt = cv->n_btiles32;
    const int AT_CHUNK = 4, BT_BLK = 16;
    int max_rows = AT_CHUNK * 32 * BT_BLK * 2;
    Row16 *rvals = (Row16 *)aligned_alloc_64((size_t)max_rows * sizeof(Row16));
    RowMeta *rmeta = (RowMeta *)malloc((size_t)max_rows * sizeof(RowMeta));
    SurvHit *hits = (SurvHit *)malloc((size_t)max_rows * 16 * sizeof(SurvHit));
    int64_t s1_surv = 0, exact_ev = 0;

    if (a->par_over_m) {
        while (1) {
            int a0 = atomic_fetch_add(a->next_chunk, AT_CHUNK);
            if (a0 >= a->n_atiles) break;
            int a1 = a0 + AT_CHUNK; if (a1 > a->n_atiles) a1 = a->n_atiles;
            for (int bt0 = 0; bt0 < n_bt; bt0 += BT_BLK) {
                int bt1 = bt0 + BT_BLK; if (bt1 > n_bt) bt1 = n_bt;
                int nr = sme_vert_pathA_dump(
                    a->A_pack, a0, a1, a->m, cv->cert8_B_pack, bt0, bt1, cv->dim, cv->N_cap,
                    a->inv_su_pad, a->eu_pad, a->nhu_pad, a->tau_pad,
                    cv->tile_inv_scale, cv->tile_max_ep, cv->tile_max_vn, rvals, rmeta
                );
                int nh = neon_extract_rows(rvals, rmeta, nr, hits);
                pathA_process_hits(a, hits, nh, &s1_surv, &exact_ev);
            }
        }
    } else {
        while (1) {
            int bt0 = atomic_fetch_add(a->next_chunk, BT_BLK);
            if (bt0 >= n_bt) break;
            int bt1 = bt0 + BT_BLK; if (bt1 > n_bt) bt1 = n_bt;
            for (int a0 = 0; a0 < a->n_atiles; a0 += AT_CHUNK) {
                int a1 = a0 + AT_CHUNK; if (a1 > a->n_atiles) a1 = a->n_atiles;
                int nr = sme_vert_pathA_dump(
                    a->A_pack, a0, a1, a->m, cv->cert8_B_pack, bt0, bt1, cv->dim, cv->N_cap,
                    a->inv_su_pad, a->eu_pad, a->nhu_pad, a->tau_pad,
                    cv->tile_inv_scale, cv->tile_max_ep, cv->tile_max_vn, rvals, rmeta
                );
                int nh = neon_extract_rows(rvals, rmeta, nr, hits);
                pathA_process_hits(a, hits, nh, &s1_surv, &exact_ev);
            }
        }
    }
    free(rvals); free(rmeta); free(hits);
    a->stage1_surv = s1_surv; a->exact_evals = exact_ev;
    return NULL;
}

/* =========================================================================
 * PATH B: Vertical-ZA SME2 + L1D Dump 2-Stage Progressive Subspace-Cert8 (1+256+128)
 * ========================================================================= */
#define SUB_K1   256
#define SUB_K2   128
#define SUB_KTOT 384
#define SUB_COLS 385

typedef struct {
    const float *vecs, *q0;
    const uint8_t *alive;
    int N_cap, dim, tid, nt;
    float *p0_by_slot;
} DotQ0Arg;

static void *dot_q0_worker(void *arg) {
    DotQ0Arg *a = (DotQ0Arg *)arg;
    int i0 = (int)((int64_t)a->N_cap * a->tid / a->nt);
    int i1 = (int)((int64_t)a->N_cap * (a->tid + 1) / a->nt);
    for (int i = i0; i < i1; i++) {
        if (a->alive[i]) a->p0_by_slot[i] = canon_dot(a->vecs + (size_t)i * a->dim, a->q0, a->dim);
    }
    return NULL;
}

typedef struct {
    const float *vecs;
    const int *col_to_slot;
    int pos0, cur_n, dim, tid, nt;
    float *dst_raw;
} GatherPArg;

static void *gather_p_worker(void *arg) {
    GatherPArg *a = (GatherPArg *)arg;
    int r0 = (a->cur_n * a->tid) / a->nt, r1 = (a->cur_n * (a->tid + 1)) / a->nt;
    size_t row_bytes = (size_t)a->dim * sizeof(float);
    for (int r = r0; r < r1; r++) {
        int slot = a->col_to_slot[a->pos0 + r];
        memcpy(a->dst_raw + (size_t)r * a->dim, a->vecs + (size_t)slot * a->dim, row_bytes);
    }
    return NULL;
}

typedef struct {
    const float *P_chunk_proj, *p0_by_slot, *vec_sqnorm;
    const int *col_to_slot;
    int bt_off, n_bt_chunk, n_alive;
    float *p0, *p_perp1, *p_perp2;
    int8_t *B1_pack, *B2_row;
    float *sp1, *ep1, *pnorm1, *sp2, *ep2, *pnorm2;
    float *t_max_p0, *t_min_p0, *t_max_pp1, *t_inv_s1, *t_max_ep1, *t_max_pn1;
    int tid, nt;
} SubEncodePChunkArg;

static void *sub_encode_p_chunk_worker(void *arg) {
    SubEncodePChunkArg *a = (SubEncodePChunkArg *)arg;
    int c0 = (a->n_bt_chunk * a->tid) / a->nt, c1 = (a->n_bt_chunk * (a->tid + 1)) / a->nt;
    float w1_tile[32 * SUB_K1], w2_buf[SUB_K2];
    int8_t q1_tile[32 * SUB_K1];

    for (int c = c0; c < c1; c++) {
        int bt = a->bt_off + c;
        float max_p0 = -1e30f, min_p0 = 1e30f, max_pp1 = 0.0f, ma1 = 0.0f;
        for (int sub = 0; sub < 32; sub++) {
            int pos = bt * 32 + sub;
            int local_r = c * 32 + sub;
            float *w1 = w1_tile + (size_t)sub * SUB_K1;
            int8_t *q2r = a->B2_row + (size_t)pos * SUB_K2;
            if (pos < a->n_alive) {
                int slot = a->col_to_slot[pos];
                const float *pr = a->P_chunk_proj + (size_t)local_r * SUB_KTOT;
                float v_sq = a->vec_sqnorm[slot];
                float p0v = a->p0_by_slot[slot];

                float32x4_t acc1 = vdupq_n_f32(0.0f), acc2 = vdupq_n_f32(0.0f);
                for (int j = 0; j < SUB_K1; j += 4) {
                    float32x4_t v = vld1q_f32(pr + j);
                    vst1q_f32(w1 + j, v);
                    acc1 = vfmaq_f32(acc1, v, v);
                }
                for (int j = 0; j < SUB_K2; j += 4) {
                    float32x4_t v = vld1q_f32(pr + SUB_K1 + j);
                    vst1q_f32(w2_buf + j, v);
                    acc2 = vfmaq_f32(acc2, v, v);
                }
                float s1_sq = vaddvq_f32(acc1), s2_sq = vaddvq_f32(acc2);

                float rem1 = v_sq - p0v * p0v - s1_sq, rem2 = rem1 - s2_sq;
                float pp1 = sqrtf(rem1 > 0.0f ? rem1 : 0.0f) * 1.0005f + 5e-5f;
                float pp2 = sqrtf(rem2 > 0.0f ? rem2 : 0.0f) * 1.0005f + 5e-5f;

                wht_f32_inplace(w1, SUB_K1);
                float32x4_t vma = vdupq_n_f32(ma1);
                for (int j = 0; j < SUB_K1; j += 4) vma = vmaxq_f32(vma, vabsq_f32(vld1q_f32(w1 + j)));
                ma1 = vmaxvq_f32(vma);

                wht_f32_inplace(w2_buf, SUB_K2);
                float nh2;
                quantize_cert8_f32_auto(w2_buf, SUB_K2, q2r, &a->sp2[pos], &a->ep2[pos], &nh2, &a->pnorm2[pos]);

                a->p0[pos] = p0v; a->p_perp1[pos] = pp1; a->p_perp2[pos] = pp2;
                if (p0v > max_p0) max_p0 = p0v;
                if (p0v < min_p0) min_p0 = p0v;
                if (pp1 > max_pp1) max_pp1 = pp1;
            } else {
                memset(w1, 0, SUB_K1 * sizeof(float));
                memset(q2r, 0, SUB_K2);
                a->p0[pos] = -1e10f; a->p_perp1[pos] = 0.0f; a->p_perp2[pos] = 0.0f;
                a->sp2[pos] = 1e-12f; a->ep2[pos] = 0.0f; a->pnorm2[pos] = 0.0f;
            }
        }
        float S1 = (ma1 > 1e-12f) ? (ma1 / 127.0f) : 1e-12f;
        if (S1 < 1e-12f) S1 = 1e-12f;
        float max_ep1 = 0.0f, max_pn1 = 0.0f;
        for (int sub = 0; sub < 32; sub++) {
            int pos = bt * 32 + sub;
            int8_t *q1r = q1_tile + (size_t)sub * SUB_K1;
            if (pos < a->n_alive) {
                float nh1;
                quantize_cert8_f32_with_scale(w1_tile + (size_t)sub * SUB_K1, SUB_K1, S1, q1r, &a->ep1[pos], &nh1, &a->pnorm1[pos]);
                a->sp1[pos] = S1;
                if (a->ep1[pos] > max_ep1) max_ep1 = a->ep1[pos];
                if (a->pnorm1[pos] > max_pn1) max_pn1 = a->pnorm1[pos];
            } else {
                memset(q1r, 0, SUB_K1);
                a->sp1[pos] = S1; a->ep1[pos] = 0.0f; a->pnorm1[pos] = 0.0f;
            }
        }
        a->t_max_p0[bt] = (max_p0 > -1e20f) ? max_p0 : 0.0f;
        a->t_min_p0[bt] = (min_p0 <  1e20f) ? min_p0 : 0.0f;
        a->t_max_pp1[bt] = max_pp1;
        a->t_inv_s1[bt]  = 1.0f / S1;
        a->t_max_ep1[bt] = max_ep1;
        a->t_max_pn1[bt] = max_pn1;
        pack_sme32_tile(q1_tile, a->B1_pack + (size_t)bt * SUB_K1 * 32, SUB_K1);
    }
    return NULL;
}

typedef struct {
    const float *U_proj, *vec_sqnorm;
    const int *refill_slots;
    int m;
    float *u0, *u_perp1, *u_perp2;
    int8_t *U1_row, *U2_row;
    float *su1, *inv_su1, *eu1, *nhu1, *su2, *eu2, *nhu2;
    int tid, nt;
} SubEncodeUArg;

static void *sub_encode_u_worker(void *arg) {
    SubEncodeUArg *a = (SubEncodeUArg *)arg;
    int r0 = (a->m * a->tid) / a->nt, r1 = (a->m * (a->tid + 1)) / a->nt;
    float w1[SUB_K1], w2[SUB_K2];
    for (int r = r0; r < r1; r++) {
        int slot = a->refill_slots[r];
        const float *ur = a->U_proj + (size_t)r * SUB_COLS;
        float v_sq = a->vec_sqnorm[slot];

        float u0v = ur[0], s1_sq = 0.0f, s2_sq = 0.0f;
        for (int j = 0; j < SUB_K1; j++) { float x = ur[1 + j]; w1[j] = x; s1_sq += x * x; }
        for (int j = 0; j < SUB_K2; j++) { float x = ur[1 + SUB_K1 + j]; w2[j] = x; s2_sq += x * x; }

        float rem1 = v_sq - u0v * u0v - s1_sq, rem2 = rem1 - s2_sq;
        a->u0[r]      = u0v;
        a->u_perp1[r] = sqrtf(rem1 > 0.0f ? rem1 : 0.0f) * 1.0005f + 5e-5f;
        a->u_perp2[r] = sqrtf(rem2 > 0.0f ? rem2 : 0.0f) * 1.0005f + 5e-5f;

        wht_f32_inplace(w1, SUB_K1);
        wht_f32_inplace(w2, SUB_K2);
        float nr1, nr2;
        quantize_cert8_f32_auto(w1, SUB_K1, a->U1_row + (size_t)r * SUB_K1, &a->su1[r], &a->eu1[r], &a->nhu1[r], &nr1);
        a->inv_su1[r] = 1.0f / a->su1[r];
        quantize_cert8_f32_auto(w2, SUB_K2, a->U2_row + (size_t)r * SUB_K2, &a->su2[r], &a->eu2[r], &a->nhu2[r], &nr2);
    }
    return NULL;
}

__arm_locally_streaming __arm_new("za")
static int sme_vert_pathB_dump(
    const int8_t *A1_pack, int at0, int at1, int m,
    const int8_t *B1_pack, int bt0, int bt1, int n_alive,
    const float *u0_pad, const float *up1_pad, const float *inv_su1_pad,
    const float *eu1_pad, const float *nhu1_pad, const float *tau_pad,
    const float *t_max_p0, const float *t_min_p0, const float *t_max_pp1,
    const float *t_inv_s1, const float *t_max_ep1, const float *t_max_pn1,
    Row16 *out_vals, RowMeta *out_meta
) {
    svbool_t pg8 = svptrue_b8(), pg32 = svptrue_b32();
    svfloat32_t vcush = svdup_f32(1.2e-4f), vzero = svdup_f32(0.0f);
    svfloat32_t vmin_clamp = svdup_f32(-2.0e9f), vmax_clamp = svdup_f32(2.0e9f);
    svint32_t vtwo = svdup_s32(2), vzer = svdup_s32(0);
    static const int32_t BIT_LO[16] = {
        1<<0,1<<1,1<<2,1<<3,1<<4,1<<5,1<<6,1<<7,
        1<<8,1<<9,1<<10,1<<11,1<<12,1<<13,1<<14,1<<15
    };
    static const int32_t BIT_HI[16] = {
        1<<16,1<<17,1<<18,1<<19,1<<20,1<<21,1<<22,1<<23,
        1<<24,1<<25,1<<26,1<<27,1<<28,1<<29,1<<30,(int32_t)(1u<<31)
    };
    svint32_t vbit_lo = svld1_s32(pg32, BIT_LO);
    svint32_t vbit_hi = svld1_s32(pg32, BIT_HI);
    const int k4_n = SUB_K1 >> 2; /* 64 */
    int n_rows = 0;
    int32_t itau0_arr[16], itau1_arr[16];

    for (int at = at0; at < at1; at++) {
        int rbase = at * 32;
        int rlim = m - rbase; if (rlim > 32) rlim = 32;
        uint32_t rlo_mask = (rlim >= 16) ? 0xFFFFu : ((1u << rlim) - 1u);
        uint32_t rhi_mask = (rlim > 16) ? ((rlim >= 32) ? 0xFFFFu : ((1u << (rlim - 16)) - 1u)) : 0u;
        const int8_t *pa_base = A1_pack + (size_t)at * SUB_K1 * 32;

        svfloat32_t vu0_0 = svld1_f32(pg32, u0_pad + rbase),       vu0_1 = svld1_f32(pg32, u0_pad + rbase + 16);
        svfloat32_t vup_0 = svld1_f32(pg32, up1_pad + rbase),      vup_1 = svld1_f32(pg32, up1_pad + rbase + 16);
        svfloat32_t vis_0 = svld1_f32(pg32, inv_su1_pad + rbase),  vis_1 = svld1_f32(pg32, inv_su1_pad + rbase + 16);
        svfloat32_t veu_0 = svld1_f32(pg32, eu1_pad + rbase),      veu_1 = svld1_f32(pg32, eu1_pad + rbase + 16);
        svfloat32_t vnh_0 = svld1_f32(pg32, nhu1_pad + rbase),     vnh_1 = svld1_f32(pg32, nhu1_pad + rbase + 16);
        svfloat32_t vta_0 = svsub_f32_x(pg32, svld1_f32(pg32, tau_pad + rbase), vcush);
        svfloat32_t vta_1 = svsub_f32_x(pg32, svld1_f32(pg32, tau_pad + rbase + 16), vcush);
        svbool_t pos_0 = svcmpge_f32(pg32, vu0_0, vzero);
        svbool_t pos_1 = svcmpge_f32(pg32, vu0_1, vzero);

        for (int bt = bt0; bt < bt1; bt++) {
            const int8_t *pa = pa_base, *pb = B1_pack + (size_t)bt * SUB_K1 * 32;
            svzero_za();
            for (int k = 0; k < k4_n; k += 2) {
                svint8_t a0 = svld1_s8(pg8, pa),     a1 = svld1_s8(pg8, pa + 64);
                svint8_t b0 = svld1_s8(pg8, pb),     b1 = svld1_s8(pg8, pb + 64);
                svmopa_za32_s8_m(0, pg8, pg8, a0, b0); svmopa_za32_s8_m(1, pg8, pg8, a0, b1);
                svmopa_za32_s8_m(2, pg8, pg8, a1, b0); svmopa_za32_s8_m(3, pg8, pg8, a1, b1);
                svint8_t a2 = svld1_s8(pg8, pa + 128), a3 = svld1_s8(pg8, pa + 192);
                svint8_t b2 = svld1_s8(pg8, pb + 128), b3 = svld1_s8(pg8, pb + 192);
                pa += 256; pb += 256;
                svmopa_za32_s8_m(0, pg8, pg8, a2, b2); svmopa_za32_s8_m(1, pg8, pg8, a2, b3);
                svmopa_za32_s8_m(2, pg8, pg8, a3, b2); svmopa_za32_s8_m(3, pg8, pg8, a3, b3);
            }

            svfloat32_t vp0_0 = svsel_f32(pos_0, svdup_f32(t_max_p0[bt]), svdup_f32(t_min_p0[bt]));
            svfloat32_t vp0_1 = svsel_f32(pos_1, svdup_f32(t_max_p0[bt]), svdup_f32(t_min_p0[bt]));
            svfloat32_t vmxpp = svdup_f32(t_max_pp1[bt]), vmxep = svdup_f32(t_max_ep1[bt]), vmxpn = svdup_f32(t_max_pn1[bt]);
            svfloat32_t viS1  = svdup_f32(t_inv_s1[bt]);

            svfloat32_t rhs0 = svmls_f32_x(pg32, vta_0, vu0_0, vp0_0);
            rhs0 = svmls_f32_x(pg32, rhs0, vup_0, vmxpp);
            rhs0 = svmls_f32_x(pg32, rhs0, vnh_0, vmxep);
            rhs0 = svmls_f32_x(pg32, rhs0, veu_0, vmxpn);
            svfloat32_t q0 = svmul_f32_x(pg32, rhs0, svmul_f32_x(pg32, vis_0, viS1));
            svint32_t itau0 = svsub_s32_x(pg32, svcvt_s32_f32_x(pg32, svmax_f32_x(pg32, vmin_clamp, svmin_f32_x(pg32, vmax_clamp, q0))), vtwo);

            svfloat32_t rhs1 = svmls_f32_x(pg32, vta_1, vu0_1, vp0_1);
            rhs1 = svmls_f32_x(pg32, rhs1, vup_1, vmxpp);
            rhs1 = svmls_f32_x(pg32, rhs1, vnh_1, vmxep);
            rhs1 = svmls_f32_x(pg32, rhs1, veu_1, vmxpn);
            svfloat32_t q1 = svmul_f32_x(pg32, rhs1, svmul_f32_x(pg32, vis_1, viS1));
            svint32_t itau1 = svsub_s32_x(pg32, svcvt_s32_f32_x(pg32, svmax_f32_x(pg32, vmin_clamp, svmin_f32_x(pg32, vmax_clamp, q1))), vtwo);

            svint32_t mx0 = svread_ver_za32_s32_m(svundef_s32(), pg32, 0, 0);
            svint32_t mx1 = svread_ver_za32_s32_m(svundef_s32(), pg32, 1, 0);
            svint32_t mx2 = svread_ver_za32_s32_m(svundef_s32(), pg32, 2, 0);
            svint32_t mx3 = svread_ver_za32_s32_m(svundef_s32(), pg32, 3, 0);
            for (int c = 1; c < 16; c++) {
                mx0 = svmax_s32_x(pg32, mx0, svread_ver_za32_s32_m(svundef_s32(), pg32, 0, c));
                mx1 = svmax_s32_x(pg32, mx1, svread_ver_za32_s32_m(svundef_s32(), pg32, 1, c));
                mx2 = svmax_s32_x(pg32, mx2, svread_ver_za32_s32_m(svundef_s32(), pg32, 2, c));
                mx3 = svmax_s32_x(pg32, mx3, svread_ver_za32_s32_m(svundef_s32(), pg32, 3, c));
            }

            svbool_t p0 = svcmpge_s32(pg32, mx0, itau0);
            svbool_t p1 = svcmpge_s32(pg32, mx1, itau0);
            svbool_t p2 = svcmpge_s32(pg32, mx2, itau1);
            svbool_t p3 = svcmpge_s32(pg32, mx3, itau1);
            svbool_t any_all = svorr_b_z(pg32, svorr_b_z(pg32, p0, p1), svorr_b_z(pg32, p2, p3));
            if (__builtin_expect(svptest_any(pg32, any_all), 0)) {
                uint32_t m01 = (uint32_t)svorv_s32(pg32, svorr_s32_x(pg32, svsel_s32(p0, vbit_lo, vzer), svsel_s32(p1, vbit_hi, vzer)));
                uint32_t m23 = (uint32_t)svorv_s32(pg32, svorr_s32_x(pg32, svsel_s32(p2, vbit_lo, vzer), svsel_s32(p3, vbit_hi, vzer)));
                int cbase = bt * 32;
                int clim = n_alive - cbase; if (clim > 32) clim = 32;
                int clo = (clim < 16) ? clim : 16;
                int chi = (clim > 16) ? (clim - 16) : 0;
                if (m01) {
                    svst1_s32(pg32, itau0_arr, itau0);
                    uint32_t mk = (m01 & 0xFFFFu) & rlo_mask;
                    while (mk) {
                        int r = __builtin_ctz(mk); mk &= mk - 1;
                        svst1_hor_za32(0, r, pg32, out_vals[n_rows].vals);
                        out_meta[n_rows++] = (RowMeta){ rbase + r, cbase, clo, itau0_arr[r] };
                    }
                    if (chi > 0) {
                        mk = (m01 >> 16) & rlo_mask;
                        while (mk) {
                            int r = __builtin_ctz(mk); mk &= mk - 1;
                            svst1_hor_za32(1, r, pg32, out_vals[n_rows].vals);
                            out_meta[n_rows++] = (RowMeta){ rbase + r, cbase + 16, chi, itau0_arr[r] };
                        }
                    }
                }
                if (m23 && rhi_mask) {
                    svst1_s32(pg32, itau1_arr, itau1);
                    uint32_t mk = (m23 & 0xFFFFu) & rhi_mask;
                    while (mk) {
                        int r = __builtin_ctz(mk); mk &= mk - 1;
                        svst1_hor_za32(2, r, pg32, out_vals[n_rows].vals);
                        out_meta[n_rows++] = (RowMeta){ rbase + 16 + r, cbase, clo, itau1_arr[r] };
                    }
                    if (chi > 0) {
                        mk = (m23 >> 16) & rhi_mask;
                        while (mk) {
                            int r = __builtin_ctz(mk); mk &= mk - 1;
                            svst1_hor_za32(3, r, pg32, out_vals[n_rows].vals);
                            out_meta[n_rows++] = (RowMeta){ rbase + 16 + r, cbase + 16, chi, itau1_arr[r] };
                        }
                    }
                }
            }
        }
    }
    return n_rows;
}

typedef struct {
    const CanonVamanaCert4 *cv;
    const int *refill_slots, *col_to_slot;
    int m, n_alive, n_atiles, n_btiles32;
    const int8_t *A1_pack, *B1_pack, *U2_row, *B2_row;
    const float *u0, *u_perp1, *u_perp2, *su1, *inv_su1, *eu1, *nhu1, *su2, *eu2, *nhu2;
    const float *p0, *p_perp1, *p_perp2, *sp1, *ep1, *pnorm1, *sp2, *ep2, *pnorm2;
    const float *t_max_p0, *t_min_p0, *t_max_pp1, *t_inv_s1, *t_max_ep1, *t_max_pn1;
    Cand *bests;
    float *tau_pad;
    atomic_int *next_at;
    int64_t raw_hits, stage1_surv, exact_evals;
} PathBArg;

static void *pathB_worker(void *arg) {
    PathBArg *a = (PathBArg *)arg;
    const CanonVamanaCert4 *cv = a->cv;
    int n_bt = a->n_btiles32;
    const int AT_CHUNK = 4, BT_BLK = 16;
    int max_rows = AT_CHUNK * 32 * BT_BLK * 2;
    Row16 *rvals = (Row16 *)aligned_alloc_64((size_t)max_rows * sizeof(Row16));
    RowMeta *rmeta = (RowMeta *)malloc((size_t)max_rows * sizeof(RowMeta));
    SurvHit *hits = (SurvHit *)malloc((size_t)max_rows * 16 * sizeof(SurvHit));
    int64_t raw_h = 0, s1_surv = 0, exact_ev = 0;

    while (1) {
        int a0 = atomic_fetch_add(a->next_at, AT_CHUNK);
        if (a0 >= a->n_atiles) break;
        int a1 = a0 + AT_CHUNK; if (a1 > a->n_atiles) a1 = a->n_atiles;

        for (int bt0 = 0; bt0 < n_bt; bt0 += BT_BLK) {
            int bt1 = bt0 + BT_BLK; if (bt1 > n_bt) bt1 = n_bt;
            int nr = sme_vert_pathB_dump(
                a->A1_pack, a0, a1, a->m, a->B1_pack, bt0, bt1, a->n_alive,
                a->u0, a->u_perp1, a->inv_su1, a->eu1, a->nhu1, a->tau_pad,
                a->t_max_p0, a->t_min_p0, a->t_max_pp1, a->t_inv_s1, a->t_max_ep1, a->t_max_pn1,
                rvals, rmeta
            );
            int nh = neon_extract_rows(rvals, rmeta, nr, hits);
            raw_h += nh;
            for (int h = 0; h < nh; h++) {
                int r = hits[h].r, pos = hits[h].q;
                int q = a->col_to_slot[pos], sp = a->refill_slots[r];
                if (q == sp) continue;

                float d0 = a->u0[r] * a->p0[pos];
                float d1 = a->su1[r] * a->sp1[pos] * (float)hits[h].idot;
                float err1 = a->nhu1[r] * a->ep1[pos] + a->eu1[r] * a->pnorm1[pos];
                float ub1 = d0 + d1 + err1 + a->u_perp1[r] * a->p_perp1[pos] + 1.0e-4f;
                if (ub1 < a->tau_pad[r]) continue;
                s1_surv++;

                /* Stage 2: 64d NEON vdotq_s32 (4 instructions!) */
                int32_t idot2 = neon_dot_s8(a->U2_row + (size_t)r * SUB_K2, a->B2_row + (size_t)pos * SUB_K2, SUB_K2);
                float d2_hat = a->su2[r] * a->sp2[pos] * (float)idot2;
                float err2 = a->nhu2[r] * a->ep2[pos] + a->eu2[r] * a->pnorm2[pos];
                float ub2 = d0 + d1 + d2_hat + err1 + err2 + a->u_perp2[r] * a->p_perp2[pos] + 1.4e-4f;
                if (ub2 < a->tau_pad[r]) continue;

                const int *cl = cv->topL_slots + (size_t)sp * cv->L_buf;
                if (is_excluded_slot(sp, cl, cv->topL_len[sp], q)) continue;

                /* Stage 3: Exact FP32 canon_sqdist! */
                float d2 = canon_sqdist(cv->vecs + (size_t)sp * cv->dim, cv->vecs + (size_t)q * cv->dim, cv->dim);
                exact_ev++;
                Cand c = { q, d2, cv->pis[q], cv->ext_ids[q] };
                if (a->bests[r].slot < 0 || cand_less(&c, &a->bests[r])) {
                    a->bests[r] = c;
                    a->tau_pad[r] = 1.0f - 0.5f * d2;
                }
            }
        }
    }
    free(rvals); free(rmeta); free(hits);
    a->raw_hits = raw_h; a->stage1_surv = s1_surv; a->exact_evals = exact_ev;
    return NULL;
}

/* Fast O(N) 2048-bucket counting sort by p0 (descending) */
static void sort_alive_by_p0(
    const float *p0_by_slot, const uint8_t *alive, int N_cap, int n_alive, int *col_to_slot
) {
    const int NB = 2048;
    int counts[2048] = {0}, offs[2048];
    int *bkts = (int *)malloc((size_t)n_alive * sizeof(int));
    int *slots = (int *)malloc((size_t)n_alive * sizeof(int));

    int ak = 0;
    for (int i = 0; i < N_cap; i++) {
        if (!alive[i]) continue;
        int b = (int)floorf((1.0f - p0_by_slot[i]) * 1023.5f);
        if (b < 0) b = 0; if (b >= NB) b = NB - 1;
        bkts[ak] = b; slots[ak] = i; counts[b]++; ak++;
    }
    int sum = 0;
    for (int b = 0; b < NB; b++) { offs[b] = sum; sum += counts[b]; }
    int cur[2048]; memcpy(cur, offs, sizeof(offs));
    for (int k = 0; k < n_alive; k++) col_to_slot[cur[bkts[k]]++] = slots[k];
    free(bkts); free(slots);
}

static void build_ephemeral_subspace_fast(
    const float *vecs, const int *refill_slots, int m, int dim, float *Q_all_out
) {
    int S = (m > 416) ? 416 : m;
    float *U_sub = (float *)aligned_alloc_64((size_t)S * dim * sizeof(float));
    double *q0d = (double *)calloc((size_t)dim, sizeof(double));
    for (int s = 0; s < S; s++) {
        int idx = (int)((int64_t)s * m / S);
        const float *v = vecs + (size_t)refill_slots[idx] * dim;
        memcpy(U_sub + (size_t)s * dim, v, (size_t)dim * sizeof(float));
        for (int j = 0; j < dim; j++) q0d[j] += (double)v[j];
    }
    double n0 = 0.0; for (int j = 0; j < dim; j++) n0 += q0d[j] * q0d[j];
    n0 = (n0 > 1e-24) ? (1.0 / sqrt(n0)) : 1.0;
    float *q0 = (float *)malloc((size_t)dim * sizeof(float));
    for (int j = 0; j < dim; j++) q0[j] = (float)(q0d[j] * n0);
    free(q0d);

    for (int s = 0; s < S; s++) {
        float *row = U_sub + (size_t)s * dim;
        float dot = canon_dot(row, q0, dim);
        for (int j = 0; j < dim; j++) row[j] -= dot * q0[j];
    }
    float *G = (float *)aligned_alloc_64((size_t)S * S * sizeof(float));
    cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasTrans, S, S, dim, 1.0f, U_sub, dim, U_sub, dim, 0.0f, G, S);

    float *evals = (float *)malloc((size_t)S * sizeof(float));
    __LAPACK_int n_lap = (__LAPACK_int)S, lda = n_lap, info = 0, lwork = -1, liwork = -1;
    float wkopt = 0.0f; __LAPACK_int iwkopt = 0; char jobz = 'V', uplo = 'U';
    ssyevd_(&jobz, &uplo, &n_lap, G, &lda, evals, &wkopt, &lwork, &iwkopt, &liwork, &info);
    lwork = (__LAPACK_int)wkopt; liwork = iwkopt;
    float *work = (float *)malloc((size_t)lwork * sizeof(float));
    __LAPACK_int *iwork = (__LAPACK_int *)malloc((size_t)liwork * sizeof(__LAPACK_int));
    ssyevd_(&jobz, &uplo, &n_lap, G, &lda, evals, work, &lwork, iwork, &liwork, &info);
    free(work); free(iwork);

    int K_use = (SUB_KTOT < S) ? SUB_KTOT : S;
    float *E_top = (float *)aligned_calloc_64((size_t)SUB_KTOT * S * sizeof(float));
    float min_ev = 1e30f;
    for (int k = 0; k < K_use; k++) {
        int col = S - 1 - k;
        float ev = evals[col];
        if (ev < min_ev) min_ev = ev;
        float inv_s = (ev > 1e-10f) ? (1.0f / sqrtf(ev)) : 0.0f;
        const float *evec = G + (size_t)col * S;
        float *dst = E_top + (size_t)k * S;
        for (int s = 0; s < S; s++) dst[s] = evec[s] * inv_s;
    }

    memcpy(Q_all_out, q0, (size_t)dim * sizeof(float));
    cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, SUB_KTOT, dim, S, 1.0f,
                E_top, S, U_sub, dim, 0.0f, Q_all_out + dim, dim);

    /* Right singular vectors V = (Sigma^-1 U^T) U_sub are already orthonormal to ~1e-6 when min_ev > 1e-4! */
    if (K_use < SUB_KTOT || min_ev <= 1e-4f) {
        __LAPACK_int M_qr = (__LAPACK_int)dim, N_qr = (__LAPACK_int)SUB_COLS, lda_qr = M_qr;
        float *tau_qr = (float *)malloc((size_t)SUB_COLS * sizeof(float));
        lwork = -1; wkopt = 0.0f; sgeqrf_(&M_qr, &N_qr, Q_all_out, &lda_qr, tau_qr, &wkopt, &lwork, &info);
        __LAPACK_int lw1 = (__LAPACK_int)wkopt;
        lwork = -1; wkopt = 0.0f; sorgqr_(&M_qr, &N_qr, &N_qr, Q_all_out, &lda_qr, tau_qr, &wkopt, &lwork, &info);
        __LAPACK_int lw2 = (__LAPACK_int)wkopt;
        lwork = (lw1 > lw2) ? lw1 : lw2;
        float *qwork = (float *)malloc((size_t)lwork * sizeof(float));
        sgeqrf_(&M_qr, &N_qr, Q_all_out, &lda_qr, tau_qr, qwork, &lwork, &info);
        sorgqr_(&M_qr, &N_qr, &N_qr, Q_all_out, &lda_qr, tau_qr, qwork, &lwork, &info);
        free(qwork); free(tau_qr);
    } else {
        /* Quick 1-pass orthogonalize against q0 + exact row re-normalization (~0.1ms) */
        for (int k = 1; k < SUB_COLS; k++) {
            float *row = Q_all_out + (size_t)k * dim;
            float d0 = canon_dot(row, q0, dim);
            float n2 = 0.0f;
            for (int j = 0; j < dim; j++) { row[j] -= d0 * q0[j]; n2 += row[j] * row[j]; }
            float inv = 1.0f / sqrtf(n2);
            for (int j = 0; j < dim; j++) row[j] *= inv;
        }
    }
    free(E_top); free(evals); free(G); free(q0); free(U_sub);
}

/* =========================================================================
 * Canonical Local Delete Repair (Vertical-ZA SME2 Cert8, 100% Exact!)
 * ========================================================================= */
static void canon_vamana_cert4_delete_slot_impl(
    CanonVamanaCert4 *cv, int x, DeleteStatsCert4 *stats_out,
    int *changed_slots_out, int max_changed, int *n_changed_out
) {
    double t_start = now_ms();
    DeleteStatsCert4 st;
    memset(&st, 0, sizeof(st));
    if (x < 0 || x >= cv->N_cap || !cv->alive[x]) { if (stats_out) *stats_out = st; return; }

    int rev_len = cv->rev_pool[x].len;
    int *rev_copy = (int *)malloc((size_t)(rev_len + 1) * sizeof(int));
    memcpy(rev_copy, cv->rev_pool[x].data, (size_t)rev_len * sizeof(int));

    int *topL_affected = (int *)malloc((size_t)(rev_len + 1) * sizeof(int));
    uint8_t *had_graph_edge = (uint8_t *)malloc((size_t)(rev_len + 1));
    int n_topL_affected = 0;
    int *need_refill = (int *)malloc((size_t)(rev_len + 1) * sizeof(int));
    int n_need_refill = 0;
    int *old_adj_buf = (int *)malloc((size_t)(rev_len + 1) * cv->R_tot * sizeof(int));
    int *old_deg_buf = (int *)malloc((size_t)(rev_len + 1) * sizeof(int));

    int saved_x_len = cv->topL_len[x];
    int *saved_x_topL = (int *)malloc((size_t)(saved_x_len + 1) * sizeof(int));
    memcpy(saved_x_topL, cv->topL_slots + (size_t)x * cv->L_buf, (size_t)saved_x_len * sizeof(int));

    cv->alive[x] = 0; cv->N_alive--;
    const float *vx = cv->vecs + (size_t)x * cv->dim;
    for (int k = 0; k < cv->dim; k++) cv->centroid_fp[k] -= (int64_t)llround((double)vx[k] * 1073741824.0);
    for (int j = 0; j < saved_x_len; j++) ivec_remove_swap(&cv->rev_pool[saved_x_topL[j]], x);
    cv->topL_len[x] = 0; cv->deg[x] = 0; cv->rev_pool[x].len = 0;

    for (int i = 0; i < rev_len; i++) {
        int p = rev_copy[i]; if (!cv->alive[p]) continue;
        int dp = cv->deg[p]; const int *arow = cv->adj + (size_t)p * cv->R_tot;
        uint8_t has_e = 0;
        for (int k = 0; k < dp; k++) if (arow[k] == x) { has_e = 1; st.nodes_with_graph_edge_to_x++; break; }

        int *trow = cv->topL_slots + (size_t)p * cv->L_buf;
        float *drow = cv->topL_dists + (size_t)p * cv->L_buf;
        int len = cv->topL_len[p], pos = -1;
        for (int j = 0; j < len; j++) if (trow[j] == x) { pos = j; break; }
        if (pos < 0) continue;

        for (int j = pos; j < len - 1; j++) { trow[j] = trow[j + 1]; drow[j] = drow[j + 1]; }
        cv->topL_len[p] = len - 1;

        if (pos < cv->L) {
            memcpy(old_adj_buf + (size_t)n_topL_affected * cv->R_tot, arow, (size_t)dp * sizeof(int));
            old_deg_buf[n_topL_affected] = dp;
            had_graph_edge[n_topL_affected] = has_e;
            topL_affected[n_topL_affected++] = p;
        }
        int target_min = (cv->N_alive - 1 < cv->L) ? (cv->N_alive - 1) : cv->L;
        if (cv->topL_len[p] < target_min) need_refill[n_need_refill++] = p;
    }
    st.nodes_in_topL_affected = n_topL_affected;

    double t_scan0 = now_ms();
    if (n_need_refill > 0) {
        st.scans_performed = n_need_refill;
        st.total_pairs_considered = (int64_t)n_need_refill * (int64_t)cv->N_alive;

        if (cv->slack == 0) {
            int m = n_need_refill, nt = cv->n_threads;
            int n_atiles = (m + 31) / 32;
            int M_pad32 = n_atiles * 32;
            Cand *bests = (Cand *)malloc((size_t)M_pad32 * sizeof(Cand));
            float *tau_pad = (float *)aligned_alloc_64((size_t)M_pad32 * sizeof(float));
            for (int r = m; r < M_pad32; r++) { bests[r] = (Cand){-1, 1e30f, UINT64_MAX, UINT64_MAX}; tau_pad[r] = 1e9f; }

            {
                atomic_int next_r = 0;
                int nt_init = (m < 32) ? 1 : nt;
                if (nt_init > (m + 31) / 32) nt_init = (m + 31) / 32;
                pthread_t th[32]; InitBoundArg iargs[32];
                for (int t = 0; t < nt_init; t++) {
                    iargs[t] = (InitBoundArg){ cv, need_refill, m, saved_x_topL, saved_x_len, bests, tau_pad, &next_r, 0 };
                    if (nt_init > 1) pthread_create(&th[t], NULL, init_bound_worker, &iargs[t]); else init_bound_worker(&iargs[t]);
                }
                for (int t = 0; t < nt_init; t++) { if (nt_init > 1) pthread_join(th[t], NULL); st.exact_fp32_evals += iargs[t].exact_evals; }
            }

            double t_init1 = now_ms();
            int do_prof = (getenv("CERT4_PROFILE") != NULL);
            int force_mode = 0;
            const char *fenv = getenv("CERT4_FORCE_PATH");
            if (fenv) force_mode = atoi(fenv); /* 1=PathA, 2=PathB */

            /* Persistent per-vector SHI Cert8 (Path A, 3.03 TMAC/s SME2-Vert) beats ephemeral Path B
             * across ALL |A_L| regimes (1..8,534+) with zero subspace setup overhead and zero BLAS! */
            int use_pathB = 0;
            if (force_mode == 2 && cv->dim >= 512) use_pathB = 1;
            st.used_subspace_path = use_pathB;

            if (use_pathB) {
                int dim = cv->dim, N_cap = cv->N_cap, n_alive = cv->N_alive;
                int n_btiles32 = (n_alive + 31) / 32, N_pad32 = n_btiles32 * 32;

                double tp0 = now_ms();
                float *Q_all = (float *)aligned_alloc_64((size_t)SUB_COLS * dim * sizeof(float));
                build_ephemeral_subspace_fast(cv->vecs, need_refill, m, dim, Q_all);
                double tp1 = now_ms();

                /* Fast parallel p0 = vecs @ q0 + 2048-bucket sort by p0 (ZERO 154MB P_proj!) */
                float *p0_by_slot = (float *)malloc((size_t)N_cap * sizeof(float));
                {
                    pthread_t th[32]; DotQ0Arg dargs[32];
                    for (int t = 0; t < nt; t++) {
                        dargs[t] = (DotQ0Arg){ cv->vecs, Q_all, cv->alive, N_cap, dim, t, nt, p0_by_slot };
                        if (nt > 1) pthread_create(&th[t], NULL, dot_q0_worker, &dargs[t]); else dot_q0_worker(&dargs[t]);
                    }
                    for (int t = 0; t < nt; t++) if (nt > 1) pthread_join(th[t], NULL);
                }
                int *col_to_slot = (int *)malloc((size_t)n_alive * sizeof(int));
                sort_alive_by_p0(p0_by_slot, cv->alive, N_cap, n_alive, col_to_slot);
                double tp2 = now_ms();

                /* Project U -> U_proj (small: m x 385 = 13MB) */
                float *U_raw = (float *)aligned_alloc_64((size_t)m * dim * sizeof(float));
                for (int r = 0; r < m; r++) memcpy(U_raw + (size_t)r * dim, cv->vecs + (size_t)need_refill[r] * dim, (size_t)dim * sizeof(float));
                float *U_proj = (float *)aligned_alloc_64((size_t)m * SUB_COLS * sizeof(float));
                cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasTrans, m, SUB_COLS, dim, 1.0f, U_raw, dim, Q_all, dim, 0.0f, U_proj, SUB_COLS);
                free(U_raw);

                float *p0 = (float *)aligned_alloc_64((size_t)N_pad32 * sizeof(float));
                float *p_perp1 = (float *)aligned_alloc_64((size_t)N_pad32 * sizeof(float));
                float *p_perp2 = (float *)aligned_alloc_64((size_t)N_pad32 * sizeof(float));
                int8_t *B1_pack = (int8_t *)aligned_alloc_64((size_t)n_btiles32 * SUB_K1 * 32);
                int8_t *B2_row  = (int8_t *)aligned_alloc_64((size_t)N_pad32 * SUB_K2);
                float *sp1 = (float *)aligned_alloc_64((size_t)N_pad32 * sizeof(float));
                float *ep1 = (float *)aligned_alloc_64((size_t)N_pad32 * sizeof(float));
                float *pn1 = (float *)aligned_alloc_64((size_t)N_pad32 * sizeof(float));
                float *sp2 = (float *)aligned_alloc_64((size_t)N_pad32 * sizeof(float));
                float *ep2 = (float *)aligned_alloc_64((size_t)N_pad32 * sizeof(float));
                float *pn2 = (float *)aligned_alloc_64((size_t)N_pad32 * sizeof(float));
                float *t_max_p0  = (float *)malloc((size_t)n_btiles32 * sizeof(float));
                float *t_min_p0  = (float *)malloc((size_t)n_btiles32 * sizeof(float));
                float *t_max_pp1 = (float *)malloc((size_t)n_btiles32 * sizeof(float));
                float *t_inv_s1  = (float *)malloc((size_t)n_btiles32 * sizeof(float));
                float *t_max_ep1 = (float *)malloc((size_t)n_btiles32 * sizeof(float));
                float *t_max_pn1 = (float *)malloc((size_t)n_btiles32 * sizeof(float));

                /* L2-resident 4096-row chunked projection + encoding (HOT in L2, ZERO 154MB page faults!) */
                const int BT_CHUNK = 128; /* 4096 rows */
                const int MAX_CR = BT_CHUNK * 32;
                float *P_chunk_raw  = (float *)aligned_alloc_64((size_t)MAX_CR * dim * sizeof(float));
                float *P_chunk_proj = (float *)aligned_alloc_64((size_t)MAX_CR * SUB_KTOT * sizeof(float));
                const float *Q_rest = Q_all + dim;

                for (int bt_off = 0; bt_off < n_btiles32; bt_off += BT_CHUNK) {
                    int n_bt_c = n_btiles32 - bt_off;
                    if (n_bt_c > BT_CHUNK) n_bt_c = BT_CHUNK;
                    int pos0 = bt_off * 32;
                    int cur_n = n_alive - pos0;
                    if (cur_n > n_bt_c * 32) cur_n = n_bt_c * 32;

                    {
                        pthread_t th[32]; GatherPArg gargs[32];
                        for (int t = 0; t < nt; t++) {
                            gargs[t] = (GatherPArg){ cv->vecs, col_to_slot, pos0, cur_n, dim, t, nt, P_chunk_raw };
                            if (nt > 1) pthread_create(&th[t], NULL, gather_p_worker, &gargs[t]); else gather_p_worker(&gargs[t]);
                        }
                        for (int t = 0; t < nt; t++) if (nt > 1) pthread_join(th[t], NULL);
                    }
                    cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasTrans, cur_n, SUB_KTOT, dim, 1.0f,
                                P_chunk_raw, dim, Q_rest, dim, 0.0f, P_chunk_proj, SUB_KTOT);
                    {
                        pthread_t th[32]; SubEncodePChunkArg epargs[32];
                        for (int t = 0; t < nt; t++) {
                            epargs[t] = (SubEncodePChunkArg){
                                P_chunk_proj, p0_by_slot, cv->vec_sqnorm, col_to_slot,
                                bt_off, n_bt_c, n_alive,
                                p0, p_perp1, p_perp2, B1_pack, B2_row, sp1, ep1, pn1, sp2, ep2, pn2,
                                t_max_p0, t_min_p0, t_max_pp1, t_inv_s1, t_max_ep1, t_max_pn1, t, nt
                            };
                            if (nt > 1) pthread_create(&th[t], NULL, sub_encode_p_chunk_worker, &epargs[t]); else sub_encode_p_chunk_worker(&epargs[t]);
                        }
                        for (int t = 0; t < nt; t++) if (nt > 1) pthread_join(th[t], NULL);
                    }
                }
                free(P_chunk_raw); free(P_chunk_proj); free(p0_by_slot); free(Q_all);
                double tp3 = now_ms(), tp4 = tp3;

                float *u0 = (float *)aligned_calloc_64((size_t)M_pad32 * sizeof(float));
                float *u_perp1 = (float *)aligned_calloc_64((size_t)M_pad32 * sizeof(float));
                float *u_perp2 = (float *)aligned_calloc_64((size_t)M_pad32 * sizeof(float));
                int8_t *U1_row = (int8_t *)aligned_alloc_64((size_t)m * SUB_K1);
                int8_t *U2_row = (int8_t *)aligned_alloc_64((size_t)m * SUB_K2);
                float *su1 = (float *)aligned_calloc_64((size_t)M_pad32 * sizeof(float));
                float *inv_su1 = (float *)aligned_calloc_64((size_t)M_pad32 * sizeof(float));
                float *eu1 = (float *)aligned_calloc_64((size_t)M_pad32 * sizeof(float));
                float *nhu1 = (float *)aligned_calloc_64((size_t)M_pad32 * sizeof(float));
                float *su2 = (float *)malloc((size_t)m * sizeof(float));
                float *eu2 = (float *)malloc((size_t)m * sizeof(float));
                float *nhu2 = (float *)malloc((size_t)m * sizeof(float));
                for (int r = m; r < M_pad32; r++) { su1[r] = 1.0f; inv_su1[r] = 1.0f; }

                {
                    pthread_t th[32]; SubEncodeUArg euargs[32];
                    for (int t = 0; t < nt; t++) {
                        euargs[t] = (SubEncodeUArg){
                            U_proj, cv->vec_sqnorm, need_refill, m, u0, u_perp1, u_perp2,
                            U1_row, U2_row, su1, inv_su1, eu1, nhu1, su2, eu2, nhu2, t, nt
                        };
                        if (nt > 1) pthread_create(&th[t], NULL, sub_encode_u_worker, &euargs[t]); else sub_encode_u_worker(&euargs[t]);
                    }
                    for (int t = 0; t < nt; t++) if (nt > 1) pthread_join(th[t], NULL);
                }
                free(U_proj);

                int8_t *A1_pack = (int8_t *)aligned_alloc_64((size_t)n_atiles * 32 * SUB_K1);
                pack_sme32_matrix(U1_row, A1_pack, m, SUB_K1);
                free(U1_row);
                double tp5 = now_ms();

                int64_t total_raw_hits = 0;
                {
                    atomic_int next_at = 0; pthread_t th[32]; PathBArg bargs[32];
                    for (int t = 0; t < nt; t++) {
                        bargs[t] = (PathBArg){
                            cv, need_refill, col_to_slot, m, n_alive, n_atiles, n_btiles32,
                            A1_pack, B1_pack, U2_row, B2_row,
                            u0, u_perp1, u_perp2, su1, inv_su1, eu1, nhu1, su2, eu2, nhu2,
                            p0, p_perp1, p_perp2, sp1, ep1, pn1, sp2, ep2, pn2,
                            t_max_p0, t_min_p0, t_max_pp1, t_inv_s1, t_max_ep1, t_max_pn1,
                            bests, tau_pad, &next_at, 0, 0, 0
                        };
                        if (nt > 1) pthread_create(&th[t], NULL, pathB_worker, &bargs[t]); else pathB_worker(&bargs[t]);
                    }
                    for (int t = 0; t < nt; t++) {
                        if (nt > 1) pthread_join(th[t], NULL);
                        total_raw_hits += bargs[t].raw_hits;
                        st.stage1_survivors += bargs[t].stage1_surv;
                        st.exact_fp32_evals += bargs[t].exact_evals;
                    }
                }
                double tp6 = now_ms();
                if (do_prof) {
                    fprintf(stderr,
                        "[PathB m=%d nt=%d] init=%.1f sub=%.1f proj=%.1f sort=%.1f encP=%.1f encU=%.1f scan=%.1f | raw=%.2f%% s1=%.2f%% fp32=%.3f%%\n",
                        m, nt, t_init1 - t_scan0, tp1 - tp0, tp2 - tp1, tp3 - tp2, tp4 - tp3, tp5 - tp4, tp6 - tp5,
                        100.0 * (double)total_raw_hits / (double)st.total_pairs_considered,
                        100.0 * (double)st.stage1_survivors / (double)st.total_pairs_considered,
                        100.0 * (double)st.exact_fp32_evals / (double)st.total_pairs_considered
                    );
                }

                free(col_to_slot); free(A1_pack); free(U2_row);
                free(u0); free(u_perp1); free(u_perp2);
                free(su1); free(inv_su1); free(eu1); free(nhu1); free(su2); free(eu2); free(nhu2);
                free(p0); free(p_perp1); free(p_perp2);
                free(B1_pack); free(B2_row);
                free(sp1); free(ep1); free(pn1); free(sp2); free(ep2); free(pn2);
                free(t_max_p0); free(t_min_p0); free(t_max_pp1);
                free(t_inv_s1); free(t_max_ep1); free(t_max_pn1);
            } else {
                double tp0 = now_ms();
                int8_t *A_pack = (int8_t *)aligned_alloc_64((size_t)n_atiles * 32 * cv->dim);
                pack_queries_from_sme32(cv->cert8_B_pack, need_refill, m, cv->dim, A_pack);
                float *su_pad = (float *)aligned_calloc_64((size_t)M_pad32 * sizeof(float));
                float *inv_su_pad = (float *)aligned_calloc_64((size_t)M_pad32 * sizeof(float));
                float *eu_pad = (float *)aligned_calloc_64((size_t)M_pad32 * sizeof(float));
                float *nhu_pad = (float *)aligned_calloc_64((size_t)M_pad32 * sizeof(float));
                for (int r = 0; r < m; r++) {
                    int s = need_refill[r];
                    su_pad[r] = cv->cert8_scale[s]; inv_su_pad[r] = 1.0f / su_pad[r];
                    eu_pad[r] = cv->cert8_eps[s];   nhu_pad[r] = cv->cert8_norm_hat[s];
                }
                for (int r = m; r < M_pad32; r++) { su_pad[r] = 1.0f; inv_su_pad[r] = 1.0f; }

                int par_over_m = (nt == 1 || n_atiles >= nt * 4);
                atomic_int next_chunk = 0; pthread_t th[32]; PathAArg pargs[32];
                if (nt > 1 && !par_over_m) {
                    Cand *th_bests = (Cand *)malloc((size_t)nt * M_pad32 * sizeof(Cand));
                    float *th_taus = (float *)aligned_alloc_64((size_t)nt * M_pad32 * sizeof(float));
                    for (int t = 0; t < nt; t++) {
                        memcpy(th_bests + (size_t)t * M_pad32, bests, (size_t)M_pad32 * sizeof(Cand));
                        memcpy(th_taus  + (size_t)t * M_pad32, tau_pad, (size_t)M_pad32 * sizeof(float));
                        pargs[t] = (PathAArg){
                            cv, A_pack, need_refill, su_pad, inv_su_pad, eu_pad, nhu_pad, m, n_atiles, 0, &next_chunk,
                            th_bests + (size_t)t * M_pad32, th_taus + (size_t)t * M_pad32, 0, 0
                        };
                        pthread_create(&th[t], NULL, pathA_worker, &pargs[t]);
                    }
                    for (int t = 0; t < nt; t++) {
                        pthread_join(th[t], NULL);
                        st.stage1_survivors += pargs[t].stage1_surv;
                        st.exact_fp32_evals += pargs[t].exact_evals;
                        const Cand *tb = th_bests + (size_t)t * M_pad32;
                        for (int r = 0; r < m; r++)
                            if (tb[r].slot >= 0 && (bests[r].slot < 0 || cand_less(&tb[r], &bests[r]))) bests[r] = tb[r];
                    }
                    free(th_bests); free(th_taus);
                } else {
                    for (int t = 0; t < nt; t++) {
                        pargs[t] = (PathAArg){
                            cv, A_pack, need_refill, su_pad, inv_su_pad, eu_pad, nhu_pad, m, n_atiles, 1, &next_chunk,
                            bests, tau_pad, 0, 0
                        };
                        if (nt > 1) pthread_create(&th[t], NULL, pathA_worker, &pargs[t]); else pathA_worker(&pargs[t]);
                    }
                    for (int t = 0; t < nt; t++) {
                        if (nt > 1) pthread_join(th[t], NULL);
                        st.stage1_survivors += pargs[t].stage1_surv;
                        st.exact_fp32_evals += pargs[t].exact_evals;
                    }
                }
                double tp1 = now_ms();
                if (do_prof) {
                    fprintf(stderr,
                        "[PathA m=%d nt=%d parM=%d] init=%.1f scan=%.1f | s1=%.2f%% fp32=%.3f%%\n",
                        m, nt, par_over_m, t_init1 - t_scan0, tp1 - tp0,
                        100.0 * (double)st.stage1_survivors / (double)st.total_pairs_considered,
                        100.0 * (double)st.exact_fp32_evals / (double)st.total_pairs_considered
                    );
                }
                free(su_pad); free(inv_su_pad); free(eu_pad); free(nhu_pad); free(A_pack);
            }

            for (int r = 0; r < m; r++) {
                int p = need_refill[r]; Cand best = bests[r];
                if (best.slot >= 0) {
                    int len = cv->topL_len[p];
                    cv->topL_slots[(size_t)p * cv->L_buf + len] = best.slot;
                    cv->topL_dists[(size_t)p * cv->L_buf + len] = best.dist;
                    cv->topL_len[p] = len + 1;
                    ivec_push(&cv->rev_pool[best.slot], p);
                }
            }
            free(bests); free(tau_pad);
        } else {
            int dim = cv->dim, N_cap = cv->N_cap;
            for (int r = 0; r < n_need_refill; r++) {
                int p = need_refill[r], oldl = cv->topL_len[p];
                const int *orow = cv->topL_slots + (size_t)p * cv->L_buf;
                for (int j = 0; j < oldl; j++) ivec_remove_swap(&cv->rev_pool[orow[j]], p);
            }
            float *Qmat = (float *)aligned_alloc_64((size_t)n_need_refill * dim * sizeof(float));
            for (int r = 0; r < n_need_refill; r++) memcpy(Qmat + (size_t)r * dim, cv->vecs + (size_t)need_refill[r] * dim, (size_t)dim * sizeof(float));
            int *all_cap_slots = (int *)malloc((size_t)N_cap * sizeof(int));
            for (int c = 0; c < N_cap; c++) all_cap_slots[c] = c;
            int chunk = (n_need_refill < 512) ? n_need_refill : 512;
            float *dots = (float *)aligned_alloc_64((size_t)chunk * N_cap * sizeof(float));
            for (int off = 0; off < n_need_refill; off += chunk) {
                int cur = (off + chunk <= n_need_refill) ? chunk : (n_need_refill - off);
                cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasTrans, cur, N_cap, dim, 1.0f,
                            Qmat + (size_t)off * dim, dim, cv->vecs, dim, 0.0f, dots, N_cap);
                int nt = cv->n_threads; if (cur < nt) nt = cur;
                pthread_t th[32]; TileTopKArg targs[32];
                for (int t = 0; t < nt; t++) {
                    targs[t] = (TileTopKArg){ cv, dots, need_refill + off, all_cap_slots, cur, N_cap, t, nt, 5e-4f };
                    if (nt > 1) pthread_create(&th[t], NULL, tile_topk_worker, &targs[t]); else tile_topk_worker(&targs[t]);
                }
                for (int t = 0; t < nt; t++) if (nt > 1) pthread_join(th[t], NULL);
            }
            for (int r = 0; r < n_need_refill; r++) {
                int p = need_refill[r], nl = cv->topL_len[p];
                const int *nrow = cv->topL_slots + (size_t)p * cv->L_buf;
                for (int j = 0; j < nl; j++) ivec_push(&cv->rev_pool[nrow[j]], p);
            }
            free(dots); free(all_cap_slots); free(Qmat);
        }
    }
    double t_scan1 = now_ms();
    st.scan_ms = t_scan1 - t_scan0;

    int old_rank = cv->slot_to_pirank[x];
    if (cv->entry_mode == 1 || cv->skip_r > 0) {
        int tail = cv->N_alive - old_rank;
        if (tail > 0) {
            memmove(cv->pi_order + old_rank, cv->pi_order + old_rank + 1, (size_t)tail * sizeof(PiEntry));
            for (int i = old_rank; i < cv->N_alive; i++) cv->slot_to_pirank[cv->pi_order[i].slot] = i;
        }
        cv->slot_to_pirank[x] = -1;
    }
    if (cv->entry_mode == 1) { if (old_rank < cv->entry_count) update_canonical_entries(cv); }
    else update_canonical_entries(cv);

    int n_chg_rec = 0;
    if (cv->skip_r > 0) {
        int *all_alive = (int *)malloc((size_t)cv->N_alive * sizeof(int));
        int *old_adj_all = (int *)malloc((size_t)cv->N_alive * cv->R_tot * sizeof(int));
        int *old_deg_all = (int *)malloc((size_t)cv->N_alive * sizeof(int));
        for (int i = 0; i < cv->N_alive; i++) {
            int p = cv->pi_order[i].slot;
            all_alive[i] = p;
            old_deg_all[i] = cv->deg[p];
            memcpy(old_adj_all + (size_t)i * cv->R_tot, cv->adj + (size_t)p * cv->R_tot, (size_t)cv->deg[p] * sizeof(int));
        }
        atomic_int next_i = 0; int nt = cv->n_threads;
        pthread_t th[32]; PruneDynArg pargs[32];
        for (int t = 0; t < nt; t++) {
            pargs[t] = (PruneDynArg){ cv, all_alive, NULL, cv->N_alive, &next_i };
            if (nt > 1) pthread_create(&th[t], NULL, prune_dyn_worker, &pargs[t]); else prune_dyn_worker(&pargs[t]);
        }
        for (int t = 0; t < nt; t++) if (nt > 1) pthread_join(th[t], NULL);

        for (int i = 0; i < cv->N_alive; i++) {
            int p = all_alive[i], nd = cv->deg[p], od = old_deg_all[i];
            st.edges_touched += od + nd;
            int changed = (nd != od);
            if (!changed) {
                const int *oa = old_adj_all + (size_t)i * cv->R_tot, *na = cv->adj + (size_t)p * cv->R_tot;
                for (int k = 0; k < nd; k++) if (oa[k] != na[k]) { changed = 1; break; }
            }
            if (changed) {
                st.nodes_adj_changed++;
                if (changed_slots_out && n_chg_rec < max_changed) changed_slots_out[n_chg_rec++] = p;
            }
        }
        free(all_alive); free(old_adj_all); free(old_deg_all);
    } else {
        if (n_topL_affected > 0) {
            atomic_int next_i = 0;
            int nt = (n_topL_affected < 32) ? 1 : cv->n_threads;
            pthread_t th[32]; PruneDynArg pargs[32];
            for (int t = 0; t < nt; t++) {
                pargs[t] = (PruneDynArg){ cv, topL_affected, had_graph_edge, n_topL_affected, &next_i };
                if (nt > 1) pthread_create(&th[t], NULL, prune_dyn_worker, &pargs[t]); else prune_dyn_worker(&pargs[t]);
            }
            for (int t = 0; t < nt; t++) if (nt > 1) pthread_join(th[t], NULL);
        }
        for (int i = 0; i < n_topL_affected; i++) {
            int p = topL_affected[i], nd = cv->deg[p], od = old_deg_buf[i];
            st.edges_touched += od + nd;
            int changed = (nd != od);
            if (!changed) {
                const int *oa = old_adj_buf + (size_t)i * cv->R_tot, *na = cv->adj + (size_t)p * cv->R_tot;
                for (int k = 0; k < nd; k++) if (oa[k] != na[k]) { changed = 1; break; }
            }
            if (changed) {
                st.nodes_adj_changed++;
                if (changed_slots_out && n_chg_rec < max_changed) changed_slots_out[n_chg_rec++] = p;
            }
        }
    }
    if (n_changed_out) *n_changed_out = n_chg_rec;

    /* Explicit physical zero-wipe of all erased vector, adjacency, top-L, rev-pool,
     * metadata, and Cert8 auxiliary bytes belonging to deleted slot x! */
    memset(cv->vecs + (size_t)x * cv->dim, 0, (size_t)cv->dim * sizeof(float));
    memset(cv->adj + (size_t)x * cv->R_tot, 0, (size_t)cv->R_tot * sizeof(int));
    memset(cv->topL_slots + (size_t)x * cv->L_buf, 0, (size_t)cv->L_buf * sizeof(int));
    memset(cv->topL_dists + (size_t)x * cv->L_buf, 0, (size_t)cv->L_buf * sizeof(float));
    if (cv->rev_pool[x].data && cv->rev_pool[x].cap > 0) {
        memset(cv->rev_pool[x].data, 0, (size_t)cv->rev_pool[x].cap * sizeof(int));
    }
    cv->ext_ids[x] = 0ULL;
    cv->pis[x] = 0ULL;
    cv->vec_sqnorm[x] = 0.0f;
    cv->cert8_scale[x] = 0.0f;
    cv->cert8_eps[x] = 0.0f;
    cv->cert8_norm_hat[x] = 0.0f;
    cv->cert8_norm_raw[x] = 0.0f;
    {
        int bt = x >> 5, sub = x & 31, k4_n = cv->dim >> 2;
        int8_t *base = cv->cert8_B_pack + (size_t)bt * cv->dim * 32 + (sub >> 4) * 64 + (sub & 15) * 4;
        for (int k4 = 0; k4 < k4_n; k4++) memset(base + (size_t)k4 * 128, 0, 4);
    }

    double t_end = now_ms();
    st.prune_ms = t_end - t_scan1;
    st.wall_ms = t_end - t_start;

    free(saved_x_topL); free(rev_copy); free(topL_affected); free(had_graph_edge);
    free(need_refill); free(old_adj_buf); free(old_deg_buf);
    if (stats_out) *stats_out = st;
}

int canon_vamana_cert4_verify_slot_zero_wiped(const CanonVamanaCert4 *cv, int x) {
    if (!cv || x < 0 || x >= cv->N_cap || cv->alive[x]) return 0;
    const uint8_t *vp = (const uint8_t *)(cv->vecs + (size_t)x * cv->dim);
    for (size_t i = 0; i < (size_t)cv->dim * sizeof(float); i++) if (vp[i] != 0) return 0;
    const uint8_t *ap = (const uint8_t *)(cv->adj + (size_t)x * cv->R_tot);
    for (size_t i = 0; i < (size_t)cv->R_tot * sizeof(int); i++) if (ap[i] != 0) return 0;
    const uint8_t *tp = (const uint8_t *)(cv->topL_slots + (size_t)x * cv->L_buf);
    for (size_t i = 0; i < (size_t)cv->L_buf * sizeof(int); i++) if (tp[i] != 0) return 0;
    const uint8_t *dp = (const uint8_t *)(cv->topL_dists + (size_t)x * cv->L_buf);
    for (size_t i = 0; i < (size_t)cv->L_buf * sizeof(float); i++) if (dp[i] != 0) return 0;
    if (cv->rev_pool[x].data && cv->rev_pool[x].cap > 0) {
        const uint8_t *rp = (const uint8_t *)cv->rev_pool[x].data;
        for (size_t i = 0; i < (size_t)cv->rev_pool[x].cap * sizeof(int); i++) if (rp[i] != 0) return 0;
    }
    if (cv->ext_ids[x] != 0ULL || cv->pis[x] != 0ULL || cv->deg[x] != 0 || cv->topL_len[x] != 0) return 0;
    if (cv->vec_sqnorm[x] != 0.0f || cv->cert8_scale[x] != 0.0f || cv->cert8_eps[x] != 0.0f ||
        cv->cert8_norm_hat[x] != 0.0f || cv->cert8_norm_raw[x] != 0.0f) return 0;
    int bt = x >> 5, sub = x & 31, k4_n = cv->dim >> 2;
    const int8_t *base = cv->cert8_B_pack + (size_t)bt * cv->dim * 32 + (sub >> 4) * 64 + (sub & 15) * 4;
    for (int k4 = 0; k4 < k4_n; k4++) {
        const int8_t *p = base + (size_t)k4 * 128;
        if (p[0] != 0 || p[1] != 0 || p[2] != 0 || p[3] != 0) return 0;
    }
    return 1;
}

void canon_vamana_cert4_delete_slot(CanonVamanaCert4 *cv, int x, DeleteStatsCert4 *stats_out) {
    canon_vamana_cert4_delete_slot_impl(cv, x, stats_out, NULL, 0, NULL);
}

void canon_vamana_cert4_delete_slot_tracked(
    CanonVamanaCert4 *cv, int x, DeleteStatsCert4 *stats_out,
    int *changed_slots_out, int max_changed, int *n_changed_out
) {
    canon_vamana_cert4_delete_slot_impl(cv, x, stats_out, changed_slots_out, max_changed, n_changed_out);
}

void canon_vamana_cert4_sha256(CanonVamanaCert4 *cv, int full_state_mode, char hex_out[65]) {
    update_canonical_pi_order(cv);
    Sha256Ctx ctx; sha256_init(&ctx);
    uint32_t magic = full_state_mode ? 0x43564653u : 0x43564750u;
    uint32_t hdr[7] = {
        magic, (uint32_t)cv->N_alive, (uint32_t)cv->dim,
        (uint32_t)cv->R, (uint32_t)cv->L, (uint32_t)cv->skip_r, (uint32_t)cv->entry_count
    };
    sha256_update(&ctx, hdr, sizeof(hdr));
    sha256_update(&ctx, &cv->alpha, sizeof(float));
    for (int i = 0; i < cv->entry_count; i++) { uint64_t eid = cv->ext_ids[cv->entries[i]]; sha256_update(&ctx, &eid, sizeof(uint64_t)); }
    for (int r = 0; r < cv->N_alive; r++) {
        int s = cv->pi_order[r].slot;
        uint64_t eid = cv->ext_ids[s], pi = cv->pis[s]; uint32_t d = (uint32_t)cv->deg[s];
        sha256_update(&ctx, &eid, sizeof(uint64_t)); sha256_update(&ctx, &pi, sizeof(uint64_t));
        sha256_update(&ctx, cv->vecs + (size_t)s * cv->dim, (size_t)cv->dim * sizeof(float));
        sha256_update(&ctx, &d, sizeof(uint32_t));
        const int *arow = cv->adj + (size_t)s * cv->R_tot;
        for (uint32_t k = 0; k < d; k++) { uint64_t neid = cv->ext_ids[arow[k]]; sha256_update(&ctx, &neid, sizeof(uint64_t)); }
        if (full_state_mode) {
            uint32_t clen = (uint32_t)(cv->topL_len[s] < cv->L ? cv->topL_len[s] : cv->L);
            sha256_update(&ctx, &clen, sizeof(uint32_t));
            const int *trow = cv->topL_slots + (size_t)s * cv->L_buf;
            const float *drow = cv->topL_dists + (size_t)s * cv->L_buf;
            for (uint32_t k = 0; k < clen; k++) {
                uint64_t ceid = cv->ext_ids[trow[k]];
                sha256_update(&ctx, &ceid, sizeof(uint64_t)); sha256_update(&ctx, &drow[k], sizeof(float));
            }
            int rlen = cv->rev_pool[s].len;
            PiEntry *re = (PiEntry *)malloc((size_t)(rlen + 1) * sizeof(PiEntry));
            int rc = 0;
            for (int j = 0; j < rlen; j++) {
                int p = cv->rev_pool[s].data[j]; if (!cv->alive[p]) continue;
                int pl = cv->topL_len[p] < cv->L ? cv->topL_len[p] : cv->L;
                const int *prow = cv->topL_slots + (size_t)p * cv->L_buf;
                int found = 0; for (int u = 0; u < pl; u++) if (prow[u] == s) { found = 1; break; }
                if (found) re[rc++] = (PiEntry){ p, cv->pis[p], cv->ext_ids[p] };
            }
            qsort(re, (size_t)rc, sizeof(PiEntry), cmp_pi_entry);
            uint32_t rc32 = (uint32_t)rc; sha256_update(&ctx, &rc32, sizeof(uint32_t));
            for (int j = 0; j < rc; j++) sha256_update(&ctx, &re[j].ext_id, sizeof(uint64_t));
            free(re);
        }
    }
    uint8_t digest[32]; sha256_final(&ctx, digest);
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 32; i++) { hex_out[i*2] = HEX[digest[i] >> 4]; hex_out[i*2+1] = HEX[digest[i] & 0xF]; }
    hex_out[64] = '\0';
}

void canon_vamana_cert4_get_degrees(
    const CanonVamanaCert4 *cv, int *out_deg_arr, int *in_deg_graph_arr, int *in_deg_topL_arr
) {
    memset(in_deg_graph_arr, 0, (size_t)cv->N_cap * sizeof(int));
    memset(in_deg_topL_arr, 0, (size_t)cv->N_cap * sizeof(int));
    for (int i = 0; i < cv->N_cap; i++) {
        out_deg_arr[i] = cv->alive[i] ? cv->deg[i] : 0;
        if (!cv->alive[i]) continue;
        const int *arow = cv->adj + (size_t)i * cv->R_tot;
        for (int k = 0; k < cv->deg[i]; k++) in_deg_graph_arr[arow[k]]++;
        int tl = cv->topL_len[i] < cv->L ? cv->topL_len[i] : cv->L;
        const int *trow = cv->topL_slots + (size_t)i * cv->L_buf;
        for (int k = 0; k < tl; k++) in_deg_topL_arr[trow[k]]++;
    }
}

double canon_vamana_cert4_aux_bytes_per_vec(const CanonVamanaCert4 *cv) {
    if (!cv || cv->N_cap <= 0) return 0.0;
    size_t cert8_bytes = (size_t)cv->n_btiles32 * cv->dim * 32
                       + (size_t)cv->N_pad32 * 5 * sizeof(float)
                       + (size_t)cv->n_btiles32 * 4 * sizeof(float);
    return (double)cert8_bytes / (double)cv->N_cap;
}

/* =========================================================================
 * Query Engine & Conservative IEEE-754 FP64 Pruning Bound Verifier
 * ========================================================================= */
typedef struct {
    int slot;
    float dist;
    uint8_t expanded;
} BeamItemCert4;

static void cert4_beam_search_single(
    int N_cap, int dim, int R_stride,
    const float *vecs, const uint8_t *alive,
    const int *adj, const int *deg,
    const int *entries, int entry_count,
    const float *query, int k, int ef_search,
    uint32_t *visited, uint32_t stamp,
    int *out_slots, int *out_dist_evals
) {
    if (ef_search < k) ef_search = k;
    BeamItemCert4 beam_stack[2048];
    BeamItemCert4 *beam = (ef_search <= 2048) ? beam_stack : (BeamItemCert4 *)malloc((size_t)ef_search * sizeof(BeamItemCert4));
    int nb = 0, evals = 0;

    for (int e = 0; e < entry_count; e++) {
        int s = entries[e];
        if (s < 0 || s >= N_cap || !alive[s] || visited[s] == stamp) continue;
        visited[s] = stamp;
        float d = canon_sqdist(query, vecs + (size_t)s * dim, dim);
        evals++;
        int pos = nb;
        if (pos == ef_search) {
            if (d >= beam[nb - 1].dist) continue;
            pos = ef_search - 1;
        } else nb++;
        while (pos > 0 && beam[pos - 1].dist > d) { beam[pos] = beam[pos - 1]; pos--; }
        beam[pos].slot = s; beam[pos].dist = d; beam[pos].expanded = 0;
    }

    while (1) {
        int pick = -1;
        for (int i = 0; i < nb; i++) if (!beam[i].expanded) { pick = i; break; }
        if (pick < 0) break;
        beam[pick].expanded = 1;
        int u = beam[pick].slot, du = deg[u];
        const int *nbrs = adj + (size_t)u * R_stride;
        for (int j = 0; j < du; j++) {
            int v = nbrs[j];
            if (v < 0 || v >= N_cap || visited[v] == stamp) continue;
            visited[v] = stamp;
            if (!alive[v]) continue;
            float dv = canon_sqdist(query, vecs + (size_t)v * dim, dim);
            evals++;
            if (nb < ef_search || dv < beam[nb - 1].dist) {
                int pos = nb;
                if (pos == ef_search) pos = ef_search - 1;
                else nb++;
                while (pos > 0 && beam[pos - 1].dist > dv) { beam[pos] = beam[pos - 1]; pos--; }
                beam[pos].slot = v; beam[pos].dist = dv; beam[pos].expanded = 0;
            }
        }
    }

    int out_n = (nb < k) ? nb : k;
    for (int i = 0; i < out_n; i++) out_slots[i] = beam[i].slot;
    for (int i = out_n; i < k; i++) out_slots[i] = -1;
    if (out_dist_evals) *out_dist_evals = evals;
    if (beam != beam_stack) free(beam);
}

void canon_vamana_cert4_search_batch(
    const CanonVamanaCert4 *cv,
    const float *queries,
    int n_queries,
    int k,
    int ef_search,
    uint64_t *out_ext_ids,
    double *mean_query_ms_out,
    double *mean_dist_evals_out
) {
    uint32_t *visited = (uint32_t *)calloc((size_t)cv->N_cap, sizeof(uint32_t));
    uint32_t stamp = 0;
    int *slot_buf = (int *)malloc((size_t)k * sizeof(int));
    int64_t total_evals = 0;

    double t0 = now_ms();
    for (int qi = 0; qi < n_queries; qi++) {
        stamp++;
        int ev = 0;
        cert4_beam_search_single(
            cv->N_cap, cv->dim, cv->R_tot,
            cv->vecs, cv->alive, cv->adj, cv->deg,
            cv->entries, cv->entry_count,
            queries + (size_t)qi * cv->dim, k, ef_search,
            visited, stamp, slot_buf, &ev
        );
        total_evals += ev;
        for (int j = 0; j < k; j++) {
            out_ext_ids[(size_t)qi * k + j] = (slot_buf[j] >= 0) ? cv->ext_ids[slot_buf[j]] : UINT64_MAX;
        }
    }
    double elapsed = now_ms() - t0;
    free(visited);
    free(slot_buf);
    if (mean_query_ms_out) *mean_query_ms_out = elapsed / (double)n_queries;
    if (mean_dist_evals_out) *mean_dist_evals_out = (double)total_evals / (double)n_queries;
}

typedef struct {
    int64_t total_pairs_checked;
    int64_t false_prunes_ub_vs_fp64;
    int64_t false_prunes_ub_vs_fp32;
    int64_t false_prunes_itau_vs_fp64;
    double min_margin_ub_minus_fp64;
    double min_margin_ub_minus_fp32;
    double max_abs_fp32_minus_fp64;
    double mean_ub_minus_fp64;
} BoundsAuditResult;

static inline void unpack_cert8_slot(const int8_t *B_pack, int slot, int dim, int8_t *out) {
    int bt = slot >> 5, sub = slot & 31, k4_n = dim >> 2;
    const int8_t *base = B_pack + (size_t)bt * dim * 32 + (sub >> 4) * 64 + (sub & 15) * 4;
    for (int k4 = 0; k4 < k4_n; k4++) memcpy(out + k4 * 4, base + (size_t)k4 * 128, 4);
}

void canon_vamana_cert4_audit_fp64_bounds(
    const CanonVamanaCert4 *cv,
    const int *q_slots,
    int n_q,
    BoundsAuditResult *out
) {
    int dim = cv->dim;
    int N = cv->N_cap;
    int8_t *qu = (int8_t *)aligned_alloc_64((size_t)dim);
    int8_t *qv_all = (int8_t *)aligned_alloc_64((size_t)N * dim);
    for (int s = 0; s < N; s++) {
        if (cv->alive[s]) unpack_cert8_slot(cv->cert8_B_pack, s, dim, qv_all + (size_t)s * dim);
    }

    BoundsAuditResult r;
    r.total_pairs_checked = 0;
    r.false_prunes_ub_vs_fp64 = 0;
    r.false_prunes_ub_vs_fp32 = 0;
    r.false_prunes_itau_vs_fp64 = 0;
    r.min_margin_ub_minus_fp64 = 1e9;
    r.min_margin_ub_minus_fp32 = 1e9;
    r.max_abs_fp32_minus_fp64 = 0.0;
    double sum_margin = 0.0;

    for (int qi = 0; qi < n_q; qi++) {
        int u = q_slots[qi];
        if (u < 0 || u >= N || !cv->alive[u]) continue;
        unpack_cert8_slot(cv->cert8_B_pack, u, dim, qu);
        const float *vu = cv->vecs + (size_t)u * dim;
        float su = cv->cert8_scale[u], inv_su = 1.0f / su;
        float eu = cv->cert8_eps[u], nhu = cv->cert8_norm_hat[u];

        for (int v = 0; v < N; v++) {
            if (v == u || !cv->alive[v]) continue;
            const float *vv = cv->vecs + (size_t)v * dim;

            /* Exact IEEE-754 FP64 inner product */
            double dot64 = 0.0;
            for (int d = 0; d < dim; d++) dot64 += (double)vu[d] * (double)vv[d];
            float dot32 = canon_dot(vu, vv, dim);
            double diff32_64 = fabs((double)dot32 - dot64);
            if (diff32_64 > r.max_abs_fp32_minus_fp64) r.max_abs_fp32_minus_fp64 = diff32_64;

            /* Exact Path-A int8 dot product + conservative outward-rounded UB */
            int32_t idot = neon_dot_s8(qu, qv_all + (size_t)v * dim, dim);
            float ub = su * cv->cert8_scale[v] * (float)idot
                     + nhu * cv->cert8_eps[v]
                     + eu * cv->cert8_norm_raw[v] + 5e-5f;

            double m64 = (double)ub - dot64;
            double m32 = (double)ub - (double)dot32;
            sum_margin += m64;
            if (m64 < r.min_margin_ub_minus_fp64) r.min_margin_ub_minus_fp64 = m64;
            if (m32 < r.min_margin_ub_minus_fp32) r.min_margin_ub_minus_fp32 = m32;
            if ((double)ub < dot64) r.false_prunes_ub_vs_fp64++;
            if (ub < dot32) r.false_prunes_ub_vs_fp32++;

            /* Also check SME2 integer tile threshold itau at tau = (float)dot64 */
            int bt = v >> 5;
            float tau_test = (float)dot64;
            float q_f = ((tau_test - 6e-5f) - nhu * cv->tile_max_ep[bt] - eu * cv->tile_max_vn[bt])
                      * (inv_su * cv->tile_inv_scale[bt]);
            if (q_f < -2.0e9f) q_f = -2.0e9f;
            if (q_f >  2.0e9f) q_f =  2.0e9f;
            int32_t itau = (int32_t)q_f - 2;
            if (idot < itau) r.false_prunes_itau_vs_fp64++;

            r.total_pairs_checked++;
        }
    }
    r.mean_ub_minus_fp64 = (r.total_pairs_checked > 0) ? (sum_margin / (double)r.total_pairs_checked) : 0.0;
    free(qu);
    free(qv_all);
    *out = r;
}

/* =========================================================================
 * Set-Determined SHI Merkleized Canonical-Adjacency Deletion-Audit CID
 * (Canonical History-Independent Merkle Treap: key = ext_id, prio = (pi, ext_id))
 *
 * Canonical little-endian wire & hash contract:
 *   - All integers serialized in explicit little-endian (u32, u64) and IEEE-754 binary32 LE.
 *   - Dynamic path depth & dynamic neighbor degree (no fixed 128-depth or 256-degree caps).
 *   - Strictly separated Prover (outputs opaque uint8_t[] bytes) and Standalone Pure-C
 *     Verifier (consumes ONLY (proof_bytes, proof_len, trusted_root_cid[32], queried_ext_id)
 *     with ZERO access to live graph or treap memory!).
 *   - Exact instrumentation returning both changed_leaves and total_treap_nodes_rehashed.
 * ========================================================================= */
static inline void put_le32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);         p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu); p[3] = (uint8_t)((v >> 24) & 0xFFu);
}
static inline void put_le64(uint8_t *p, uint64_t v) {
    for (int i = 0; i < 8; i++) p[i] = (uint8_t)((v >> (8 * i)) & 0xFFu);
}
static inline uint32_t get_le32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static inline uint64_t get_le64(const uint8_t *p) {
    uint64_t v = 0;
    for (int i = 0; i < 8; i++) v |= ((uint64_t)p[i] << (8 * i));
    return v;
}
static inline uint32_t float_to_u32(float f) {
    uint32_t u = 0; memcpy(&u, &f, sizeof(uint32_t)); return u;
}
static inline void sha256_update_le32(Sha256Ctx *ctx, uint32_t v) {
    uint8_t b[4]; put_le32(b, v); sha256_update(ctx, b, 4);
}
static inline void sha256_update_le64(Sha256Ctx *ctx, uint64_t v) {
    uint8_t b[8]; put_le64(b, v); sha256_update(ctx, b, 8);
}

typedef struct MerkleNode {
    uint64_t ext_id;
    uint64_t pi;
    int slot;
    struct MerkleNode *left, *right;
    uint8_t vec_hash[32];     /* SHA-256(0x03 || raw_fp32_vec_le) */
    uint8_t payload_hash[32]; /* SHA-256(0x04 || pi_le || vec_hash || deg_le || adj_ext_ids_le) */
    uint8_t leaf_hash[32];    /* SHA-256(0x00 || ext_id_le || payload_hash) */
    uint8_t node_hash[32];    /* SHA-256(0x01 || leaf_hash || left_hash || right_hash) */
} MerkleNode;

typedef struct {
    MerkleNode *root;
    MerkleNode **slot_to_node;
    int N_cap;
    int N_alive;
    uint8_t root_cid[32];
} MerkleAdjacencyCID;

static const uint8_t ZERO_HASH32[32] = {0};

static inline void merkle_compute_vec_hash(const float *vec, int dim, uint8_t out[32]) {
    Sha256Ctx ctx; sha256_init(&ctx);
    uint8_t dom = 0x03;
    sha256_update(&ctx, &dom, 1);
    for (int j = 0; j < dim; j++) sha256_update_le32(&ctx, float_to_u32(vec[j]));
    sha256_final(&ctx, out);
}

static inline void merkle_compute_leaf(const CanonVamanaCert4 *cv, MerkleNode *n) {
    int s = n->slot;
    uint32_t d = (uint32_t)cv->deg[s];
    const int *arow = cv->adj + (size_t)s * cv->R_tot;

    Sha256Ctx ctx; sha256_init(&ctx);
    uint8_t dom4 = 0x04;
    sha256_update(&ctx, &dom4, 1);
    sha256_update_le64(&ctx, n->pi);
    sha256_update(&ctx, n->vec_hash, 32);
    sha256_update_le32(&ctx, d);
    for (uint32_t k = 0; k < d; k++) sha256_update_le64(&ctx, cv->ext_ids[arow[k]]);
    sha256_final(&ctx, n->payload_hash);

    sha256_init(&ctx);
    uint8_t dom0 = 0x00;
    sha256_update(&ctx, &dom0, 1);
    sha256_update_le64(&ctx, n->ext_id);
    sha256_update(&ctx, n->payload_hash, 32);
    sha256_final(&ctx, n->leaf_hash);
}

static inline void merkle_rehash_node(MerkleNode *n, int64_t *rehash_cnt) {
    if (!n) return;
    Sha256Ctx ctx; sha256_init(&ctx);
    uint8_t dom1 = 0x01;
    sha256_update(&ctx, &dom1, 1);
    sha256_update(&ctx, n->leaf_hash, 32);
    sha256_update(&ctx, n->left ? n->left->node_hash : ZERO_HASH32, 32);
    sha256_update(&ctx, n->right ? n->right->node_hash : ZERO_HASH32, 32);
    sha256_final(&ctx, n->node_hash);
    if (rehash_cnt) (*rehash_cnt)++;
}

static inline int treap_prio_less(const MerkleNode *a, const MerkleNode *b) {
    if (a->pi != b->pi) return a->pi < b->pi;
    return a->ext_id < b->ext_id;
}

static MerkleNode *treap_rotate_right(MerkleNode *y, int64_t *rc) {
    MerkleNode *x = y->left;
    y->left = x->right;
    x->right = y;
    merkle_rehash_node(y, rc);
    merkle_rehash_node(x, rc);
    return x;
}

static MerkleNode *treap_rotate_left(MerkleNode *x, int64_t *rc) {
    MerkleNode *y = x->right;
    x->right = y->left;
    y->left = x;
    merkle_rehash_node(x, rc);
    merkle_rehash_node(y, rc);
    return y;
}

static MerkleNode *treap_insert(MerkleNode *root, MerkleNode *node) {
    if (!root) { merkle_rehash_node(node, NULL); return node; }
    if (node->ext_id < root->ext_id) {
        root->left = treap_insert(root->left, node);
        if (treap_prio_less(root->left, root)) root = treap_rotate_right(root, NULL);
        else merkle_rehash_node(root, NULL);
    } else {
        root->right = treap_insert(root->right, node);
        if (treap_prio_less(root->right, root)) root = treap_rotate_left(root, NULL);
        else merkle_rehash_node(root, NULL);
    }
    return root;
}

static MerkleNode *treap_merge(MerkleNode *L, MerkleNode *R, int64_t *rc) {
    if (!L) return R;
    if (!R) return L;
    if (treap_prio_less(L, R)) {
        L->right = treap_merge(L->right, R, rc);
        merkle_rehash_node(L, rc);
        return L;
    } else {
        R->left = treap_merge(L, R->left, rc);
        merkle_rehash_node(R, rc);
        return R;
    }
}

static MerkleNode *treap_delete(MerkleNode *root, uint64_t ext_id, MerkleNode **removed_out, int64_t *rc) {
    if (!root) return NULL;
    if (ext_id < root->ext_id) {
        root->left = treap_delete(root->left, ext_id, removed_out, rc);
        merkle_rehash_node(root, rc);
        return root;
    } else if (ext_id > root->ext_id) {
        root->right = treap_delete(root->right, ext_id, removed_out, rc);
        merkle_rehash_node(root, rc);
        return root;
    } else {
        *removed_out = root;
        return treap_merge(root->left, root->right, rc);
    }
}

static void treap_update_leaf_path(MerkleNode *root, uint64_t ext_id, const CanonVamanaCert4 *cv, int64_t *rc) {
    if (!root) return;
    if (ext_id < root->ext_id) {
        treap_update_leaf_path(root->left, ext_id, cv, rc);
        merkle_rehash_node(root, rc);
    } else if (ext_id > root->ext_id) {
        treap_update_leaf_path(root->right, ext_id, cv, rc);
        merkle_rehash_node(root, rc);
    } else {
        merkle_compute_leaf(cv, root);
        merkle_rehash_node(root, rc);
    }
}

static void merkle_compute_root_cid(MerkleAdjacencyCID *mc, const CanonVamanaCert4 *cv) {
    Sha256Ctx ctx; sha256_init(&ctx);
    uint8_t dom2 = 0x02;
    sha256_update(&ctx, &dom2, 1);
    sha256_update_le32(&ctx, (uint32_t)cv->N_alive);
    sha256_update_le32(&ctx, (uint32_t)cv->dim);
    sha256_update_le32(&ctx, (uint32_t)cv->R);
    sha256_update_le32(&ctx, (uint32_t)cv->L);
    sha256_update_le32(&ctx, (uint32_t)cv->skip_r);
    sha256_update_le32(&ctx, (uint32_t)cv->entry_count);
    sha256_update_le32(&ctx, float_to_u32(cv->alpha));
    for (int i = 0; i < cv->entry_count; i++) sha256_update_le64(&ctx, cv->ext_ids[cv->entries[i]]);
    sha256_update(&ctx, mc->root ? mc->root->node_hash : ZERO_HASH32, 32);
    sha256_final(&ctx, mc->root_cid);
}

static void merkle_free_nodes(MerkleNode *n) {
    if (!n) return;
    merkle_free_nodes(n->left);
    merkle_free_nodes(n->right);
    free(n);
}

MerkleAdjacencyCID *merkle_cid_build_from_cert4(const CanonVamanaCert4 *cv) {
    MerkleAdjacencyCID *mc = (MerkleAdjacencyCID *)calloc(1, sizeof(MerkleAdjacencyCID));
    mc->N_cap = cv->N_cap;
    mc->N_alive = cv->N_alive;
    mc->slot_to_node = (MerkleNode **)calloc((size_t)cv->N_cap, sizeof(MerkleNode *));
    for (int s = 0; s < cv->N_cap; s++) {
        if (!cv->alive[s]) continue;
        MerkleNode *n = (MerkleNode *)calloc(1, sizeof(MerkleNode));
        n->ext_id = cv->ext_ids[s];
        n->pi = cv->pis[s];
        n->slot = s;
        merkle_compute_vec_hash(cv->vecs + (size_t)s * cv->dim, cv->dim, n->vec_hash);
        merkle_compute_leaf(cv, n);
        mc->slot_to_node[s] = n;
        mc->root = treap_insert(mc->root, n);
    }
    merkle_compute_root_cid(mc, cv);
    return mc;
}

void merkle_cid_free(MerkleAdjacencyCID *mc) {
    if (!mc) return;
    merkle_free_nodes(mc->root);
    free(mc->slot_to_node);
    free(mc);
}

void merkle_cid_root_hex(const MerkleAdjacencyCID *mc, char hex_out[65]) {
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 32; i++) {
        hex_out[i*2] = HEX[mc->root_cid[i] >> 4];
        hex_out[i*2+1] = HEX[mc->root_cid[i] & 0xF];
    }
    hex_out[64] = '\0';
}

void merkle_cid_root_bytes(const MerkleAdjacencyCID *mc, uint8_t out_32[32]) {
    memcpy(out_32, mc->root_cid, 32);
}

/* Incremental Merkle CID update after one Cert8-Vamana deletion.
 * Returns elapsed microseconds; writes exact count of internal/leaf treap node rehashes to *nodes_rehashed_out. */
double merkle_cid_apply_delete_ex(
    MerkleAdjacencyCID *mc,
    const CanonVamanaCert4 *cv,
    uint64_t deleted_ext_id,
    const int *changed_slots,
    int n_changed,
    int64_t *nodes_rehashed_out
) {
    double t0 = now_ms();
    int64_t rehash_cnt = 0;
    MerkleNode *removed = NULL;
    mc->root = treap_delete(mc->root, deleted_ext_id, &removed, &rehash_cnt);
    if (removed) {
        if (removed->slot >= 0 && removed->slot < mc->N_cap) mc->slot_to_node[removed->slot] = NULL;
        free(removed);
        mc->N_alive--;
    }
    for (int i = 0; i < n_changed; i++) {
        int s = changed_slots[i];
        if (s >= 0 && s < cv->N_cap && cv->alive[s]) {
            treap_update_leaf_path(mc->root, cv->ext_ids[s], cv, &rehash_cnt);
        }
    }
    merkle_compute_root_cid(mc, cv);
    double t1 = now_ms();
    if (nodes_rehashed_out) *nodes_rehashed_out = rehash_cnt;
    return (t1 - t0) * 1000.0; /* microseconds */
}

double merkle_cid_apply_delete(
    MerkleAdjacencyCID *mc,
    const CanonVamanaCert4 *cv,
    uint64_t deleted_ext_id,
    const int *changed_slots,
    int n_changed
) {
    return merkle_cid_apply_delete_ex(mc, cv, deleted_ext_id, changed_slots, n_changed, NULL);
}

/* =========================================================================
 * Canonical Little-Endian Serialized Proof Wire Format:
 *   Header (shared by both proof types):
 *     [0]      uint8  proof_type (0x11 = inclusion, 0x12 = non-membership)
 *     [1..4]   u32 LE N_alive
 *     [5..8]   u32 LE dim
 *     [9..12]  u32 LE R
 *     [13..16] u32 LE L
 *     [17..20] u32 LE skip_r
 *     [21..24] u32 LE entry_count
 *     [25..28] u32 LE alpha_bits (IEEE-754 binary32)
 *     [29..29+8*entry_count-1] u64 LE entry_ext_ids[entry_count]
 *     [+4]     u32 LE path_depth
 *   For proof_type == 0x11 (Inclusion):
 *     u64 LE target_ext_id, u64 LE target_pi, 32B target_vec_hash,
 *     u32 LE deg, u64 LE adj_ext_ids[deg], 32B target_left_hash, 32B target_right_hash,
 *     followed by path_depth entries (root -> parent of target):
 *       1B dir (0=left, 1=right) || 8B anc_ext_id LE || 32B anc_payload_hash || 32B sib_hash
 *   For proof_type == 0x12 (Non-Membership):
 *     u64 LE absent_ext_id,
 *     followed by path_depth entries (root -> terminal node whose dir child is NULL):
 *       1B dir (0=left, 1=right) || 8B anc_ext_id LE || 32B anc_payload_hash || 32B sib_hash
 * ========================================================================= */
typedef struct {
    uint8_t dir;
    uint64_t ext_id;
    uint8_t payload_hash[32];
    uint8_t sib_hash[32];
} MerkleWireStep;

static int write_proof_header(
    const CanonVamanaCert4 *cv, uint8_t proof_type, uint32_t depth,
    uint8_t *buf, int buf_cap
) {
    int need = 1 + 28 + 8 * cv->entry_count + 4;
    if (need > buf_cap) return -1;
    int off = 0;
    buf[off++] = proof_type;
    put_le32(buf + off, (uint32_t)cv->N_alive);      off += 4;
    put_le32(buf + off, (uint32_t)cv->dim);          off += 4;
    put_le32(buf + off, (uint32_t)cv->R);            off += 4;
    put_le32(buf + off, (uint32_t)cv->L);            off += 4;
    put_le32(buf + off, (uint32_t)cv->skip_r);       off += 4;
    put_le32(buf + off, (uint32_t)cv->entry_count);  off += 4;
    put_le32(buf + off, float_to_u32(cv->alpha));    off += 4;
    for (int i = 0; i < cv->entry_count; i++) {
        put_le64(buf + off, cv->ext_ids[cv->entries[i]]); off += 8;
    }
    put_le32(buf + off, depth); off += 4;
    return off;
}

/* PROVER ONLY: Serializes canonical inclusion proof into opaque byte buffer buf[0..*out_len-1]. Returns 1 on success. */
int merkle_cid_prove_inclusion_bytes(
    const MerkleAdjacencyCID *mc,
    const CanonVamanaCert4 *cv,
    uint64_t target_ext_id,
    uint8_t *buf,
    int buf_cap,
    int *out_len,
    int *out_depth
) {
    int cap_steps = 64;
    MerkleWireStep *steps = (MerkleWireStep *)malloc((size_t)cap_steps * sizeof(MerkleWireStep));
    int depth = 0;
    const MerkleNode *cur = mc->root;
    while (cur && cur->ext_id != target_ext_id) {
        if (depth >= cap_steps) {
            cap_steps *= 2;
            steps = (MerkleWireStep *)realloc(steps, (size_t)cap_steps * sizeof(MerkleWireStep));
        }
        steps[depth].ext_id = cur->ext_id;
        memcpy(steps[depth].payload_hash, cur->payload_hash, 32);
        if (target_ext_id < cur->ext_id) {
            steps[depth].dir = 0;
            memcpy(steps[depth].sib_hash, cur->right ? cur->right->node_hash : ZERO_HASH32, 32);
            cur = cur->left;
        } else {
            steps[depth].dir = 1;
            memcpy(steps[depth].sib_hash, cur->left ? cur->left->node_hash : ZERO_HASH32, 32);
            cur = cur->right;
        }
        depth++;
    }
    if (!cur || cur->ext_id != target_ext_id) { free(steps); return 0; }

    int s = cur->slot;
    uint32_t deg = (uint32_t)cv->deg[s];
    const int *arow = cv->adj + (size_t)s * cv->R_tot;

    int hdr_len = write_proof_header(cv, 0x11, (uint32_t)depth, buf, buf_cap);
    if (hdr_len < 0) { free(steps); return 0; }
    int total_need = hdr_len + 8 + 8 + 32 + 4 + 8 * (int)deg + 64 + depth * 73;
    if (total_need > buf_cap) { free(steps); return 0; }

    int off = hdr_len;
    put_le64(buf + off, target_ext_id); off += 8;
    put_le64(buf + off, cur->pi);       off += 8;
    memcpy(buf + off, cur->vec_hash, 32); off += 32;
    put_le32(buf + off, deg);           off += 4;
    for (uint32_t k = 0; k < deg; k++) {
        put_le64(buf + off, cv->ext_ids[arow[k]]); off += 8;
    }
    memcpy(buf + off, cur->left  ? cur->left->node_hash  : ZERO_HASH32, 32); off += 32;
    memcpy(buf + off, cur->right ? cur->right->node_hash : ZERO_HASH32, 32); off += 32;
    for (int i = 0; i < depth; i++) {
        buf[off++] = steps[i].dir;
        put_le64(buf + off, steps[i].ext_id); off += 8;
        memcpy(buf + off, steps[i].payload_hash, 32); off += 32;
        memcpy(buf + off, steps[i].sib_hash, 32);     off += 32;
    }
    free(steps);
    if (out_len) *out_len = off;
    if (out_depth) *out_depth = depth;
    return 1;
}

/* PROVER ONLY: Serializes canonical non-membership deletion-audit proof into opaque byte buffer. Returns 1 on success. */
int merkle_cid_prove_nonmembership_bytes(
    const MerkleAdjacencyCID *mc,
    const CanonVamanaCert4 *cv,
    uint64_t absent_ext_id,
    uint8_t *buf,
    int buf_cap,
    int *out_len,
    int *out_depth
) {
    int cap_steps = 64;
    MerkleWireStep *steps = (MerkleWireStep *)malloc((size_t)cap_steps * sizeof(MerkleWireStep));
    int depth = 0;
    const MerkleNode *cur = mc->root;
    while (cur) {
        if (cur->ext_id == absent_ext_id) { free(steps); return 0; }
        if (depth >= cap_steps) {
            cap_steps *= 2;
            steps = (MerkleWireStep *)realloc(steps, (size_t)cap_steps * sizeof(MerkleWireStep));
        }
        steps[depth].ext_id = cur->ext_id;
        memcpy(steps[depth].payload_hash, cur->payload_hash, 32);
        if (absent_ext_id < cur->ext_id) {
            steps[depth].dir = 0;
            memcpy(steps[depth].sib_hash, cur->right ? cur->right->node_hash : ZERO_HASH32, 32);
            cur = cur->left;
        } else {
            steps[depth].dir = 1;
            memcpy(steps[depth].sib_hash, cur->left ? cur->left->node_hash : ZERO_HASH32, 32);
            cur = cur->right;
        }
        depth++;
    }

    int hdr_len = write_proof_header(cv, 0x12, (uint32_t)depth, buf, buf_cap);
    if (hdr_len < 0) { free(steps); return 0; }
    int total_need = hdr_len + 8 + depth * 73;
    if (total_need > buf_cap) { free(steps); return 0; }

    int off = hdr_len;
    put_le64(buf + off, absent_ext_id); off += 8;
    for (int i = 0; i < depth; i++) {
        buf[off++] = steps[i].dir;
        put_le64(buf + off, steps[i].ext_id); off += 8;
        memcpy(buf + off, steps[i].payload_hash, 32); off += 32;
        memcpy(buf + off, steps[i].sib_hash, 32);     off += 32;
    }
    free(steps);
    if (out_len) *out_len = off;
    if (out_depth) *out_depth = depth;
    return 1;
}

/* =========================================================================
 * STANDALONE PURE-C VERIFIERS (ZERO access to live graph or treap memory!)
 * Inputs: ONLY (proof_bytes, proof_len, trusted_root_cid[32], queried_ext_id).
 * Returns 1 iff valid & cryptographically bound to trusted_root_cid, else 0.
 * ========================================================================= */
static int verify_climb_and_bind_root(
    const uint8_t *hdr_bytes, uint32_t entry_count,
    const uint8_t *steps_ptr, uint32_t depth,
    uint64_t queried_ext_id,
    const uint8_t start_hash[32],
    const uint8_t trusted_root_cid[32]
) {
    Sha256Ctx ctx;
    uint8_t dom0 = 0x00, dom1 = 0x01, dom2 = 0x02;
    uint8_t nh[32];
    memcpy(nh, start_hash, 32);

    for (int64_t i = (int64_t)depth - 1; i >= 0; i--) {
        const uint8_t *sp = steps_ptr + (size_t)i * 73;
        uint8_t dir = sp[0];
        if (dir != 0 && dir != 1) return 0;
        uint64_t anc_eid = get_le64(sp + 1);
        const uint8_t *anc_ph = sp + 9;
        const uint8_t *sib_h  = sp + 41;
        if (dir == 0 && !(queried_ext_id < anc_eid)) return 0;
        if (dir == 1 && !(queried_ext_id > anc_eid)) return 0;

        uint8_t anc_lh[32];
        sha256_init(&ctx);
        sha256_update(&ctx, &dom0, 1);
        sha256_update_le64(&ctx, anc_eid);
        sha256_update(&ctx, anc_ph, 32);
        sha256_final(&ctx, anc_lh);

        sha256_init(&ctx);
        sha256_update(&ctx, &dom1, 1);
        sha256_update(&ctx, anc_lh, 32);
        if (dir == 0) { sha256_update(&ctx, nh, 32);    sha256_update(&ctx, sib_h, 32); }
        else          { sha256_update(&ctx, sib_h, 32); sha256_update(&ctx, nh, 32); }
        sha256_final(&ctx, nh);
    }

    uint8_t cid_check[32];
    sha256_init(&ctx);
    sha256_update(&ctx, &dom2, 1);
    /* hdr_bytes[0..28+8*entry_count-1] is already exact canonical LE (N_alive..alpha_bits || entry_ext_ids) */
    sha256_update(&ctx, hdr_bytes, (size_t)(28 + 8 * entry_count));
    sha256_update(&ctx, nh, 32);
    sha256_final(&ctx, cid_check);

    return (memcmp(cid_check, trusted_root_cid, 32) == 0) ? 1 : 0;
}

int merkle_cid_verify_inclusion_bytes(
    const uint8_t *proof,
    int proof_len,
    const uint8_t trusted_root_cid[32],
    uint64_t queried_ext_id
) {
    if (!proof || !trusted_root_cid || proof_len < 33) return 0;
    if (proof[0] != 0x11) return 0;
    uint32_t entry_count = get_le32(proof + 21);
    if (entry_count > 65536u) return 0;
    int64_t hdr_end = 1 + 28 + 8 * (int64_t)entry_count;
    if (proof_len < hdr_end + 4) return 0;
    uint32_t depth = get_le32(proof + hdr_end);
    if (depth > 1000000u) return 0;

    int64_t off = hdr_end + 4;
    if (proof_len < off + 8 + 8 + 32 + 4) return 0;
    uint64_t target_eid = get_le64(proof + off); off += 8;
    if (target_eid != queried_ext_id) return 0;
    uint64_t target_pi = get_le64(proof + off);  off += 8;
    const uint8_t *vec_h = proof + off;          off += 32;
    uint32_t deg = get_le32(proof + off);        off += 4;
    if (deg > 65536u) return 0;

    int64_t expected_len = off + 8 * (int64_t)deg + 64 + 73 * (int64_t)depth;
    if (proof_len != expected_len) return 0; /* strictly reject truncated or trailing bytes! */

    const uint8_t *adj_bytes = proof + off; off += 8 * (int64_t)deg;
    const uint8_t *left_h    = proof + off; off += 32;
    const uint8_t *right_h   = proof + off; off += 32;
    const uint8_t *steps_ptr = proof + off;

    Sha256Ctx ctx;
    uint8_t dom4 = 0x04, dom0 = 0x00, dom1 = 0x01;
    uint8_t ph[32], lh[32], nh[32];
    sha256_init(&ctx);
    sha256_update(&ctx, &dom4, 1);
    sha256_update_le64(&ctx, target_pi);
    sha256_update(&ctx, vec_h, 32);
    sha256_update_le32(&ctx, deg);
    if (deg > 0) sha256_update(&ctx, adj_bytes, (size_t)deg * 8);
    sha256_final(&ctx, ph);

    sha256_init(&ctx);
    sha256_update(&ctx, &dom0, 1);
    sha256_update_le64(&ctx, target_eid);
    sha256_update(&ctx, ph, 32);
    sha256_final(&ctx, lh);

    sha256_init(&ctx);
    sha256_update(&ctx, &dom1, 1);
    sha256_update(&ctx, lh, 32);
    sha256_update(&ctx, left_h, 32);
    sha256_update(&ctx, right_h, 32);
    sha256_final(&ctx, nh);

    return verify_climb_and_bind_root(proof + 1, entry_count, steps_ptr, depth, queried_ext_id, nh, trusted_root_cid);
}

int merkle_cid_verify_nonmembership_bytes(
    const uint8_t *proof,
    int proof_len,
    const uint8_t trusted_root_cid[32],
    uint64_t queried_ext_id
) {
    if (!proof || !trusted_root_cid || proof_len < 33) return 0;
    if (proof[0] != 0x12) return 0;
    uint32_t entry_count = get_le32(proof + 21);
    if (entry_count > 65536u) return 0;
    int64_t hdr_end = 1 + 28 + 8 * (int64_t)entry_count;
    if (proof_len < hdr_end + 4) return 0;
    uint32_t depth = get_le32(proof + hdr_end);
    if (depth > 1000000u) return 0;

    int64_t off = hdr_end + 4;
    int64_t expected_len = off + 8 + 73 * (int64_t)depth;
    if (proof_len != expected_len) return 0; /* strictly reject truncated or trailing bytes! */

    uint64_t absent_eid = get_le64(proof + off); off += 8;
    if (absent_eid != queried_ext_id) return 0;
    const uint8_t *steps_ptr = proof + off;

    return verify_climb_and_bind_root(proof + 1, entry_count, steps_ptr, depth, queried_ext_id, ZERO_HASH32, trusted_root_cid);
}
