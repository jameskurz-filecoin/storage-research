/*
 * Bet #1 Scale-Out Engine: x86-64 AVX-512 VNNI Canonical Vamana + SHI Merkle Treap CID
 * (Portable Linux x86-64 port of canon_vamana_cert4.c for 20K -> 1,000,000 vector scale-out)
 *
 * Compiler flags: gcc -O3 -march=native -fno-fast-math -Wall -Wextra -shared -fPIC
 *   - Deterministic IEEE-754 -fno-fast-math canon_dot / canon_sqdist
 *   - Per-vector SHI Cert8 exact lower-bound pruning via AVX-512 VNNI (_mm512_dpbusd_epi32)
 *   - Supports exact Cert8-pruned build (with optional tight neighbor hints; 0% false negatives,
 *     bit-identical to brute-force exact top-L!) and exact zero-slack delete repair
 *   - Dynamic buffers (zero fixed 256/2048 caps) + explicit build parameter validation
 *   - Explicit physical zero-wipe of deleted vector & auxiliary slots + verification helper
 *   - Canonical little-endian SHI Merkle Treap CID + strictly separated Prover & Standalone
 *     Pure-C Serialized-Bytes Verifiers (ZERO access to live graph/treap memory)
 */

#include <immintrin.h>
#include <limits.h>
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
 * FIPS 180-4 SHA-256 + Canonical Little-Endian Helpers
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

static void sha256_transform(Sha256Ctx *ctx, const uint8_t *block) {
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

static inline void put_le32(uint8_t *p, uint32_t v) {
    p[0]=(uint8_t)(v&0xFFu); p[1]=(uint8_t)((v>>8)&0xFFu); p[2]=(uint8_t)((v>>16)&0xFFu); p[3]=(uint8_t)((v>>24)&0xFFu);
}
static inline void put_le64(uint8_t *p, uint64_t v) {
    for (int i = 0; i < 8; i++) p[i] = (uint8_t)((v >> (8 * i)) & 0xFFu);
}
static inline uint32_t get_le32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static inline uint64_t get_le64(const uint8_t *p) {
    uint64_t v = 0; for (int i = 0; i < 8; i++) v |= ((uint64_t)p[i] << (8 * i)); return v;
}
static inline uint32_t float_to_u32(float f) { uint32_t u = 0; memcpy(&u, &f, 4); return u; }
static inline void sha256_update_le32(Sha256Ctx *ctx, uint32_t v) { uint8_t b[4]; put_le32(b, v); sha256_update(ctx, b, 4); }
static inline void sha256_update_le64(Sha256Ctx *ctx, uint64_t v) { uint8_t b[8]; put_le64(b, v); sha256_update(ctx, b, 8); }

/* =========================================================================
 * Canonical Deterministic AVX-512 Dot Product & Squared L2 Distance
 * ========================================================================= */
static inline float canon_dot(const float *a, const float *b, int d) {
    __m512 s0 = _mm512_setzero_ps();
    __m512 s1 = _mm512_setzero_ps();
    int i = 0;
    for (; i + 32 <= d; i += 32) {
        s0 = _mm512_fmadd_ps(_mm512_loadu_ps(a + i),      _mm512_loadu_ps(b + i),      s0);
        s1 = _mm512_fmadd_ps(_mm512_loadu_ps(a + i + 16), _mm512_loadu_ps(b + i + 16), s1);
    }
    for (; i + 16 <= d; i += 16) {
        s0 = _mm512_fmadd_ps(_mm512_loadu_ps(a + i), _mm512_loadu_ps(b + i), s0);
    }
    s0 = _mm512_add_ps(s0, s1);
    float sum = _mm512_reduce_add_ps(s0);
    for (; i < d; i++) sum += a[i] * b[i];
    return sum;
}

static inline float canon_sqdist(const float *a, const float *b, int d) {
    float d2 = 2.0f - 2.0f * canon_dot(a, b, d);
    return (d2 > 0.0f) ? d2 : 0.0f;
}

/* Exact AVX-512 VNNI int8 dot product: u_u8[j] = (uint8_t)((int)q_u[j] + 128), qv_s8 = q_v */
static inline int32_t vnni_dot_u8_s8(const uint8_t *u_u8, const int8_t *qv_s8, int d, int32_t qv_sum) {
    __m512i acc0 = _mm512_setzero_si512();
    __m512i acc1 = _mm512_setzero_si512();
    int i = 0;
    for (; i + 128 <= d; i += 128) {
        acc0 = _mm512_dpbusd_epi32(acc0, _mm512_loadu_si512((const __m512i *)(u_u8 + i)),      _mm512_loadu_si512((const __m512i *)(qv_s8 + i)));
        acc1 = _mm512_dpbusd_epi32(acc1, _mm512_loadu_si512((const __m512i *)(u_u8 + i + 64)), _mm512_loadu_si512((const __m512i *)(qv_s8 + i + 64)));
    }
    for (; i + 64 <= d; i += 64) {
        acc0 = _mm512_dpbusd_epi32(acc0, _mm512_loadu_si512((const __m512i *)(u_u8 + i)), _mm512_loadu_si512((const __m512i *)(qv_s8 + i)));
    }
    int32_t res = _mm512_reduce_add_epi32(_mm512_add_epi32(acc0, acc1));
    for (; i < d; i++) res += (int32_t)u_u8[i] * (int32_t)qv_s8[i];
    return res - (qv_sum << 7);
}

/* =========================================================================
 * Exact FP64 Orthogonal SRHT + Outward-Rounded Cert8 Quantization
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
    const double *r, int K, float sc_f, int8_t *q_out, int32_t *q_sum_out,
    float *eps_out, float *norm_hat_out, float *norm_raw_out
) {
    double sc_exact = (double)sc_f, inv_sc = 1.0 / sc_exact;
    double res_sq = 0.0, hat_sq = 0.0, raw_sq = 0.0;
    int32_t qsum = 0;
    for (int j = 0; j < K; j++) {
        double v = r[j]; raw_sq += v * v;
        long qi = llround(v * inv_sc);
        if (qi > 127) qi = 127;
        if (qi < -127) qi = -127;
        q_out[j] = (int8_t)qi;
        qsum += (int32_t)qi;
        double vh = (double)qi * sc_exact, diff = v - vh;
        res_sq += diff * diff; hat_sq += vh * vh;
    }
    *q_sum_out    = qsum;
    *eps_out      = (float)(sqrt(res_sq) * (1.0 + 1e-5) + 1e-7);
    *norm_hat_out = (float)(sqrt(hat_sq) * (1.0 + 1e-5));
    *norm_raw_out = (float)(sqrt(raw_sq) * (1.0 + 1e-5));
}

/* =========================================================================
 * Core Data Structures
 * ========================================================================= */
typedef struct { int slot; float dist; uint64_t pi; uint64_t ext_id; } Cand;
typedef struct { int slot; uint64_t pi; uint64_t ext_id; } PiEntry;
typedef struct { int *data; int len; int cap; } IntVec;

static inline int cand_less(const Cand *a, const Cand *b) {
    if (a->dist != b->dist) return a->dist < b->dist;
    if (a->pi != b->pi)     return a->pi < b->pi;
    return a->ext_id < b->ext_id;
}

static int cmp_cand_qsort(const void *pa, const void *pb) {
    const Cand *a = (const Cand *)pa, *b = (const Cand *)pb;
    if (a->dist != b->dist) return (a->dist < b->dist) ? -1 : 1;
    if (a->pi != b->pi)     return (a->pi < b->pi) ? -1 : 1;
    if (a->ext_id != b->ext_id) return (a->ext_id < b->ext_id) ? -1 : 1;
    return 0;
}

static int cmp_pi_entry(const void *pa, const void *pb) {
    const PiEntry *a = (const PiEntry *)pa, *b = (const PiEntry *)pb;
    if (a->pi != b->pi) return (a->pi < b->pi) ? -1 : 1;
    if (a->ext_id != b->ext_id) return (a->ext_id < b->ext_id) ? -1 : 1;
    return 0;
}

static inline void ivec_push(IntVec *v, int x) {
    if (v->len == v->cap) {
        int nc = (v->cap == 0) ? 16 : v->cap * 2;
        v->data = (int *)realloc(v->data, (size_t)nc * sizeof(int));
        v->cap = nc;
    }
    v->data[v->len++] = x;
}

static inline void ivec_remove_swap(IntVec *v, int x) {
    for (int i = 0; i < v->len; i++) {
        if (v->data[i] == x) { v->data[i] = v->data[v->len - 1]; v->len--; return; }
    }
}

/* Max-heap of top-L closest candidates (root = worst candidate in heap) */
static inline void cand_heap_sift_down(Cand *h, int n, int i) {
    while (1) {
        int l = 2 * i + 1, r = l + 1, big = i;
        if (l < n && cand_less(&h[big], &h[l])) big = l;
        if (r < n && cand_less(&h[big], &h[r])) big = r;
        if (big == i) break;
        Cand tmp = h[i]; h[i] = h[big]; h[big] = tmp;
        i = big;
    }
}

static inline void cand_heap_push_bounded(Cand *h, int *len, int cap, Cand c) {
    if (*len < cap) {
        int i = (*len)++;
        h[i] = c;
        while (i > 0) {
            int p = (i - 1) >> 1;
            if (cand_less(&h[p], &h[i])) { Cand tmp = h[p]; h[p] = h[i]; h[i] = tmp; i = p; }
            else break;
        }
    } else if (cand_less(&c, &h[0])) {
        h[0] = c;
        cand_heap_sift_down(h, cap, 0);
    }
}

typedef struct {
    int N_cap, N_alive, dim;
    int R, skip_r, R_tot;
    int L, slack, L_buf;
    float alpha;
    uint64_t key0, key1;
    int entry_mode, entry_count;
    int entries[32];
    int n_threads;

    float *vecs;
    uint64_t *ext_ids;
    uint64_t *pis;
    uint8_t *alive;
    int64_t *centroid_fp;

    int *topL_slots;
    float *topL_dists;
    int *topL_len;
    IntVec *rev_pool;

    int *adj;
    int *deg;

    PiEntry *pi_order;
    int *slot_to_pirank;

    /* Per-vector SHI Cert8 storage (100% deterministic function of (v_i, K)) */
    int cert8_block_H;
    int8_t *srht_s1, *srht_s2;
    float cert8_S_fixed, cert8_S2_fixed, cert8_inv_S2;
    int8_t *cert8_q_s8;     /* [N_pad32 * dim] row-major 64B-aligned */
    int32_t *cert8_q_sum;   /* [N_pad32] */
    float *cert8_eps;       /* [N_pad32] */
    float *cert8_norm_hat;  /* [N_pad32] */
    float *cert8_norm_raw;  /* [N_pad32] */
    int n_tiles32, N_pad32;
    float *tile_max_ep;     /* [n_tiles32] */
    float *tile_max_vn;     /* [n_tiles32] */
} CanonVamanaX86;

typedef struct {
    int64_t nodes_in_topL_affected;
    int64_t nodes_with_graph_edge_to_x;
    int64_t nodes_adj_changed;
    int64_t edges_touched;
    int64_t scans_performed;
    int64_t total_pairs_considered;
    int64_t stage1_survivors;
    int64_t exact_fp32_evals;
    double wall_ms;
    double scan_ms;
    double prune_ms;
} DeleteStatsX86;

/* =========================================================================
 * Canonical RobustPrune (Dynamic buffers, zero fixed 256/2048 caps!)
 * ========================================================================= */
static void canonical_robust_prune_slot(CanonVamanaX86 *cv, int p) {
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

static inline void canonical_incremental_prune_no_edge(CanonVamanaX86 *cv, int p) {
    int dp = cv->deg[p];
    if (dp >= cv->R || cv->topL_len[p] < cv->L) return;
    int y = cv->topL_slots[(size_t)p * cv->L_buf + (cv->L - 1)];
    float dy = cv->topL_dists[(size_t)p * cv->L_buf + (cv->L - 1)];
    int *adj_row = cv->adj + (size_t)p * cv->R_tot;
    const float *vy = cv->vecs + (size_t)y * cv->dim;
    float alpha2 = cv->alpha * cv->alpha;
    for (int k = 0; k < dp; k++) {
        if (adj_row[k] == y) return;
        if (alpha2 * canon_sqdist(cv->vecs + (size_t)adj_row[k] * cv->dim, vy, cv->dim) <= dy) return;
    }
    PiEntry ny = { y, cv->pis[y], cv->ext_ids[y] };
    int pos = dp;
    while (pos > 0) {
        int s = adj_row[pos - 1];
        PiEntry ps = { s, cv->pis[s], cv->ext_ids[s] };
        if (cmp_pi_entry(&ny, &ps) < 0) { adj_row[pos] = s; pos--; } else break;
    }
    adj_row[pos] = y;
    cv->deg[p] = dp + 1;
}

static void update_canonical_pi_order(CanonVamanaX86 *cv) {
    int cnt = 0;
    for (int i = 0; i < cv->N_cap; i++) {
        if (cv->alive[i]) cv->pi_order[cnt++] = (PiEntry){ i, cv->pis[i], cv->ext_ids[i] };
        else cv->slot_to_pirank[i] = -1;
    }
    qsort(cv->pi_order, (size_t)cnt, sizeof(PiEntry), cmp_pi_entry);
    for (int i = 0; i < cnt; i++) cv->slot_to_pirank[cv->pi_order[i].slot] = i;
}

static void update_canonical_entries(CanonVamanaX86 *cv) {
    if (cv->N_alive <= 0) { cv->entry_count = 0; return; }
    if (cv->entry_mode == 1) {
        int ec = cv->entry_count; if (ec > cv->N_alive) ec = cv->N_alive;
        for (int i = 0; i < ec; i++) cv->entries[i] = cv->pi_order[i].slot;
        cv->entry_count = ec;
        return;
    }
    float *mu = (float *)malloc((size_t)cv->dim * sizeof(float));
    double norm2 = 0.0, inv_scale = 1.0 / (1073741824.0 * (double)cv->N_alive);
    for (int k = 0; k < cv->dim; k++) { double v = (double)cv->centroid_fp[k] * inv_scale; norm2 += v * v; }
    double inv_n = (norm2 > 1e-24) ? (1.0 / sqrt(norm2)) : 1.0;
    for (int k = 0; k < cv->dim; k++) mu[k] = (float)((double)cv->centroid_fp[k] * inv_scale * inv_n);
    Cand best = { -1, 1e30f, UINT64_MAX, UINT64_MAX };
    for (int i = 0; i < cv->N_cap; i++) {
        if (!cv->alive[i]) continue;
        Cand c = { i, canon_sqdist(cv->vecs + (size_t)i * cv->dim, mu, cv->dim), cv->pis[i], cv->ext_ids[i] };
        if (best.slot < 0 || cand_less(&c, &best)) best = c;
    }
    cv->entries[0] = best.slot; cv->entry_count = 1;
    free(mu);
}

/* =========================================================================
 * Parallel Workers for Build & Delete
 * ========================================================================= */
typedef struct { CanonVamanaX86 *cv; atomic_int *next_tile; } Cert8BuildArg;
static void *cert8_build_worker(void *arg) {
    Cert8BuildArg *a = (Cert8BuildArg *)arg;
    CanonVamanaX86 *cv = a->cv;
    int dim = cv->dim, N = cv->N_cap;
    float S_fixed = cv->cert8_S_fixed;
    double *r_vec = (double *)malloc((size_t)dim * sizeof(double));
    while (1) {
        int bt = atomic_fetch_add(a->next_tile, 1);
        if (bt >= cv->n_tiles32) break;
        float mep = 0.0f, mvn = 0.0f;
        for (int sub = 0; sub < 32; sub++) {
            int s = bt * 32 + sub;
            int8_t *qrow = cv->cert8_q_s8 + (size_t)s * dim;
            if (s < N) {
                srht_transform_f64(cv->vecs + (size_t)s * dim, r_vec, dim, cv->cert8_block_H, cv->srht_s1, cv->srht_s2);
                quantize_cert8_f64_with_scale(
                    r_vec, dim, S_fixed, qrow, &cv->cert8_q_sum[s],
                    &cv->cert8_eps[s], &cv->cert8_norm_hat[s], &cv->cert8_norm_raw[s]
                );
                if (cv->cert8_eps[s] > mep) mep = cv->cert8_eps[s];
                if (cv->cert8_norm_raw[s] > mvn) mvn = cv->cert8_norm_raw[s];
            } else {
                memset(qrow, 0, (size_t)dim);
                cv->cert8_q_sum[s] = 0;
                cv->cert8_eps[s] = 0.0f; cv->cert8_norm_hat[s] = 0.0f; cv->cert8_norm_raw[s] = 0.0f;
            }
        }
        cv->tile_max_ep[bt] = mep;
        cv->tile_max_vn[bt] = mvn;
    }
    free(r_vec);
    return NULL;
}

/* Exact Cert8-pruned top-L build worker (with optional tight seed hints; 0% false negatives!) */
typedef struct {
    CanonVamanaX86 *cv;
    const int *seed_nbrs;  /* [N * K_seed] or NULL */
    int K_seed;
    atomic_int *next_u;
} ExactBuildArg;

static void *exact_topL_build_worker(void *arg) {
    ExactBuildArg *a = (ExactBuildArg *)arg;
    CanonVamanaX86 *cv = a->cv;
    int N = cv->N_cap, dim = cv->dim, L_buf = cv->L_buf, n_tiles = cv->n_tiles32;
    int target_k = (N - 1 < L_buf) ? (N - 1) : L_buf;
    float S2 = cv->cert8_S2_fixed, inv_S2 = cv->cert8_inv_S2;

    if (dim == 128) {
        /* 8-query register-blocked AVX-512 VNNI fast path: loads each corpus vector once for 8 queries! */
        Cand *heaps[8];
        int hlen[8];
        float eu[8], nhu[8], tau[8];
        int32_t itau[8];
        uint32_t *seen_arr[8];
        uint32_t stamp[8] = {0,0,0,0,0,0,0,0};
        for (int b = 0; b < 8; b++) {
            heaps[b] = (Cand *)malloc((size_t)(target_k + 1) * sizeof(Cand));
            seen_arr[b] = (uint32_t *)calloc((size_t)N, sizeof(uint32_t));
        }
        uint8_t u_u8_buf[8][128] __attribute__((aligned(64)));

        while (1) {
            int u0 = atomic_fetch_add(a->next_u, 8);
            if (u0 >= N) break;
            int nb = N - u0;
            if (nb > 8) nb = 8;

            __m512i q_lo[8], q_hi[8];
            for (int b = 0; b < nb; b++) {
                int u = u0 + b;
                stamp[b]++;
                seen_arr[b][u] = stamp[b];
                const float *vu = cv->vecs + (size_t)u * 128;
                const int8_t *qu = cv->cert8_q_s8 + (size_t)u * 128;
                for (int j = 0; j < 128; j++) u_u8_buf[b][j] = (uint8_t)((int)qu[j] + 128);
                q_lo[b] = _mm512_load_si512((const __m512i *)(u_u8_buf[b]));
                q_hi[b] = _mm512_load_si512((const __m512i *)(u_u8_buf[b] + 64));
                eu[b] = cv->cert8_eps[u];
                nhu[b] = cv->cert8_norm_hat[u];
                hlen[b] = 0;

                if (a->seed_nbrs && a->K_seed > 0) {
                    const int *row = a->seed_nbrs + (size_t)u * a->K_seed;
                    for (int k = 0; k < a->K_seed; k++) {
                        int v = row[k];
                        if (v < 0 || v >= N || seen_arr[b][v] == stamp[b]) continue;
                        seen_arr[b][v] = stamp[b];
                        float d2 = canon_sqdist(vu, cv->vecs + (size_t)v * 128, 128);
                        Cand c = { v, d2, cv->pis[v], cv->ext_ids[v] };
                        cand_heap_push_bounded(heaps[b], &hlen[b], target_k, c);
                    }
                }
                for (int v = 0; v < N && hlen[b] < target_k; v++) {
                    if (seen_arr[b][v] == stamp[b]) continue;
                    seen_arr[b][v] = stamp[b];
                    float d2 = canon_sqdist(vu, cv->vecs + (size_t)v * 128, 128);
                    Cand c = { v, d2, cv->pis[v], cv->ext_ids[v] };
                    cand_heap_push_bounded(heaps[b], &hlen[b], target_k, c);
                }
                tau[b] = (hlen[b] == target_k && target_k > 0) ? (1.0f - 0.5f * heaps[b][0].dist) : -1e9f;
            }
            for (int b = nb; b < 8; b++) {
                q_lo[b] = _mm512_setzero_si512();
                q_hi[b] = _mm512_setzero_si512();
                itau[b] = INT32_MAX;
            }

            const int8_t *q_base = cv->cert8_q_s8;
            const int32_t *qsum_base = cv->cert8_q_sum;
            for (int bt = 0; bt < n_tiles; bt++) {
                float mep = cv->tile_max_ep[bt], mvn = cv->tile_max_vn[bt];
                for (int b = 0; b < nb; b++) {
                    float qf = ((tau[b] - 6e-5f) - nhu[b] * mep - eu[b] * mvn) * inv_S2;
                    if (qf < -2.0e9f) qf = -2.0e9f;
                    if (qf >  2.0e9f) qf =  2.0e9f;
                    itau[b] = (int32_t)qf - 2;
                }
                int v0 = bt * 32, v1 = v0 + 32;
                if (v1 > N) v1 = N;
                for (int v = v0; v < v1; v++) {
                    const int8_t *qv = q_base + (size_t)v * 128;
                    __m512i vlo = _mm512_loadu_si512((const __m512i *)qv);
                    __m512i vhi = _mm512_loadu_si512((const __m512i *)(qv + 64));
                    int32_t bias = qsum_base[v] << 7;
                    for (int b = 0; b < nb; b++) {
                        __m512i acc = _mm512_dpbusd_epi32(_mm512_setzero_si512(), q_lo[b], vlo);
                        acc = _mm512_dpbusd_epi32(acc, q_hi[b], vhi);
                        int32_t idot = _mm512_reduce_add_epi32(acc) - bias;
                        if (idot >= itau[b]) {
                            if (seen_arr[b][v] == stamp[b]) continue;
                            float ub = S2 * (float)idot + nhu[b] * cv->cert8_eps[v] + eu[b] * cv->cert8_norm_raw[v] + 5e-5f;
                            if (ub < tau[b]) continue;
                            seen_arr[b][v] = stamp[b];
                            int u = u0 + b;
                            float d2 = canon_sqdist(cv->vecs + (size_t)u * 128, cv->vecs + (size_t)v * 128, 128);
                            Cand c = { v, d2, cv->pis[v], cv->ext_ids[v] };
                            if (cand_less(&c, &heaps[b][0])) {
                                heaps[b][0] = c;
                                cand_heap_sift_down(heaps[b], target_k, 0);
                                tau[b] = 1.0f - 0.5f * heaps[b][0].dist;
                                float qf2 = ((tau[b] - 6e-5f) - nhu[b] * mep - eu[b] * mvn) * inv_S2;
                                if (qf2 < -2.0e9f) qf2 = -2.0e9f;
                                if (qf2 >  2.0e9f) qf2 =  2.0e9f;
                                itau[b] = (int32_t)qf2 - 2;
                            }
                        }
                    }
                }
            }

            for (int b = 0; b < nb; b++) {
                int u = u0 + b;
                qsort(heaps[b], (size_t)hlen[b], sizeof(Cand), cmp_cand_qsort);
                int *ts = cv->topL_slots + (size_t)u * L_buf;
                float *td = cv->topL_dists + (size_t)u * L_buf;
                for (int k = 0; k < hlen[b]; k++) { ts[k] = heaps[b][k].slot; td[k] = heaps[b][k].dist; }
                cv->topL_len[u] = hlen[b];
            }
        }
        for (int b = 0; b < 8; b++) { free(heaps[b]); free(seen_arr[b]); }
        return NULL;
    }

    Cand *heap = (Cand *)malloc((size_t)(target_k + 1) * sizeof(Cand));
    uint8_t *u_u8 = (uint8_t *)aligned_alloc_64((size_t)dim);
    uint32_t *seen = (uint32_t *)calloc((size_t)N, sizeof(uint32_t));
    uint32_t stamp = 0;

    while (1) {
        int u0 = atomic_fetch_add(a->next_u, 16);
        if (u0 >= N) break;
        int u1 = u0 + 16; if (u1 > N) u1 = N;

        for (int u = u0; u < u1; u++) {
            stamp++;
            seen[u] = stamp;
            const float *vu = cv->vecs + (size_t)u * dim;
            const int8_t *qu = cv->cert8_q_s8 + (size_t)u * dim;
            for (int j = 0; j < dim; j++) u_u8[j] = (uint8_t)((int)qu[j] + 128);
            float eu = cv->cert8_eps[u], nhu = cv->cert8_norm_hat[u];

            int hlen = 0;
            /* Phase A: Seed tight initial top-L threshold tau_u using exact canon_sqdist on hints */
            if (a->seed_nbrs && a->K_seed > 0) {
                const int *row = a->seed_nbrs + (size_t)u * a->K_seed;
                for (int k = 0; k < a->K_seed; k++) {
                    int v = row[k];
                    if (v < 0 || v >= N || seen[v] == stamp) continue;
                    seen[v] = stamp;
                    float d2 = canon_sqdist(vu, cv->vecs + (size_t)v * dim, dim);
                    Cand c = { v, d2, cv->pis[v], cv->ext_ids[v] };
                    cand_heap_push_bounded(heap, &hlen, target_k, c);
                }
            }
            /* Ensure heap is full before pruning starts */
            for (int v = 0; v < N && hlen < target_k; v++) {
                if (seen[v] == stamp) continue;
                seen[v] = stamp;
                float d2 = canon_sqdist(vu, cv->vecs + (size_t)v * dim, dim);
                Cand c = { v, d2, cv->pis[v], cv->ext_ids[v] };
                cand_heap_push_bounded(heap, &hlen, target_k, c);
            }

            float tau = (hlen == target_k && target_k > 0) ? (1.0f - 0.5f * heap[0].dist) : -1e9f;

            /* Phase B: 100% EXACT exhaustive AVX-512 VNNI Cert8 scan over ALL N corpus vectors! */
            for (int bt = 0; bt < n_tiles; bt++) {
                float qf = ((tau - 6e-5f) - nhu * cv->tile_max_ep[bt] - eu * cv->tile_max_vn[bt]) * inv_S2;
                if (qf < -2.0e9f) qf = -2.0e9f;
                if (qf >  2.0e9f) qf =  2.0e9f;
                int32_t itau = (int32_t)qf - 2;

                int v0 = bt * 32, v1 = v0 + 32;
                if (v1 > N) v1 = N;
                for (int v = v0; v < v1; v++) {
                    int32_t idot = vnni_dot_u8_s8(u_u8, cv->cert8_q_s8 + (size_t)v * dim, dim, cv->cert8_q_sum[v]);
                    if (idot < itau) continue;
                    if (seen[v] == stamp) continue;
                    float ub = S2 * (float)idot + nhu * cv->cert8_eps[v] + eu * cv->cert8_norm_raw[v] + 5e-5f;
                    if (ub < tau) continue;
                    seen[v] = stamp;
                    float d2 = canon_sqdist(vu, cv->vecs + (size_t)v * dim, dim);
                    Cand c = { v, d2, cv->pis[v], cv->ext_ids[v] };
                    if (cand_less(&c, &heap[0])) {
                        heap[0] = c;
                        cand_heap_sift_down(heap, target_k, 0);
                        tau = 1.0f - 0.5f * heap[0].dist;
                        float qf2 = ((tau - 6e-5f) - nhu * cv->tile_max_ep[bt] - eu * cv->tile_max_vn[bt]) * inv_S2;
                        if (qf2 < -2.0e9f) qf2 = -2.0e9f;
                        if (qf2 >  2.0e9f) qf2 =  2.0e9f;
                        itau = (int32_t)qf2 - 2;
                    }
                }
            }

            qsort(heap, (size_t)hlen, sizeof(Cand), cmp_cand_qsort);
            int *ts = cv->topL_slots + (size_t)u * L_buf;
            float *td = cv->topL_dists + (size_t)u * L_buf;
            for (int k = 0; k < hlen; k++) { ts[k] = heap[k].slot; td[k] = heap[k].dist; }
            cv->topL_len[u] = hlen;
        }
    }
    free(heap); free(u_u8); free(seen);
    return NULL;
}

typedef struct { CanonVamanaX86 *cv; const int *slots; const uint8_t *had_edge; int count; atomic_int *next_i; } PruneArg;
static void *prune_worker(void *arg) {
    PruneArg *a = (PruneArg *)arg;
    while (1) {
        int i = atomic_fetch_add(a->next_i, 1);
        if (i >= a->count) break;
        if (a->had_edge && !a->had_edge[i]) canonical_incremental_prune_no_edge(a->cv, a->slots[i]);
        else canonical_robust_prune_slot(a->cv, a->slots[i]);
    }
    return NULL;
}

CanonVamanaX86 *canon_vamana_x86_build(
    const float *vecs, const uint64_t *ext_ids,
    const int *seed_nbrs, int K_seed,
    int N, int dim, int R, int L, float alpha,
    int slack, int skip_r, int entry_mode, int entry_count,
    uint64_t key0, uint64_t key1, int n_threads, double *build_ms_out
) {
    double t0 = now_ms();
    if (!vecs || !ext_ids || N <= 0 || dim <= 0 || (dim & 3) != 0 ||
        R <= 0 || L <= 0 || alpha < 1.0f || slack < 0 || skip_r < 0 ||
        (int64_t)R + (int64_t)skip_r > INT32_MAX / 4 ||
        (int64_t)L + (int64_t)slack > INT32_MAX / 4 ||
        (entry_mode != 0 && entry_mode != 1)) {
        return NULL;
    }
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 64) n_threads = 64;

    CanonVamanaX86 *cv = (CanonVamanaX86 *)calloc(1, sizeof(CanonVamanaX86));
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
    cv->cert8_S_fixed = (float)((4.4 / sqrt((double)dim)) / 127.0);
    cv->cert8_S2_fixed = cv->cert8_S_fixed * cv->cert8_S_fixed;
    cv->cert8_inv_S2 = 1.0f / cv->cert8_S2_fixed;

    cv->n_tiles32 = (N + 31) / 32;
    cv->N_pad32 = cv->n_tiles32 * 32;
    cv->cert8_q_s8     = (int8_t *)aligned_calloc_64((size_t)cv->N_pad32 * dim);
    cv->cert8_q_sum    = (int32_t *)aligned_calloc_64((size_t)cv->N_pad32 * sizeof(int32_t));
    cv->cert8_eps      = (float *)aligned_calloc_64((size_t)cv->N_pad32 * sizeof(float));
    cv->cert8_norm_hat = (float *)aligned_calloc_64((size_t)cv->N_pad32 * sizeof(float));
    cv->cert8_norm_raw = (float *)aligned_calloc_64((size_t)cv->N_pad32 * sizeof(float));
    cv->tile_max_ep    = (float *)aligned_calloc_64((size_t)cv->n_tiles32 * sizeof(float));
    cv->tile_max_vn    = (float *)aligned_calloc_64((size_t)cv->n_tiles32 * sizeof(float));

    pthread_t th[64];
    {
        atomic_int next_t = 0;
        Cert8BuildArg cargs[64];
        for (int t = 0; t < n_threads; t++) {
            cargs[t] = (Cert8BuildArg){ cv, &next_t };
            if (n_threads > 1) pthread_create(&th[t], NULL, cert8_build_worker, &cargs[t]);
            else cert8_build_worker(&cargs[t]);
        }
        for (int t = 0; t < n_threads; t++) if (n_threads > 1) pthread_join(th[t], NULL);
    }

    {
        atomic_int next_u = 0;
        ExactBuildArg eargs[64];
        for (int t = 0; t < n_threads; t++) {
            eargs[t] = (ExactBuildArg){ cv, seed_nbrs, K_seed, &next_u };
            if (n_threads > 1) pthread_create(&th[t], NULL, exact_topL_build_worker, &eargs[t]);
            else exact_topL_build_worker(&eargs[t]);
        }
        for (int t = 0; t < n_threads; t++) if (n_threads > 1) pthread_join(th[t], NULL);
    }

    for (int u = 0; u < N; u++) {
        int len = cv->topL_len[u];
        const int *ts = cv->topL_slots + (size_t)u * cv->L_buf;
        for (int k = 0; k < len; k++) ivec_push(&cv->rev_pool[ts[k]], u);
    }

    update_canonical_pi_order(cv);
    update_canonical_entries(cv);

    {
        int *all_slots = (int *)malloc((size_t)N * sizeof(int));
        for (int i = 0; i < N; i++) all_slots[i] = i;
        atomic_int next_i = 0;
        PruneArg pargs[64];
        for (int t = 0; t < n_threads; t++) {
            pargs[t] = (PruneArg){ cv, all_slots, NULL, N, &next_i };
            if (n_threads > 1) pthread_create(&th[t], NULL, prune_worker, &pargs[t]);
            else prune_worker(&pargs[t]);
        }
        for (int t = 0; t < n_threads; t++) if (n_threads > 1) pthread_join(th[t], NULL);
        free(all_slots);
    }

    if (build_ms_out) *build_ms_out = now_ms() - t0;
    return cv;
}

void canon_vamana_x86_set_threads(CanonVamanaX86 *cv, int n_threads) {
    if (!cv) return;
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 64) n_threads = 64;
    cv->n_threads = n_threads;
}

void canon_vamana_x86_free(CanonVamanaX86 *cv) {
    if (!cv) return;
    for (int i = 0; i < cv->N_cap; i++) free(cv->rev_pool[i].data);
    free(cv->rev_pool); free(cv->vecs); free(cv->ext_ids); free(cv->pis);
    free(cv->alive); free(cv->centroid_fp); free(cv->topL_slots); free(cv->topL_dists);
    free(cv->topL_len); free(cv->adj); free(cv->deg); free(cv->pi_order); free(cv->slot_to_pirank);
    free(cv->srht_s1); free(cv->srht_s2); free(cv->cert8_q_s8); free(cv->cert8_q_sum);
    free(cv->cert8_eps); free(cv->cert8_norm_hat); free(cv->cert8_norm_raw);
    free(cv->tile_max_ep); free(cv->tile_max_vn);
    free(cv);
}

/* =========================================================================
 * Exact Zero-Slack Delete Repair (AVX-512 VNNI Cert8 Pruned) + Zero-Wipe
 * ========================================================================= */
static inline int is_in_sorted_topL(int p, const int *cl, int clen, int q) {
    if (q == p) return 1;
    for (int k = 0; k < clen; k++) if (cl[k] == q) return 1;
    return 0;
}

typedef struct {
    const CanonVamanaX86 *cv;
    const int *refill_slots;
    int m;
    const int *saved_x_topL;
    int saved_x_len;
    Cand *bests;
    atomic_int *next_r;
    int64_t stage1_surv, exact_evals;
} RefillArg;

static void *refill_vnni_worker(void *arg) {
    RefillArg *a = (RefillArg *)arg;
    const CanonVamanaX86 *cv = a->cv;
    int N = cv->N_cap, dim = cv->dim, n_tiles = cv->n_tiles32;
    float S2 = cv->cert8_S2_fixed, inv_S2 = cv->cert8_inv_S2;
    uint8_t *u_u8 = (uint8_t *)aligned_alloc_64((size_t)dim);
    int64_t s1 = 0, ev = 0;

    while (1) {
        int r = atomic_fetch_add(a->next_r, 1);
        if (r >= a->m) break;
        int sp = a->refill_slots[r];
        const float *vp = cv->vecs + (size_t)sp * dim;
        const int *cl = cv->topL_slots + (size_t)sp * cv->L_buf;
        int clen = cv->topL_len[sp];
        const int8_t *qu = cv->cert8_q_s8 + (size_t)sp * dim;
        for (int j = 0; j < dim; j++) u_u8[j] = (uint8_t)((int)qu[j] + 128);
        float eu = cv->cert8_eps[sp], nhu = cv->cert8_norm_hat[sp];

        /* Tight 2-hop initial upper bound from top-2 of sp + top-16 of deleted x */
        Cand best = { -1, 1e30f, UINT64_MAX, UINT64_MAX };
        int lim_x = (a->saved_x_len < 16) ? a->saved_x_len : 16;
        for (int j = 0; j < lim_x; j++) {
            int q = a->saved_x_topL[j];
            if (!cv->alive[q] || is_in_sorted_topL(sp, cl, clen, q)) continue;
            float d2 = canon_sqdist(vp, cv->vecs + (size_t)q * dim, dim); ev++;
            Cand c = { q, d2, cv->pis[q], cv->ext_ids[q] };
            if (best.slot < 0 || cand_less(&c, &best)) best = c;
        }
        int lim_h = (clen < 2) ? clen : 2;
        for (int h = 0; h < lim_h; h++) {
            int mid = cl[h]; if (!cv->alive[mid]) continue;
            int ml = cv->topL_len[mid]; if (ml > 16) ml = 16;
            const int *mcl = cv->topL_slots + (size_t)mid * cv->L_buf;
            for (int j = 0; j < ml; j++) {
                int q = mcl[j];
                if (!cv->alive[q] || is_in_sorted_topL(sp, cl, clen, q)) continue;
                float d2 = canon_sqdist(vp, cv->vecs + (size_t)q * dim, dim); ev++;
                Cand c = { q, d2, cv->pis[q], cv->ext_ids[q] };
                if (best.slot < 0 || cand_less(&c, &best)) best = c;
            }
        }
        float tau = (best.slot >= 0) ? (1.0f - 0.5f * best.dist) : -1e9f;

        /* 100% EXACT exhaustive AVX-512 VNNI Cert8 scan */
        for (int bt = 0; bt < n_tiles; bt++) {
            float qf = ((tau - 6e-5f) - nhu * cv->tile_max_ep[bt] - eu * cv->tile_max_vn[bt]) * inv_S2;
            if (qf < -2.0e9f) qf = -2.0e9f;
            if (qf >  2.0e9f) qf =  2.0e9f;
            int32_t itau = (int32_t)qf - 2;

            int q0 = bt * 32, q1 = q0 + 32;
            if (q1 > N) q1 = N;
            for (int q = q0; q < q1; q++) {
                if (!cv->alive[q]) continue;
                int32_t idot = vnni_dot_u8_s8(u_u8, cv->cert8_q_s8 + (size_t)q * dim, dim, cv->cert8_q_sum[q]);
                if (idot < itau) continue;
                float ub = S2 * (float)idot + nhu * cv->cert8_eps[q] + eu * cv->cert8_norm_raw[q] + 5e-5f;
                if (ub < tau) continue;
                s1++;
                if (is_in_sorted_topL(sp, cl, clen, q)) continue;
                float d2 = canon_sqdist(vp, cv->vecs + (size_t)q * dim, dim); ev++;
                Cand c = { q, d2, cv->pis[q], cv->ext_ids[q] };
                if (best.slot < 0 || cand_less(&c, &best)) {
                    best = c;
                    tau = 1.0f - 0.5f * d2;
                    float qf2 = ((tau - 6e-5f) - nhu * cv->tile_max_ep[bt] - eu * cv->tile_max_vn[bt]) * inv_S2;
                    if (qf2 < -2.0e9f) qf2 = -2.0e9f;
                    if (qf2 >  2.0e9f) qf2 =  2.0e9f;
                    itau = (int32_t)qf2 - 2;
                }
            }
        }
        a->bests[r] = best;
    }
    free(u_u8);
    a->stage1_surv = s1; a->exact_evals = ev;
    return NULL;
}

void canon_vamana_x86_delete_slot_tracked(
    CanonVamanaX86 *cv, int x, DeleteStatsX86 *stats_out,
    int *changed_slots_out, int max_changed, int *n_changed_out
) {
    double t_start = now_ms();
    DeleteStatsX86 st; memset(&st, 0, sizeof(st));
    if (x < 0 || x >= cv->N_cap || !cv->alive[x]) {
        if (n_changed_out) *n_changed_out = 0;
        if (stats_out) *stats_out = st;
        return;
    }

    int rev_len = cv->rev_pool[x].len;
    int *rev_copy = (int *)malloc((size_t)(rev_len + 1) * sizeof(int));
    if (rev_len > 0) memcpy(rev_copy, cv->rev_pool[x].data, (size_t)rev_len * sizeof(int));

    int *topL_affected = (int *)malloc((size_t)(rev_len + 1) * sizeof(int));
    uint8_t *had_graph_edge = (uint8_t *)malloc((size_t)(rev_len + 1));
    int *need_refill = (int *)malloc((size_t)(rev_len + 1) * sizeof(int));
    int *old_adj_buf = (int *)malloc((size_t)(rev_len + 1) * cv->R_tot * sizeof(int));
    int *old_deg_buf = (int *)malloc((size_t)(rev_len + 1) * sizeof(int));
    int n_topL_affected = 0, n_need_refill = 0;

    int saved_x_len = cv->topL_len[x];
    int *saved_x_topL = (int *)malloc((size_t)(saved_x_len + 1) * sizeof(int));
    if (saved_x_len > 0) memcpy(saved_x_topL, cv->topL_slots + (size_t)x * cv->L_buf, (size_t)saved_x_len * sizeof(int));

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
        Cand *bests = (Cand *)malloc((size_t)n_need_refill * sizeof(Cand));
        int nt = cv->n_threads; if (nt > n_need_refill) nt = n_need_refill;
        atomic_int next_r = 0;
        pthread_t th[64]; RefillArg rargs[64];
        for (int t = 0; t < nt; t++) {
            rargs[t] = (RefillArg){ cv, need_refill, n_need_refill, saved_x_topL, saved_x_len, bests, &next_r, 0, 0 };
            if (nt > 1) pthread_create(&th[t], NULL, refill_vnni_worker, &rargs[t]);
            else refill_vnni_worker(&rargs[t]);
        }
        for (int t = 0; t < nt; t++) {
            if (nt > 1) pthread_join(th[t], NULL);
            st.stage1_survivors += rargs[t].stage1_surv;
            st.exact_fp32_evals += rargs[t].exact_evals;
        }
        for (int r = 0; r < n_need_refill; r++) {
            if (bests[r].slot < 0) continue;
            int p = need_refill[r], nl = cv->topL_len[p];
            cv->topL_slots[(size_t)p * cv->L_buf + nl] = bests[r].slot;
            cv->topL_dists[(size_t)p * cv->L_buf + nl] = bests[r].dist;
            cv->topL_len[p] = nl + 1;
            ivec_push(&cv->rev_pool[bests[r].slot], p);
        }
        free(bests);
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
            all_alive[i] = p; old_deg_all[i] = cv->deg[p];
            memcpy(old_adj_all + (size_t)i * cv->R_tot, cv->adj + (size_t)p * cv->R_tot, (size_t)cv->deg[p] * sizeof(int));
        }
        atomic_int next_i = 0; int nt = cv->n_threads;
        pthread_t th[64]; PruneArg pargs[64];
        for (int t = 0; t < nt; t++) {
            pargs[t] = (PruneArg){ cv, all_alive, NULL, cv->N_alive, &next_i };
            if (nt > 1) pthread_create(&th[t], NULL, prune_worker, &pargs[t]); else prune_worker(&pargs[t]);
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
            pthread_t th[64]; PruneArg pargs[64];
            for (int t = 0; t < nt; t++) {
                pargs[t] = (PruneArg){ cv, topL_affected, had_graph_edge, n_topL_affected, &next_i };
                if (nt > 1) pthread_create(&th[t], NULL, prune_worker, &pargs[t]); else prune_worker(&pargs[t]);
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

    /* Explicit physical zero-wipe of all erased vector, graph, top-L, rev-pool, Cert8, and ID bytes */
    memset(cv->vecs + (size_t)x * cv->dim, 0, (size_t)cv->dim * sizeof(float));
    memset(cv->adj + (size_t)x * cv->R_tot, 0, (size_t)cv->R_tot * sizeof(int));
    memset(cv->topL_slots + (size_t)x * cv->L_buf, 0, (size_t)cv->L_buf * sizeof(int));
    memset(cv->topL_dists + (size_t)x * cv->L_buf, 0, (size_t)cv->L_buf * sizeof(float));
    if (cv->rev_pool[x].data && cv->rev_pool[x].cap > 0)
        memset(cv->rev_pool[x].data, 0, (size_t)cv->rev_pool[x].cap * sizeof(int));
    memset(cv->cert8_q_s8 + (size_t)x * cv->dim, 0, (size_t)cv->dim);
    cv->cert8_q_sum[x] = 0;
    cv->cert8_eps[x] = 0.0f; cv->cert8_norm_hat[x] = 0.0f; cv->cert8_norm_raw[x] = 0.0f;
    cv->ext_ids[x] = 0ULL; cv->pis[x] = 0ULL;

    double t_end = now_ms();
    st.prune_ms = t_end - t_scan1;
    st.wall_ms = t_end - t_start;

    free(saved_x_topL); free(rev_copy); free(topL_affected); free(had_graph_edge);
    free(need_refill); free(old_adj_buf); free(old_deg_buf);
    if (stats_out) *stats_out = st;
}

int canon_vamana_x86_verify_slot_zero_wiped(const CanonVamanaX86 *cv, int x) {
    if (!cv || x < 0 || x >= cv->N_cap || cv->alive[x]) return 0;
    const uint8_t *vp = (const uint8_t *)(cv->vecs + (size_t)x * cv->dim);
    for (size_t i = 0; i < (size_t)cv->dim * sizeof(float); i++) if (vp[i] != 0) return 0;
    const uint8_t *ap = (const uint8_t *)(cv->adj + (size_t)x * cv->R_tot);
    for (size_t i = 0; i < (size_t)cv->R_tot * sizeof(int); i++) if (ap[i] != 0) return 0;
    const uint8_t *tp = (const uint8_t *)(cv->topL_slots + (size_t)x * cv->L_buf);
    for (size_t i = 0; i < (size_t)cv->L_buf * sizeof(int); i++) if (tp[i] != 0) return 0;
    const uint8_t *dp = (const uint8_t *)(cv->topL_dists + (size_t)x * cv->L_buf);
    for (size_t i = 0; i < (size_t)cv->L_buf * sizeof(float); i++) if (dp[i] != 0) return 0;
    const uint8_t *qp = (const uint8_t *)(cv->cert8_q_s8 + (size_t)x * cv->dim);
    for (size_t i = 0; i < (size_t)cv->dim; i++) if (qp[i] != 0) return 0;
    if (cv->rev_pool[x].data && cv->rev_pool[x].cap > 0) {
        const uint8_t *rp = (const uint8_t *)cv->rev_pool[x].data;
        for (size_t i = 0; i < (size_t)cv->rev_pool[x].cap * sizeof(int); i++) if (rp[i] != 0) return 0;
    }
    if (cv->ext_ids[x] != 0ULL || cv->pis[x] != 0ULL || cv->deg[x] != 0 || cv->topL_len[x] != 0 ||
        cv->cert8_q_sum[x] != 0 || cv->cert8_eps[x] != 0.0f || cv->cert8_norm_hat[x] != 0.0f || cv->cert8_norm_raw[x] != 0.0f)
        return 0;
    return 1;
}

void canon_vamana_x86_search_batch(
    const CanonVamanaX86 *cv, const float *queries, int n_queries, int k, int ef_search,
    uint64_t *out_ext_ids, double *mean_query_ms_out, double *mean_dist_evals_out
) {
    typedef struct { int slot; float dist; uint8_t expanded; } BeamItem;
    if (ef_search < k) ef_search = k;
    uint32_t *visited = (uint32_t *)calloc((size_t)cv->N_cap, sizeof(uint32_t));
    BeamItem *beam = (BeamItem *)malloc((size_t)ef_search * sizeof(BeamItem));
    uint32_t stamp = 0;
    int64_t total_evals = 0;
    double t0 = now_ms();

    for (int qi = 0; qi < n_queries; qi++) {
        stamp++;
        const float *q = queries + (size_t)qi * cv->dim;
        int nb = 0, evals = 0;
        for (int e = 0; e < cv->entry_count; e++) {
            int s = cv->entries[e];
            if (s < 0 || s >= cv->N_cap || !cv->alive[s] || visited[s] == stamp) continue;
            visited[s] = stamp;
            float d = canon_sqdist(q, cv->vecs + (size_t)s * cv->dim, cv->dim); evals++;
            int pos = nb;
            if (pos == ef_search) { if (d >= beam[nb - 1].dist) continue; pos = ef_search - 1; } else nb++;
            while (pos > 0 && beam[pos - 1].dist > d) { beam[pos] = beam[pos - 1]; pos--; }
            beam[pos] = (BeamItem){ s, d, 0 };
        }
        while (1) {
            int pick = -1;
            for (int i = 0; i < nb; i++) if (!beam[i].expanded) { pick = i; break; }
            if (pick < 0) break;
            beam[pick].expanded = 1;
            int u = beam[pick].slot, du = cv->deg[u];
            const int *nbrs = cv->adj + (size_t)u * cv->R_tot;
            for (int j = 0; j < du; j++) {
                int v = nbrs[j];
                if (v < 0 || v >= cv->N_cap || visited[v] == stamp) continue;
                visited[v] = stamp;
                if (!cv->alive[v]) continue;
                float dv = canon_sqdist(q, cv->vecs + (size_t)v * cv->dim, cv->dim); evals++;
                if (nb < ef_search || dv < beam[nb - 1].dist) {
                    int pos = nb;
                    if (pos == ef_search) pos = ef_search - 1; else nb++;
                    while (pos > 0 && beam[pos - 1].dist > dv) { beam[pos] = beam[pos - 1]; pos--; }
                    beam[pos] = (BeamItem){ v, dv, 0 };
                }
            }
        }
        total_evals += evals;
        int out_n = (nb < k) ? nb : k;
        for (int i = 0; i < out_n; i++) out_ext_ids[(size_t)qi * k + i] = cv->ext_ids[beam[i].slot];
        for (int i = out_n; i < k; i++) out_ext_ids[(size_t)qi * k + i] = UINT64_MAX;
    }
    double elapsed = now_ms() - t0;
    free(visited); free(beam);
    if (mean_query_ms_out) *mean_query_ms_out = elapsed / (double)n_queries;
    if (mean_dist_evals_out) *mean_dist_evals_out = (double)total_evals / (double)n_queries;
}

/* =========================================================================
 * Set-Determined SHI Merkle Treap CID + Standalone Byte-Only Pure-C Verifiers
 * (Identical canonical wire format & hash domains as canon_vamana_cert4.c!)
 * ========================================================================= */
typedef struct MerkleNode {
    uint64_t ext_id, pi;
    int slot;
    struct MerkleNode *left, *right;
    uint8_t vec_hash[32], payload_hash[32], leaf_hash[32], node_hash[32];
} MerkleNode;

typedef struct {
    MerkleNode *root;
    int N_cap, N_alive;
    uint8_t root_cid[32];
} MerkleAdjacencyCID;

static const uint8_t ZERO_HASH32[32] = {0};

static inline void merkle_compute_vec_hash(const float *vec, int dim, uint8_t out[32]) {
    Sha256Ctx ctx; sha256_init(&ctx);
    uint8_t dom = 0x03; sha256_update(&ctx, &dom, 1);
    for (int j = 0; j < dim; j++) sha256_update_le32(&ctx, float_to_u32(vec[j]));
    sha256_final(&ctx, out);
}

static inline void merkle_compute_leaf(const CanonVamanaX86 *cv, MerkleNode *n) {
    int s = n->slot;
    uint32_t d = (uint32_t)cv->deg[s];
    const int *arow = cv->adj + (size_t)s * cv->R_tot;
    Sha256Ctx ctx; sha256_init(&ctx);
    uint8_t dom4 = 0x04; sha256_update(&ctx, &dom4, 1);
    sha256_update_le64(&ctx, n->pi);
    sha256_update(&ctx, n->vec_hash, 32);
    sha256_update_le32(&ctx, d);
    for (uint32_t k = 0; k < d; k++) sha256_update_le64(&ctx, cv->ext_ids[arow[k]]);
    sha256_final(&ctx, n->payload_hash);

    sha256_init(&ctx);
    uint8_t dom0 = 0x00; sha256_update(&ctx, &dom0, 1);
    sha256_update_le64(&ctx, n->ext_id);
    sha256_update(&ctx, n->payload_hash, 32);
    sha256_final(&ctx, n->leaf_hash);
}

static inline void merkle_rehash_node(MerkleNode *n, int64_t *rc) {
    if (!n) return;
    Sha256Ctx ctx; sha256_init(&ctx);
    uint8_t dom1 = 0x01; sha256_update(&ctx, &dom1, 1);
    sha256_update(&ctx, n->leaf_hash, 32);
    sha256_update(&ctx, n->left ? n->left->node_hash : ZERO_HASH32, 32);
    sha256_update(&ctx, n->right ? n->right->node_hash : ZERO_HASH32, 32);
    sha256_final(&ctx, n->node_hash);
    if (rc) (*rc)++;
}

static inline int treap_prio_less(const MerkleNode *a, const MerkleNode *b) {
    return (a->pi != b->pi) ? (a->pi < b->pi) : (a->ext_id < b->ext_id);
}

/* O(N) Cartesian tree build from ext_id-sorted array + parallel leaf hashing for 1M speed! */
static int cmp_mnode_eid(const void *pa, const void *pb) {
    const MerkleNode *a = *(const MerkleNode *const *)pa, *b = *(const MerkleNode *const *)pb;
    return (a->ext_id < b->ext_id) ? -1 : (a->ext_id > b->ext_id ? 1 : 0);
}

typedef struct { const CanonVamanaX86 *cv; MerkleNode **nodes; int count; atomic_int *next_i; } LeafHashArg;
static void *leaf_hash_worker(void *arg) {
    LeafHashArg *a = (LeafHashArg *)arg;
    while (1) {
        int i0 = atomic_fetch_add(a->next_i, 256);
        if (i0 >= a->count) break;
        int i1 = i0 + 256; if (i1 > a->count) i1 = a->count;
        for (int i = i0; i < i1; i++) {
            MerkleNode *n = a->nodes[i];
            merkle_compute_vec_hash(a->cv->vecs + (size_t)n->slot * a->cv->dim, a->cv->dim, n->vec_hash);
            merkle_compute_leaf(a->cv, n);
        }
    }
    return NULL;
}

static void merkle_rehash_postorder(MerkleNode *n) {
    if (!n) return;
    merkle_rehash_postorder(n->left);
    merkle_rehash_postorder(n->right);
    merkle_rehash_node(n, NULL);
}

static void merkle_compute_root_cid(MerkleAdjacencyCID *mc, const CanonVamanaX86 *cv) {
    Sha256Ctx ctx; sha256_init(&ctx);
    uint8_t dom2 = 0x02; sha256_update(&ctx, &dom2, 1);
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

MerkleAdjacencyCID *merkle_cid_x86_build(const CanonVamanaX86 *cv) {
    MerkleAdjacencyCID *mc = (MerkleAdjacencyCID *)calloc(1, sizeof(MerkleAdjacencyCID));
    mc->N_cap = cv->N_cap; mc->N_alive = cv->N_alive;
    if (cv->N_alive <= 0) { merkle_compute_root_cid(mc, cv); return mc; }

    MerkleNode **arr = (MerkleNode **)malloc((size_t)cv->N_alive * sizeof(MerkleNode *));
    int na = 0;
    for (int s = 0; s < cv->N_cap; s++) {
        if (!cv->alive[s]) continue;
        MerkleNode *n = (MerkleNode *)calloc(1, sizeof(MerkleNode));
        n->ext_id = cv->ext_ids[s]; n->pi = cv->pis[s]; n->slot = s;
        arr[na++] = n;
    }
    /* Parallel leaf hashing */
    pthread_t th[64]; LeafHashArg largs[64]; atomic_int next_i = 0;
    int nt = cv->n_threads; if (nt > 64) nt = 64;
    for (int t = 0; t < nt; t++) {
        largs[t] = (LeafHashArg){ cv, arr, na, &next_i };
        if (nt > 1) pthread_create(&th[t], NULL, leaf_hash_worker, &largs[t]); else leaf_hash_worker(&largs[t]);
    }
    for (int t = 0; t < nt; t++) if (nt > 1) pthread_join(th[t], NULL);

    /* O(N log N) sort by ext_id + O(N) monotonic-stack Cartesian tree construction
     * (provably identical topology to treap_insert in ANY insertion order!) */
    qsort(arr, (size_t)na, sizeof(MerkleNode *), cmp_mnode_eid);
    MerkleNode **stk = (MerkleNode **)malloc((size_t)na * sizeof(MerkleNode *));
    int top = 0;
    for (int i = 0; i < na; i++) {
        MerkleNode *last = NULL;
        while (top > 0 && treap_prio_less(arr[i], stk[top - 1])) { last = stk[--top]; }
        arr[i]->left = last;
        if (top > 0) stk[top - 1]->right = arr[i];
        stk[top++] = arr[i];
    }
    mc->root = stk[0];
    free(stk); free(arr);

    merkle_rehash_postorder(mc->root);
    merkle_compute_root_cid(mc, cv);
    return mc;
}

static void merkle_free_nodes(MerkleNode *n) {
    if (!n) return;
    merkle_free_nodes(n->left); merkle_free_nodes(n->right); free(n);
}
void merkle_cid_x86_free(MerkleAdjacencyCID *mc) { if (mc) { merkle_free_nodes(mc->root); free(mc); } }

void merkle_cid_x86_root_hex(const MerkleAdjacencyCID *mc, char hex_out[65]) {
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 32; i++) { hex_out[i*2] = HEX[mc->root_cid[i]>>4]; hex_out[i*2+1] = HEX[mc->root_cid[i]&0xF]; }
    hex_out[64] = '\0';
}
void merkle_cid_x86_root_bytes(const MerkleAdjacencyCID *mc, uint8_t out_32[32]) { memcpy(out_32, mc->root_cid, 32); }

static MerkleNode *treap_merge(MerkleNode *L, MerkleNode *R, int64_t *rc) {
    if (!L) return R;
    if (!R) return L;
    if (treap_prio_less(L, R)) { L->right = treap_merge(L->right, R, rc); merkle_rehash_node(L, rc); return L; }
    else                       { R->left  = treap_merge(L, R->left, rc);  merkle_rehash_node(R, rc); return R; }
}
static MerkleNode *treap_delete(MerkleNode *root, uint64_t ext_id, MerkleNode **removed_out, int64_t *rc) {
    if (!root) return NULL;
    if (ext_id < root->ext_id)      { root->left  = treap_delete(root->left,  ext_id, removed_out, rc); merkle_rehash_node(root, rc); return root; }
    else if (ext_id > root->ext_id) { root->right = treap_delete(root->right, ext_id, removed_out, rc); merkle_rehash_node(root, rc); return root; }
    else { *removed_out = root; return treap_merge(root->left, root->right, rc); }
}
static void treap_update_leaf_path(MerkleNode *root, uint64_t ext_id, const CanonVamanaX86 *cv, int64_t *rc) {
    if (!root) return;
    if (ext_id < root->ext_id)      { treap_update_leaf_path(root->left,  ext_id, cv, rc); merkle_rehash_node(root, rc); }
    else if (ext_id > root->ext_id) { treap_update_leaf_path(root->right, ext_id, cv, rc); merkle_rehash_node(root, rc); }
    else { merkle_compute_leaf(cv, root); merkle_rehash_node(root, rc); }
}

double merkle_cid_x86_apply_delete_ex(
    MerkleAdjacencyCID *mc, const CanonVamanaX86 *cv, uint64_t deleted_ext_id,
    const int *changed_slots, int n_changed, int64_t *nodes_rehashed_out
) {
    double t0 = now_ms();
    int64_t rc = 0;
    MerkleNode *removed = NULL;
    mc->root = treap_delete(mc->root, deleted_ext_id, &removed, &rc);
    if (removed) { free(removed); mc->N_alive--; }
    for (int i = 0; i < n_changed; i++) {
        int s = changed_slots[i];
        if (s >= 0 && s < cv->N_cap && cv->alive[s]) treap_update_leaf_path(mc->root, cv->ext_ids[s], cv, &rc);
    }
    merkle_compute_root_cid(mc, cv);
    double t1 = now_ms();
    if (nodes_rehashed_out) *nodes_rehashed_out = rc;
    return (t1 - t0) * 1000.0;
}

typedef struct { uint8_t dir; uint64_t ext_id; uint8_t payload_hash[32]; uint8_t sib_hash[32]; } WireStep;

static int write_proof_header(const CanonVamanaX86 *cv, uint8_t ptype, uint32_t depth, uint8_t *buf, int cap) {
    int need = 1 + 28 + 8 * cv->entry_count + 4;
    if (need > cap) return -1;
    int off = 0;
    buf[off++] = ptype;
    put_le32(buf + off, (uint32_t)cv->N_alive);      off += 4;
    put_le32(buf + off, (uint32_t)cv->dim);          off += 4;
    put_le32(buf + off, (uint32_t)cv->R);            off += 4;
    put_le32(buf + off, (uint32_t)cv->L);            off += 4;
    put_le32(buf + off, (uint32_t)cv->skip_r);       off += 4;
    put_le32(buf + off, (uint32_t)cv->entry_count);  off += 4;
    put_le32(buf + off, float_to_u32(cv->alpha));    off += 4;
    for (int i = 0; i < cv->entry_count; i++) { put_le64(buf + off, cv->ext_ids[cv->entries[i]]); off += 8; }
    put_le32(buf + off, depth); off += 4;
    return off;
}

int merkle_cid_x86_prove_inclusion_bytes(
    const MerkleAdjacencyCID *mc, const CanonVamanaX86 *cv, uint64_t target_ext_id,
    uint8_t *buf, int buf_cap, int *out_len, int *out_depth
) {
    int cap_s = 64, depth = 0;
    WireStep *steps = (WireStep *)malloc((size_t)cap_s * sizeof(WireStep));
    const MerkleNode *cur = mc->root;
    while (cur && cur->ext_id != target_ext_id) {
        if (depth >= cap_s) { cap_s *= 2; steps = (WireStep *)realloc(steps, (size_t)cap_s * sizeof(WireStep)); }
        steps[depth].ext_id = cur->ext_id; memcpy(steps[depth].payload_hash, cur->payload_hash, 32);
        if (target_ext_id < cur->ext_id) { steps[depth].dir = 0; memcpy(steps[depth].sib_hash, cur->right ? cur->right->node_hash : ZERO_HASH32, 32); cur = cur->left; }
        else                             { steps[depth].dir = 1; memcpy(steps[depth].sib_hash, cur->left  ? cur->left->node_hash  : ZERO_HASH32, 32); cur = cur->right; }
        depth++;
    }
    if (!cur || cur->ext_id != target_ext_id) { free(steps); return 0; }
    int s = cur->slot; uint32_t deg = (uint32_t)cv->deg[s]; const int *arow = cv->adj + (size_t)s * cv->R_tot;
    int hlen = write_proof_header(cv, 0x11, (uint32_t)depth, buf, buf_cap);
    if (hlen < 0 || hlen + 8 + 8 + 32 + 4 + 8 * (int)deg + 64 + depth * 73 > buf_cap) { free(steps); return 0; }
    int off = hlen;
    put_le64(buf + off, target_ext_id); off += 8;
    put_le64(buf + off, cur->pi);       off += 8;
    memcpy(buf + off, cur->vec_hash, 32); off += 32;
    put_le32(buf + off, deg);           off += 4;
    for (uint32_t k = 0; k < deg; k++) { put_le64(buf + off, cv->ext_ids[arow[k]]); off += 8; }
    memcpy(buf + off, cur->left  ? cur->left->node_hash  : ZERO_HASH32, 32); off += 32;
    memcpy(buf + off, cur->right ? cur->right->node_hash : ZERO_HASH32, 32); off += 32;
    for (int i = 0; i < depth; i++) {
        buf[off++] = steps[i].dir; put_le64(buf + off, steps[i].ext_id); off += 8;
        memcpy(buf + off, steps[i].payload_hash, 32); off += 32;
        memcpy(buf + off, steps[i].sib_hash, 32);     off += 32;
    }
    free(steps);
    if (out_len) *out_len = off;
    if (out_depth) *out_depth = depth;
    return 1;
}

int merkle_cid_x86_prove_nonmembership_bytes(
    const MerkleAdjacencyCID *mc, const CanonVamanaX86 *cv, uint64_t absent_ext_id,
    uint8_t *buf, int buf_cap, int *out_len, int *out_depth
) {
    int cap_s = 64, depth = 0;
    WireStep *steps = (WireStep *)malloc((size_t)cap_s * sizeof(WireStep));
    const MerkleNode *cur = mc->root;
    while (cur) {
        if (cur->ext_id == absent_ext_id) { free(steps); return 0; }
        if (depth >= cap_s) { cap_s *= 2; steps = (WireStep *)realloc(steps, (size_t)cap_s * sizeof(WireStep)); }
        steps[depth].ext_id = cur->ext_id; memcpy(steps[depth].payload_hash, cur->payload_hash, 32);
        if (absent_ext_id < cur->ext_id) { steps[depth].dir = 0; memcpy(steps[depth].sib_hash, cur->right ? cur->right->node_hash : ZERO_HASH32, 32); cur = cur->left; }
        else                             { steps[depth].dir = 1; memcpy(steps[depth].sib_hash, cur->left  ? cur->left->node_hash  : ZERO_HASH32, 32); cur = cur->right; }
        depth++;
    }
    int hlen = write_proof_header(cv, 0x12, (uint32_t)depth, buf, buf_cap);
    if (hlen < 0 || hlen + 8 + depth * 73 > buf_cap) { free(steps); return 0; }
    int off = hlen;
    put_le64(buf + off, absent_ext_id); off += 8;
    for (int i = 0; i < depth; i++) {
        buf[off++] = steps[i].dir; put_le64(buf + off, steps[i].ext_id); off += 8;
        memcpy(buf + off, steps[i].payload_hash, 32); off += 32;
        memcpy(buf + off, steps[i].sib_hash, 32);     off += 32;
    }
    free(steps);
    if (out_len) *out_len = off;
    if (out_depth) *out_depth = depth;
    return 1;
}

static int verify_climb_and_bind_root(
    const uint8_t *hdr_bytes, uint32_t entry_count, const uint8_t *steps_ptr, uint32_t depth,
    uint64_t queried_ext_id, const uint8_t start_hash[32], const uint8_t trusted_root_cid[32]
) {
    Sha256Ctx ctx;
    uint8_t dom0 = 0x00, dom1 = 0x01, dom2 = 0x02, nh[32];
    memcpy(nh, start_hash, 32);
    for (int64_t i = (int64_t)depth - 1; i >= 0; i--) {
        const uint8_t *sp = steps_ptr + (size_t)i * 73;
        uint8_t dir = sp[0]; if (dir != 0 && dir != 1) return 0;
        uint64_t anc_eid = get_le64(sp + 1);
        if (dir == 0 && !(queried_ext_id < anc_eid)) return 0;
        if (dir == 1 && !(queried_ext_id > anc_eid)) return 0;
        uint8_t anc_lh[32];
        sha256_init(&ctx); sha256_update(&ctx, &dom0, 1); sha256_update_le64(&ctx, anc_eid); sha256_update(&ctx, sp + 9, 32); sha256_final(&ctx, anc_lh);
        sha256_init(&ctx); sha256_update(&ctx, &dom1, 1); sha256_update(&ctx, anc_lh, 32);
        if (dir == 0) { sha256_update(&ctx, nh, 32);      sha256_update(&ctx, sp + 41, 32); }
        else          { sha256_update(&ctx, sp + 41, 32); sha256_update(&ctx, nh, 32); }
        sha256_final(&ctx, nh);
    }
    uint8_t cid_check[32];
    sha256_init(&ctx); sha256_update(&ctx, &dom2, 1);
    sha256_update(&ctx, hdr_bytes, (size_t)(28 + 8 * entry_count));
    sha256_update(&ctx, nh, 32); sha256_final(&ctx, cid_check);
    return (memcmp(cid_check, trusted_root_cid, 32) == 0) ? 1 : 0;
}

int merkle_cid_x86_verify_inclusion_bytes(
    const uint8_t *proof, int proof_len, const uint8_t trusted_root_cid[32], uint64_t queried_ext_id
) {
    if (!proof || !trusted_root_cid || proof_len < 33 || proof[0] != 0x11) return 0;
    uint32_t ec = get_le32(proof + 21); if (ec > 65536u) return 0;
    int64_t hdr_end = 1 + 28 + 8 * (int64_t)ec; if (proof_len < hdr_end + 4) return 0;
    uint32_t depth = get_le32(proof + hdr_end); if (depth > 1000000u) return 0;
    int64_t off = hdr_end + 4; if (proof_len < off + 52) return 0;
    uint64_t teid = get_le64(proof + off); off += 8; if (teid != queried_ext_id) return 0;
    uint64_t tpi  = get_le64(proof + off); off += 8;
    const uint8_t *vh = proof + off; off += 32;
    uint32_t deg = get_le32(proof + off); off += 4; if (deg > 65536u) return 0;
    if (proof_len != off + 8 * (int64_t)deg + 64 + 73 * (int64_t)depth) return 0;
    const uint8_t *adj_b = proof + off; off += 8 * (int64_t)deg;
    const uint8_t *lh_c  = proof + off; off += 32;
    const uint8_t *rh_c  = proof + off; off += 32;
    const uint8_t *steps = proof + off;

    Sha256Ctx ctx; uint8_t dom4 = 0x04, dom0 = 0x00, dom1 = 0x01, ph[32], lh[32], nh[32];
    sha256_init(&ctx); sha256_update(&ctx, &dom4, 1); sha256_update_le64(&ctx, tpi); sha256_update(&ctx, vh, 32);
    sha256_update_le32(&ctx, deg); if (deg > 0) sha256_update(&ctx, adj_b, (size_t)deg * 8); sha256_final(&ctx, ph);
    sha256_init(&ctx); sha256_update(&ctx, &dom0, 1); sha256_update_le64(&ctx, teid); sha256_update(&ctx, ph, 32); sha256_final(&ctx, lh);
    sha256_init(&ctx); sha256_update(&ctx, &dom1, 1); sha256_update(&ctx, lh, 32); sha256_update(&ctx, lh_c, 32); sha256_update(&ctx, rh_c, 32); sha256_final(&ctx, nh);
    return verify_climb_and_bind_root(proof + 1, ec, steps, depth, queried_ext_id, nh, trusted_root_cid);
}

int merkle_cid_x86_verify_nonmembership_bytes(
    const uint8_t *proof, int proof_len, const uint8_t trusted_root_cid[32], uint64_t queried_ext_id
) {
    if (!proof || !trusted_root_cid || proof_len < 33 || proof[0] != 0x12) return 0;
    uint32_t ec = get_le32(proof + 21); if (ec > 65536u) return 0;
    int64_t hdr_end = 1 + 28 + 8 * (int64_t)ec; if (proof_len < hdr_end + 4) return 0;
    uint32_t depth = get_le32(proof + hdr_end); if (depth > 1000000u) return 0;
    int64_t off = hdr_end + 4;
    if (proof_len != off + 8 + 73 * (int64_t)depth) return 0;
    uint64_t aeid = get_le64(proof + off); off += 8; if (aeid != queried_ext_id) return 0;
    return verify_climb_and_bind_root(proof + 1, ec, proof + off, depth, queried_ext_id, ZERO_HASH32, trusted_root_cid);
}
