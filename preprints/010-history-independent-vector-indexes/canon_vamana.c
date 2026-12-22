/*
 * Bet #1 (History-Independent Vector Indexes — Canonical Vamana)
 * High-performance 14-core C/NEON + Accelerate engine.
 *
 * Implements:
 *   1. SipHash-2-4 keyed PRF rank pi(id) = SipHash24(key, id)
 *   2. Exact FIPS 180-4 SHA-256 (for canonical serialization byte-identity)
 *   3. Exact deterministic NEON squared-L2 distance canon_sqdist(a, b, d)
 *   4. Canonical Vamana:
 *        - Exact top-L candidate pool C_L(p) under strict total order (dist, pi, id)
 *        - RobustPrune(p, C_L(p), alpha, R) stored in canonical pi-sorted order
 *        - Optional canonical pi-skip long-range edges (skip_r >= 0) for ablation
 *        - Canonical entry points (exact fixed-point medoid OR top-E pi-min points)
 *        - Exact canonical local delete repair:
 *            * Zero-slack mode (slack=0): strict full-state strong HI
 *            * Slack-buffered mode (slack>0): graph-HI with ephemeral L+slack buffer
 *        - Exact reverse top-L index A_L(x) = {p : x in C_L(p)}
 *   5. Standard 2-pass DiskANN Vamana baseline + FreshDiskANN in-place delete repair
 *   6. Beam/GreedySearch k-NN query engine for Recall@10 & latency benchmarks
 */

#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#include <arm_neon.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* =========================================================================
 * Timing helper
 * ========================================================================= */
static inline double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec * 1e-6;
}

/* =========================================================================
 * SipHash-2-4 (Aumasson & Bernstein reference) for keyed PRF rank pi(id)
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
    uint64_t b = ((uint64_t)8) << 56; /* 8-byte message length */

    v3 ^= msg;
    SIPROUND; SIPROUND;
    v0 ^= msg;

    v3 ^= b;
    SIPROUND; SIPROUND;
    v0 ^= b;

    v2 ^= 0xffULL;
    SIPROUND; SIPROUND; SIPROUND; SIPROUND;
    return v0 ^ v1 ^ v2 ^ v3;
}

/* =========================================================================
 * FIPS 180-4 SHA-256 (self-contained, streaming)
 * ========================================================================= */
typedef struct {
    uint32_t state[8];
    uint64_t bitlen;
    uint8_t buf[64];
    size_t buflen;
} Sha256Ctx;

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
    for (int i = 0; i < 16; i++) {
        w[i] = ((uint32_t)block[i*4] << 24) | ((uint32_t)block[i*4+1] << 16) |
               ((uint32_t)block[i*4+2] << 8) | ((uint32_t)block[i*4+3]);
    }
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
    ctx->bitlen = 0;
    ctx->buflen = 0;
}

static void sha256_update(Sha256Ctx *ctx, const void *data_ptr, size_t len) {
    const uint8_t *data = (const uint8_t *)data_ptr;
    size_t i = 0;
    if (ctx->buflen > 0) {
        while (i < len && ctx->buflen < 64) ctx->buf[ctx->buflen++] = data[i++];
        if (ctx->buflen == 64) {
            sha256_transform(ctx, ctx->buf);
            ctx->bitlen += 512;
            ctx->buflen = 0;
        }
    }
    while (i + 64 <= len) {
        sha256_transform(ctx, data + i);
        ctx->bitlen += 512;
        i += 64;
    }
    while (i < len) ctx->buf[ctx->buflen++] = data[i++];
}

static void sha256_final(Sha256Ctx *ctx, uint8_t out[32]) {
    uint64_t total_bits = ctx->bitlen + (uint64_t)ctx->buflen * 8ULL;
    ctx->buf[ctx->buflen++] = 0x80;
    if (ctx->buflen > 56) {
        while (ctx->buflen < 64) ctx->buf[ctx->buflen++] = 0;
        sha256_transform(ctx, ctx->buf);
        ctx->buflen = 0;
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
    Sha256Ctx ctx;
    uint8_t digest[32];
    sha256_init(&ctx);
    sha256_update(&ctx, data, len);
    sha256_final(&ctx, digest);
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 32; i++) {
        hex_out[i*2] = HEX[digest[i] >> 4];
        hex_out[i*2+1] = HEX[digest[i] & 0xF];
    }
    hex_out[64] = '\0';
}

/* =========================================================================
 * Canonical Deterministic NEON Dot Product & Squared L2 Distance
 * Strictly symmetric in (a, b) because IEEE-754 float multiply is commutative.
 * ========================================================================= */
static inline float canon_dot(const float *a, const float *b, int d) {
    float32x4_t s0 = vdupq_n_f32(0.0f);
    float32x4_t s1 = vdupq_n_f32(0.0f);
    float32x4_t s2 = vdupq_n_f32(0.0f);
    float32x4_t s3 = vdupq_n_f32(0.0f);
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

/* =========================================================================
 * Data Structures for Canonical Vamana
 * ========================================================================= */
typedef struct {
    int slot;
    float dist;
    uint64_t pi;
    uint64_t ext_id;
} Cand;

static inline int cand_less(const Cand *a, const Cand *b) {
    if (a->dist != b->dist) return a->dist < b->dist;
    if (a->pi != b->pi) return a->pi < b->pi;
    return a->ext_id < b->ext_id;
}

static int cmp_cand_qsort(const void *pa, const void *pb) {
    const Cand *a = (const Cand *)pa;
    const Cand *b = (const Cand *)pb;
    if (a->dist < b->dist) return -1;
    if (a->dist > b->dist) return 1;
    if (a->pi < b->pi) return -1;
    if (a->pi > b->pi) return 1;
    if (a->ext_id < b->ext_id) return -1;
    if (a->ext_id > b->ext_id) return 1;
    return 0;
}

typedef struct {
    int slot;
    uint64_t pi;
    uint64_t ext_id;
} PiEntry;

static int cmp_pi_entry(const void *pa, const void *pb) {
    const PiEntry *a = (const PiEntry *)pa;
    const PiEntry *b = (const PiEntry *)pb;
    if (a->pi < b->pi) return -1;
    if (a->pi > b->pi) return 1;
    if (a->ext_id < b->ext_id) return -1;
    if (a->ext_id > b->ext_id) return 1;
    return 0;
}

/* Dynamic array of int32 slots for reverse index A_L(x) */
typedef struct {
    int *data;
    int len;
    int cap;
} IntVec;

static inline void ivec_push(IntVec *v, int val) {
    if (v->len == v->cap) {
        int nc = (v->cap == 0) ? 16 : v->cap * 2;
        v->data = (int *)realloc(v->data, (size_t)nc * sizeof(int));
        v->cap = nc;
    }
    v->data[v->len++] = val;
}

static inline void ivec_remove_swap(IntVec *v, int val) {
    for (int i = 0; i < v->len; i++) {
        if (v->data[i] == val) {
            v->data[i] = v->data[--v->len];
            return;
        }
    }
}

typedef struct {
    int N_cap;          /* initial number of slots */
    int N_alive;        /* current alive count */
    int dim;
    int R;              /* max out-degree of RobustPrune */
    int skip_r;         /* optional canonical pi-skip long-range edges (0 for pure Canonical Vamana) */
    int R_tot;          /* R + skip_r */
    int L;              /* canonical exact top-L pool size */
    int slack;          /* extra buffer size (0 = strict zero-slack strong HI; >0 = slack buffer) */
    int L_buf;          /* L + slack */
    float alpha;
    uint64_t key0, key1;
    int entry_mode;     /* 0 = exact fixed-point medoid, 1 = E canonical pi-min entry points */
    int entry_count;
    int entries[32];    /* internal slots of entry points */
    int n_threads;

    float *vecs;        /* [N_cap * dim], unit-normalized */
    uint64_t *ext_ids;  /* [N_cap] */
    uint64_t *pis;      /* [N_cap] */
    uint8_t *alive;     /* [N_cap] */

    /* Fixed-point centroid sum (for entry_mode == 0) */
    int64_t *centroid_fp; /* [dim] */

    /* Canonical top-(L+slack) candidate pool for each slot p */
    int *topL_slots;    /* [N_cap * L_buf] */
    float *topL_dists;  /* [N_cap * L_buf] */
    int *topL_len;      /* [N_cap] */

    /* Reverse index: rev_pool[x] holds all alive p such that x is in topL[p][0..topL_len[p]-1] */
    IntVec *rev_pool;   /* [N_cap] */

    /* Canonical outgoing adjacency list N(p) sorted in canonical pi-order */
    int *adj;           /* [N_cap * R_tot] */
    int *deg;           /* [N_cap] */

    /* Canonical pi-sorted list of ALL alive slots (maintained for O(1) entry/skip) */
    PiEntry *pi_order;  /* [N_cap] */
    int *slot_to_pirank;/* [N_cap] */
} CanonVamana;

typedef struct {
    int64_t nodes_in_topL_affected;     /* |A_L(x)|: surviving nodes whose exact top-L changed */
    int64_t nodes_with_graph_edge_to_x; /* actual graph in-degree of x before delete */
    int64_t nodes_adj_changed;          /* surviving nodes whose N(p) actually changed */
    int64_t edges_touched;              /* sum of |N_old(p)| + |N_new(p)| for affected nodes */
    int64_t scans_performed;            /* number of full-dataset refill scans triggered */
    double wall_ms;                     /* wall-clock ms for this delete */
    double scan_ms;                     /* time spent in exact refill scan */
    double prune_ms;                    /* time spent in RobustPrune + reverse updates */
} DeleteStats;

/* =========================================================================
 * Min-heap of size K for fast top-K extraction from GEMM approximate dot row
 * ========================================================================= */
typedef struct {
    float val;
    int idx;
} HeapItem;

static inline void minheap_sift_down(HeapItem *h, int k, int i) {
    while (1) {
        int l = 2 * i + 1;
        int r = l + 1;
        int smallest = i;
        if (l < k && h[l].val < h[smallest].val) smallest = l;
        if (r < k && h[r].val < h[smallest].val) smallest = r;
        if (smallest == i) break;
        HeapItem tmp = h[i]; h[i] = h[smallest]; h[smallest] = tmp;
        i = smallest;
    }
}

/* =========================================================================
 * Canonical RobustPrune for vertex p using exact top-L candidates in C_L(p)
 * Stores N(p) sorted in canonical pi-order!
 * ========================================================================= */
static void canonical_robust_prune_slot(CanonVamana *cv, int p) {
    int L_use = cv->topL_len[p];
    if (L_use > cv->L) L_use = cv->L;
    const int *cslots = cv->topL_slots + (size_t)p * cv->L_buf;
    const float *cdists = cv->topL_dists + (size_t)p * cv->L_buf;

    uint8_t pruned[2048];
    if (L_use > 2048) L_use = 2048;
    memset(pruned, 0, (size_t)L_use);

    int out_slots[256];
    int out_deg = 0;
    int R = cv->R;
    int dim = cv->dim;
    float alpha2 = cv->alpha * cv->alpha;
    const float *vecs = cv->vecs;

    for (int i = 0; i < L_use && out_deg < R; i++) {
        if (pruned[i]) continue;
        int pstar = cslots[i];
        out_slots[out_deg++] = pstar;
        const float *vpstar = vecs + (size_t)pstar * dim;
        for (int j = i + 1; j < L_use; j++) {
            if (pruned[j]) continue;
            float d_star_j = canon_sqdist(vpstar, vecs + (size_t)cslots[j] * dim, dim);
            if (alpha2 * d_star_j <= cdists[j]) {
                pruned[j] = 1;
            }
        }
    }

    /* Optional canonical pi-skip long-range edges (strictly function of (P, K)) */
    if (cv->skip_r > 0 && cv->N_alive > 1) {
        /* Deterministic power-of-2 stride successors in canonical pi-order */
        int pr = cv->slot_to_pirank[p];
        int na = cv->N_alive;
        int stride = 1;
        for (int s = 0; s < cv->skip_r; s++) {
            /* Spread strides across [1 .. na-1] deterministically */
            int step = (int)((int64_t)stride * (na / (1 << (cv->skip_r > 12 ? 12 : cv->skip_r)) + 1));
            if (step < stride) step = stride;
            int target_rank = (pr + step) % na;
            int target_slot = cv->pi_order[target_rank].slot;
            if (target_slot != p) {
                int dup = 0;
                for (int k = 0; k < out_deg; k++) {
                    if (out_slots[k] == target_slot) { dup = 1; break; }
                }
                if (!dup && out_deg < cv->R_tot) {
                    out_slots[out_deg++] = target_slot;
                }
            }
            stride *= 2;
            if (stride >= na) stride = (stride % (na - 1)) + 1;
        }
    }

    /* Sort N(p) strictly in canonical pi-order */
    PiEntry pe[256];
    for (int i = 0; i < out_deg; i++) {
        int s = out_slots[i];
        pe[i].slot = s;
        pe[i].pi = cv->pis[s];
        pe[i].ext_id = cv->ext_ids[s];
    }
    qsort(pe, (size_t)out_deg, sizeof(PiEntry), cmp_pi_entry);

    int *adj_row = cv->adj + (size_t)p * cv->R_tot;
    for (int i = 0; i < out_deg; i++) adj_row[i] = pe[i].slot;
    cv->deg[p] = out_deg;
}

/* =========================================================================
 * Canonical Entry Point Recomputation
 * ========================================================================= */
static void update_canonical_pi_order(CanonVamana *cv) {
    int k = 0;
    for (int i = 0; i < cv->N_cap; i++) {
        if (cv->alive[i]) {
            cv->pi_order[k].slot = i;
            cv->pi_order[k].pi = cv->pis[i];
            cv->pi_order[k].ext_id = cv->ext_ids[i];
            k++;
        }
    }
    qsort(cv->pi_order, (size_t)k, sizeof(PiEntry), cmp_pi_entry);
    for (int i = 0; i < k; i++) {
        cv->slot_to_pirank[cv->pi_order[i].slot] = i;
    }
}

typedef struct {
    const CanonVamana *cv;
    const float *mu;
    int tid, n_threads;
    Cand best;
    int has_best;
} MedoidArg;

static void *medoid_worker(void *arg) {
    MedoidArg *a = (MedoidArg *)arg;
    const CanonVamana *cv = a->cv;
    int N = cv->N_cap;
    int start = (int)((int64_t)N * a->tid / a->n_threads);
    int end   = (int)((int64_t)N * (a->tid + 1) / a->n_threads);
    a->has_best = 0;
    for (int i = start; i < end; i++) {
        if (!cv->alive[i]) continue;
        float d2 = canon_sqdist(cv->vecs + (size_t)i * cv->dim, a->mu, cv->dim);
        Cand c = { i, d2, cv->pis[i], cv->ext_ids[i] };
        if (!a->has_best || cand_less(&c, &a->best)) {
            a->best = c;
            a->has_best = 1;
        }
    }
    return NULL;
}

static void update_canonical_entries(CanonVamana *cv) {
    if (cv->N_alive <= 0) {
        cv->entry_count = 0;
        return;
    }
    if (cv->entry_mode == 1) {
        /* Top-E smallest pi(p) among alive points — O(1) from pi_order! */
        int ec = cv->entry_count;
        if (ec > cv->N_alive) ec = cv->N_alive;
        for (int i = 0; i < ec; i++) cv->entries[i] = cv->pi_order[i].slot;
        cv->entry_count = ec;
        return;
    }
    /* entry_mode == 0: Exact order-independent fixed-point centroid medoid */
    float *mu = (float *)malloc((size_t)cv->dim * sizeof(float));
    double norm2 = 0.0;
    double inv_scale = 1.0 / (1073741824.0 * (double)cv->N_alive);
    for (int k = 0; k < cv->dim; k++) {
        double v = (double)cv->centroid_fp[k] * inv_scale;
        norm2 += v * v;
    }
    double inv_n = (norm2 > 1e-24) ? (1.0 / sqrt(norm2)) : 1.0;
    for (int k = 0; k < cv->dim; k++) {
        double v = (double)cv->centroid_fp[k] * inv_scale * inv_n;
        mu[k] = (float)v;
    }

    int nt = cv->n_threads;
    if (cv->N_cap < 4096) nt = 1;
    pthread_t th[32];
    MedoidArg args[32];
    for (int t = 0; t < nt; t++) {
        args[t].cv = cv;
        args[t].mu = mu;
        args[t].tid = t;
        args[t].n_threads = nt;
        if (nt > 1) pthread_create(&th[t], NULL, medoid_worker, &args[t]);
        else medoid_worker(&args[t]);
    }
    Cand global_best = { -1, 1e30f, UINT64_MAX, UINT64_MAX };
    int has_any = 0;
    for (int t = 0; t < nt; t++) {
        if (nt > 1) pthread_join(th[t], NULL);
        if (args[t].has_best && (!has_any || cand_less(&args[t].best, &global_best))) {
            global_best = args[t].best;
            has_any = 1;
        }
    }
    free(mu);
    cv->entry_count = 1;
    cv->entries[0] = global_best.slot;
}

/* =========================================================================
 * Parallel Exact Top-(L+slack) Extraction from GEMM Tile
 * Guarantees 100% bit-exact agreement with canon_sqdist!
 * ========================================================================= */
typedef struct {
    CanonVamana *cv;
    const float *tile_dots; /* [B x N_alive_packed] */
    const int *row_slots;   /* [B] */
    const int *col_slots;   /* [N_cols] */
    int B;
    int N_cols;
    int tid, n_threads;
    float margin;           /* conservative GEMM-vs-NEON error margin */
} TileTopKArg;

static void *tile_topk_worker(void *arg) {
    TileTopKArg *a = (TileTopKArg *)arg;
    CanonVamana *cv = a->cv;
    int B = a->B;
    int N_cols = a->N_cols;
    int K = cv->L_buf;
    if (K > cv->N_alive - 1) K = cv->N_alive - 1;
    int dim = cv->dim;
    const float *vecs = cv->vecs;

    int start = (B * a->tid) / a->n_threads;
    int end   = (B * (a->tid + 1)) / a->n_threads;

    HeapItem *heap = (HeapItem *)malloc((size_t)(K + 1) * sizeof(HeapItem));
    int cand_cap = K + 512;
    Cand *cands = (Cand *)malloc((size_t)cand_cap * sizeof(Cand));

    for (int r = start; r < end; r++) {
        int p = a->row_slots[r];
        const float *dots = a->tile_dots + (size_t)r * N_cols;
        int hsz = 0;
        for (int c = 0; c < N_cols; c++) {
            int q = a->col_slots[c];
            if (q == p || !cv->alive[q]) continue;
            float v = dots[c];
            if (hsz < K) {
                heap[hsz].val = v;
                heap[hsz].idx = q;
                hsz++;
                if (hsz == K) {
                    for (int i = K / 2 - 1; i >= 0; i--) minheap_sift_down(heap, K, i);
                }
            } else if (v > heap[0].val) {
                heap[0].val = v;
                heap[0].idx = q;
                minheap_sift_down(heap, K, 0);
            }
        }
        float tau = (hsz == K) ? (heap[0].val - a->margin) : -1e30f;

        /* Exact re-scoring pass using canonical NEON canon_sqdist */
        int nc = 0;
        const float *vp = vecs + (size_t)p * dim;
        for (int c = 0; c < N_cols; c++) {
            if (dots[c] < tau) continue;
            int q = a->col_slots[c];
            if (q == p || !cv->alive[q]) continue;
            if (nc == cand_cap) {
                cand_cap *= 2;
                cands = (Cand *)realloc(cands, (size_t)cand_cap * sizeof(Cand));
            }
            cands[nc].slot = q;
            cands[nc].dist = canon_sqdist(vp, vecs + (size_t)q * dim, dim);
            cands[nc].pi = cv->pis[q];
            cands[nc].ext_id = cv->ext_ids[q];
            nc++;
        }

        qsort(cands, (size_t)nc, sizeof(Cand), cmp_cand_qsort);
        int keep = (nc < K) ? nc : K;
        int *out_s = cv->topL_slots + (size_t)p * cv->L_buf;
        float *out_d = cv->topL_dists + (size_t)p * cv->L_buf;
        for (int i = 0; i < keep; i++) {
            out_s[i] = cands[i].slot;
            out_d[i] = cands[i].dist;
        }
        cv->topL_len[p] = keep;
    }

    free(heap);
    free(cands);
    return NULL;
}

typedef struct {
    CanonVamana *cv;
    const int *slots;
    int count;
    int tid, n_threads;
} PruneWorkerArg;

static void *prune_worker(void *arg) {
    PruneWorkerArg *a = (PruneWorkerArg *)arg;
    int start = (a->count * a->tid) / a->n_threads;
    int end   = (a->count * (a->tid + 1)) / a->n_threads;
    for (int i = start; i < end; i++) {
        canonical_robust_prune_slot(a->cv, a->slots[i]);
    }
    return NULL;
}

/* =========================================================================
 * Build Canonical Vamana from scratch on (vecs, ext_ids, N)
 * ========================================================================= */
CanonVamana *canon_vamana_build(
    const float *vecs,
    const uint64_t *ext_ids,
    int N,
    int dim,
    int R,
    int L,
    float alpha,
    int slack,
    int skip_r,
    int entry_mode,
    int entry_count,
    uint64_t key0,
    uint64_t key1,
    int n_threads,
    double *build_ms_out
) {
    double t0 = now_ms();
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 32) n_threads = 32;

    CanonVamana *cv = (CanonVamana *)calloc(1, sizeof(CanonVamana));
    cv->N_cap = N;
    cv->N_alive = N;
    cv->dim = dim;
    cv->R = R;
    cv->skip_r = skip_r;
    cv->R_tot = R + skip_r;
    cv->L = L;
    cv->slack = slack;
    cv->L_buf = L + slack;
    cv->alpha = alpha;
    cv->key0 = key0;
    cv->key1 = key1;
    cv->entry_mode = entry_mode;
    cv->entry_count = (entry_mode == 0) ? 1 : (entry_count < 1 ? 1 : (entry_count > 32 ? 32 : entry_count));
    cv->n_threads = n_threads;

    cv->vecs = (float *)aligned_alloc(64, ((size_t)N * dim * sizeof(float) + 63) & ~(size_t)63);
    memcpy(cv->vecs, vecs, (size_t)N * dim * sizeof(float));
    cv->ext_ids = (uint64_t *)malloc((size_t)N * sizeof(uint64_t));
    memcpy(cv->ext_ids, ext_ids, (size_t)N * sizeof(uint64_t));
    cv->pis = (uint64_t *)malloc((size_t)N * sizeof(uint64_t));
    cv->alive = (uint8_t *)malloc((size_t)N);
    memset(cv->alive, 1, (size_t)N);
    cv->centroid_fp = (int64_t *)calloc((size_t)dim, sizeof(int64_t));

    for (int i = 0; i < N; i++) {
        cv->pis[i] = siphash24_u64(key0, key1, ext_ids[i]);
        const float *v = cv->vecs + (size_t)i * dim;
        for (int k = 0; k < dim; k++) {
            cv->centroid_fp[k] += (int64_t)llround((double)v[k] * 1073741824.0);
        }
    }

    cv->topL_slots = (int *)malloc((size_t)N * cv->L_buf * sizeof(int));
    cv->topL_dists = (float *)malloc((size_t)N * cv->L_buf * sizeof(float));
    cv->topL_len   = (int *)calloc((size_t)N, sizeof(int));
    cv->rev_pool   = (IntVec *)calloc((size_t)N, sizeof(IntVec));
    cv->adj        = (int *)malloc((size_t)N * cv->R_tot * sizeof(int));
    cv->deg        = (int *)calloc((size_t)N, sizeof(int));
    cv->pi_order   = (PiEntry *)malloc((size_t)N * sizeof(PiEntry));
    cv->slot_to_pirank = (int *)malloc((size_t)N * sizeof(int));

    update_canonical_pi_order(cv);
    update_canonical_entries(cv);

    /* Compute exact top-(L+slack) for all N points using tiled Accelerate SGEMM + exact NEON re-rank */
    int B = (N >= 20000) ? 512 : 256;
    if (B > N) B = N;
    float *tile_dots = (float *)aligned_alloc(64, ((size_t)B * N * sizeof(float) + 63) & ~(size_t)63);
    int *all_slots = (int *)malloc((size_t)N * sizeof(int));
    for (int i = 0; i < N; i++) all_slots[i] = i;

    for (int off = 0; off < N; off += B) {
        int curB = (off + B <= N) ? B : (N - off);
        cblas_sgemm(
            CblasRowMajor, CblasNoTrans, CblasTrans,
            curB, N, dim,
            1.0f,
            cv->vecs + (size_t)off * dim, dim,
            cv->vecs, dim,
            0.0f,
            tile_dots, N
        );
        int nt = n_threads;
        if (curB < nt) nt = curB;
        pthread_t th[32];
        TileTopKArg targs[32];
        for (int t = 0; t < nt; t++) {
            targs[t].cv = cv;
            targs[t].tile_dots = tile_dots;
            targs[t].row_slots = all_slots + off;
            targs[t].col_slots = all_slots;
            targs[t].B = curB;
            targs[t].N_cols = N;
            targs[t].tid = t;
            targs[t].n_threads = nt;
            targs[t].margin = 5e-4f; /* >100x larger than max unit-vector SGEMM vs NEON diff (~2e-6) */
            if (nt > 1) pthread_create(&th[t], NULL, tile_topk_worker, &targs[t]);
            else tile_topk_worker(&targs[t]);
        }
        for (int t = 0; t < nt; t++) {
            if (nt > 1) pthread_join(th[t], NULL);
        }
    }
    free(tile_dots);

    /* Build reverse pool A_{L+slack}(q) = {p : q in topL[p]} */
    for (int p = 0; p < N; p++) {
        int len = cv->topL_len[p];
        const int *row = cv->topL_slots + (size_t)p * cv->L_buf;
        for (int j = 0; j < len; j++) {
            ivec_push(&cv->rev_pool[row[j]], p);
        }
    }

    /* Run Canonical RobustPrune for all N points in parallel */
    {
        pthread_t th[32];
        PruneWorkerArg pargs[32];
        int nt = n_threads;
        if (N < 256) nt = 1;
        for (int t = 0; t < nt; t++) {
            pargs[t].cv = cv;
            pargs[t].slots = all_slots;
            pargs[t].count = N;
            pargs[t].tid = t;
            pargs[t].n_threads = nt;
            if (nt > 1) pthread_create(&th[t], NULL, prune_worker, &pargs[t]);
            else prune_worker(&pargs[t]);
        }
        for (int t = 0; t < nt; t++) {
            if (nt > 1) pthread_join(th[t], NULL);
        }
    }
    free(all_slots);

    if (build_ms_out) *build_ms_out = now_ms() - t0;
    return cv;
}

void canon_vamana_free(CanonVamana *cv) {
    if (!cv) return;
    if (cv->rev_pool) {
        for (int i = 0; i < cv->N_cap; i++) free(cv->rev_pool[i].data);
        free(cv->rev_pool);
    }
    free(cv->vecs);
    free(cv->ext_ids);
    free(cv->pis);
    free(cv->alive);
    free(cv->centroid_fp);
    free(cv->topL_slots);
    free(cv->topL_dists);
    free(cv->topL_len);
    free(cv->adj);
    free(cv->deg);
    free(cv->pi_order);
    free(cv->slot_to_pirank);
    free(cv);
}

/* =========================================================================
 * Canonical Local Delete Repair (Single Point Delete)
 * ========================================================================= */
typedef struct {
    CanonVamana *cv;
    int p;
    const int *alive_slots;
    int n_alive;
    int tid, n_threads;
    Cand best;
    int has_best;
} SingleScanArg;

static inline int in_slot_list(const int *list, int len, int val) {
    for (int i = 0; i < len; i++) if (list[i] == val) return 1;
    return 0;
}

static void *single_scan_worker(void *arg) {
    SingleScanArg *a = (SingleScanArg *)arg;
    CanonVamana *cv = a->cv;
    int p = a->p;
    const float *vp = cv->vecs + (size_t)p * cv->dim;
    const int *cur_list = cv->topL_slots + (size_t)p * cv->L_buf;
    int cur_len = cv->topL_len[p];
    int dim = cv->dim;

    int start = (int)((int64_t)a->n_alive * a->tid / a->n_threads);
    int end   = (int)((int64_t)a->n_alive * (a->tid + 1) / a->n_threads);
    a->has_best = 0;
    for (int idx = start; idx < end; idx++) {
        int q = a->alive_slots[idx];
        if (q == p) continue;
        float d2 = canon_sqdist(vp, cv->vecs + (size_t)q * dim, dim);
        if (a->has_best && d2 > a->best.dist) continue;
        if (in_slot_list(cur_list, cur_len, q)) continue;
        Cand c = { q, d2, cv->pis[q], cv->ext_ids[q] };
        if (!a->has_best || cand_less(&c, &a->best)) {
            a->best = c;
            a->has_best = 1;
        }
    }
    return NULL;
}

/* Batch exact 1-neighbor refill using GEMM when many nodes need refill */
typedef struct {
    CanonVamana *cv;
    const float *dots;      /* [n_refill x n_alive] */
    const int *refill_slots;/* [n_refill] */
    const int *alive_slots; /* [n_alive] */
    int n_refill;
    int n_alive;
    int tid, n_threads;
    Cand *out_best;         /* [n_refill] */
} BatchRefill1Arg;

static void *batch_refill1_worker(void *arg) {
    BatchRefill1Arg *a = (BatchRefill1Arg *)arg;
    CanonVamana *cv = a->cv;
    int start = (a->n_refill * a->tid) / a->n_threads;
    int end   = (a->n_refill * (a->tid + 1)) / a->n_threads;
    int n_alive = a->n_alive;
    int dim = cv->dim;
    const float *vecs = cv->vecs;

    for (int r = start; r < end; r++) {
        int p = a->refill_slots[r];
        const float *row = a->dots + (size_t)r * n_alive;
        const int *cur_list = cv->topL_slots + (size_t)p * cv->L_buf;
        int cur_len = cv->topL_len[p];

        /* Find approximate maximum dot product among alive q not in {p} U cur_list */
        float best_dot = -1e30f;
        for (int c = 0; c < n_alive; c++) {
            float v = row[c];
            if (v <= best_dot) continue;
            int q = a->alive_slots[c];
            if (!cv->alive[q] || q == p || in_slot_list(cur_list, cur_len, q)) continue;
            best_dot = v;
        }
        float tau = best_dot - 5e-4f;
        Cand best = { -1, 1e30f, UINT64_MAX, UINT64_MAX };
        int has_best = 0;
        const float *vp = vecs + (size_t)p * dim;
        for (int c = 0; c < n_alive; c++) {
            if (row[c] < tau) continue;
            int q = a->alive_slots[c];
            if (!cv->alive[q] || q == p || in_slot_list(cur_list, cur_len, q)) continue;
            float d2 = canon_sqdist(vp, vecs + (size_t)q * dim, dim);
            Cand cand = { q, d2, cv->pis[q], cv->ext_ids[q] };
            if (!has_best || cand_less(&cand, &best)) {
                best = cand;
                has_best = 1;
            }
        }
        a->out_best[r] = best;
    }
    return NULL;
}

void canon_vamana_delete_slot(CanonVamana *cv, int x, DeleteStats *stats_out) {
    double t_start = now_ms();
    DeleteStats st;
    memset(&st, 0, sizeof(st));
    if (x < 0 || x >= cv->N_cap || !cv->alive[x]) {
        if (stats_out) *stats_out = st;
        return;
    }

    /* Count actual graph in-degree of x BEFORE deleting (for diagnostic comparison vs |A_L(x)|) */
    int rev_len = cv->rev_pool[x].len;
    int *rev_copy = (int *)malloc((size_t)(rev_len + 1) * sizeof(int));
    memcpy(rev_copy, cv->rev_pool[x].data, (size_t)rev_len * sizeof(int));

    int *topL_affected = (int *)malloc((size_t)(rev_len + 1) * sizeof(int));
    int n_topL_affected = 0;
    int *need_refill = (int *)malloc((size_t)(rev_len + 1) * sizeof(int));
    int n_need_refill = 0;
    int *old_adj_buf = (int *)malloc((size_t)(rev_len + 1) * cv->R_tot * sizeof(int));
    int *old_deg_buf = (int *)malloc((size_t)(rev_len + 1) * sizeof(int));

    /* 1. Mark x dead and update fixed-point centroid */
    cv->alive[x] = 0;
    cv->N_alive--;
    const float *vx = cv->vecs + (size_t)x * cv->dim;
    for (int k = 0; k < cv->dim; k++) {
        cv->centroid_fp[k] -= (int64_t)llround((double)vx[k] * 1073741824.0);
    }

    /* 2. Remove x from rev_pool[q] for every q in topL[x] */
    {
        int lx = cv->topL_len[x];
        const int *xrow = cv->topL_slots + (size_t)x * cv->L_buf;
        for (int j = 0; j < lx; j++) {
            ivec_remove_swap(&cv->rev_pool[xrow[j]], x);
        }
        cv->topL_len[x] = 0;
        cv->deg[x] = 0;
        cv->rev_pool[x].len = 0;
    }

    /* 3. For every p in rev_pool[x], remove x from topL[p] */
    for (int i = 0; i < rev_len; i++) {
        int p = rev_copy[i];
        if (!cv->alive[p]) continue;

        /* Check if x was in N(p) */
        int dp = cv->deg[p];
        const int *arow = cv->adj + (size_t)p * cv->R_tot;
        for (int k = 0; k < dp; k++) {
            if (arow[k] == x) { st.nodes_with_graph_edge_to_x++; break; }
        }

        int *trow = cv->topL_slots + (size_t)p * cv->L_buf;
        float *drow = cv->topL_dists + (size_t)p * cv->L_buf;
        int len = cv->topL_len[p];
        int pos = -1;
        for (int j = 0; j < len; j++) {
            if (trow[j] == x) { pos = j; break; }
        }
        if (pos < 0) continue;

        /* Shift left */
        for (int j = pos; j < len - 1; j++) {
            trow[j] = trow[j + 1];
            drow[j] = drow[j + 1];
        }
        cv->topL_len[p] = len - 1;

        if (pos < cv->L) {
            /* Exact top-L of p changed! Save old adj to count actual graph changes */
            memcpy(old_adj_buf + (size_t)n_topL_affected * cv->R_tot, arow, (size_t)dp * sizeof(int));
            old_deg_buf[n_topL_affected] = dp;
            topL_affected[n_topL_affected++] = p;
        }

        /* Need exact refill if topL_len[p] dropped below L (always true when slack==0!) */
        int target_min = (cv->N_alive - 1 < cv->L) ? (cv->N_alive - 1) : cv->L;
        if (cv->topL_len[p] < target_min) {
            need_refill[n_need_refill++] = p;
        }
    }
    st.nodes_in_topL_affected = n_topL_affected;

    /* 4. Exact refill scan for all nodes in need_refill */
    double t_scan0 = now_ms();
    if (n_need_refill > 0) {
        st.scans_performed = n_need_refill;
        int n_alive = cv->N_alive;
        int *alive_slots = (int *)malloc((size_t)n_alive * sizeof(int));
        int k = 0;
        for (int i = 0; i < cv->N_cap; i++) if (cv->alive[i]) alive_slots[k++] = i;

        if (cv->slack == 0) {
            /* Each node in need_refill needs EXACTLY 1 new neighbor! */
            if (n_need_refill >= 8) {
                /* Use cv->vecs directly (zero 307MB copy!), filter !alive in worker */
                int dim = cv->dim;
                int N_cap = cv->N_cap;
                float *Qmat = (float *)aligned_alloc(64, ((size_t)n_need_refill * dim * sizeof(float) + 63) & ~(size_t)63);
                for (int r = 0; r < n_need_refill; r++) {
                    memcpy(Qmat + (size_t)r * dim, cv->vecs + (size_t)need_refill[r] * dim, (size_t)dim * sizeof(float));
                }
                int *all_cap_slots = (int *)malloc((size_t)N_cap * sizeof(int));
                for (int c = 0; c < N_cap; c++) all_cap_slots[c] = c;

                /* Process in chunks of 512 rows to keep RAM bounded even on huge hubs */
                int chunk = 512;
                if (chunk > n_need_refill) chunk = n_need_refill;
                float *dots = (float *)aligned_alloc(64, ((size_t)chunk * N_cap * sizeof(float) + 63) & ~(size_t)63);
                Cand *bests = (Cand *)malloc((size_t)n_need_refill * sizeof(Cand));

                for (int off = 0; off < n_need_refill; off += chunk) {
                    int cur = (off + chunk <= n_need_refill) ? chunk : (n_need_refill - off);
                    cblas_sgemm(
                        CblasRowMajor, CblasNoTrans, CblasTrans,
                        cur, N_cap, dim,
                        1.0f,
                        Qmat + (size_t)off * dim, dim,
                        cv->vecs, dim,
                        0.0f,
                        dots, N_cap
                    );
                    int nt = cv->n_threads;
                    if (cur < nt) nt = cur;
                    pthread_t th[32];
                    BatchRefill1Arg bargs[32];
                    for (int t = 0; t < nt; t++) {
                        bargs[t].cv = cv;
                        bargs[t].dots = dots;
                        bargs[t].refill_slots = need_refill + off;
                        bargs[t].alive_slots = all_cap_slots;
                        bargs[t].n_refill = cur;
                        bargs[t].n_alive = N_cap;
                        bargs[t].tid = t;
                        bargs[t].n_threads = nt;
                        bargs[t].out_best = bests + off;
                        if (nt > 1) pthread_create(&th[t], NULL, batch_refill1_worker, &bargs[t]);
                        else batch_refill1_worker(&bargs[t]);
                    }
                    for (int t = 0; t < nt; t++) {
                        if (nt > 1) pthread_join(th[t], NULL);
                    }
                }
                for (int r = 0; r < n_need_refill; r++) {
                    int p = need_refill[r];
                    Cand best = bests[r];
                    if (best.slot >= 0) {
                        int len = cv->topL_len[p];
                        cv->topL_slots[(size_t)p * cv->L_buf + len] = best.slot;
                        cv->topL_dists[(size_t)p * cv->L_buf + len] = best.dist;
                        cv->topL_len[p] = len + 1;
                        ivec_push(&cv->rev_pool[best.slot], p);
                    }
                }
                free(bests);
                free(dots);
                free(all_cap_slots);
                free(Qmat);
            } else {
                /* Small fanout (<8): direct 14-core exact NEON scan */
                for (int r = 0; r < n_need_refill; r++) {
                    int p = need_refill[r];
                    int nt = cv->n_threads;
                    if (n_alive < 2048) nt = 1;
                    pthread_t th[32];
                    SingleScanArg sargs[32];
                    for (int t = 0; t < nt; t++) {
                        sargs[t].cv = cv;
                        sargs[t].p = p;
                        sargs[t].alive_slots = alive_slots;
                        sargs[t].n_alive = n_alive;
                        sargs[t].tid = t;
                        sargs[t].n_threads = nt;
                        if (nt > 1) pthread_create(&th[t], NULL, single_scan_worker, &sargs[t]);
                        else single_scan_worker(&sargs[t]);
                    }
                    Cand best = { -1, 1e30f, UINT64_MAX, UINT64_MAX };
                    int has_best = 0;
                    for (int t = 0; t < nt; t++) {
                        if (nt > 1) pthread_join(th[t], NULL);
                        if (sargs[t].has_best && (!has_best || cand_less(&sargs[t].best, &best))) {
                            best = sargs[t].best;
                            has_best = 1;
                        }
                    }
                    if (has_best) {
                        int len = cv->topL_len[p];
                        cv->topL_slots[(size_t)p * cv->L_buf + len] = best.slot;
                        cv->topL_dists[(size_t)p * cv->L_buf + len] = best.dist;
                        cv->topL_len[p] = len + 1;
                        ivec_push(&cv->rev_pool[best.slot], p);
                    }
                }
            }
        } else {
            /* slack > 0: Refill entire top-(L+slack) list for any node whose slack buffer emptied */
            int dim = cv->dim;
            int N_cap = cv->N_cap;
            /* First remove old reverse links for need_refill nodes */
            for (int r = 0; r < n_need_refill; r++) {
                int p = need_refill[r];
                int oldl = cv->topL_len[p];
                const int *orow = cv->topL_slots + (size_t)p * cv->L_buf;
                for (int j = 0; j < oldl; j++) ivec_remove_swap(&cv->rev_pool[orow[j]], p);
            }
            float *Qmat = (float *)aligned_alloc(64, ((size_t)n_need_refill * dim * sizeof(float) + 63) & ~(size_t)63);
            for (int r = 0; r < n_need_refill; r++) {
                memcpy(Qmat + (size_t)r * dim, cv->vecs + (size_t)need_refill[r] * dim, (size_t)dim * sizeof(float));
            }
            int *all_cap_slots = (int *)malloc((size_t)N_cap * sizeof(int));
            for (int c = 0; c < N_cap; c++) all_cap_slots[c] = c;
            int chunk = (n_need_refill < 512) ? n_need_refill : 512;
            float *dots = (float *)aligned_alloc(64, ((size_t)chunk * N_cap * sizeof(float) + 63) & ~(size_t)63);
            for (int off = 0; off < n_need_refill; off += chunk) {
                int cur = (off + chunk <= n_need_refill) ? chunk : (n_need_refill - off);
                cblas_sgemm(
                    CblasRowMajor, CblasNoTrans, CblasTrans,
                    cur, N_cap, dim, 1.0f,
                    Qmat + (size_t)off * dim, dim, cv->vecs, dim, 0.0f, dots, N_cap
                );
                int nt = cv->n_threads;
                if (cur < nt) nt = cur;
                pthread_t th[32];
                TileTopKArg targs[32];
                for (int t = 0; t < nt; t++) {
                    targs[t].cv = cv;
                    targs[t].tile_dots = dots;
                    targs[t].row_slots = need_refill + off;
                    targs[t].col_slots = all_cap_slots;
                    targs[t].B = cur;
                    targs[t].N_cols = N_cap;
                    targs[t].tid = t;
                    targs[t].n_threads = nt;
                    targs[t].margin = 5e-4f;
                    if (nt > 1) pthread_create(&th[t], NULL, tile_topk_worker, &targs[t]);
                    else tile_topk_worker(&targs[t]);
                }
                for (int t = 0; t < nt; t++) if (nt > 1) pthread_join(th[t], NULL);
            }
            for (int r = 0; r < n_need_refill; r++) {
                int p = need_refill[r];
                int nl = cv->topL_len[p];
                const int *nrow = cv->topL_slots + (size_t)p * cv->L_buf;
                for (int j = 0; j < nl; j++) ivec_push(&cv->rev_pool[nrow[j]], p);
            }
            free(dots); free(all_cap_slots); free(Qmat);
        }
        free(alive_slots);
    }
    double t_scan1 = now_ms();
    st.scan_ms = t_scan1 - t_scan0;

    /* 5. Update canonical pi_order & entries if needed (must happen before skip_r prune!) */
    int old_rank = cv->slot_to_pirank[x];
    int pi_changed_for_skip = (cv->skip_r > 0);
    if (cv->entry_mode == 1 || pi_changed_for_skip) {
        /* Remove x from pi_order in O(N_alive) memmove (for N=100k, memmove of 2.4MB is ~0.15ms!) */
        int tail = cv->N_alive - old_rank;
        if (tail > 0) {
            memmove(cv->pi_order + old_rank, cv->pi_order + old_rank + 1, (size_t)tail * sizeof(PiEntry));
            for (int i = old_rank; i < cv->N_alive; i++) {
                cv->slot_to_pirank[cv->pi_order[i].slot] = i;
            }
        }
        cv->slot_to_pirank[x] = -1;
    }
    if (cv->entry_mode == 1) {
        /* Only update entries if x was among top-E pi-min */
        if (old_rank < cv->entry_count) update_canonical_entries(cv);
    } else {
        update_canonical_entries(cv);
    }

    /* 6. Re-run Canonical RobustPrune for every node in topL_affected */
    if (cv->skip_r > 0) {
        /* If skip_r > 0, global pi_order shifts affect skip edges too -> rebuild all skip edges if enabled */
        int *all_alive = (int *)malloc((size_t)cv->N_alive * sizeof(int));
        for (int i = 0; i < cv->N_alive; i++) all_alive[i] = cv->pi_order[i].slot;
        int nt = cv->n_threads;
        pthread_t th[32];
        PruneWorkerArg pargs[32];
        for (int t = 0; t < nt; t++) {
            pargs[t].cv = cv; pargs[t].slots = all_alive; pargs[t].count = cv->N_alive;
            pargs[t].tid = t; pargs[t].n_threads = nt;
            if (nt > 1) pthread_create(&th[t], NULL, prune_worker, &pargs[t]);
            else prune_worker(&pargs[t]);
        }
        for (int t = 0; t < nt; t++) if (nt > 1) pthread_join(th[t], NULL);
        free(all_alive);
    } else if (n_topL_affected > 0) {
        int nt = cv->n_threads;
        if (n_topL_affected < 16) nt = 1;
        else if (n_topL_affected < nt) nt = n_topL_affected;
        pthread_t th[32];
        PruneWorkerArg pargs[32];
        for (int t = 0; t < nt; t++) {
            pargs[t].cv = cv;
            pargs[t].slots = topL_affected;
            pargs[t].count = n_topL_affected;
            pargs[t].tid = t;
            pargs[t].n_threads = nt;
            if (nt > 1) pthread_create(&th[t], NULL, prune_worker, &pargs[t]);
            else prune_worker(&pargs[t]);
        }
        for (int t = 0; t < nt; t++) if (nt > 1) pthread_join(th[t], NULL);
    }

    /* Count edges touched and actual adjacency list changes */
    for (int i = 0; i < n_topL_affected; i++) {
        int p = topL_affected[i];
        int nd = cv->deg[p];
        int od = old_deg_buf[i];
        st.edges_touched += od + nd;
        int changed = (nd != od);
        if (!changed) {
            const int *old_a = old_adj_buf + (size_t)i * cv->R_tot;
            const int *new_a = cv->adj + (size_t)p * cv->R_tot;
            for (int k = 0; k < nd; k++) {
                if (old_a[k] != new_a[k]) { changed = 1; break; }
            }
        }
        if (changed) st.nodes_adj_changed++;
    }

    double t_end = now_ms();
    st.prune_ms = t_end - t_scan1;
    st.wall_ms = t_end - t_start;

    free(rev_copy);
    free(topL_affected);
    free(need_refill);
    free(old_adj_buf);
    free(old_deg_buf);
    if (stats_out) *stats_out = st;
}

/* =========================================================================
 * Canonical Serialization & SHA-256 Digest
 * mode = 0: Serialized Canonical Graph G_pi(P) (header + entries + vertices + vectors + pi-sorted N(p))
 * mode = 1: Full-State Strong-HI Digest (G_pi(P) + C_L(p) + canonical pi-sorted A_L(p))
 * ========================================================================= */
void canon_vamana_sha256(CanonVamana *cv, int full_state_mode, char hex_out[65]) {
    /* Ensure pi_order is up to date (always true, but enforce) */
    update_canonical_pi_order(cv);

    Sha256Ctx ctx;
    sha256_init(&ctx);

    uint32_t magic = full_state_mode ? 0x43564653u : 0x43564750u;
    uint32_t hdr[7] = {
        magic,
        (uint32_t)cv->N_alive,
        (uint32_t)cv->dim,
        (uint32_t)cv->R,
        (uint32_t)cv->L,
        (uint32_t)cv->skip_r,
        (uint32_t)cv->entry_count
    };
    sha256_update(&ctx, hdr, sizeof(hdr));
    sha256_update(&ctx, &cv->alpha, sizeof(float));

    /* Canonical entry point external IDs */
    for (int i = 0; i < cv->entry_count; i++) {
        uint64_t eid = cv->ext_ids[cv->entries[i]];
        sha256_update(&ctx, &eid, sizeof(uint64_t));
    }

    /* Vertices strictly in canonical pi-order */
    for (int r = 0; r < cv->N_alive; r++) {
        int s = cv->pi_order[r].slot;
        uint64_t eid = cv->ext_ids[s];
        uint64_t pi  = cv->pis[s];
        uint32_t d   = (uint32_t)cv->deg[s];
        sha256_update(&ctx, &eid, sizeof(uint64_t));
        sha256_update(&ctx, &pi, sizeof(uint64_t));
        sha256_update(&ctx, cv->vecs + (size_t)s * cv->dim, (size_t)cv->dim * sizeof(float));
        sha256_update(&ctx, &d, sizeof(uint32_t));
        const int *arow = cv->adj + (size_t)s * cv->R_tot;
        for (uint32_t k = 0; k < d; k++) {
            uint64_t neid = cv->ext_ids[arow[k]];
            sha256_update(&ctx, &neid, sizeof(uint64_t));
        }

        if (full_state_mode) {
            /* Include exact C_L(s) */
            uint32_t clen = (uint32_t)(cv->topL_len[s] < cv->L ? cv->topL_len[s] : cv->L);
            sha256_update(&ctx, &clen, sizeof(uint32_t));
            const int *trow = cv->topL_slots + (size_t)s * cv->L_buf;
            const float *drow = cv->topL_dists + (size_t)s * cv->L_buf;
            for (uint32_t k = 0; k < clen; k++) {
                uint64_t ceid = cv->ext_ids[trow[k]];
                sha256_update(&ctx, &ceid, sizeof(uint64_t));
                sha256_update(&ctx, &drow[k], sizeof(float));
            }
            /* Include canonical pi-sorted A_L(s) */
            int rlen = cv->rev_pool[s].len;
            PiEntry *re = (PiEntry *)malloc((size_t)(rlen + 1) * sizeof(PiEntry));
            int rc = 0;
            for (int j = 0; j < rlen; j++) {
                int p = cv->rev_pool[s].data[j];
                if (!cv->alive[p]) continue;
                /* Include if s is in exact top-L of p */
                int pl = cv->topL_len[p] < cv->L ? cv->topL_len[p] : cv->L;
                const int *prow = cv->topL_slots + (size_t)p * cv->L_buf;
                int found = 0;
                for (int u = 0; u < pl; u++) if (prow[u] == s) { found = 1; break; }
                if (found) {
                    re[rc].slot = p;
                    re[rc].pi = cv->pis[p];
                    re[rc].ext_id = cv->ext_ids[p];
                    rc++;
                }
            }
            qsort(re, (size_t)rc, sizeof(PiEntry), cmp_pi_entry);
            uint32_t rc32 = (uint32_t)rc;
            sha256_update(&ctx, &rc32, sizeof(uint32_t));
            for (int j = 0; j < rc; j++) {
                sha256_update(&ctx, &re[j].ext_id, sizeof(uint64_t));
            }
            free(re);
        }
    }

    uint8_t digest[32];
    sha256_final(&ctx, digest);
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 32; i++) {
        hex_out[i*2] = HEX[digest[i] >> 4];
        hex_out[i*2+1] = HEX[digest[i] & 0xF];
    }
    hex_out[64] = '\0';
}

/* =========================================================================
 * Query Engine: Beam/GreedySearch on any directed graph (adj, deg, entries)
 * ========================================================================= */
typedef struct {
    int slot;
    float dist;
    uint8_t expanded;
} BeamItem;

static void graph_beam_search_single(
    int N_cap, int dim, int R_stride,
    const float *vecs, const uint8_t *alive,
    const int *adj, const int *deg,
    const int *entries, int entry_count,
    const float *query, int k, int ef_search,
    uint32_t *visited, uint32_t stamp,
    int *out_slots, int *out_dist_evals
) {
    if (ef_search < k) ef_search = k;
    if (ef_search > 2048) ef_search = 2048;
    BeamItem beam[2048];
    int nb = 0;
    int evals = 0;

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
        while (pos > 0 && beam[pos - 1].dist > d) {
            beam[pos] = beam[pos - 1];
            pos--;
        }
        beam[pos].slot = s;
        beam[pos].dist = d;
        beam[pos].expanded = 0;
    }

    while (1) {
        int pick = -1;
        for (int i = 0; i < nb; i++) {
            if (!beam[i].expanded) { pick = i; break; }
        }
        if (pick < 0) break;
        beam[pick].expanded = 1;
        int u = beam[pick].slot;
        int du = deg[u];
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
                while (pos > 0 && beam[pos - 1].dist > dv) {
                    beam[pos] = beam[pos - 1];
                    pos--;
                }
                beam[pos].slot = v;
                beam[pos].dist = dv;
                beam[pos].expanded = 0;
            }
        }
    }

    int out_n = (nb < k) ? nb : k;
    for (int i = 0; i < out_n; i++) out_slots[i] = beam[i].slot;
    for (int i = out_n; i < k; i++) out_slots[i] = -1;
    if (out_dist_evals) *out_dist_evals = evals;
}

void canon_vamana_search_batch(
    const CanonVamana *cv,
    const float *queries,
    int n_queries,
    int k,
    int ef_search,
    uint64_t *out_ext_ids,  /* [n_queries * k] */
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
        graph_beam_search_single(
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

/* Diagnostics: get in-degree of every slot (both graph in-degree and top-L reverse count) */
void canon_vamana_get_degrees(
    const CanonVamana *cv,
    int *out_deg_arr,       /* [N_cap] */
    int *in_deg_graph_arr,  /* [N_cap] */
    int *in_deg_topL_arr    /* [N_cap] */
) {
    memset(in_deg_graph_arr, 0, (size_t)cv->N_cap * sizeof(int));
    memset(in_deg_topL_arr, 0, (size_t)cv->N_cap * sizeof(int));
    for (int i = 0; i < cv->N_cap; i++) {
        out_deg_arr[i] = cv->alive[i] ? cv->deg[i] : 0;
        if (!cv->alive[i]) continue;
        const int *arow = cv->adj + (size_t)i * cv->R_tot;
        for (int k = 0; k < cv->deg[i]; k++) {
            in_deg_graph_arr[arow[k]]++;
        }
        int tl = cv->topL_len[i] < cv->L ? cv->topL_len[i] : cv->L;
        const int *trow = cv->topL_slots + (size_t)i * cv->L_buf;
        for (int k = 0; k < tl; k++) {
            in_deg_topL_arr[trow[k]]++;
        }
    }
}

/* Export adjacency list for REVENANT audit */
void canon_vamana_export_graph(
    const CanonVamana *cv,
    int *adj_out,      /* [N_cap * R_tot] */
    int *deg_out,      /* [N_cap] */
    uint8_t *alive_out /* [N_cap] */
) {
    memcpy(adj_out, cv->adj, (size_t)cv->N_cap * cv->R_tot * sizeof(int));
    memcpy(deg_out, cv->deg, (size_t)cv->N_cap * sizeof(int));
    memcpy(alive_out, cv->alive, (size_t)cv->N_cap);
}

/* =========================================================================
 * Standard 2-Pass DiskANN Vamana Baseline + FreshDiskANN In-Place Delete Repair
 * ========================================================================= */
typedef struct {
    int N_cap;
    int N_alive;
    int dim;
    int R;
    int L;
    float alpha;
    int medoid;
    float *vecs;
    uint64_t *ext_ids;
    uint8_t *alive;
    int *adj;        /* [N_cap * R] */
    int *deg;        /* [N_cap] */
    IntVec *rev_adj; /* [N_cap]: incoming graph edges for fast O(in_deg) FreshDiskANN repair */
} StdVamana;

static int std_greedy_search_visited(
    const StdVamana *sv, int target, int L,
    int *vis_out, int max_vis, uint32_t *seen, uint32_t stamp
) {
    BeamItem best[512];
    if (L > 512) L = 512;
    int nb = 0, nv = 0;
    const float *vt = sv->vecs + (size_t)target * sv->dim;

    float d0 = canon_sqdist(vt, sv->vecs + (size_t)sv->medoid * sv->dim, sv->dim);
    best[nb++] = (BeamItem){ sv->medoid, d0, 0 };
    seen[sv->medoid] = stamp;

    while (1) {
        int pick = -1;
        for (int i = 0; i < nb; i++) if (!best[i].expanded) { pick = i; break; }
        if (pick < 0) break;
        best[pick].expanded = 1;
        int u = best[pick].slot;
        if (nv < max_vis) vis_out[nv++] = u;

        const int *nbrs = sv->adj + (size_t)u * sv->R;
        int du = sv->deg[u];
        for (int j = 0; j < du; j++) {
            int v = nbrs[j];
            if (seen[v] == stamp) continue;
            seen[v] = stamp;
            float dv = canon_sqdist(vt, sv->vecs + (size_t)v * sv->dim, sv->dim);
            if (nb < L || dv < best[nb - 1].dist) {
                int pos = nb;
                if (pos == L) pos = L - 1;
                else nb++;
                while (pos > 0 && best[pos - 1].dist > dv) {
                    best[pos] = best[pos - 1];
                    pos--;
                }
                best[pos] = (BeamItem){ v, dv, 0 };
            }
        }
    }
    return nv;
}

static void std_robust_prune(
    StdVamana *sv, int p, const int *cand_ids, int n_cand, float alpha, int include_existing
) {
    Cand cands[1024];
    int nc = 0;
    const float *vp = sv->vecs + (size_t)p * sv->dim;
    int dim = sv->dim;

    for (int i = 0; i < n_cand && nc < 1024; i++) {
        int id = cand_ids[i];
        if (id == p || id < 0 || !sv->alive[id]) continue;
        int dup = 0;
        for (int k = 0; k < nc; k++) if (cands[k].slot == id) { dup = 1; break; }
        if (!dup) cands[nc++] = (Cand){ id, canon_sqdist(vp, sv->vecs + (size_t)id * dim, dim), (uint64_t)id, (uint64_t)id };
    }
    if (include_existing) {
        int dp = sv->deg[p];
        const int *old = sv->adj + (size_t)p * sv->R;
        for (int i = 0; i < dp && nc < 1024; i++) {
            int id = old[i];
            if (id == p || id < 0 || !sv->alive[id]) continue;
            int dup = 0;
            for (int k = 0; k < nc; k++) if (cands[k].slot == id) { dup = 1; break; }
            if (!dup) cands[nc++] = (Cand){ id, canon_sqdist(vp, sv->vecs + (size_t)id * dim, dim), (uint64_t)id, (uint64_t)id };
        }
    }
    qsort(cands, (size_t)nc, sizeof(Cand), cmp_cand_qsort);

    uint8_t pruned[1024];
    memset(pruned, 0, (size_t)nc);
    int out_deg = 0;
    int *out_row = sv->adj + (size_t)p * sv->R;
    float alpha2 = alpha * alpha;
    for (int i = 0; i < nc && out_deg < sv->R; i++) {
        if (pruned[i]) continue;
        int pstar = cands[i].slot;
        out_row[out_deg++] = pstar;
        const float *vpstar = sv->vecs + (size_t)pstar * dim;
        for (int j = i + 1; j < nc; j++) {
            if (pruned[j]) continue;
            float d_star_j = canon_sqdist(vpstar, sv->vecs + (size_t)cands[j].slot * dim, dim);
            if (alpha2 * d_star_j <= cands[j].dist) pruned[j] = 1;
        }
    }
    sv->deg[p] = out_deg;
}

StdVamana *std_vamana_build(
    const float *vecs,
    const uint64_t *ext_ids,
    int N, int dim, int R, int L, float alpha, uint64_t seed,
    double *build_ms_out
) {
    double t0 = now_ms();
    StdVamana *sv = (StdVamana *)calloc(1, sizeof(StdVamana));
    sv->N_cap = N;
    sv->N_alive = N;
    sv->dim = dim;
    sv->R = R;
    sv->L = L;
    sv->alpha = alpha;
    sv->vecs = (float *)aligned_alloc(64, ((size_t)N * dim * sizeof(float) + 63) & ~(size_t)63);
    memcpy(sv->vecs, vecs, (size_t)N * dim * sizeof(float));
    sv->ext_ids = (uint64_t *)malloc((size_t)N * sizeof(uint64_t));
    memcpy(sv->ext_ids, ext_ids, (size_t)N * sizeof(uint64_t));
    sv->alive = (uint8_t *)malloc((size_t)N);
    memset(sv->alive, 1, (size_t)N);
    sv->adj = (int *)malloc((size_t)N * R * sizeof(int));
    sv->deg = (int *)calloc((size_t)N, sizeof(int));
    sv->rev_adj = (IntVec *)calloc((size_t)N, sizeof(IntVec));

    /* Find medoid */
    double *mu = (double *)calloc((size_t)dim, sizeof(double));
    for (int i = 0; i < N; i++) {
        const float *v = vecs + (size_t)i * dim;
        for (int k = 0; k < dim; k++) mu[k] += v[k];
    }
    double nrm = 0.0;
    for (int k = 0; k < dim; k++) nrm += mu[k] * mu[k];
    nrm = (nrm > 1e-24) ? (1.0 / sqrt(nrm)) : 1.0;
    float *muf = (float *)malloc((size_t)dim * sizeof(float));
    for (int k = 0; k < dim; k++) muf[k] = (float)(mu[k] * nrm);
    free(mu);
    int med = 0; float best_md = 1e30f;
    for (int i = 0; i < N; i++) {
        float d = canon_sqdist(vecs + (size_t)i * dim, muf, dim);
        if (d < best_md) { best_md = d; med = i; }
    }
    free(muf);
    sv->medoid = med;

    /* Initialize random R-regular directed graph */
    uint64_t rng = seed ^ 0x9E3779B97F4A7C15ULL;
    for (int i = 0; i < N; i++) {
        int *row = sv->adj + (size_t)i * R;
        int d = 0;
        while (d < R && d < N - 1) {
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            int v = (int)(rng % (uint64_t)N);
            if (v == i) continue;
            int dup = 0;
            for (int k = 0; k < d; k++) if (row[k] == v) { dup = 1; break; }
            if (!dup) row[d++] = v;
        }
        sv->deg[i] = d;
    }

    int *perm = (int *)malloc((size_t)N * sizeof(int));
    uint32_t *seen = (uint32_t *)calloc((size_t)N, sizeof(uint32_t));
    uint32_t stamp = 0;
    int vis_buf[512];
    int rev_buf[256];

    float pass_alphas[2] = { 1.0f, alpha };
    for (int pass = 0; pass < 2; pass++) {
        float pa = pass_alphas[pass];
        for (int i = 0; i < N; i++) perm[i] = i;
        for (int i = N - 1; i > 0; i--) {
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            int j = (int)(rng % (uint64_t)(i + 1));
            int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
        }
        for (int idx = 0; idx < N; idx++) {
            int p = perm[idx];
            stamp++;
            int nv = std_greedy_search_visited(sv, p, L, vis_buf, 512, seen, stamp);
            std_robust_prune(sv, p, vis_buf, nv, pa, 1);

            int dp = sv->deg[p];
            for (int k = 0; k < dp; k++) {
                int j = sv->adj[(size_t)p * R + k];
                int dj = sv->deg[j];
                int *jrow = sv->adj + (size_t)j * R;
                int has_p = 0;
                for (int u = 0; u < dj; u++) if (jrow[u] == p) { has_p = 1; break; }
                if (has_p) continue;
                if (dj < R) {
                    jrow[dj] = p;
                    sv->deg[j] = dj + 1;
                } else {
                    for (int u = 0; u < dj; u++) rev_buf[u] = jrow[u];
                    rev_buf[dj] = p;
                    std_robust_prune(sv, j, rev_buf, dj + 1, pa, 0);
                }
            }
        }
    }
    free(perm);
    free(seen);

    /* Build reverse adjacency index for FreshDiskANN delete repair */
    for (int i = 0; i < N; i++) {
        int di = sv->deg[i];
        const int *row = sv->adj + (size_t)i * R;
        for (int k = 0; k < di; k++) ivec_push(&sv->rev_adj[row[k]], i);
    }

    if (build_ms_out) *build_ms_out = now_ms() - t0;
    return sv;
}

void std_vamana_free(StdVamana *sv) {
    if (!sv) return;
    if (sv->rev_adj) {
        for (int i = 0; i < sv->N_cap; i++) free(sv->rev_adj[i].data);
        free(sv->rev_adj);
    }
    free(sv->vecs);
    free(sv->ext_ids);
    free(sv->alive);
    free(sv->adj);
    free(sv->deg);
    free(sv);
}

/* FreshDiskANN In-Place Delete Repair on Standard Vamana */
void std_vamana_delete_inplace_repair(StdVamana *sv, int x, DeleteStats *stats_out) {
    double t0 = now_ms();
    DeleteStats st;
    memset(&st, 0, sizeof(st));
    if (x < 0 || x >= sv->N_cap || !sv->alive[x]) {
        if (stats_out) *stats_out = st;
        return;
    }

    sv->alive[x] = 0;
    sv->N_alive--;

    /* Out-neighbors of x (used as replacement candidates for incoming neighbors of x) */
    int dx = sv->deg[x];
    int x_out[256];
    memcpy(x_out, sv->adj + (size_t)x * sv->R, (size_t)dx * sizeof(int));

    /* Remove x from rev_adj of its out-neighbors */
    for (int k = 0; k < dx; k++) ivec_remove_swap(&sv->rev_adj[x_out[k]], x);

    int n_in = sv->rev_adj[x].len;
    int *in_nodes = (int *)malloc((size_t)(n_in + 1) * sizeof(int));
    memcpy(in_nodes, sv->rev_adj[x].data, (size_t)n_in * sizeof(int));
    sv->rev_adj[x].len = 0;
    sv->deg[x] = 0;

    st.nodes_with_graph_edge_to_x = n_in;
    st.nodes_in_topL_affected = n_in;

    int cand_buf[512];
    for (int i = 0; i < n_in; i++) {
        int u = in_nodes[i];
        if (!sv->alive[u]) continue;
        int du = sv->deg[u];
        int *urow = sv->adj + (size_t)u * sv->R;

        /* Remove old rev_adj links from u */
        for (int k = 0; k < du; k++) {
            if (urow[k] != x) ivec_remove_swap(&sv->rev_adj[urow[k]], u);
        }

        /* Merge (N(u) \ {x}) U N(x) */
        int nc = 0;
        for (int k = 0; k < du; k++) if (urow[k] != x && sv->alive[urow[k]]) cand_buf[nc++] = urow[k];
        for (int k = 0; k < dx; k++) if (x_out[k] != u && sv->alive[x_out[k]]) cand_buf[nc++] = x_out[k];

        std_robust_prune(sv, u, cand_buf, nc, sv->alpha, 0);
        int nd = sv->deg[u];
        for (int k = 0; k < nd; k++) ivec_push(&sv->rev_adj[urow[k]], u);

        st.edges_touched += du + nd;
        st.nodes_adj_changed++;
    }

    /* If medoid was deleted, pick first alive out-neighbor or alive slot */
    if (x == sv->medoid) {
        int nm = -1;
        for (int k = 0; k < dx; k++) if (sv->alive[x_out[k]]) { nm = x_out[k]; break; }
        if (nm < 0) for (int i = 0; i < sv->N_cap; i++) if (sv->alive[i]) { nm = i; break; }
        sv->medoid = nm;
    }

    free(in_nodes);
    st.wall_ms = now_ms() - t0;
    st.prune_ms = st.wall_ms;
    if (stats_out) *stats_out = st;
}

/* Lazy/MERIT Delete on Standard Vamana (wipe vector + outgoing edges, leave incoming edges stale) */
void std_vamana_delete_lazy(StdVamana *sv, int x) {
    if (x < 0 || x >= sv->N_cap || !sv->alive[x]) return;
    sv->alive[x] = 0;
    sv->N_alive--;
    sv->deg[x] = 0;
    memset(sv->vecs + (size_t)x * sv->dim, 0, (size_t)sv->dim * sizeof(float));
}

void std_vamana_search_batch(
    const StdVamana *sv,
    const float *queries, int n_queries, int k, int ef_search,
    uint64_t *out_ext_ids,
    double *mean_query_ms_out,
    double *mean_dist_evals_out
) {
    uint32_t *visited = (uint32_t *)calloc((size_t)sv->N_cap, sizeof(uint32_t));
    uint32_t stamp = 0;
    int *slot_buf = (int *)malloc((size_t)k * sizeof(int));
    int64_t total_evals = 0;
    int entries[1] = { sv->medoid };

    double t0 = now_ms();
    for (int qi = 0; qi < n_queries; qi++) {
        stamp++;
        int ev = 0;
        graph_beam_search_single(
            sv->N_cap, sv->dim, sv->R,
            sv->vecs, sv->alive, sv->adj, sv->deg,
            entries, 1,
            queries + (size_t)qi * sv->dim, k, ef_search,
            visited, stamp, slot_buf, &ev
        );
        total_evals += ev;
        for (int j = 0; j < k; j++) {
            out_ext_ids[(size_t)qi * k + j] = (slot_buf[j] >= 0) ? sv->ext_ids[slot_buf[j]] : UINT64_MAX;
        }
    }
    double elapsed = now_ms() - t0;
    free(visited);
    free(slot_buf);
    if (mean_query_ms_out) *mean_query_ms_out = elapsed / (double)n_queries;
    if (mean_dist_evals_out) *mean_dist_evals_out = (double)total_evals / (double)n_queries;
}

void std_vamana_export_graph(
    const StdVamana *sv, int *adj_out, int *deg_out, uint8_t *alive_out
) {
    memcpy(adj_out, sv->adj, (size_t)sv->N_cap * sv->R * sizeof(int));
    memcpy(deg_out, sv->deg, (size_t)sv->N_cap * sizeof(int));
    memcpy(alive_out, sv->alive, (size_t)sv->N_cap);
}
