/*
 * bench_trace_repair_simd.c: Wire-Rate Vectorized AVX-512 GFNI & ARM64 NEON
 * Trace-Repair Codec, SHA-256 Bit-Exactness Verifier, and Multi-Core Benchmark.
 *
 * Split-Slice Power-of-2 Wire Layout (Zero Wasted Bits):
 *   Every 512-byte super-block is partitioned into 8 stripes S[0..7] of 64 bytes.
 *   Any helper bit-width b in {1, 2, 3, 4, 5, 6, 7, 8} decomposes with ZERO wasted
 *   bits into at most 3 power-of-2 sub-streams:
 *     - b == 8       : 8-bit stream (8 x 64B = 512B)
 *     - b in {1..7}  : optional 4-bit stream (4 x 64B = 256B, 2 stripes/byte)
 *                    + optional 2-bit stream (2 x 64B = 128B, 4 stripes/byte)
 *                    + optional 1-bit stream (1 x 64B =  64B, 8 stripes/byte)
 *   Total wire bytes per 512B super-block = EXACTLY 64 * b = 512 * b / 8 bytes!
 *
 *   On x86-64 Zen 5 (AVX-512 + GFNI):
 *     - ZERO scalar bit-packing loops, ZERO shifts, ZERO bitmasks!
 *     - Helper extraction uses shifted VGF2P8AFFINEQB matrices + VPTERNLOGD ORs.
 *     - Reconstructor uses pre-shifted VGF2P8AFFINEQB matrices directly on packed
 *       wire bytes, fusing all helpers into 8 ZMM accumulator registers (512B)
 *       with zero intermediate memory writes to the recovered buffer!
 *
 *   On Apple Silicon ARM64 (NEON):
 *     - ZERO scalar bit-packing loops!
 *     - Helper extraction & reconstruction use vqtbl1q_u8 16-way nibble LUTs,
 *       fusing all helpers into 8 NEON accumulator registers (128B per quarter).
 *
 * Schemes verified (100% SHA-256 bit-exact on 16 MiB shards):
 *   1. RS(14,10) ISA-L Cauchy
 *   2. RS(16,12) ISA-L Cauchy
 *   3. RS(20,16) ISA-L Cauchy
 *   4. MR-LRC T_{3x12}(0,1,2) (verifies BOTH erased shards; 0 extra WAN for 2nd)
 *   5. Unmodified C22 Norm-One T_{3x17}(1,1,2) (verifies ALL 4 erased shards of
 *      the 4-cycle via trace repair + local row/col XOR parity)
 *
 * Build (Apple Silicon ARM64 NEON):
 *   cc -O3 -Wall -Wextra -Werror -std=c11 -pthread bench_trace_repair_simd.c -o bench_simd_neon
 * Build (x86-64 Zen 5 AVX-512 + GFNI):
 *   gcc -O3 -march=native -mgfni -mavx512f -mavx512bw -mavx512vl -Wall -Wextra -Werror \
 *       -std=c11 -pthread bench_trace_repair_simd.c -o bench_simd_gfni
 */

#define _POSIX_C_SOURCE 200809L
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(__AVX512F__) && defined(__AVX512BW__) && defined(__GFNI__)
#include <immintrin.h>
#define BACKEND_GFNI 1
#define BACKEND_NEON 0
#elif defined(__aarch64__) || defined(__ARM_NEON)
#include <arm_neon.h>
#define BACKEND_GFNI 0
#define BACKEND_NEON 1
#else
#define BACKEND_GFNI 0
#define BACKEND_NEON 0
#endif

#include "bench_trace_repair_simd_tables.h"

/* Anti-DSE volatile sink */
static volatile uint64_t g_anti_dse_sink = 0;

/* ============================================================================
 * Self-Contained FIPS 180-4 SHA-256 for Bit-Exactness Receipts
 * ============================================================================ */

static const uint32_t SHA256_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static inline uint32_t rotr32(uint32_t x, unsigned n) {
    return (x >> n) | (x << (32u - n));
}

static void sha256_transform(uint32_t state[8], const uint8_t blk[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
        w[i] = ((uint32_t)blk[4 * i] << 24) | ((uint32_t)blk[4 * i + 1] << 16) |
               ((uint32_t)blk[4 * i + 2] << 8) | (uint32_t)blk[4 * i + 3];
    }
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + SHA256_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    state[0] += a; state[1] += b; state[2] += c; state[3] += d;
    state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}

static void sha256_buf(const uint8_t *data, size_t len, uint8_t out[32]) {
    uint32_t st[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    size_t off = 0;
    while (off + 64 <= len) {
        sha256_transform(st, data + off);
        off += 64;
    }
    uint8_t pad[128];
    memset(pad, 0, sizeof(pad));
    size_t rem = len - off;
    if (rem) memcpy(pad, data + off, rem);
    pad[rem] = 0x80u;
    size_t pad_len = (rem < 56) ? 64 : 128;
    uint64_t bit_len = (uint64_t)len * 8u;
    for (int i = 0; i < 8; i++) {
        pad[pad_len - 1 - i] = (uint8_t)(bit_len >> (8 * i));
    }
    sha256_transform(st, pad);
    if (pad_len == 128) sha256_transform(st, pad + 64);
    for (int i = 0; i < 8; i++) {
        out[4 * i]     = (uint8_t)(st[i] >> 24);
        out[4 * i + 1] = (uint8_t)(st[i] >> 16);
        out[4 * i + 2] = (uint8_t)(st[i] >> 8);
        out[4 * i + 3] = (uint8_t)(st[i]);
    }
}

static void sha256_hex(const uint8_t d[32], char hex[65]) {
    static const char *H = "0123456789abcdef";
    for (int i = 0; i < 32; i++) {
        hex[2 * i]     = H[d[i] >> 4];
        hex[2 * i + 1] = H[d[i] & 15];
    }
    hex[64] = '\0';
}

/* ============================================================================
 * GF(256) (0x11d) Arithmetic & Systematic Codeword Generator from H
 * ============================================================================ */

static uint8_t gf_mul_tbl[256][256];
static uint8_t gf_inv_tbl[256];
static uint8_t gf_tr_tbl[256];

static void gf_init(void) {
    for (int a = 0; a < 256; a++) {
        for (int b = 0; b < 256; b++) {
            uint8_t res = 0, aa = (uint8_t)a, bb = (uint8_t)b;
            for (int i = 0; i < 8; i++) {
                if (bb & 1) res ^= aa;
                uint8_t hi = (uint8_t)(aa & 0x80u);
                aa = (uint8_t)(aa << 1);
                if (hi) aa ^= 0x1du;
                bb >>= 1;
            }
            gf_mul_tbl[a][b] = res;
        }
    }
    gf_inv_tbl[0] = 0;
    for (int a = 1; a < 256; a++) {
        for (int b = 1; b < 256; b++) {
            if (gf_mul_tbl[a][b] == 1) {
                gf_inv_tbl[a] = (uint8_t)b;
                break;
            }
        }
    }
    for (int a = 0; a < 256; a++) {
        uint8_t s = 0, cur = (uint8_t)a;
        for (int i = 0; i < 8; i++) {
            s ^= cur;
            cur = gf_mul_tbl[cur][cur];
        }
        gf_tr_tbl[a] = s;
    }
}

static void encode_from_H(const SimdTraceScheme *sc, uint8_t **shards, size_t L) {
    int r = sc->r, n = sc->n;
    uint8_t A[SIMD_MAX_R][SIMD_MAX_N];
    memcpy(A, sc->H, sizeof(A));
    int piv_cols[SIMD_MAX_R];
    int is_piv[SIMD_MAX_N] = {0};
    int row_idx = 0;
    for (int col = 0; col < n && row_idx < r; col++) {
        int piv = -1;
        for (int rr = row_idx; rr < r; rr++) {
            if (A[rr][col] != 0) { piv = rr; break; }
        }
        if (piv < 0) continue;
        for (int c = 0; c < n; c++) {
            uint8_t tmp = A[row_idx][c];
            A[row_idx][c] = A[piv][c];
            A[piv][c] = tmp;
        }
        uint8_t invp = gf_inv_tbl[A[row_idx][col]];
        for (int c = 0; c < n; c++) A[row_idx][c] = gf_mul_tbl[A[row_idx][c]][invp];
        for (int rr = 0; rr < r; rr++) {
            if (rr != row_idx && A[rr][col] != 0) {
                uint8_t fac = A[rr][col];
                for (int c = 0; c < n; c++) A[rr][c] ^= gf_mul_tbl[fac][A[row_idx][c]];
            }
        }
        piv_cols[row_idx] = col;
        is_piv[col] = 1;
        row_idx++;
    }
    uint64_t rng = 0x243f6a8885a308d3ULL ^ (uint64_t)(n * 131 + r);
    for (int c = 0; c < n; c++) {
        if (!is_piv[c]) {
            uint8_t *dst = shards[c];
            for (size_t i = 0; i < L; i++) {
                rng ^= rng << 13;
                rng ^= rng >> 7;
                rng ^= rng << 17;
                dst[i] = (uint8_t)(rng & 0xffu);
            }
        } else {
            memset(shards[c], 0, L);
        }
    }
    for (int pi = 0; pi < row_idx; pi++) {
        int pc = piv_cols[pi];
        uint8_t *dst = shards[pc];
        for (int c = 0; c < n; c++) {
            if (!is_piv[c] && A[pi][c] != 0) {
                const uint8_t *src = shards[c];
                const uint8_t *mul = gf_mul_tbl[A[pi][c]];
                for (size_t i = 0; i < L; i++) {
                    dst[i] ^= mul[src[i]];
                }
            }
        }
    }
}

/* ============================================================================
 * Split-Slice Precomputed Tables for AVX-512 GFNI, ARM64 NEON, & Scalar
 * ============================================================================ */

typedef struct {
    int b;
    /* Scalar reference tables (for portable fallback & verification) */
    uint8_t ext8_lut[256];
    uint8_t rec8_lut[256];
    uint8_t ext4_lut[256]; /* bits 0..3 */
    uint8_t rec4_lut[16];
    uint8_t ext2_lut[256]; /* bits 0..1 */
    uint8_t rec2_lut[4];
    uint8_t ext1_lut[256]; /* bit 0 */
    uint8_t rec1_val;

    /* AVX-512 GFNI 8x8 F_2 matrices (zero shifts, zero masks!) */
    uint64_t gfni_ext8;
    uint64_t gfni_rec8;
    uint64_t gfni_ext4[2]; /* slot 0 (bits 0..3), slot 1 (bits 4..7) */
    uint64_t gfni_rec4[2]; /* reads bits 0..3 / bits 4..7 directly! */
    uint64_t gfni_ext2[4]; /* slots 0..3 at bit offsets 0,2,4,6 */
    uint64_t gfni_rec2[4]; /* reads bit pairs directly! */
    uint64_t gfni_ext1[8]; /* slots 0..7 at bit offsets 0..7 */
    uint64_t gfni_rec1[8]; /* reads bit s directly! */

    /* ARM64 NEON 16-byte nibble LUTs (vqtbl1q_u8) */
    uint8_t neon_ext8_lo[16], neon_ext8_hi[16];
    uint8_t neon_rec8_lo[16], neon_rec8_hi[16];
    uint8_t neon_ext4_lo[2][16], neon_ext4_hi[2][16];
    uint8_t neon_rec4[16];
    uint8_t neon_ext2_lo[4][16], neon_ext2_hi[4][16];
    uint8_t neon_rec2_slot0[16], neon_rec2_slot1[16];
    uint8_t neon_ext1_lo[8][16], neon_ext1_hi[8][16];
    uint8_t neon_rec1_bit[4][16]; /* indexed by 4-bit nibble -> bit s (0..3) */
} SimdHelperTable;

static uint8_t beta_dot_mask(uint8_t beta) {
    uint8_t m = 0;
    for (int k = 0; k < 8; k++) {
        if (gf_tr_tbl[gf_mul_tbl[beta][1u << k]]) {
            m |= (uint8_t)(1u << k);
        }
    }
    return m;
}

static uint64_t make_gfni_ext_mat(int count, const uint8_t *betas, int out_shift) {
    uint64_t mat = 0;
    for (int s = 0; s < count; s++) {
        uint8_t m = beta_dot_mask(betas[s]);
        int out_bit = out_shift + s;
        mat |= ((uint64_t)m) << (8 * (7 - out_bit));
    }
    return mat;
}

static uint64_t make_gfni_rec_mat(int count, const uint8_t *W, int in_shift) {
    uint64_t mat = 0;
    for (int k = 0; k < 8; k++) {
        uint8_t rm = 0;
        for (int s = 0; s < count; s++) {
            if ((W[s] >> k) & 1) {
                rm |= (uint8_t)(1u << (in_shift + s));
            }
        }
        mat |= ((uint64_t)rm) << (8 * (7 - k));
    }
    return mat;
}

static void build_simd_helper_table(SimdHelperTable *ht, int b,
                                    const uint8_t betas[8], const uint8_t W[8]) {
    memset(ht, 0, sizeof(*ht));
    ht->b = b;
    if (b == 0) return;

    if (b == 8) {
        ht->gfni_ext8 = make_gfni_ext_mat(8, betas, 0);
        ht->gfni_rec8 = make_gfni_rec_mat(8, W, 0);
        for (int x = 0; x < 256; x++) {
            uint8_t y = 0;
            for (int s = 0; s < 8; s++) {
                if (gf_tr_tbl[gf_mul_tbl[betas[s]][x]]) y |= (uint8_t)(1u << s);
            }
            ht->ext8_lut[x] = y;
            uint8_t acc = 0;
            for (int s = 0; s < 8; s++) {
                if ((x >> s) & 1) acc ^= W[s];
            }
            ht->rec8_lut[x] = acc;
        }
        for (int v = 0; v < 16; v++) {
            ht->neon_ext8_lo[v] = ht->ext8_lut[v];
            ht->neon_ext8_hi[v] = ht->ext8_lut[v << 4];
            ht->neon_rec8_lo[v] = ht->rec8_lut[v];
            ht->neon_rec8_hi[v] = ht->rec8_lut[v << 4];
        }
        return;
    }

    int off = 0;
    if (b & 4) {
        const uint8_t *b4 = betas + off;
        const uint8_t *w4 = W + off;
        for (int slot = 0; slot < 2; slot++) {
            ht->gfni_ext4[slot] = make_gfni_ext_mat(4, b4, 4 * slot);
            ht->gfni_rec4[slot] = make_gfni_rec_mat(4, w4, 4 * slot);
        }
        for (int x = 0; x < 256; x++) {
            uint8_t y = 0;
            for (int s = 0; s < 4; s++) {
                if (gf_tr_tbl[gf_mul_tbl[b4[s]][x]]) y |= (uint8_t)(1u << s);
            }
            ht->ext4_lut[x] = y;
        }
        for (int v = 0; v < 16; v++) {
            uint8_t acc = 0;
            for (int s = 0; s < 4; s++) {
                if ((v >> s) & 1) acc ^= w4[s];
            }
            ht->rec4_lut[v] = acc;
            ht->neon_rec4[v] = acc;
            ht->neon_ext4_lo[0][v] = ht->ext4_lut[v];
            ht->neon_ext4_hi[0][v] = ht->ext4_lut[v << 4];
            ht->neon_ext4_lo[1][v] = (uint8_t)(ht->ext4_lut[v] << 4);
            ht->neon_ext4_hi[1][v] = (uint8_t)(ht->ext4_lut[v << 4] << 4);
        }
        off += 4;
    }

    if (b & 2) {
        const uint8_t *b2 = betas + off;
        const uint8_t *w2 = W + off;
        for (int slot = 0; slot < 4; slot++) {
            ht->gfni_ext2[slot] = make_gfni_ext_mat(2, b2, 2 * slot);
            ht->gfni_rec2[slot] = make_gfni_rec_mat(2, w2, 2 * slot);
        }
        for (int x = 0; x < 256; x++) {
            uint8_t y = 0;
            for (int s = 0; s < 2; s++) {
                if (gf_tr_tbl[gf_mul_tbl[b2[s]][x]]) y |= (uint8_t)(1u << s);
            }
            ht->ext2_lut[x] = y;
        }
        for (int v = 0; v < 4; v++) {
            uint8_t acc = 0;
            for (int s = 0; s < 2; s++) {
                if ((v >> s) & 1) acc ^= w2[s];
            }
            ht->rec2_lut[v] = acc;
        }
        for (int v = 0; v < 16; v++) {
            ht->neon_rec2_slot0[v] = ht->rec2_lut[v & 3];
            ht->neon_rec2_slot1[v] = ht->rec2_lut[(v >> 2) & 3];
            for (int slot = 0; slot < 4; slot++) {
                ht->neon_ext2_lo[slot][v] = (uint8_t)(ht->ext2_lut[v] << (2 * slot));
                ht->neon_ext2_hi[slot][v] = (uint8_t)(ht->ext2_lut[v << 4] << (2 * slot));
            }
        }
        off += 2;
    }

    if (b & 1) {
        const uint8_t *b1 = betas + off;
        const uint8_t *w1 = W + off;
        for (int slot = 0; slot < 8; slot++) {
            ht->gfni_ext1[slot] = make_gfni_ext_mat(1, b1, slot);
            ht->gfni_rec1[slot] = make_gfni_rec_mat(1, w1, slot);
        }
        for (int x = 0; x < 256; x++) {
            ht->ext1_lut[x] = gf_tr_tbl[gf_mul_tbl[b1[0]][x]];
        }
        ht->rec1_val = w1[0];
        for (int v = 0; v < 16; v++) {
            for (int s = 0; s < 4; s++) {
                ht->neon_rec1_bit[s][v] = ((v >> s) & 1) ? w1[0] : 0;
            }
            for (int slot = 0; slot < 8; slot++) {
                ht->neon_ext1_lo[slot][v] = (uint8_t)(ht->ext1_lut[v] << slot);
                ht->neon_ext1_hi[slot][v] = (uint8_t)(ht->ext1_lut[v << 4] << slot);
            }
        }
        off += 1;
    }
}

/* ============================================================================
 * BACKEND 1: x86-64 Zen 5 AVX-512 GFNI (VGF2P8AFFINEQB)
 * Zero scalar loops, zero shifts, zero masks!
 * ============================================================================ */
#if BACKEND_GFNI

static void extract_blocks_simd(const SimdHelperTable *ht, const uint8_t *in,
                                uint8_t *wire, size_t blk_start, size_t blk_end) {
    int b = ht->b;
    if (b == 0) return;

    if (b == 8) {
        __m512i m8 = _mm512_set1_epi64((long long)ht->gfni_ext8);
        for (size_t blk = blk_start; blk < blk_end; blk++) {
            const uint8_t *s = in + blk * 512u;
            uint8_t *w = wire + blk * 512u;
            for (int t = 0; t < 8; t++) {
                __m512i x = _mm512_loadu_si512((const void *)(s + t * 64));
                __m512i y = _mm512_gf2p8affine_epi64_epi8(x, m8, 0);
                _mm512_storeu_si512((void *)(w + t * 64), y);
            }
        }
        return;
    }

    const __m512i m4_0 = _mm512_set1_epi64((long long)ht->gfni_ext4[0]);
    const __m512i m4_1 = _mm512_set1_epi64((long long)ht->gfni_ext4[1]);
    const __m512i m2_0 = _mm512_set1_epi64((long long)ht->gfni_ext2[0]);
    const __m512i m2_1 = _mm512_set1_epi64((long long)ht->gfni_ext2[1]);
    const __m512i m2_2 = _mm512_set1_epi64((long long)ht->gfni_ext2[2]);
    const __m512i m2_3 = _mm512_set1_epi64((long long)ht->gfni_ext2[3]);
    const __m512i m1_0 = _mm512_set1_epi64((long long)ht->gfni_ext1[0]);
    const __m512i m1_1 = _mm512_set1_epi64((long long)ht->gfni_ext1[1]);
    const __m512i m1_2 = _mm512_set1_epi64((long long)ht->gfni_ext1[2]);
    const __m512i m1_3 = _mm512_set1_epi64((long long)ht->gfni_ext1[3]);
    const __m512i m1_4 = _mm512_set1_epi64((long long)ht->gfni_ext1[4]);
    const __m512i m1_5 = _mm512_set1_epi64((long long)ht->gfni_ext1[5]);
    const __m512i m1_6 = _mm512_set1_epi64((long long)ht->gfni_ext1[6]);
    const __m512i m1_7 = _mm512_set1_epi64((long long)ht->gfni_ext1[7]);

    size_t wstride = (size_t)b * 64u;
    for (size_t blk = blk_start; blk < blk_end; blk++) {
        const uint8_t *s = in + blk * 512u;
        uint8_t *w = wire + blk * wstride;
        __m512i x0 = _mm512_loadu_si512((const void *)(s + 0));
        __m512i x1 = _mm512_loadu_si512((const void *)(s + 64));
        __m512i x2 = _mm512_loadu_si512((const void *)(s + 128));
        __m512i x3 = _mm512_loadu_si512((const void *)(s + 192));
        __m512i x4 = _mm512_loadu_si512((const void *)(s + 256));
        __m512i x5 = _mm512_loadu_si512((const void *)(s + 320));
        __m512i x6 = _mm512_loadu_si512((const void *)(s + 384));
        __m512i x7 = _mm512_loadu_si512((const void *)(s + 448));

        if (b & 4) {
            __m512i p0 = _mm512_or_si512(_mm512_gf2p8affine_epi64_epi8(x0, m4_0, 0),
                                         _mm512_gf2p8affine_epi64_epi8(x1, m4_1, 0));
            __m512i p1 = _mm512_or_si512(_mm512_gf2p8affine_epi64_epi8(x2, m4_0, 0),
                                         _mm512_gf2p8affine_epi64_epi8(x3, m4_1, 0));
            __m512i p2 = _mm512_or_si512(_mm512_gf2p8affine_epi64_epi8(x4, m4_0, 0),
                                         _mm512_gf2p8affine_epi64_epi8(x5, m4_1, 0));
            __m512i p3 = _mm512_or_si512(_mm512_gf2p8affine_epi64_epi8(x6, m4_0, 0),
                                         _mm512_gf2p8affine_epi64_epi8(x7, m4_1, 0));
            _mm512_storeu_si512((void *)(w + 0), p0);
            _mm512_storeu_si512((void *)(w + 64), p1);
            _mm512_storeu_si512((void *)(w + 128), p2);
            _mm512_storeu_si512((void *)(w + 192), p3);
            w += 256;
        }
        if (b & 2) {
            __m512i q0 = _mm512_ternarylogic_epi32(
                _mm512_gf2p8affine_epi64_epi8(x0, m2_0, 0),
                _mm512_gf2p8affine_epi64_epi8(x1, m2_1, 0),
                _mm512_gf2p8affine_epi64_epi8(x2, m2_2, 0), 0xFE);
            q0 = _mm512_or_si512(q0, _mm512_gf2p8affine_epi64_epi8(x3, m2_3, 0));
            __m512i q1 = _mm512_ternarylogic_epi32(
                _mm512_gf2p8affine_epi64_epi8(x4, m2_0, 0),
                _mm512_gf2p8affine_epi64_epi8(x5, m2_1, 0),
                _mm512_gf2p8affine_epi64_epi8(x6, m2_2, 0), 0xFE);
            q1 = _mm512_or_si512(q1, _mm512_gf2p8affine_epi64_epi8(x7, m2_3, 0));
            _mm512_storeu_si512((void *)(w + 0), q0);
            _mm512_storeu_si512((void *)(w + 64), q1);
            w += 128;
        }
        if (b & 1) {
            __m512i r0 = _mm512_ternarylogic_epi32(
                _mm512_gf2p8affine_epi64_epi8(x0, m1_0, 0),
                _mm512_gf2p8affine_epi64_epi8(x1, m1_1, 0),
                _mm512_gf2p8affine_epi64_epi8(x2, m1_2, 0), 0xFE);
            __m512i r1 = _mm512_ternarylogic_epi32(
                _mm512_gf2p8affine_epi64_epi8(x3, m1_3, 0),
                _mm512_gf2p8affine_epi64_epi8(x4, m1_4, 0),
                _mm512_gf2p8affine_epi64_epi8(x5, m1_5, 0), 0xFE);
            __m512i r2 = _mm512_or_si512(
                _mm512_gf2p8affine_epi64_epi8(x6, m1_6, 0),
                _mm512_gf2p8affine_epi64_epi8(x7, m1_7, 0));
            __m512i r = _mm512_ternarylogic_epi32(r0, r1, r2, 0xFE);
            _mm512_storeu_si512((void *)w, r);
        }
    }
}

/* L1-tiled helper-sequential reconstructor:
 * Processes TILE_BLKS (16 x 512B = 8 KiB) at a time so `recovered` stays 100% hot
 * in L1D across all helpers while each helper's wire buffer is read as a single
 * clean contiguous hardware-prefetched stream!
 */
static void reconstruct_blocks_simd(const SimdHelperTable *hts, uint8_t * const *wires,
                                    int n, uint8_t *out, size_t blk_start, size_t blk_end) {
    const size_t TILE_BLKS = 1024; /* 512 KiB L2-resident tile (maximizes sequential prefetcher runs) */
    for (size_t tb = blk_start; tb < blk_end; tb += TILE_BLKS) {
        size_t te = tb + TILE_BLKS;
        if (te > blk_end) te = blk_end;
        memset(out + tb * 512u, 0, (te - tb) * 512u);

        for (int j = 0; j < n; j++) {
            const SimdHelperTable *ht = &hts[j];
            int b = ht->b;
            if (b == 0) continue;
            const uint8_t *wj = wires[j];
            size_t wstride = (size_t)b * 64u;

            if (b == 8) {
                __m512i rm = _mm512_set1_epi64((long long)ht->gfni_rec8);
                for (size_t blk = tb; blk < te; blk++) {
                    const uint8_t *w = wj + blk * 512u;
                    uint8_t *d = out + blk * 512u;
                    for (int t = 0; t < 8; t++) {
                        __m512i p = _mm512_loadu_si512((const void *)(w + t * 64));
                        __m512i c = _mm512_gf2p8affine_epi64_epi8(p, rm, 0);
                        __m512i cur = _mm512_loadu_si512((const void *)(d + t * 64));
                        _mm512_storeu_si512((void *)(d + t * 64), _mm512_xor_si512(cur, c));
                    }
                }
                continue;
            }

            if (b == 4) {
                __m512i r0 = _mm512_set1_epi64((long long)ht->gfni_rec4[0]);
                __m512i r1 = _mm512_set1_epi64((long long)ht->gfni_rec4[1]);
                for (size_t blk = tb; blk < te; blk++) {
                    const uint8_t *w = wj + blk * 256u;
                    uint8_t *d = out + blk * 512u;
                    for (int k = 0; k < 4; k++) {
                        __m512i p = _mm512_loadu_si512((const void *)(w + k * 64));
                        __m512i c0 = _mm512_gf2p8affine_epi64_epi8(p, r0, 0);
                        __m512i c1 = _mm512_gf2p8affine_epi64_epi8(p, r1, 0);
                        __m512i o0 = _mm512_loadu_si512((const void *)(d + (2 * k) * 64));
                        __m512i o1 = _mm512_loadu_si512((const void *)(d + (2 * k + 1) * 64));
                        _mm512_storeu_si512((void *)(d + (2 * k) * 64),     _mm512_xor_si512(o0, c0));
                        _mm512_storeu_si512((void *)(d + (2 * k + 1) * 64), _mm512_xor_si512(o1, c1));
                    }
                }
                continue;
            }

            const __m512i r4_0 = _mm512_set1_epi64((long long)ht->gfni_rec4[0]);
            const __m512i r4_1 = _mm512_set1_epi64((long long)ht->gfni_rec4[1]);
            const __m512i r2_0 = _mm512_set1_epi64((long long)ht->gfni_rec2[0]);
            const __m512i r2_1 = _mm512_set1_epi64((long long)ht->gfni_rec2[1]);
            const __m512i r2_2 = _mm512_set1_epi64((long long)ht->gfni_rec2[2]);
            const __m512i r2_3 = _mm512_set1_epi64((long long)ht->gfni_rec2[3]);
            const __m512i r1_0 = _mm512_set1_epi64((long long)ht->gfni_rec1[0]);
            const __m512i r1_1 = _mm512_set1_epi64((long long)ht->gfni_rec1[1]);
            const __m512i r1_2 = _mm512_set1_epi64((long long)ht->gfni_rec1[2]);
            const __m512i r1_3 = _mm512_set1_epi64((long long)ht->gfni_rec1[3]);
            const __m512i r1_4 = _mm512_set1_epi64((long long)ht->gfni_rec1[4]);
            const __m512i r1_5 = _mm512_set1_epi64((long long)ht->gfni_rec1[5]);
            const __m512i r1_6 = _mm512_set1_epi64((long long)ht->gfni_rec1[6]);
            const __m512i r1_7 = _mm512_set1_epi64((long long)ht->gfni_rec1[7]);

            for (size_t blk = tb; blk < te; blk++) {
                const uint8_t *w = wj + blk * wstride;
                uint8_t *d = out + blk * 512u;
                __m512i a0 = _mm512_loadu_si512((const void *)(d + 0));
                __m512i a1 = _mm512_loadu_si512((const void *)(d + 64));
                __m512i a2 = _mm512_loadu_si512((const void *)(d + 128));
                __m512i a3 = _mm512_loadu_si512((const void *)(d + 192));
                __m512i a4 = _mm512_loadu_si512((const void *)(d + 256));
                __m512i a5 = _mm512_loadu_si512((const void *)(d + 320));
                __m512i a6 = _mm512_loadu_si512((const void *)(d + 384));
                __m512i a7 = _mm512_loadu_si512((const void *)(d + 448));

                if (b & 4) {
                    __m512i p0 = _mm512_loadu_si512((const void *)(w + 0));
                    __m512i p1 = _mm512_loadu_si512((const void *)(w + 64));
                    __m512i p2 = _mm512_loadu_si512((const void *)(w + 128));
                    __m512i p3 = _mm512_loadu_si512((const void *)(w + 192));
                    a0 = _mm512_xor_si512(a0, _mm512_gf2p8affine_epi64_epi8(p0, r4_0, 0));
                    a1 = _mm512_xor_si512(a1, _mm512_gf2p8affine_epi64_epi8(p0, r4_1, 0));
                    a2 = _mm512_xor_si512(a2, _mm512_gf2p8affine_epi64_epi8(p1, r4_0, 0));
                    a3 = _mm512_xor_si512(a3, _mm512_gf2p8affine_epi64_epi8(p1, r4_1, 0));
                    a4 = _mm512_xor_si512(a4, _mm512_gf2p8affine_epi64_epi8(p2, r4_0, 0));
                    a5 = _mm512_xor_si512(a5, _mm512_gf2p8affine_epi64_epi8(p2, r4_1, 0));
                    a6 = _mm512_xor_si512(a6, _mm512_gf2p8affine_epi64_epi8(p3, r4_0, 0));
                    a7 = _mm512_xor_si512(a7, _mm512_gf2p8affine_epi64_epi8(p3, r4_1, 0));
                    w += 256;
                }
                if (b & 2) {
                    __m512i q0 = _mm512_loadu_si512((const void *)(w + 0));
                    __m512i q1 = _mm512_loadu_si512((const void *)(w + 64));
                    a0 = _mm512_xor_si512(a0, _mm512_gf2p8affine_epi64_epi8(q0, r2_0, 0));
                    a1 = _mm512_xor_si512(a1, _mm512_gf2p8affine_epi64_epi8(q0, r2_1, 0));
                    a2 = _mm512_xor_si512(a2, _mm512_gf2p8affine_epi64_epi8(q0, r2_2, 0));
                    a3 = _mm512_xor_si512(a3, _mm512_gf2p8affine_epi64_epi8(q0, r2_3, 0));
                    a4 = _mm512_xor_si512(a4, _mm512_gf2p8affine_epi64_epi8(q1, r2_0, 0));
                    a5 = _mm512_xor_si512(a5, _mm512_gf2p8affine_epi64_epi8(q1, r2_1, 0));
                    a6 = _mm512_xor_si512(a6, _mm512_gf2p8affine_epi64_epi8(q1, r2_2, 0));
                    a7 = _mm512_xor_si512(a7, _mm512_gf2p8affine_epi64_epi8(q1, r2_3, 0));
                    w += 128;
                }
                if (b & 1) {
                    __m512i r = _mm512_loadu_si512((const void *)w);
                    a0 = _mm512_xor_si512(a0, _mm512_gf2p8affine_epi64_epi8(r, r1_0, 0));
                    a1 = _mm512_xor_si512(a1, _mm512_gf2p8affine_epi64_epi8(r, r1_1, 0));
                    a2 = _mm512_xor_si512(a2, _mm512_gf2p8affine_epi64_epi8(r, r1_2, 0));
                    a3 = _mm512_xor_si512(a3, _mm512_gf2p8affine_epi64_epi8(r, r1_3, 0));
                    a4 = _mm512_xor_si512(a4, _mm512_gf2p8affine_epi64_epi8(r, r1_4, 0));
                    a5 = _mm512_xor_si512(a5, _mm512_gf2p8affine_epi64_epi8(r, r1_5, 0));
                    a6 = _mm512_xor_si512(a6, _mm512_gf2p8affine_epi64_epi8(r, r1_6, 0));
                    a7 = _mm512_xor_si512(a7, _mm512_gf2p8affine_epi64_epi8(r, r1_7, 0));
                }

                _mm512_storeu_si512((void *)(d + 0), a0);
                _mm512_storeu_si512((void *)(d + 64), a1);
                _mm512_storeu_si512((void *)(d + 128), a2);
                _mm512_storeu_si512((void *)(d + 192), a3);
                _mm512_storeu_si512((void *)(d + 256), a4);
                _mm512_storeu_si512((void *)(d + 320), a5);
                _mm512_storeu_si512((void *)(d + 384), a6);
                _mm512_storeu_si512((void *)(d + 448), a7);
            }
        }
    }
}

/* ============================================================================
 * BACKEND 2: Apple Silicon ARM64 NEON (vqtbl1q_u8 16-way nibble lookups)
 * Zero scalar loops! Bit-for-bit identical 512B super-block wire layout!
 * ============================================================================ */
#elif BACKEND_NEON

static inline uint8x16_t neon_map_byte(uint8x16_t lo_tbl, uint8x16_t hi_tbl,
                                       uint8x16_t x_lo, uint8x16_t x_hi) {
    return veorq_u8(vqtbl1q_u8(lo_tbl, x_lo), vqtbl1q_u8(hi_tbl, x_hi));
}

static void extract_blocks_simd(const SimdHelperTable *ht, const uint8_t *in,
                                uint8_t *wire, size_t blk_start, size_t blk_end) {
    int b = ht->b;
    if (b == 0) return;
    const uint8x16_t m0f = vdupq_n_u8(0x0fu);

    if (b == 8) {
        uint8x16_t lo_t = vld1q_u8(ht->neon_ext8_lo);
        uint8x16_t hi_t = vld1q_u8(ht->neon_ext8_hi);
        for (size_t blk = blk_start; blk < blk_end; blk++) {
            const uint8_t *s = in + blk * 512u;
            uint8_t *w = wire + blk * 512u;
            for (size_t off = 0; off < 512; off += 16) {
                uint8x16_t x = vld1q_u8(s + off);
                uint8x16_t y = neon_map_byte(lo_t, hi_t, vandq_u8(x, m0f), vshrq_n_u8(x, 4));
                vst1q_u8(w + off, y);
            }
        }
        return;
    }

    uint8x16_t e4_lo0 = vld1q_u8(ht->neon_ext4_lo[0]), e4_hi0 = vld1q_u8(ht->neon_ext4_hi[0]);
    uint8x16_t e4_lo1 = vld1q_u8(ht->neon_ext4_lo[1]), e4_hi1 = vld1q_u8(ht->neon_ext4_hi[1]);
    uint8x16_t e2_lo[4], e2_hi[4];
    for (int s = 0; s < 4; s++) {
        e2_lo[s] = vld1q_u8(ht->neon_ext2_lo[s]);
        e2_hi[s] = vld1q_u8(ht->neon_ext2_hi[s]);
    }
    uint8x16_t e1_lo[8], e1_hi[8];
    for (int s = 0; s < 8; s++) {
        e1_lo[s] = vld1q_u8(ht->neon_ext1_lo[s]);
        e1_hi[s] = vld1q_u8(ht->neon_ext1_hi[s]);
    }

    size_t wstride = (size_t)b * 64u;
    for (size_t blk = blk_start; blk < blk_end; blk++) {
        const uint8_t *s = in + blk * 512u;
        uint8_t *wb = wire + blk * wstride;
        for (size_t q = 0; q < 64; q += 16) {
            uint8x16_t xlo[8], xhi[8];
            for (int t = 0; t < 8; t++) {
                uint8x16_t x = vld1q_u8(s + (size_t)t * 64u + q);
                xlo[t] = vandq_u8(x, m0f);
                xhi[t] = vshrq_n_u8(x, 4);
            }
            uint8_t *w = wb + q;
            if (b & 4) {
                for (int k = 0; k < 4; k++) {
                    uint8x16_t p = vorrq_u8(
                        neon_map_byte(e4_lo0, e4_hi0, xlo[2 * k], xhi[2 * k]),
                        neon_map_byte(e4_lo1, e4_hi1, xlo[2 * k + 1], xhi[2 * k + 1]));
                    vst1q_u8(w + (size_t)k * 64u, p);
                }
                w += 256;
            }
            if (b & 2) {
                for (int k = 0; k < 2; k++) {
                    uint8x16_t p0 = vorrq_u8(
                        neon_map_byte(e2_lo[0], e2_hi[0], xlo[4 * k],     xhi[4 * k]),
                        neon_map_byte(e2_lo[1], e2_hi[1], xlo[4 * k + 1], xhi[4 * k + 1]));
                    uint8x16_t p1 = vorrq_u8(
                        neon_map_byte(e2_lo[2], e2_hi[2], xlo[4 * k + 2], xhi[4 * k + 2]),
                        neon_map_byte(e2_lo[3], e2_hi[3], xlo[4 * k + 3], xhi[4 * k + 3]));
                    vst1q_u8(w + (size_t)k * 64u, vorrq_u8(p0, p1));
                }
                w += 128;
            }
            if (b & 1) {
                uint8x16_t r0 = vorrq_u8(
                    neon_map_byte(e1_lo[0], e1_hi[0], xlo[0], xhi[0]),
                    neon_map_byte(e1_lo[1], e1_hi[1], xlo[1], xhi[1]));
                uint8x16_t r1 = vorrq_u8(
                    neon_map_byte(e1_lo[2], e1_hi[2], xlo[2], xhi[2]),
                    neon_map_byte(e1_lo[3], e1_hi[3], xlo[3], xhi[3]));
                uint8x16_t r2 = vorrq_u8(
                    neon_map_byte(e1_lo[4], e1_hi[4], xlo[4], xhi[4]),
                    neon_map_byte(e1_lo[5], e1_hi[5], xlo[5], xhi[5]));
                uint8x16_t r3 = vorrq_u8(
                    neon_map_byte(e1_lo[6], e1_hi[6], xlo[6], xhi[6]),
                    neon_map_byte(e1_lo[7], e1_hi[7], xlo[7], xhi[7]));
                vst1q_u8(w, vorrq_u8(vorrq_u8(r0, r1), vorrq_u8(r2, r3)));
            }
        }
    }
}

static void reconstruct_blocks_simd(const SimdHelperTable *hts, uint8_t * const *wires,
                                    int n, uint8_t *out, size_t blk_start, size_t blk_end) {
    const uint8x16_t m0f = vdupq_n_u8(0x0fu);
    const size_t TILE_BLKS = (n <= 16) ? 32u : 1024u; /* 16 KiB L1D tile for n<=16; 512 KiB L2 tile for n>=20 */

    for (size_t tb = blk_start; tb < blk_end; tb += TILE_BLKS) {
        size_t te = tb + TILE_BLKS;
        if (te > blk_end) te = blk_end;
        memset(out + tb * 512u, 0, (te - tb) * 512u);

        for (int j = 0; j < n; j++) {
            const SimdHelperTable *ht = &hts[j];
            int b = ht->b;
            if (b == 0) continue;
            const uint8_t *wj = wires[j];
            size_t wstride = (size_t)b * 64u;

            if (b == 8) {
                uint8x16_t rlo = vld1q_u8(ht->neon_rec8_lo);
                uint8x16_t rhi = vld1q_u8(ht->neon_rec8_hi);
                for (size_t blk = tb; blk < te; blk++) {
                    const uint8_t *w = wj + blk * 512u;
                    uint8_t *d = out + blk * 512u;
                    for (size_t off = 0; off < 512; off += 16) {
                        uint8x16_t p = vld1q_u8(w + off);
                        uint8x16_t c = neon_map_byte(rlo, rhi, vandq_u8(p, m0f), vshrq_n_u8(p, 4));
                        vst1q_u8(d + off, veorq_u8(vld1q_u8(d + off), c));
                    }
                }
                continue;
            }

            if (b == 4) {
                uint8x16_t r4 = vld1q_u8(ht->neon_rec4);
                for (size_t blk = tb; blk < te; blk++) {
                    const uint8_t *w = wj + blk * 256u;
                    uint8_t *d = out + blk * 512u;
                    for (int k = 0; k < 4; k++) {
                        for (size_t q = 0; q < 64; q += 16) {
                            uint8x16_t p = vld1q_u8(w + (size_t)k * 64u + q);
                            uint8x16_t c0 = vqtbl1q_u8(r4, vandq_u8(p, m0f));
                            uint8x16_t c1 = vqtbl1q_u8(r4, vshrq_n_u8(p, 4));
                            uint8_t *d0 = d + (size_t)(2 * k) * 64u + q;
                            uint8_t *d1 = d + (size_t)(2 * k + 1) * 64u + q;
                            vst1q_u8(d0, veorq_u8(vld1q_u8(d0), c0));
                            vst1q_u8(d1, veorq_u8(vld1q_u8(d1), c1));
                        }
                    }
                }
                continue;
            }

            uint8x16_t r4 = vld1q_u8(ht->neon_rec4);
            uint8x16_t r2_0 = vld1q_u8(ht->neon_rec2_slot0);
            uint8x16_t r2_1 = vld1q_u8(ht->neon_rec2_slot1);
            uint8x16_t r1_0 = vld1q_u8(ht->neon_rec1_bit[0]);
            uint8x16_t r1_1 = vld1q_u8(ht->neon_rec1_bit[1]);
            uint8x16_t r1_2 = vld1q_u8(ht->neon_rec1_bit[2]);
            uint8x16_t r1_3 = vld1q_u8(ht->neon_rec1_bit[3]);

            for (size_t blk = tb; blk < te; blk++) {
                const uint8_t *wb = wj + blk * wstride;
                uint8_t *db = out + blk * 512u;
                for (size_t q = 0; q < 64; q += 16) {
                    uint8x16_t a0 = vld1q_u8(db + 0 + q);
                    uint8x16_t a1 = vld1q_u8(db + 64 + q);
                    uint8x16_t a2 = vld1q_u8(db + 128 + q);
                    uint8x16_t a3 = vld1q_u8(db + 192 + q);
                    uint8x16_t a4 = vld1q_u8(db + 256 + q);
                    uint8x16_t a5 = vld1q_u8(db + 320 + q);
                    uint8x16_t a6 = vld1q_u8(db + 384 + q);
                    uint8x16_t a7 = vld1q_u8(db + 448 + q);
                    const uint8_t *w = wb + q;

                    if (b & 4) {
                        uint8x16_t p0 = vld1q_u8(w + 0);
                        uint8x16_t p1 = vld1q_u8(w + 64);
                        uint8x16_t p2 = vld1q_u8(w + 128);
                        uint8x16_t p3 = vld1q_u8(w + 192);
                        a0 = veorq_u8(a0, vqtbl1q_u8(r4, vandq_u8(p0, m0f)));
                        a1 = veorq_u8(a1, vqtbl1q_u8(r4, vshrq_n_u8(p0, 4)));
                        a2 = veorq_u8(a2, vqtbl1q_u8(r4, vandq_u8(p1, m0f)));
                        a3 = veorq_u8(a3, vqtbl1q_u8(r4, vshrq_n_u8(p1, 4)));
                        a4 = veorq_u8(a4, vqtbl1q_u8(r4, vandq_u8(p2, m0f)));
                        a5 = veorq_u8(a5, vqtbl1q_u8(r4, vshrq_n_u8(p2, 4)));
                        a6 = veorq_u8(a6, vqtbl1q_u8(r4, vandq_u8(p3, m0f)));
                        a7 = veorq_u8(a7, vqtbl1q_u8(r4, vshrq_n_u8(p3, 4)));
                        w += 256;
                    }
                    if (b & 2) {
                        uint8x16_t q0 = vld1q_u8(w + 0);
                        uint8x16_t q1 = vld1q_u8(w + 64);
                        uint8x16_t q0l = vandq_u8(q0, m0f), q0h = vshrq_n_u8(q0, 4);
                        uint8x16_t q1l = vandq_u8(q1, m0f), q1h = vshrq_n_u8(q1, 4);
                        a0 = veorq_u8(a0, vqtbl1q_u8(r2_0, q0l));
                        a1 = veorq_u8(a1, vqtbl1q_u8(r2_1, q0l));
                        a2 = veorq_u8(a2, vqtbl1q_u8(r2_0, q0h));
                        a3 = veorq_u8(a3, vqtbl1q_u8(r2_1, q0h));
                        a4 = veorq_u8(a4, vqtbl1q_u8(r2_0, q1l));
                        a5 = veorq_u8(a5, vqtbl1q_u8(r2_1, q1l));
                        a6 = veorq_u8(a6, vqtbl1q_u8(r2_0, q1h));
                        a7 = veorq_u8(a7, vqtbl1q_u8(r2_1, q1h));
                        w += 128;
                    }
                    if (b & 1) {
                        uint8x16_t r = vld1q_u8(w);
                        uint8x16_t rl = vandq_u8(r, m0f), rh = vshrq_n_u8(r, 4);
                        a0 = veorq_u8(a0, vqtbl1q_u8(r1_0, rl));
                        a1 = veorq_u8(a1, vqtbl1q_u8(r1_1, rl));
                        a2 = veorq_u8(a2, vqtbl1q_u8(r1_2, rl));
                        a3 = veorq_u8(a3, vqtbl1q_u8(r1_3, rl));
                        a4 = veorq_u8(a4, vqtbl1q_u8(r1_0, rh));
                        a5 = veorq_u8(a5, vqtbl1q_u8(r1_1, rh));
                        a6 = veorq_u8(a6, vqtbl1q_u8(r1_2, rh));
                        a7 = veorq_u8(a7, vqtbl1q_u8(r1_3, rh));
                    }

                    vst1q_u8(db + 0 + q, a0);
                    vst1q_u8(db + 64 + q, a1);
                    vst1q_u8(db + 128 + q, a2);
                    vst1q_u8(db + 192 + q, a3);
                    vst1q_u8(db + 256 + q, a4);
                    vst1q_u8(db + 320 + q, a5);
                    vst1q_u8(db + 384 + q, a6);
                    vst1q_u8(db + 448 + q, a7);
                }
            }
        }
    }
}

/* ============================================================================
 * BACKEND 3: Portable Scalar C11 Fallback (Identical 512B Wire Format)
 * ============================================================================ */
#else

static void extract_blocks_simd(const SimdHelperTable *ht, const uint8_t *in,
                                uint8_t *wire, size_t blk_start, size_t blk_end) {
    int b = ht->b;
    if (b == 0) return;
    size_t wstride = (size_t)b * 64u;
    for (size_t blk = blk_start; blk < blk_end; blk++) {
        const uint8_t *s = in + blk * 512u;
        uint8_t *w = wire + blk * wstride;
        if (b == 8) {
            for (size_t i = 0; i < 512; i++) w[i] = ht->ext8_lut[s[i]];
            continue;
        }
        if (b & 4) {
            for (int k = 0; k < 4; k++) {
                for (int i = 0; i < 64; i++) {
                    w[k * 64 + i] = (uint8_t)(ht->ext4_lut[s[(2 * k) * 64 + i]] |
                                              (ht->ext4_lut[s[(2 * k + 1) * 64 + i]] << 4));
                }
            }
            w += 256;
        }
        if (b & 2) {
            for (int k = 0; k < 2; k++) {
                for (int i = 0; i < 64; i++) {
                    w[k * 64 + i] = (uint8_t)(ht->ext2_lut[s[(4 * k) * 64 + i]] |
                                              (ht->ext2_lut[s[(4 * k + 1) * 64 + i]] << 2) |
                                              (ht->ext2_lut[s[(4 * k + 2) * 64 + i]] << 4) |
                                              (ht->ext2_lut[s[(4 * k + 3) * 64 + i]] << 6));
                }
            }
            w += 128;
        }
        if (b & 1) {
            for (int i = 0; i < 64; i++) {
                uint8_t acc = 0;
                for (int t = 0; t < 8; t++) {
                    acc |= (uint8_t)(ht->ext1_lut[s[t * 64 + i]] << t);
                }
                w[i] = acc;
            }
        }
    }
}

static void reconstruct_blocks_simd(const SimdHelperTable *hts, uint8_t * const *wires,
                                    int n, uint8_t *out, size_t blk_start, size_t blk_end) {
    memset(out + blk_start * 512u, 0, (blk_end - blk_start) * 512u);
    for (int j = 0; j < n; j++) {
        const SimdHelperTable *ht = &hts[j];
        int b = ht->b;
        if (b == 0) continue;
        size_t wstride = (size_t)b * 64u;
        for (size_t blk = blk_start; blk < blk_end; blk++) {
            const uint8_t *w = wires[j] + blk * wstride;
            uint8_t *d = out + blk * 512u;
            if (b == 8) {
                for (size_t i = 0; i < 512; i++) d[i] ^= ht->rec8_lut[w[i]];
                continue;
            }
            if (b & 4) {
                for (int k = 0; k < 4; k++) {
                    for (int i = 0; i < 64; i++) {
                        uint8_t p = w[k * 64 + i];
                        d[(2 * k) * 64 + i]     ^= ht->rec4_lut[p & 0x0fu];
                        d[(2 * k + 1) * 64 + i] ^= ht->rec4_lut[p >> 4];
                    }
                }
                w += 256;
            }
            if (b & 2) {
                for (int k = 0; k < 2; k++) {
                    for (int i = 0; i < 64; i++) {
                        uint8_t p = w[k * 64 + i];
                        d[(4 * k) * 64 + i]     ^= ht->rec2_lut[p & 3u];
                        d[(4 * k + 1) * 64 + i] ^= ht->rec2_lut[(p >> 2) & 3u];
                        d[(4 * k + 2) * 64 + i] ^= ht->rec2_lut[(p >> 4) & 3u];
                        d[(4 * k + 3) * 64 + i] ^= ht->rec2_lut[(p >> 6) & 3u];
                    }
                }
                w += 128;
            }
            if (b & 1) {
                for (int i = 0; i < 64; i++) {
                    uint8_t p = w[i];
                    for (int t = 0; t < 8; t++) {
                        if ((p >> t) & 1u) d[t * 64 + i] ^= ht->rec1_val;
                    }
                }
            }
        }
    }
}
#endif

/* ============================================================================
 * Multi-Threaded Benchmark Harness (Anti-DSE, Rotating Offsets)
 * ============================================================================ */

typedef struct {
    const SimdHelperTable *hts;
    uint8_t **shards;
    uint8_t **wires;
    uint8_t *recovered;
    int n;
    size_t blk_start;
    size_t blk_end;
    int iters;
    int mode; /* 0 = extract all helpers, 1 = reconstruct */
    uint64_t checksum;
} ThreadJob;

static void *worker_fn(void *arg) {
    ThreadJob *job = (ThreadJob *)arg;
    uint64_t acc = 0;
    if (job->mode == 0) {
        for (int it = 0; it < job->iters; it++) {
            for (int j = 0; j < job->n; j++) {
                if (job->hts[j].b == 0) continue;
                extract_blocks_simd(&job->hts[j], job->shards[j], job->wires[j],
                                    job->blk_start, job->blk_end);
                acc ^= job->wires[j][(job->blk_start + (size_t)it) %
                                     ((job->blk_end - job->blk_start) * (size_t)job->hts[j].b * 64u)];
            }
        }
    } else {
        for (int it = 0; it < job->iters; it++) {
            reconstruct_blocks_simd(job->hts, job->wires, job->n, job->recovered,
                                    job->blk_start, job->blk_end);
            acc ^= job->recovered[job->blk_start * 512u + (size_t)(it * 64) % 512u];
        }
    }
    job->checksum = acc;
    return NULL;
}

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

static double run_parallel(int nthreads, int mode, int iters, size_t num_blks,
                           const SimdHelperTable *hts, uint8_t **shards,
                           uint8_t **wires, uint8_t *recovered, int n) {
    pthread_t th[64];
    ThreadJob jobs[64];
    if (nthreads > 64) nthreads = 64;

    double t0 = now_sec();
    if (nthreads == 1) {
        jobs[0].hts = hts;
        jobs[0].shards = shards;
        jobs[0].wires = wires;
        jobs[0].recovered = recovered;
        jobs[0].n = n;
        jobs[0].blk_start = 0;
        jobs[0].blk_end = num_blks;
        jobs[0].iters = iters;
        jobs[0].mode = mode;
        jobs[0].checksum = 0;
        worker_fn(&jobs[0]);
        g_anti_dse_sink ^= jobs[0].checksum;
    } else {
        for (int t = 0; t < nthreads; t++) {
            size_t b0 = (num_blks * (size_t)t) / (size_t)nthreads;
            size_t b1 = (num_blks * (size_t)(t + 1)) / (size_t)nthreads;
            jobs[t].hts = hts;
            jobs[t].shards = shards;
            jobs[t].wires = wires;
            jobs[t].recovered = recovered;
            jobs[t].n = n;
            jobs[t].blk_start = b0;
            jobs[t].blk_end = b1;
            jobs[t].iters = iters;
            jobs[t].mode = mode;
            jobs[t].checksum = 0;
            pthread_create(&th[t], NULL, worker_fn, &jobs[t]);
        }
        for (int t = 0; t < nthreads; t++) {
            pthread_join(th[t], NULL);
            g_anti_dse_sink ^= jobs[t].checksum;
        }
    }
    return (now_sec() - t0) / (double)iters;
}

int main(int argc, char **argv) {
    size_t shard_mib = 16;
    int iters = 20;
    int mt_threads = 4;
    if (argc >= 2) shard_mib = (size_t)atoi(argv[1]);
    if (argc >= 3) iters = atoi(argv[2]);
    if (argc >= 4) mt_threads = atoi(argv[3]);

    size_t L = shard_mib * 1024u * 1024u;
    if ((L % 512u) != 0) {
        fprintf(stderr, "Shard size must be a multiple of 512 bytes\n");
        return 1;
    }
    size_t num_blks = L / 512u;

    gf_init();

    const char *backend_str =
#if BACKEND_GFNI
        "AVX-512 GFNI (VGF2P8AFFINEQB Split-Slice)";
#elif BACKEND_NEON
        "ARM64 NEON (vqtbl1q_u8 Split-Slice)";
#else
        "Portable Scalar C11 (Split-Slice)";
#endif

    printf("========================================================================================\n");
    printf("Wire-Rate Vectorized GF(256) (0x11d) Trace-Repair Benchmark & SHA-256 Verifier\n");
    printf("Backend: %s | Shard: %zu MiB | Iters: %d | MT: %d threads\n",
           backend_str, shard_mib, iters, mt_threads);
    printf("========================================================================================\n");

    for (int si = 0; si < NUM_SIMD_SCHEMES; si++) {
        const SimdTraceScheme *sc = &SIMD_SCHEMES[si];
        int n = sc->n;

        uint8_t *shards[SIMD_MAX_N];
        uint8_t *wires[SIMD_MAX_N];
        SimdHelperTable hts[SIMD_MAX_N];
        int tot_bits = 0, wan_bits = 0, active_helpers = 0;
        size_t tot_wire_bytes = 0, wan_wire_bytes = 0;

        for (int j = 0; j < n; j++) {
            shards[j] = (uint8_t *)alloc_aligned64(L);
            build_simd_helper_table(&hts[j], sc->b_bits[j], sc->betas[j], sc->weights[j]);
            size_t wb = (L * (size_t)sc->b_bits[j]) / 8u;
            wires[j] = wb ? (uint8_t *)alloc_aligned64(wb) : NULL;
            tot_bits += sc->b_bits[j];
            tot_wire_bytes += wb;
            if (sc->b_bits[j] > 0) active_helpers++;
            if (j >= sc->wan_start) {
                wan_bits += sc->b_bits[j];
                wan_wire_bytes += wb;
            }
        }
        uint8_t *recovered = (uint8_t *)alloc_aligned64(L);

        encode_from_H(sc, shards, L);

        /* Record SHA-256 of original target erased shard */
        uint8_t orig_sha[32], rec_sha[32];
        sha256_buf(shards[sc->target], L, orig_sha);

        /* Warmup + 100% Bit-Exact SHA-256 verification */
        for (int j = 0; j < n; j++) {
            if (hts[j].b == 0) continue;
            extract_blocks_simd(&hts[j], shards[j], wires[j], 0, num_blks);
        }
        reconstruct_blocks_simd(hts, wires, n, recovered, 0, num_blks);
        sha256_buf(recovered, L, rec_sha);
        int match = (memcmp(orig_sha, rec_sha, 32) == 0);
        if (!match) {
            fprintf(stderr, "FATAL: SHA-256 mismatch on %s!\n", sc->name);
            return 2;
        }

        /* Extra erasure verification for MR-LRC (2 erased) and C22 2D MR Grid (4-cycle erased) */
        const char *extra_check = "";
        if (sc->num_erased == 2) {
            /* MR-LRC T_{3x12}(0,1,2): verify 2nd erased shard (0,1) via Site-0 local XOR */
            uint8_t *rec2 = (uint8_t *)alloc_aligned64(L);
            memcpy(rec2, recovered, L);
            for (int j = 2; j < 12; j++) {
                for (size_t i = 0; i < L; i++) rec2[i] ^= shards[j][i];
            }
            uint8_t s2o[32], s2r[32];
            sha256_buf(shards[sc->erased[1]], L, s2o);
            sha256_buf(rec2, L, s2r);
            free(rec2);
            if (memcmp(s2o, s2r, 32) != 0) {
                fprintf(stderr, "FATAL: 2nd erased shard SHA-256 mismatch on %s!\n", sc->name);
                return 3;
            }
            extra_check = " + 2nd shard local-XOR PASS";
        } else if (sc->num_erased == 4) {
            /* C22 T_{3x17}(1,1,2) 4-cycle {0, 1, 17, 18}:
             * c_{0,1} = c_{0,0} ^ XOR_{j=2..16} c_{0,j}
             * c_{1,0} = c_{0,0} ^ c_{2,0}
             * c_{1,1} = c_{0,1} ^ c_{2,1}
             */
            uint8_t *r01 = (uint8_t *)alloc_aligned64(L);
            uint8_t *r10 = (uint8_t *)alloc_aligned64(L);
            uint8_t *r11 = (uint8_t *)alloc_aligned64(L);
            memcpy(r01, recovered, L);
            for (int j = 2; j < 17; j++) {
                for (size_t i = 0; i < L; i++) r01[i] ^= shards[j][i];
            }
            for (size_t i = 0; i < L; i++) {
                r10[i] = (uint8_t)(recovered[i] ^ shards[34][i]);
                r11[i] = (uint8_t)(r01[i] ^ shards[35][i]);
            }
            uint8_t o1[32], d1[32], o2[32], d2[32], o3[32], d3[32];
            sha256_buf(shards[1], L, o1);  sha256_buf(r01, L, d1);
            sha256_buf(shards[17], L, o2); sha256_buf(r10, L, d2);
            sha256_buf(shards[18], L, o3); sha256_buf(r11, L, d3);
            free(r01); free(r10); free(r11);
            if (memcmp(o1, d1, 32) != 0 || memcmp(o2, d2, 32) != 0 || memcmp(o3, d3, 32) != 0) {
                fprintf(stderr, "FATAL: 4-cycle extra shard SHA-256 mismatch on %s!\n", sc->name);
                return 4;
            }
            extra_check = " + all 4-cycle shards (0,1),(1,0),(1,1) XOR PASS";
        }

        /* 1T Benchmarks */
        double t_ext_1t = run_parallel(1, 0, iters, num_blks, hts, shards, wires, recovered, n);
        double t_rec_1t = run_parallel(1, 1, iters, num_blks, hts, shards, wires, recovered, n);
        double ext_1t_gbs = ((double)L * (double)active_helpers) / (t_ext_1t * 1e9);
        double rec_1t_out_gbs = (double)L / (t_rec_1t * 1e9);
        double rec_1t_wire_gbs = (double)tot_wire_bytes / (t_rec_1t * 1e9);

        /* Multi-Thread Benchmarks */
        double t_ext_mt = run_parallel(mt_threads, 0, iters, num_blks, hts, shards, wires, recovered, n);
        double t_rec_mt = run_parallel(mt_threads, 1, iters, num_blks, hts, shards, wires, recovered, n);
        double ext_mt_gbs = ((double)L * (double)active_helpers) / (t_ext_mt * 1e9);
        double rec_mt_out_gbs = (double)L / (t_rec_mt * 1e9);
        double rec_mt_wire_gbs = (double)tot_wire_bytes / (t_rec_mt * 1e9);

        char hex[65];
        sha256_hex(rec_sha, hex);
        double saved_pct = 100.0 * (double)(sc->naive_wan_bits - wan_bits) / (double)sc->naive_wan_bits;

        printf("\n[%s]\n", sc->name);
        printf("  Wire download  : %d WAN bits/byte (total=%d, naive=%d, saved=%.2f%%) | %.2f MiB WAN / %.2f MiB tot\n",
               wan_bits, tot_bits, sc->naive_wan_bits, saved_pct,
               (double)wan_wire_bytes / (1024.0 * 1024.0),
               (double)tot_wire_bytes / (1024.0 * 1024.0));
        printf("  SHA-256 check  : PASS (prefix %.16s...)%s\n", hex, extra_check);
        printf("  1T Helper ext  : %6.2f GB/s input scan (%d helpers, %.3f ms)\n",
               ext_1t_gbs, active_helpers, t_ext_1t * 1000.0);
        printf("  1T Reconstruct : %6.2f GB/s recovered out | %6.2f GB/s wire ingest (%.3f ms)\n",
               rec_1t_out_gbs, rec_1t_wire_gbs, t_rec_1t * 1000.0);
        printf("  %dT Helper ext  : %6.2f GB/s input scan (%.3f ms)\n",
               mt_threads, ext_mt_gbs, t_ext_mt * 1000.0);
        printf("  %dT Reconstruct : %6.2f GB/s recovered out | %6.2f GB/s wire ingest (%.3f ms)\n",
               mt_threads, rec_mt_out_gbs, rec_mt_wire_gbs, t_rec_mt * 1000.0);

        for (int j = 0; j < n; j++) {
            free(shards[j]);
            free(wires[j]);
        }
        free(recovered);
    }

    printf("\nAll %d schemes passed 100%% bit-exact SHA-256 verification (anti-DSE sink=0x%llx).\n",
           NUM_SIMD_SCHEMES, (unsigned long long)g_anti_dse_sink);
    return 0;
}
