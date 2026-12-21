/*
 * bench_normone_68b.c: Buffer-Isolated C11/SIMD Codec & FIPS 180-4 SHA-256 Verifier
 * for Norm-One T_{3x17}(1, 1, 2) over GF(256) [0x11d].
 *
 * Implements and cryptographically verifies BOTH:
 *   - Phase-1 single-target trace repair: 60 WAN bits/byte (Site 1 = 0b, Site 2 = 60b;
 *     -50.0% vs exact 120b full-symbol remote minimum; 53 <= P1 <= 60 for F_2-linear).
 *   - Completed 4-cycle trace repair: 68 WAN bits/byte (60b P1 + 8b P2 strictly from
 *     Site-2 erased-column shards (2,0) and (2,col_d); -43.3% vs 120b; 60 <= 4C <= 68
 *     for two-stage Site-2-absorbed F_2-linear schemes; +16b Site-1 delivery = 84b vs 136b,
 *     -38.2%).
 *   - Local Site-0 reads: 120 local bits/byte (all 15 surviving local shards read in full).
 *
 * Verifies BOTH independent semilinear orbit representatives covering all 408 4-cycles
 * (1,632 (4-cycle, target) pairs under an order-816 semilinear automorphism group):
 *   - Orbit A (QR,  d=1): erased 4-cycle {(0,0), (0,1), (1,0), (1,1)}
 *   - Orbit B (QNR, d=3): erased 4-cycle {(0,0), (0,3), (1,0), (1,3)}
 *
 * Buffer isolation guarantee:
 *   - Each remote Site-2 helper reads ONLY its own shard buffer and emits ONLY its packed
 *     b_j-bit/byte compressed wire buffer (0 wasted bits; Site 1 sends 0 bytes).
 *   - The Site-0 decoder struct contains ONLY pointers to the 15 surviving local Site-0
 *     shards (erased local pointers are NULL; zero pointers to Site-1 or Site-2 shards
 *     exist in the decoder context) plus the 60b P1 and 8b P2 compressed WAN buffers.
 *   - Includes positive SHA-256 verification (1T, 4T, MT) and negative-control 1-bit WAN
 *     corruption checks on both P1 and P2 payloads.
 *
 * Build (native SIMD, zero warnings):
 *   cc -O3 -std=c11 -Wall -Wextra -Werror -D_POSIX_C_SOURCE=200809L -march=native -pthread \
 *      bench_normone_68b.c -o bench_normone_68b
 * Build (portable scalar C11, zero warnings):
 *   cc -O3 -std=c11 -Wall -Wextra -Werror -D_POSIX_C_SOURCE=200809L -DP2_PORTABLE_SCALAR -pthread \
 *      bench_normone_68b.c -o bench_normone_68b_scalar
 */

#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if !defined(P2_PORTABLE_SCALAR) && defined(__AVX512F__) && defined(__AVX512BW__) && defined(__GFNI__)
#include <immintrin.h>
#define BACKEND_GFNI 1
#define BACKEND_NEON 0
#elif !defined(P2_PORTABLE_SCALAR) && (defined(__aarch64__) || defined(__ARM_NEON))
#include <arm_neon.h>
#define BACKEND_GFNI 0
#define BACKEND_NEON 1
#else
#define BACKEND_GFNI 0
#define BACKEND_NEON 0
#endif

#include "bench_normone_68b_tables.h"

static volatile uint64_t g_anti_dse_sink = 0;

/* ============================================================================
 * Self-Contained FIPS 180-4 SHA-256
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
    static const char *HEX = "0123456789abcdef";
    for (int i = 0; i < 32; i++) {
        hex[2 * i]     = HEX[d[i] >> 4];
        hex[2 * i + 1] = HEX[d[i] & 15];
    }
    hex[64] = '\0';
}

/* ============================================================================
 * GF(256) [0x11d] Arithmetic & Systematic Codeword Encoder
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

static void encode_normone_codeword(uint8_t **shards, size_t L, uint64_t seed) {
    uint8_t A[NORMONE_R][NORMONE_N];
    memcpy(A, NORMONE_H, sizeof(A));
    int piv_cols[NORMONE_R];
    int is_piv[NORMONE_N];
    memset(is_piv, 0, sizeof(is_piv));

    int row_idx = 0;
    for (int col = 0; col < NORMONE_N && row_idx < NORMONE_R; col++) {
        int piv = -1;
        for (int rr = row_idx; rr < NORMONE_R; rr++) {
            if (A[rr][col] != 0) { piv = rr; break; }
        }
        if (piv < 0) continue;
        for (int c = 0; c < NORMONE_N; c++) {
            uint8_t tmp = A[row_idx][c];
            A[row_idx][c] = A[piv][c];
            A[piv][c] = tmp;
        }
        uint8_t invp = gf_inv_tbl[A[row_idx][col]];
        for (int c = 0; c < NORMONE_N; c++) A[row_idx][c] = gf_mul_tbl[A[row_idx][c]][invp];
        for (int rr = 0; rr < NORMONE_R; rr++) {
            if (rr != row_idx && A[rr][col] != 0) {
                uint8_t fac = A[rr][col];
                for (int c = 0; c < NORMONE_N; c++) A[rr][c] ^= gf_mul_tbl[fac][A[row_idx][c]];
            }
        }
        piv_cols[row_idx] = col;
        is_piv[col] = 1;
        row_idx++;
    }
    if (row_idx != NORMONE_R) {
        fprintf(stderr, "FATAL: parity-check matrix rank %d != %d\n", row_idx, NORMONE_R);
        exit(2);
    }

    uint64_t rng = seed;
    for (int c = 0; c < NORMONE_N; c++) {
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
        for (int c = 0; c < NORMONE_N; c++) {
            if (!is_piv[c] && A[pi][c] != 0) {
                const uint8_t *src = shards[c];
                const uint8_t *mul = gf_mul_tbl[A[pi][c]];
                for (size_t i = 0; i < L; i++) dst[i] ^= mul[src[i]];
            }
        }
    }

    /* Spot-check H * cw == 0 on first 64 bytes */
    for (int r = 0; r < NORMONE_R; r++) {
        for (size_t i = 0; i < 64 && i < L; i++) {
            uint8_t acc = 0;
            for (int c = 0; c < NORMONE_N; c++) {
                if (NORMONE_H[r][c]) acc ^= gf_mul_tbl[NORMONE_H[r][c]][shards[c][i]];
            }
            if (acc != 0) {
                fprintf(stderr, "FATAL: encoded codeword failed H*cw=0 at row %d byte %zu\n", r, i);
                exit(3);
            }
        }
    }
}

/* ============================================================================
 * Split-Slice Precomputed Tables & Kernels (GFNI / NEON / Portable Scalar)
 * ============================================================================ */

typedef struct {
    int b;
    uint8_t ext8_lut[256];
    uint8_t rec8_lut[256];
    uint8_t ext4_lut[256];
    uint8_t rec4_lut[16];
    uint8_t ext2_lut[256];
    uint8_t rec2_lut[4];
    uint8_t ext1_lut[256];
    uint8_t rec1_val;

    uint64_t gfni_ext8;
    uint64_t gfni_rec8;
    uint64_t gfni_ext4[2];
    uint64_t gfni_rec4[2];
    uint64_t gfni_ext2[4];
    uint64_t gfni_rec2[4];
    uint64_t gfni_ext1[8];
    uint64_t gfni_rec1[8];

    uint8_t neon_ext8_lo[16], neon_ext8_hi[16];
    uint8_t neon_rec8_lo[16], neon_rec8_hi[16];
    uint8_t neon_ext4_lo[2][16], neon_ext4_hi[2][16];
    uint8_t neon_rec4[16];
    uint8_t neon_ext2_lo[4][16], neon_ext2_hi[4][16];
    uint8_t neon_rec2_slot0[16], neon_rec2_slot1[16];
    uint8_t neon_ext1_lo[8][16], neon_ext1_hi[8][16];
    uint8_t neon_rec1_bit[4][16];
} SimdHelperTable;

static uint8_t beta_dot_mask(uint8_t beta) {
    uint8_t m = 0;
    for (int k = 0; k < 8; k++) {
        if (gf_tr_tbl[gf_mul_tbl[beta][1u << k]]) m |= (uint8_t)(1u << k);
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
            if ((W[s] >> k) & 1) rm |= (uint8_t)(1u << (in_shift + s));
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
    }
}

/* Always-available portable scalar split-slice kernels */
static void extract_blocks_scalar(const SimdHelperTable *ht, const uint8_t *in,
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
            for (int k = 0; k < 4; k++)
                for (int i = 0; i < 64; i++)
                    w[k * 64 + i] = (uint8_t)(ht->ext4_lut[s[(2 * k) * 64 + i]] |
                                              (ht->ext4_lut[s[(2 * k + 1) * 64 + i]] << 4));
            w += 256;
        }
        if (b & 2) {
            for (int k = 0; k < 2; k++)
                for (int i = 0; i < 64; i++)
                    w[k * 64 + i] = (uint8_t)(ht->ext2_lut[s[(4 * k) * 64 + i]] |
                                              (ht->ext2_lut[s[(4 * k + 1) * 64 + i]] << 2) |
                                              (ht->ext2_lut[s[(4 * k + 2) * 64 + i]] << 4) |
                                              (ht->ext2_lut[s[(4 * k + 3) * 64 + i]] << 6));
            w += 128;
        }
        if (b & 1) {
            for (int i = 0; i < 64; i++) {
                uint8_t acc = 0;
                for (int t = 0; t < 8; t++) acc |= (uint8_t)(ht->ext1_lut[s[t * 64 + i]] << t);
                w[i] = acc;
            }
        }
    }
}

static void reconstruct_blocks_scalar(const SimdHelperTable *hts, const uint8_t * const *wires,
                                      int n, uint8_t *out, size_t blk_start, size_t blk_end) {
    memset(out + blk_start * 512u, 0, (blk_end - blk_start) * 512u);
    for (int j = 0; j < n; j++) {
        const SimdHelperTable *ht = &hts[j];
        int b = ht->b;
        if (b == 0) continue;
        if (b == 8) {
            for (size_t blk = blk_start; blk < blk_end; blk++) {
                const uint8_t *w = wires[j] + blk * 512u;
                uint8_t *d = out + blk * 512u;
                for (size_t i = 0; i < 512; i++) d[i] ^= ht->rec8_lut[w[i]];
            }
            continue;
        }
        size_t wstride = (size_t)b * 64u;
        for (size_t blk = blk_start; blk < blk_end; blk++) {
            const uint8_t *w = wires[j] + blk * wstride;
            uint8_t *d = out + blk * 512u;
            if (b & 4) {
                for (int k = 0; k < 4; k++)
                    for (int i = 0; i < 64; i++) {
                        uint8_t p = w[k * 64 + i];
                        d[(2 * k) * 64 + i]     ^= ht->rec4_lut[p & 0x0fu];
                        d[(2 * k + 1) * 64 + i] ^= ht->rec4_lut[p >> 4];
                    }
                w += 256;
            }
            if (b & 2) {
                for (int k = 0; k < 2; k++)
                    for (int i = 0; i < 64; i++) {
                        uint8_t p = w[k * 64 + i];
                        d[(4 * k) * 64 + i]     ^= ht->rec2_lut[p & 3u];
                        d[(4 * k + 1) * 64 + i] ^= ht->rec2_lut[(p >> 2) & 3u];
                        d[(4 * k + 2) * 64 + i] ^= ht->rec2_lut[(p >> 4) & 3u];
                        d[(4 * k + 3) * 64 + i] ^= ht->rec2_lut[(p >> 6) & 3u];
                    }
                w += 128;
            }
            if (b & 1) {
                for (int i = 0; i < 64; i++) {
                    uint8_t p = w[i];
                    for (int t = 0; t < 8; t++)
                        if ((p >> t) & 1u) d[t * 64 + i] ^= ht->rec1_val;
                }
            }
        }
    }
}

static void xor_buf_scalar(uint8_t *dst, const uint8_t *src, size_t nbytes) {
    for (size_t i = 0; i < nbytes; i++) dst[i] ^= src[i];
}

static void xor2_buf_scalar(uint8_t *dst, const uint8_t *a_in, const uint8_t *b_in, size_t nbytes) {
    for (size_t i = 0; i < nbytes; i++) dst[i] = (uint8_t)(a_in[i] ^ b_in[i]);
}

#if BACKEND_GFNI
static void extract_blocks_native(const SimdHelperTable *ht, const uint8_t *in,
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
                _mm512_storeu_si512((void *)(w + t * 64), _mm512_gf2p8affine_epi64_epi8(x, m8, 0));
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
            _mm512_storeu_si512((void *)(w + 0),   _mm512_or_si512(_mm512_gf2p8affine_epi64_epi8(x0, m4_0, 0), _mm512_gf2p8affine_epi64_epi8(x1, m4_1, 0)));
            _mm512_storeu_si512((void *)(w + 64),  _mm512_or_si512(_mm512_gf2p8affine_epi64_epi8(x2, m4_0, 0), _mm512_gf2p8affine_epi64_epi8(x3, m4_1, 0)));
            _mm512_storeu_si512((void *)(w + 128), _mm512_or_si512(_mm512_gf2p8affine_epi64_epi8(x4, m4_0, 0), _mm512_gf2p8affine_epi64_epi8(x5, m4_1, 0)));
            _mm512_storeu_si512((void *)(w + 192), _mm512_or_si512(_mm512_gf2p8affine_epi64_epi8(x6, m4_0, 0), _mm512_gf2p8affine_epi64_epi8(x7, m4_1, 0)));
            w += 256;
        }
        if (b & 2) {
            __m512i q0 = _mm512_ternarylogic_epi32(_mm512_gf2p8affine_epi64_epi8(x0, m2_0, 0), _mm512_gf2p8affine_epi64_epi8(x1, m2_1, 0), _mm512_gf2p8affine_epi64_epi8(x2, m2_2, 0), 0xFE);
            q0 = _mm512_or_si512(q0, _mm512_gf2p8affine_epi64_epi8(x3, m2_3, 0));
            __m512i q1 = _mm512_ternarylogic_epi32(_mm512_gf2p8affine_epi64_epi8(x4, m2_0, 0), _mm512_gf2p8affine_epi64_epi8(x5, m2_1, 0), _mm512_gf2p8affine_epi64_epi8(x6, m2_2, 0), 0xFE);
            q1 = _mm512_or_si512(q1, _mm512_gf2p8affine_epi64_epi8(x7, m2_3, 0));
            _mm512_storeu_si512((void *)(w + 0), q0);
            _mm512_storeu_si512((void *)(w + 64), q1);
            w += 128;
        }
        if (b & 1) {
            __m512i r0 = _mm512_ternarylogic_epi32(_mm512_gf2p8affine_epi64_epi8(x0, m1_0, 0), _mm512_gf2p8affine_epi64_epi8(x1, m1_1, 0), _mm512_gf2p8affine_epi64_epi8(x2, m1_2, 0), 0xFE);
            __m512i r1 = _mm512_ternarylogic_epi32(_mm512_gf2p8affine_epi64_epi8(x3, m1_3, 0), _mm512_gf2p8affine_epi64_epi8(x4, m1_4, 0), _mm512_gf2p8affine_epi64_epi8(x5, m1_5, 0), 0xFE);
            __m512i r2 = _mm512_or_si512(_mm512_gf2p8affine_epi64_epi8(x6, m1_6, 0), _mm512_gf2p8affine_epi64_epi8(x7, m1_7, 0));
            _mm512_storeu_si512((void *)w, _mm512_ternarylogic_epi32(r0, r1, r2, 0xFE));
        }
    }
}

static void reconstruct_blocks_native(const SimdHelperTable *hts, const uint8_t * const *wires,
                                      int n, uint8_t *out, size_t blk_start, size_t blk_end) {
    const size_t TILE_BLKS = (n <= 4) ? 64u : 1024u;
    for (size_t tb = blk_start; tb < blk_end; tb += TILE_BLKS) {
        size_t te = tb + TILE_BLKS;
        if (te > blk_end) te = blk_end;
        memset(out + tb * 512u, 0, (te - tb) * 512u);
        for (int j = 0; j < n; j++) {
            const SimdHelperTable *ht = &hts[j];
            int b = ht->b;
            if (b == 0) continue;
            const uint8_t *wj = wires[j];
            if (b == 8) {
                const __m512i r8 = _mm512_set1_epi64((long long)ht->gfni_rec8);
                for (size_t blk = tb; blk < te; blk++) {
                    const uint8_t *w = wj + blk * 512u;
                    uint8_t *d = out + blk * 512u;
                    for (int t = 0; t < 8; t++) {
                        __m512i a = _mm512_loadu_si512((const void *)(d + t * 64));
                        __m512i p = _mm512_loadu_si512((const void *)(w + t * 64));
                        _mm512_storeu_si512((void *)(d + t * 64),
                            _mm512_xor_si512(a, _mm512_gf2p8affine_epi64_epi8(p, r8, 0)));
                    }
                }
                continue;
            }
            size_t wstride = (size_t)b * 64u;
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

static void xor_buf_native(uint8_t *dst, const uint8_t *src, size_t nbytes) {
    size_t i = 0;
    for (; i + 64 <= nbytes; i += 64) {
        __m512i a = _mm512_loadu_si512((const void *)(dst + i));
        __m512i b = _mm512_loadu_si512((const void *)(src + i));
        _mm512_storeu_si512((void *)(dst + i), _mm512_xor_si512(a, b));
    }
    for (; i < nbytes; i++) dst[i] ^= src[i];
}

static void xor2_buf_native(uint8_t *dst, const uint8_t *a_in, const uint8_t *b_in, size_t nbytes) {
    size_t i = 0;
    for (; i + 64 <= nbytes; i += 64) {
        __m512i a = _mm512_loadu_si512((const void *)(a_in + i));
        __m512i b = _mm512_loadu_si512((const void *)(b_in + i));
        _mm512_storeu_si512((void *)(dst + i), _mm512_xor_si512(a, b));
    }
    for (; i < nbytes; i++) dst[i] = (uint8_t)(a_in[i] ^ b_in[i]);
}

#elif BACKEND_NEON
static inline uint8x16_t neon_map_byte(uint8x16_t lo_tbl, uint8x16_t hi_tbl,
                                       uint8x16_t x_lo, uint8x16_t x_hi) {
    return veorq_u8(vqtbl1q_u8(lo_tbl, x_lo), vqtbl1q_u8(hi_tbl, x_hi));
}

static void extract_blocks_native(const SimdHelperTable *ht, const uint8_t *in,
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
                vst1q_u8(w + off, neon_map_byte(lo_t, hi_t, vandq_u8(x, m0f), vshrq_n_u8(x, 4)));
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
                uint8x16_t r0 = vorrq_u8(neon_map_byte(e1_lo[0], e1_hi[0], xlo[0], xhi[0]),
                                         neon_map_byte(e1_lo[1], e1_hi[1], xlo[1], xhi[1]));
                uint8x16_t r1 = vorrq_u8(neon_map_byte(e1_lo[2], e1_hi[2], xlo[2], xhi[2]),
                                         neon_map_byte(e1_lo[3], e1_hi[3], xlo[3], xhi[3]));
                uint8x16_t r2 = vorrq_u8(neon_map_byte(e1_lo[4], e1_hi[4], xlo[4], xhi[4]),
                                         neon_map_byte(e1_lo[5], e1_hi[5], xlo[5], xhi[5]));
                uint8x16_t r3 = vorrq_u8(neon_map_byte(e1_lo[6], e1_hi[6], xlo[6], xhi[6]),
                                         neon_map_byte(e1_lo[7], e1_hi[7], xlo[7], xhi[7]));
                vst1q_u8(w, vorrq_u8(vorrq_u8(r0, r1), vorrq_u8(r2, r3)));
            }
        }
    }
}

static void reconstruct_blocks_native(const SimdHelperTable *hts, const uint8_t * const *wires,
                                      int n, uint8_t *out, size_t blk_start, size_t blk_end) {
    const uint8x16_t m0f = vdupq_n_u8(0x0fu);
    const size_t TILE_BLKS = (n <= 4) ? 64u : 1024u;

    for (size_t tb = blk_start; tb < blk_end; tb += TILE_BLKS) {
        size_t te = tb + TILE_BLKS;
        if (te > blk_end) te = blk_end;
        memset(out + tb * 512u, 0, (te - tb) * 512u);

        for (int j = 0; j < n; j++) {
            const SimdHelperTable *ht = &hts[j];
            int b = ht->b;
            if (b == 0) continue;
            const uint8_t *wj = wires[j];
            if (b == 8) {
                uint8x16_t lo_t = vld1q_u8(ht->neon_rec8_lo);
                uint8x16_t hi_t = vld1q_u8(ht->neon_rec8_hi);
                for (size_t blk = tb; blk < te; blk++) {
                    const uint8_t *w = wj + blk * 512u;
                    uint8_t *d = out + blk * 512u;
                    for (size_t off = 0; off < 512; off += 16) {
                        uint8x16_t x = vld1q_u8(w + off);
                        uint8x16_t a = vld1q_u8(d + off);
                        uint8x16_t v = neon_map_byte(lo_t, hi_t, vandq_u8(x, m0f), vshrq_n_u8(x, 4));
                        vst1q_u8(d + off, veorq_u8(a, v));
                    }
                }
                continue;
            }
            size_t wstride = (size_t)b * 64u;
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

static void xor_buf_native(uint8_t *dst, const uint8_t *src, size_t nbytes) {
    size_t i = 0;
    for (; i + 64 <= nbytes; i += 64) {
        uint8x16_t d0 = vld1q_u8(dst + i + 0);
        uint8x16_t d1 = vld1q_u8(dst + i + 16);
        uint8x16_t d2 = vld1q_u8(dst + i + 32);
        uint8x16_t d3 = vld1q_u8(dst + i + 48);
        vst1q_u8(dst + i + 0,  veorq_u8(d0, vld1q_u8(src + i + 0)));
        vst1q_u8(dst + i + 16, veorq_u8(d1, vld1q_u8(src + i + 16)));
        vst1q_u8(dst + i + 32, veorq_u8(d2, vld1q_u8(src + i + 32)));
        vst1q_u8(dst + i + 48, veorq_u8(d3, vld1q_u8(src + i + 48)));
    }
    for (; i < nbytes; i++) dst[i] ^= src[i];
}

static void xor2_buf_native(uint8_t *dst, const uint8_t *a_in, const uint8_t *b_in, size_t nbytes) {
    size_t i = 0;
    for (; i + 64 <= nbytes; i += 64) {
        vst1q_u8(dst + i + 0,  veorq_u8(vld1q_u8(a_in + i + 0),  vld1q_u8(b_in + i + 0)));
        vst1q_u8(dst + i + 16, veorq_u8(vld1q_u8(a_in + i + 16), vld1q_u8(b_in + i + 16)));
        vst1q_u8(dst + i + 32, veorq_u8(vld1q_u8(a_in + i + 32), vld1q_u8(b_in + i + 32)));
        vst1q_u8(dst + i + 48, veorq_u8(vld1q_u8(a_in + i + 48), vld1q_u8(b_in + i + 48)));
    }
    for (; i < nbytes; i++) dst[i] = (uint8_t)(a_in[i] ^ b_in[i]);
}
#endif

static void extract_blocks(int force_portable, const SimdHelperTable *ht, const uint8_t *in,
                           uint8_t *wire, size_t blk_start, size_t blk_end) {
#if BACKEND_GFNI || BACKEND_NEON
    if (!force_portable) {
        extract_blocks_native(ht, in, wire, blk_start, blk_end);
        return;
    }
#else
    (void)force_portable;
#endif
    extract_blocks_scalar(ht, in, wire, blk_start, blk_end);
}

static void reconstruct_blocks(int force_portable, const SimdHelperTable *hts,
                               const uint8_t * const *wires, int n, uint8_t *out,
                               size_t blk_start, size_t blk_end) {
#if BACKEND_GFNI || BACKEND_NEON
    if (!force_portable) {
        reconstruct_blocks_native(hts, wires, n, out, blk_start, blk_end);
        return;
    }
#else
    (void)force_portable;
#endif
    reconstruct_blocks_scalar(hts, wires, n, out, blk_start, blk_end);
}

static void xor_buf(int force_portable, uint8_t *dst, const uint8_t *src, size_t nbytes) {
#if BACKEND_GFNI || BACKEND_NEON
    if (!force_portable) {
        xor_buf_native(dst, src, nbytes);
        return;
    }
#else
    (void)force_portable;
#endif
    xor_buf_scalar(dst, src, nbytes);
}

static void xor2_buf(int force_portable, uint8_t *dst, const uint8_t *a_in,
                     const uint8_t *b_in, size_t nbytes) {
#if BACKEND_GFNI || BACKEND_NEON
    if (!force_portable) {
        xor2_buf_native(dst, a_in, b_in, nbytes);
        return;
    }
#else
    (void)force_portable;
#endif
    xor2_buf_scalar(dst, a_in, b_in, nbytes);
}

/* ============================================================================
 * Buffer-Isolated Helper & Decoder Contexts
 * ============================================================================ */

/* Remote Site-2 helper context (reads ONLY Site-2 shards; Site 1 sends 0 bytes) */
typedef struct {
    int col_d;
    int force_portable;
    const SimdHelperTable *hts_s2_p1;  /* 17 Site-2 P1 helper tables (sum = 60b) */
    const SimdHelperTable *ht_p2_a;    /* 4b P2 table for (2, 0) */
    const SimdHelperTable *ht_p2_b;    /* 4b P2 table for (2, col_d) */
    const uint8_t *s2_shards[NORMONE_COLS]; /* ONLY Site-2 shards 34..50 */
    uint8_t *wan_p1[NORMONE_COLS];     /* 17 compressed P1 WAN buffers (60b total) */
    uint8_t *wan_p2_a;                 /* 4b compressed P2 WAN buffer for (2, 0) */
    uint8_t *wan_p2_b;                 /* 4b compressed P2 WAN buffer for (2, col_d) */
} RemoteHelperCtx;

/* Strictly buffer-isolated Site-0 decoder context:
 * Holds ONLY the 15 surviving local Site-0 shard pointers (erased cols 0 and col_d
 * are NULL) and the compressed Site-2 WAN wire buffers (60b P1 + 8b P2).
 * Zero pointers to any Site-1 or Site-2 shard exist anywhere in this struct.
 */
typedef struct {
    int col_d;
    int force_portable;
    const SimdHelperTable *hts_p1_all;  /* 34 entries: [0..16]=local S0, [17..33]=S2 P1 WAN */
    const SimdHelperTable *hts_rec_s2a; /* [0]=4b P1 retained, [1]=4b P2 ext -> (2, 0) */
    const SimdHelperTable *hts_rec_s2b; /* [0]=4b P1 retained, [1]=4b P2 ext -> (2, col_d) */
    const uint8_t *local_s0[NORMONE_COLS]; /* NULL at 0 and col_d */
    const uint8_t *p1_inputs[34];       /* [0..16]=local_s0, [17..33]=wan_p1 */
    const uint8_t *wan_p1_a;            /* retained 4b P1 wire from (2, 0) */
    const uint8_t *wan_p1_b;            /* retained 4b P1 wire from (2, col_d) */
    const uint8_t *wan_p2_a;            /* 4b P2 wire from (2, 0) */
    const uint8_t *wan_p2_b;            /* 4b P2 wire from (2, col_d) */
    uint8_t *rec_00;                    /* recovered erased (0, 0) */
    uint8_t *rec_0d;                    /* recovered erased (0, col_d) */
    uint8_t *rec_10;                    /* recovered erased (1, 0) */
    uint8_t *rec_1d;                    /* recovered erased (1, col_d) */
    uint8_t *rec_20;                    /* reconstructed (2, 0) */
    uint8_t *rec_2d;                    /* reconstructed (2, col_d) */
} Site0DecoderCtx;

static void run_helper_extract_range(const RemoteHelperCtx *h, size_t b0, size_t b1) {
    for (int j = 0; j < NORMONE_COLS; j++) {
        extract_blocks(h->force_portable, &h->hts_s2_p1[j], h->s2_shards[j], h->wan_p1[j], b0, b1);
    }
    extract_blocks(h->force_portable, h->ht_p2_a, h->s2_shards[0], h->wan_p2_a, b0, b1);
    extract_blocks(h->force_portable, h->ht_p2_b, h->s2_shards[h->col_d], h->wan_p2_b, b0, b1);
}

static void run_decoder_p1_only_range(const Site0DecoderCtx *d, size_t b0, size_t b1) {
    /* Phase 1 (60b WAN: S1=0b, S2=60b + 120b local S0): recover erased target (0, 0) */
    reconstruct_blocks(d->force_portable, d->hts_p1_all, d->p1_inputs, 34, d->rec_00, b0, b1);
}

static void run_decoder_4cycle_range(const Site0DecoderCtx *d, size_t b0, size_t b1) {
    size_t byte_off = b0 * 512u;
    size_t byte_len = (b1 - b0) * 512u;

    /* Step 1 (Phase 1, 60b WAN): recover erased (0, 0) */
    reconstruct_blocks(d->force_portable, d->hts_p1_all, d->p1_inputs, 34, d->rec_00, b0, b1);

    /* Step 2 (Phase 2, +8b WAN): combine retained 4b P1 + 4b P2 wires -> (2, 0) and (2, col_d) */
    const uint8_t *pair_a[2] = { d->wan_p1_a, d->wan_p2_a };
    const uint8_t *pair_b[2] = { d->wan_p1_b, d->wan_p2_b };
    reconstruct_blocks(d->force_portable, d->hts_rec_s2a, pair_a, 2, d->rec_20, b0, b1);
    reconstruct_blocks(d->force_portable, d->hts_rec_s2b, pair_b, 2, d->rec_2d, b0, b1);

    /* Step 3 (Local parity completion, 0 WAN): recover (0, col_d), (1, 0), (1, col_d) */
    memcpy(d->rec_0d + byte_off, d->rec_00 + byte_off, byte_len);
    for (int j = 0; j < NORMONE_COLS; j++) {
        if (j == 0 || j == d->col_d) continue;
        xor_buf(d->force_portable, d->rec_0d + byte_off, d->local_s0[j] + byte_off, byte_len);
    }
    xor2_buf(d->force_portable, d->rec_10 + byte_off, d->rec_00 + byte_off, d->rec_20 + byte_off, byte_len);
    xor2_buf(d->force_portable, d->rec_1d + byte_off, d->rec_0d + byte_off, d->rec_2d + byte_off, byte_len);
}

typedef struct {
    const RemoteHelperCtx *hctx;
    const Site0DecoderCtx *dctx;
    int mode; /* 0 = helper extract (P1+P2), 1 = P1 60b decode, 2 = 4-cycle 68b decode */
    size_t blk_start;
    size_t blk_end;
    int iters;
    uint64_t checksum;
} WorkerJob;

static void *worker_fn(void *arg) {
    WorkerJob *job = (WorkerJob *)arg;
    uint64_t acc = 0;
    size_t b0 = job->blk_start, b1 = job->blk_end;
    if (job->mode == 0) {
        for (int it = 0; it < job->iters; it++) {
            run_helper_extract_range(job->hctx, b0, b1);
            acc ^= job->hctx->wan_p2_a[b0 * 256u + (size_t)it % 64u] ^
                   job->hctx->wan_p2_b[b0 * 256u + (size_t)it % 64u];
        }
    } else if (job->mode == 1) {
        for (int it = 0; it < job->iters; it++) {
            run_decoder_p1_only_range(job->dctx, b0, b1);
            acc ^= job->dctx->rec_00[b0 * 512u + (size_t)(it * 64) % 512u];
        }
    } else {
        for (int it = 0; it < job->iters; it++) {
            run_decoder_4cycle_range(job->dctx, b0, b1);
            size_t idx = b0 * 512u + (size_t)(it * 64) % 512u;
            acc ^= job->dctx->rec_00[idx] ^ job->dctx->rec_0d[idx] ^
                   job->dctx->rec_10[idx] ^ job->dctx->rec_1d[idx];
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

static void run_workers(int nthreads, int mode, int iters, size_t num_blks,
                        const RemoteHelperCtx *hctx, const Site0DecoderCtx *dctx) {
    pthread_t th[64];
    WorkerJob jobs[64];
    if (nthreads > 64) nthreads = 64;
    if (nthreads == 1) {
        jobs[0].hctx = hctx;
        jobs[0].dctx = dctx;
        jobs[0].mode = mode;
        jobs[0].blk_start = 0;
        jobs[0].blk_end = num_blks;
        jobs[0].iters = iters;
        jobs[0].checksum = 0;
        worker_fn(&jobs[0]);
        g_anti_dse_sink ^= jobs[0].checksum;
    } else {
        for (int t = 0; t < nthreads; t++) {
            jobs[t].hctx = hctx;
            jobs[t].dctx = dctx;
            jobs[t].mode = mode;
            jobs[t].blk_start = (num_blks * (size_t)t) / (size_t)nthreads;
            jobs[t].blk_end   = (num_blks * (size_t)(t + 1)) / (size_t)nthreads;
            jobs[t].iters = iters;
            jobs[t].checksum = 0;
            pthread_create(&th[t], NULL, worker_fn, &jobs[t]);
        }
        for (int t = 0; t < nthreads; t++) {
            pthread_join(th[t], NULL);
            g_anti_dse_sink ^= jobs[t].checksum;
        }
    }
}

static double run_timed(int nthreads, int mode, int iters, size_t num_blks,
                        const RemoteHelperCtx *hctx, const Site0DecoderCtx *dctx) {
    /* Explicit 1-iteration warmup at the target thread count before timing */
    run_workers(nthreads, mode, 1, num_blks, hctx, dctx);
    double t0 = now_sec();
    run_workers(nthreads, mode, iters, num_blks, hctx, dctx);
    return (now_sec() - t0) / (double)iters;
}

/* ============================================================================
 * Per-Orbit Verification & Benchmark Runner
 * ============================================================================ */

typedef struct {
    int orbit_d;
    int col_d;
    int erased4[4];
    int p1_wan_bits;
    int p2_wan_bits;
    int total_4c_wan_bits;
    char sha_hex[6][65];
    int neg_ctrl_p1_pass;
    int neg_ctrl_p2_pass;
    double ext_1t_ms, ext_4t_ms, ext_mt_ms;
    double p1_1t_ms, p1_4t_ms, p1_mt_ms;
    double c4_1t_ms, c4_4t_ms, c4_mt_ms;
} OrbitBenchResult;

static void verify_sha_match(const char *tag, const uint8_t *buf, const uint8_t expected[32],
                             size_t L, char hex_out[65]) {
    uint8_t got[32];
    sha256_buf(buf, L, got);
    if (hex_out) sha256_hex(got, hex_out);
    if (memcmp(got, expected, 32) != 0) {
        char eh[65], gh[65];
        sha256_hex(expected, eh);
        sha256_hex(got, gh);
        fprintf(stderr, "FATAL [%s]: SHA-256 mismatch!\n  expected=%s\n  got     =%s\n", tag, eh, gh);
        exit(10);
    }
}

static void run_orbit_benchmark(const NormOne68bScheme *sc, size_t L, int iters, int mt_threads,
                                int force_portable, OrbitBenchResult *out) {
    memset(out, 0, sizeof(*out));
    out->orbit_d = sc->orbit_d;
    out->col_d = sc->col_d;
    memcpy(out->erased4, sc->erased4, sizeof(out->erased4));

    size_t num_blks = L / 512u;
    int col_d = sc->col_d;

    /* Validate Site-2 WAN budget == 60b and erased-col Site-2 widths == 4b each */
    int p1_s2_sum = 0;
    for (int j = 0; j < NORMONE_COLS; j++) p1_s2_sum += sc->s2_b_bits[j];
    if (p1_s2_sum != 60 || sc->s2_b_bits[0] != 4 || sc->s2_b_bits[col_d] != 4) {
        fprintf(stderr, "FATAL: unexpected Site-2 bit budget (%d, b0=%u, bd=%u)\n",
                p1_s2_sum, sc->s2_b_bits[0], sc->s2_b_bits[col_d]);
        exit(4);
    }
    out->p1_wan_bits = p1_s2_sum;
    out->p2_wan_bits = 8;
    out->total_4c_wan_bits = 68;

    /* Allocate & encode valid 51-shard codeword */
    uint8_t *shards[NORMONE_N];
    for (int c = 0; c < NORMONE_N; c++) shards[c] = (uint8_t *)alloc_aligned64(L);
    encode_normone_codeword(shards, L, 0x243f6a8885a308d3ULL ^ (uint64_t)(sc->orbit_d * 0x9e3779b9u));

    /* Compute ground-truth SHA-256 of the 4 erased shards + 2 Site-2 erased-column shards */
    int check_idx[6] = { 0, col_d, 17, 17 + col_d, 34, 34 + col_d };
    uint8_t orig_sha[6][32];
    for (int i = 0; i < 6; i++) sha256_buf(shards[check_idx[i]], L, orig_sha[i]);

    /* Build SIMD/scalar helper and decoder tables */
    SimdHelperTable hts_p1_all[34];
    uint8_t id_betas[8] = { 1, 2, 4, 8, 16, 32, 64, 128 };
    for (int j = 0; j < NORMONE_COLS; j++) {
        if (j == 0 || j == col_d) {
            build_simd_helper_table(&hts_p1_all[j], 0, id_betas, sc->local_basis_img[j]);
        } else {
            build_simd_helper_table(&hts_p1_all[j], 8, id_betas, sc->local_basis_img[j]);
        }
        build_simd_helper_table(&hts_p1_all[17 + j], sc->s2_b_bits[j],
                                sc->s2_betas[j], sc->s2_weights[j]);
    }

    uint8_t b_p2_a[8] = {0}, w_p2_a[8] = {0}, w_p1_a[8] = {0};
    uint8_t b_p2_b[8] = {0}, w_p2_b[8] = {0}, w_p1_b[8] = {0};
    for (int s = 0; s < 4; s++) {
        b_p2_a[s] = sc->p2_a_betas[s]; w_p2_a[s] = sc->dual_a_p2[s]; w_p1_a[s] = sc->dual_a_p1[s];
        b_p2_b[s] = sc->p2_b_betas[s]; w_p2_b[s] = sc->dual_b_p2[s]; w_p1_b[s] = sc->dual_b_p1[s];
    }
    SimdHelperTable ht_p2_a, ht_p2_b;
    build_simd_helper_table(&ht_p2_a, 4, b_p2_a, w_p2_a);
    build_simd_helper_table(&ht_p2_b, 4, b_p2_b, w_p2_b);

    SimdHelperTable hts_rec_s2a[2], hts_rec_s2b[2];
    build_simd_helper_table(&hts_rec_s2a[0], 4, sc->s2_betas[0],     w_p1_a);
    build_simd_helper_table(&hts_rec_s2a[1], 4, b_p2_a,              w_p2_a);
    build_simd_helper_table(&hts_rec_s2b[0], 4, sc->s2_betas[col_d], w_p1_b);
    build_simd_helper_table(&hts_rec_s2b[1], 4, b_p2_b,              w_p2_b);

    /* Allocate compressed WAN wire buffers ONLY for Site 2 (Site 1 = 0 bytes) */
    uint8_t *wan_p1[NORMONE_COLS];
    size_t total_p1_wan_bytes = 0;
    for (int j = 0; j < NORMONE_COLS; j++) {
        size_t wb = (L * (size_t)sc->s2_b_bits[j]) / 8u;
        wan_p1[j] = (uint8_t *)alloc_aligned64(wb);
        total_p1_wan_bytes += wb;
    }
    size_t p2_each_bytes = (L * 4u) / 8u;
    uint8_t *wan_p2_a = (uint8_t *)alloc_aligned64(p2_each_bytes);
    uint8_t *wan_p2_b = (uint8_t *)alloc_aligned64(p2_each_bytes);
    if (total_p1_wan_bytes != (L * 60u) / 8u || (2u * p2_each_bytes) != (L * 8u) / 8u) {
        fprintf(stderr, "FATAL: compressed wire byte count mismatch!\n");
        exit(5);
    }

    /* Set up remote Site-2 helper context */
    RemoteHelperCtx hctx;
    memset(&hctx, 0, sizeof(hctx));
    hctx.col_d = col_d;
    hctx.force_portable = force_portable;
    hctx.hts_s2_p1 = &hts_p1_all[17];
    hctx.ht_p2_a = &ht_p2_a;
    hctx.ht_p2_b = &ht_p2_b;
    for (int j = 0; j < NORMONE_COLS; j++) {
        hctx.s2_shards[j] = shards[34 + j];
        hctx.wan_p1[j] = wan_p1[j];
    }
    hctx.wan_p2_a = wan_p2_a;
    hctx.wan_p2_b = wan_p2_b;

    /* Run helper extraction to populate compressed WAN wires */
    run_helper_extract_range(&hctx, 0, num_blks);

    /* Allocate decoder output buffers */
    uint8_t *rec_00 = (uint8_t *)alloc_aligned64(L);
    uint8_t *rec_0d = (uint8_t *)alloc_aligned64(L);
    uint8_t *rec_10 = (uint8_t *)alloc_aligned64(L);
    uint8_t *rec_1d = (uint8_t *)alloc_aligned64(L);
    uint8_t *rec_20 = (uint8_t *)alloc_aligned64(L);
    uint8_t *rec_2d = (uint8_t *)alloc_aligned64(L);
    uint8_t *rec_ptrs[6] = { rec_00, rec_0d, rec_10, rec_1d, rec_20, rec_2d };

    /* Set up strictly buffer-isolated Site-0 decoder context:
     * ONLY the 15 surviving local Site-0 shards + compressed Site-2 WAN wires. */
    Site0DecoderCtx dctx;
    memset(&dctx, 0, sizeof(dctx));
    dctx.col_d = col_d;
    dctx.force_portable = force_portable;
    dctx.hts_p1_all = hts_p1_all;
    dctx.hts_rec_s2a = hts_rec_s2a;
    dctx.hts_rec_s2b = hts_rec_s2b;
    for (int j = 0; j < NORMONE_COLS; j++) {
        dctx.local_s0[j] = (j == 0 || j == col_d) ? NULL : shards[j];
        dctx.p1_inputs[j] = dctx.local_s0[j];
        dctx.p1_inputs[17 + j] = wan_p1[j];
    }
    dctx.wan_p1_a = wan_p1[0];
    dctx.wan_p1_b = wan_p1[col_d];
    dctx.wan_p2_a = wan_p2_a;
    dctx.wan_p2_b = wan_p2_b;
    dctx.rec_00 = rec_00;
    dctx.rec_0d = rec_0d;
    dctx.rec_10 = rec_10;
    dctx.rec_1d = rec_1d;
    dctx.rec_20 = rec_20;
    dctx.rec_2d = rec_2d;

    /* Assert buffer-isolation invariants */
    if (dctx.local_s0[0] != NULL || dctx.local_s0[col_d] != NULL) {
        fprintf(stderr, "FATAL: erased local shard pointers must be NULL in decoder!\n");
        exit(6);
    }

    /* 1. Single-threaded SHA-256 verification: Phase-1 (60b) only */
    memset(rec_00, 0xA5, L);
    run_decoder_p1_only_range(&dctx, 0, num_blks);
    verify_sha_match("P1-60b-1T", rec_00, orig_sha[0], L, NULL);

    /* 2. Single-threaded SHA-256 verification: Completed 4-cycle (68b) */
    for (int i = 0; i < 6; i++) memset(rec_ptrs[i], 0xA5, L);
    run_decoder_4cycle_range(&dctx, 0, num_blks);
    for (int i = 0; i < 6; i++) {
        verify_sha_match("4C-68b-1T", rec_ptrs[i], orig_sha[i], L, out->sha_hex[i]);
    }

    /* 3. Negative control: flip 1 bit in P1 WAN payload and assert SHA-256 mismatch */
    wan_p1[0][0] ^= 0x01u;
    memset(rec_00, 0xA5, L);
    run_decoder_p1_only_range(&dctx, 0, num_blks);
    {
        uint8_t bad_sha[32];
        sha256_buf(rec_00, L, bad_sha);
        if (memcmp(bad_sha, orig_sha[0], 32) == 0) {
            fprintf(stderr, "FATAL: negative control (1-bit P1 WAN flip) failed to trigger SHA-256 mismatch!\n");
            exit(7);
        }
        out->neg_ctrl_p1_pass = 1;
    }
    wan_p1[0][0] ^= 0x01u;

    /* 4. Negative control: flip 1 bit in P2 WAN payload and assert SHA-256 mismatch on (1,0) and (2,0) */
    wan_p2_a[0] ^= 0x01u;
    for (int i = 0; i < 6; i++) memset(rec_ptrs[i], 0xA5, L);
    run_decoder_4cycle_range(&dctx, 0, num_blks);
    {
        uint8_t bad_10[32], bad_20[32];
        sha256_buf(rec_10, L, bad_10);
        sha256_buf(rec_20, L, bad_20);
        if (memcmp(bad_10, orig_sha[2], 32) == 0 || memcmp(bad_20, orig_sha[4], 32) == 0) {
            fprintf(stderr, "FATAL: negative control (1-bit P2 WAN flip) failed to trigger SHA-256 mismatch!\n");
            exit(8);
        }
        out->neg_ctrl_p2_pass = 1;
    }
    wan_p2_a[0] ^= 0x01u;

    /* 5. Timed benchmarks + post-timing SHA-256 checks (1T, 4T, MT) */
    out->ext_1t_ms = run_timed(1,          0, iters, num_blks, &hctx, &dctx) * 1000.0;
    out->ext_4t_ms = (mt_threads != 4) ? run_timed(4, 0, iters, num_blks, &hctx, &dctx) * 1000.0 : 0.0;
    out->ext_mt_ms = run_timed(mt_threads, 0, iters, num_blks, &hctx, &dctx) * 1000.0;
    if (mt_threads == 4) out->ext_4t_ms = out->ext_mt_ms;

    memset(rec_00, 0xA5, L);
    out->p1_1t_ms = run_timed(1, 1, iters, num_blks, &hctx, &dctx) * 1000.0;
    verify_sha_match("P1-60b-post-1T", rec_00, orig_sha[0], L, NULL);

    if (mt_threads != 4) {
        memset(rec_00, 0xA5, L);
        out->p1_4t_ms = run_timed(4, 1, iters, num_blks, &hctx, &dctx) * 1000.0;
        verify_sha_match("P1-60b-post-4T", rec_00, orig_sha[0], L, NULL);
    }
    memset(rec_00, 0xA5, L);
    out->p1_mt_ms = run_timed(mt_threads, 1, iters, num_blks, &hctx, &dctx) * 1000.0;
    verify_sha_match("P1-60b-post-MT", rec_00, orig_sha[0], L, NULL);
    if (mt_threads == 4) out->p1_4t_ms = out->p1_mt_ms;

    for (int i = 0; i < 6; i++) memset(rec_ptrs[i], 0xA5, L);
    out->c4_1t_ms = run_timed(1, 2, iters, num_blks, &hctx, &dctx) * 1000.0;
    for (int i = 0; i < 6; i++) verify_sha_match("4C-68b-post-1T", rec_ptrs[i], orig_sha[i], L, NULL);

    if (mt_threads != 4) {
        for (int i = 0; i < 6; i++) memset(rec_ptrs[i], 0xA5, L);
        out->c4_4t_ms = run_timed(4, 2, iters, num_blks, &hctx, &dctx) * 1000.0;
        for (int i = 0; i < 6; i++) verify_sha_match("4C-68b-post-4T", rec_ptrs[i], orig_sha[i], L, NULL);
    }
    for (int i = 0; i < 6; i++) memset(rec_ptrs[i], 0xA5, L);
    out->c4_mt_ms = run_timed(mt_threads, 2, iters, num_blks, &hctx, &dctx) * 1000.0;
    for (int i = 0; i < 6; i++) verify_sha_match("4C-68b-post-MT", rec_ptrs[i], orig_sha[i], L, NULL);
    if (mt_threads == 4) out->c4_4t_ms = out->c4_mt_ms;

    for (int c = 0; c < NORMONE_N; c++) free(shards[c]);
    for (int j = 0; j < NORMONE_COLS; j++) free(wan_p1[j]);
    free(wan_p2_a); free(wan_p2_b);
    for (int i = 0; i < 6; i++) free(rec_ptrs[i]);
}

/* ============================================================================
 * Main CLI & JSON Receipt Output
 * ============================================================================ */

static double gbps(double bytes, double ms) {
    return bytes / (ms * 1e6);
}

int main(int argc, char **argv) {
    int shard_mib_arg = 16;
    int iters = 15;
    int mt_threads = 10;
    int force_portable = 0;
    const char *json_path = "normone_68b_simd_receipt.json";

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--quick") == 0) {
            shard_mib_arg = 1;
            iters = 5;
        } else if (strcmp(argv[i], "--portable") == 0) {
            force_portable = 1;
        } else if (strcmp(argv[i], "--shard-mib") == 0 && i + 1 < argc) {
            shard_mib_arg = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--iters") == 0 && i + 1 < argc) {
            iters = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) {
            mt_threads = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--json") == 0 && i + 1 < argc) {
            json_path = argv[++i];
        } else if (strcmp(argv[i], "--no-json") == 0) {
            json_path = NULL;
        } else {
            fprintf(stderr, "Usage: %s [--quick] [--portable] [--shard-mib N] [--iters N] [--threads N] [--json PATH | --no-json]\n", argv[0]);
            return 1;
        }
    }

    if (shard_mib_arg < 1 || iters < 1 || mt_threads < 1) {
        fprintf(stderr, "Error: --shard-mib, --iters, and --threads must all be >= 1\n");
        fprintf(stderr, "Usage: %s [--quick] [--portable] [--shard-mib N] [--iters N] [--threads N] [--json PATH | --no-json]\n", argv[0]);
        return 1;
    }

    size_t shard_mib = (size_t)shard_mib_arg;
    size_t L = shard_mib * 1024u * 1024u;
    if (L == 0 || (L % 512u) != 0) {
        fprintf(stderr, "Shard size must be a positive multiple of 512 bytes\n");
        return 1;
    }

    gf_init();

    const char *backend_str =
#if BACKEND_GFNI
        force_portable ? "Portable Scalar C11 (runtime --portable)" : "AVX-512 GFNI (VGF2P8AFFINEQB Split-Slice)";
#elif BACKEND_NEON
        force_portable ? "Portable Scalar C11 (runtime --portable)" : "ARM64 NEON (vqtbl1q_u8 Split-Slice)";
#else
        "Portable Scalar C11 (P2_PORTABLE_SCALAR)";
#endif

    double p1_out_bytes = (double)L * 1.0;        /* 1 recovered shard */
    double c4_out_bytes = (double)L * 4.0;        /* 4 recovered erased shards */
    double p1_wan_bytes = (double)L * 60.0 / 8.0; /* 7.5 * L */
    double c4_wan_bytes = (double)L * 68.0 / 8.0; /* 8.5 * L */
    double ext_in_bytes = (double)L * 19.0;       /* 17 S2 P1 + 2 S2 P2 reads */
    double c4_in_bytes  = (double)L * 15.0 + c4_wan_bytes; /* 15 local S0 + 8.5 WAN */

    printf("====================================================================================================\n");
    printf("Norm-One T_{3x17}(1, 1, 2) over GF(256)[0x11d]: Buffer-Isolated 60b P1 / 68b 4-Cycle C11 SIMD Codec\n");
    printf("Backend: %s | Shard: %zu MiB (4-shard out: %zu MiB) | Iters: %d | MT: %dT\n",
           backend_str, shard_mib, 4 * shard_mib, iters, mt_threads);
    printf("Bandwidth: P1=60b (S1=0b, S2=60b; 53<=P1<=60) | 4C=68b (+8b; 60<=4C<=68) | +16b S1 del=84b vs 136b (-38.24%%)\n");
    printf("Local Site-0 reads: 120b (all 15 surviving local shards read directly; 0 Site-1 bytes transmitted)\n");
    printf("====================================================================================================\n");

    OrbitBenchResult results[NORMONE_NUM_ORBITS];
    for (int oi = 0; oi < NORMONE_NUM_ORBITS; oi++) {
        const NormOne68bScheme *sc = &NORMONE_68B_SCHEMES[oi];
        run_orbit_benchmark(sc, L, iters, mt_threads, force_portable, &results[oi]);
        const OrbitBenchResult *r = &results[oi];

        printf("\n--- %s ---\n", sc->name);
        printf("Erased 4-cycle: {%d, %d, %d, %d} | SHA-256 (1T + 4T + %dT): PASS | Neg-Ctrl (P1 & P2 1-bit flip): PASS\n",
               r->erased4[0], r->erased4[1], r->erased4[2], r->erased4[3], mt_threads);
        printf("  SHA256 (0,0) : %.16s... | (0,%d) : %.16s...\n", r->sha_hex[0], r->col_d, r->sha_hex[1]);
        printf("  SHA256 (1,0) : %.16s... | (1,%d) : %.16s...\n", r->sha_hex[2], r->col_d, r->sha_hex[3]);
        printf("  SHA256 (2,0) : %.16s... | (2,%d) : %.16s...\n", r->sha_hex[4], r->col_d, r->sha_hex[5]);

        printf("  Phase-1 60b Decode (1 shard out = %zu MiB | WAN = %.1f MiB):\n",
               shard_mib, p1_wan_bytes / (1024.0 * 1024.0));
        printf("    1T : %6.2f GB/s recovered-out | %6.2f GB/s WAN-payload (%.3f ms)\n",
               gbps(p1_out_bytes, r->p1_1t_ms), gbps(p1_wan_bytes, r->p1_1t_ms), r->p1_1t_ms);
        printf("    4T : %6.2f GB/s recovered-out | %6.2f GB/s WAN-payload (%.3f ms)\n",
               gbps(p1_out_bytes, r->p1_4t_ms), gbps(p1_wan_bytes, r->p1_4t_ms), r->p1_4t_ms);
        printf("   %2dT : %6.2f GB/s recovered-out | %6.2f GB/s WAN-payload (%.3f ms)\n",
               mt_threads, gbps(p1_out_bytes, r->p1_mt_ms), gbps(p1_wan_bytes, r->p1_mt_ms), r->p1_mt_ms);

        printf("  Completed 4-Cycle 68b Decode (4 shards out = %zu MiB | WAN = %.1f MiB | tot-in = %.1f MiB):\n",
               4 * shard_mib, c4_wan_bytes / (1024.0 * 1024.0), c4_in_bytes / (1024.0 * 1024.0));
        printf("    1T : %6.2f GB/s recovered-out | %6.2f GB/s WAN-payload | %6.2f GB/s tot-in (%.3f ms)\n",
               gbps(c4_out_bytes, r->c4_1t_ms), gbps(c4_wan_bytes, r->c4_1t_ms),
               gbps(c4_in_bytes, r->c4_1t_ms), r->c4_1t_ms);
        printf("    4T : %6.2f GB/s recovered-out | %6.2f GB/s WAN-payload | %6.2f GB/s tot-in (%.3f ms)\n",
               gbps(c4_out_bytes, r->c4_4t_ms), gbps(c4_wan_bytes, r->c4_4t_ms),
               gbps(c4_in_bytes, r->c4_4t_ms), r->c4_4t_ms);
        printf("   %2dT : %6.2f GB/s recovered-out | %6.2f GB/s WAN-payload | %6.2f GB/s tot-in (%.3f ms)\n",
               mt_threads, gbps(c4_out_bytes, r->c4_mt_ms), gbps(c4_wan_bytes, r->c4_mt_ms),
               gbps(c4_in_bytes, r->c4_mt_ms), r->c4_mt_ms);

        printf("  Site-2 Helper Extraction (P1+P2, 19 shard reads = %zu MiB -> %.1f MiB WAN):\n",
               19 * shard_mib, c4_wan_bytes / (1024.0 * 1024.0));
        printf("    1T : %6.2f GB/s input-scan | %6.2f GB/s WAN-out (%.3f ms)\n",
               gbps(ext_in_bytes, r->ext_1t_ms), gbps(c4_wan_bytes, r->ext_1t_ms), r->ext_1t_ms);
        printf("    4T : %6.2f GB/s input-scan | %6.2f GB/s WAN-out (%.3f ms)\n",
               gbps(ext_in_bytes, r->ext_4t_ms), gbps(c4_wan_bytes, r->ext_4t_ms), r->ext_4t_ms);
        printf("   %2dT : %6.2f GB/s input-scan | %6.2f GB/s WAN-out (%.3f ms)\n",
               mt_threads, gbps(ext_in_bytes, r->ext_mt_ms), gbps(c4_wan_bytes, r->ext_mt_ms), r->ext_mt_ms);
    }

    printf("\nALL 2 SEMILINEAR ORBITS PASSED 100%% FIPS 180-4 SHA-256 + NEGATIVE CONTROLS (sink=0x%llx).\n",
           (unsigned long long)g_anti_dse_sink);

    if (json_path != NULL) {
        FILE *fp = fopen(json_path, "w");
        if (!fp) {
            fprintf(stderr, "FATAL: cannot open %s for writing\n", json_path);
            return 11;
        }
        fprintf(fp, "{\n");
        fprintf(fp, "  \"code\": \"Norm-One T_{3x17}(1, 1, 2) over GF(256)[0x11d]\",\n");
        fprintf(fp, "  \"backend\": \"%s\",\n", backend_str);
        fprintf(fp, "  \"shard_mib\": %zu,\n", shard_mib);
        fprintf(fp, "  \"recovered_4cycle_mib\": %zu,\n", 4 * shard_mib);
        fprintf(fp, "  \"iters\": %d,\n", iters);
        fprintf(fp, "  \"mt_threads\": %d,\n", mt_threads);
        fprintf(fp, "  \"bandwidth_accounting\": {\n");
        fprintf(fp, "    \"p1_wan_bits\": 60,\n");
        fprintf(fp, "    \"p1_site1_bits\": 0,\n");
        fprintf(fp, "    \"p1_site2_bits\": 60,\n");
        fprintf(fp, "    \"p1_lower_bound_f2_linear_bits\": 53,\n");
        fprintf(fp, "    \"p2_extension_wan_bits\": 8,\n");
        fprintf(fp, "    \"total_4cycle_wan_bits\": 68,\n");
        fprintf(fp, "    \"completed_4cycle_twostage_lb_bits\": 60,\n");
        fprintf(fp, "    \"site1_delivery_bits\": 16,\n");
        fprintf(fp, "    \"total_4cycle_with_site1_delivery_bits\": 84,\n");
        fprintf(fp, "    \"baseline_2g_full_symbol_bits\": 120,\n");
        fprintf(fp, "    \"baseline_2g_with_site1_delivery_bits\": 136,\n");
        fprintf(fp, "    \"local_site0_read_bits\": 120\n");
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"orbits\": [\n");
        for (int oi = 0; oi < NORMONE_NUM_ORBITS; oi++) {
            const OrbitBenchResult *r = &results[oi];
            fprintf(fp, "    {\n");
            fprintf(fp, "      \"name\": \"%s\",\n", NORMONE_68B_SCHEMES[oi].name);
            fprintf(fp, "      \"orbit_d\": %d,\n", r->orbit_d);
            fprintf(fp, "      \"col_d\": %d,\n", r->col_d);
            fprintf(fp, "      \"erased_4cycle\": [%d, %d, %d, %d],\n",
                    r->erased4[0], r->erased4[1], r->erased4[2], r->erased4[3]);
            fprintf(fp, "      \"sha256_all_pass\": true,\n");
            fprintf(fp, "      \"negative_control_p1_1bit_flip_pass\": %s,\n", r->neg_ctrl_p1_pass ? "true" : "false");
            fprintf(fp, "      \"negative_control_p2_1bit_flip_pass\": %s,\n", r->neg_ctrl_p2_pass ? "true" : "false");
            fprintf(fp, "      \"sha256_digests\": {\n");
            fprintf(fp, "        \"erased_0_0\": \"%s\",\n", r->sha_hex[0]);
            fprintf(fp, "        \"erased_0_cold\": \"%s\",\n", r->sha_hex[1]);
            fprintf(fp, "        \"erased_1_0\": \"%s\",\n", r->sha_hex[2]);
            fprintf(fp, "        \"erased_1_cold\": \"%s\",\n", r->sha_hex[3]);
            fprintf(fp, "        \"site2_2_0\": \"%s\",\n", r->sha_hex[4]);
            fprintf(fp, "        \"site2_2_cold\": \"%s\"\n", r->sha_hex[5]);
            fprintf(fp, "      },\n");
            fprintf(fp, "      \"phase1_60b_decode\": {\n");
            fprintf(fp, "        \"1t_recovered_out_gbps\": %.3f, \"1t_wan_payload_gbps\": %.3f, \"1t_ms\": %.4f,\n",
                    gbps(p1_out_bytes, r->p1_1t_ms), gbps(p1_wan_bytes, r->p1_1t_ms), r->p1_1t_ms);
            fprintf(fp, "        \"4t_recovered_out_gbps\": %.3f, \"4t_wan_payload_gbps\": %.3f, \"4t_ms\": %.4f,\n",
                    gbps(p1_out_bytes, r->p1_4t_ms), gbps(p1_wan_bytes, r->p1_4t_ms), r->p1_4t_ms);
            fprintf(fp, "        \"mt_recovered_out_gbps\": %.3f, \"mt_wan_payload_gbps\": %.3f, \"mt_ms\": %.4f\n",
                    gbps(p1_out_bytes, r->p1_mt_ms), gbps(p1_wan_bytes, r->p1_mt_ms), r->p1_mt_ms);
            fprintf(fp, "      },\n");
            fprintf(fp, "      \"completed_4cycle_68b_decode\": {\n");
            fprintf(fp, "        \"1t_recovered_out_gbps\": %.3f, \"1t_wan_payload_gbps\": %.3f, \"1t_ms\": %.4f,\n",
                    gbps(c4_out_bytes, r->c4_1t_ms), gbps(c4_wan_bytes, r->c4_1t_ms), r->c4_1t_ms);
            fprintf(fp, "        \"4t_recovered_out_gbps\": %.3f, \"4t_wan_payload_gbps\": %.3f, \"4t_ms\": %.4f,\n",
                    gbps(c4_out_bytes, r->c4_4t_ms), gbps(c4_wan_bytes, r->c4_4t_ms), r->c4_4t_ms);
            fprintf(fp, "        \"mt_recovered_out_gbps\": %.3f, \"mt_wan_payload_gbps\": %.3f, \"mt_ms\": %.4f\n",
                    gbps(c4_out_bytes, r->c4_mt_ms), gbps(c4_wan_bytes, r->c4_mt_ms), r->c4_mt_ms);
            fprintf(fp, "      },\n");
            fprintf(fp, "      \"site2_helper_extraction\": {\n");
            fprintf(fp, "        \"1t_input_scan_gbps\": %.3f, \"1t_wan_out_gbps\": %.3f, \"1t_ms\": %.4f,\n",
                    gbps(ext_in_bytes, r->ext_1t_ms), gbps(c4_wan_bytes, r->ext_1t_ms), r->ext_1t_ms);
            fprintf(fp, "        \"4t_input_scan_gbps\": %.3f, \"4t_wan_out_gbps\": %.3f, \"4t_ms\": %.4f,\n",
                    gbps(ext_in_bytes, r->ext_4t_ms), gbps(c4_wan_bytes, r->ext_4t_ms), r->ext_4t_ms);
            fprintf(fp, "        \"mt_input_scan_gbps\": %.3f, \"mt_wan_out_gbps\": %.3f, \"mt_ms\": %.4f\n",
                    gbps(ext_in_bytes, r->ext_mt_ms), gbps(c4_wan_bytes, r->ext_mt_ms), r->ext_mt_ms);
            fprintf(fp, "      }\n");
            fprintf(fp, "    }%s\n", (oi + 1 < NORMONE_NUM_ORBITS) ? "," : "");
        }
        fprintf(fp, "  ]\n");
        fprintf(fp, "}\n");
        fclose(fp);
        printf("JSON receipt written to %s\n", json_path);
    }

    return 0;
}
