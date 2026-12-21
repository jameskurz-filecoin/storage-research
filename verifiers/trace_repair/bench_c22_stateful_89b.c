/*
 * bench_c22_stateful_89b.c: Live Airgapped Stateful 4-Cycle Completion Verifier &
 * C11/SIMD Benchmark for Unmodified C22 Norm-One T_{3x17}(1,1,2) over GF(256) (0x11d).
 *
 * Implements and FIPS 180-4 SHA-256 verifies BOTH live airgapped completion modes
 * (Zero-Waste 512-Byte Split-Slice Wire Layout; 0 Wasted Bits; shards[0,1,17,18,34,35] = NULL):
 *
 *   Erased 4-cycle: E = {(0,0)=0, (0,1)=1, (1,0)=17, (1,1)=18}.
 *
 *   Shared Phase 1 (78 WAN bits + 83 local bits = 161 total bits/byte):
 *     - Surviving remote helpers in Site 1 (shards 19..33) transmit 32 WAN bits/byte.
 *     - Surviving remote helpers in Site 2 (shards 34..50) transmit 46 WAN bits/byte,
 *       including b=3 trace bits from shard 34 (c_{2,0}, betas={47,158,22}) and
 *       b=2 trace bits from shard 35 (c_{2,1}, betas={47,158}).
 *     - Local Site-0 helpers (shards 2..16) provide 83 local bits/byte (and all 15
 *       full local shards = 120 bits are resident at Site 0 at 0 WAN cost).
 *     - Reconstructor recovers erased shard (0,0) bit-exactly via split-slice SIMD
 *       AND RETAINS the already-received Phase-1 WAN wires.
 *
 *   Mode A -- Independent Basis-Extension (89 WAN bits = 78 + 11, -25.83% vs 120b):
 *     - Shard 34 transmits +5 complementary trace bits completing {47,158,22} to 8b.
 *     - Shard 35 transmits +6 complementary trace bits completing {47,158} to 8b.
 *     - Reconstructor combines retained Phase-1 wires (3b, 2b) + Phase-2 wires (5b, 6b)
 *       via biorthogonal dual-basis weights to recover c_{2,0}, c_{2,1} independently,
 *       then completes c_{0,1}, c_{1,0}, c_{1,1} via vectorized XOR.
 *
 *   Mode B -- Optimal Joint 4-Cycle Completion (86 WAN bits = 78 + 8, -28.33% vs 120b):
 *     - Dynamically proves over the 240-bit binary codeword space that Site-0 local
 *       side information (120b) + Phase-1 WAN transcript (78b) has rank 198, while
 *       adjoining all four erased shards E raises rank to 206 (+8 bits exact necessary
 *       minimum for this Phase-1 transcript!).
 *     - Extracts 3 implicit trace bits already determined by Site-0 local shards +
 *       retained Phase-1 WAN wires: Tr(2*c_{2,0}), Tr(2*c_{2,1}), Tr(20*c_{2,1}).
 *     - Downloads ONLY +4 complementary trace bits {1,4,8,64} from shard 34 AND
 *       +4 complementary trace bits {1,4,8,64} from shard 35 (+8 WAN bits total ->
 *       86 WAN bits/byte, -28.33% vs proved 120b 2-global min / -32.81% vs 128b 1g).
 *     - Reconstructs full c_{2,0} (3+1+4=8b) and c_{2,1} (2+2+4=8b) via biorthogonal
 *       dual-basis weights in split-slice SIMD and completes c_{0,1}, c_{1,0}, c_{1,1}.
 *
 *   Verification:
 *     - Explicitly rejects nonzero erased-helper widths b_bits[0,1,17,18] != 0.
 *     - 100% FIPS 180-4 SHA-256 bit-exact identity on ALL FOUR erased shards
 *       (0,0), (0,1), (1,0), (1,1) AND both reconstructed Site-2 shards (2,0), (2,1)
 *       verified BOTH single-threaded AND after multi-threaded timed execution!
 *
 * Build (Apple M4 Pro ARM64 NEON):
 *   cc -O3 -march=native -Wall -Wextra -Werror -std=c11 -pthread \
 *      bench_c22_stateful_89b.c -o bench_c22_stateful_89b
 * Build (x86-64 Zen 5 AVX-512 + GFNI):
 *   gcc -O3 -march=native -mgfni -mavx512f -mavx512bw -mavx512vl \
 *       -Wall -Wextra -Werror -std=c11 -pthread \
 *       bench_c22_stateful_89b.c -o bench_c22_stateful_89b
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
 * GF(256) (0x11d) Arithmetic, Basis Extension & Trace-Dual Basis Solver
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

static int f2_rank_bytes(const uint8_t *vals, int count) {
    uint8_t basis[8];
    int rk = 0;
    for (int i = 0; i < count; i++) {
        uint8_t x = vals[i];
        for (int b = 0; b < rk; b++) {
            if ((x ^ basis[b]) < x) x ^= basis[b];
        }
        if (x) {
            basis[rk++] = x;
            for (int b = rk - 1; b > 0 && basis[b] > basis[b - 1]; b--) {
                uint8_t tmp = basis[b]; basis[b] = basis[b - 1]; basis[b - 1] = tmp;
            }
        }
    }
    return rk;
}

/* Solve exact biorthogonal trace-dual basis `dual_out` for any 8-element F_2-basis
 * `full_basis` of GF(256), and exhaustively verify Tr(full_basis[i] * dual_out[j]) == (i == j).
 */
static void solve_trace_dual_basis(const uint8_t full_basis[8], uint8_t dual_out[8]) {
    if (f2_rank_bytes(full_basis, 8) != 8) {
        fprintf(stderr, "FATAL: supplied 8 elements do not form an F_2-basis of GF(256)!\n");
        exit(11);
    }

    uint8_t aug[8][2]; /* aug[row][0] = M row, aug[row][1] = I row */
    for (int i = 0; i < 8; i++) {
        uint8_t row = 0;
        for (int k = 0; k < 8; k++) {
            if (gf_tr_tbl[gf_mul_tbl[full_basis[i]][1u << k]]) {
                row |= (uint8_t)(1u << k);
            }
        }
        aug[i][0] = row;
        aug[i][1] = (uint8_t)(1u << i);
    }
    for (int col = 0; col < 8; col++) {
        int piv = -1;
        for (int r = col; r < 8; r++) {
            if ((aug[r][0] >> col) & 1u) { piv = r; break; }
        }
        if (piv < 0) {
            fprintf(stderr, "FATAL: singular trace pairing matrix!\n");
            exit(12);
        }
        if (piv != col) {
            uint8_t t0 = aug[col][0], t1 = aug[col][1];
            aug[col][0] = aug[piv][0]; aug[col][1] = aug[piv][1];
            aug[piv][0] = t0; aug[piv][1] = t1;
        }
        for (int r = 0; r < 8; r++) {
            if (r != col && ((aug[r][0] >> col) & 1u)) {
                aug[r][0] ^= aug[col][0];
                aug[r][1] ^= aug[col][1];
            }
        }
    }

    for (int j = 0; j < 8; j++) {
        uint8_t dj = 0;
        for (int k = 0; k < 8; k++) {
            if ((aug[k][1] >> j) & 1u) dj |= (uint8_t)(1u << k);
        }
        dual_out[j] = dj;
    }

    /* Exhaustive biorthogonality self-check: Tr(full_basis[i] * dual_out[j]) == (i == j) */
    for (int i = 0; i < 8; i++) {
        for (int j = 0; j < 8; j++) {
            uint8_t tr = gf_tr_tbl[gf_mul_tbl[full_basis[i]][dual_out[j]]];
            if (tr != (uint8_t)(i == j ? 1 : 0)) {
                fprintf(stderr, "FATAL: biorthogonality check failed at (%d,%d)!\n", i, j);
                exit(13);
            }
        }
    }
}

/* Complete an existing b_old-element linearly independent set `old_betas` to an
 * 8-element F_2-basis of GF(256) by appending `8 - b_old` complementary standard
 * basis elements, and solve for its exact biorthogonal trace-dual basis `dual_out`.
 */
static void build_stateful_basis_extension(
    int b_old,
    const uint8_t old_betas[8],
    uint8_t ext_betas_out[8],
    uint8_t dual_old_out[8],
    uint8_t dual_ext_out[8]
) {
    uint8_t full_basis[8];
    memset(ext_betas_out, 0, 8);
    memset(dual_old_out, 0, 8);
    memset(dual_ext_out, 0, 8);

    int cnt = b_old;
    for (int i = 0; i < b_old; i++) full_basis[i] = old_betas[i];
    if (f2_rank_bytes(full_basis, cnt) != b_old) {
        fprintf(stderr, "FATAL: retained Phase-1 betas not linearly independent!\n");
        exit(10);
    }

    int ext_cnt = 0;
    for (int bit = 0; bit < 8 && cnt < 8; bit++) {
        uint8_t cand = (uint8_t)(1u << bit);
        full_basis[cnt] = cand;
        if (f2_rank_bytes(full_basis, cnt + 1) == cnt + 1) {
            ext_betas_out[ext_cnt++] = cand;
            cnt++;
        }
    }
    if (cnt != 8 || ext_cnt != (8 - b_old)) {
        fprintf(stderr, "FATAL: failed to complete F_2-basis of GF(256)!\n");
        exit(11);
    }

    uint8_t dual_full[8];
    solve_trace_dual_basis(full_basis, dual_full);
    for (int i = 0; i < b_old; i++) dual_old_out[i] = dual_full[i];
    for (int i = 0; i < ext_cnt; i++) dual_ext_out[i] = dual_full[b_old + i];
}

/* ============================================================================
 * 240-Bit F_2 Linear Algebra Engine for Dynamic 86-Bit Joint 4-Cycle Solver
 * ============================================================================ */

typedef struct {
    uint64_t w[4]; /* 256 bits >= 240 binary codeword basis coords (or 206 obs) */
} Bit256;

static inline void bit256_zero(Bit256 *a) {
    a->w[0] = a->w[1] = a->w[2] = a->w[3] = 0;
}

static inline void bit256_set(Bit256 *a, int idx) {
    a->w[idx >> 6] |= (1ULL << (idx & 63));
}

static inline int bit256_get(const Bit256 *a, int idx) {
    return (int)((a->w[idx >> 6] >> (idx & 63)) & 1ULL);
}

static inline void bit256_xor(Bit256 *a, const Bit256 *b) {
    a->w[0] ^= b->w[0];
    a->w[1] ^= b->w[1];
    a->w[2] ^= b->w[2];
    a->w[3] ^= b->w[3];
}

static inline int bit256_msb(const Bit256 *a) {
    for (int i = 3; i >= 0; i--) {
        if (a->w[i]) return i * 64 + (63 - __builtin_clzll(a->w[i]));
    }
    return -1;
}

typedef struct {
    int used[240];
    Bit256 piv_val[240];
    Bit256 piv_mask[240];
    int rank;
} F2Echelon240;

static void echelon_init(F2Echelon240 *ec) {
    memset(ec, 0, sizeof(*ec));
}

static int echelon_insert(F2Echelon240 *ec, Bit256 val, int obs_idx) {
    Bit256 mask;
    bit256_zero(&mask);
    if (obs_idx >= 0) bit256_set(&mask, obs_idx);
    for (;;) {
        int msb = bit256_msb(&val);
        if (msb < 0) return 0;
        if (ec->used[msb]) {
            bit256_xor(&val, &ec->piv_val[msb]);
            bit256_xor(&mask, &ec->piv_mask[msb]);
        } else {
            ec->used[msb] = 1;
            ec->piv_val[msb] = val;
            ec->piv_mask[msb] = mask;
            ec->rank++;
            return 1;
        }
    }
}

static int echelon_solve(const F2Echelon240 *ec, Bit256 val, Bit256 *mask_out) {
    Bit256 mask;
    bit256_zero(&mask);
    for (;;) {
        int msb = bit256_msb(&val);
        if (msb < 0) {
            if (mask_out) *mask_out = mask;
            return 1;
        }
        if (!ec->used[msb]) return 0;
        bit256_xor(&val, &ec->piv_val[msb]);
        bit256_xor(&mask, &ec->piv_mask[msb]);
    }
}

static Bit256 make_trace_vec240(const uint8_t basis_cws[240][SIMD_MAX_N], int shard_j, uint8_t beta) {
    Bit256 v;
    bit256_zero(&v);
    for (int i = 0; i < 240; i++) {
        if (gf_tr_tbl[gf_mul_tbl[beta][basis_cws[i][shard_j]]]) {
            bit256_set(&v, i);
        }
    }
    return v;
}

static Bit256 make_rawbit_vec240(const uint8_t basis_cws[240][SIMD_MAX_N], int shard_j, int bit_k) {
    Bit256 v;
    bit256_zero(&v);
    for (int i = 0; i < 240; i++) {
        if ((basis_cws[i][shard_j] >> bit_k) & 1u) {
            bit256_set(&v, i);
        }
    }
    return v;
}

typedef struct {
    int rank_site0;
    int rank_p1;
    int rank_p1_plus_e4;
    int necessary_min_ext_bits;
    int rank_86b;
    int rank_86b_plus_e4;
    int rank_86b_plus_3435;
    uint8_t ext34_betas[4];
    uint8_t ext35_betas[4];
    uint8_t impl34_beta;
    uint8_t impl35_betas[2];
    uint8_t dual34_p1[3];
    uint8_t dual34_impl;
    uint8_t dual34_ext[4];
    uint8_t dual35_p1[2];
    uint8_t dual35_impl[2];
    uint8_t dual35_ext[4];
    /* Pre-fused 3-bit implicit weights:
     *   bit 0 = Tr(2  * c_{2,0})
     *   bit 1 = Tr(2  * c_{2,1})
     *   bit 2 = Tr(20 * c_{2,1})
     */
    uint8_t impl_w_s0[15][8];
    uint8_t impl_w_p1[32][8];
} Joint86Plan;

static void build_joint_86b_plan(const SimdTraceScheme *sc, Joint86Plan *plan) {
    memset(plan, 0, sizeof(*plan));
    int r = sc->r, n = sc->n;
    if (r != 21 || n != 51) {
        fprintf(stderr, "FATAL: Joint86Plan expects C22 (r=21, n=51)\n");
        exit(21);
    }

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
            uint8_t tmp = A[row_idx][c]; A[row_idx][c] = A[piv][c]; A[piv][c] = tmp;
        }
        uint8_t invp = gf_inv_tbl[A[row_idx][col]];
        for (int c = 0; c < n; c++) A[row_idx][c] = gf_mul_tbl[A[row_idx][c]][invp];
        for (int rr = 0; rr < r; rr++) {
            if (rr != row_idx && A[rr][col] != 0) {
                uint8_t fac = A[rr][col];
                for (int c = 0; c < n; c++) A[rr][c] ^= gf_mul_tbl[fac][A[row_idx][c]];
            }
        }
        piv_cols[row_idx++] = col;
        is_piv[col] = 1;
    }
    if (row_idx != 21) {
        fprintf(stderr, "FATAL: H rank %d != 21\n", row_idx);
        exit(22);
    }

    uint8_t G[30][SIMD_MAX_N];
    int fcnt = 0;
    for (int c = 0; c < n; c++) {
        if (!is_piv[c]) {
            memset(G[fcnt], 0, SIMD_MAX_N);
            G[fcnt][c] = 1;
            for (int pi = 0; pi < 21; pi++) G[fcnt][piv_cols[pi]] = A[pi][c];
            fcnt++;
        }
    }
    if (fcnt != 30) {
        fprintf(stderr, "FATAL: expected 30 systematic coords, got %d\n", fcnt);
        exit(23);
    }

    uint8_t basis_cws[240][SIMD_MAX_N];
    for (int fi = 0; fi < 30; fi++) {
        for (int bit = 0; bit < 8; bit++) {
            uint8_t sc_val = (uint8_t)(1u << bit);
            for (int c = 0; c < n; c++) {
                basis_cws[fi * 8 + bit][c] = gf_mul_tbl[sc_val][G[fi][c]];
            }
        }
    }

    F2Echelon240 ec_p1;
    echelon_init(&ec_p1);
    int obs_idx = 0;
    for (int j = 2; j < 17; j++) {
        for (int k = 0; k < 8; k++) {
            echelon_insert(&ec_p1, make_rawbit_vec240(basis_cws, j, k), obs_idx++);
        }
    }
    plan->rank_site0 = ec_p1.rank;

    int p1_obs_start[51];
    for (int j = 0; j < 51; j++) p1_obs_start[j] = -1;
    for (int j = 19; j < 51; j++) {
        p1_obs_start[j] = obs_idx;
        for (int s = 0; s < sc->b_bits[j]; s++) {
            echelon_insert(&ec_p1, make_trace_vec240(basis_cws, j, sc->betas[j][s]), obs_idx++);
        }
    }
    plan->rank_p1 = ec_p1.rank;
    if (plan->rank_site0 != 120 || plan->rank_p1 != 198 || obs_idx != 198) {
        fprintf(stderr, "FATAL: unexpected Phase-1 rank (s0=%d, p1=%d, obs=%d)\n",
                plan->rank_site0, plan->rank_p1, obs_idx);
        exit(24);
    }

    F2Echelon240 ec_e4 = ec_p1;
    const int e4[4] = {0, 1, 17, 18};
    for (int ei = 0; ei < 4; ei++) {
        for (int k = 0; k < 8; k++) {
            echelon_insert(&ec_e4, make_rawbit_vec240(basis_cws, e4[ei], k), -1);
        }
    }
    plan->rank_p1_plus_e4 = ec_e4.rank;
    plan->necessary_min_ext_bits = plan->rank_p1_plus_e4 - plan->rank_p1;
    if (plan->rank_p1_plus_e4 != 206 || plan->necessary_min_ext_bits != 8) {
        fprintf(stderr, "FATAL: expected rank(P1+E4)=206 (min ext 8), got %d (%d)\n",
                plan->rank_p1_plus_e4, plan->necessary_min_ext_bits);
        exit(25);
    }

    const uint8_t ext_set[4] = {1, 4, 8, 64};
    memcpy(plan->ext34_betas, ext_set, 4);
    memcpy(plan->ext35_betas, ext_set, 4);

    F2Echelon240 ec_86 = ec_p1;
    for (int s = 0; s < 4; s++) {
        echelon_insert(&ec_86, make_trace_vec240(basis_cws, 34, ext_set[s]), obs_idx++);
    }
    for (int s = 0; s < 4; s++) {
        echelon_insert(&ec_86, make_trace_vec240(basis_cws, 35, ext_set[s]), obs_idx++);
    }
    plan->rank_86b = ec_86.rank;

    F2Echelon240 ec_86_e4 = ec_86;
    for (int ei = 0; ei < 4; ei++) {
        for (int k = 0; k < 8; k++) {
            echelon_insert(&ec_86_e4, make_rawbit_vec240(basis_cws, e4[ei], k), -1);
        }
    }
    plan->rank_86b_plus_e4 = ec_86_e4.rank;

    F2Echelon240 ec_86_3435 = ec_86;
    for (int k = 0; k < 8; k++) {
        echelon_insert(&ec_86_3435, make_rawbit_vec240(basis_cws, 34, k), -1);
        echelon_insert(&ec_86_3435, make_rawbit_vec240(basis_cws, 35, k), -1);
    }
    plan->rank_86b_plus_3435 = ec_86_3435.rank;

    if (plan->rank_86b != 206 || plan->rank_86b_plus_e4 != 206 || plan->rank_86b_plus_3435 != 206) {
        fprintf(stderr, "FATAL: 86b joint rank check failed (%d / %d / %d)\n",
                plan->rank_86b, plan->rank_86b_plus_e4, plan->rank_86b_plus_3435);
        exit(26);
    }

    plan->impl34_beta = 2;
    plan->impl35_betas[0] = 2;
    plan->impl35_betas[1] = 20;

    Bit256 m_impl[3];
    if (!echelon_solve(&ec_p1, make_trace_vec240(basis_cws, 34, plan->impl34_beta), &m_impl[0]) ||
        !echelon_solve(&ec_p1, make_trace_vec240(basis_cws, 35, plan->impl35_betas[0]), &m_impl[1]) ||
        !echelon_solve(&ec_p1, make_trace_vec240(basis_cws, 35, plan->impl35_betas[1]), &m_impl[2])) {
        fprintf(stderr, "FATAL: implicit trace functionals not in Phase-1 + Site-0 span!\n");
        exit(27);
    }

    for (int j = 2; j < 17; j++) {
        for (int k = 0; k < 8; k++) {
            int idx = (j - 2) * 8 + k;
            uint8_t w = 0;
            for (int b = 0; b < 3; b++) {
                if (bit256_get(&m_impl[b], idx)) w |= (uint8_t)(1u << b);
            }
            plan->impl_w_s0[j - 2][k] = w;
        }
    }
    for (int j = 19; j < 51; j++) {
        for (int s = 0; s < sc->b_bits[j]; s++) {
            int idx = p1_obs_start[j] + s;
            uint8_t w = 0;
            for (int b = 0; b < 3; b++) {
                if (bit256_get(&m_impl[b], idx)) w |= (uint8_t)(1u << b);
            }
            plan->impl_w_p1[j - 19][s] = w;
        }
    }

    uint8_t basis34[8] = {
        sc->betas[34][0], sc->betas[34][1], sc->betas[34][2],
        plan->impl34_beta,
        plan->ext34_betas[0], plan->ext34_betas[1], plan->ext34_betas[2], plan->ext34_betas[3]
    };
    uint8_t dual34[8];
    solve_trace_dual_basis(basis34, dual34);
    for (int i = 0; i < 3; i++) plan->dual34_p1[i] = dual34[i];
    plan->dual34_impl = dual34[3];
    for (int i = 0; i < 4; i++) plan->dual34_ext[i] = dual34[4 + i];

    uint8_t basis35[8] = {
        sc->betas[35][0], sc->betas[35][1],
        plan->impl35_betas[0], plan->impl35_betas[1],
        plan->ext35_betas[0], plan->ext35_betas[1], plan->ext35_betas[2], plan->ext35_betas[3]
    };
    uint8_t dual35[8];
    solve_trace_dual_basis(basis35, dual35);
    for (int i = 0; i < 2; i++) plan->dual35_p1[i] = dual35[i];
    for (int i = 0; i < 2; i++) plan->dual35_impl[i] = dual35[2 + i];
    for (int i = 0; i < 4; i++) plan->dual35_ext[i] = dual35[4 + i];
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
 * Split-Slice Precomputed Tables & Kernels (GFNI / NEON / Scalar)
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
        off += 1;
    }
}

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

static void reconstruct_blocks_simd(const SimdHelperTable *hts, uint8_t * const *wires,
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

static void xor_buf_simd(uint8_t *dst, const uint8_t *src, size_t nbytes) {
    size_t i = 0;
    for (; i + 64 <= nbytes; i += 64) {
        __m512i a = _mm512_loadu_si512((const void *)(dst + i));
        __m512i b = _mm512_loadu_si512((const void *)(src + i));
        _mm512_storeu_si512((void *)(dst + i), _mm512_xor_si512(a, b));
    }
    for (; i < nbytes; i++) dst[i] ^= src[i];
}

static void xor2_buf_simd(uint8_t *dst, const uint8_t *a_in, const uint8_t *b_in, size_t nbytes) {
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

static void reconstruct_blocks_simd(const SimdHelperTable *hts, uint8_t * const *wires,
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

static void xor_buf_simd(uint8_t *dst, const uint8_t *src, size_t nbytes) {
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

static void xor2_buf_simd(uint8_t *dst, const uint8_t *a_in, const uint8_t *b_in, size_t nbytes) {
    size_t i = 0;
    for (; i + 64 <= nbytes; i += 64) {
        vst1q_u8(dst + i + 0,  veorq_u8(vld1q_u8(a_in + i + 0),  vld1q_u8(b_in + i + 0)));
        vst1q_u8(dst + i + 16, veorq_u8(vld1q_u8(a_in + i + 16), vld1q_u8(b_in + i + 16)));
        vst1q_u8(dst + i + 32, veorq_u8(vld1q_u8(a_in + i + 32), vld1q_u8(b_in + i + 32)));
        vst1q_u8(dst + i + 48, veorq_u8(vld1q_u8(a_in + i + 48), vld1q_u8(b_in + i + 48)));
    }
    for (; i < nbytes; i++) dst[i] = (uint8_t)(a_in[i] ^ b_in[i]);
}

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

static void reconstruct_blocks_simd(const SimdHelperTable *hts, uint8_t * const *wires,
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

static void xor_buf_simd(uint8_t *dst, const uint8_t *src, size_t nbytes) {
    for (size_t i = 0; i < nbytes; i++) dst[i] ^= src[i];
}

static void xor2_buf_simd(uint8_t *dst, const uint8_t *a_in, const uint8_t *b_in, size_t nbytes) {
    for (size_t i = 0; i < nbytes; i++) dst[i] = (uint8_t)(a_in[i] ^ b_in[i]);
}
#endif

/* ============================================================================
 * Stateful 89b (Independent Basis-Ext) & 86b (Optimal Joint) C22 4-Cycle Pipeline
 * ============================================================================ */

typedef struct {
    /* Phase 1 tables & buffers (51 shards, target = 0) */
    const SimdHelperTable *hts_p1;
    uint8_t **shards;          /* Helper extraction uses full shards[]; reconstructor uses airgap shards_airgap[] */
    uint8_t **wires_p1;        /* Phase 1 wires: 78b WAN (incl. wires_p1[34]=3b, wires_p1[35]=2b) + 83b local */

    /* Mode A: 89b Independent Base-Extension (+11b WAN: +5b shard 34, +6b shard 35) */
    const SimdHelperTable *ht_ext34;       /* Helper side: extract 5 complementary bits from shard 34 */
    const SimdHelperTable *ht_ext35;       /* Helper side: extract 6 complementary bits from shard 35 */
    const SimdHelperTable *hts_rec34;      /* [0]=retained 3b dual weights, [1]=new 5b dual weights */
    const SimdHelperTable *hts_rec35;      /* [0]=retained 2b dual weights, [1]=new 6b dual weights */
    uint8_t *wire_ext34;                   /* 5 bits/byte complementary WAN wire from shard 34 */
    uint8_t *wire_ext35;                   /* 6 bits/byte complementary WAN wire from shard 35 */

    /* Mode B: 86b Optimal Joint 4-Cycle Completion (+8b WAN: +4b shard 34, +4b shard 35) */
    const SimdHelperTable *ht_j86_ext34;   /* Helper side: extract 4 bits {1,4,8,64} from shard 34 */
    const SimdHelperTable *ht_j86_ext35;   /* Helper side: extract 4 bits {1,4,8,64} from shard 35 */
    const SimdHelperTable *hts_j86_impl;   /* 47 tables (15 Site-0 shards + 32 P1 WAN wires) -> 3 implicit bits */
    uint8_t * const *j86_impl_inputs;      /* 47 pointers (shards_airgap[2..16], wires_p1[19..50]) */
    const SimdHelperTable *hts_j86_rec34;  /* [0]=3b P1, [1]=4b P2, [2]=1b implicit -> full c_{2,0} */
    const SimdHelperTable *hts_j86_rec35;  /* [0]=2b P1, [1]=4b P2, [2]=2b implicit -> full c_{2,1} */
    uint8_t *wire_j86_34;                  /* 4 bits/byte complementary WAN wire from shard 34 */
    uint8_t *wire_j86_35;                  /* 4 bits/byte complementary WAN wire from shard 35 */
    uint8_t *impl_buf;                     /* L-byte scratch storing 3 implicit bits per byte */

    /* Reconstructed outputs (airgapped from shards[0,1,17,18,34,35]!) */
    uint8_t *rec_00;   /* Erased (0,0) = shard 0 */
    uint8_t *rec_01;   /* Erased (0,1) = shard 1 */
    uint8_t *rec_10;   /* Erased (1,0) = shard 17 */
    uint8_t *rec_11;   /* Erased (1,1) = shard 18 */
    uint8_t *rec_34;   /* Reconstructed Site-2 (2,0) = shard 34 */
    uint8_t *rec_35;   /* Reconstructed Site-2 (2,1) = shard 35 */

    int n;
    size_t blk_start;
    size_t blk_end;
    int iters;
    int mode;
    /* mode 0: 89b Helper Extraction (Phase 1 47 helpers + Phase 2 5b/6b ext)
     * mode 1: 89b Phase-2 Base-Extension only (3+5 -> c_{2,0}, 2+6 -> c_{2,1})
     * mode 2: 89b Full end-to-end 4-cycle completion at Site 0
     * mode 3: 86b Helper Extraction (Phase 1 47 helpers + Phase 2 4b/4b ext)
     * mode 4: 86b Phase-2 Joint Recovery only (3 implicit bits + 3+1+4 -> c_{2,0}, 2+2+4 -> c_{2,1})
     * mode 5: 86b Full end-to-end optimal joint 4-cycle completion at Site 0
     */
    uint64_t checksum;
} StatefulJob;

static void execute_stateful_4cycle_completion(const StatefulJob *job) {
    size_t b0 = job->blk_start;
    size_t b1 = job->blk_end;
    size_t byte_off = b0 * 512u;
    size_t byte_len = (b1 - b0) * 512u;

    /* Step 1 (Phase 1): Recover erased shard (0,0) from 78b WAN + 83b local wires */
    reconstruct_blocks_simd(job->hts_p1, job->wires_p1, job->n, job->rec_00, b0, b1);

    /* Step 2 (Phase 2 Independent Base-Extension): Reconstruct full shards 34 & 35 from
     * retained Phase-1 wires (3b, 2b) + newly downloaded complementary wires (5b, 6b).
     * NEVER touches shards[34] or shards[35]! */
    uint8_t *pair34[2] = { job->wires_p1[34], job->wire_ext34 };
    uint8_t *pair35[2] = { job->wires_p1[35], job->wire_ext35 };
    reconstruct_blocks_simd(job->hts_rec34, pair34, 2, job->rec_34, b0, b1);
    reconstruct_blocks_simd(job->hts_rec35, pair35, 2, job->rec_35, b0, b1);

    /* Step 3 (Local Parity Completion): Recover (0,1), (1,0), (1,1) with 0 extra WAN bits */
    memcpy(job->rec_01 + byte_off, job->rec_00 + byte_off, byte_len);
    for (int j = 2; j < 17; j++) {
        xor_buf_simd(job->rec_01 + byte_off, job->shards[j] + byte_off, byte_len);
    }
    xor2_buf_simd(job->rec_10 + byte_off, job->rec_00 + byte_off, job->rec_34 + byte_off, byte_len);
    xor2_buf_simd(job->rec_11 + byte_off, job->rec_01 + byte_off, job->rec_35 + byte_off, byte_len);
}

static void execute_joint_86b_phase2_only(const StatefulJob *job) {
    size_t b0 = job->blk_start;
    size_t b1 = job->blk_end;

    /* Extract 3 implicit trace bits (Tr(2*c_{2,0}), Tr(2*c_{2,1}), Tr(20*c_{2,1}))
     * from Site-0 local shards[2..16] + retained Phase-1 WAN wires[19..50]. */
    reconstruct_blocks_simd(job->hts_j86_impl, job->j86_impl_inputs, 47, job->impl_buf, b0, b1);

    /* Combine retained P1 wires + 4b P2 wires + implicit bits -> full c_{2,0}, c_{2,1}.
     * NEVER touches shards[0,1,17,18,34,35] or any remote shard! */
    uint8_t *in34[3] = { job->wires_p1[34], job->wire_j86_34, job->impl_buf };
    uint8_t *in35[3] = { job->wires_p1[35], job->wire_j86_35, job->impl_buf };
    reconstruct_blocks_simd(job->hts_j86_rec34, in34, 3, job->rec_34, b0, b1);
    reconstruct_blocks_simd(job->hts_j86_rec35, in35, 3, job->rec_35, b0, b1);
}

static void execute_joint_86b_4cycle_completion(const StatefulJob *job) {
    size_t b0 = job->blk_start;
    size_t b1 = job->blk_end;
    size_t byte_off = b0 * 512u;
    size_t byte_len = (b1 - b0) * 512u;

    /* Step 1 (Phase 1): Recover erased shard (0,0) from 78b WAN + 83b local wires */
    reconstruct_blocks_simd(job->hts_p1, job->wires_p1, job->n, job->rec_00, b0, b1);

    /* Step 2 (Phase 2 Optimal Joint +8b Recovery): Recover full c_{2,0} and c_{2,1}
     * using ONLY +4b/{1,4,8,64} from shard 34 + +4b/{1,4,8,64} from shard 35 + Site-0 side info */
    execute_joint_86b_phase2_only(job);

    /* Step 3 (Local Parity Completion): Recover (0,1), (1,0), (1,1) with 0 extra WAN bits */
    memcpy(job->rec_01 + byte_off, job->rec_00 + byte_off, byte_len);
    for (int j = 2; j < 17; j++) {
        xor_buf_simd(job->rec_01 + byte_off, job->shards[j] + byte_off, byte_len);
    }
    xor2_buf_simd(job->rec_10 + byte_off, job->rec_00 + byte_off, job->rec_34 + byte_off, byte_len);
    xor2_buf_simd(job->rec_11 + byte_off, job->rec_01 + byte_off, job->rec_35 + byte_off, byte_len);
}

static void *stateful_worker(void *arg) {
    StatefulJob *job = (StatefulJob *)arg;
    uint64_t acc = 0;
    size_t b0 = job->blk_start, b1 = job->blk_end;

    if (job->mode == 0) {
        for (int it = 0; it < job->iters; it++) {
            for (int j = 0; j < job->n; j++) {
                if (job->hts_p1[j].b == 0) continue;
                extract_blocks_simd(&job->hts_p1[j], job->shards[j], job->wires_p1[j], b0, b1);
            }
            extract_blocks_simd(job->ht_ext34, job->shards[34], job->wire_ext34, b0, b1);
            extract_blocks_simd(job->ht_ext35, job->shards[35], job->wire_ext35, b0, b1);
            acc ^= job->wire_ext34[b0 * 5u * 64u + (size_t)it % 64u] ^
                   job->wire_ext35[b0 * 6u * 64u + (size_t)it % 64u];
        }
    } else if (job->mode == 1) {
        uint8_t *pair34[2] = { job->wires_p1[34], job->wire_ext34 };
        uint8_t *pair35[2] = { job->wires_p1[35], job->wire_ext35 };
        for (int it = 0; it < job->iters; it++) {
            reconstruct_blocks_simd(job->hts_rec34, pair34, 2, job->rec_34, b0, b1);
            reconstruct_blocks_simd(job->hts_rec35, pair35, 2, job->rec_35, b0, b1);
            acc ^= job->rec_34[b0 * 512u + (size_t)(it * 64) % 512u] ^
                   job->rec_35[b0 * 512u + (size_t)(it * 64) % 512u];
        }
    } else if (job->mode == 2) {
        for (int it = 0; it < job->iters; it++) {
            execute_stateful_4cycle_completion(job);
            size_t idx = b0 * 512u + (size_t)(it * 64) % 512u;
            acc ^= job->rec_00[idx] ^ job->rec_01[idx] ^ job->rec_10[idx] ^ job->rec_11[idx];
        }
    } else if (job->mode == 3) {
        for (int it = 0; it < job->iters; it++) {
            for (int j = 0; j < job->n; j++) {
                if (job->hts_p1[j].b == 0) continue;
                extract_blocks_simd(&job->hts_p1[j], job->shards[j], job->wires_p1[j], b0, b1);
            }
            extract_blocks_simd(job->ht_j86_ext34, job->shards[34], job->wire_j86_34, b0, b1);
            extract_blocks_simd(job->ht_j86_ext35, job->shards[35], job->wire_j86_35, b0, b1);
            acc ^= job->wire_j86_34[b0 * 4u * 64u + (size_t)it % 64u] ^
                   job->wire_j86_35[b0 * 4u * 64u + (size_t)it % 64u];
        }
    } else if (job->mode == 4) {
        for (int it = 0; it < job->iters; it++) {
            execute_joint_86b_phase2_only(job);
            size_t idx = b0 * 512u + (size_t)(it * 64) % 512u;
            acc ^= job->rec_34[idx] ^ job->rec_35[idx];
        }
    } else {
        for (int it = 0; it < job->iters; it++) {
            execute_joint_86b_4cycle_completion(job);
            size_t idx = b0 * 512u + (size_t)(it * 64) % 512u;
            acc ^= job->rec_00[idx] ^ job->rec_01[idx] ^ job->rec_10[idx] ^ job->rec_11[idx];
        }
    }
    job->checksum = acc;
    return NULL;
}

static void verify_6_sha256(
    const char *tag,
    uint8_t * const rec_ptrs[6],
    const uint8_t orig_sha[6][32],
    const char * const check_lbl[6],
    size_t L,
    char rec_hex_out[6][65]
) {
    uint8_t rec_sha[32];
    char orig_hex[65], rec_hex[65];
    for (int i = 0; i < 6; i++) {
        sha256_buf(rec_ptrs[i], L, rec_sha);
        sha256_hex(orig_sha[i], orig_hex);
        sha256_hex(rec_sha, rec_hex);
        if (rec_hex_out) memcpy(rec_hex_out[i], rec_hex, 65);
        if (memcmp(orig_sha[i], rec_sha, 32) != 0) {
            fprintf(stderr, "FATAL [%s]: SHA-256 mismatch on %s!\n  orig=%s\n  rec =%s\n",
                    tag, check_lbl[i], orig_hex, rec_hex);
            exit(3);
        }
    }
}

static void poison_outputs(uint8_t * const rec_ptrs[6], size_t L) {
    for (int i = 0; i < 6; i++) memset(rec_ptrs[i], 0xA5, L);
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

static double run_mt(int nthreads, int mode, int iters, size_t num_blks, const StatefulJob *tmpl) {
    pthread_t th[64];
    StatefulJob jobs[64];
    if (nthreads > 64) nthreads = 64;

    double t0 = now_sec();
    if (nthreads == 1) {
        jobs[0] = *tmpl;
        jobs[0].blk_start = 0;
        jobs[0].blk_end = num_blks;
        jobs[0].iters = iters;
        jobs[0].mode = mode;
        jobs[0].checksum = 0;
        stateful_worker(&jobs[0]);
        g_anti_dse_sink ^= jobs[0].checksum;
    } else {
        for (int t = 0; t < nthreads; t++) {
            jobs[t] = *tmpl;
            jobs[t].blk_start = (num_blks * (size_t)t) / (size_t)nthreads;
            jobs[t].blk_end   = (num_blks * (size_t)(t + 1)) / (size_t)nthreads;
            jobs[t].iters = iters;
            jobs[t].mode = mode;
            jobs[t].checksum = 0;
            pthread_create(&th[t], NULL, stateful_worker, &jobs[t]);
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
    int mt_threads = 10;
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

    /* Locate C22 Norm-One T_{3x17}(1,1,2) in SIMD_SCHEMES */
    const SimdTraceScheme *sc = &SIMD_SCHEMES[4];
    if (sc->n != 51 || sc->num_erased != 4 || sc->b_bits[34] != 3 || sc->b_bits[35] != 2) {
        fprintf(stderr, "FATAL: unexpected C22 scheme layout in bench_trace_repair_simd_tables.h\n");
        return 2;
    }

    /* Explicitly reject nonzero erased-helper widths */
    for (int i = 0; i < sc->num_erased; i++) {
        int e = sc->erased[i];
        if (sc->b_bits[e] != 0) {
            fprintf(stderr, "FATAL: nonzero erased-helper width b_bits[%d]=%u!\n", e, sc->b_bits[e]);
            return 20;
        }
    }

    const char *backend_str =
#if BACKEND_GFNI
        "AVX-512 GFNI (VGF2P8AFFINEQB Split-Slice)";
#elif BACKEND_NEON
        "ARM64 NEON (vqtbl1q_u8 Split-Slice)";
#else
        "Portable Scalar C11 (Split-Slice)";
#endif

    int n = sc->n;
    uint8_t *shards[SIMD_MAX_N];
    uint8_t *wires_p1[SIMD_MAX_N];
    SimdHelperTable hts_p1[SIMD_MAX_N];

    int p1_local_bits = 0, p1_s1_bits = 0, p1_s2_bits = 0;
    for (int j = 0; j < n; j++) {
        shards[j] = (uint8_t *)alloc_aligned64(L);
        build_simd_helper_table(&hts_p1[j], sc->b_bits[j], sc->betas[j], sc->weights[j]);
        size_t wb = (L * (size_t)sc->b_bits[j]) / 8u;
        wires_p1[j] = wb ? (uint8_t *)alloc_aligned64(wb) : NULL;
        if (j < 17) p1_local_bits += sc->b_bits[j];
        else if (j < 34) p1_s1_bits += sc->b_bits[j];
        else p1_s2_bits += sc->b_bits[j];
    }
    int p1_wan_bits = p1_s1_bits + p1_s2_bits;

    /* Mode A: Build 89b independent basis-extension tables (+5b shard 34, +6b shard 35) */
    uint8_t ext_betas_34[8], dual_old_34[8], dual_ext_34[8];
    uint8_t ext_betas_35[8], dual_old_35[8], dual_ext_35[8];
    build_stateful_basis_extension(3, sc->betas[34], ext_betas_34, dual_old_34, dual_ext_34);
    build_stateful_basis_extension(2, sc->betas[35], ext_betas_35, dual_old_35, dual_ext_35);

    int b_ext34 = 8 - sc->b_bits[34]; /* 5 */
    int b_ext35 = 8 - sc->b_bits[35]; /* 6 */
    int p2_wan_bits_89 = b_ext34 + b_ext35; /* 11 */
    int total_wan_bits_89 = p1_wan_bits + p2_wan_bits_89; /* 89 */

    SimdHelperTable ht_ext34, ht_ext35;
    build_simd_helper_table(&ht_ext34, b_ext34, ext_betas_34, dual_ext_34);
    build_simd_helper_table(&ht_ext35, b_ext35, ext_betas_35, dual_ext_35);

    SimdHelperTable hts_rec34[2], hts_rec35[2];
    build_simd_helper_table(&hts_rec34[0], 3, sc->betas[34], dual_old_34);
    build_simd_helper_table(&hts_rec34[1], 5, ext_betas_34,  dual_ext_34);
    build_simd_helper_table(&hts_rec35[0], 2, sc->betas[35], dual_old_35);
    build_simd_helper_table(&hts_rec35[1], 6, ext_betas_35,  dual_ext_35);

    /* Mode B: Dynamically solve 86b optimal joint 4-cycle completion plan (+4b shard 34, +4b shard 35) */
    Joint86Plan j86;
    build_joint_86b_plan(sc, &j86);
    int b_j86_34 = 4, b_j86_35 = 4;
    int p2_wan_bits_86 = b_j86_34 + b_j86_35; /* 8 */
    int total_wan_bits_86 = p1_wan_bits + p2_wan_bits_86; /* 86 */

    uint8_t j86_b34[8] = {0}, j86_w34[8] = {0};
    uint8_t j86_b35[8] = {0}, j86_w35[8] = {0};
    for (int s = 0; s < 4; s++) {
        j86_b34[s] = j86.ext34_betas[s]; j86_w34[s] = j86.dual34_ext[s];
        j86_b35[s] = j86.ext35_betas[s]; j86_w35[s] = j86.dual35_ext[s];
    }
    SimdHelperTable ht_j86_ext34, ht_j86_ext35;
    build_simd_helper_table(&ht_j86_ext34, b_j86_34, j86_b34, j86_w34);
    build_simd_helper_table(&ht_j86_ext35, b_j86_35, j86_b35, j86_w35);

    /* Build 47-stream table for the 3 implicit bits (Site-0 shards 2..16 + P1 WAN wires 19..50) */
    SimdHelperTable hts_j86_impl[47];
    uint8_t dummy_b8[8] = {1, 2, 4, 8, 16, 32, 64, 128};
    for (int j = 2; j < 17; j++) {
        int nonzero = 0;
        for (int k = 0; k < 8; k++) if (j86.impl_w_s0[j - 2][k]) nonzero = 1;
        build_simd_helper_table(&hts_j86_impl[j - 2], nonzero ? 8 : 0, dummy_b8, j86.impl_w_s0[j - 2]);
    }
    for (int j = 19; j < 51; j++) {
        int nonzero = 0;
        for (int s = 0; s < sc->b_bits[j]; s++) if (j86.impl_w_p1[j - 19][s]) nonzero = 1;
        build_simd_helper_table(&hts_j86_impl[15 + (j - 19)], nonzero ? sc->b_bits[j] : 0,
                                sc->betas[j], j86.impl_w_p1[j - 19]);
    }

    uint8_t j86_d34_p1[8] = {0}, j86_d34_impl[8] = {0};
    for (int s = 0; s < 3; s++) j86_d34_p1[s] = j86.dual34_p1[s];
    j86_d34_impl[0] = j86.dual34_impl; /* bit 0 of impl_buf */

    uint8_t j86_d35_p1[8] = {0}, j86_d35_impl[8] = {0};
    for (int s = 0; s < 2; s++) j86_d35_p1[s] = j86.dual35_p1[s];
    j86_d35_impl[1] = j86.dual35_impl[0]; /* bit 1 of impl_buf */
    j86_d35_impl[2] = j86.dual35_impl[1]; /* bit 2 of impl_buf */

    SimdHelperTable hts_j86_rec34[3], hts_j86_rec35[3];
    build_simd_helper_table(&hts_j86_rec34[0], 3, sc->betas[34], j86_d34_p1);
    build_simd_helper_table(&hts_j86_rec34[1], 4, j86_b34,       j86_w34);
    build_simd_helper_table(&hts_j86_rec34[2], 8, dummy_b8,      j86_d34_impl);

    build_simd_helper_table(&hts_j86_rec35[0], 2, sc->betas[35], j86_d35_p1);
    build_simd_helper_table(&hts_j86_rec35[1], 4, j86_b35,       j86_w35);
    build_simd_helper_table(&hts_j86_rec35[2], 8, dummy_b8,      j86_d35_impl);

    uint8_t *wire_ext34  = (uint8_t *)alloc_aligned64((L * (size_t)b_ext34) / 8u);
    uint8_t *wire_ext35  = (uint8_t *)alloc_aligned64((L * (size_t)b_ext35) / 8u);
    uint8_t *wire_j86_34 = (uint8_t *)alloc_aligned64((L * (size_t)b_j86_34) / 8u);
    uint8_t *wire_j86_35 = (uint8_t *)alloc_aligned64((L * (size_t)b_j86_35) / 8u);
    uint8_t *impl_buf    = (uint8_t *)alloc_aligned64(L);

    uint8_t *rec_00 = (uint8_t *)alloc_aligned64(L);
    uint8_t *rec_01 = (uint8_t *)alloc_aligned64(L);
    uint8_t *rec_10 = (uint8_t *)alloc_aligned64(L);
    uint8_t *rec_11 = (uint8_t *)alloc_aligned64(L);
    uint8_t *rec_34 = (uint8_t *)alloc_aligned64(L);
    uint8_t *rec_35 = (uint8_t *)alloc_aligned64(L);

    /* Encode deterministic valid C22 codeword */
    encode_from_H(sc, shards, L);

    /* Record ground-truth SHA-256 of ALL 4 erased shards AND shards 34, 35 */
    uint8_t orig_sha[6][32];
    int check_idx[6] = {0, 1, 17, 18, 34, 35};
    const char *check_lbl[6] = {
        "(0,0) [shard 0 ]", "(0,1) [shard 1 ]", "(1,0) [shard 17]",
        "(1,1) [shard 18]", "(2,0) [shard 34]", "(2,1) [shard 35]"
    };
    for (int i = 0; i < 6; i++) sha256_buf(shards[check_idx[i]], L, orig_sha[i]);

    /* Helper extraction (producing ONLY packed wire buffers) */
    for (int j = 0; j < n; j++) {
        if (hts_p1[j].b == 0) continue;
        extract_blocks_simd(&hts_p1[j], shards[j], wires_p1[j], 0, num_blks);
    }
    extract_blocks_simd(&ht_ext34, shards[34], wire_ext34, 0, num_blks);
    extract_blocks_simd(&ht_ext35, shards[35], wire_ext35, 0, num_blks);
    extract_blocks_simd(&ht_j86_ext34, shards[34], wire_j86_34, 0, num_blks);
    extract_blocks_simd(&ht_j86_ext35, shards[35], wire_j86_35, 0, num_blks);

    /* Strict airgap test: poison ALL non-Site-0 surviving shard pointers (incl. 0,1,17,18,34,35)
     * in reconstructor job so it is physically IMPOSSIBLE to read them during reconstruction! */
    uint8_t *shards_airgap[SIMD_MAX_N];
    int airgap_null_count = 0;
    for (int j = 0; j < n; j++) {
        shards_airgap[j] = (j >= 2 && j < 17) ? shards[j] : NULL;
        if (shards_airgap[j] == NULL) airgap_null_count++;
    }
    if (shards_airgap[0] || shards_airgap[1] || shards_airgap[17] ||
        shards_airgap[18] || shards_airgap[34] || shards_airgap[35] || airgap_null_count != 36) {
        fprintf(stderr, "FATAL: airgap invariant violated!\n");
        return 28;
    }

    uint8_t *j86_impl_inputs[47];
    for (int j = 2; j < 17; j++) j86_impl_inputs[j - 2] = shards_airgap[j];
    for (int j = 19; j < 51; j++) j86_impl_inputs[15 + (j - 19)] = wires_p1[j];

    StatefulJob tmpl;
    memset(&tmpl, 0, sizeof(tmpl));
    tmpl.hts_p1 = hts_p1;
    tmpl.shards = shards_airgap;
    tmpl.wires_p1 = wires_p1;
    tmpl.ht_ext34 = &ht_ext34;
    tmpl.ht_ext35 = &ht_ext35;
    tmpl.hts_rec34 = hts_rec34;
    tmpl.hts_rec35 = hts_rec35;
    tmpl.wire_ext34 = wire_ext34;
    tmpl.wire_ext35 = wire_ext35;
    tmpl.ht_j86_ext34 = &ht_j86_ext34;
    tmpl.ht_j86_ext35 = &ht_j86_ext35;
    tmpl.hts_j86_impl = hts_j86_impl;
    tmpl.j86_impl_inputs = j86_impl_inputs;
    tmpl.hts_j86_rec34 = hts_j86_rec34;
    tmpl.hts_j86_rec35 = hts_j86_rec35;
    tmpl.wire_j86_34 = wire_j86_34;
    tmpl.wire_j86_35 = wire_j86_35;
    tmpl.impl_buf = impl_buf;
    tmpl.rec_00 = rec_00;
    tmpl.rec_01 = rec_01;
    tmpl.rec_10 = rec_10;
    tmpl.rec_11 = rec_11;
    tmpl.rec_34 = rec_34;
    tmpl.rec_35 = rec_35;
    tmpl.n = n;
    tmpl.blk_start = 0;
    tmpl.blk_end = num_blks;

    uint8_t *rec_ptrs[6] = { rec_00, rec_01, rec_10, rec_11, rec_34, rec_35 };
    char rec_hex_89[6][65], rec_hex_86[6][65];

    /* Single-threaded airgapped SHA-256 verification for Mode A (89b) */
    poison_outputs(rec_ptrs, L);
    execute_stateful_4cycle_completion(&tmpl);
    verify_6_sha256("89b-1T", rec_ptrs, orig_sha, check_lbl, L, rec_hex_89);

    /* Single-threaded airgapped SHA-256 verification for Mode B (86b) */
    poison_outputs(rec_ptrs, L);
    memset(impl_buf, 0x5A, L);
    execute_joint_86b_4cycle_completion(&tmpl);
    verify_6_sha256("86b-1T", rec_ptrs, orig_sha, check_lbl, L, rec_hex_86);

    /* Benchmarks + POST-TIMING multi-threaded SHA-256 verification for BOTH modes */
    StatefulJob ext_tmpl = tmpl;
    ext_tmpl.shards = shards;

    /* Mode A (89b) benchmarks */
    double t89_ext_1t  = run_mt(1,          0, iters, num_blks, &ext_tmpl);
    double t89_ext_4t  = (mt_threads != 4) ? run_mt(4, 0, iters, num_blks, &ext_tmpl) : 0.0;
    double t89_ext_mt  = run_mt(mt_threads, 0, iters, num_blks, &ext_tmpl);
    if (mt_threads == 4) t89_ext_4t = t89_ext_mt;

    double t89_bext_1t = run_mt(1,          1, iters, num_blks, &tmpl);
    double t89_bext_mt = run_mt(mt_threads, 1, iters, num_blks, &tmpl);

    poison_outputs(rec_ptrs, L);
    double t89_full_1t = run_mt(1,          2, iters, num_blks, &tmpl);
    verify_6_sha256("89b-post-1T", rec_ptrs, orig_sha, check_lbl, L, NULL);

    poison_outputs(rec_ptrs, L);
    double t89_full_4t = (mt_threads != 4) ? run_mt(4, 2, iters, num_blks, &tmpl) : 0.0;
    if (mt_threads != 4) verify_6_sha256("89b-post-4T", rec_ptrs, orig_sha, check_lbl, L, NULL);

    poison_outputs(rec_ptrs, L);
    double t89_full_mt = run_mt(mt_threads, 2, iters, num_blks, &tmpl);
    verify_6_sha256("89b-post-MT", rec_ptrs, orig_sha, check_lbl, L, NULL);
    if (mt_threads == 4) t89_full_4t = t89_full_mt;

    /* Mode B (86b) benchmarks */
    double t86_ext_1t  = run_mt(1,          3, iters, num_blks, &ext_tmpl);
    double t86_ext_4t  = (mt_threads != 4) ? run_mt(4, 3, iters, num_blks, &ext_tmpl) : 0.0;
    double t86_ext_mt  = run_mt(mt_threads, 3, iters, num_blks, &ext_tmpl);
    if (mt_threads == 4) t86_ext_4t = t86_ext_mt;

    double t86_p2_1t   = run_mt(1,          4, iters, num_blks, &tmpl);
    double t86_p2_mt   = run_mt(mt_threads, 4, iters, num_blks, &tmpl);

    poison_outputs(rec_ptrs, L);
    memset(impl_buf, 0x5A, L);
    double t86_full_1t = run_mt(1,          5, iters, num_blks, &tmpl);
    verify_6_sha256("86b-post-1T", rec_ptrs, orig_sha, check_lbl, L, NULL);

    poison_outputs(rec_ptrs, L);
    memset(impl_buf, 0x5A, L);
    double t86_full_4t = (mt_threads != 4) ? run_mt(4, 5, iters, num_blks, &tmpl) : 0.0;
    if (mt_threads != 4) verify_6_sha256("86b-post-4T", rec_ptrs, orig_sha, check_lbl, L, NULL);

    poison_outputs(rec_ptrs, L);
    memset(impl_buf, 0x5A, L);
    double t86_full_mt = run_mt(mt_threads, 5, iters, num_blks, &tmpl);
    verify_6_sha256("86b-post-MT", rec_ptrs, orig_sha, check_lbl, L, NULL);
    if (mt_threads == 4) t86_full_4t = t86_full_mt;

    /* Accounting metrics */
    double p1_tot_bytes     = (double)L * (double)(p1_local_bits + p1_wan_bits) / 8.0; /* 161b -> 322 MiB */
    double ext_scan_bytes   = (double)L * 49.0;                                         /* 47 P1 + 2 P2 scans */
    double rec4_out_bytes   = (double)L * 4.0;                                          /* 4 erased shards = 64 MiB */
    double bext_out_bytes   = (double)L * 2.0;                                          /* 2 Site-2 shards = 32 MiB */

    double wan89_bytes      = (double)L * (double)total_wan_bits_89 / 8.0;              /* 89b -> 178 MiB */
    double p2_ext89_bytes   = (double)L * (double)p2_wan_bits_89 / 8.0;                 /* 11b -> 22 MiB */
    double wire89_tot_bytes = p1_tot_bytes + p2_ext89_bytes;                            /* 172b -> 344 MiB */
    double full89_in_bytes  = wire89_tot_bytes + (double)L * 15.0;                      /* +240 MiB local XOR = 584 MiB */
    double sav89_2g         = 100.0 * (120.0 - (double)total_wan_bits_89) / 120.0;
    double sav89_1g         = 100.0 * (128.0 - (double)total_wan_bits_89) / 128.0;

    double wan86_bytes      = (double)L * (double)total_wan_bits_86 / 8.0;              /* 86b -> 172 MiB */
    double p2_ext86_bytes   = (double)L * (double)p2_wan_bits_86 / 8.0;                 /* 8b -> 16 MiB */
    double wire86_tot_bytes = p1_tot_bytes + p2_ext86_bytes;                            /* 169b -> 338 MiB */
    double full86_in_bytes  = wire86_tot_bytes + (double)L * 15.0;                      /* +240 MiB local Site-0 = 578 MiB */
    double sav86_2g         = 100.0 * (120.0 - (double)total_wan_bits_86) / 120.0;
    double sav86_1g         = 100.0 * (128.0 - (double)total_wan_bits_86) / 128.0;

    printf("========================================================================================\n");
    printf("C22 Norm-One T_{3x17}(1,1,2) Live Airgapped 86b Joint & 89b Independent 4-Cycle Verifier\n");
    printf("Backend: %s | Shard: %zu MiB | Iters: %d | MT: %d threads\n",
           backend_str, shard_mib, iters, mt_threads);
    printf("Erased-helper width check: b[0]=%u, b[1]=%u, b[17]=%u, b[18]=%u (PASS)\n",
           sc->b_bits[0], sc->b_bits[1], sc->b_bits[17], sc->b_bits[18]);
    printf("Airgap invariant: %d/51 non-Site-0 shard pointers NULL (shards[0,1,17,18,34,35]=NULL) PASS\n",
           airgap_null_count);
    printf("========================================================================================\n");
    printf("Shared Phase 1   : %d WAN bits/byte (Site 1=%db, Site 2=%db; shard 34=%db, shard 35=%db) + %db local | %.2f MiB WAN\n",
           p1_wan_bits, p1_s1_bits, p1_s2_bits, sc->b_bits[34], sc->b_bits[35], p1_local_bits,
           ((double)L * (double)p1_wan_bits / 8.0) / (1024.0 * 1024.0));

    printf("\n--- MODE A: 89-WAN-BIT INDEPENDENT BASIS-EXTENSION (78 + 11) ---\n");
    printf("Phase 2 WAN ext  : +%d bits/byte (shard 34=+%db, shard 35=+%db complementary basis) | %.2f MiB\n",
           p2_wan_bits_89, b_ext34, b_ext35, p2_ext89_bytes / (1024.0 * 1024.0));
    printf("Total 4-Cycle WAN: %d bits/byte (%.2f MiB) | Saved: %.2f%% vs 120b (2g), %.2f%% vs 128b (1g)\n",
           total_wan_bits_89, wan89_bytes / (1024.0 * 1024.0), sav89_2g, sav89_1g);
    printf("Shard 34 basis   : retained={%u,%u,%u} + ext={%u,%u,%u,%u,%u} -> dual={%u,%u,%u | %u,%u,%u,%u,%u}\n",
           sc->betas[34][0], sc->betas[34][1], sc->betas[34][2],
           ext_betas_34[0], ext_betas_34[1], ext_betas_34[2], ext_betas_34[3], ext_betas_34[4],
           dual_old_34[0], dual_old_34[1], dual_old_34[2],
           dual_ext_34[0], dual_ext_34[1], dual_ext_34[2], dual_ext_34[3], dual_ext_34[4]);
    printf("Shard 35 basis   : retained={%u,%u} + ext={%u,%u,%u,%u,%u,%u} -> dual={%u,%u | %u,%u,%u,%u,%u,%u}\n",
           sc->betas[35][0], sc->betas[35][1],
           ext_betas_35[0], ext_betas_35[1], ext_betas_35[2], ext_betas_35[3], ext_betas_35[4], ext_betas_35[5],
           dual_old_35[0], dual_old_35[1],
           dual_ext_35[0], dual_ext_35[1], dual_ext_35[2], dual_ext_35[3], dual_ext_35[4], dual_ext_35[5]);

    printf("\nAirgapped 89b 100%% FIPS 180-4 SHA-256 (1T + post-4T + post-%dT PASS):\n", mt_threads);
    for (int i = 0; i < 6; i++) {
        printf("  PASS89 %s : %.16s...\n", check_lbl[i], rec_hex_89[i]);
    }

    printf("\nLive %s 89b Throughput (%zu MiB/shard, %d iters):\n", backend_str, shard_mib, iters);
    printf("  89b 1T Helper Ext (P1+P2) : %6.2f GB/s input scan (%.3f ms)\n",
           ext_scan_bytes / (t89_ext_1t * 1e9), t89_ext_1t * 1000.0);
    printf("  89b 4T Helper Ext (P1+P2) : %6.2f GB/s input scan (%.3f ms)\n",
           ext_scan_bytes / (t89_ext_4t * 1e9), t89_ext_4t * 1000.0);
    printf("  89b %dT Helper Ext (P1+P2): %6.2f GB/s input scan (%.3f ms)\n",
           mt_threads, ext_scan_bytes / (t89_ext_mt * 1e9), t89_ext_mt * 1000.0);
    printf("  89b 1T Phase-2 Base-Ext   : %6.2f GB/s (2 shards out = %zu MiB, %.3f ms)\n",
           bext_out_bytes / (t89_bext_1t * 1e9), 2 * shard_mib, t89_bext_1t * 1000.0);
    printf("  89b %dT Phase-2 Base-Ext  : %6.2f GB/s (2 shards out = %zu MiB, %.3f ms)\n",
           mt_threads, bext_out_bytes / (t89_bext_mt * 1e9), 2 * shard_mib, t89_bext_mt * 1000.0);
    printf("  89b 1T Full 4-Cycle Comp  : %6.2f GB/s 4-shard out | %6.2f GB/s wire | %6.2f GB/s WAN-eq | %6.2f GB/s tot-in (%.3f ms)\n",
           rec4_out_bytes / (t89_full_1t * 1e9), wire89_tot_bytes / (t89_full_1t * 1e9),
           wan89_bytes / (t89_full_1t * 1e9), full89_in_bytes / (t89_full_1t * 1e9), t89_full_1t * 1000.0);
    printf("  89b 4T Full 4-Cycle Comp  : %6.2f GB/s 4-shard out | %6.2f GB/s wire | %6.2f GB/s WAN-eq | %6.2f GB/s tot-in (%.3f ms)\n",
           rec4_out_bytes / (t89_full_4t * 1e9), wire89_tot_bytes / (t89_full_4t * 1e9),
           wan89_bytes / (t89_full_4t * 1e9), full89_in_bytes / (t89_full_4t * 1e9), t89_full_4t * 1000.0);
    printf("  89b %dT Full 4-Cycle Comp : %6.2f GB/s 4-shard out | %6.2f GB/s wire | %6.2f GB/s WAN-eq | %6.2f GB/s tot-in (%.3f ms)\n",
           mt_threads, rec4_out_bytes / (t89_full_mt * 1e9), wire89_tot_bytes / (t89_full_mt * 1e9),
           wan89_bytes / (t89_full_mt * 1e9), full89_in_bytes / (t89_full_mt * 1e9), t89_full_mt * 1000.0);

    printf("\n--- MODE B: 86-WAN-BIT OPTIMAL JOINT 4-CYCLE COMPLETION (78 + 8) ---\n");
    printf("Joint Binary Rank: Site0=%d | P1(S0+78b)=%d | P1+E4=%d (exact min ext=+%db) | 86b=%d | 86b+E4=%d | 86b+34,35=%d\n",
           j86.rank_site0, j86.rank_p1, j86.rank_p1_plus_e4, j86.necessary_min_ext_bits,
           j86.rank_86b, j86.rank_86b_plus_e4, j86.rank_86b_plus_3435);
    printf("86b Phase 2 WAN  : +%d bits/byte (shard 34=+%db {%u,%u,%u,%u}, shard 35=+%db {%u,%u,%u,%u}) | %.2f MiB\n",
           p2_wan_bits_86, b_j86_34, j86.ext34_betas[0], j86.ext34_betas[1], j86.ext34_betas[2], j86.ext34_betas[3],
           b_j86_35, j86.ext35_betas[0], j86.ext35_betas[1], j86.ext35_betas[2], j86.ext35_betas[3],
           p2_ext86_bytes / (1024.0 * 1024.0));
    printf("86b Total WAN    : %d bits/byte (%.2f MiB) | Saved: %.2f%% vs 120b (2g), %.2f%% vs 128b (1g)\n",
           total_wan_bits_86, wan86_bytes / (1024.0 * 1024.0), sav86_2g, sav86_1g);
    printf("86b Shard 34     : retained={%u,%u,%u} + impl={%u} + ext={%u,%u,%u,%u} -> dual={%u,%u,%u | %u | %u,%u,%u,%u}\n",
           sc->betas[34][0], sc->betas[34][1], sc->betas[34][2], j86.impl34_beta,
           j86.ext34_betas[0], j86.ext34_betas[1], j86.ext34_betas[2], j86.ext34_betas[3],
           j86.dual34_p1[0], j86.dual34_p1[1], j86.dual34_p1[2], j86.dual34_impl,
           j86.dual34_ext[0], j86.dual34_ext[1], j86.dual34_ext[2], j86.dual34_ext[3]);
    printf("86b Shard 35     : retained={%u,%u} + impl={%u,%u} + ext={%u,%u,%u,%u} -> dual={%u,%u | %u,%u | %u,%u,%u,%u}\n",
           sc->betas[35][0], sc->betas[35][1], j86.impl35_betas[0], j86.impl35_betas[1],
           j86.ext35_betas[0], j86.ext35_betas[1], j86.ext35_betas[2], j86.ext35_betas[3],
           j86.dual35_p1[0], j86.dual35_p1[1], j86.dual35_impl[0], j86.dual35_impl[1],
           j86.dual35_ext[0], j86.dual35_ext[1], j86.dual35_ext[2], j86.dual35_ext[3]);

    printf("\nAirgapped 86b 100%% FIPS 180-4 SHA-256 (1T + post-4T + post-%dT PASS):\n", mt_threads);
    for (int i = 0; i < 6; i++) {
        printf("  PASS86 %s : %.16s...\n", check_lbl[i], rec_hex_86[i]);
    }

    printf("\nLive %s 86b Joint Throughput (%zu MiB/shard, %d iters):\n", backend_str, shard_mib, iters);
    printf("  86b 1T Helper Ext (P1+P2) : %6.2f GB/s input scan (%.3f ms)\n",
           ext_scan_bytes / (t86_ext_1t * 1e9), t86_ext_1t * 1000.0);
    printf("  86b 4T Helper Ext (P1+P2) : %6.2f GB/s input scan (%.3f ms)\n",
           ext_scan_bytes / (t86_ext_4t * 1e9), t86_ext_4t * 1000.0);
    printf("  86b %dT Helper Ext (P1+P2): %6.2f GB/s input scan (%.3f ms)\n",
           mt_threads, ext_scan_bytes / (t86_ext_mt * 1e9), t86_ext_mt * 1000.0);
    printf("  86b 1T Phase-2 Joint Rec  : %6.2f GB/s (2 shards out = %zu MiB, %.3f ms)\n",
           bext_out_bytes / (t86_p2_1t * 1e9), 2 * shard_mib, t86_p2_1t * 1000.0);
    printf("  86b %dT Phase-2 Joint Rec : %6.2f GB/s (2 shards out = %zu MiB, %.3f ms)\n",
           mt_threads, bext_out_bytes / (t86_p2_mt * 1e9), 2 * shard_mib, t86_p2_mt * 1000.0);
    printf("  86b 1T Full 4-Cycle Comp  : %6.2f GB/s 4-shard out | %6.2f GB/s wire | %6.2f GB/s WAN-eq | %6.2f GB/s tot-in (%.3f ms)\n",
           rec4_out_bytes / (t86_full_1t * 1e9), wire86_tot_bytes / (t86_full_1t * 1e9),
           wan86_bytes / (t86_full_1t * 1e9), full86_in_bytes / (t86_full_1t * 1e9), t86_full_1t * 1000.0);
    printf("  86b 4T Full 4-Cycle Comp  : %6.2f GB/s 4-shard out | %6.2f GB/s wire | %6.2f GB/s WAN-eq | %6.2f GB/s tot-in (%.3f ms)\n",
           rec4_out_bytes / (t86_full_4t * 1e9), wire86_tot_bytes / (t86_full_4t * 1e9),
           wan86_bytes / (t86_full_4t * 1e9), full86_in_bytes / (t86_full_4t * 1e9), t86_full_4t * 1000.0);
    printf("  86b %dT Full 4-Cycle Comp : %6.2f GB/s 4-shard out | %6.2f GB/s wire | %6.2f GB/s WAN-eq | %6.2f GB/s tot-in (%.3f ms)\n",
           mt_threads, rec4_out_bytes / (t86_full_mt * 1e9), wire86_tot_bytes / (t86_full_mt * 1e9),
           wan86_bytes / (t86_full_mt * 1e9), full86_in_bytes / (t86_full_mt * 1e9), t86_full_mt * 1000.0);
    printf("\nBOTH 89b INDEPENDENT AND 86b OPTIMAL JOINT MODES PASSED 100%% FIPS 180-4 SHA-256 (1T + POST-MT; sink=0x%llx).\n",
           (unsigned long long)g_anti_dse_sink);

    for (int j = 0; j < n; j++) {
        free(shards[j]);
        free(wires_p1[j]);
    }
    free(wire_ext34); free(wire_ext35);
    free(wire_j86_34); free(wire_j86_35);
    free(impl_buf);
    free(rec_00); free(rec_01); free(rec_10); free(rec_11);
    free(rec_34); free(rec_35);
    return 0;
}
