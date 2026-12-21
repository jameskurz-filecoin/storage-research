/*
 * mr_grid_gf256_codec.h
 * Zero-dependency C99 Production GF(256)[0x11b] Multi-Site MR-Grid Erasure Codec.
 *
 * SPDX-License-Identifier: MIT
 *
 * Implements systematic encoding and universal erasure decoding (single-drive
 * zero-WAN local repair, full-site peeling, and cross-site global MR recovery)
 * for Maximally Recoverable Grid Topologies T_{m x n}(a, 1, h) over GF(256)
 * with the AES / GFNI native polynomial x^8 + x^4 + x^3 + x + 1 (0x11b).
 *
 * Built-in exhaustively verified operator parameter tables:
 *   - 3-site h=1: T_{3 x n}(1, 1, 1) for n = 3..40 (incl. 4,6,8,10,12,16,20,24,32)
 *   - 3-site h=2: T_{3 x n}(1, 1, 2) for n = 3..17 (incl. 4,6,8,10,12,16)
 *   - 4-site h=1: T_{4 x n}(1, 1, 1) for n = 3..16 (incl. 4,6,8,10,12,16)
 *   - 4-site a=2: T_{4 x n}(2, 1, 1) for n = 3..16 (incl. 4,6,8,10,12,16; 2-site tolerant)
 *   - 5-site h=1: T_{5 x n}(1, 1, 1) for n = 3..6  (incl. 4,6)
 *
 * SIMD acceleration (auto-selected at compile time):
 *   - x86-64 AVX-512F + GFNI: 64-byte hardware vgf2p8mulb + vpxord
 *   - ARM64 NEON:             16-byte split-table vqtbl1q_u8 + veorq_u8
 *   - Portable C99 fallback:  64-bit XOR + 256-byte GF(256) lookup tables
 */

#ifndef MR_GRID_GF256_CODEC_H
#define MR_GRID_GF256_CODEC_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define MR_GRID_MAX_M      5
#define MR_GRID_MAX_N      40
#define MR_GRID_MAX_H      2
#define MR_GRID_MAX_CELLS  (MR_GRID_MAX_M * MR_GRID_MAX_N)

typedef enum {
    MR_GRID_OK                =  0,
    MR_GRID_ERR_INVALID_PARAM = -1,
    MR_GRID_ERR_UNSUPPORTED   = -2,
    MR_GRID_ERR_UNRECOVERABLE = -3,
    MR_GRID_ERR_ALLOC         = -4
} mr_grid_status_t;

typedef struct {
    int m; /* number of sites (rows): 3, 4, or 5 */
    int n; /* drives per site (cols): up to 40 */
    int a; /* column parities (site tolerance): 1 or 2 */
    int b; /* row parities (intra-site local repair): 1 */
    int h; /* global MR parities: 1 or 2 */
    int k; /* number of systematic data chunks = (m - a)*(n - b) - h */

    uint8_t col_alpha[MR_GRID_MAX_M]; /* MDS column check weights for a=2: {1,2,3,4,5} */
    uint8_t lambda[MR_GRID_MAX_H][MR_GRID_MAX_M][MR_GRID_MAX_N];

    /* Systematic layout maps */
    uint8_t is_data[MR_GRID_MAX_M][MR_GRID_MAX_N];
    uint8_t is_global_parity[MR_GRID_MAX_M][MR_GRID_MAX_N];
    int data_r[MR_GRID_MAX_CELLS];
    int data_c[MR_GRID_MAX_CELLS];
    int gp_r[MR_GRID_MAX_H];
    int gp_c[MR_GRID_MAX_H];

    /* Precomputed systematic encoder weights (stream each data chunk once!) */
    uint8_t eff_lam[MR_GRID_MAX_H][MR_GRID_MAX_CELLS]; /* [s][d_idx] */
    uint8_t gp_solve_inv[MR_GRID_MAX_H][MR_GRID_MAX_H];
    /* For a=2 column parity computation: given (m-2) data rows, parity rows (m-2, m-1) are linear combos */
    uint8_t col_enc_w[2][MR_GRID_MAX_M]; /* [p_row_idx][data_row] */
    /* For a=2: contribution of a unit change in cell (r, c) to parity rows (m-2, m-1) */
    uint8_t col_fix_w[2][MR_GRID_MAX_M];
} mr_grid_ctx_t;

typedef struct {
    int local_row_repairs;   /* cells repaired using intra-site XOR only (0 WAN) */
    int local_col_repairs;   /* cells repaired using column local parities */
    int global_core_repairs; /* cells repaired using global MR equations */
} mr_grid_decode_stats_t;

/* Return name of active SIMD backend ("AVX512+GFNI", "ARM64_NEON", or "SCALAR_C99"). */
const char *mr_grid_simd_backend(void);

/* Initialize codec context using built-in verified GF(256)[0x11b] parameter tables. */
mr_grid_status_t mr_grid_init(mr_grid_ctx_t *ctx, int m, int n, int a, int h);

/* Cell role query: returns 1 if cell (r, c) carries systematic user data, 0 if parity. */
static inline int mr_grid_is_data_cell(const mr_grid_ctx_t *ctx, int r, int c) {
    return ctx->is_data[r][c];
}

/*
 * Systematic encode:
 *   cells: array of m*n chunk pointers in row-major order (cells[r*n + c]).
 *          Caller populates all K data cells before calling; encoder writes
 *          all (m*n - K) parity cells (row, column, corner, and global parity cells).
 *   chunk_bytes: byte length of every chunk (any size >= 1; 64-byte alignment recommended).
 */
mr_grid_status_t mr_grid_encode(
    const mr_grid_ctx_t *ctx,
    uint8_t * const *cells,
    size_t chunk_bytes
);

/*
 * Single-drive intra-site fast local repair (ZERO cross-site WAN traffic):
 *   Repairs cell (target_r, target_c) purely by XORing the n-1 surviving cells
 *   in row target_r.
 */
mr_grid_status_t mr_grid_repair_local_drive(
    const mr_grid_ctx_t *ctx,
    uint8_t * const *cells,
    int target_r,
    int target_c,
    size_t chunk_bytes
);

/*
 * Universal MR-Grid erasure decoder:
 *   cells: array of m*n chunk pointers (erased entries will be overwritten with recovered data).
 *   erased: array of m*n flags (1 = erased, 0 = intact).
 *   chunk_bytes: byte length of each chunk.
 *   stats_out: optional (may be NULL) breakdown of local vs. global recovery counts.
 *
 * Automatically uses zero-WAN local row XOR whenever possible, then peels
 * column parities (including 2-site MDS column repair when a=2), and finally
 * solves any remaining cross-site core via exact GF(256)[0x11b] Gaussian elimination.
 * Returns MR_GRID_ERR_UNRECOVERABLE if the erasure pattern exceeds the topology's MR capacity.
 */
mr_grid_status_t mr_grid_decode(
    const mr_grid_ctx_t *ctx,
    uint8_t * const *cells,
    const uint8_t *erased,
    size_t chunk_bytes,
    mr_grid_decode_stats_t *stats_out
);

/*
 * Verify that all m*n chunks satisfy every row, column, and global parity check.
 * Returns MR_GRID_OK if all syndromes are identically zero across all chunk_bytes.
 */
mr_grid_status_t mr_grid_verify_codeword(
    const mr_grid_ctx_t *ctx,
    const uint8_t * const *cells,
    size_t chunk_bytes
);

#ifdef __cplusplus
}
#endif

#endif /* MR_GRID_GF256_CODEC_H */
