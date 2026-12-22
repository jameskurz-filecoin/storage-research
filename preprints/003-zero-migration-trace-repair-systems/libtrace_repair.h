/*
 * libtrace_repair.h — Zero-Dependency Single-Header C11 Trace-Repair Codec Library
 *
 * SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Storage Systems Research
 *
 * Provides production-ready, zero-migration direct-helper F_2-linear trace repair
 * with runtime/compile-time SIMD acceleration (x86_64 AVX-512 GFNI, ARM64 NEON,
 * and portable scalar C11 fallback) plus an apples-to-apples SIMD GF(256) full-symbol
 * baseline decoder for three storage code families over GF(256) [0x11d]:
 *
 *   1. Norm-One MR Grid T_{3x17}(1,1,2) [n=51, k=30]:
 *      - Phase-1 single-target repair: 60 WAN bits/byte (Site 1 = 0b, Site 2 = 60b; -50.0% vs 120b)
 *      - Completed 4-cycle repair:     68 WAN bits/byte (+8b on (2,0),(2,d); -43.3% vs 120b)
 *      - Both semilinear orbits (d=1 QR, d=3 QNR), covering all 408 4-cycles.
 *
 *   2. 3-Site Subfield-Coset Frobenius MR-LRC T_{3x12}(0,1,2) [n=36, k=31]:
 *      - Uniform 110/110/110 WAN bits/byte across all 3 sites (-34.5% vs 168b min / -37.5% vs 176b / -42.7% vs 192b).
 *
 *   3. Deployed Intel ISA-L Cauchy RS(20,16) [n=20, k=16]:
 *      - Zero-format-change combined S_Y + sa3 dispatch across all 20 nodes:
 *        85.00 bits/byte average (83b min, 88b worst; -33.6% vs 128b full-symbol).
 *
 * Usage:
 *   In ONE C/C++ translation unit, define LIBTRACE_REPAIR_IMPLEMENTATION before including:
 *     #define LIBTRACE_REPAIR_IMPLEMENTATION
 *     #include "libtrace_repair.h"
 *   In all other files, simply #include "libtrace_repair.h".
 *
 * Compile flags:
 *   cc -O3 -std=c11 -Wall -Wextra -Werror -march=native ...
 *   (Define LTR_PORTABLE_SCALAR to force the portable scalar C11 backend.)
 */

#ifndef LIBTRACE_REPAIR_H
#define LIBTRACE_REPAIR_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Backend detection */
#if !defined(LTR_PORTABLE_SCALAR) && defined(__AVX512F__) && defined(__AVX512BW__) && defined(__GFNI__)
#include <immintrin.h>
#define LTR_BACKEND_GFNI 1
#define LTR_BACKEND_NEON 0
#elif !defined(LTR_PORTABLE_SCALAR) && (defined(__aarch64__) || defined(__ARM_NEON))
#include <arm_neon.h>
#define LTR_BACKEND_GFNI 0
#define LTR_BACKEND_NEON 1
#else
#define LTR_BACKEND_GFNI 0
#define LTR_BACKEND_NEON 0
#endif

/* ============================================================================
 * Public Constants & Data Structures
 * ============================================================================ */

#define LTR_BLOCK_BYTES      512u /* Wire-packing block granularity (must divide shard length L) */
#define LTR_GF256_POLY       0x11du

/* Code 1: Norm-One T_{3x17}(1,1,2) */
#define LTR_NORMONE_M          3
#define LTR_NORMONE_COLS       17
#define LTR_NORMONE_N          51
#define LTR_NORMONE_R          21
#define LTR_NORMONE_K          30
#define LTR_NORMONE_NUM_ORBITS 2

/* Code 2: MR-LRC T_{3x12}(0,1,2) */
#define LTR_MRLRC_SITES        3
#define LTR_MRLRC_COLS         12
#define LTR_MRLRC_N            36
#define LTR_MRLRC_R            5
#define LTR_MRLRC_K            31

/* Code 3: Intel ISA-L Cauchy RS(20,16) */
#define LTR_RS2016_N           20
#define LTR_RS2016_K           16
#define LTR_RS2016_R           4
#define LTR_RS2016_CLASSES     5

/* Precomputed split-slice SIMD/scalar projection and reconstruction table for one helper */
typedef struct {
    int b; /* bits per GF(256) byte transmitted by this helper (0..8) */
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
} ltr_helper_table_t;

/* Precomputed SIMD/scalar GF(256) multiplication table for full-symbol baseline */
typedef struct {
    uint8_t coeff;
    uint8_t mul_lut[256];
    uint64_t gfni_mat;
    uint8_t neon_lo[16];
    uint8_t neon_hi[16];
} ltr_fullsym_mul_t;

/* Norm-One T_{3x17}(1,1,2) pre-verified orbit table */
typedef struct {
    const char *name;
    int orbit_d;
    int col_d;
    int erased4[4];
    int target_idx;
    uint8_t local_basis_img[LTR_NORMONE_COLS][8];
    uint8_t s2_b_bits[LTR_NORMONE_COLS];
    uint8_t s2_betas[LTR_NORMONE_COLS][8];
    uint8_t s2_weights[LTR_NORMONE_COLS][8];
    uint8_t p2_a_betas[4];
    uint8_t p2_b_betas[4];
    uint8_t dual_a_p1[4];
    uint8_t dual_a_p2[4];
    uint8_t dual_b_p1[4];
    uint8_t dual_b_p2[4];
} ltr_normone_scheme_t;

/* MR-LRC T_{3x12}(0,1,2) pre-verified site witness */
typedef struct {
    int failed_site;
    int erased[2];
    int target;
    int wan_bits;
    int local_bits;
    int per_site_bits[3];
    uint8_t dual[8][LTR_MRLRC_N];
} ltr_mrlrc_witness_t;

/* RS(20,16) ISA-L Cauchy equivalence-class repair polynomial table */
typedef struct {
    int base_node; /* covers base_node .. base_node + 3 */
    int bw_bits;
    const char *source;
    uint8_t abc[8][3]; /* (a_t, b_t, c_t) for p_t(y) = a_t*y^3 + b_t*y + c_t, y = j ^ target */
} ltr_rs2016_class_t;

/* Generic compiled trace-repair plan for an arbitrary linear code over GF(256) */
typedef struct {
    int n_shards;
    int target;
    int total_bits;
    uint8_t b_bits[64];
    ltr_helper_table_t helpers[64];
} ltr_repair_plan_t;

/* Compiled Norm-One 60b P1 / 68b 4-Cycle plan */
typedef struct {
    int orbit_idx;
    int col_d;
    ltr_helper_table_t p1_tables[34];  /* [0..16] local Site 0, [17..33] remote Site 2 */
    ltr_helper_table_t p2_a_ext;       /* 4b P2 on (2,0) */
    ltr_helper_table_t p2_b_ext;       /* 4b P2 on (2,col_d) */
    ltr_helper_table_t rec_s2a[2];     /* combine 4b P1 + 4b P2 -> (2,0) */
    ltr_helper_table_t rec_s2b[2];     /* combine 4b P1 + 4b P2 -> (2,col_d) */
} ltr_normone_plan_t;

/* ============================================================================
 * Public API Declarations
 * ============================================================================ */

void ltr_init(void);
const char *ltr_backend_name(int force_portable);

/* GF(256) [0x11d] scalar primitives */
uint8_t ltr_gf_mul(uint8_t a, uint8_t b);
uint8_t ltr_gf_inv(uint8_t a);
uint8_t ltr_gf_trace(uint8_t a);

/* Build helper split-slice table & generic dual-row compiler */
void ltr_build_helper_table(ltr_helper_table_t *ht, int b,
                            const uint8_t betas[8], const uint8_t weights[8]);
int ltr_compile_from_dual(ltr_repair_plan_t *plan, int n_shards, int target,
                          const uint8_t dual_rows[8][64]);

/* Core split-slice SIMD/scalar helper extraction & coordinator reconstruction */
void ltr_extract_blocks(int force_portable, const ltr_helper_table_t *ht,
                        const uint8_t *shard_in, uint8_t *wire_out,
                        size_t blk_start, size_t blk_end);
void ltr_reconstruct_blocks(int force_portable, const ltr_helper_table_t *hts,
                            const uint8_t * const *wires_in, int n_inputs,
                            uint8_t *shard_out, size_t blk_start, size_t blk_end);
void ltr_xor_buf(int force_portable, uint8_t *dst, const uint8_t *src, size_t nbytes);
void ltr_xor2_buf(int force_portable, uint8_t *dst, const uint8_t *a,
                  const uint8_t *b, size_t nbytes);

/* Apples-to-apples SIMD GF(256) full-symbol multiply-accumulate baseline */
void ltr_build_fullsym_mul(ltr_fullsym_mul_t *m, uint8_t coeff);
void ltr_fullsym_reconstruct_blocks(int force_portable, const ltr_fullsym_mul_t *muls,
                                    const uint8_t * const *shards_in, int n_inputs,
                                    uint8_t *shard_out, size_t blk_start, size_t blk_end);

/* Code 1: Norm-One T_{3x17}(1,1,2) API */
void ltr_normone_init_plan(ltr_normone_plan_t *plan, int orbit_idx);
void ltr_normone_helper_extract(int force_portable, const ltr_normone_plan_t *plan,
                                const uint8_t * const s2_shards[LTR_NORMONE_COLS],
                                uint8_t *wan_p1[LTR_NORMONE_COLS],
                                uint8_t *wan_p2_a, uint8_t *wan_p2_b,
                                size_t blk_start, size_t blk_end);
void ltr_normone_decode_p1(int force_portable, const ltr_normone_plan_t *plan,
                           const uint8_t * const local_s0[LTR_NORMONE_COLS],
                           const uint8_t * const wan_p1[LTR_NORMONE_COLS],
                           uint8_t *rec_00, size_t blk_start, size_t blk_end);
void ltr_normone_decode_4cycle(int force_portable, const ltr_normone_plan_t *plan,
                               const uint8_t * const local_s0[LTR_NORMONE_COLS],
                               const uint8_t * const wan_p1[LTR_NORMONE_COLS],
                               const uint8_t *wan_p2_a, const uint8_t *wan_p2_b,
                               uint8_t *rec_00, uint8_t *rec_0d,
                               uint8_t *rec_10, uint8_t *rec_1d,
                               uint8_t *rec_20, uint8_t *rec_2d,
                               size_t blk_start, size_t blk_end);

/* Code 2: MR-LRC T_{3x12}(0,1,2) uniform 110b API */
int ltr_mrlrc_init_plan(ltr_repair_plan_t *plan, int failed_site);
void ltr_mrlrc_build_H(uint8_t H[LTR_MRLRC_R][LTR_MRLRC_N]);

/* Code 3: Intel ISA-L Cauchy RS(20,16) 85.00b avg dispatch API */
int ltr_rs2016_init_plan(ltr_repair_plan_t *plan, int target_node);
void ltr_rs2016_build_H(uint8_t H[LTR_RS2016_R][LTR_RS2016_N]);
int ltr_rs2016_node_bw(int target_node);

/* Exposed read-only metadata tables */
extern const uint8_t LTR_NORMONE_H[LTR_NORMONE_R][LTR_NORMONE_N];
extern const ltr_normone_scheme_t LTR_NORMONE_SCHEMES[LTR_NORMONE_NUM_ORBITS];
extern const uint8_t LTR_MRLRC_Z_TAGS[LTR_MRLRC_COLS];
extern const uint8_t LTR_MRLRC_SITE_MULTS[LTR_MRLRC_SITES];
extern const ltr_mrlrc_witness_t LTR_MRLRC_WITNESSES[LTR_MRLRC_SITES];
extern const ltr_rs2016_class_t LTR_RS2016_DISPATCH[LTR_RS2016_CLASSES];

/* ============================================================================
 * Implementation Section
 * ============================================================================ */

#ifdef LIBTRACE_REPAIR_IMPLEMENTATION

static int g_ltr_inited = 0;
static uint8_t g_ltr_mul[256][256];
static uint8_t g_ltr_inv[256];
static uint8_t g_ltr_tr[256];

const uint8_t LTR_NORMONE_H[LTR_NORMONE_R][LTR_NORMONE_N] = {
    {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
    {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
    {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1},
    {1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
    {0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
    {0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
    {0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
    {0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
    {0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
    {0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
    {0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0},
    {0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0},
    {0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0},
    {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0},
    {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0},
    {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0},
    {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0},
    {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0},
    {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0},
    {1, 15, 26, 36, 38, 44, 59, 85, 89, 96, 100, 145, 150, 169, 185, 193, 223, 214, 230, 174, 160, 17, 94, 167, 235, 106, 124, 3, 108, 116, 172, 77, 46, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
    {1, 150, 85, 96, 44, 38, 169, 26, 193, 36, 185, 223, 15, 59, 100, 89, 145, 215, 226, 190, 28, 114, 55, 5, 180, 239, 132, 244, 32, 233, 156, 103, 51, 253, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
};

const ltr_normone_scheme_t LTR_NORMONE_SCHEMES[LTR_NORMONE_NUM_ORBITS] = {
    {
        "Norm-One T_{3x17}(1,1,2) Orbit A (QR, d=1, cols {0,1})",
        1, 1,
        {0, 1, 17, 18}, 0,
        {
            {0, 0, 0, 0, 0, 0, 0, 0},
            {0, 0, 0, 0, 0, 0, 0, 0},
            {23, 101, 174, 243, 107, 171, 91, 2},
            {192, 214, 213, 5, 154, 84, 184, 217},
            {236, 124, 230, 138, 217, 56, 244, 17},
            {5, 254, 46, 220, 108, 237, 103, 114},
            {62, 49, 179, 160, 68, 42, 112, 184},
            {24, 143, 168, 127, 167, 27, 134, 25},
            {53, 39, 159, 248, 244, 87, 138, 81},
            {20, 171, 86, 35, 44, 5, 111, 32},
            {252, 43, 154, 125, 137, 240, 188, 195},
            {118, 157, 64, 230, 251, 92, 73, 60},
            {128, 162, 242, 203, 210, 241, 79, 150},
            {101, 4, 196, 193, 236, 58, 53, 204},
            {168, 244, 235, 144, 237, 80, 36, 172},
            {135, 144, 32, 207, 233, 146, 92, 70},
            {75, 98, 11, 150, 248, 216, 13, 166}
        },
        {4, 4, 4, 3, 3, 3, 4, 3, 3, 4, 4, 4, 3, 4, 3, 4, 3},
        {
            {65, 16, 36, 132, 0, 0, 0, 0},
            {101, 176, 52, 16, 0, 0, 0, 0},
            {241, 36, 65, 16, 0, 0, 0, 0},
            {176, 36, 81, 0, 0, 0, 0, 0},
            {213, 16, 101, 0, 0, 0, 0, 0},
            {225, 52, 16, 0, 0, 0, 0, 0},
            {225, 117, 16, 36, 0, 0, 0, 0},
            {65, 160, 52, 0, 0, 0, 0, 0},
            {65, 176, 16, 0, 0, 0, 0, 0},
            {101, 52, 132, 16, 0, 0, 0, 0},
            {52, 65, 16, 132, 0, 0, 0, 0},
            {52, 148, 65, 16, 0, 0, 0, 0},
            {160, 81, 52, 0, 0, 0, 0, 0},
            {176, 81, 36, 16, 0, 0, 0, 0},
            {36, 81, 16, 0, 0, 0, 0, 0},
            {36, 16, 132, 65, 0, 0, 0, 0},
            {213, 65, 36, 0, 0, 0, 0, 0}
        },
        {
            {6, 214, 87, 177, 0, 0, 0, 0},
            {102, 238, 103, 67, 0, 0, 0, 0},
            {241, 47, 103, 13, 0, 0, 0, 0},
            {10, 247, 138, 0, 0, 0, 0, 0},
            {63, 64, 149, 0, 0, 0, 0, 0},
            {236, 44, 120, 0, 0, 0, 0, 0},
            {198, 250, 103, 165, 0, 0, 0, 0},
            {251, 143, 186, 0, 0, 0, 0, 0},
            {187, 229, 188, 0, 0, 0, 0, 0},
            {12, 201, 103, 90, 0, 0, 0, 0},
            {40, 42, 140, 235, 0, 0, 0, 0},
            {146, 17, 115, 20, 0, 0, 0, 0},
            {104, 216, 249, 0, 0, 0, 0, 0},
            {83, 105, 103, 25, 0, 0, 0, 0},
            {110, 18, 78, 0, 0, 0, 0, 0},
            {29, 204, 163, 168, 0, 0, 0, 0},
            {175, 28, 255, 0, 0, 0, 0, 0}
        },
        {1, 2, 4, 8},
        {1, 2, 4, 8},
        {142, 2, 1, 71},
        {35, 216, 135, 67},
        {142, 71, 200, 141},
        {35, 216, 135, 67}
    },
    {
        "Norm-One T_{3x17}(1,1,2) Orbit B (QNR, d=3, cols {0,3})",
        3, 3,
        {0, 3, 17, 20}, 0,
        {
            {0, 0, 0, 0, 0, 0, 0, 0},
            {238, 173, 175, 79, 233, 29, 53, 201},
            {46, 205, 182, 252, 23, 84, 65, 194},
            {0, 0, 0, 0, 0, 0, 0, 0},
            {103, 172, 66, 125, 14, 211, 59, 191},
            {205, 137, 224, 40, 211, 166, 222, 203},
            {106, 69, 187, 230, 35, 60, 145, 127},
            {229, 187, 131, 23, 89, 96, 207, 32},
            {109, 184, 106, 45, 174, 142, 129, 214},
            {112, 127, 32, 56, 1, 101, 172, 111},
            {53, 245, 41, 42, 37, 45, 60, 82},
            {33, 143, 27, 216, 20, 54, 55, 190},
            {18, 133, 231, 49, 172, 137, 91, 197},
            {45, 100, 230, 75, 41, 249, 221, 254},
            {185, 162, 65, 108, 97, 220, 254, 49},
            {128, 188, 149, 213, 121, 62, 40, 35},
            {251, 213, 153, 181, 200, 38, 126, 165}
        },
        {4, 3, 4, 4, 4, 4, 3, 3, 4, 3, 4, 3, 3, 3, 4, 4, 3},
        {
            {222, 46, 7, 24, 0, 0, 0, 0},
            {217, 49, 24, 0, 0, 0, 0, 0},
            {222, 41, 31, 7, 0, 0, 0, 0},
            {54, 217, 24, 7, 0, 0, 0, 0},
            {54, 7, 217, 24, 0, 0, 0, 0},
            {46, 198, 7, 24, 0, 0, 0, 0},
            {7, 49, 217, 0, 0, 0, 0, 0},
            {46, 193, 7, 0, 0, 0, 0, 0},
            {247, 49, 7, 24, 0, 0, 0, 0},
            {247, 41, 24, 0, 0, 0, 0, 0},
            {24, 198, 46, 7, 0, 0, 0, 0},
            {217, 54, 24, 0, 0, 0, 0, 0},
            {49, 198, 7, 0, 0, 0, 0, 0},
            {222, 7, 41, 0, 0, 0, 0, 0},
            {49, 217, 24, 7, 0, 0, 0, 0},
            {24, 46, 193, 7, 0, 0, 0, 0},
            {46, 24, 198, 0, 0, 0, 0, 0}
        },
        {
            {2, 44, 62, 86, 0, 0, 0, 0},
            {215, 156, 155, 0, 0, 0, 0, 0},
            {77, 105, 138, 220, 0, 0, 0, 0},
            {188, 40, 243, 86, 0, 0, 0, 0},
            {13, 111, 42, 86, 0, 0, 0, 0},
            {164, 47, 160, 86, 0, 0, 0, 0},
            {184, 224, 183, 0, 0, 0, 0, 0},
            {197, 228, 85, 0, 0, 0, 0, 0},
            {51, 247, 59, 86, 0, 0, 0, 0},
            {10, 216, 6, 0, 0, 0, 0, 0},
            {175, 218, 203, 66, 0, 0, 0, 0},
            {73, 22, 180, 0, 0, 0, 0, 0},
            {213, 21, 240, 0, 0, 0, 0, 0},
            {254, 200, 107, 0, 0, 0, 0, 0},
            {236, 58, 23, 86, 0, 0, 0, 0},
            {28, 230, 127, 41, 0, 0, 0, 0},
            {209, 167, 110, 0, 0, 0, 0, 0}
        },
        {1, 2, 8, 64},
        {1, 2, 8, 64},
        {71, 1, 135, 69},
        {42, 25, 64, 201},
        {1, 71, 68, 192},
        {42, 25, 64, 201}
    }
};

const uint8_t LTR_MRLRC_Z_TAGS[LTR_MRLRC_COLS] = { 0, 1, 10, 11, 68, 69, 78, 79, 146, 147, 152, 153 };
const uint8_t LTR_MRLRC_SITE_MULTS[LTR_MRLRC_SITES] = { 1, 2, 3 };

const ltr_mrlrc_witness_t LTR_MRLRC_WITNESSES[LTR_MRLRC_SITES] = {
    {
        0, {0, 1}, 0, 110, 80,
        {80, 40, 70},
        {
            {41, 0, 135, 174, 250, 211, 84, 125, 47, 6, 129, 168, 215, 152, 68, 11, 11, 68, 152, 215, 10, 69, 153, 214, 103, 10, 20, 121, 190, 211, 205, 160, 243, 158, 128, 237},
            {213, 0, 129, 84, 174, 123, 250, 47, 82, 135, 6, 211, 0, 1, 0, 1, 146, 147, 146, 147, 220, 221, 220, 221, 133, 200, 66, 15, 187, 246, 124, 49, 155, 214, 92, 17},
            {208, 0, 205, 29, 37, 245, 56, 232, 117, 165, 104, 184, 146, 153, 0, 11, 1, 10, 147, 152, 10, 1, 152, 147, 192, 130, 220, 158, 113, 51, 109, 47, 184, 250, 164, 230},
            {100, 0, 7, 99, 95, 59, 60, 88, 50, 86, 81, 53, 220, 10, 214, 0, 1, 215, 11, 221, 10, 220, 0, 214, 52, 140, 25, 161, 64, 248, 109, 213, 105, 209, 68, 252},
            {226, 0, 246, 20, 72, 170, 92, 190, 114, 144, 102, 132, 78, 69, 1, 10, 214, 221, 153, 146, 10, 1, 69, 78, 253, 90, 112, 215, 128, 39, 13, 170, 245, 82, 120, 223},
            {57, 0, 126, 71, 176, 137, 247, 206, 67, 122, 4, 61, 69, 78, 214, 221, 152, 147, 11, 0, 214, 221, 69, 78, 224, 14, 63, 209, 250, 20, 37, 203, 223, 49, 0, 238},
            {171, 0, 49, 154, 35, 136, 185, 18, 219, 112, 65, 234, 11, 146, 69, 220, 215, 78, 153, 0, 146, 11, 220, 69, 174, 210, 172, 208, 181, 201, 183, 203, 155, 231, 153, 229},
            {46, 0, 216, 246, 144, 190, 102, 72, 20, 58, 226, 204, 0, 147, 68, 215, 215, 68, 147, 0, 220, 79, 152, 11, 122, 130, 80, 168, 138, 114, 160, 88, 15, 247, 37, 221}
        }
    },
    {
        1, {12, 13}, 12, 110, 80,
        {70, 80, 40},
        {
            {7, 145, 0, 150, 136, 30, 143, 25, 183, 33, 176, 38, 75, 0, 70, 13, 86, 29, 91, 16, 250, 177, 247, 188, 78, 78, 69, 69, 214, 214, 221, 221, 11, 11, 0, 0},
            {251, 113, 155, 17, 159, 21, 255, 117, 69, 207, 37, 175, 197, 0, 174, 107, 119, 178, 28, 217, 167, 98, 204, 9, 214, 221, 79, 68, 221, 214, 68, 79, 11, 0, 146, 153},
            {180, 113, 8, 205, 219, 30, 103, 162, 68, 129, 248, 61, 138, 0, 61, 183, 51, 185, 132, 14, 166, 44, 17, 155, 0, 68, 69, 1, 0, 68, 69, 1, 147, 215, 214, 146},
            {116, 111, 156, 135, 47, 52, 199, 220, 212, 207, 60, 39, 131, 0, 248, 123, 157, 30, 230, 101, 186, 57, 193, 66, 0, 0, 10, 10, 214, 214, 220, 220, 78, 78, 68, 68},
            {99, 70, 159, 186, 68, 97, 184, 157, 192, 229, 60, 25, 46, 0, 4, 42, 213, 251, 255, 209, 195, 237, 233, 199, 69, 153, 214, 10, 1, 221, 146, 78, 146, 78, 1, 221},
            {149, 223, 153, 211, 84, 30, 88, 18, 243, 185, 255, 181, 151, 0, 145, 6, 196, 83, 194, 85, 240, 103, 246, 97, 214, 10, 214, 10, 0, 220, 0, 220, 69, 153, 69, 153},
            {252, 164, 9, 81, 202, 146, 63, 103, 243, 171, 6, 94, 202, 0, 62, 244, 184, 114, 76, 134, 24, 210, 236, 38, 79, 0, 79, 0, 1, 78, 1, 78, 214, 153, 214, 153},
            {192, 244, 144, 164, 46, 26, 126, 74, 30, 42, 78, 122, 167, 0, 178, 21, 208, 119, 197, 98, 174, 9, 187, 28, 11, 221, 214, 0, 11, 221, 214, 0, 79, 153, 146, 68}
        }
    },
    {
        2, {24, 25}, 24, 110, 80,
        {70, 40, 80},
        {
            {229, 76, 110, 199, 142, 39, 5, 172, 139, 34, 0, 169, 1, 78, 10, 69, 215, 152, 220, 147, 221, 146, 214, 153, 230, 0, 102, 128, 91, 189, 219, 61, 84, 178, 212, 50},
            {19, 148, 110, 233, 198, 65, 187, 60, 71, 192, 58, 189, 147, 79, 220, 0, 146, 78, 221, 1, 147, 79, 220, 0, 30, 0, 180, 170, 83, 77, 249, 231, 217, 199, 115, 109},
            {172, 199, 194, 169, 139, 224, 229, 142, 5, 110, 107, 0, 214, 0, 10, 220, 152, 78, 68, 146, 153, 79, 69, 147, 189, 0, 15, 178, 212, 105, 102, 219, 91, 230, 233, 84},
            {64, 189, 176, 77, 172, 81, 92, 161, 83, 174, 163, 94, 79, 0, 214, 153, 69, 10, 220, 147, 220, 147, 69, 10, 33, 0, 159, 190, 130, 163, 60, 29, 57, 24, 135, 166},
            {240, 97, 54, 167, 86, 199, 144, 1, 118, 231, 176, 33, 10, 79, 152, 221, 69, 0, 215, 146, 215, 146, 69, 0, 9, 0, 92, 85, 234, 227, 191, 182, 22, 31, 67, 74},
            {170, 216, 114, 0, 226, 144, 58, 72, 46, 92, 246, 132, 153, 214, 78, 1, 10, 69, 221, 146, 146, 221, 69, 10, 175, 0, 125, 210, 117, 218, 167, 8, 42, 133, 248, 87},
            {52, 148, 224, 64, 106, 202, 190, 30, 11, 171, 223, 127, 10, 152, 10, 152, 0, 146, 0, 146, 220, 78, 220, 78, 119, 0, 59, 76, 186, 205, 246, 129, 13, 122, 65, 54},
            {104, 16, 244, 140, 178, 202, 46, 86, 49, 73, 173, 213, 147, 214, 0, 69, 146, 215, 1, 68, 69, 0, 214, 147, 165, 0, 51, 150, 237, 72, 123, 222, 253, 88, 107, 206}
        }
    }
};

const ltr_rs2016_class_t LTR_RS2016_DISPATCH[LTR_RS2016_CLASSES] = {
    { 0, 84, "sa3", { {110, 113, 1}, {66, 78, 2}, {48, 79, 4}, {67, 75, 8}, {83, 93, 16}, {168, 51, 32}, {205, 93, 64}, {183, 146, 128} } },
    { 4, 85, "sa3", { {179, 118, 1}, {82, 76, 2}, {172, 144, 4}, {18, 122, 8}, {144, 124, 16}, {27, 99, 32}, {11, 43, 64}, {248, 152, 128} } },
    { 8, 83, "S_Y exhaustive", { {1, 27, 34}, {2, 34, 86}, {4, 13, 38}, {8, 20, 106}, {16, 130, 133}, {32, 58, 80}, {64, 82, 5}, {128, 190, 21} } },
    { 12, 85, "sa3", { {196, 250, 1}, {53, 17, 2}, {101, 79, 4}, {10, 44, 8}, {180, 189, 16}, {114, 29, 32}, {136, 161, 64}, {7, 217, 128} } },
    { 16, 88, "sa3", { {225, 70, 1}, {247, 129, 2}, {27, 8, 4}, {236, 164, 8}, {247, 24, 16}, {181, 115, 32}, {46, 110, 64}, {107, 26, 128} } }
};

void ltr_init(void) {
    if (g_ltr_inited) return;
    for (int a = 0; a < 256; a++) {
        for (int b = 0; b < 256; b++) {
            uint8_t res = 0, aa = (uint8_t)a, bb = (uint8_t)b;
            for (int i = 0; i < 8; i++) {
                if (bb & 1u) res ^= aa;
                uint8_t hi = (uint8_t)(aa & 0x80u);
                aa = (uint8_t)(aa << 1);
                if (hi) aa ^= 0x1du;
                bb >>= 1;
            }
            g_ltr_mul[a][b] = res;
        }
    }
    g_ltr_inv[0] = 0;
    for (int a = 1; a < 256; a++) {
        for (int b = 1; b < 256; b++) {
            if (g_ltr_mul[a][b] == 1u) {
                g_ltr_inv[a] = (uint8_t)b;
                break;
            }
        }
    }
    for (int a = 0; a < 256; a++) {
        uint8_t s = 0, cur = (uint8_t)a;
        for (int i = 0; i < 8; i++) {
            s ^= cur;
            cur = g_ltr_mul[cur][cur];
        }
        g_ltr_tr[a] = s;
    }
    g_ltr_inited = 1;
}

const char *ltr_backend_name(int force_portable) {
#if LTR_BACKEND_GFNI
    return force_portable ? "Portable Scalar C11 (runtime)" : "AVX-512 GFNI (VGF2P8AFFINEQB Split-Slice)";
#elif LTR_BACKEND_NEON
    return force_portable ? "Portable Scalar C11 (runtime)" : "ARM64 NEON (vqtbl1q_u8 Split-Slice)";
#else
    (void)force_portable;
    return "Portable Scalar C11";
#endif
}

uint8_t ltr_gf_mul(uint8_t a, uint8_t b) { return g_ltr_mul[a][b]; }
uint8_t ltr_gf_inv(uint8_t a)            { return g_ltr_inv[a]; }
uint8_t ltr_gf_trace(uint8_t a)          { return g_ltr_tr[a]; }

static uint8_t ltr_beta_dot_mask(uint8_t beta) {
    uint8_t m = 0;
    for (int k = 0; k < 8; k++) {
        if (g_ltr_tr[g_ltr_mul[beta][1u << k]]) m |= (uint8_t)(1u << k);
    }
    return m;
}

static uint64_t ltr_make_gfni_ext_mat(int count, const uint8_t *betas, int out_shift) {
    uint64_t mat = 0;
    for (int s = 0; s < count; s++) {
        uint8_t m = ltr_beta_dot_mask(betas[s]);
        int out_bit = out_shift + s;
        mat |= ((uint64_t)m) << (8 * (7 - out_bit));
    }
    return mat;
}

static uint64_t ltr_make_gfni_rec_mat(int count, const uint8_t *W, int in_shift) {
    uint64_t mat = 0;
    for (int k = 0; k < 8; k++) {
        uint8_t rm = 0;
        for (int s = 0; s < count; s++) {
            if ((W[s] >> k) & 1u) rm |= (uint8_t)(1u << (in_shift + s));
        }
        mat |= ((uint64_t)rm) << (8 * (7 - k));
    }
    return mat;
}

void ltr_build_helper_table(ltr_helper_table_t *ht, int b,
                            const uint8_t betas[8], const uint8_t W[8]) {
    ltr_init();
    memset(ht, 0, sizeof(*ht));
    ht->b = b;
    if (b == 0) return;

    if (b == 8) {
        ht->gfni_ext8 = ltr_make_gfni_ext_mat(8, betas, 0);
        ht->gfni_rec8 = ltr_make_gfni_rec_mat(8, W, 0);
        for (int x = 0; x < 256; x++) {
            uint8_t y = 0;
            for (int s = 0; s < 8; s++) {
                if (g_ltr_tr[g_ltr_mul[betas[s]][x]]) y |= (uint8_t)(1u << s);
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
            ht->gfni_ext4[slot] = ltr_make_gfni_ext_mat(4, b4, 4 * slot);
            ht->gfni_rec4[slot] = ltr_make_gfni_rec_mat(4, w4, 4 * slot);
        }
        for (int x = 0; x < 256; x++) {
            uint8_t y = 0;
            for (int s = 0; s < 4; s++) {
                if (g_ltr_tr[g_ltr_mul[b4[s]][x]]) y |= (uint8_t)(1u << s);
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
            ht->gfni_ext2[slot] = ltr_make_gfni_ext_mat(2, b2, 2 * slot);
            ht->gfni_rec2[slot] = ltr_make_gfni_rec_mat(2, w2, 2 * slot);
        }
        for (int x = 0; x < 256; x++) {
            uint8_t y = 0;
            for (int s = 0; s < 2; s++) {
                if (g_ltr_tr[g_ltr_mul[b2[s]][x]]) y |= (uint8_t)(1u << s);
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
            ht->gfni_ext1[slot] = ltr_make_gfni_ext_mat(1, b1, slot);
            ht->gfni_rec1[slot] = ltr_make_gfni_rec_mat(1, w1, slot);
        }
        for (int x = 0; x < 256; x++) {
            ht->ext1_lut[x] = g_ltr_tr[g_ltr_mul[b1[0]][x]];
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

/* Compile 8 dual rows into per-helper basis betas & dual reconstruction weights */
int ltr_compile_from_dual(ltr_repair_plan_t *plan, int n_shards, int target,
                          const uint8_t dual_rows[8][64]) {
    ltr_init();
    if (n_shards <= 0 || n_shards > 64 || target < 0 || target >= n_shards) return -1;
    memset(plan, 0, sizeof(*plan));
    plan->n_shards = n_shards;
    plan->target = target;

    /* 1. Invert target trace map: T[t][k] = Tr(dual_rows[t][target] * (1<<k)) */
    uint8_t mat[8];
    uint8_t inv[8];
    for (int t = 0; t < 8; t++) {
        uint8_t row = 0;
        for (int k = 0; k < 8; k++) {
            if (g_ltr_tr[g_ltr_mul[dual_rows[t][target]][1u << k]]) row |= (uint8_t)(1u << k);
        }
        mat[t] = row;
        inv[t] = (uint8_t)(1u << t);
    }
    for (int col = 0; col < 8; col++) {
        int piv = -1;
        for (int r = col; r < 8; r++) {
            if ((mat[r] >> col) & 1u) { piv = r; break; }
        }
        if (piv < 0) return -2; /* target trace map not full rank 8 */
        uint8_t tm = mat[col]; mat[col] = mat[piv]; mat[piv] = tm;
        uint8_t ti = inv[col]; inv[col] = inv[piv]; inv[piv] = ti;
        for (int r = 0; r < 8; r++) {
            if (r != col && ((mat[r] >> col) & 1u)) {
                mat[r] ^= mat[col];
                inv[r] ^= inv[col];
            }
        }
    }
    /* Now inv[k] has bit t set iff trace bit t contributes to output bit k.
       Therefore dual reconstruction vector u_t (byte whose bit k is (inv[k]>>t)&1): */
    uint8_t dual_u[8];
    for (int t = 0; t < 8; t++) {
        uint8_t u = 0;
        for (int k = 0; k < 8; k++) {
            if ((inv[k] >> t) & 1u) u |= (uint8_t)(1u << k);
        }
        dual_u[t] = u;
    }

    /* 2. For each helper j != target, find F_2 basis of {dual_rows[0..7][j]} and weights */
    int total_bits = 0;
    for (int j = 0; j < n_shards; j++) {
        if (j == target) {
            plan->b_bits[j] = 0;
            uint8_t z[8] = {0};
            ltr_build_helper_table(&plan->helpers[j], 0, z, z);
            continue;
        }
        uint8_t bv[8] = {0}, bm[8] = {0}, orig_b[8] = {0};
        int rk = 0;
        for (int t = 0; t < 8; t++) {
            uint8_t x = dual_rows[t][j];
            uint8_t orig = x;
            for (int p = 0; p < rk; p++) {
                if ((x ^ bv[p]) < x) x ^= bv[p];
            }
            if (x != 0) {
                orig_b[rk] = orig;
                /* Rebuild echelon basis with mask tracking */
                uint8_t xx = orig, mm = (uint8_t)(1u << rk);
                for (int p = 0; p < rk; p++) {
                    if ((xx ^ bv[p]) < xx) { xx ^= bv[p]; mm ^= bm[p]; }
                }
                int pos = rk;
                while (pos > 0 && bv[pos - 1] < xx) {
                    bv[pos] = bv[pos - 1];
                    bm[pos] = bm[pos - 1];
                    pos--;
                }
                bv[pos] = xx;
                bm[pos] = mm;
                rk++;
            }
        }
        uint8_t weights[8] = {0};
        for (int t = 0; t < 8; t++) {
            uint8_t x = dual_rows[t][j], mask = 0;
            for (int p = 0; p < rk; p++) {
                if ((x ^ bv[p]) < x) { x ^= bv[p]; mask ^= bm[p]; }
            }
            if (x != 0) return -3;
            for (int s = 0; s < rk; s++) {
                if ((mask >> s) & 1u) weights[s] ^= dual_u[t];
            }
        }
        plan->b_bits[j] = (uint8_t)rk;
        total_bits += rk;
        ltr_build_helper_table(&plan->helpers[j], rk, orig_b, weights);
    }
    plan->total_bits = total_bits;
    return 0;
}

/* ============================================================================
 * Portable Scalar Kernels
 * ============================================================================ */

static void ltr_extract_scalar(const ltr_helper_table_t *ht, const uint8_t *in,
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

static void ltr_reconstruct_scalar(const ltr_helper_table_t *hts, const uint8_t * const *wires,
                                   int n, uint8_t *out, size_t blk_start, size_t blk_end) {
    memset(out + blk_start * 512u, 0, (blk_end - blk_start) * 512u);
    for (int j = 0; j < n; j++) {
        const ltr_helper_table_t *ht = &hts[j];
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

static void ltr_xor_scalar(uint8_t *dst, const uint8_t *src, size_t nbytes) {
    for (size_t i = 0; i < nbytes; i++) dst[i] ^= src[i];
}

static void ltr_xor2_scalar(uint8_t *dst, const uint8_t *a, const uint8_t *b, size_t nbytes) {
    for (size_t i = 0; i < nbytes; i++) dst[i] = (uint8_t)(a[i] ^ b[i]);
}

/* ============================================================================
 * Native SIMD Kernels (AVX-512 GFNI or ARM64 NEON)
 * ============================================================================ */

#if LTR_BACKEND_GFNI
static void ltr_extract_native(const ltr_helper_table_t *ht, const uint8_t *in,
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

static void ltr_reconstruct_native(const ltr_helper_table_t *hts, const uint8_t * const *wires,
                                   int n, uint8_t *out, size_t blk_start, size_t blk_end) {
    const size_t TILE_BLKS = (n <= 4) ? 64u : 1024u;
    for (size_t tb = blk_start; tb < blk_end; tb += TILE_BLKS) {
        size_t te = tb + TILE_BLKS;
        if (te > blk_end) te = blk_end;
        memset(out + tb * 512u, 0, (te - tb) * 512u);
        for (int j = 0; j < n; j++) {
            const ltr_helper_table_t *ht = &hts[j];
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

static void ltr_xor_native(uint8_t *dst, const uint8_t *src, size_t nbytes) {
    size_t i = 0;
    for (; i + 64 <= nbytes; i += 64) {
        __m512i a = _mm512_loadu_si512((const void *)(dst + i));
        __m512i b = _mm512_loadu_si512((const void *)(src + i));
        _mm512_storeu_si512((void *)(dst + i), _mm512_xor_si512(a, b));
    }
    for (; i < nbytes; i++) dst[i] ^= src[i];
}

static void ltr_xor2_native(uint8_t *dst, const uint8_t *a_in, const uint8_t *b_in, size_t nbytes) {
    size_t i = 0;
    for (; i + 64 <= nbytes; i += 64) {
        __m512i a = _mm512_loadu_si512((const void *)(a_in + i));
        __m512i b = _mm512_loadu_si512((const void *)(b_in + i));
        _mm512_storeu_si512((void *)(dst + i), _mm512_xor_si512(a, b));
    }
    for (; i < nbytes; i++) dst[i] = (uint8_t)(a_in[i] ^ b_in[i]);
}

#elif LTR_BACKEND_NEON
static inline uint8x16_t ltr_neon_map(uint8x16_t lo_t, uint8x16_t hi_t,
                                      uint8x16_t x_lo, uint8x16_t x_hi) {
    return veorq_u8(vqtbl1q_u8(lo_t, x_lo), vqtbl1q_u8(hi_t, x_hi));
}

static void ltr_extract_native(const ltr_helper_table_t *ht, const uint8_t *in,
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
                vst1q_u8(w + off, ltr_neon_map(lo_t, hi_t, vandq_u8(x, m0f), vshrq_n_u8(x, 4)));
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
                        ltr_neon_map(e4_lo0, e4_hi0, xlo[2 * k], xhi[2 * k]),
                        ltr_neon_map(e4_lo1, e4_hi1, xlo[2 * k + 1], xhi[2 * k + 1]));
                    vst1q_u8(w + (size_t)k * 64u, p);
                }
                w += 256;
            }
            if (b & 2) {
                for (int k = 0; k < 2; k++) {
                    uint8x16_t p0 = vorrq_u8(
                        ltr_neon_map(e2_lo[0], e2_hi[0], xlo[4 * k],     xhi[4 * k]),
                        ltr_neon_map(e2_lo[1], e2_hi[1], xlo[4 * k + 1], xhi[4 * k + 1]));
                    uint8x16_t p1 = vorrq_u8(
                        ltr_neon_map(e2_lo[2], e2_hi[2], xlo[4 * k + 2], xhi[4 * k + 2]),
                        ltr_neon_map(e2_lo[3], e2_hi[3], xlo[4 * k + 3], xhi[4 * k + 3]));
                    vst1q_u8(w + (size_t)k * 64u, vorrq_u8(p0, p1));
                }
                w += 128;
            }
            if (b & 1) {
                uint8x16_t r0 = vorrq_u8(ltr_neon_map(e1_lo[0], e1_hi[0], xlo[0], xhi[0]),
                                         ltr_neon_map(e1_lo[1], e1_hi[1], xlo[1], xhi[1]));
                uint8x16_t r1 = vorrq_u8(ltr_neon_map(e1_lo[2], e1_hi[2], xlo[2], xhi[2]),
                                         ltr_neon_map(e1_lo[3], e1_hi[3], xlo[3], xhi[3]));
                uint8x16_t r2 = vorrq_u8(ltr_neon_map(e1_lo[4], e1_hi[4], xlo[4], xhi[4]),
                                         ltr_neon_map(e1_lo[5], e1_hi[5], xlo[5], xhi[5]));
                uint8x16_t r3 = vorrq_u8(ltr_neon_map(e1_lo[6], e1_hi[6], xlo[6], xhi[6]),
                                         ltr_neon_map(e1_lo[7], e1_hi[7], xlo[7], xhi[7]));
                vst1q_u8(w, vorrq_u8(vorrq_u8(r0, r1), vorrq_u8(r2, r3)));
            }
        }
    }
}

static void ltr_reconstruct_native(const ltr_helper_table_t *hts, const uint8_t * const *wires,
                                   int n, uint8_t *out, size_t blk_start, size_t blk_end) {
    const uint8x16_t m0f = vdupq_n_u8(0x0fu);
    const size_t TILE_BLKS = (n <= 4) ? 64u : 1024u;
    for (size_t tb = blk_start; tb < blk_end; tb += TILE_BLKS) {
        size_t te = tb + TILE_BLKS;
        if (te > blk_end) te = blk_end;
        memset(out + tb * 512u, 0, (te - tb) * 512u);
        for (int j = 0; j < n; j++) {
            const ltr_helper_table_t *ht = &hts[j];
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
                        uint8x16_t v = ltr_neon_map(lo_t, hi_t, vandq_u8(x, m0f), vshrq_n_u8(x, 4));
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

static void ltr_xor_native(uint8_t *dst, const uint8_t *src, size_t nbytes) {
    size_t i = 0;
    for (; i + 64 <= nbytes; i += 64) {
        vst1q_u8(dst + i + 0,  veorq_u8(vld1q_u8(dst + i + 0),  vld1q_u8(src + i + 0)));
        vst1q_u8(dst + i + 16, veorq_u8(vld1q_u8(dst + i + 16), vld1q_u8(src + i + 16)));
        vst1q_u8(dst + i + 32, veorq_u8(vld1q_u8(dst + i + 32), vld1q_u8(src + i + 32)));
        vst1q_u8(dst + i + 48, veorq_u8(vld1q_u8(dst + i + 48), vld1q_u8(src + i + 48)));
    }
    for (; i < nbytes; i++) dst[i] ^= src[i];
}

static void ltr_xor2_native(uint8_t *dst, const uint8_t *a_in, const uint8_t *b_in, size_t nbytes) {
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

void ltr_extract_blocks(int force_portable, const ltr_helper_table_t *ht,
                        const uint8_t *shard_in, uint8_t *wire_out,
                        size_t blk_start, size_t blk_end) {
#if LTR_BACKEND_GFNI || LTR_BACKEND_NEON
    if (!force_portable) {
        ltr_extract_native(ht, shard_in, wire_out, blk_start, blk_end);
        return;
    }
#else
    (void)force_portable;
#endif
    ltr_extract_scalar(ht, shard_in, wire_out, blk_start, blk_end);
}

void ltr_reconstruct_blocks(int force_portable, const ltr_helper_table_t *hts,
                            const uint8_t * const *wires_in, int n_inputs,
                            uint8_t *shard_out, size_t blk_start, size_t blk_end) {
#if LTR_BACKEND_GFNI || LTR_BACKEND_NEON
    if (!force_portable) {
        ltr_reconstruct_native(hts, wires_in, n_inputs, shard_out, blk_start, blk_end);
        return;
    }
#else
    (void)force_portable;
#endif
    ltr_reconstruct_scalar(hts, wires_in, n_inputs, shard_out, blk_start, blk_end);
}

void ltr_xor_buf(int force_portable, uint8_t *dst, const uint8_t *src, size_t nbytes) {
#if LTR_BACKEND_GFNI || LTR_BACKEND_NEON
    if (!force_portable) {
        ltr_xor_native(dst, src, nbytes);
        return;
    }
#else
    (void)force_portable;
#endif
    ltr_xor_scalar(dst, src, nbytes);
}

void ltr_xor2_buf(int force_portable, uint8_t *dst, const uint8_t *a,
                  const uint8_t *b, size_t nbytes) {
#if LTR_BACKEND_GFNI || LTR_BACKEND_NEON
    if (!force_portable) {
        ltr_xor2_native(dst, a, b, nbytes);
        return;
    }
#else
    (void)force_portable;
#endif
    ltr_xor2_scalar(dst, a, b, nbytes);
}

/* ============================================================================
 * Apples-to-Apples Full-Symbol GF(256) SIMD Decode Baseline (ISA-L Style)
 * ============================================================================ */

void ltr_build_fullsym_mul(ltr_fullsym_mul_t *m, uint8_t coeff) {
    ltr_init();
    memset(m, 0, sizeof(*m));
    m->coeff = coeff;
    uint8_t basis_img[8];
    for (int k = 0; k < 8; k++) basis_img[k] = g_ltr_mul[coeff][1u << k];
    m->gfni_mat = ltr_make_gfni_rec_mat(8, basis_img, 0);
    for (int x = 0; x < 256; x++) m->mul_lut[x] = g_ltr_mul[coeff][x];
    for (int v = 0; v < 16; v++) {
        m->neon_lo[v] = g_ltr_mul[coeff][v];
        m->neon_hi[v] = g_ltr_mul[coeff][v << 4];
    }
}

void ltr_fullsym_reconstruct_blocks(int force_portable, const ltr_fullsym_mul_t *muls,
                                    const uint8_t * const *shards_in, int n_inputs,
                                    uint8_t *shard_out, size_t blk_start, size_t blk_end) {
    const size_t TILE_BLKS = 1024u;
    for (size_t tb = blk_start; tb < blk_end; tb += TILE_BLKS) {
        size_t te = tb + TILE_BLKS;
        if (te > blk_end) te = blk_end;
        size_t byte_off = tb * 512u;
        size_t byte_len = (te - tb) * 512u;
        memset(shard_out + byte_off, 0, byte_len);

        for (int j = 0; j < n_inputs; j++) {
            uint8_t c = muls[j].coeff;
            if (c == 0) continue;
            const uint8_t *src = shards_in[j] + byte_off;
            uint8_t *dst = shard_out + byte_off;
            if (c == 1u) {
                ltr_xor_buf(force_portable, dst, src, byte_len);
                continue;
            }
#if LTR_BACKEND_GFNI
            if (!force_portable) {
                /* Note: VGF2P8AFFINEQB matches ISA-L GF(256) [0x11d] multiply in 1 instruction */
                const __m512i mat = _mm512_set1_epi64((long long)muls[j].gfni_mat);
                for (size_t i = 0; i < byte_len; i += 64) {
                    __m512i a = _mm512_loadu_si512((const void *)(dst + i));
                    __m512i x = _mm512_loadu_si512((const void *)(src + i));
                    _mm512_storeu_si512((void *)(dst + i),
                        _mm512_xor_si512(a, _mm512_gf2p8affine_epi64_epi8(x, mat, 0)));
                }
                continue;
            }
#elif LTR_BACKEND_NEON
            if (!force_portable) {
                /* Exact ISA-L NEON split-nibble vqtbl1q_u8 GF(256) multiply-XOR kernel */
                const uint8x16_t m0f = vdupq_n_u8(0x0fu);
                const uint8x16_t lo_t = vld1q_u8(muls[j].neon_lo);
                const uint8x16_t hi_t = vld1q_u8(muls[j].neon_hi);
                for (size_t i = 0; i < byte_len; i += 64) {
                    uint8x16_t x0 = vld1q_u8(src + i + 0);
                    uint8x16_t x1 = vld1q_u8(src + i + 16);
                    uint8x16_t x2 = vld1q_u8(src + i + 32);
                    uint8x16_t x3 = vld1q_u8(src + i + 48);
                    uint8x16_t p0 = ltr_neon_map(lo_t, hi_t, vandq_u8(x0, m0f), vshrq_n_u8(x0, 4));
                    uint8x16_t p1 = ltr_neon_map(lo_t, hi_t, vandq_u8(x1, m0f), vshrq_n_u8(x1, 4));
                    uint8x16_t p2 = ltr_neon_map(lo_t, hi_t, vandq_u8(x2, m0f), vshrq_n_u8(x2, 4));
                    uint8x16_t p3 = ltr_neon_map(lo_t, hi_t, vandq_u8(x3, m0f), vshrq_n_u8(x3, 4));
                    vst1q_u8(dst + i + 0,  veorq_u8(vld1q_u8(dst + i + 0),  p0));
                    vst1q_u8(dst + i + 16, veorq_u8(vld1q_u8(dst + i + 16), p1));
                    vst1q_u8(dst + i + 32, veorq_u8(vld1q_u8(dst + i + 32), p2));
                    vst1q_u8(dst + i + 48, veorq_u8(vld1q_u8(dst + i + 48), p3));
                }
                continue;
            }
#endif
            const uint8_t *lut = muls[j].mul_lut;
            for (size_t i = 0; i < byte_len; i++) dst[i] ^= lut[src[i]];
        }
    }
}

/* ============================================================================
 * Code 1: Norm-One T_{3x17}(1,1,2) High-Level API
 * ============================================================================ */

void ltr_normone_init_plan(ltr_normone_plan_t *plan, int orbit_idx) {
    ltr_init();
    if (orbit_idx < 0 || orbit_idx >= LTR_NORMONE_NUM_ORBITS) orbit_idx = 0;
    const ltr_normone_scheme_t *sc = &LTR_NORMONE_SCHEMES[orbit_idx];
    memset(plan, 0, sizeof(*plan));
    plan->orbit_idx = orbit_idx;
    plan->col_d = sc->col_d;

    uint8_t id_betas[8] = { 1, 2, 4, 8, 16, 32, 64, 128 };
    for (int j = 0; j < LTR_NORMONE_COLS; j++) {
        if (j == 0 || j == sc->col_d) {
            ltr_build_helper_table(&plan->p1_tables[j], 0, id_betas, sc->local_basis_img[j]);
        } else {
            ltr_build_helper_table(&plan->p1_tables[j], 8, id_betas, sc->local_basis_img[j]);
        }
        ltr_build_helper_table(&plan->p1_tables[17 + j], sc->s2_b_bits[j],
                               sc->s2_betas[j], sc->s2_weights[j]);
    }
    uint8_t b_p2_a[8] = {0}, w_p2_a[8] = {0}, w_p1_a[8] = {0};
    uint8_t b_p2_b[8] = {0}, w_p2_b[8] = {0}, w_p1_b[8] = {0};
    for (int s = 0; s < 4; s++) {
        b_p2_a[s] = sc->p2_a_betas[s]; w_p2_a[s] = sc->dual_a_p2[s]; w_p1_a[s] = sc->dual_a_p1[s];
        b_p2_b[s] = sc->p2_b_betas[s]; w_p2_b[s] = sc->dual_b_p2[s]; w_p1_b[s] = sc->dual_b_p1[s];
    }
    ltr_build_helper_table(&plan->p2_a_ext, 4, b_p2_a, w_p2_a);
    ltr_build_helper_table(&plan->p2_b_ext, 4, b_p2_b, w_p2_b);
    ltr_build_helper_table(&plan->rec_s2a[0], 4, sc->s2_betas[0], w_p1_a);
    ltr_build_helper_table(&plan->rec_s2a[1], 4, b_p2_a, w_p2_a);
    ltr_build_helper_table(&plan->rec_s2b[0], 4, sc->s2_betas[sc->col_d], w_p1_b);
    ltr_build_helper_table(&plan->rec_s2b[1], 4, b_p2_b, w_p2_b);
}

void ltr_normone_helper_extract(int force_portable, const ltr_normone_plan_t *plan,
                                const uint8_t * const s2_shards[LTR_NORMONE_COLS],
                                uint8_t *wan_p1[LTR_NORMONE_COLS],
                                uint8_t *wan_p2_a, uint8_t *wan_p2_b,
                                size_t blk_start, size_t blk_end) {
    for (int j = 0; j < LTR_NORMONE_COLS; j++) {
        ltr_extract_blocks(force_portable, &plan->p1_tables[17 + j],
                           s2_shards[j], wan_p1[j], blk_start, blk_end);
    }
    ltr_extract_blocks(force_portable, &plan->p2_a_ext,
                       s2_shards[0], wan_p2_a, blk_start, blk_end);
    ltr_extract_blocks(force_portable, &plan->p2_b_ext,
                       s2_shards[plan->col_d], wan_p2_b, blk_start, blk_end);
}

void ltr_normone_decode_p1(int force_portable, const ltr_normone_plan_t *plan,
                           const uint8_t * const local_s0[LTR_NORMONE_COLS],
                           const uint8_t * const wan_p1[LTR_NORMONE_COLS],
                           uint8_t *rec_00, size_t blk_start, size_t blk_end) {
    const uint8_t *inputs[34];
    for (int j = 0; j < LTR_NORMONE_COLS; j++) {
        inputs[j] = local_s0[j];
        inputs[17 + j] = wan_p1[j];
    }
    ltr_reconstruct_blocks(force_portable, plan->p1_tables, inputs, 34,
                           rec_00, blk_start, blk_end);
}

void ltr_normone_decode_4cycle(int force_portable, const ltr_normone_plan_t *plan,
                               const uint8_t * const local_s0[LTR_NORMONE_COLS],
                               const uint8_t * const wan_p1[LTR_NORMONE_COLS],
                               const uint8_t *wan_p2_a, const uint8_t *wan_p2_b,
                               uint8_t *rec_00, uint8_t *rec_0d,
                               uint8_t *rec_10, uint8_t *rec_1d,
                               uint8_t *rec_20, uint8_t *rec_2d,
                               size_t blk_start, size_t blk_end) {
    size_t byte_off = blk_start * 512u;
    size_t byte_len = (blk_end - blk_start) * 512u;

    ltr_normone_decode_p1(force_portable, plan, local_s0, wan_p1, rec_00, blk_start, blk_end);

    const uint8_t *pair_a[2] = { wan_p1[0], wan_p2_a };
    const uint8_t *pair_b[2] = { wan_p1[plan->col_d], wan_p2_b };
    ltr_reconstruct_blocks(force_portable, plan->rec_s2a, pair_a, 2, rec_20, blk_start, blk_end);
    ltr_reconstruct_blocks(force_portable, plan->rec_s2b, pair_b, 2, rec_2d, blk_start, blk_end);

    memcpy(rec_0d + byte_off, rec_00 + byte_off, byte_len);
    for (int j = 0; j < LTR_NORMONE_COLS; j++) {
        if (j == 0 || j == plan->col_d) continue;
        ltr_xor_buf(force_portable, rec_0d + byte_off, local_s0[j] + byte_off, byte_len);
    }
    ltr_xor2_buf(force_portable, rec_10 + byte_off, rec_00 + byte_off, rec_20 + byte_off, byte_len);
    ltr_xor2_buf(force_portable, rec_1d + byte_off, rec_0d + byte_off, rec_2d + byte_off, byte_len);
}

/* ============================================================================
 * Code 2: MR-LRC T_{3x12}(0,1,2) Uniform 110/110/110 API
 * ============================================================================ */

void ltr_mrlrc_build_H(uint8_t H[LTR_MRLRC_R][LTR_MRLRC_N]) {
    ltr_init();
    memset(H, 0, LTR_MRLRC_R * LTR_MRLRC_N);
    for (int i = 0; i < LTR_MRLRC_SITES; i++) {
        for (int j = 0; j < LTR_MRLRC_COLS; j++) {
            uint8_t z = LTR_MRLRC_Z_TAGS[j];
            H[i][12 * i + j] = 1u;
            H[3][12 * i + j] = z;
            H[4][12 * i + j] = g_ltr_mul[LTR_MRLRC_SITE_MULTS[i]][g_ltr_mul[z][z]];
        }
    }
}

int ltr_mrlrc_init_plan(ltr_repair_plan_t *plan, int failed_site) {
    ltr_init();
    if (failed_site < 0 || failed_site >= LTR_MRLRC_SITES) return -1;
    const ltr_mrlrc_witness_t *w = &LTR_MRLRC_WITNESSES[failed_site];
    uint8_t dual64[8][64];
    memset(dual64, 0, sizeof(dual64));
    for (int t = 0; t < 8; t++) {
        memcpy(dual64[t], w->dual[t], LTR_MRLRC_N);
    }
    return ltr_compile_from_dual(plan, LTR_MRLRC_N, w->target, dual64);
}

/* ============================================================================
 * Code 3: Intel ISA-L Cauchy RS(20,16) 85.00b Avg Dispatch API
 * ============================================================================ */

void ltr_rs2016_build_H(uint8_t H[LTR_RS2016_R][LTR_RS2016_N]) {
    ltr_init();
    memset(H, 0, LTR_RS2016_R * LTR_RS2016_N);
    for (int i = 0; i < LTR_RS2016_R; i++) {
        for (int j = 0; j < LTR_RS2016_K; j++) {
            H[i][j] = g_ltr_inv[(LTR_RS2016_K + i) ^ j];
        }
        H[i][LTR_RS2016_K + i] = 1u;
    }
}

int ltr_rs2016_node_bw(int target_node) {
    if (target_node < 0 || target_node >= LTR_RS2016_N) return -1;
    return LTR_RS2016_DISPATCH[target_node / 4].bw_bits;
}

int ltr_rs2016_init_plan(ltr_repair_plan_t *plan, int target_node) {
    ltr_init();
    if (target_node < 0 || target_node >= LTR_RS2016_N) return -1;
    const ltr_rs2016_class_t *cls = &LTR_RS2016_DISPATCH[target_node / 4];

    /* Exact GRS column multipliers v_j for Intel ISA-L Cauchy on {0..19} */
    uint8_t v[LTR_RS2016_N];
    for (int j = 0; j < LTR_RS2016_K; j++) {
        uint8_t p = 1u;
        for (int i = 0; i < LTR_RS2016_R; i++) p = g_ltr_mul[p][j ^ (LTR_RS2016_K + i)];
        v[j] = g_ltr_inv[p];
    }
    for (int i = 0; i < LTR_RS2016_R; i++) {
        uint8_t p = 1u;
        for (int i2 = 0; i2 < LTR_RS2016_R; i2++) {
            if (i2 != i) p = g_ltr_mul[p][(LTR_RS2016_K + i) ^ (LTR_RS2016_K + i2)];
        }
        v[LTR_RS2016_K + i] = g_ltr_inv[p];
    }

    uint8_t dual64[8][64];
    memset(dual64, 0, sizeof(dual64));
    for (int t = 0; t < 8; t++) {
        uint8_t a_t = cls->abc[t][0];
        uint8_t b_t = cls->abc[t][1];
        uint8_t c_t = cls->abc[t][2];
        for (int j = 0; j < LTR_RS2016_N; j++) {
            uint8_t y = (uint8_t)(j ^ target_node);
            uint8_t y2 = g_ltr_mul[y][y];
            uint8_t y3 = g_ltr_mul[y2][y];
            uint8_t pval = (uint8_t)(g_ltr_mul[a_t][y3] ^ g_ltr_mul[b_t][y] ^ c_t);
            dual64[t][j] = g_ltr_mul[v[j]][pval];
        }
    }
    return ltr_compile_from_dual(plan, LTR_RS2016_N, target_node, dual64);
}

#endif /* LIBTRACE_REPAIR_IMPLEMENTATION */

#ifdef __cplusplus
}
#endif

#endif /* LIBTRACE_REPAIR_H */
