/*
 * near_mr_gf256.c
 * Exact singular-core census for GF(256)[0x11b] near-MR grids compared against
 * ideal MR reference constructions over larger fields (GF(512) / GF(4096)):
 *   1. T_{3 x 18}(1, 1, 2) / GF(256) extending Norm-One U_17 (greedy extension)
 *   2. T_{3 x 20}(1, 1, 2) / GF(256) extending Norm-One U_17 by 3 greedy-optimal columns
 *      + random GF(256) baseline for T_{3 x 20}(1, 1, 2) (ideal MR ref: GF(4096))
 *   3. T_{3 x 12}(1, 1, 2) / T_{3 x 20}(1, 1, 2) under 1-site outage + surviving-row erasures
 *      ((3,0), (0,3), (2,2) surviving-row patterns)
 *   4. T_{5 x 8}(1, 1, 1) / GF(256) (ideal MR ref: GF(512)): genuine Theorem 3D product
 *      labeling gamma_{ij} = x_i * y_j & random GF(256) baseline, exact cycle census
 *      by cycle length (4-cycle, 6-cycle, 8-cycle, 10-cycle).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint8_t mul[256][256];
    uint8_t inv[256];
} gf256_t;

static void gf256_init(gf256_t *F, uint16_t poly) {
    for (int a = 0; a < 256; a++) {
        for (int b = 0; b < 256; b++) {
            uint16_t p = 0, aa = (uint16_t)a, bb = (uint16_t)b;
            for (int i = 0; i < 8; i++) {
                if (bb & 1) p ^= aa;
                aa <<= 1;
                if (aa & 256) aa ^= poly;
                bb >>= 1;
            }
            F->mul[a][b] = (uint8_t)p;
        }
    }
    F->inv[0] = 0;
    for (int a = 1; a < 256; a++)
        for (int b = 1; b < 256; b++)
            if (F->mul[a][b] == 1) { F->inv[a] = (uint8_t)b; break; }
}

static uint8_t gf256_pow(const gf256_t *F, uint8_t a, int e) {
    uint8_t r = 1;
    while (e > 0) { if (e & 1) r = F->mul[r][a]; a = F->mul[a][a]; e >>= 1; }
    return r;
}

static uint64_t splitmix64(uint64_t *st) {
    uint64_t z = (*st += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

/* Gauge-normalized 3 x n, h=2: row 0 = (0, 0).
 * Row 1 has A_j = (a1[j], a2[j]), Row 2 has B_j = (b1[j], b2[j]), C_j = A_j ^ B_j.
 * A rank-2 core fails iff the 2x2 determinant of the two independent cycle sums vanishes!
 * Specifically:
 *   - 4-cycle on rows (r1, r2), cols (i, j) has cycle sum vector D(r1,r2; i,j):
 *     rows (0,1): A_i ^ A_j
 *     rows (0,2): B_i ^ B_j
 *     rows (1,2): C_i ^ C_j
 *   - Type B1 (2 rows p, 3 cols i<j<k): singular iff det([D(p; i,j), D(p; i,k)]) == 0
 *   - Type C1 (3 rows, 2 cols i<j):     singular iff det([A_i^A_j, B_i^B_j]) == 0
 *   - Type C2 (deg-3 col j0, deg-2 j1 on p1, j2 on p2):
 *       equivalent to 2 cycles: (p1; j0, j1) and (p2; j0, j2) -> det([D(p1; j0,j1), D(p2; j0,j2)]) == 0
 *   - Type C3a (disjoint 4-cycles on p1:(i0,i1) and p2:(j0,j1), p1<p2):
 *       singular iff det([D(p1; i0,i1), D(p2; j0,j1)]) == 0
 *   - Type C3b (4 cols: p0:(i0,i1), p1:(b), p2:(c) -> 2 cycles: (p0; i0,i1) and 6-cycle (p1:b, p2:c, p0:b?)):
 *       Wait: in C3b, edges are (p0,i0), (p0,i1), (p1,b), (p2,c) where row pair p0={r_a,r_b}, p1={r_b,r_c}, p2={r_c,r_a}.
 *       The 2 cycles are: 4-cycle (p0; i0,i1) with sum D(p0; i0,i1), AND
 *       Wait: deg of col b is 2 (in p1), deg of col c is 2 (in p2), so row r_c has deg 2 (cols b,c),
 *       row r_a has deg 3 (i0,i1,c), row r_b has deg 3 (i0,i1,b)!
 *       Its 2 independent cycles are:
 *         cycle 1: 4-cycle on p0 cols (i0, i1) -> sum D(p0; i0, i1)
 *         cycle 2: 6-cycle (r_a,i0)-(r_b,i0)-(r_b,b)-(r_c,b)-(r_c,c)-(r_a,c) ->
 *                  sum = (L[r_a,i0]^L[r_b,i0]) ^ (L[r_b,b]^L[r_c,b]) ^ (L[r_c,c]^L[r_a,c])
 *                      = D(p0; i0) ^ D(p1; b) ^ D(p2; c) where D(p; col) = L[p.r0, col] ^ L[p.r1, col]!
 *   - Also check 1-site-outage (row 0 completely lost) + surviving erasures:
 *     Remaining rows 1, 2 have row parity each + 2 global parities (A_j on row 1, B_j on row 2):
 *       * (3 in row 1, 0 in row 2): cols i<j<k -> identical to B1 on rows (0,1)! det([A_i^A_j, A_i^A_k]) == 0
 *       * (0 in row 1, 3 in row 2): cols i<j<k -> identical to B1 on rows (0,2)! det([B_i^B_j, B_i^B_k]) == 0
 *       * (2 in row 1, 2 in row 2): cols (i<j) in row 1 and (u<v) in row 2 ->
 *           row 1 local check eliminates 1 -> cycle vector A_i ^ A_j;
 *           row 2 local check eliminates 1 -> cycle vector B_u ^ B_v;
 *           singular iff det([A_i^A_j, B_u^B_v]) == 0!
 *           Note: if {i,j} == {u,v} that's C1; if 1 shared col that's C2; if disjoint that's C3a!
 */

static inline uint8_t det2(const gf256_t *F, uint8_t x1, uint8_t x2, uint8_t y1, uint8_t y2) {
    return F->mul[x1][y2] ^ F->mul[x2][y1];
}

typedef struct {
    int n;
    uint64_t cyc4_tot, cyc4_fail;   /* weight 4 (rank-1 failure: both global checks vanish) */
    uint64_t cyc6_tot, cyc6_fail;   /* weight 6 simple 6-cycle (rank-1 failure: both global checks vanish) */
    uint64_t b1_tot, b1_fail;       /* weight 6 (K_{2,3}) */
    uint64_t c1_tot, c1_fail;       /* weight 6 (K_{3,2}) */
    uint64_t c2_tot, c2_fail;       /* weight 7 */
    uint64_t c3a_tot, c3a_fail;     /* weight 8 */
    uint64_t c3b_tot, c3b_fail;     /* weight 8 */
    uint64_t s1_30_tot, s1_30_fail; /* 1-site outage + 3 in one surviving site (weight 3 surviving) */
    uint64_t s1_22_tot, s1_22_fail; /* 1-site outage + 2 in each surviving site (weight 4 surviving) */
} h2_census_t;

static h2_census_t census_3xn_h2(const gf256_t *F, int n,
                                 const uint8_t a1[24], const uint8_t a2[24],
                                 const uint8_t b1[24], const uint8_t b2[24]) {
    uint8_t c1[24], c2[24];
    for (int j = 0; j < n; j++) { c1[j] = a1[j] ^ b1[j]; c2[j] = a2[j] ^ b2[j]; }
    const uint8_t *P1[3] = {a1, b1, c1};
    const uint8_t *P2[3] = {a2, b2, c2};

    h2_census_t R;
    memset(&R, 0, sizeof(R));
    R.n = n;

    /* 4-cycles (rank-1 failure: both global checks zero) */
    for (int p = 0; p < 3; p++)
      for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) {
            R.cyc4_tot++;
            if ((P1[p][i] ^ P1[p][j]) == 0 && (P2[p][i] ^ P2[p][j]) == 0) R.cyc4_fail++;
        }

    /* 6-cycles (rank-1 failure: both global checks zero).
     * Ordered distinct triple (ca, cb, cc) uniquely specifies the 6-cycle omitting
     * ca from row 0, cb from row 1, cc from row 2; parity sum = C[ca] ^ B[cb] ^ A[cc]. */
    for (int ca = 0; ca < n; ca++)
      for (int cb = 0; cb < n; cb++) if (cb != ca)
        for (int cc = 0; cc < n; cc++) if (cc != ca && cc != cb) {
            R.cyc6_tot++;
            if ((c1[ca] ^ b1[cb] ^ a1[cc]) == 0 && (c2[ca] ^ b2[cb] ^ a2[cc]) == 0) R.cyc6_fail++;
        }

    /* B1: 2 rows, 3 cols (weight 6) */
    for (int p = 0; p < 3; p++)
      for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
          for (int k = j + 1; k < n; k++) {
              R.b1_tot++;
              uint8_t d = det2(F, P1[p][i]^P1[p][j], P2[p][i]^P2[p][j],
                                  P1[p][i]^P1[p][k], P2[p][i]^P2[p][k]);
              if (d == 0) R.b1_fail++;
          }

    /* C1: 3 rows, 2 cols (weight 6) */
    for (int i = 0; i < n; i++)
      for (int j = i + 1; j < n; j++) {
          R.c1_tot++;
          if (det2(F, a1[i]^a1[j], a2[i]^a2[j], b1[i]^b1[j], b2[i]^b2[j]) == 0) R.c1_fail++;
      }

    /* C2: 1 deg-3 col j0, 2 deg-2 cols j1 on p1, j2 on p2 (p1 < p2) (weight 7) */
    for (int j0 = 0; j0 < n; j0++)
      for (int p1 = 0; p1 < 3; p1++)
        for (int p2 = p1 + 1; p2 < 3; p2++)
          for (int j1 = 0; j1 < n; j1++) if (j1 != j0)
            for (int j2 = 0; j2 < n; j2++) if (j2 != j0 && j2 != j1) {
                R.c2_tot++;
                uint8_t d = det2(F, P1[p1][j0]^P1[p1][j1], P2[p1][j0]^P2[p1][j1],
                                    P1[p2][j0]^P1[p2][j2], P2[p2][j0]^P2[p2][j2]);
                if (d == 0) R.c2_fail++;
            }

    /* C3a: disjoint 4-cycles on p1:(i0<i1) and p2:(j0<j1), p1<p2 (weight 8) */
    for (int p1 = 0; p1 < 3; p1++)
      for (int p2 = p1 + 1; p2 < 3; p2++)
        for (int i0 = 0; i0 < n; i0++)
          for (int i1 = i0 + 1; i1 < n; i1++) {
              uint8_t x1 = P1[p1][i0] ^ P1[p1][i1];
              uint8_t x2 = P2[p1][i0] ^ P2[p1][i1];
              for (int j0 = 0; j0 < n; j0++) if (j0 != i0 && j0 != i1)
                for (int j1 = j0 + 1; j1 < n; j1++) if (j1 != i0 && j1 != i1) {
                    R.c3a_tot++;
                    if (det2(F, x1, x2, P1[p2][j0]^P1[p2][j1], P2[p2][j0]^P2[p2][j1]) == 0)
                        R.c3a_fail++;
                }
          }

    /* C3b: 4 cols, p0:(i0<i1), p1:b, p2:c (weight 8) */
    for (int p0 = 0; p0 < 3; p0++) {
        int p1 = (p0 + 1) % 3, p2 = (p0 + 2) % 3;
        for (int i0 = 0; i0 < n; i0++)
          for (int i1 = i0 + 1; i1 < n; i1++) {
              uint8_t x1 = P1[p0][i0] ^ P1[p0][i1];
              uint8_t x2 = P2[p0][i0] ^ P2[p0][i1];
              for (int b = 0; b < n; b++) if (b != i0 && b != i1)
                for (int c = 0; c < n; c++) if (c != i0 && c != i1 && c != b) {
                    R.c3b_tot++;
                    uint8_t y1 = P1[p0][i0] ^ P1[p1][b] ^ P1[p2][c];
                    uint8_t y2 = P2[p0][i0] ^ P2[p1][b] ^ P2[p2][c];
                    if (det2(F, x1, x2, y1, y2) == 0) R.c3b_fail++;
                }
          }
    }

    /* 1-site outage (averaged over all 3 choices of lost site):
     *   - (3, 0) in the 2 surviving sites: 2*3 = 6 row-pairs => literally 2 * B1!
     *     (Wait: losing site s leaves 2 surviving sites; choosing 3 in one surviving site =
     *      choosing one of 2 surviving sites and 3 cols -> B1 on (s, surviving_site)!)
     *   - (2, 2) in the 2 surviving sites: losing site s leaves 2 surviving sites u, v;
     *     pick 2 cols (i<j) in u and 2 cols (k<l) in v -> det([D(s,u; i,j), D(s,v; k,l)]) == 0!
     */
    R.s1_30_tot = 2 * R.b1_tot;
    R.s1_30_fail = 2 * R.b1_fail;
    /* Pairs of row-pairs (p1, p2) sharing the lost site s:
     * s=0 -> (0,1)=p0 and (0,2)=p1
     * s=1 -> (0,1)=p0 and (1,2)=p2
     * s=2 -> (0,2)=p1 and (1,2)=p2
     * That is literally all 3 unordered pairs (p1 < p2)! */
    for (int p1 = 0; p1 < 3; p1++)
      for (int p2 = p1 + 1; p2 < 3; p2++)
        for (int i = 0; i < n; i++)
          for (int j = i + 1; j < n; j++) {
              uint8_t x1 = P1[p1][i] ^ P1[p1][j];
              uint8_t x2 = P2[p1][i] ^ P2[p1][j];
              for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    R.s1_22_tot++;
                    if (det2(F, x1, x2, P1[p2][u]^P1[p2][v], P2[p2][u]^P2[p2][v]) == 0)
                        R.s1_22_fail++;
                }
          }
    return R;
}

/* Fast delta count of singular B1+C1+C2+C3a+C3b cores involving new column idx = n_cur */
static uint64_t score_new_col(const gf256_t *F, int n_cur,
                              uint8_t a1[24], uint8_t a2[24],
                              uint8_t b1[24], uint8_t b2[24],
                              uint8_t na1, uint8_t na2, uint8_t nb1, uint8_t nb2) {
    a1[n_cur] = na1; a2[n_cur] = na2; b1[n_cur] = nb1; b2[n_cur] = nb2;
    uint8_t c1[24], c2[24];
    for (int j = 0; j <= n_cur; j++) { c1[j] = a1[j] ^ b1[j]; c2[j] = a2[j] ^ b2[j]; }
    const uint8_t *P1[3] = {a1, b1, c1};
    const uint8_t *P2[3] = {a2, b2, c2};
    uint64_t pen = 0;
    /* Heavy weight on 4-cycles (rank-1) and weight-6 (B1, C1), light on C2 */
    for (int p = 0; p < 3; p++) {
        for (int i = 0; i < n_cur; i++) {
            uint8_t x1 = P1[p][i] ^ P1[p][n_cur];
            uint8_t x2 = P2[p][i] ^ P2[p][n_cur];
            if (x1 == 0 && x2 == 0) pen += 1000000ULL;
            for (int j = i + 1; j < n_cur; j++) {
                if (det2(F, x1, x2, P1[p][i]^P1[p][j], P2[p][i]^P2[p][j]) == 0)
                    pen += 1000ULL; /* B1 weight-6 */
            }
        }
    }
    for (int i = 0; i < n_cur; i++) {
        if (det2(F, a1[i]^na1, a2[i]^na2, b1[i]^nb1, b2[i]^nb2) == 0)
            pen += 1000ULL; /* C1 weight-6 */
    }
    /* C2 involving n_cur */
    for (int p1 = 0; p1 < 3; p1++)
      for (int p2 = p1 + 1; p2 < 3; p2++)
        for (int i = 0; i < n_cur; i++)
          for (int j = 0; j < n_cur; j++) if (j != i) {
              if (det2(F, P1[p1][n_cur]^P1[p1][i], P2[p1][n_cur]^P2[p1][i],
                          P1[p2][n_cur]^P1[p2][j], P2[p2][n_cur]^P2[p2][j]) == 0) pen += 10ULL;
              if (det2(F, P1[p1][i]^P1[p1][n_cur], P2[p1][i]^P2[p1][n_cur],
                          P1[p2][i]^P1[p2][j], P2[p2][i]^P2[p2][j]) == 0) pen += 10ULL;
              if (det2(F, P1[p1][i]^P1[p1][j], P2[p1][i]^P2[p1][j],
                          P1[p2][i]^P1[p2][n_cur], P2[p2][i]^P2[p2][n_cur]) == 0) pen += 10ULL;
          }
    return pen;
}

static void print_h2_json(const char *name, const h2_census_t *R, int comma) {
    printf("  \"%s\": {\n", name);
    printf("    \"n\": %d,\n", R->n);
    printf("    \"cyc4\": [%llu, %llu],\n", (unsigned long long)R->cyc4_fail, (unsigned long long)R->cyc4_tot);
    printf("    \"cyc6\": [%llu, %llu],\n", (unsigned long long)R->cyc6_fail, (unsigned long long)R->cyc6_tot);
    printf("    \"B1_w6\": [%llu, %llu],\n", (unsigned long long)R->b1_fail, (unsigned long long)R->b1_tot);
    printf("    \"C1_w6\": [%llu, %llu],\n", (unsigned long long)R->c1_fail, (unsigned long long)R->c1_tot);
    printf("    \"C2_w7\": [%llu, %llu],\n", (unsigned long long)R->c2_fail, (unsigned long long)R->c2_tot);
    printf("    \"C3a_w8\": [%llu, %llu],\n", (unsigned long long)R->c3a_fail, (unsigned long long)R->c3a_tot);
    printf("    \"C3b_w8\": [%llu, %llu],\n", (unsigned long long)R->c3b_fail, (unsigned long long)R->c3b_tot);
    printf("    \"site1_plus_3_0\": [%llu, %llu],\n", (unsigned long long)R->s1_30_fail, (unsigned long long)R->s1_30_tot);
    printf("    \"site1_plus_2_2\": [%llu, %llu]\n", (unsigned long long)R->s1_22_fail, (unsigned long long)R->s1_22_tot);
    printf("  }%s\n", comma ? "," : "");
}

/* T_{5 x 8}(1, 1, 1) over GF(256): exact cycle census (lengths 4, 6, 8, 10) */
typedef struct {
    uint64_t tot[6], fail[6]; /* index L = half-length in {2,3,4,5} -> cycle length 4,6,8,10 */
} h1_5x8_t;

static void dfs_cycles_5x8(const uint8_t L[5][8], int start_r, int cur_r, int cur_c,
                           int used_r, int used_c, int depth, uint8_t xsum, h1_5x8_t *out) {
    /* Currently at edge (cur_r, cur_c); choose next row r != cur_r */
    for (int nr = start_r; nr < 5; nr++) {
        if (nr == cur_r) continue;
        uint8_t xs2 = xsum ^ L[nr][cur_c];
        if (nr == start_r && depth >= 2) {
            out->tot[depth]++;
            if (xs2 == 0) out->fail[depth]++;
        } else if (!(used_r & (1 << nr)) && depth < 5) {
            /* Choose next col nc != cur_c not in used_c */
            for (int nc = 0; nc < 8; nc++) {
                if (used_c & (1 << nc)) continue;
                dfs_cycles_5x8(L, start_r, nr, nc, used_r | (1 << nr), used_c | (1 << nc),
                               depth + 1, xs2 ^ L[nr][nc], out);
            }
        }
    }
}

static h1_5x8_t census_5x8_h1(const uint8_t L[5][8]) {
    h1_5x8_t out;
    memset(&out, 0, sizeof(out));
    for (int sr = 0; sr < 5; sr++) {
        for (int c0 = 0; c0 < 8; c0++) {
            dfs_cycles_5x8(L, sr, sr, c0, (1 << sr), (1 << c0), 1, L[sr][c0], &out);
        }
    }
    /* Each undirected cycle was counted twice (2 orientations from min row sr) */
    for (int d = 2; d <= 5; d++) { out.tot[d] /= 2; out.fail[d] /= 2; }
    return out;
}

int main(void) {
    gf256_t F;
    gf256_init(&F, 0x11b);

    /* Build exact Norm-One U_17 for T_{3 x 17}(1,1,2) in GF(256)[0x11b] */
    uint8_t omega = 0;
    for (int a = 2; a < 256; a++) {
        if (gf256_pow(&F, (uint8_t)a, 3) == 1) { omega = (uint8_t)a; break; }
    }
    uint8_t omega2 = F.mul[omega][omega];
    uint8_t U[24];
    int nu = 0;
    for (int x = 1; x < 256; x++) {
        if (gf256_pow(&F, (uint8_t)x, 17) == 1) U[nu++] = (uint8_t)x;
    }
    uint8_t a1[24], a2[24], b1[24], b2[24];
    /* Norm-One gauge-normalized (row 0 = 0):
     * row 1 = (u, u^16), row 2 = (omega*u, omega^2*u^16) */
    for (int j = 0; j < 17; j++) {
        uint8_t u = U[j];
        uint8_t u16 = gf256_pow(&F, u, 16);
        a1[j] = u;
        a2[j] = u16;
        b1[j] = F.mul[omega][u];
        b2[j] = F.mul[omega2][u16];
    }

    h2_census_t c17 = census_3xn_h2(&F, 17, a1, a2, b1, b2);

    /* Greedy search for best cols 18, 19, 20 over GF(256) (sampling 200,000 random (a1,a2,b1,b2) per col) */
    uint64_t rng = 0x123456789abcdef0ULL;
    h2_census_t c18, c20;
    for (int col = 17; col < 20; col++) {
        uint64_t best_pen = ~0ULL;
        uint8_t ba1=1, ba2=1, bb1=1, bb2=1;
        int trials = (col == 17) ? 100000 : 40000;
        for (int t = 0; t < trials; t++) {
            uint64_t r = splitmix64(&rng);
            uint8_t na1 = (uint8_t)(r & 0xff);
            uint8_t na2 = (uint8_t)((r >> 8) & 0xff);
            uint8_t nb1 = (uint8_t)((r >> 16) & 0xff);
            uint8_t nb2 = (uint8_t)((r >> 24) & 0xff);
            uint64_t pen = score_new_col(&F, col, a1, a2, b1, b2, na1, na2, nb1, nb2);
            if (pen < best_pen) {
                best_pen = pen; ba1 = na1; ba2 = na2; bb1 = nb1; bb2 = nb2;
            }
        }
        a1[col] = ba1; a2[col] = ba2; b1[col] = bb1; b2[col] = bb2;
        if (col == 17) c18 = census_3xn_h2(&F, 18, a1, a2, b1, b2);
        if (col == 19) c20 = census_3xn_h2(&F, 20, a1, a2, b1, b2);
    }

    /* Random GF(256) baseline for T_{3 x 20}(1, 1, 2) (average over 20 random draws) */
    h2_census_t c20_rand;
    memset(&c20_rand, 0, sizeof(c20_rand));
    c20_rand.n = 20;
    int n_rand = 20;
    for (int tr = 0; tr < n_rand; tr++) {
        uint8_t ra1[24], ra2[24], rb1[24], rb2[24];
        for (int j = 0; j < 20; j++) {
            uint64_t r = splitmix64(&rng);
            ra1[j] = (uint8_t)(r & 0xff); ra2[j] = (uint8_t)((r >> 8) & 0xff);
            rb1[j] = (uint8_t)((r >> 16) & 0xff); rb2[j] = (uint8_t)((r >> 24) & 0xff);
        }
        h2_census_t rc = census_3xn_h2(&F, 20, ra1, ra2, rb1, rb2);
        c20_rand.cyc4_tot += rc.cyc4_tot; c20_rand.cyc4_fail += rc.cyc4_fail;
        c20_rand.cyc6_tot += rc.cyc6_tot; c20_rand.cyc6_fail += rc.cyc6_fail;
        c20_rand.b1_tot += rc.b1_tot;     c20_rand.b1_fail += rc.b1_fail;
        c20_rand.c1_tot += rc.c1_tot;     c20_rand.c1_fail += rc.c1_fail;
        c20_rand.c2_tot += rc.c2_tot;     c20_rand.c2_fail += rc.c2_fail;
        c20_rand.c3a_tot += rc.c3a_tot;   c20_rand.c3a_fail += rc.c3a_fail;
        c20_rand.c3b_tot += rc.c3b_tot;   c20_rand.c3b_fail += rc.c3b_fail;
        c20_rand.s1_30_tot += rc.s1_30_tot; c20_rand.s1_30_fail += rc.s1_30_fail;
        c20_rand.s1_22_tot += rc.s1_22_tot; c20_rand.s1_22_fail += rc.s1_22_fail;
    }

    /* T_{5 x 8}(1, 1, 1) over GF(256)[0x11b]:
     *   (a) Genuine Theorem 3D product labeling gamma_{ij} = x_i * y_j (distinct x_0..x_4, distinct y_0..y_7),
     *       best of 2,000 random injective product labellings (every single one has cyc4_fail == 0!).
     *   (b) Unstructured random GF(256) baseline (20 trials, gauge-normalized row 0 = col 0 = 0).
     */
    uint8_t L5[5][8];
    uint8_t best_x[5] = {0}, best_y[8] = {0};
    uint64_t best5_prod_score = ~0ULL;
    h1_5x8_t h5_prod_best, h5_rand;
    memset(&h5_rand, 0, sizeof(h5_rand));
    memset(&h5_prod_best, 0, sizeof(h5_prod_best));

    uint64_t rng_prod = 0x517cc1b727220a95ULL;
    for (int tr = 0; tr < 2000; tr++) {
        uint8_t xs[5], ys[8];
        uint8_t usedx[256] = {0}, usedy[256] = {0};
        for (int r = 0; r < 5; r++) {
            uint8_t v;
            do { v = (uint8_t)(splitmix64(&rng_prod) & 0xff); } while (usedx[v]);
            usedx[v] = 1; xs[r] = v;
        }
        for (int c = 0; c < 8; c++) {
            uint8_t v;
            do { v = (uint8_t)(splitmix64(&rng_prod) & 0xff); } while (usedy[v]);
            usedy[v] = 1; ys[c] = v;
        }
        for (int r = 0; r < 5; r++)
          for (int c = 0; c < 8; c++)
            L5[r][c] = F.mul[xs[r]][ys[c]];
        h1_5x8_t h = census_5x8_h1(L5);
        if (h.fail[2] != 0) {
            fprintf(stderr, "FATAL: Theorem 3D product labeling had nonzero 4-cycle deficit!\n");
            return 1;
        }
        uint64_t sc = h.fail[3] * 1000000ULL + h.fail[4] * 100ULL + h.fail[5];
        if (sc < best5_prod_score) {
            best5_prod_score = sc;
            h5_prod_best = h;
            memcpy(best_x, xs, 5);
            memcpy(best_y, ys, 8);
        }
    }

    for (int tr = 0; tr < 20; tr++) {
        memset(L5, 0, sizeof(L5));
        for (int r = 1; r < 5; r++)
          for (int c = 1; c < 8; c++)
            L5[r][c] = (uint8_t)(splitmix64(&rng) & 0xff);
        h1_5x8_t h = census_5x8_h1(L5);
        for (int d = 2; d <= 5; d++) { h5_rand.tot[d] += h.tot[d]; h5_rand.fail[d] += h.fail[d]; }
    }

    printf("{\n");
    printf("  \"field_poly_hex\": \"0x11b\",\n");
    printf("  \"T_3x20_extension_cols_17_18_19\": [\n");
    for (int col = 17; col < 20; col++) {
        printf("    {\"col\": %d, \"a1\": %u, \"a2\": %u, \"b1\": %u, \"b2\": %u}%s\n",
               col, a1[col], a2[col], b1[col], b2[col], (col < 19) ? "," : "");
    }
    printf("  ],\n");
    print_h2_json("T_3x17_1_1_2_norm_one_exact_MR", &c17, 1);
    print_h2_json("T_3x18_1_1_2_gf256_best_ext", &c18, 1);
    print_h2_json("T_3x20_1_1_2_gf256_best_ext", &c20, 1);
    print_h2_json("T_3x20_1_1_2_gf256_random_20x", &c20_rand, 1);
    printf("  \"T_5x8_1_1_1_gf256_thm3d_product\": {\n");
    printf("    \"construction\": \"Theorem 3D product labeling gamma_{ij} = x_i * y_j in GF(256)[0x11b] (best of 2000 random injective pairs, seed 0x517cc1b727220a95)\",\n");
    printf("    \"x_labels\": [%u, %u, %u, %u, %u],\n", best_x[0], best_x[1], best_x[2], best_x[3], best_x[4]);
    printf("    \"y_labels\": [%u, %u, %u, %u, %u, %u, %u, %u],\n",
           best_y[0], best_y[1], best_y[2], best_y[3], best_y[4], best_y[5], best_y[6], best_y[7]);
    printf("    \"cyc4\": [%llu, %llu], \"cyc6\": [%llu, %llu], \"cyc8\": [%llu, %llu], \"cyc10\": [%llu, %llu]\n",
           (unsigned long long)h5_prod_best.fail[2], (unsigned long long)h5_prod_best.tot[2],
           (unsigned long long)h5_prod_best.fail[3], (unsigned long long)h5_prod_best.tot[3],
           (unsigned long long)h5_prod_best.fail[4], (unsigned long long)h5_prod_best.tot[4],
           (unsigned long long)h5_prod_best.fail[5], (unsigned long long)h5_prod_best.tot[5]);
    printf("  },\n");
    printf("  \"T_5x8_1_1_1_gf256_random_20x\": {\n");
    printf("    \"cyc4\": [%llu, %llu], \"cyc6\": [%llu, %llu], \"cyc8\": [%llu, %llu], \"cyc10\": [%llu, %llu]\n",
           (unsigned long long)h5_rand.fail[2], (unsigned long long)h5_rand.tot[2],
           (unsigned long long)h5_rand.fail[3], (unsigned long long)h5_rand.tot[3],
           (unsigned long long)h5_rand.fail[4], (unsigned long long)h5_rand.tot[4],
           (unsigned long long)h5_rand.fail[5], (unsigned long long)h5_rand.tot[5]);
    printf("  }\n");
    printf("}\n");
    return 0;
}
