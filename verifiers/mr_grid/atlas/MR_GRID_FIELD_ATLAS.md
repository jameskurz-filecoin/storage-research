# Characteristic-two MR-grid field-size atlas and C99 GF(256) codec

Prepared at Filecoin Foundation. Field-size searches, non-existence proofs, deterministic cycle/core/circuit checks, and codec benchmarks were executed on Apple M4 Pro (14 cores, ARM64 NEON) and AMD EPYC 9355P (Zen 5, 4 vCPUs, AVX-512 and GFNI). Machine-readable receipts are recorded in `mr_grid_field_atlas_receipt.json` and `codec_benchmark_receipt.json`.

## Summary

Maximally Recoverable (MR) grid codes $T_{m \times n}(a, 1, h)$ protect $m$ sites of $n$ drives with $a$ cross-site column parities, 1 intra-site local row XOR parity (enabling single-drive local repair without cross-site reads), and $h$ global MR parities. Hardware codecs are simplest when the field order is at most 256 (8-bit bytes, native to x86-64 GFNI and ARM64 NEON table lookups; note that subfields such as $\mathrm{GF}(32)$ or $\mathrm{GF}(128)$ do not embed in $\mathrm{GF}(256)$) or at most 65,536 (16-bit words).

This atlas covers 94 parameter choices spanning $m \in \{2, 3, 4, 5\}$ sites, stripe widths $n \in \{3, 4, 6, 8, 10, 12, 16, 20, 24, 32\}$, global parities $h \in \{1, 2, 3\}$, and site tolerances $a \in \{1, 2\}$ over characteristic-2 finite fields $\mathrm{GF}(2^e)$. It records 45 exact minima and computationally checked constructions for 93 choices (combining full-matrix Gaussian elimination, cycle/core/circuit enumeration, and XOR/Eulerian support checks), with 1 analytic-only cell ($T_{3 \times 32}(1, 1, 3)$).

1. **Exact minima (45/94):** 27 classical $m=2$ affine-arc cells re-verified exhaustively, plus 18 multi-site characteristic-2 exact minima across $m \in \{3, 4, 5\}$, including $T_{3\times 24}(1, 1, 1) = 128^*$ (via $t(7) \ge 28$ and exhaustive $t(6) = 16$), $T_{3\times 6}(1, 1, 2) = 32^*$ (non-Moore witness plus $4n - 6 = 18 > 16$), and $T_{3\times 8}(1, 1, 2) = 64^*$ (certified by the $\mathrm{GF}(32)$ 7-column DRAT exclusion and $20.66\text{M}$-vertex four-clique census in `verifiers/mr_grid/gf32_h2_exclusion/`).
2. **Fields of order at most 256 (66/94):** Computationally checked constructions over fields of order $\le 256$, including 3-site $h=1$ widths through $n = 40$, 3-site $h=2$ widths through $n = 17$, 4-site $h=1$ widths through $n = 16$, and 2-site-tolerant 4-site $T_{4 \times n}(2, 1, 1)$ grids through $n = 16$ over $\mathrm{GF}(256)[0\text{x}11\text{b}]$.
3. **Fields in $\mathrm{GF}(512)$--$\mathrm{GF}(65536)$ (27/94) and analytic-only (1/94):** 27 additional choices have computationally checked constructions over fields of order in $[512, 65536]$. One cell ($T_{3 \times 32}(1, 1, 3)$) has no computationally checked witness at $\le \mathrm{GF}(65536)$; analytically, the degree-sensitive binary-BCH theorem bounds $T_{3 \times 32}(1, 1, 3) \le \mathrm{GF}(2^{15}) = \mathrm{GF}(32768)$ (sharpening the quaternary $\mathrm{GF}(2^{18})$ bound and applying uniformly to $n \in \{20, 24, 32\}$).
4. **C99 $\mathrm{GF}(256)[0\text{x}11\text{b}]$ codec (`mr_grid_gf256_codec.h`, `mr_grid_gf256_codec.c`):** Included in this directory under MIT license with 30 built-in verified $\mathrm{GF}(256)[0\text{x}11\text{b}]$ presets. `test_and_bench_codec.c` runs 3,145 bit-exact encode, single-drive local repair, full-site outage, cross-site global MR recovery, and unrecoverable negative-control checks with 0 failures and an identical cross-architecture checksum (`0x6b`) on ARM64 NEON and x86-64 AVX-512+GFNI. On 1 MiB chunks with anti-DSE rotating stripes, systematic encoding for $T_{3 \times 12}(1, 1, 1)$ measured 8.36 GB/s (1 thread) and 58.26 GB/s (10 threads) on Apple M4 Pro, and 9.06 GB/s (1 thread) and 23.16 GB/s (4 vCPUs) on Zen 5 GFNI.

## Prior-art attribution and novelty boundaries

Every cell in this atlas distinguishes results established in prior literature from new non-existence proofs and new verified finite-field constructions.

| Source | Scope in prior literature | Exact boundary relative to this atlas |
| :-- | :-- | :-- |
| Bose (1947); Segre (1955) | Hyperovals of size $q+2$ in $\mathrm{PG}(2, q)$ (even $q$) and twisted-cubic $(q+1)$-arcs in $\mathrm{PG}(3, q)$. | Directly settles all 27 cells of $m = 2$, $h \in \{1, 2, 3\}$ once mapped to affine arcs avoiding an external line or hyperplane. Credited as known literature; exhaustively re-verified here. |
| Blaum, Hafner, and Hetzler (*IEEE TIT* 2013); Blaum, Plank, Schwartz, and Yaakobi (2013–2016) | Partial-MDS (PMDS) and Sector-Disk (SD) array codes over $\mathrm{GF}(256)$ with row local parities and global parities (no column parities, $a = 0$). | Distinct topology family ($a = 0$ array codes vs. $a \ge 1$ two-dimensional multi-site MR grids). |
| Gopalan, Hu, Kopparty, Saraf, Wang, and Yekhanin (SODA 2017, `arXiv:1605.05412`) | Regularity of $T_{m \times n}(1, 1, h)$ ($\beta_1(E) \le h$), cycle-space injectivity, alternating cycle sums, and square-grid lower bound $q(n, n, 1, 1, 1) \ge \exp(\Omega((\log n)^2))$. | Foundational characterization used by all subsequent grid verifiers; does not provide fixed-$m$ rectangular small-field tables. |
| Kane, Lovett, and Rao (FOCS 2017 / *SICOMP* 2019) | Exponential characteristic-2 lower bound for square $n \times n$ grids via the Birkhoff polytope graph. | Applies to square $m = n$ grids, not fixed-$m$ rectangular operator grids. |
| Kong, Ma, and Ge (*J. Alg. Comb.* 2021) | Field-size bounds for product topologies $T_{m \times n}(1, b, 0)$ with $h = 0$ global parities. | Disjoint parameter regime ($h = 0, b \ge 2$). |
| Kleinberg, Sawin, and Speyer (2018); Pebody (2018); Edel and Bierbrauer | Maximum size $2^{(h_2(1/3)-o(1))d}$ of tricolored sum-free sets in $\mathbb{F}_2^d$, and the 40-cap in $\mathrm{AG}(4, 4)$. | Underlying additive-combinatorics results. Paper 001b established the exact bijection $T_{3 \times n}(1, 1, 1)/\mathbb{F}_{2^d} \iff \mathrm{TCSF}(\mathbb{F}_2^d)$ and derived the exact characteristic-2 exponent $n^{1.088974+o(1)}$. |
| Brakensiek, Dhar, and Gopi (`arXiv:2509.15013`, Sep 2025 / Feb 2026, *IEEE TIT*) | Theorem 11 explicit $q = n^{m-1}$ for $h = 1$ ($n = 2^r$); Section III-D odd-characteristic $q = n^{1+o(1)}$ for $m = 3, h = 1$; Section III-A Gabidulin/Frobenius global parities; Theorems 13 and 16 + Sections III-B/C general-$h$ $O(mn)^{m+h-2}$; Theorem 22 lower bound $\Omega(n^{h-1})$ for $m \ge (h-1)^2$. | Gabidulin/Frobenius powers themselves are credited to Section III-A. New results in this repository and atlas are: exact non-existence proofs for $T_{3 \times 3}(1, 1, 2)/\mathrm{GF}(4)$ and $T_{3 \times 4}(1, 1, 2)/\mathrm{GF}(8)$, the constant-free Disjoint Directions lower bound for $T_{3 \times n}(1, 1, 2)$, the exact parity condition $4 \mid d$ for the Norm-One $n = \sqrt{q}+1$ family, the $q = n^2$ family for $m = 4, h = 1$ (beating Theorem 11 by a factor of $n$), and all verified explicit byte-field and 16-bit matrices for $m \in \{3, 4, 5\}$, $h \in \{1, 2, 3\}$, and $a \in \{1, 2\}$. |

## New algebraic lower bounds and exact non-existence proofs

1. Disjoint Directions Theorem for general $T_{3 \times n}(1, 1, 2)$ over any field $\mathbb{F}_q$. Gauge-normalizing row 0 to zero defines three point sets $A_j = (\lambda^{(1)}_{1,j}, \lambda^{(2)}_{1,j})$, $B_j = (\lambda^{(1)}_{2,j}, \lambda^{(2)}_{2,j})$, and $C_j = A_j - B_j$ in $\mathbb{F}_q^2$. Type B1 cores ($K_{2,3}$) force $A$, $B$, and $C$ to each be an $n$-arc in $\mathbb{F}_q^2$, so each point set determines at least $\lceil \binom{n}{2} / \lfloor n/2 \rfloor \rceil$ distinct projective directions in $\mathrm{PG}(1, q)$ (at least $n - 1$ for even $n$ and $n$ for odd $n$). Type C1 ($K_{3,2}$, 2 shared columns), Type C2 (1 shared column), and Type C3a (0 shared columns) together force the three direction sets $D_A, D_B, D_C \subset \mathrm{PG}(1, q)$ to be pairwise disjoint. Counting in $\mathrm{PG}(1, q)$ yields the constant-free unconditional lower bound
   $$3 \left\lceil \frac{\binom{n}{2}}{\lfloor n/2 \rfloor} \right\rceil \le q + 1,$$
   meaning $q \ge 3n - 4$ for even $n$ and $q \ge 3n - 1$ for odd $n$ across all characteristics and all linear or non-linear layer pairs.

2. Lossless exact non-existence of $T_{3 \times 3}(1, 1, 2)$ over $\mathrm{GF}(4)$ and $T_{3 \times 4}(1, 1, 2)$ over $\mathrm{GF}(8)$. After gauge-normalizing row 0 and column 0 to zero, Type C1 on columns $\{0, 1\}$ implies that $A_1$ and $B_1$ form a basis of $\mathbb{F}_q^2$. Applying the unique change of basis in $\mathrm{GL}(2, q)$ to the two global parity checks fixes $A_1 = (1, 0)$ and $B_1 = (0, 1)$ without loss of generality. Exhaustive enumeration in `atlas_search.c` over all $q^4$ candidates for column 2 finds 0 valid normalized matrices over $\mathrm{GF}(4)$ (proving $q_{\min}^{(2)}(3, 3, 1, 1, 2) = 8$, with 36 normalized witnesses over $\mathrm{GF}(8)$) and 0 valid pairs of columns $\{2, 3\}$ among all $\binom{36}{2} = 630$ pairs over $\mathrm{GF}(8)$. Combined with the verified Norm-One witness over $\mathrm{GF}(16)$, this proves $q_{\min}^{(2)}(3, 4, 1, 1, 2) = q_{\min}^{(2)}(4, 3, 1, 1, 2) = 16$.

3. Exact divisibility criterion for the Norm-One $T_{3 \times (\sqrt{q}+1)}(1, 1, 2)$ family. In $\mathbb{F}_{2^{2r}}$, the norm-one subgroup $U = \{x \in \mathbb{F}_{2^{2r}}^* : x^{2^r + 1} = 1\}$ has order $2^r + 1$. When $r$ is odd (such as $\mathrm{GF}(64)$ with $2^3 + 1 = 9$ and $\mathrm{GF}(1024)$ with $2^5 + 1 = 33$), $3 \mid (2^r + 1)$, so the primitive cube root of unity $\omega \in \mathbb{F}_4^*$ lies inside $U$ and triggers singular cores (918 fails in $\mathrm{GF}(64)$ and 69,894 fails in $\mathrm{GF}(1024)$). When $r$ is even ($4 \mid d$, i.e., $\mathrm{GF}(16)$, $\mathrm{GF}(256)$, $\mathrm{GF}(4096)$, $\mathrm{GF}(65536)$), $\gcd(3, 2^r + 1) = 1$, so $\omega \notin U$ and all minimal rank-2 cores are nonsingular: 490/490 in $\mathrm{GF}(16)$ ($n=5$), 142,936/142,936 in $\mathrm{GF}(256)[0\text{x}11\text{b}]$ ($n=17$), and 2,046,496/2,046,496 on the $n=32$ prefix of $U_{65}$ in $\mathrm{GF}(4096)$ and $U_{257}$ in $\mathrm{GF}(65536)$.

4. Monotonicity shift lemma. Any $T_{m \times n}(1, 1, h)$ over $\mathbb{F}_q$ with $h \ge 2$ induces a $T_{m \times (n-2)}(1, 1, h-1)$ over $\mathbb{F}_q$ by projecting the $h$ global checks onto the $(h-1)$-dimensional kernel orthogonal to a fixed 4-cycle on columns $\{0, 1\}$. Together with $t(5) = 7$ in $\mathrm{GF}(32)$, this rules out $T_{3 \times n}(1, 1, 2)$ over $\mathrm{GF}(32)$ for all $n \ge 10$.

## Exact multi-site operator field-size atlas

Status tags in the tables below distinguish exact provenance:
- `KNOWN-EXACT`: exact minimum field size implied by prior literature and exhaustively re-verified in `atlas_search.c`.
- `NEW-EXACT`: exact minimum characteristic-2 field size proved by matching lower bound / non-existence proof and verified construction.
- `NEW-GF256`: new verified byte-aligned construction ($\le \mathrm{GF}(256)$); exact minimum below the verified field remains open where lower bound is strictly smaller.
- `NEW-GF65536`: new verified word-aligned construction ($\le \mathrm{GF}(65536)$, strictly above $\mathrm{GF}(256)$ or open at $\mathrm{GF}(256)$).
- `OPEN-UB`: upper bound only above $\mathrm{GF}(65536)$.

### Table 1: 2-site mirrored grids $T_{2 \times n}(1, 1, h)$ (all 27 cells fit in GF(256))

Every $T_{2 \times n}(1, 1, h)$ grid is algebraically equivalent to an $[n, n - 1 - h, h + 2]_q$ MDS code with an all-nonzero local check row. All $\binom{n}{h+1}$ minors passed with 0 failures.

| Drives/site $n$ | $h = 1$ exact $q_{\min}^{(2)}$ | $h = 2$ exact $q_{\min}^{(2)}$ | $h = 3$ exact $q_{\min}^{(2)}$ | Status and provenance |
| :-: | :-: | :-: | :-: | :-- |
| 3 | GF(4) | degenerate ($K=0$) | degenerate | `KNOWN-EXACT` (MDS / Bose-Segre) |
| 4 | GF(4) | GF(2) | degenerate ($K=0$) | `KNOWN-EXACT` (affine hyperoval) |
| 6 | GF(8) | GF(4) | GF(8) | `KNOWN-EXACT` (hyperoval / twisted cubic) |
| 8 | GF(8) | GF(8) | GF(8) | `KNOWN-EXACT` |
| 10 | GF(16) | GF(8) | GF(16) | `KNOWN-EXACT` |
| 12 | GF(16) | GF(16) | GF(16) | `KNOWN-EXACT` |
| 16 | GF(16) | GF(16) | GF(16) | `KNOWN-EXACT` |
| 20 | GF(32) | GF(32) | GF(32) | `KNOWN-EXACT` |
| 24 | GF(32) | GF(32) | GF(32) | `KNOWN-EXACT` |
| 32 | GF(32) | GF(32) | GF(32) | `KNOWN-EXACT` |

### Table 2: 3-site grids $T_{3 \times n}(1, 1, h)$ ($h = 1, 2, 3$)

For $h = 1$, every width from $n = 3$ to $n = 40$ fits inside a single byte ($\mathrm{GF}(256)$). For $h = 2$, every width through $n = 17$ fits inside $\mathrm{GF}(256)[0\text{x}11\text{b}]$, and widths $n = 20, 24, 32$ (up to $n = 65$) fit inside $\mathrm{GF}(4096)$ and native 16-bit $\mathrm{GF}(65536)$.

| $n$ | $T_{3 \times n}(1,1,1)$ char-2 min / verified | BDG25 Thm 11 ($h=1$) | $T_{3 \times n}(1,1,2)$ char-2 min / verified | $T_{3 \times n}(1,1,3)$ char-2 verified |
| :-: | :-- | :-: | :-- | :-- |
| 3 | **GF(16)** (`NEW-EXACT`, 15 cyc) | GF(16) | **GF(8)** (`NEW-EXACT`, GF(4) impossible) | degenerate ($K=1$) |
| 4 | **GF(16)** (`NEW-EXACT`, 42 cyc) | GF(16) | **GF(16)** (`NEW-EXACT`, GF(8) impossible) | **GF(64)** (`NEW-GF256`, 63 XOR) |
| 6 | **GF(16)** (`NEW-EXACT`, 165 cyc) | GF(64) | **GF(32)** (`NEW-EXACT`, non-Moore `1,245` rank-2 / `1,410` tot., `4n-6=18>16`; `verifiers/mr_grid/gf32_h2_exclusion/`) | **GF(256)** (`NEW-GF256`, 840 XOR / 23,760 GE) |
| 8 | **GF(64)** (`NEW-EXACT`, 420 cyc) | GF(64) | **GF(64)** (`NEW-EXACT`, `4,984`/`5,404` cores + `gf32_h2_exclusion` DRAT `GF(32)` exclusion) | **GF(1024)** (`NEW-GF65536`, 5,250 XOR; analytic BCH UB `GF(512)`) |
| 10 | **GF(64)** (`NEW-EXACT`, 855 cyc) | GF(256) | **GF(256)** (`NEW-GF256`, LB $\ge 64$, Norm-One) | **GF(2048)** (`NEW-GF65536`, 20,385 XOR) |
| 12 | **GF(64)** (`NEW-EXACT`, 1,518 cyc) | GF(256) | **GF(256)** (`NEW-GF256`, 31,416/31,416 GE) | **GF(4096)** (`NEW-GF65536`, 59,433 XOR) |
| 16 | **GF(64)** (`NEW-EXACT`, 3,720 cyc) | GF(256) | **GF(256)** (`NEW-GF256`, Norm-One to $n=17$, `256^4` non-ext.) | **GF(4096)** Quat / **GF(65536)** Moore (304,020 XOR) |
| 20 | **GF(128)** (`NEW-EXACT`, $t(6)=16$, 7,410 cyc) | GF(1024) | **GF(4096)** / GF(65536) (`NEW-GF65536`, Norm-One; analytic BCH UB `GF(1024)`) | **GF(65536)** (`NEW-GF65536`, 1,039,395 XOR; analytic BCH UB `GF(2^{15})`) |
| 24 | **GF(128)** (`NEW-EXACT`, $t(7) \ge 28$ & $t(6)=16$, 20,790 cyc at $n=28$) | GF(1024) | **GF(4096)** / GF(65536) (`NEW-GF65536`, LB $\ge 128$; analytic BCH UB `GF(1024)`) | **GF(65536)** (`NEW-GF65536`, 2,786,358 XOR; analytic BCH UB `GF(2^{15})`) |
| 32 | **GF(256)** (`NEW-GF256`, EB 40-cap, 31,248 cyc) | GF(1024) | **GF(4096)** / GF(65536) (`NEW-GF65536`, 2,046,496 cores; analytic BCH UB `GF(1024)`) | $\le \mathrm{GF}(2^{15})$ (`OPEN-UB`, binary-BCH $N^3 = 32^3 = 2^{15}$; Quat gives $2^{18}$) |

### Table 3: 4-site grids $T_{4 \times n}(1, 1, 1)$, $T_{4 \times n}(1, 1, 2)$, and 2-site-tolerant $T_{4 \times n}(2, 1, 1)$

The explicit family `(0, j, 2^r j, (2^r + 1)j)` achieves $q = n^2$ for $T_{4 \times n}(1, 1, 1)$, cutting Brakensiek-Dhar-Gopi Theorem 11 ($q = n^3$) by a full factor of $n$. For 2-site-tolerant $T_{4 \times n}(2, 1, 1)$ (tolerating two simultaneous full-site outages plus an additional drive failure with zero-WAN single-drive repair), our exact minimal-circuit solver extended byte-aligned $\mathrm{GF}(256)[0\text{x}11\text{b}]$ coverage to $n = 16$ (13,920/13,920 circuits) and verified $n = 32$ in $\mathrm{GF}(2048)$ and $\mathrm{GF}(65536)$ (121,024/121,024 circuits).

| $n$ | $T_{4 \times n}(1,1,1)$ char-2 min / verified | BDG25 Thm 11 | $T_{4 \times n}(1,1,2)$ verified (Frob-sq) | $T_{4 \times n}(2,1,1)$ 2-site tolerant (exact circuits) |
| :-: | :-- | :-: | :-- | :-- |
| 3 | **GF(16)** (`NEW-EXACT`, transpose `3x4`) | GF(64) | **GF(16)** (`NEW-EXACT`, transpose `3x4`) | degenerate ($K=3$, fits GF(16)) |
| 4 | **GF(16)** (`NEW-EXACT`, 204 cyc) | GF(64) | **GF(64)** (`NEW-GF256`, 9,552/9,552 GE) | **GF(16)** (`NEW-GF256`, 120 circuits) |
| 6 | **GF(64)** (`NEW-GF256`, 6,552 cyc) | GF(512) | **GF(256)** (`NEW-GF256`, 50,000 GE + 7,680 Eul) | **GF(64)** (`NEW-GF256`, 540 circuits) |
| 8 | **GF(64)** (`NEW-EXACT`, $t(5)=7$, 6,552 cyc) | GF(512) | **GF(512)** (`NEW-GF65536`, 54,180 Eul) | **GF(64)** (`NEW-GF256`, 1,456 circuits) |
| 10 | **GF(256)** (`NEW-GF256`, 145,200 cyc) | GF(4096) | open ($> \mathrm{GF}(1024)$) | **GF(64)** (`NEW-GF256`, 3,060 circuits) |
| 12 | **GF(256)** (`NEW-GF256`, 145,200 cyc) | GF(4096) | open | **GF(128)** / **GF(256)[0x11b]** (`NEW-GF256`, 5,544 circuits) |
| 16 | **GF(256)** (`NEW-GF256`, 145,200 cyc) | GF(4096) | open | **GF(256)[0x11b]** (`NEW-GF256`, 13,920 circuits) |
| 20 | **GF(1024)** (`NEW-GF65536`, 2,711,136 cyc) | GF(32768) | open | **GF(512)** (`NEW-GF65536`, 28,120 circuits) |
| 24 | **GF(1024)** (`NEW-GF65536`, 2,711,136 cyc) | GF(32768) | open | **GF(1024)** (`NEW-GF65536`, 49,680 circuits) |
| 32 | **GF(1024)** (`NEW-GF65536`, 2,711,136 cyc) | GF(32768) | open | **GF(2048)** / **GF(65536)** (`NEW-GF65536`, 121,024 circuits) |

### Table 4: 5-site grids $T_{5 \times n}(1, 1, 1)$ and 2-site-tolerant $T_{5 \times n}(2, 1, 1)$

| $n$ | $T_{5 \times n}(1,1,1)$ char-2 verified | BDG25 Thm 11 | $T_{5 \times n}(2,1,1)$ 2-site tolerant (exact circuits) |
| :-: | :-- | :-: | :-- |
| 3 | **GF(16)** (`NEW-EXACT`, transpose `3x5`, 90 cyc) | GF(256) | fits GF(128) |
| 4 | **GF(64)** (`NEW-GF256`, 660 cyc) | GF(256) | **GF(128)** / **GF(256)[0x11b]** (`NEW-GF256`, 2,940 circuits) |
| 6 | **GF(256)** (`NEW-GF256`, 15,390 cyc) | GF(4096) | **GF(1024)** (`NEW-GF65536`, 34,950 circuits) |
| 8 | **GF(512)** (`NEW-GF65536`, 109,480 cyc) | GF(4096) | **GF(65536)[0x1100b]** (`NEW-GF65536`, 154,840 circuits) |
| 10 | **GF(1024)** (`NEW-GF65536`, 446,130 cyc) | GF(65536) | **GF(65536)[0x1100b]** (`NEW-GF65536`, 454,050 circuits) |
| 12 | **GF(1024)** (`NEW-GF65536`, 1,332,540 cyc) | GF(65536) | **GF(65536)[0x1100b]** (`NEW-GF65536`, 1,056,660 circuits) |
| 16 | **GF(4096)** (`NEW-GF65536`, 6,979,920 cyc) | GF(65536) | **GF(65536)[0x1100b]** (`NEW-GF65536`, 3,831,600 circuits) |
| 20 | **GF(65536)** (`NEW-GF65536`, 24,140,260 cyc; analytic $U_6$ UB `GF(2^{15})`) | GF(1048576) | open |
| 24 | **GF(65536)** (`NEW-GF65536`, 65,155,320 cyc; analytic $U_6$ UB `GF(2^{15})`) | GF(1048576) | open |

## C99 GF(256) multi-site MR-grid codec and hardware benchmarks

The C99 codec (`mr_grid_gf256_codec.h`, `mr_grid_gf256_codec.c`) implements in-grid systematic encoding and erasure decoding over $\mathrm{GF}(256)$ modulo the AES/GFNI polynomial `0x11b` with no external dependencies under the MIT license.

### Architecture and verification summary

1. Built-in verified presets (30 operator topologies): 3-site $T_{3 \times n}(1, 1, 1)$ for $n \in \{4, 6, 8, 10, 12, 16, 20, 24, 32\}$ (supports all $n \in [3, 40]$ via the verified Edel-Bierbrauer 40-cap), 3-site $T_{3 \times n}(1, 1, 2)$ for $n \in \{4, 6, 8, 10, 12, 16, 17\}$ (Norm-One family in `0x11b`), 4-site $T_{4 \times n}(1, 1, 1)$ for $n \in \{4, 6, 8, 10, 12, 16\}$, 2-site-tolerant 4-site $T_{4 \times n}(2, 1, 1)$ for $n \in \{4, 6, 8, 10, 12, 16\}$, and 5-site $T_{5 \times n}(1, 1, 1)$ for $n \in \{4, 6\}$.
2. Single-pass L1-tiled systematic encoding: every user data chunk is streamed once per 4 KiB tile to accumulate intra-site row XORs, cross-site column parities (XOR for $a=1$, Vandermonde MDS for $a=2$), and $h$ effective global syndromes, followed by an $h \times h$ solve for the $h$ interior global parity cells and $O(m)$ corner parity computation.
3. Universal three-stage erasure decoder: Stage 1 repairs single-drive intra-site failures using pure local row XOR with zero WAN reads; Stage 2 peels surviving single-erasure rows and up to $a$-erasure columns (including 2-site Vandermonde MDS column recovery for $a=2$); Stage 3 solves any remaining cross-site core ($\beta_1 \le h$) via exact $\mathrm{GF}(256)[0\text{x}11\text{b}]$ Gauss-Jordan inversion and returns `MR_GRID_ERR_UNRECOVERABLE` on patterns exceeding the topology's MR capacity.
4. Bit-exact verification (`test_and_bench_codec.c`): all 30 presets passed 3,145 encode, every-single-drive zero-WAN repair, full 1-site and 2-site outage, catastrophic site-plus-$(h+1)$-drive core repair, random maximal $\beta_1 = h$ pattern, and unrecoverable negative-control checks on an unaligned 4,117-byte chunk size with 0 failures on both Apple M4 Pro (clang `-O3 -Wall -Wextra -Werror`) and Zen 5 (gcc `-O3 -mgfni -mavx512f -mavx512bw -mavx512vl -Wall -Wextra -Werror`).

### Measured hardware throughput (1 MiB chunks, anti-DSE rotating stripes)

Every measurement pre-allocated and warmed two rotating stripe sets per thread outside the timer, mutated a data byte on every repetition, and folded outputs into a `volatile uint64_t` sink (producing identical checksum `0x000000000000006b` on both architectures). Encode rates report logical user data GB/s; local repair reports rebuilt GB/s and intra-site peer read GB/s (zero WAN); global MR repair reports rebuilt GB/s across a cross-site 4-cycle ($a=1$) or $K_{3,2}$ ($a=2$) core.

| Topology | Data $K/N$ (OH) | M4 Pro NEON Enc 1T | M4 Pro NEON Enc 10T | M4 Pro LocRep 1T (out / rd) | M4 Pro GlobMR 1T | Zen 5 GFNI Enc 1T | Zen 5 GFNI Enc 4T | Zen 5 LocRep 1T (out / rd) | Zen 5 GlobMR 1T |
| :-- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `T_{3x12}(1,1,1)` | 21/36 (1.714x) | 8.36 GB/s | 58.26 GB/s | 4.85 / 53.31 GB/s | 2.17 GB/s | 9.06 GB/s | 23.16 GB/s | 1.68 / 18.48 GB/s | 1.38 GB/s |
| `T_{3x12}(1,1,2)` | 20/36 (1.800x) | 7.06 GB/s | 43.14 GB/s | 4.85 / 53.30 GB/s | 1.75 GB/s | 6.47 GB/s | 14.55 GB/s | 2.18 / 24.00 GB/s | 1.57 GB/s |
| `T_{3x16}(1,1,1)` | 29/48 (1.655x) | 8.34 GB/s | 51.26 GB/s | 3.58 / 53.75 GB/s | 1.65 GB/s | 7.09 GB/s | 23.05 GB/s | 1.03 / 15.39 GB/s | 0.71 GB/s |
| `T_{3x32}(1,1,1)` | 61/96 (1.574x) | 8.07 GB/s | 50.21 GB/s | 0.79 / 24.55 GB/s | 0.79 GB/s | 4.06 GB/s | 13.00 GB/s | 0.25 / 7.86 GB/s | 0.26 GB/s |
| `T_{4x12}(1,1,1)` | 32/48 (1.500x) | 9.19 GB/s | 61.23 GB/s | 4.87 / 53.62 GB/s | 1.68 GB/s | 2.58 GB/s | 12.62 GB/s | 1.47 / 16.13 GB/s | 0.90 GB/s |
| `T_{4x12}(2,1,1)` | 21/48 (2.286x) | 5.51 GB/s | 36.04 GB/s | 4.91 / 54.06 GB/s | 1.75 GB/s | 3.80 GB/s | 17.36 GB/s | 1.21 / 13.29 GB/s | 1.33 GB/s |
| `T_{4x16}(2,1,1)` | 29/64 (2.207x) | 5.58 GB/s | 36.24 GB/s | 3.60 / 54.05 GB/s | 1.33 GB/s | 5.28 GB/s | 12.17 GB/s | 0.77 / 11.53 GB/s | 0.98 GB/s |

## Artifact inventory

Atlas deliverables in `verifiers/mr_grid/atlas/`:

- `atlas_search.c`: multi-threaded characteristic-2 field-size search, exact non-existence prover, and deterministic cycle/core/circuit verifier.
- `atlas_precision.c`: direct full-matrix Gaussian elimination verifier for $T_{4 \times n}(1, 1, 2)$, fixed structured 5-row cycle verifier, Norm-One $\mathrm{GF}(4096)/\mathrm{GF}(65536)$ verifier, and large-$n$ $T_{4 \times n}(2, 1, 1)$ circuit solver.
- `mr_grid_field_atlas_receipt.json`: machine-readable receipt of all 94 mapped operator grid cells, exact verification counts, non-existence proofs, and prior-art attribution.
- `mr_grid_gf256_codec.h` and `mr_grid_gf256_codec.c`: zero-dependency MIT-licensed C99 $\mathrm{GF}(256)[0\text{x}11\text{b}]$ multi-site MR-grid codec (AVX-512+GFNI, ARM64 NEON, and portable scalar C99).
- `test_and_bench_codec.c`: exhaustive 30-preset bit-exact verification suite and anti-DSE hardware throughput benchmark driver.
- `codec_benchmark_receipt.json`: structured hardware benchmark and verification receipt for Apple M4 Pro and AMD EPYC 9355P (Zen 5).
- `MR_GRID_FIELD_ATLAS.md`: this atlas and engineering report.
