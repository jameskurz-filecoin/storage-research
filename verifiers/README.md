# Executable Verifiers

This directory contains C, C++, Python, and DRAT verification artifacts for preprints `001a`, `001b`, and `001c`. Binaries are compiled into a temporary directory removed on exit.

## Running the Verification Suite

From the repository root:

```bash
# Default checks (C GE witnesses, exhaustive enumerations, atlas codec tests,
# direct graph clique checks, GF(64) witness, trace-repair baselines, 1 MiB SIMD SHA-256)
bash verifiers/verify_all.sh

# Extended checks (adds all-pair MR-LRC sweep and 16 MiB throughput benchmarks)
bash verifiers/verify_all.sh --full

# Portable SIMD build (omits -march=native)
bash verifiers/verify_all.sh --portable
```

The final summary distinguishes passed stages from optional external checks skipped because `lake`, `lean`, or `drat-trim` are not on `PATH`. Python assertions must remain enabled (do not run with `python3 -O` or `PYTHONOPTIMIZE`). On macOS, default Apple Clang lacks `-fopenmp`, so OpenMP-annotated C verifiers automatically fall back to single-threaded builds (Linux GCC compiles them with native OpenMP).

## Directory Layout

- `verify_all.sh`: 8-stage verification driver.
- `mr_grid/`:
  - `verify_saved_witnesses.c`: Full-matrix $H_E$ Gaussian elimination on 10 saved JSON witnesses (plus perturbation and `0x11b`-under-`0x11d` field-representation rigidity negative controls).
  - `verify_t6_eq_16.c`: Exhaustive C enumeration proving $t(4) = 6$, $t(5) = 7$, and $t(6) = 16$, with positive control ($N = 16$) and 3,720-cycle size-16 witness. Note: `data/t5_eq_7_drat_receipt.json` is an archived receipt recording 21 historical DRAT checks; the raw $t(5)$ `.drat` files are not stored in this repository, while `verify_t6_eq_16.c` independently re-verifies $t(5) = 7$ exhaustively.
  - `verify_quaternary_and_norm_one.c`: Norm-one $T_{3\times 17}(1,1,2)/\mathrm{GF}(256)$ over `0x11d` and `0x11b` (142,936 rank-2 cores each), 1,048,575 exhaustive quaternary checks, 30,000 GE checks, and 4,000,000 extremal checks.
  - `verify_grid_constructions.c`: $t(7) \ge 28$ witness (20,790 cycles), cycle-bisection $U_4, U_6, U_8$, exhaustive $256^4$ search (reduced to 12,752,041 filtered candidate pairs) confirming 0 extensions of $T_{3\times 17}(1,1,2)/\mathrm{GF}(256)$, odd-prime $\mathbb{F}_{257}$ and $\mathbb{F}_{29}$ witnesses, and non-Moore $T_{3\times 6}(1,1,2)/\mathrm{GF}(32)$.
  - `verify_m3_h6_N5.c`: Exhaustive Eulerian verification of $T_{3\times 8}(1,1,6)/\mathrm{GF}(2^{15})$ (16,380 supports) and $T_{3\times 16}(1,1,6)/\mathrm{GF}(2^{20})$ (29,096,784 supports + 50,000 random GE checks) plus the $K_{2,8}$ rank-drop negative control at $h = 7$.
  - `data/`: JSON witness arrays and verification receipts (`v2_witnesses.json`, `v2_breakthrough_receipts.json`, `t5_eq_7_drat_receipt.json`, `t6_eq_16_receipt.json`, `witnesses_extra.json`, `m3_h6_N5_receipt.json`, and 5 `sol_*.json` files).
  - `atlas/`: 94-cell characteristic-2 MR-grid field-size atlas (`MR_GRID_FIELD_ATLAS.md`, `mr_grid_field_atlas_receipt.json`, `codec_benchmark_receipt.json`), search/precision C sources (`atlas_search.c`, `atlas_precision.c`), and the C99 $\mathrm{GF}(256)[0\text{x}11\text{b}]$ codec (`mr_grid_gf256_codec.h`, `mr_grid_gf256_codec.c`, `test_and_bench_codec.c`, 30 presets / 3,145 checks).
  - `gf32_h2_exclusion/`: Compressed extension graphs and DRAT proofs (`edges{3,4,5}.{txt,drat}.gz`), receipts (`drat.json`, `independent.json`), explicit $\mathrm{GF}(64)$ width-8 witness (`q64_affine_n8.json`), and C++/Python checkers (`census.cpp`, `independent.cpp`, `certify.py`). The $\mathrm{GF}(32)$ proof directly rules out 7 columns (and hence 8 columns). Replay DRAT proofs directly with `python3 verifiers/mr_grid/gf32_h2_exclusion/certify.py --replay /path/to/drat-trim`.
- `trace_repair/`:
  - `verify_infinite_normone.py`: Standalone zero-import Python verifier for `001c` v3 Theorems 1, 2, and 3 and Propositions 3.1 and 4.1: exhaustive adjoint identity for $s \in \{3,4,5,6\}$, $Q^+(3,q)$ degree-$\le 2$ character-sum bound, bivariate mixed-alphabet support-enumerator Delsarte LP feasibility ($A_{i,j}$, complementary $C_{i,j}$ of distance $\ge 4$, ordered-support integrality, flattened binary Griesmer bounds), even-$s$ MR dichotomy ($142{,}936$ rank-2 cores at $s=4$, $249{,}984$ triples at $s=6$, exhaustive $0/3{,}782$ + tower-field rank-7 certificate at $s=3$), endpoint-inclusive Site-0 full-symbol baseline ranks (`21/21`, `69/69`, `261/261`), $33{,}012$ generalized-$(s,k)$ pairs, and Möbius pullback $U \leftrightarrow \mathbb{P}^1(\mathbb{F}_q)$.
  - `verify_anchor_and_mrlrc.py` (with `mrlrc_t3x12_uniform_110b_witnesses.json`): Standalone zero-import Python verifier for `001c` v3 Theorems 4 and 5: $(q,\ell,z)$ anchor bounds (`35/42/56/147/315`b, `52/52` regression checks), all $4{,}112$ Baer $\mathbb{F}_{16}$-sublines, all $1{,}820$ $12$-tag sets, $79$b universal LB, exhaustive $\mathrm{Aut}(Z)$-orbit elimination (`418,652` and `8,679,535` candidates $\to 82/84$b LBs), and uniform `110/110/110`b MR-LRC witnesses (`66/66` pairs per site, $3\times 248 = 744$ binary basis codewords).
  - `verify_lb_theorem.py` (with `rs20_16_rsrepair_results.json`): Standalone zero-import Python verifier certifying the closed-form Kernel-Intersection Lower Bound Theorem ($\lceil (9n-34)/2 \rceil$ bits: exact global optimum $P_1^* = 60$b at $n=17$ and $51 + 16 = 67$b two-stage Site-2-absorbed 4-cycle lower bound at $n=15$), zero-pruning exhaustive enumeration over all $1{,}081{,}575$ ($n=17$) and $490{,}314$ ($n=15$) rank profiles, tight `51`b `(15+2)`-column extension bounds, and bit-exact 20-node verification of the live `vignesh07/rs-repair` `sa3` (`85.40`b avg) + exhaustive $S_Y$ (`83`b on `8..11`; combined `85.00`b avg, `88`b worst-node) $\mathrm{RS}(20,16)$ ISA-L Cauchy head-to-head table.
  - `verify_normone_60b_independent.py`: Standalone zero-import Python verifier reconstructing $\mathrm{GF}(256)[\texttt{0x11d}]$, $H$, and $G$ ($H G^T = 0$) for norm-one $T_{3\times 17}(1,1,2)$; verifies non-vacuous dual-column ranks, Phase-1-only span membership (`60`b, Site 1 = `0`b, Site 2 = `60`b), completed 4-cycle span membership (`68`b, `+8`b Phase-2 extension; `84`b including `16`b remote delivery), exhaustive check over all `65,536` coset vectors (and `65,535` nonzero homogeneous subspace vectors) certifying the exact full-symbol remote minimum (`120`b) and $\mathbb{F}_2$-linear counting baseline bounds (`53`b single-target P1, `60`b two-stage Site-2-absorbed 4-cycle), and an order-816 group of semilinear automorphisms partitioning all 1,632 `(4-cycle, target)` pairs (408 four-cycles) into 2 independent orbits (`d=1` QR and `d=3` QNR).
  - `sweep_normone_all_8_orbits.py` and `gen_normone_68b_header.py`: Sweeps all 8 cyclic column-pair spacings (2 semilinear orbits) and direct completed-4-cycle objective search to generate `normone_all_8_orbits_receipt.json` and the C lookup header `bench_normone_68b_tables.h`.
  - `bench_normone_68b.c` and `bench_normone_68b_tables.h`: Buffer-isolated C11/SIMD (AVX-512 GFNI, ARM64 NEON `vqtbl1q_u8`, and `-DP2_PORTABLE_SCALAR` scalar C11) codec with FIPS 180-4 SHA-256 checksum verification and 1-bit WAN corruption negative controls for 60b P1 and 68b completed 4-cycle recovery across both semilinear orbits (`d=1` QR, `d=3` QNR), emitting `normone_68b_simd_receipt.json` (native NEON), `normone_68b_zen5_gfni_receipt.json` (AVX-512 GFNI `VGF2P8AFFINEQB` Split-Slice), and `normone_68b_scalar_receipt.json` (portable scalar C11).
  - `verify_exact_baselines_and_pairs.py` (with supporting modules `rs_trace_repair_optimizer.py`, `mr_grid_trace_repair.py`, `optimality_push.py`): Exact binary-rank verification of full-symbol remote baselines (120b 2-global, 128b 1-global reference), gateway minima (8b / 24b), and all-Site-0-pair MR-LRC sweeps on $T_{3\times n}(0,1,2)$.
  - `bench_trace_repair_simd.c` and `bench_trace_repair_simd_tables.h`: Split-slice trace-repair codec with AVX-512 GFNI, ARM64 NEON, and scalar C implementations checking SHA-256 bit-exact recovery across RS(14,10), RS(16,12), RS(20,16), and MR-LRC $T_{3\times 12}(0,1,2)$.
  - `bench_c22_stateful_89b.c`: Archived Version 1 buffer-isolated 86b/89b 4-cycle verifier retained for `--full` compatibility with `verify_exact_baselines_and_pairs.py` and `knockout2_stateful_and_exact_baselines.json` (superseded in Version 2 by `bench_normone_68b.c`).
  - Structured JSON receipts (`rs20_16_rsrepair_results.json`, `normone_all_8_orbits_receipt.json`, `normone_68b_simd_receipt.json`, `normone_68b_zen5_gfni_receipt.json`, `normone_68b_scalar_receipt.json`, `optimality_push_results.json`, `rs_trace_results.json`, `mr_grid_trace_results.json`, `simd_trace_repair_receipt.json`, `knockout2_stateful_and_exact_baselines.json`).

## Paper 001b Table 6 Witness Mapping

Paper `001b` Table 6 lists 13 explicit characteristic-2 witnesses. The table below maps each row to its witness source, field polynomial, construction, checker program, and checked core/cycle count. (`verify_saved_witnesses.c` also checks 3 additional archived intermediate witnesses: $T_{3\times 23}/\mathrm{GF}(128)$, $T_{3\times 36}/\mathrm{GF}(256)$, and $T_{4\times 12}/\mathrm{GF}(256)$.)

| Table 6 Row | Field / Poly | Construction | Witness Source | Checker Program | Checked Cores / Cycles |
| :-- | :-- | :-- | :-- | :-- | --: |
| $T_{3\times 6}(1,1,1)$ | $\mathrm{GF}(16)$ [`0x13`] | $\mathrm{AG}(2,4)$ hyperoval | `data/sol_t3x6_gf16.json` | `verify_saved_witnesses.c` | 165 cycles |
| $T_{3\times 12}(1,1,1)$ | $\mathrm{GF}(64)$ [`0x43`] | $\mathrm{AG}(3,4)$ cap | `data/sol_t3x12_gf64.json` | `verify_saved_witnesses.c` | 1,518 cycles |
| $T_{3\times 16}(1,1,1)$ | $\mathrm{GF}(64)$ [`0x43`] | $\mathrm{AG}(3,4)$ 16-cap | `data/witnesses_extra.json` | `verify_saved_witnesses.c` & `verify_t6_eq_16.c` | 3,720 cycles |
| $T_{3\times 28}(1,1,1)$ | $\mathrm{GF}(128)$ [`0x89`] | Size-28 TCSF | `data/v2_witnesses.json` | `verify_grid_constructions.c` | 20,790 cycles |
| $T_{3\times 40}(1,1,1)$ | $\mathrm{GF}(256)$ [`0x11d`] | Edel-Bierbrauer 40-cap | `data/witnesses_extra.json` | `verify_saved_witnesses.c` | 61,620 cycles |
| $T_{4\times 16}(1,1,1)$ | $\mathrm{GF}(256)$ [`0x11d`] | Cycle-bisection $U_4$ | `data/witnesses_extra.json` | `verify_saved_witnesses.c` & `verify_grid_constructions.c` | 145,200 cycles |
| $T_{5\times 12}(1,1,1)$ | $\mathrm{GF}(1024)$ [`0x409`] | Structured 5-row | `data/witnesses_extra.json` | `verify_saved_witnesses.c` | 1,332,540 cycles |
| $T_{6\times 4}(1,1,1)$ | $\mathrm{GF}(64)$ [`0x43`] | Cycle-bisection $U_6$ | Generated in C | `verify_grid_constructions.c` | 1,650 cycles |
| $T_{8\times 4}(1,1,1)$ | $\mathrm{GF}(256)$ [`0x11d`] | Cycle-bisection $U_8$ | Generated in C | `verify_grid_constructions.c` | 6,552 cycles |
| $T_{3\times 6}(1,1,2)$ | $\mathrm{GF}(32)$ [`0x25`] | Non-Moore companion | Generated in C | `verify_grid_constructions.c` | 1,245 rank-2 (1,410 tot.) |
| $T_{3\times 8}(1,1,2)$ | $\mathrm{GF}(64)$ [`0x43`] | Affine commuting witness | `gf32_h2_exclusion/q64_affine_n8.json` | `verify_all.sh` (Stage 6) | 4,984 rank-2 (5,404 tot.) |
| $T_{3\times 12}(1,1,2)$ | $\mathrm{GF}(256)$ [`0x11d`, `0x11b`] | Norm-one prefix (in `verify_quaternary_and_norm_one.c`) & Frobenius-squared (`verify_saved_witnesses.c`) | `data/sol_t3x12_h2_frob_gf256.json` + `data/witnesses_extra.json` | `verify_saved_witnesses.c` & `verify_quaternary_and_norm_one.c` | 31,416 rank-2 (32,934 tot.) |
| $T_{3\times 17}(1,1,2)$ | $\mathrm{GF}(256)$ [`0x11d`, `0x11b`] | Norm-one subgroup $U$ | Generated in C | `verify_quaternary_and_norm_one.c` & `verify_grid_constructions.c` | 142,936 rank-2 (147,424 tot.) |

## Requirements

- C99/C11 compiler (`cc`, `clang`, or `gcc`) with POSIX threads (`-pthread`)
- Python 3.9+ (standard library only for `verify_all.sh`; `numpy` and `matplotlib` only if regenerating PDF/PNG figures)
- Optional: `lake` / `lean` (`elan`) for live Lean 4 builds and `leanchecker` replay; `drat-trim` for live DRAT proof replay; `g++` (C++17) for rebuilding `census.cpp` / `independent.cpp`
