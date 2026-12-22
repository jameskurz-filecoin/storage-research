# 001b: Characteristic-Two Maximally Recoverable Grid Codes over Small Fields

- **Author:** James Kurz (Filecoin Foundation, `james@fil.org`)
- **Manuscripts:** [`paper.pdf`](paper.pdf) (22 pages, full version) | [`paper.tex`](paper.tex) | [`isit2027.pdf`](isit2027.pdf) (6 pages, ISIT 2027 version) | [`isit2027.tex`](isit2027.tex)
- **DOI:** [`10.5281/zenodo.25509194`](https://doi.org/10.5281/zenodo.25509194) (Published Dec 22, 2026, Version 3; Version 2: `10.5281/zenodo.25501121`; Version 1: `10.5281/zenodo.25495425`; Concept DOI: `10.5281/zenodo.25495424`)
- **Citation:** [`CITATION.bib`](CITATION.bib)
- **94-Cell Atlas:** [`verifiers/mr_grid/atlas/MR_GRID_FIELD_ATLAS.md`](../../verifiers/mr_grid/atlas/MR_GRID_FIELD_ATLAS.md)

## Rebuilding Figures and PDFs

Regenerating figures requires Python 3.9+ with `numpy` and `matplotlib`. Compiling `isit2027.tex` requires the `IEEEtran` document class. Compiling with `tectonic` may download LaTeX packages on the first run.

From this directory:

```bash
python3 figures/generate_paper1_v2_figures.py
tectonic paper.tex
tectonic isit2027.tex
```

With `pdflatex` (two passes each):

```bash
pdflatex -interaction=nonstopmode paper.tex && pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode isit2027.tex && pdflatex -interaction=nonstopmode isit2027.tex
```

## Formalizations and Executable Verifiers

Run the verification suite from the repository root:

```bash
bash verifiers/verify_all.sh
```

For `001b`, `verify_all.sh` separates compiled executable checks, optional external proof replay, and archived receipts:

- **Compiled and executed on every run:**
  - `verifiers/mr_grid/verify_saved_witnesses.c`: full-matrix $H_E$ Gaussian elimination on 10 saved JSON witnesses (plus perturbation and `0x11b`-under-`0x11d` rigidity negative controls; see [`verifiers/README.md`](../../verifiers/README.md) for the per-row Table 6 mapping).
  - `verifiers/mr_grid/verify_t6_eq_16.c`: exhaustive enumeration proving $t(4) = 6$, $t(5) = 7$, and $t(6) = 16$ (192,098 base matchings, positive control $N = 16$, and 3,720-cycle size-16 witness).
  - `verifiers/mr_grid/verify_quaternary_and_norm_one.c`: norm-one $T_{3 \times 17}(1, 1, 2)/\mathrm{GF}(256)$ over `0x11d` and `0x11b` (142,936 rank-2 cores each), 1,048,575 exhaustive quaternary checks, 30,000 GE checks, and 4,000,000 extremal checks.
  - `verifiers/mr_grid/verify_grid_constructions.c`: $t(7) \ge 28$ witness (20,790 cycles), cycle-bisection $U_4, U_6, U_8$, exhaustive $256^4$ search confirming 0 extensions of $T_{3 \times 17}(1, 1, 2)/\mathrm{GF}(256)$, odd-prime witnesses, and non-Moore $T_{3 \times 6}(1, 1, 2)/\mathrm{GF}(32)$.
  - `verifiers/mr_grid/verify_m3_h6_N5.c`: 29,096,784 exhaustive Eulerian supports and 150,000 random GE checks for $T_{3\times 8}$ and $T_{3\times 16}$ at $h = 6$, plus the $K_{2,8}$ negative control at $h = 7$.
  - `verifiers/mr_grid/atlas/test_and_bench_codec.c`: 30-preset C99 $\mathrm{GF}(256)[0\text{x}11\text{b}]$ codec test suite (3,145 checks).
  - `verifiers/mr_grid/gf32_h2_exclusion/`: SHA-256 digest checks, direct clique checks across the three compressed extension graphs (ruling out 7-column $T_{3\times 7}(1,1,2)/\mathrm{GF}(32)$), and 5,404-core verification of `q64_affine_n8.json`.
- **Optional external proof replay (runs if installed on `PATH`, reported as skipped otherwise):**
  - `drat-trim` replay of `verifiers/mr_grid/gf32_h2_exclusion/edges{3,4,5}.drat.gz`.
  - Lean 4.37.1 build and kernel replay (`lake build && lake env leanchecker StorageConjectures`) across the 8 modules in `lean/mr_grid_v437/`. See [`lean/formalization.yaml`](../../lean/formalization.yaml).
- **Archived receipts (not replayed directly):**
  - `verifiers/mr_grid/data/t5_eq_7_drat_receipt.json` (records 21 historical DRAT shards for $t(5) = 7$; `verify_t6_eq_16.c` independently re-verifies $t(5) = 7$ exhaustively).
  - `verifiers/mr_grid/gf32_h2_exclusion/{census.cpp,independent.cpp}` (C++17 sources for regenerating the extension graphs and independent 4-clique census).
