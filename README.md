# Storage Research

This repository contains three preprints by James Kurz on maximally recoverable grid codes and trace repair, together with their LaTeX sources, selected Lean 4 formalizations, and computational verification artifacts.

The formalizations cover selected algebraic arguments. The manuscripts also contain analytic proofs and computer-assisted results. The Lean and verifier directories describe the scope and requirements of each check.

Corrections and references to prior work are welcome.

## Verification Scope

Verification coverage varies by result:

| Layer | Scope | Requirements / Trust Boundary |
| :-- | :-- | :-- |
| **Analytic proofs** | Asymptotic constructions, polynomial-method lower bounds, and combinatorial reductions in the manuscripts | Mathematical review |
| **Pure-kernel Lean 4** | Selected algebraic lemmas, binomial degree-drop identities, Frobenius moment closures, Moore-tower bridges, and core linear trace-repair recovery theorems | Lean 4 kernel (`v4.37.1` / `v4.20.0`; see [`lean/README.md`](lean/README.md)) |
| **Reflective Lean 4** | Finite search evaluation and witness checks in `Brief10Bijection.lean` using `native_decide` | Lean 4 compiler and kernel (flagged in [`lean/formalization.yaml`](lean/formalization.yaml)) |
| **DRAT and exhaustive search** | Exhaustive C enumeration for $t(4) = 6$, $t(5) = 7$, $t(6) = 16$ (with archived JSON receipt for 21 historical $t(5)$ DRAT shards); compressed DRAT proofs and extension graphs for the $\mathrm{GF}(32)$ 7-column $h = 2$ exclusion; exhaustive $256^4$ search for norm-one $T_{3\times 17}(1,1,2)/\mathrm{GF}(256)$ | C/C++ compiler, `drat-trim` (optional replay), and reduction code in `verifiers/mr_grid/gf32_h2_exclusion/` |
| **C full-matrix Gaussian elimination** | Explicit MR grid witnesses across minimal erasure cores with positive and negative controls, plus the C99 $\mathrm{GF}(256)[0\text{x}11\text{b}]$ atlas codec test suite | C99/C11 compiler |
| **Buffer-isolated SIMD codecs** | Trace-repair encoders and decoders with AVX-512 GFNI, ARM64 NEON, and scalar C implementations checking recovery via SHA-256 digests | C11 compiler and target CPU |

Run the default verification suite (C verifiers, Python baseline/receipt checks, direct graph clique checks, and static Lean audit) from the repository root:

```bash
bash verifiers/verify_all.sh
```

Pass `--full` to also run the all-pair MR-LRC sweep and 16 MiB throughput benchmarks, or `--portable` to build SIMD binaries without `-march=native` (and with `-DP2_PORTABLE_SCALAR` for `bench_normone_68b.c`). On macOS without `libomp`, OpenMP builds automatically fall back to single-threaded execution. Live Lean builds and `drat-trim` replay run automatically when `lake`, `lean`, and `drat-trim` are on `PATH`, and are reported as skipped otherwise.

## Repository Layout

- [`CONTENTS.md`](CONTENTS.md): Catalog of the three preprints with PDFs, LaTeX sources, Zenodo DOIs, BibTeX links, and summaries.
- [`preprints/`](preprints/): Manuscript directories containing `paper.pdf`, `paper.tex`, conference versions (`isit2027.{pdf,tex}` where applicable), figure scripts, `CITATION.bib`, and build notes.
- [`lean/`](lean/): Lean 4 projects and [`lean/formalization.yaml`](lean/formalization.yaml), mapping each module, toolchain version, declaration count, and proof boundary.
- [`verifiers/`](verifiers/): C, C++, Python, and DRAT verification artifacts, JSON receipts, the 94-cell characteristic-2 MR-grid field-size atlas and C99 codec, and [`verifiers/verify_all.sh`](verifiers/verify_all.sh).
- [`history.md`](history.md): Changelog of manuscript splits, corrections, and Zenodo DOI records.

## Attribution and AI Assistance

- **Prior work and corrections:** Each manuscript cites prior constructions and lower bounds and separates them from new results. To report errors, omissions, or priority references, open an issue or write to `james@fil.org`.
- **AI assistance:** Large language models assisted with search tooling, Lean 4 proof engineering, C/SIMD implementation, and drafting under author direction and review. Each manuscript contains a detailed disclosure section. The author takes responsibility for all mathematical statements, proofs, and code.

## Versioning and Citation

All three preprints are published on Zenodo (Dec 21, 2026) with versioned DOIs: `001a` v2 ([`10.5281/zenodo.25502606`](https://doi.org/10.5281/zenodo.25502606), Concept DOI `10.5281/zenodo.25500823`), `001b` v2 ([`10.5281/zenodo.25501121`](https://doi.org/10.5281/zenodo.25501121), Concept DOI `10.5281/zenodo.25495424`), and `001c` v2 ([`10.5281/zenodo.25504008`](https://doi.org/10.5281/zenodo.25504008), Concept DOI `10.5281/zenodo.25495472`, v1 `10.5281/zenodo.25495473`; `paper.pdf` in this repo additionally adds the exact-optimality $P_1^* = 60$ / $67 \le \text{Total}_{\text{2-stage}} \le 68$ proof and live `vignesh07/rs-repair` $n = 20$ comparison ahead of Zenodo Version 3). See [`CONTENTS.md`](CONTENTS.md), [`history.md`](history.md), and each directory's `CITATION.bib`.

## Licensing by File Type

See [`LICENSE`](LICENSE) for the full file-type licensing map and license terms:

- Manuscripts, PDFs, LaTeX sources, static figures, and documentation (`*.md`, `*.bib`) are licensed under **CC BY 4.0**.
- Lean 4 proofs, C/C++/Python/shell source code, configuration/manifest files (`*.yaml`, `*.toml`, `*.log`), DRAT artifacts, and JSON receipts are licensed under the **MIT License**.
