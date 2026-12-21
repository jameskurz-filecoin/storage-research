# 001c: Zero-Migration Trace Repair for Multi-Site Maximally Recoverable Grid Codes and Wide-Stripe Reed-Solomon Arrays

- **Author:** James Kurz (Filecoin Foundation, `james@fil.org`)
- **Manuscripts:** [`paper.pdf`](paper.pdf) (21 pages, full version) | [`paper.tex`](paper.tex) | [`isit2027.pdf`](isit2027.pdf) (6 pages, ISIT 2027 version) | [`isit2027.tex`](isit2027.tex)
- **DOI:** [`10.5281/zenodo.25495473`](https://doi.org/10.5281/zenodo.25495473) (Published Dec 21, 2026)
- **Citation:** [`CITATION.bib`](CITATION.bib)

## Rebuilding Figures and PDFs

Regenerating figures requires Python 3.9+ with `numpy` and `matplotlib`. Compiling `isit2027.tex` requires the `IEEEtran` document class. Compiling with `tectonic` may download LaTeX packages on the first run.

From this directory:

```bash
python3 figures/generate_figures.py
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

For `001c`, this runs:

- `verifiers/trace_repair/verify_exact_baselines_and_pairs.py`: binary-rank checks for exact full-symbol remote baselines (120b 2-global, 128b 1-global), exact in-site gateway minima (8b single-target, 24b completed 4-cycle), and $+8$-bit optimality for the fixed 78-bit first-phase transcript and 15 surviving local symbols (rank $198 \to 206$). Passing `--full` to `verify_all.sh` additionally runs the all-pair MR-LRC sweep and 16 MiB benchmarks.
- `verifiers/trace_repair/bench_trace_repair_simd.c`: SHA-256 bit-exact split-slice trace-repair verification (AVX-512 GFNI, ARM64 NEON, and scalar C implementations) across 5 schemes ($\mathrm{RS}(14,10)$, $\mathrm{RS}(16,12)$, $\mathrm{RS}(20,16)$, $T_{3\times 12}(0,1,2)$, and norm-one $T_{3\times 17}(1,1,2)$).
- `verifiers/trace_repair/bench_c22_stateful_89b.c`: buffer-isolated 86-bit joint (additional 8 bits optimal for the fixed 78-bit Phase-1 transcript and local side information) and 89-bit independent completed 4-cycle SHA-256 verification on $T_{3\times 17}(1,1,2)/\mathrm{GF}(256)$.
- **Lean 4 (`v4.20.0`, pure kernel):** `lean/trace_repair_v420/TraceRepair.lean` (7 substantive recovery and $\mathrm{GF}(256)$ field theorems; 39 declarations total, `0 sorry`, `0 native_decide`, pinned via `lean-toolchain`, recorded axiom log in `lean/trace_repair_v420/lean_trace_repair.log`). See [`lean/formalization.yaml`](../../lean/formalization.yaml).
