# 001a: An Unbounded Characteristic Gap for Maximally Recoverable Grid Codes

- **Author:** James Kurz (Filecoin Foundation, `james@fil.org`)
- **Manuscript:** [`paper.pdf`](paper.pdf) (23 pages) | [`paper.tex`](paper.tex)
- **DOI:** [`10.5281/zenodo.25509164`](https://doi.org/10.5281/zenodo.25509164) (Published Dec 22, 2026, Version 3; Version 2: `10.5281/zenodo.25502606`; Version 1: `10.5281/zenodo.25500824`; Concept DOI: `10.5281/zenodo.25500823`)
- **Citation:** [`CITATION.bib`](CITATION.bib)

## Rebuilding Figures and PDF

Regenerating figures requires Python 3.9+ with `numpy` and `matplotlib`. Compiling with `tectonic` may download LaTeX packages on the first run.

From this directory:

```bash
python3 figures/generate_paper1a_figures.py
tectonic paper.tex
```

With `pdflatex` (two passes) and a Type 3 font check (checking `pdffonts` exit status separately):

```bash
pdflatex -interaction=nonstopmode paper.tex && pdflatex -interaction=nonstopmode paper.tex
fonts_out="$(pdffonts paper.pdf)"
if printf '%s\n' "${fonts_out}" | grep -q "Type 3"; then
  echo "FAIL: Type 3 font detected" >&2
  exit 1
else
  echo "OK: 0 Type 3 fonts"
fi
```

## Formalizations and Verifiers

- **Lean 4 (`v4.37.1`, pure kernel):**
  - `lean/mr_grid_v437/StorageConjectures/MRGrid1ACore.lean` (34 public / 49 total theorems, `0 sorry`, `0 native_decide`): Lemma 3.1 base-$B$ digit-lifting induction, selected steps of Theorem 2 (falling-factorial/binomial degree drop and Newton finite-difference contradiction mod $p^s$), and Proposition A.1 maximal-arc obstruction.
  - `lean/mr_grid_v437/StorageConjectures/MRGridV2Theorems.lean` (42 public / 85 total theorems, `0 sorry`, `0 native_decide`): Theorem A.1 discrete Cauchy-Schwarz and shifted-quartic inequalities for unrestricted $T_{3 \times n}(1, 1, 2)$.
  - Build in a subshell from this directory: `(cd ../../lean/mr_grid_v437 && lake build StorageConjectures.MRGrid1ACore StorageConjectures.MRGridV2Theorems && lake env leanchecker StorageConjectures)`.
- **C full-matrix GE checks:** odd-characteristic witnesses over $\mathbb{F}_{257}$ and $\mathbb{F}_{29}$ are checked by `verifiers/mr_grid/verify_grid_constructions.c` via `bash ../../verifiers/verify_all.sh`.
- See [`lean/formalization.yaml`](../../lean/formalization.yaml) for the separation between mechanized lemmas and analytic manuscript proofs.
