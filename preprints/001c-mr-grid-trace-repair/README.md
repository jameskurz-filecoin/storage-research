# 001c: Zero-Migration Trace Repair for Multi-Site Maximally Recoverable Grid Codes and Wide-Stripe Reed-Solomon Arrays

- **Author:** James Kurz (Filecoin Foundation, `james@fil.org`)
- **Version:** Version 2 (December 2026)
- **Manuscripts:** [`paper.pdf`](paper.pdf) (26 pages, full version) | [`paper.tex`](paper.tex) | [`isit2027.pdf`](isit2027.pdf) (6 pages, ISIT 2027 5+1 page MR-grid cut) | [`isit2027.tex`](isit2027.tex)
- **DOI:** [`10.5281/zenodo.25504008`](https://doi.org/10.5281/zenodo.25504008) (Published Dec 21, 2026, Version 2; Version 1: `10.5281/zenodo.25495473`; Concept DOI for all versions: `10.5281/zenodo.25495472`; `paper.pdf` in this repository additionally includes the Kernel-Intersection Lower Bound Theorem proving exact global optimality $P_1^* = 60$b and $67 \le \text{Total}_{\text{2-stage}} \le 68$ across all 408 four-cycles, plus the live `vignesh07/rs-repair` $\mathrm{RS}(20,16)$ head-to-head comparison, ahead of Zenodo Version 3)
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
python3 verifiers/trace_repair/verify_normone_60b_independent.py
python3 verifiers/trace_repair/verify_lb_theorem.py
```

For `001c` (Version 2), the key executable verifiers under `verifiers/trace_repair/` are:

- `verifiers/trace_repair/verify_lb_theorem.py` (with `rs20_16_rsrepair_results.json`): standalone zero-import verifier checking the closed-form Kernel-Intersection Lower Bound Theorem ($\lceil (9n-34)/2 \rceil$ bits: exact global optimum $P_1^* = 60$b at $n=17$ and $51 + 16 = 67$b two-stage completed 4-cycle lower bound at $n=15$), zero-pruning exhaustive enumeration over all $\binom{25}{8} = 1{,}081{,}575$ ($n=17$) and $\binom{23}{8} = 490{,}314$ ($n=15$) rank profiles, tight `51`b `(15+2)`-column extension bounds, and bit-exact verification across all `20/20` nodes of the live `vignesh07/rs-repair` `sa3` (`85.40`b avg) + exhaustive `S_Y` (`83`b on `8..11`, combined `85.00`b avg, `88`b worst-node) $\mathrm{RS}(20,16)$ ISA-L Cauchy head-to-head receipt.
- `verifiers/trace_repair/verify_normone_60b_independent.py`: standalone zero-import verifier reconstructing $\mathrm{GF}(256)[\texttt{0x11d}]$, $H$, and $G$ ($H G^T = 0$); checks non-vacuous dual-column ranks, Phase-1-only span membership before Phase 2, full 4-cycle span membership, exhaustive `65,536` coset vectors (and `65,535` nonzero homogeneous subspace vectors) certifying the exact full-symbol remote minimum (`120`b) and Guruswami-Wootters-style $\mathbb{F}_2$-linear counting baseline bounds (`53`b P1 / `60`b two-stage Site-2-absorbed 4-cycle), and an order-`816` group of semilinear automorphisms partitioning all `1,632` `(4-cycle, target)` pairs into two orbits (`d=1` QR and `d=3` QNR, covering all `408` four-cycles).
- `verifiers/trace_repair/sweep_normone_all_8_orbits.py`: sweeps all `8` cyclic column-pair spacings plus direct completed-4-cycle objective optimization, producing `normone_all_8_orbits_receipt.json` (`60`b P1 / `68`b 4-cycle / `84`b incl. remote delivery, Site 1 = `0`b, local read = `120`b; flat 1:1 totals `180/240`b P1 and `188/240`b 4-cycle).
- `verifiers/trace_repair/bench_normone_68b.c`: buffer-isolated C11/ARM64 NEON (`vqtbl1q_u8`) and portable scalar C11 codec with FIPS 180-4 SHA-256 checksum verification and 1-bit WAN corruption negative controls across both independent semilinear orbits (`60`b P1 at `6.55` / `7.10 GB/s` and `68`b completed 4-cycle at `13.42` / `14.13 GB/s` at 10T NEON in `normone_68b_simd_receipt.json`, vs. `0.37` / `0.38 GB/s` P1 and `1.39` / `1.39 GB/s` 4-cycle portable scalar in `normone_68b_scalar_receipt.json`).
- `verifiers/trace_repair/bench_trace_repair_simd.c`: SHA-256 bit-exact split-slice trace-repair verification (AVX-512 GFNI, ARM64 NEON, and scalar C11) for $\mathrm{RS}(14,10)$, $\mathrm{RS}(16,12)$, $\mathrm{RS}(20,16)$, and $T_{3\times 12}(0,1,2)$.
- **Lean 4 (`v4.20.0`, pure kernel):** `lean/trace_repair_v420/TraceRepair.lean` (abstract `Fin m -> Bool` recovery core and separate $\mathrm{GF}(256)$ `BitVec 8` pairing identities; 39 declarations total, `0 sorry`, `0 native_decide`, pinned via `lean-toolchain`, recorded axiom log in `lean/trace_repair_v420/lean_trace_repair.log`). See [`lean/formalization.yaml`](../../lean/formalization.yaml).
