# Storage Research

Coding theory, finite geometry, and trace-repair software artifacts motivated by multi-region cloud storage, wide-stripe erasure coding, and decentralized storage networks. Analytic theorems in the preprints are accompanied by selected pure-kernel Lean 4 lemmas, standalone Python and C finite-case verifiers, DRAT proofs, and companion C11 SIMD codecs with bit-exact SHA-256 checks (`bash verifiers/verify_all.sh`); see [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md) for per-theorem verification boundaries.

## Headline Results

- **Exact Bit-Level Trace-Repair Bandwidth (`001c`, repo v3):** Proves exact $\mathbb{F}_2$-linear repair optima on an infinite family of off-conic $[q+2, q-1]$ MDS codes on a Baer subline ($q = 2^s$, all $s \ge 3$) and on even-$s$ Norm-One Maximally Recoverable (MR) 2D grids $T_{3\times(2^s+1)}(1,1,2)/\mathbb{F}_{2^{2s}}$ (whose $q = 16^a$ MR family was introduced and proved in companion `001b`). An explicit trace-adjoint map $\Gamma$ attains $P_1^*(s) = (2s-1)2^{s-1}+s$ and $\mathrm{Total}^*(s) = (2s-1)2^{s-1}+3s$ (`60/68`b at $s=4$, `358/370`b at $s=6$, `1,928/1,944`b at $s=8$), beating optimal $\mathbb{F}_q$-subfield repair by $2^{s-1}-s$ bits (`4/26/120`b; e.g., `68`b vs. `72`b subfield-linear and `68`b vs. `120`b full-symbol at $s=4$).
- **Hyperbolic-Quadric Rigidity vs. Bivariate Delsarte LPs (`001c`):** When two helpers are excluded, Grassmann counting falls 1 bit short of $B_{\mathrm{unt}}^*(s)$. We recover that bit for all $s \ge 3$ via $Q^+(3,q)$ two-regulus rigidity, and verify (computer-assisted, $s \in \{3,4,5,6\}$) that our bivariate mixed-alphabet MacWilliams/Krawtchouk Delsarte LP (row-space, complementary null-space, and binary Griesmer constraints) leaves $B_{\mathrm{unt}}^*(s)-1$ feasible.
- **Direct-Helper Pull vs. Site-Aggregated Relay (`001c`):** Compares two cross-site WAN models on even-$s$ Norm-One MR grids: when remote sites run an intra-site linear aggregation relay, completed 4-cycle reconstruction at Site 0 needs only $6s$ bits (`24 / 36 / 48`b at $s = 4, 6, 8$); without cross-shard site aggregation, exact per-shard direct-helper repair requires $\mathrm{Total}^*(s) = (2s-1)2^{s-1}+3s$ bits (`68 / 370 / 1,944`b, reducing Site-0 reconstruction WAN by `43.3% / 51.1% / 52.4%` vs. the exact full-symbol minimum $2s(2^s-1) = 120 / 756 / 4{,}080$b, or `84/136`, `394/780`, `1,976/4,112`b when charging `+4s` delivery back to Site 1 to both sides).
- **Multi-Region MR Grid Field-Size Bounds and `GF(256)` Atlas (`001a` + `001b`):** Settles $q(m, n, 1, 1, 1) = n^{1+o(1)}$ for every fixed $m \ge 4$ over growing prime fields (extending Brakensiek–Dhar–Gopi's $m = 3$ result), proves an unbounded fixed-characteristic exponent gap as $m$ grows, and ships a 94-cell characteristic-2 MR-grid field-size atlas (45 exact minima) with a C99 `GF(256)` codec.
- **Shortened-RS Anchor Lower Bounds and Companion Codecs (`001c`):** Derives closed-form $(q, \ell, z)$ anchor lower bounds (`35 / 42 / 56 / 147 / 315` bits on `RS(14,10)`, `RS(16,12)`, `RS(20,16)`, `RS(32,28)`, `RS(64,60)`) without LP solvers, alongside companion Intel ISA-L Cauchy `RS(20,16)` repair schemes (`85.00`b average vs. `128`b, `-33.6%`) and C11 SIMD codecs tested with bit-exact SHA-256 checks.

## Preprints

| ID | Preprint Title | Primary Focus | Files | Archival Status & Zenodo DOI |
| :--- | :--- | :--- | :--- | :--- |
| **`001a`** | *An Unbounded Characteristic Gap for Maximally Recoverable Grid Codes* (23 pp.) | Settles $q(m,n,1,1,1)=n^{1+o(1)}$ for fixed $m \ge 4$ ($m = 3$ due to BDG) over growing primes; proves unbounded polynomial separation for fixed characteristic $p$; characteristic-free $h \ge 2$ bounds. | [PDF](preprints/001a-mr-grid-characteristic-gap/paper.pdf) · [LaTeX](preprints/001a-mr-grid-characteristic-gap/paper.tex) · [BibTeX](preprints/001a-mr-grid-characteristic-gap/CITATION.bib) | Archived v2: [`10.5281/zenodo.25502606`](https://doi.org/10.5281/zenodo.25502606) (Concept: `25500823`; abstract trimmed here for arXiv cap) |
| **`001b`** | *Characteristic-Two Maximally Recoverable Grid Codes over Small Fields* (22 pp. + 6 pp. ISIT) | TCSF equivalence ($t(4)=6$, DRAT $t(5)=7$, $t(6)=16$, $28 \le t(7) \le 34$), cycle-bisection tensors, quaternary $3h/4$ codes, $q = 16^a$ Norm-One MR family, $\mathrm{GF}(32)$ DRAT exclusion, 94-cell atlas + C99 codec. | [PDF](preprints/001b-mr-grid-char2-small-fields/paper.pdf) · [LaTeX](preprints/001b-mr-grid-char2-small-fields/paper.tex) · [ISIT](preprints/001b-mr-grid-char2-small-fields/isit2027.pdf) · [BibTeX](preprints/001b-mr-grid-char2-small-fields/CITATION.bib) · [Atlas](verifiers/mr_grid/atlas/MR_GRID_FIELD_ATLAS.md) | Archived v2: [`10.5281/zenodo.25501121`](https://doi.org/10.5281/zenodo.25501121) (Concept: `25495424`; companion `001c` citation synced in repo) |
| **`001c`** | *Exact Bit-Level Trace-Repair Bandwidth on a Baer Subline, with Applications to Multi-Site Maximally Recoverable Grid Codes* (28 pp. + 6 pp. ISIT) | Exact $\mathbb{F}_2$-linear optima ($P_1^*, B_{\mathrm{unt}}^*, \mathrm{Total}^*$), $2^{s-1}-s$ separation over $\mathbb{F}_q$, $Q^+(3,q)$ rigidity beating our bivariate mixed-alphabet Delsarte LP ($s \le 6$), even-$s$ MR dichotomy, $(q,\ell,z)$ anchor bounds, and $T_{3\times 12}(0,1,2)$ Baer bounds ($84 \le B_{\mathrm{lin}}^*(Z) \le 110$). | [PDF](preprints/001c-mr-grid-trace-repair/paper.pdf) · [LaTeX](preprints/001c-mr-grid-trace-repair/paper.tex) · [ISIT](preprints/001c-mr-grid-trace-repair/isit2027.pdf) · [BibTeX](preprints/001c-mr-grid-trace-repair/CITATION.bib) | Prepared repo v3 (ahead of Zenodo v3 archival); Concept: [`10.5281/zenodo.25495472`](https://doi.org/10.5281/zenodo.25495472); archived v2: `25504008` |

> **Companion Systems Artifacts:** C11 SIMD codecs (`bench_normone_68b.c`, `bench_trace_repair_simd.c`) and wide-stripe Intel ISA-L Cauchy `RS(20,16)` sweeps are included and tested in `verifiers/trace_repair/` ahead of a separate companion systems manuscript.

## Bounds Summary and Companion SIMD Receipts (Helper Scan vs. Rec. Output)

Helper scan bandwidth (input shard bytes read per second) and reconstructed output throughput (recovered shard bytes written per second) are reported separately from `verifiers/trace_repair/simd_trace_repair_receipt.json`, `normone_68b_zen5_gfni_receipt.json`, and `normone_68b_simd_receipt.json` (bit-exact SHA-256 checks on 16 MiB shards). All single-site RS rows are on Intel ISA-L Cauchy codes (the 52-bit Berman et al. scheme is on a different subspace-evaluated `RS(14,10)` code and is listed in Table 2 of `001c`).

| Code / Multi-Site Grid | Field | Full-Symbol Baseline | Exact / Anchor LB | Achieved Scheme | WAN Cut vs. Full-Symbol | Companion SIMD: Helper Scan / Rec. Output (Zen 5 GFNI \| M4 Pro NEON) |
| :--- | :--- | ---: | ---: | :--- | ---: | :--- |
| `RS(14,10)` (ISA-L Cauchy) | $\mathrm{GF}(256)$ | `80`b | `35`b (Thm. 4) | `50`b (`vignesh07/rs-repair`) / `51`b pos-0 (ours) | `-36.3%` (`51/80`) | `77.4` / `8.02 GB/s` (4T) \| `88.3` / `24.3 GB/s` (10T) |
| `RS(16,12)` (ISA-L Cauchy) | $\mathrm{GF}(256)$ | `96`b | `42`b (Thm. 4) | `57`b (`vignesh07/rs-repair`) / `59`b pos-0 (ours) / `60`b (Dinh et al.) | `-38.5%` (`59/96`) | `68.6` / `7.80 GB/s` (4T) \| `88.0` / `18.7 GB/s` (10T) |
| `RS(20,16)` (ISA-L Cauchy) | $\mathrm{GF}(256)$ | `128`b | `56`b (Thm. 4) | `83`b min / `85.00`b avg / `88`b max ($S_Y$+`sa3`) | `-33.6%` (`85/128`) | `78.4` / `5.82 GB/s` (4T) \| `82.9` / `12.2 GB/s` (10T) |
| `T_{3x17}(1,1,2)` Norm-One ($s=4$) | $\mathrm{GF}(256)$ | `120`b (Site-0 4C) | **`68`b exact** (`72`b $\mathbb{F}_q$) | **`68`b** 4C (`60`b P1; `24`b relay; `84/136` w/ S1 deliv.) | **`-43.3%`** (`-50.0%` P1) | `30.5–31.1` / `3.89–3.90 GB/s` (8T) \| `97.7–109.9` / `13.4–14.1 GB/s` (10T) |
| `T_{3x65}(1,1,2)` Norm-One ($s=6$) | $\mathrm{GF}(4096)$ | `756`b (Site-0 4C) | **`370`b exact** (`396`b $\mathbb{F}_q$) | **`370`b** 4C (`358`b P1; `36`b relay; `394/780` w/ S1 deliv.) | **`-51.1%`** (`-52.6%` P1) | Python basis decode `1,512/1,512` (`verify_infinite_normone.py`) |
| `T_{3x257}(1,1,2)` Norm-One ($s=8$) | $\mathrm{GF}(65536)$ | `4,080`b (Site-0 4C) | **`1,944`b exact** (`2,064`b $\mathbb{F}_q$) | **`1,944`b** 4C (`1,928`b P1; `48`b relay; `1,976/4,112` w/ S1) | **`-52.4%`** (`-52.7%` P1) | Python `32,896/32,896` rotations + 16 decodes (`verify_infinite_normone.py`) |
| `T_{3x12}(0,1,2)` MR-LRC | $\mathrm{GF}(256)$ | `168`b (2g) / `176`b | `84`b ($Z$) / `82`b (all) | `110`b uniform (S0/S1/S2; `16`b relay) | `-34.5%` (`110/168`) | `63.1` / `2.83 GB/s` (4T) \| `72.1` / `5.99 GB/s` (10T) |

## Quickstart Verification

Run the 8-stage deterministic verification suite (C full-matrix GE witnesses, exhaustive enumerations, 94-cell atlas codec, DRAT/graph clique checks, zero-import Python finite-case/certificate verifiers, Lean static audit, and C11 SIMD SHA-256 codecs):

```bash
bash verifiers/verify_all.sh
# Portable scalar build (omits -march=native):
bash verifiers/verify_all.sh --portable
# Extended benchmarks and all-pair MR-LRC sweeps:
bash verifiers/verify_all.sh --full
```

See [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md) for the theorem-to-verifier matrix, live-vs.-archived CI boundaries, and expected outputs, [`CONTENTS.md`](CONTENTS.md) for manuscript summaries, and [`history.md`](history.md) for release history.

## BibTeX Citation

<details>
<summary>Click to expand BibTeX entries for <code>001a</code>, <code>001b</code>, and <code>001c</code></summary>

```bibtex
@misc{kurz2026tracerepairmrgrid,
  author       = {Kurz, James},
  title        = {Exact Bit-Level Trace-Repair Bandwidth on a {Baer} Subline, with Applications to Multi-Site {Maximally Recoverable} Grid Codes},
  year         = {2026},
  month        = dec,
  version      = {v3-repo},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25495472},
  url          = {https://doi.org/10.5281/zenodo.25495472},
  note         = {Prepared repository Version 3 ahead of Zenodo v3 archival (Concept DOI 10.5281/zenodo.25495472; archived v2 DOI 10.5281/zenodo.25504008); repository: https://github.com/jameskurz-filecoin/storage-research}
}

@misc{kurz2026mrgridgap,
  author       = {Kurz, James},
  title        = {An Unbounded Characteristic Gap for {Maximally Recoverable} Grid Codes},
  year         = {2026},
  month        = dec,
  version      = {v2},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25502606},
  url          = {https://doi.org/10.5281/zenodo.25502606}
}

@misc{kurz2026mrgridchar2,
  author       = {Kurz, James},
  title        = {Characteristic-Two {Maximally Recoverable} Grid Codes over Small Fields},
  year         = {2026},
  month        = dec,
  version      = {v2},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25501121},
  url          = {https://doi.org/10.5281/zenodo.25501121}
}
```

</details>

## Attribution, AI Assistance, and Licensing

- **Prior work and corrections:** Each manuscript separates prior constructions and lower bounds from new results. To report errors, omissions, or priority references, open an issue or write to `james@fil.org`.
- **Verification and peer-review status:** Finite witnesses, computer-assisted bounds, selected Lean 4 algebraic lemmas, and C11 SIMD codecs are machine-checked by the scripts in `verifiers/` and `lean/`; the analytic proofs in the preprints are unrefereed and have not yet undergone peer review.
- **AI assistance:** Large language models assisted with verification tooling, Lean 4 proof engineering, C/SIMD implementation, and drafting under author direction and review. The author takes full responsibility for all mathematical statements, proofs, and code.
- **Licensing (see [`LICENSE`](LICENSE)):** Manuscripts, PDFs, LaTeX sources, figures, and documentation (`*.md`, `*.bib`) are **CC BY 4.0**; Lean 4 proofs, C/C++/Python/shell code, DRAT artifacts, and JSON receipts are **MIT Licensed**.
