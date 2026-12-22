# Storage Research

Foundational coding theory, finite geometry, and zero-migration SIMD trace-repair codecs for **multi-region cloud storage and wide-stripe exabyte archives** (multi-AZ object stores such as AWS S3, Azure Storage, Google Colossus, Cloudflare R2, and Ceph/MinIO clusters, as well as decentralized storage networks). Analytic theorems in the manuscripts are accompanied by selected pure-kernel Lean 4 lemmas, standalone zero-import Python/C finite-case and theorem verifiers, DRAT proofs, and companion SHA-256-verified C11 SIMD codecs; see [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md) for exact per-theorem verification boundaries (`bash verifiers/verify_all.sh`).

## Headline Results

- **Exact Bit-Level Trace-Repair Optimality (`001c`, repo v3):** Proves exact $\mathbb{F}_2$-linear repair bandwidth for an infinite family of off-conic $[q+2, q-1]$ MDS codes on a Baer subline ($q = 2^s$, all $s \ge 3$) and every even-$s$ Norm-One Maximally Recoverable (MR) $2\text{D}$ grid $T_{3\times(2^s+1)}(1,1,2)/\mathbb{F}_{2^{2s}}$ (whose $q = 16^a$ MR family was introduced and proved in companion `001b`): $P_1^*(s) = (2s-1)2^{s-1}+s$ and $\mathrm{Total}^*(s) = (2s-1)2^{s-1}+3s$ (`60/68`b at $s=4$, `358/370`b at $s=6$, `1,928/1,944`b at $s=8$). Attained by a four-line trace-adjoint map $\Gamma$, beating optimal $\mathbb{F}_q$-subfield repair by $2^{s-1}-s$ bits (`4/26/120`b), while $Q^+(3,q)$ two-regulus rigidity closes the final bit that the complete mixed-alphabet support-enumerator Delsarte LP leaves open ($s \in \{3,4,5,6\}$).
- **Stateless Direct-Helper Pull vs.\ Stateful Site-Relay Cloud Law (`001c`):** Establishes the exact cross-region Site-0 reconstruction WAN boundary between stateless direct-helper pull ($\mathrm{Total}^*(s) = \Theta(s\cdot 2^s)$: `68 / 370 / 1,944` bits, cutting `-43.3% / -51.1% / -52.4%` vs.\ exact Site-0 full-symbol $2s(2^s-1) = 120 / 756 / 4{,}080$ bits; or `84 / 394 / 1,976` vs.\ `136 / 780 / 4,112` bits including `+4s` Site-1 delivery) and stateful site-aggregated relay ($6s = O(s)$: `24 / 36 / 48` bits) across wide-stripe architectures ($n = 17 \to 65 \to 257$).
- **Multi-Region MR Grid Field-Size Bounds & `GF(256)` Atlas (`001a` + `001b`):** Settles $q(m, n, 1, 1, 1) = n^{1+o(1)}$ outright for every fixed $m \ge 3$ (resolving Brakensiek--Dhar--Gopi's open question), proves an unbounded characteristic gap for binary cloud codecs, and ships a 94-cell characteristic-2 MR-grid field-size atlas (45 exact minima) + C99 `GF(256)` codec.
- **Zero-Migration Shortened-RS Bounds & Companion SIMD Codecs (`001c`):** Elementary closed-form anchor lower bounds (`35 / 42 / 56 / 147 / 315` bits on `RS(14,10)`, `RS(16,12)`, `RS(20,16)`, `RS(32,28)`, `RS(64,60)`) without LP solvers, paired with companion zero-migration schemes (`-33.6%` average WAN on deployed Intel ISA-L Cauchy `RS(20,16)`: `85.00` vs.\ `128` bits/byte) and SHA-256-verified C11 SIMD codecs (separating helper-scan bandwidth from reconstructed output throughput below).

## Flagship Trilogy

| ID | Preprint Title | Primary Focus | Files | Archival Status & Zenodo DOI |
| :--- | :--- | :--- | :--- | :--- |
| **`001a`** | *An Unbounded Characteristic Gap for Maximally Recoverable Grid Codes* (23 pp., v2) | Settles $q(m,n,1,1,1)=n^{1+o(1)}$ over growing primes; proves unbounded polynomial separation for fixed characteristic $p$; characteristic-free $h \ge 2$ bounds. | [PDF](preprints/001a-mr-grid-characteristic-gap/paper.pdf) · [LaTeX](preprints/001a-mr-grid-characteristic-gap/paper.tex) · [BibTeX](preprints/001a-mr-grid-characteristic-gap/CITATION.bib) | Archived v2: [`10.5281/zenodo.25502606`](https://doi.org/10.5281/zenodo.25502606) (Concept: `25500823`) |
| **`001b`** | *Characteristic-Two Maximally Recoverable Grid Codes over Small Fields* (22 pp. + 6 pp. ISIT, v2 + sync) | TCSF equivalence ($t(4)=6$, DRAT $t(5)=7$, $t(6)=16$, $28 \le t(7) \le 34$), cycle-bisection tensors, quaternary $3h/4$ codes, $q = 16^a$ Norm-One MR family, $\mathrm{GF}(32)$ DRAT exclusion, 94-cell atlas + C99 codec. | [PDF](preprints/001b-mr-grid-char2-small-fields/paper.pdf) · [ISIT](preprints/001b-mr-grid-char2-small-fields/isit2027.pdf) · [Atlas](verifiers/mr_grid/atlas/MR_GRID_FIELD_ATLAS.md) | Archived v2: [`10.5281/zenodo.25501121`](https://doi.org/10.5281/zenodo.25501121) (Concept: `25495424`) |
| **`001c`** | *Exact Bit-Level Trace-Repair Bandwidth on a Baer Subline, with Applications to Multi-Site Maximally Recoverable Grid Codes* (28 pp. + 6 pp. ISIT, repo v3) | Exact $\mathbb{F}_2$-linear optima ($P_1^*, B_{\mathrm{unt}}^*, \mathrm{Total}^*$), $2^{s-1}-s$ separation over $\mathbb{F}_q$, $Q^+(3,q)$ rigidity beating complete mixed-alphabet Delsarte LPs ($s \le 6$), even-$s$ MR dichotomy, $(q,\ell,z)$ anchor bounds, and $T_{3\times 12}(0,1,2)$ Baer bounds ($84 \le B_{\mathrm{lin}}^*(Z) \le 110$). | [PDF](preprints/001c-mr-grid-trace-repair/paper.pdf) · [ISIT](preprints/001c-mr-grid-trace-repair/isit2027.pdf) · [BibTeX](preprints/001c-mr-grid-trace-repair/CITATION.bib) | Prepared repo v3 (ahead of Zenodo v3 archival); Concept: [`10.5281/zenodo.25495472`](https://doi.org/10.5281/zenodo.25495472); archived v2: `25504008` |

> **Companion Systems Roadmap:** Buffer-isolated C11 SIMD codecs (`bench_normone_68b.c`, `bench_trace_repair_simd.c`) and wide-stripe Intel ISA-L Cauchy `RS(20,16)` sweeps are included and verified in `verifiers/trace_repair/` ahead of a dedicated companion systems manuscript.

## Bounds-Sandwich & Companion SIMD Throughput (Helper Scan vs.\ Reconstructed Output)

Helper scan bandwidth (helper-side input bytes read per second) and reconstructed output throughput (reconstructor-side recovered shard bytes written per second) are reported separately from `verifiers/trace_repair/*_receipt.json` (SHA-256 verified, 16 MiB shards).

| Code / Multi-Site Grid | Field | Exact Site-0 Full-Symbol Min | Exact / Anchor LB | Achieved Scheme | Site-0 WAN Cut | Companion SIMD: Helper Scan / Rec.\ Output (Zen 5 GFNI \| M4 Pro NEON) |
| :--- | :--- | ---: | ---: | :--- | ---: | :--- |
| `RS(14,10)` (ISA-L Cauchy) | $\mathrm{GF}(256)$ | `80`b | `35`b (Thm. 4) | `50`b (`rs-repair`) / `51`b pos-0 / `52`b (subspace) | `-36.3%` (`51/80`) | `77.4` / `8.02 GB/s` (4T) \| `88.3` / `24.3 GB/s` (10T) |
| `RS(16,12)` (ISA-L Cauchy) | $\mathrm{GF}(256)$ | `96`b | `42`b (Thm. 4) | `57`b (`rs-repair`) / `59`b pos-0 / `60`b (Dinh22) | `-38.5%` (`59/96`) | `68.6` / `7.80 GB/s` (4T) \| `88.0` / `18.7 GB/s` (10T) |
| `RS(20,16)` (ISA-L Cauchy) | $\mathrm{GF}(256)$ | `128`b | `56`b (Thm. 4) | `83`b min / `85.00`b avg / `88`b max ($S_Y$+`sa3`) | `-33.6%` (`85/128`) | `78.4` / `5.82 GB/s` (4T) \| `82.9` / `12.2 GB/s` (10T) |
| `T_{3x17}(1,1,2)` Norm-One ($s=4$) | $\mathrm{GF}(256)$ | `120`b (Site-0 4C) | **`68`b exact** (Thm. 2) | **`68`b** 4C (`60`b P1; `24`b relay; `84/136` w/ S1 deliv.) | **`-43.3%`** (`-50.0%` P1) | `30.5–31.1` / `3.89–3.90 GB/s` (8T) \| `97.7–109.9` / `13.4–14.1 GB/s` (10T) |
| `T_{3x65}(1,1,2)` Norm-One ($s=6$) | $\mathrm{GF}(4096)$ | `756`b (Site-0 4C) | **`370`b exact** (Thm. 2) | **`370`b** 4C (`358`b P1; `36`b relay; `394/780` w/ S1 deliv.) | **`-51.1%`** (`-52.6%` P1) | Python basis decode `1,512/1,512` (`verify_infinite_normone.py`) |
| `T_{3x257}(1,1,2)` Norm-One ($s=8$) | $\mathrm{GF}(65536)$ | `4,080`b (Site-0 4C) | **`1,944`b exact** (Thm. 2) | **`1,944`b** 4C (`1,928`b P1; `48`b relay; `1,976/4,112` w/ S1) | **`-52.4%`** (`-52.7%` P1) | Python `32,896/32,896` rotations + 16 decodes (`verify_infinite_normone.py`) |
| `T_{3x12}(0,1,2)` MR-LRC | $\mathrm{GF}(256)$ | `168`b (2g) / `176`b | `84`b ($Z$) / `82`b (all) | `110`b uniform (S0/S1/S2; `16`b relay) | `-34.5%` (`110/168`) | `63.1` / `2.83 GB/s` (4T) \| `72.1` / `5.99 GB/s` (10T) |

## Quickstart Verification (1 Command)

Run the 8-stage deterministic verification suite (C full-matrix GE witnesses, exhaustive enumerations, 94-cell atlas codec, DRAT/graph clique checks, zero-import Python finite-case/certificate verifiers, Lean static audit, and SHA-256 SIMD codecs):

```bash
bash verifiers/verify_all.sh
# Portable scalar build (omits -march=native):
bash verifiers/verify_all.sh --portable
# Extended benchmarks and all-pair MR-LRC sweeps:
bash verifiers/verify_all.sh --full
```

See [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md) for the complete theorem-to-script verification matrix, expected outputs, and trust boundaries, [`CONTENTS.md`](CONTENTS.md) for detailed manuscript summaries, and [`history.md`](history.md) for release history.

## BibTeX Citation

<details>
<summary>Click to expand BibTeX entries for <code>001a</code>, <code>001b</code>, and <code>001c</code></summary>

```bibtex
@misc{kurz2026tracerepairmrgrid,
  author       = {Kurz, James},
  title        = {Exact Bit-Level Trace-Repair Bandwidth on a {Baer} Subline, with Applications to Multi-Site {Maximally Recoverable} Grid Codes},
  year         = {2026},
  month        = dec,
  version      = {v3-prepared},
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
- **AI assistance:** Large language models assisted with verification tooling, Lean 4 proof engineering, C/SIMD implementation, and drafting under author direction and review. Every theorem, proof, and software artifact is independently verified by the author and backed by the documented verification boundaries in [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md).
- **Licensing (see [`LICENSE`](LICENSE)):** Manuscripts, PDFs, LaTeX sources, figures, and documentation (`*.md`, `*.bib`) are **CC BY 4.0**; Lean 4 proofs, C/C++/Python/shell code, DRAT artifacts, and JSON receipts are **MIT Licensed**.
