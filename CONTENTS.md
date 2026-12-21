# Contents

Catalog of preprints in `storage-research`, with links to manuscripts, BibTeX entries, Zenodo DOIs, and verification documentation. See [`lean/README.md`](lean/README.md), [`lean/formalization.yaml`](lean/formalization.yaml), and [`verifiers/README.md`](verifiers/README.md) for per-claim verification boundaries.

## 001a. An Unbounded Characteristic Gap for Maximally Recoverable Grid Codes

- **Author:** James Kurz (Filecoin Foundation)
- **Length:** 23 pages
- **DOI:** [`10.5281/zenodo.25500824`](https://doi.org/10.5281/zenodo.25500824)
- **Files:** [PDF](preprints/001a-mr-grid-characteristic-gap/paper.pdf) | [LaTeX](preprints/001a-mr-grid-characteristic-gap/paper.tex) | [BibTeX](preprints/001a-mr-grid-characteristic-gap/CITATION.bib) | [Build notes](preprints/001a-mr-grid-characteristic-gap/README.md)
- **Verification:** [Lean manifest](lean/formalization.yaml) (`MRGrid1ACore.lean`, `MRGridV2Theorems.lean`) | [Verifier index](verifiers/README.md) (`verify_grid_constructions.c` odd-prime checks)
- **Summary:** Studies the minimum field size $q(m, n, 1, 1, 1)$ for maximally recoverable grid codes $T_{m \times n}(1, 1, 1)$ with fixed $m \ge 3$ and growing $n$. Over growing prime fields, constructs rank-one global parities with $q(m, n, 1, 1, 1) \le n \exp(O_m((\log n)^{(m-2)/(m-1)})) = n^{1+o(1)}$ via $R$-solution-free sets and iterated digit lifting. Over any fixed characteristic $p$, lifts grid cycle constraints to $(\mathbb{Z}/p^s\mathbb{Z})[\mathbb{F}_p^d]$ to establish polynomial lower bounds growing unboundedly with $m$. Also proves a characteristic-free $\Omega(n^{4/3})$ lower bound for unrestricted $T_{3 \times n}(1, 1, 2)$ via a second-moment Cauchy-Schwarz argument.

## 001b. Characteristic-Two Maximally Recoverable Grid Codes over Small Fields

- **Author:** James Kurz (Filecoin Foundation)
- **Length:** 22 pages (full version) + 6 pages (ISIT 2027 version)
- **DOI:** [`10.5281/zenodo.25501121`](https://doi.org/10.5281/zenodo.25501121) (Version 2; Version 1: `10.5281/zenodo.25495425`; Concept DOI for all versions: `10.5281/zenodo.25495424`)
- **Files:** [Full PDF](preprints/001b-mr-grid-char2-small-fields/paper.pdf) | [Full LaTeX](preprints/001b-mr-grid-char2-small-fields/paper.tex) | [ISIT PDF](preprints/001b-mr-grid-char2-small-fields/isit2027.pdf) | [ISIT LaTeX](preprints/001b-mr-grid-char2-small-fields/isit2027.tex) | [BibTeX](preprints/001b-mr-grid-char2-small-fields/CITATION.bib) | [Build notes](preprints/001b-mr-grid-char2-small-fields/README.md) | [94-Cell Atlas](verifiers/mr_grid/atlas/MR_GRID_FIELD_ATLAS.md)
- **Verification:** [Lean manifest](lean/formalization.yaml) (8 modules in `lean/mr_grid_v437/`) | [Verifier index](verifiers/README.md) (C GE witnesses, $t(6) = 16$ enumeration, $\mathrm{GF}(32)$ 7-column DRAT exclusion, C99 atlas codec)
- **Summary:** Establishes five characteristic-$2$ results alongside a 94-cell field-size atlas (45 exact minima, 93 computationally checked constructions, 66 over fields of order $\le 256$): (1) an exact equivalence between $T_{3 \times n}(1, 1, 1)/\mathbb{F}_{2^d}$ and tricolored sum-free sets in $\mathbb{F}_2^d$, giving $q^{(2)}(3, n, 1, 1, 1) = n^{1/H_2(1/3) + o(1)}$, with $t(4) = 6$, $t(5) = 7$, $t(6) = 16$, and $28 \le t(7) \le 34$; (2) cycle-bisection binary tensor codes giving $q^{(2)}(m, n, 1, 1, 1) \le N^2, N^3, N^4$ for $m = 4, 6, 8$ and $N^{m - 1 - \lfloor \log_2(m - 1) \rfloor}$ for $m \ge 9$; (3) quaternary $\mathbb{F}_4^\times$ encoding lowering the $T_{3 \times n}(1, 1, h)$ $h$-slope from $1.00$ to $3/4$; (4) binary-Frobenius Moore-tower lower bounds ($\Omega_h(n^{h/2+1})$ for even $h$, $n^{c_t - o(1)}$ for odd $h$, tight $n^2 \le q \le N^2$ at $h = 2$); and (5) a non-Moore norm-one family $T_{3 \times (\sqrt{q}+1)}(1, 1, 2)/\mathbb{F}_q$ for $q = 16^a$, with exhaustive $256^4$ non-extendability at $T_{3 \times 17}(1, 1, 2)/\mathrm{GF}(256)$.

## 001c. Zero-Migration Trace Repair for Multi-Site Maximally Recoverable Grid Codes and Wide-Stripe Reed-Solomon Arrays

- **Author:** James Kurz (Filecoin Foundation)
- **Length:** 21 pages (full version) + 6 pages (ISIT 2027 version)
- **DOI:** [`10.5281/zenodo.25495473`](https://doi.org/10.5281/zenodo.25495473)
- **Files:** [Full PDF](preprints/001c-mr-grid-trace-repair/paper.pdf) | [Full LaTeX](preprints/001c-mr-grid-trace-repair/paper.tex) | [ISIT PDF](preprints/001c-mr-grid-trace-repair/isit2027.pdf) | [ISIT LaTeX](preprints/001c-mr-grid-trace-repair/isit2027.tex) | [BibTeX](preprints/001c-mr-grid-trace-repair/CITATION.bib) | [Build notes](preprints/001c-mr-grid-trace-repair/README.md)
- **Verification:** [Lean manifest](lean/formalization.yaml) (`TraceRepair.lean`, 7 substantive theorems / 39 declarations) | [Verifier index](verifiers/README.md) (Python exact baselines + C11 SIMD SHA-256 codecs)
- **Summary:** Extends zero-migration linear trace repair over $\mathrm{GF}(256)$ to multi-site MR grid codes under direct-helper WAN transfers and to wide-stripe ISA-L Cauchy Reed-Solomon codes. On unmodified norm-one $T_{3 \times 17}(1, 1, 2)$, proves $120$-bit (2-global) and $128$-bit (1-global) exact minimum full-symbol remote supports, achieves $78$-bit single-target repair, and reduces completed 4-cycle cross-site traffic at Site 0 to $86$ vs. $120$ bits/byte (the additional 8 bits are optimal for the fixed 78-bit first-phase transcript and 15 surviving local symbols, rank $198 \to 206$), alongside $89$-bit independent and $94$-bit stateless decoders. On 3-site MR-LRC grids $T_{3 \times n}(0, 1, 2)$, proves pair-rank, counting, and star-gateway bounds and reaches $110$ vs. $168$ bits on $T_{3 \times 12}(0, 1, 2)$ ($110.12$-bit mean across 66 pairs). Also tabulates ISA-L $\mathrm{RS}(20, 16)$ ($85$b pos-0, $87.15$b average) and provides AVX-512 GFNI, ARM64 NEON, and scalar C11 split-slice codecs.
