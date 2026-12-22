# History

Material releases, manuscript splits, corrections, and Zenodo DOI updates are recorded below in reverse chronological order.

## 2026-12-22 (Zenodo Version 3 Archival for `001a`, `001b`, and `001c`)

- **All three preprints archived as Zenodo Version 3 (`v3`) with bit-for-bit MD5 parity to commit `deef05f`:**
  - `001a` v3: [`10.5281/zenodo.25509164`](https://doi.org/10.5281/zenodo.25509164) (Concept DOI `10.5281/zenodo.25500823`; v2 `25502606`).
  - `001b` v3: [`10.5281/zenodo.25509194`](https://doi.org/10.5281/zenodo.25509194) (Concept DOI `10.5281/zenodo.25495424`; v2 `25501121`; includes both 22 pp. full preprint and 6 pp. ISIT 2027 companion).
  - `001c` v3: [`10.5281/zenodo.25509271`](https://doi.org/10.5281/zenodo.25509271) (Concept DOI `10.5281/zenodo.25495472`; v2 `25504008`; includes both 28 pp. full preprint and 6 pp. ISIT 2027 companion).

## 2026-12-21 (Version 3: `001c` Infinite-Family Optimality & Universal Cloud Packaging)

- **`001c` Version 3 (28 pp. full + 6 pp. strict 5+1 ISIT 2027 cut; Zenodo v3 DOI `10.5281/zenodo.25509271`, Concept DOI `10.5281/zenodo.25495472`):**
  - Retitled to *Exact Bit-Level Trace-Repair Bandwidth on a Baer Subline, with Applications to Multi-Site Maximally Recoverable Grid Codes*, decoupling the pure coding-theory and finite-geometry paper cleanly from companion SIMD/wide-stripe systems artifacts.
  - Upgraded the finite $s=4$ ($P_1^* = 60$, $67 \le \mathrm{Total}_{\text{2-stage}} \le 68$) result to an **all-$s$ exact theorem** ($s \ge 3$): computer-free proof of $P_1^*(s) = (2s-1)2^{s-1}+s$ and $B_{\mathrm{unt}}^*(s) = (2s-1)2^{s-1}-s$ via $Q^+(3,q)$ two-regulus rigidity and an explicit four-line trace-adjoint map $\Gamma(u^2+u+\varepsilon\sqrt{\delta}) = u^2+\varepsilon\theta$.
  - Added **Proposition 3.1** (computer-assisted, $s \in \{3,4,5,6\}$): bivariate mixed-alphabet support-enumerator Delsarte LP separation verifying both the row-space enumerator $A_{i,j}$ and the complementary null-space enumerator $C_{i,j}$ (distance $\ge 4$), ordered-support integrality under $S_{m_1}\times S_{m_2}$, and flattened binary Griesmer bounds (`13, 30, 63, 128`), proving $Q^+(3,q)$ geometry strictly beats this LP hierarchy.
  - Proved the **even-$s$ Norm-One MR parity dichotomy** across all five rank-2 bipartite core types (and exhaustively over all `3,782` pairs plus an explicit tower-field rank-7 certificate at $s=3$) and removed any two-stage assumption via cleaned target coordinates + generalized-$k$ chord and triple-injectivity bounds, establishing exact per-shard $4$-cycle optimality $\mathrm{Total}^*(s) = (2s-1)2^{s-1}+3s$ (`60/68`b, `358/370`b, `1,928/1,944`b) versus `6s` (`24/36/48`b) under rack-aware site aggregation.
  - Proved exact $\mathbb{F}_q$-linear optimality ($s\cdot 2^s$ bits, strict bit-level separation $2^{s-1}-s$ bits) via Möbius pullback $\mathbb{P}^1(\mathbb{F}_q) \leftrightarrow U$, generalized $(q,\ell,z)$ anchor lower bounds (`35/42/56/147/315`b, `52/52` regression checks), and Baer-subline coset bounds (`79`b universal, computer-assisted `82/84`b via exhaustive $\mathrm{Aut}(Z)$-orbit elimination of `418,652` and `8,679,535` candidates) paired with uniform `110/110/110`b witnesses (`66/66` pairs per site and `3 x 248 = 744` binary basis codewords verified) on $T_{3\times 12}(0,1,2)/\mathrm{GF}(256)$.
  - Added standalone zero-import verifiers `verify_infinite_normone.py` (including endpoint-inclusive full-symbol Site-0 baseline rank checks `21/21`, `69/69`, `261/261` for `120 / 756 / 4,080` bits) and `verify_anchor_and_mrlrc.py` to `verifiers/verify_all.sh`, added the signature $Q^+(3,q)$ two-regulus & three-separation vector figure (`fig_q3q_regulus_architecture.{pdf,png}` and ISIT-labeled `fig_q3q_regulus_architecture_isit.{pdf,png}`), synchronized `001b/paper.tex` companion numbers (`60/120` and `68/120`), trimmed the `001a` abstract below arXiv's `1,920`-character limit, upgraded `README.md`, and extracted `REPRODUCIBILITY.md`.

## 2026-12-21 (Zenodo v2 Publications & Earlier Releases)

- **`001c` Version 2 live Zenodo publication (`10.5281/zenodo.25504008`, Concept DOI `10.5281/zenodo.25495472`, v1 `10.5281/zenodo.25495473`):**
  - Proved Column-Parity Absorption for three-row column-parity grids, classified all 1,632 `(4-cycle, target)` pairs (408 four-cycles) on $T_{3\times 17}(1,1,2)/\mathrm{GF}(256)$ into 2 semilinear orbits, proved $P_1^* = 60$b and $67 \le \mathrm{Total}_{\text{2-stage}} \le 68$b, added the live `vignesh07/rs-repair` $\mathrm{RS}(20,16)$ ISA-L Cauchy comparison (`85.00`b avg, `-33.6%`), and shipped buffer-isolated C11/SIMD SHA-256 codec `bench_normone_68b.c`.
- **Zenodo v2 publications for `001a` and `001b` (Published Dec 21, 2026):**
  - `001a` v2 (`10.5281/zenodo.25502606`, Concept DOI `10.5281/zenodo.25500823`): *An Unbounded Characteristic Gap for Maximally Recoverable Grid Codes* (23 pp.), settling $q(m, n, 1, 1, 1) = n^{1+o(1)}$ for every fixed $m \ge 4$ (joining $m = 3$, settled by Brakensiek–Dhar–Gopi).
  - `001b` v2 (`10.5281/zenodo.25501121`, Concept DOI `10.5281/zenodo.25495424`): *Characteristic-Two Maximally Recoverable Grid Codes over Small Fields* (22 pp. full + 6 pp. ISIT 2027), including the 94-cell field-size atlas, C99 `GF(256)` codec, and $\mathrm{GF}(32)$ 7-column DRAT exclusion.
- **Pre-release verification and errata cleanup:**
  - Corrected the $T_{3\times 3}(1,1,2)$ total erasure core count in `001b` and `mr_grid_field_atlas_receipt.json` from 36 to 39 (15 rank-1 + 24 rank-2), and corrected check counts at $n = 8$ (5,404) and $n = 10$ (14,760).
  - Reconciled `mr_grid_field_atlas_receipt.json` schema, included C99 atlas codec sources and `verify_m3_h6_N5.c`, standardized MR-LRC labels to $T_{3\times n}(0,1,2)$, pinned `lean/trace_repair_v420/lean-toolchain` to `v4.20.0`, and wired all checks into `verifiers/verify_all.sh`.
