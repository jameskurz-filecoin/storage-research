# 001c: Exact Bit-Level Trace-Repair Bandwidth on a Baer Subline, with Applications to Multi-Site Maximally Recoverable Grid Codes

- **Author:** James Kurz (Filecoin Foundation, `james@fil.org`)
- **Version:** Version 3 (December 2026)
- **Manuscripts:** [`paper.pdf`](paper.pdf) (28 pp., IEEE Trans. IT full manuscript) | [`paper.tex`](paper.tex) | [`isit2027.pdf`](isit2027.pdf) (6 pp., strict 5+1 ISIT 2027 conference cut, Page 6 strictly References) | [`isit2027.tex`](isit2027.tex)
- **DOI:** Concept DOI [`10.5281/zenodo.25495472`](https://doi.org/10.5281/zenodo.25495472) (Version 2: `10.5281/zenodo.25504008`; Version 1: `10.5281/zenodo.25495473`; Version 3 prepared in this repository ahead of Zenodo v3 archival)
- **Citation:** [`CITATION.bib`](CITATION.bib)

## Rebuilding Figures and PDFs

Regenerating the four vector figures (`fig_q3q_regulus_architecture`, `fig_q3q_regulus_architecture_isit`, `fig1_infinite_normone_scaling`, `fig2_anchor_and_mrlrc_bounds` in `STIXGeneral`, `pdf.fonttype = 42`, zero Type 3 fonts) requires Python 3.9+ with `numpy` and `matplotlib`. Compiling `isit2027.tex` requires the `IEEEtran` document class.

From this directory:

```bash
python3 figures/generate_figures.py
tectonic -X compile paper.tex
tectonic -X compile isit2027.tex
```

## Main Theorems and Standalone Verifiers

Run the full verification suite from the repository root:

```bash
bash verifiers/verify_all.sh
bash verifiers/verify_all.sh --portable
```

The zero-import Python verifiers for `001c` v3 under `verifiers/trace_repair/` are:

- `verifiers/trace_repair/verify_infinite_normone.py`: verifies finite instances and computer-assisted certificates for Theorems 1, 2, and 3 and Propositions 3.1 and 4.1: exhaustive adjoint identity across all $(\lambda, a) \in \mathbb{F}_q \times \mathbb{F}_{q^2}$ for $s \in \{3,4,5,6\}$; the $Q^+(3,q)$ degree-$\le 2$ Boolean character-sum bound ($1{,}023$ four-variable and $32{,}767$ five-variable forms); bivariate mixed-alphabet support-enumerator Delsarte LP feasibility of the forbidden profile $R_1$ at $s \in \{3,4,5,6\}$ (both row-space $A_{i,j}$ and complementary null-space $C_{i,j}$ of distance $\ge 4$, ordered-support integrality under $S_{m_1}\times S_{m_2}$, $0$ negative duals across $18, 70, 270, 1{,}054$ dual pairs, and flattened binary Griesmer bounds $13, 30, 63, 128$); the even-$s$ MR dichotomy ($0$ failures across all $3{,}360$ normalized theta triples and $142{,}936$ rank-$2$ cores at $s=4$ and $249{,}984$ triples at $s=6$, vs. $0/3{,}782$ unrestricted pairs plus the explicit tower-field rank-$7 < 8$ certificate at $s=3$); full code decoding and endpoint-inclusive Site-0 full-symbol baseline ranks (`21/21`, `69/69`, `261/261` for `120 / 756 / 4,080` bits) at $s=4$ ($240/240$ basis codewords), $s=6$ ($1{,}512/1{,}512$ basis codewords), and $s=8$ ($32{,}896/32{,}896$ pair rotations plus $16$ random decodes); all $33{,}012$ generalized-$k$ pairs ($3 \le s \le 128$, $1 \le k \le 4s$); the Möbius pullback $U \leftrightarrow \mathbb{P}^1(\mathbb{F}_q)$; and exact $\mathbb{F}_q$-linear optimality ($2^{s-1} - s$ bit-level separation).
- `verifiers/trace_repair/verify_anchor_and_mrlrc.py` (with `mrlrc_t3x12_uniform_110b_witnesses.json`): verifies Theorems 4 and 5 end-to-end: the generalized $(q,\ell,z)$ anchor bound $C_{q,\ell,z}(N)$ and simultaneous-anchor bounds ($35/42/56/147/315$b on shortened RS codes), $52/52$ regression checks with $0$ violations, enumeration of all $4{,}112$ Baer $\mathbb{F}_{16}$-sublines across all $16$ coset ratios ($\{0,1,2\}^2 \cup \{(15,0),(0,15)\}$), all $1{,}820$ $12$-tag sets ($140$ affine-plane complements; $1{,}680$ affinely independent), all $125{,}970$ sorted single-site profiles ($79$b universal LB), exhaustive $\mathrm{Aut}(Z)$-orbit elimination of all $418{,}652$ labeled candidates ($3{,}394$ orbits $\to 82$b LB) and all $8{,}679{,}535$ labeled candidates ($8{,}228$ orbits $\to 84$b LB for affine-plane complements including $Z$), and deterministic $66/66$ all-pair rank-$8$ checks plus $3 \times 248 = 744$ binary basis codewords across all three uniform $110/110/110$b MR-LRC witnesses on $Z$.
- Companion systems and formalization artifacts preserved in the repository: `verifiers/trace_repair/verify_normone_60b_independent.py`, `verifiers/trace_repair/verify_lb_theorem.py`, `verifiers/trace_repair/bench_normone_68b.c` (M4 Pro NEON and Zen 5 AVX-512 GFNI SHA-256 receipts), `verifiers/trace_repair/bench_trace_repair_simd.c`, and `lean/trace_repair_v420/TraceRepair.lean` (Lean 4.20.0 pure-kernel check, $0$ `sorry`).
