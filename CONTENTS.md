# Contents

A catalog of the 14 papers and their companion artifacts. Each entry gives the problem, the core result, how it is checked, and the limits of the claim. The analytic proofs have not been peer reviewed. See [REPRODUCIBILITY.md](REPRODUCIBILITY.md) for the verification status of each paper.

| Pillar | Papers |
|---|---|
| [01: Multi-Region Coding and Repair](#01-multi-region-coding-and-repair) | `001c`, `001a`, `002`, `003`, `001b`, `004` |
| [02: Durability, Flash, and Hardware Physics](#02-durability-flash-and-hardware-physics) | `005`, `006`, `007`, `008` |
| [03: AI Serving and Vector Search](#03-ai-serving-and-vector-search) | `009`, `010`, `011`, `012` |

## 01: Multi-Region Coding and Repair

### `001c`: Exact Bit-Level Trace-Repair Bandwidth on a Baer Subline, with Applications to Multi-Site Maximally Recoverable Grid Codes

**Flagship.** 28 pp. full version, 6 pp. ISIT 2027 version. [PDF](preprints/001c-mr-grid-trace-repair/paper.pdf) | [LaTeX](preprints/001c-mr-grid-trace-repair/paper.tex) | [ISIT PDF](preprints/001c-mr-grid-trace-repair/isit2027.pdf) | [BibTeX](preprints/001c-mr-grid-trace-repair/CITATION.bib) | v3 DOI: [10.5281/zenodo.25509271](https://doi.org/10.5281/zenodo.25509271) | Concept DOI: [10.5281/zenodo.25495472](https://doi.org/10.5281/zenodo.25495472)

- **Problem:** Find the minimum number of bits that must cross between sites to repair a lost symbol in a multi-site maximally recoverable (MR) grid code.
- **Result:** Proves the exact binary-linear optimum for off-conic `[q+2, q-1]` MDS codes on a Baer subline (`q = 2^s`, all `s >= 3`) and for even-`s` Norm-One MR grids. The optimum is $P_1^{\ast}(s) = (2s-1)2^{s-1} + s$ and $\mathrm{Total}^{\ast}(s) = (2s-1)2^{s-1} + 3s$. At `s = 4, 6, 8`, direct-helper traffic into Site 0 is `68 / 370 / 1,944` bits vs. `120 / 756 / 4,080` for full symbols, a cut of `43.3% / 51.1% / 52.4%`. The paper also gives anchor lower bounds for five common Reed-Solomon codes and bounds on `T_{3x12}(0,1,2)/GF(256)`.
- **Verification:** `52/52` anchor regression checks, SHA-256 checked C11 SIMD codecs, and Lean 4.20.0 `TraceRepair.lean` (39 declarations, 10 theorems, 0 `sorry`).
- **Scope:** Helpers read their full local shard to compute the projected bits. Savings apply to cross-site wire bandwidth, with no migration of stored shards. Adding delivery back to Site 1 costs `4s` more bits, and stateful intra-site relay aggregation needs only `6s` bits.

### `001a`: An Unbounded Characteristic Gap for Maximally Recoverable Grid Codes

**Flagship.** 23 pp. [PDF](preprints/001a-mr-grid-characteristic-gap/paper.pdf) | [LaTeX](preprints/001a-mr-grid-characteristic-gap/paper.tex) | [BibTeX](preprints/001a-mr-grid-characteristic-gap/CITATION.bib) | arXiv: [2612.39280](https://arxiv.org/abs/2612.39280) | v3 DOI: [10.5281/zenodo.25509164](https://doi.org/10.5281/zenodo.25509164) | Concept DOI: [10.5281/zenodo.25500823](https://doi.org/10.5281/zenodo.25500823)

- **Problem:** Determine how large a field an MR grid code needs, and whether the answer depends on the field's characteristic.
- **Result:** Proves $q(m,n,1,1,1) = n^{1+o(1)}$ for every fixed `m >= 4` over growing prime fields, extending the `m = 3` result of Brakensiek, Dhar, and Gopi. Over every fixed characteristic `p`, the requirement is $\Omega_{p,m}(n^{\Omega_p(m/\log m)})$, so the polynomial gap grows without bound in `m`. At `m = 4` in characteristic 2 the lower bound is $\Omega(n^{1.2326...})$. Characteristic-free lower bounds for `h >= 2` are also given.
- **Verification:** Odd-prime Gaussian elimination witnesses in `verify_grid_constructions.c`, plus pure-kernel Lean 4.37.1 in `MRGrid1ACore.lean` and `MRGridV2Theorems.lean`.
- **Scope:** The main field-size theorems are asymptotic in `n` and rest on analytic proofs. The C program checks finite witnesses only.

### `002`: Seek-Optimal Byte-Field MSR and Mosaic Codes

[PDF](preprints/002-seek-optimal-msr-mosaic-codes/paper.pdf) | [LaTeX](preprints/002-seek-optimal-msr-mosaic-codes/paper.tex) | [BibTeX](preprints/002-seek-optimal-msr-mosaic-codes/CITATION.bib) | v1 DOI: [10.5281/zenodo.25526006](https://doi.org/10.5281/zenodo.25526006) | Concept DOI: [10.5281/zenodo.25526005](https://doi.org/10.5281/zenodo.25526005)

- **Problem:** Minimum-storage regenerating (MSR) codes save repair bandwidth but scatter helper reads across many small runs.
- **Result:** Four infinite-family theorems: a universal minimax lower bound, `g = 2` serpentine exactness for all `r >= 2`, an unconditional `1.5x` ternary Gray obstruction for all `g >= 1`, and an Euler-tour construction for `r >= 2g`. Six frozen `GF(256)` near-MSR Mosaic codes run `1.29x` to `1.55x` faster than LESS (FAST '26).
- **Verification:** A 10/10 exact small-`r` Clay atlas (`R(3,3)=4`, `R(3,4)=7`, `R(3,5)=17`), `11/11` Euler-tour layouts checked up to `161,051` words, and `4,982` lines (`221` theorems) of pure-kernel Lean 4, including `ZeroSkipObstruction.lean` and `MosaicParametricConverse.lean`.
- **Scope:** Codec speeds were measured on Zen 5 AVX-512 GFNI and Apple M4 Pro NEON. Local storage repair speedups (`1.36x` to `2.45x`) come from dual-KIOXIA Gen5 NVMe `O_DIRECT` measurements; 100-GbE serialization figures in Table 10 are analytical illustrations.

### `003`: Zero-Migration Direct-Helper Trace Repair and Balanced Clay Layouts

15 pp. [PDF](preprints/003-zero-migration-trace-repair-systems/paper.pdf) | [LaTeX](preprints/003-zero-migration-trace-repair-systems/paper.tex) | [BibTeX](preprints/003-zero-migration-trace-repair-systems/CITATION.bib) | v1 DOI: [10.5281/zenodo.25528444](https://doi.org/10.5281/zenodo.25528444) | Concept DOI: [10.5281/zenodo.25528443](https://doi.org/10.5281/zenodo.25528443)

- **Problem:** Measure how bandwidth, local I/O, and seeks trade against each other in multi-site repair.
- **Result:** On a normalized single-link RAM-backed HTTP/1.1 transfer microbenchmark over a `104.6 ms` RTT WAN link (64 MiB shard baseline), Norm-One 60b Phase-1 1-GET transfer finishes in `261.3 ms` (68b completed four-cycle), vs. `921.8 ms` for 64-GET lexicographic Clay at `c=8` (`8` RTT batches; `6,734 ms` at `c=1`). A balanced Clay ordering cuts worst-case scatter from 64 to 17 runs and brings Clay WAN transfer latency down to `318.4 ms` at `c=8`.
- **Artifacts:** `libtrace_repair`, a zero-dependency MIT C11 library for AVX-512 GFNI and ARM64 NEON, running at `23.2` to `88.5 GB/s`.
- **Scope:** Results are reported for 1 and 8 CPU threads, HTTP concurrency `c=1` and `c=8`, and NVMe queue depths where the layouts converge (`QD=16..32` with `io_uring`). Trace-repair helpers read their full local shard. HDD times (`515 ms` to `186 ms`) are modeled (`2.77x`).

### `001b`: Characteristic-Two Maximally Recoverable Grid Codes over Small Fields

22 pp. full version, 6 pp. ISIT 2027 version. [PDF](preprints/001b-mr-grid-char2-small-fields/paper.pdf) | [LaTeX](preprints/001b-mr-grid-char2-small-fields/paper.tex) | [ISIT PDF](preprints/001b-mr-grid-char2-small-fields/isit2027.pdf) | [BibTeX](preprints/001b-mr-grid-char2-small-fields/CITATION.bib) | [94-Cell Atlas](verifiers/mr_grid/atlas/MR_GRID_FIELD_ATLAS.md) | v3 DOI: [10.5281/zenodo.25509194](https://doi.org/10.5281/zenodo.25509194) | Concept DOI: [10.5281/zenodo.25495424](https://doi.org/10.5281/zenodo.25495424)

- **Problem:** Find which MR grids exist over the small characteristic-2 fields that storage systems use.
- **Result:** Proves an exact equivalence between `T_{3xn}(1,1,1)/F_{2^d}` and tricolored sum-free sets, with `t(4)=6`, `t(5)=7`, `t(6)=16`, and `28 <= t(7) <= 34` (improved to `<= 33` in follow-up bounds). Also gives quaternary `3h/4` codes, Moore-tower lower bounds, and the `q = 16^a` Norm-One grid family.
- **Verification:** DRAT proofs for `t(5)=7` and the `GF(32)` 7-column `h=2` exclusion, exhaustive search for `t(6)=16`, a non-extendability check over `256^4` candidates, a C99 `GF(256)` codec (30/30 presets, 3,145 checks), and 8 Lean 4.37.1 modules.
- **Scope:** The field-size atlas covers 94 cells, of which 45 are exact minima and 66 use fields of order `<= 256`. The other cells are not claimed as minima.

### `004`: Nine Reversals and Two-Width Optimality on Skewed Failure Domains

17 pp. [PDF](preprints/004-two-width-erasure-coding/paper.pdf) | [LaTeX](preprints/004-two-width-erasure-coding/paper.tex) | [BibTeX](preprints/004-two-width-erasure-coding/CITATION.bib) | v1 DOI: [10.5281/zenodo.25531571](https://doi.org/10.5281/zenodo.25531571) | Concept DOI: [10.5281/zenodo.25531570](https://doi.org/10.5281/zenodo.25531570)

- **Problem:** Choose erasure-code widths when racks or zones have uneven capacity.
- **Result:** Derives exact permutohedron capacity laws and proves 9 strict ranking reversals between `(10,6)` and `(14,10)`. Across 39 anonymized storage cluster topologies, pairing two widths recovers up to `+16.00%` usable capacity over the restricted `{(10,6), (14,10)}` pair (`+0.53%` over the full unconstrained menu) without new hardware.
- **Verification:** `858` exact-rational primal-dual LP certificates and `85` Bernstein certificates.
- **Scope:** Results concern usable capacity under placement constraints. Gains depend on how skewed the topology is.

## 02: Durability, Flash, and Hardware Physics

### `005`: The Certification Ceiling for Storage Durability: Moment Bounds, Priced Excitation Assumptions, and Zero-Gap Small-Field MR Grids

**Flagship.** 25 pp. [PDF](preprints/005-durability-certification-ceiling/paper.pdf) | [LaTeX](preprints/005-durability-certification-ceiling/paper.tex) | [BibTeX](preprints/005-durability-certification-ceiling/CITATION.bib) | v1 DOI: [10.5281/zenodo.25533548](https://doi.org/10.5281/zenodo.25533548) | Concept DOI: [10.5281/zenodo.25533547](https://doi.org/10.5281/zenodo.25533547)

- **Problem:** Establish how much durability can be certified from observed drive failures, and how much comes from modeling assumptions.
- **Result:** Direct observation certifies at most `4.24` nines at 95% confidence across `267.4M` Backblaze drive-days (`52,302` nominal `RS(14,10)` stripe-years). In the Backblaze HDD dataset and the Alibaba Cloud FAST '21 SSD dataset (`965,495` drives, `28,585` racks, `18,387` failures), measured local-domain pair correlations fall outside standard `gamma > 6` mixing classes. Monotone extrapolation overstates five-failure tail durability by `1.53` to `1.80` nines on a virtual `RS(14,10)` model.
- **Verification:** `52/52` exact rational Sturm dual bounds. The paper also proves that small-field `GF(256)` product-parity MR grids match ideal MR durability with zero worst-alignment gap on `h=1` grids.
- **Scope:** This is an analysis of virtual `RS(14,10)` placement on two public longitudinal datasets. The durability of any production service depends on its own placement and rebuild architecture.

### `006`: Cloud-Format HAMR Density Scaling via Byte-Field PMDS Codes

16 pp. [PDF](preprints/006-hamr-byte-field-pmds/paper.pdf) | [LaTeX](preprints/006-hamr-byte-field-pmds/paper.tex) | [BibTeX](preprints/006-hamr-byte-field-pmds/CITATION.bib) | v1 DOI: [10.5281/zenodo.25537448](https://doi.org/10.5281/zenodo.25537448) | Concept DOI: [10.5281/zenodo.25537447](https://doi.org/10.5281/zenodo.25537447)

- **Problem:** Unlock more usable capacity per high-density HAMR hard drive by relaxing legacy `10^-15` standalone error guardbands to an opt-in cloud format without sacrificing durability.
- **Result:** Models `+6.63%` conservative to `+16.35%` nominal more usable CMR capacity per drive before end-of-life reserve (`+3.94%` to `+12.45%` after reserving `0.20 dB` for 5–7-year thermal/fly-height/NFT drift; `+85.6` to `+222.9 EB/yr` pre-EOL industry-wide, conditional on OEM read-channel validation), while `PMDS(16,14,4,2)` over `GF(256)` holds `13.71` nines unchanged through `UBER = 10^-9` at `1.25%` parity overhead: `+8.12` nines over `1 MiB` chunk RS (`5.58` nines) and `+1.40` nines over `4 KiB` sector RS on `1 MiB` objects (`12.31` nines; `+2.36` over `10 MiB` stripes at `11.34`). The C11 NEON codec runs at `45.6` to `57.7 GB/s`.
- **Verification:** `1,750/1,750` SHA-256 bit-exact checks, `70,403` exhaustive finite-field rank checks, and `398` lines of Lean 4 in `CloudFormatPMDS.lean`.
- **Scope:** Deployment depends on cross-track stripe-group placement (`2.29 MB/rev` OEM track geometry), end-of-life SNR drift, and scrub budget relative to a `550 TB/yr` workload specification.

### `007`: Information-Theoretic and Finite-Stream Limits of Write Amplification in Log-Structured Flash Storage

19 pp. [PDF](preprints/007-flash-write-amplification-limits/paper.pdf) | [LaTeX](preprints/007-flash-write-amplification-limits/paper.tex) | [BibTeX](preprints/007-flash-write-amplification-limits/CITATION.bib) | v1 DOI: [10.5281/zenodo.25538346](https://doi.org/10.5281/zenodo.25538346) | Concept DOI: [10.5281/zenodo.25538345](https://doi.org/10.5281/zenodo.25538345)

- **Problem:** Determine how far data placement streams can reduce flash write amplification (WA).
- **Result:** A Barlow-Hunter-Proschan converse shows that causal garbage collection without hints stays at $1 + m^{\ast}(\rho)$ for any number of open NVMe FDP streams. With lifetime information, the critical active physical-RU count is $S_c(\rho) = e^{h_{1/2}(T)} / (2\rho L)$. At `7%` over-provisioning with exponential lifetimes, `S_c = 28.57`, and 8 active physical RUs cannot beat `1.2294x` WA even with an oracle.
- **Verification:** `1,049` automated checks, plus matched controls that isolate a `4.0x` to `4.6x` excess WA jump from correlated group deaths across `1.26M` LLM KV-cache reuse spans.
- **Scope:** The `28.57` and `1.2294x` figures apply to exponential lifetimes at `7%` over-provisioning. Other lifetime distributions give other values.

### `008`: Proved Nines: Machine-Checked Repair Safety, Deterministic Simulation Testing, and Certified Correlated Durability Bounds

14 pp. [PDF](preprints/008-proved-nines-dst/paper.pdf) | [LaTeX](preprints/008-proved-nines-dst/paper.tex) | [BibTeX](preprints/008-proved-nines-dst/CITATION.bib) | v1 DOI: [10.5281/zenodo.25538407](https://doi.org/10.5281/zenodo.25538407) | Concept DOI: [10.5281/zenodo.25538406](https://doi.org/10.5281/zenodo.25538406)

- **Problem:** Connect a durability figure to a repair protocol whose safety has been checked.
- **Result:** Machine-checks `38` Lean 4 repair reachability theorems across `[12,9]`, `[14,10]`, and `[20,16]` state machines with zero unproved axioms. Certified correlated bounds show that diverse placement plus faster repair adds `+3.41` to `+4.76` nines without extra parity drives.
- **Verification:** Deterministic simulation over `10,000` crash, RPC, and bit-rot histories (`800,000` steps) with zero violations, `20/20` seeded durability mutants caught, and 100-digit directed Darboux-Mills bounds.
- **Scope:** The Lean theorems cover the modeled state machines. Simulation samples histories, so zero violations is evidence and not a proof about a deployed system.

## 03: AI Serving and Vector Search

### `009`: Certified 4-Bit Sparse Attention and Billion-Scale Vector Screening

19 pp. [PDF](preprints/009-certified-gpu-attention-and-bigann/paper.pdf) | [LaTeX](preprints/009-certified-gpu-attention-and-bigann/paper.tex) | [BibTeX](preprints/009-certified-gpu-attention-and-bigann/CITATION.bib) | v1 DOI: [10.5281/zenodo.25538545](https://doi.org/10.5281/zenodo.25538545) | Concept DOI: [10.5281/zenodo.25538544](https://doi.org/10.5281/zenodo.25538544)

- **Problem:** Serve million-token sparse top-k contexts and search a billion vectors exactly on one 80 GB GPU.
- **Result:** Zero-PCA full-128d screening at `70.0 B/item` avoids PCA degradation on continuous 1M contexts and serves `B = 4 x 1M` concurrent `Qwen2.5-7B-1M` contexts on one H100 (exact against the defined sparse top-k operator, not full dense attention), where dense `B = 2` runs out of memory. All `1,000,000,000 x 128d` `BIGANN-1B` vectors fit in `70.22 GB`, returning `10,000/10,000` exact nearest neighbors at `359.5 QPS` (W4A8, `99.9998%` host pruning).
- **Verification:** `1,334` lines (`62` public / `76` total theorems across two modules) of pure-kernel Lean 4 for the algebraic screening bounds, plus empirical FP32 CUDA exactness verified on all `10,000/10,000` `BIGANN-1B` queries.
- **Scope:** Capacity and throughput were measured on a single 80 GB H100; the CUDA kernels are not bundled in this repository yet. For LLM serving, exactness is relative to sparse top-k selection, not dense attention: relative to dense BF16, sparse truncation stays close at `262K` (`1.46 -> 1.47` perplexity) but raises perplexity at `1M` (`10.50 -> 15.21` uncompensated, or `34.59` with 0%-fallback 4-bit compensation). The paper also reports a negative result: a Hopper SM90a WGMMA kernel bounded by its L2 epilogue.

### `010`: History-Independent Vector Indexes and Verifiable Deletion at 1M Scale

18 pp. [PDF](preprints/010-history-independent-vector-indexes/paper.pdf) | [LaTeX](preprints/010-history-independent-vector-indexes/paper.tex) | [BibTeX](preprints/010-history-independent-vector-indexes/CITATION.bib) | v1 DOI: [10.5281/zenodo.25538779](https://doi.org/10.5281/zenodo.25538779) | Concept DOI: [10.5281/zenodo.25538778](https://doi.org/10.5281/zenodo.25538778)

- **Problem:** Show that a deleted vector leaves no trace in the canonical serialized state of an index.
- **Result:** Proves strong history independence of the canonical serialized/Merkle state for keyed layered-rank nested-net indexes, along with opaque-handle separations. The 256-bit Merkle root is bit-exact for any insert/delete order, from `20K` to `1,000,000` vectors.
- **Verification:** Measured on Zen 5 AVX-512 VNNI: `0.50 ms` incremental root updates, `2.04 KB` standalone deletion proofs, and `99.963%` exact branch pruning.
- **Scope:** Queries are `1.41x` to `2.71x` slower than unconstrained single-thread HNSW at matched Recall@10. The design targets verifiable deletion and deterministic content identity.

### `011`: The Ouroboros Bifurcation in Disaggregated LLM Prefix-Cache Serving

19 pp. [PDF](preprints/011-ouroboros-prefix-cache-bifurcation/paper.pdf) | [LaTeX](preprints/011-ouroboros-prefix-cache-bifurcation/paper.tex) | [BibTeX](preprints/011-ouroboros-prefix-cache-bifurcation/CITATION.bib) | v1 DOI: [10.5281/zenodo.25538885](https://doi.org/10.5281/zenodo.25538885) | Concept DOI: [10.5281/zenodo.25538884](https://doi.org/10.5281/zenodo.25538884)

- **Problem:** Explain why LLM serving throughput can collapse when active requests evict cached prompt prefixes.
- **Result:** Reduces the coupled queue and KV-cache dynamics to one convex curve, $1/\lambda = K/(M_T - M) + c(1 - H(M))$, and locates the exact fold. Moving from LRU toward LFU or Belady raises peak throughput while widening the bistable collapse window `1.26x` to `7.47x`. A static cap $N^{\ast} = \lfloor (M_T - M^{\ast})/L_a \rfloor$ removes the collapse state in the model.
- **Verification:** `262,309` Mooncake and Qwen requests, `0/48` simulated collapses with the cap, `0%` of requests shed, `0.060%` analytical peak capacity cost, and `815` lines of Lean 4 in `OuroborosBifurcation.lean`.
- **Scope:** As credited in Section 6, a concurrent Nov–Dec 2026 preprint (Valse, Samani, and Jannesari, `arXiv:2612.29390`) independently proved under processor-sharing that a concurrency cap eliminates cache collapse; our distinct contributions are the exact closed-form fold geometry and sensitivities, the minimum wipe-recovery load-shedding threshold `f*`, the Amdahl eviction paradox (`1.26x–7.47x` across `262,309` trace requests), and finite-cluster `3/2` escape scaling. The cap is static and derived for the scalar model; live multi-node GPU cluster measurements, heterogeneous tenants, and KV-cache offloading remain open.

### `012`: Exact Key+Value Softmax Certificates for Sub-FP8 HBM Attention Paging

17 pp. [PDF](preprints/012-softmax-certificates-subfp8-paging/paper.pdf) | [LaTeX](preprints/012-softmax-certificates-subfp8-paging/paper.tex) | [BibTeX](preprints/012-softmax-certificates-subfp8-paging/CITATION.bib) | v1 DOI: [10.5281/zenodo.25538934](https://doi.org/10.5281/zenodo.25538934) | Concept DOI: [10.5281/zenodo.25538933](https://doi.org/10.5281/zenodo.25538933)

- **Problem:** Shrink the attention footprint in GPU memory below FP8 while keeping a deterministic error bound, and characterize where real models hit a precision cliff.
- **Result:** Exact Charnes-Cooper and Karnik-Mendel bounds over joint key boxes and value balls cut the HBM attention footprint to `52.6%` to `57.2%` of FP8-KV at `16K` context on calibrated synthetic sink-heavy and sparse-retrieval heads, with a partition-free exact argmax pass in `0.018 ms` (CPU, `n = 16,384`). On real 28-layer `Qwen2.5-7B-Instruct` WikiText-2 activations (NVIDIA A100, `8K/16K`), aligned eigenbasis 4-bit keys + 4-bit values (`148.1–152.1 B`, `57.9%–59.4%` of FP8-KV modeled packed payload) achieve `92.9%–95.8%` realized within-5% head accuracy and `0/1,792` deterministic violations per length, yet strict worst-case deterministic certification passes on only `6.14%–6.75%` of real head queries (`0.00%` under the all-28-layer linear sum-`W_O` proxy) due to high query effective rank.
- **Verification:** `0/3,426` violations across synthetic and brute-force checks (`450` exhaustive `2^n` vertex checks + `1,296` calibrated synthetic long-context runs + `1,680` synthetic argmax checks, standalone in `eval_certified_kv.py`), plus `0/1,792` deterministic violations per length (`8K` and `16K`) on the A100 `Qwen2.5-7B-Instruct` audit.
- **Scope:** The `52.6%–57.2%` sub-FP8 certified footprint applies to calibrated synthetic sink-heavy and retrieval heads; real diffuse heads in `Qwen2.5-7B-Instruct` confirm the paper's bit-width precision cliff (requiring higher precision, selective fallback, or hybrid certification). Non-exchangeable split-conformal drift exceedance on sequential single-document tokens is explicitly reported in Section 5.5.

## Companion Artifacts

| Path | Contents |
|---|---|
| [`docs/`](docs/) | Interactive guide for GitHub Pages |
| [`assets/`](assets/) | Header image, animated previews, diagrams (`nines_ruler.svg`, `flash_lanes.svg`), and a printable [field card](assets/storage_research_field_card.pdf) |
| [`notebooks/`](notebooks/) | Colab and Jupyter notebooks on trace-repair bandwidth, durability moment bounds, NVMe FDP stream limits, and Ouroboros concurrency capping |
| [`lean/`](lean/) | The `storage-lean4` workspace: `mr_grid_v437/`, `trace_repair_v420/`, staged modules, and `formalization.yaml` |
| [`verifiers/`](verifiers/) | `verify_all.sh`, live suites for `001a`, `001b`, and `001c`, and staged folders for `002` through `012` |
| [`OPEN_PROBLEMS.md`](OPEN_PROBLEMS.md) | Nine open problems from the papers |
