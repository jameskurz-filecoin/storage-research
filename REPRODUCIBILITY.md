# Reproducibility

This file states what has been checked, how, and what each check leaves to trust. The analytic proofs in these papers have not been peer reviewed.

## Quickstart

```bash
bash verifiers/verify_all.sh             # default 9-stage suite across all 14 papers (~20-35s)
bash verifiers/verify_all.sh --portable  # portable scalar build (no -march=native)
bash verifiers/verify_all.sh --full      # extended benchmarks, 100-digit bounds, and all-pair sweeps
```

Live Lean builds (`lake`, `lean`) and `drat-trim` replay run automatically when those binaries are on `PATH`, and are reported explicitly as skipped otherwise. Treat any stage that a mode skips as not run; a pass in one mode says nothing about stages outside that mode.

## Verification Scope and Trust Boundaries

| Layer | What it establishes | What you still trust |
|---|---|---|
| Analytic proofs | Infinite-family and asymptotic theorems | The written argument, which is unrefereed |
| Pure-kernel Lean 4 | The exact formal statements named in each module | The Lean kernel, and that the formal statement matches the paper |
| Reflective Lean 4 | Finite facts decided by evaluating a program inside Lean | As above, plus the compiler when native evaluation is used |
| Zero-import Python | Exact finite computations and regression values | The Python interpreter and the script's logic |
| DRAT certificates | Unsatisfiability of a specific SAT encoding | The DRAT checker, and that the encoding matches the claim |
| Exhaustive C search | A finite claim over the full search space | The C compiler, the hardware, and the enumeration logic |
| C full-matrix Gaussian elimination | Rank conditions for explicit code instances | The field arithmetic and the enumeration of erasure patterns |
| C11 SIMD codecs | Bit-exact encoding and repair on tested inputs, by SHA-256 | Coverage of the test inputs |
| GPU, NVMe, and WAN suites | Performance and exactness on the hardware tested | The measurement setup; results will vary elsewhere |

Two limits apply throughout:

- A finite check supports an infinite-family theorem without proving it. The proof is in the manuscript.
- A Lean module covers only the statements it contains. [`lean/formalization.yaml`](lean/formalization.yaml) is the index.

## Theorem-to-Verifier Map: Live Papers

The tables below are keyed by claim. The *Recorded result* column gives the value reported for each check; it does not quote program output. All files are part of the live verification set, and the entry point is `bash verifiers/verify_all.sh` with the modes shown above.

### `001c`: Exact Bit-Level Trace-Repair Bandwidth on a Baer Subline

Statements in scope: Theorems 1 to 5, Propositions 3.1, 4.1, and 4.2, and Corollary 5.1.

| Claim | Verifier | Recorded result | Basis |
|---|---|---|---|
| Theorem 1: exact single-target and untouched optima, $Q^+(3,q)$ rigidity (`all s >= 3`) | `verifiers/trace_repair/verify_infinite_normone.py` | All `32,767` nonzero degree-`<=2` forms at `n=5` bounded by 16; `s=3` untouched profile check passes | Analytic proof plus finite regression |
| Proposition 3.1: mixed-alphabet Delsarte LP separation (`s in {3,4,5,6}`) | `verifiers/trace_repair/verify_infinite_normone.py` | $B_{\mathrm{unt}}^{\ast}(s) - 1$ stays feasible (`s=6`: `0/1,054` negative duals on row `A` and complementary `C`, Griesmer `128 < 345`) | Computer-assisted LP verification |
| Proposition 4.1: even-`s` Norm-One MR parity dichotomy | `verifiers/trace_repair/verify_infinite_normone.py` | `142,936` rank-2 cores at `s=4`, `249,984` triples at `s=6`, `0/3,782` unrestricted pairs at `s=3`, explicit tower rank-7 certificate | Analytic proof plus finite checks |
| Theorem 2 and Proposition 4.2: exact even-`s` 4-cycle optimum $P_1^{\ast}(s), \mathrm{Total}^{\ast}(s)$ | `verifiers/trace_repair/verify_infinite_normone.py` | `60/68`b (`s=4`), `358/370`b (`s=6`), `1,928/1,944`b (`s=8`) vs. full-symbol `120 / 756 / 4,080`b (`rk 21/21, 69/69, 261/261`); `33,012` `(s,k)` pairs | Analytic proof plus finite regression |
| Theorem 3 and Corollary 5.1: Mobius pullback and `2^{s-1} - s` separation over $\mathbb{F}_q$ | `verifiers/trace_repair/verify_infinite_normone.py` | `4 / 26 / 120`b separation at `s = 4, 6, 8`; verified `s = 2..6` | Analytic proof plus finite checks |
| Theorem 4: `(q, l, z)` anchor lower bounds | `verifiers/trace_repair/verify_anchor_and_mrlrc.py` | `35 / 42 / 56 / 147 / 315`b on `RS(14,10)`, `RS(16,12)`, `RS(20,16)`, `RS(32,28)`, `RS(64,60)`; `52/52` checks | Closed form plus regression |
| Theorem 5: `T_{3x12}(0,1,2)/GF(256)` bounds and witnesses | `verifiers/trace_repair/verify_anchor_and_mrlrc.py` | `79`b universal; `82/84`b over `418,652` and `8,679,535` candidates (`8,228` `Aut(Z)`-orbits); `110/110/110`b across `66/66` pairs/site and `744 = 3 x 248` basis codewords | Analytic (`79`), computer-assisted (`82/84`), explicit witnesses |
| Norm-One 68-bit C11 SIMD codec | `verifiers/trace_repair/bench_normone_68b.c` | FIPS 180-4 SHA-256 match plus 1-bit corruption control | Codec test |
| SIMD trace-repair codecs, including ISA-L Cauchy `RS(20,16)` | `verifiers/trace_repair/bench_trace_repair_simd.c` | `85.00`b average vs. `128`b (`-33.6%`); SHA-256 match | Codec test |
| Formalized statements | `lean/trace_repair_v420/TraceRepair.lean` | Lean 4.20.0: 39 declarations, 10 theorems, standard axioms only, 0 `sorry` | Pure-kernel Lean 4 |

**Bandwidth accounting.** The three conventions below should not be mixed.

| Convention | `s = 4` | `s = 6` | `s = 8` |
|---|---:|---:|---:|
| Trace repair into Site 0 | 68b | 370b | 1,944b |
| Full symbols into Site 0 | 120b | 756b | 4,080b |
| Trace repair, with `+4s` delivery to Site 1 | 84b | 394b | 1,976b |
| Full symbols, with `+4s` delivery to Site 1 | 136b | 780b | 4,112b |
| Stateful intra-site relay aggregation (`6s`) | 24b | 36b | 48b |

### `001a`: An Unbounded Characteristic Gap for Maximally Recoverable Grid Codes

| Claim | Verifier | Recorded result | Basis |
|---|---|---|---|
| $q(m,n,1,1,1) = n^{1+o(1)}$ for fixed `m >= 4` over growing prime fields | `verify_grid_constructions.c` | Odd-prime witnesses pass Gaussian elimination | Analytic proof plus finite witnesses |
| Fixed-characteristic lower bound $\Omega_{p,m}(n^{\Omega_p(m/\log m)})$ | Manuscript | Not a finite check | Analytic proof |
| Characteristic-2 bound $\Omega(n^{1.2326...})$ at `m = 4` | Manuscript | Coupled-support slice rank | Analytic proof |
| Degree-4 rational obstruction at `m = 5, 6` | Manuscript | Not a finite check | Analytic proof |
| $q(3,n,1,1,2) \ge 2^{-1/3}n^{4/3} + (2/3)n - o(n)$ | Manuscript | Characteristic-free | Analytic proof |
| $q(5,n,1,1,h) = \Omega_h(n^2)$ for `h >= 3` | Manuscript | Characteristic-free | Analytic proof |
| Formalized statements | `lean/mr_grid_v437/`, `MRGrid1ACore.lean` and `MRGridV2Theorems.lean` | Lean 4.37.1 | Pure-kernel Lean 4 |

The manuscript is the primary basis for every asymptotic statement. For the parts that are formalized, see `lean/formalization.yaml`.

### `001b`: Characteristic-Two Maximally Recoverable Grid Codes over Small Fields

| Claim | Verifier | Recorded result | Basis |
|---|---|---|---|
| Tricolored sum-free equivalence for `T_{3xn}(1,1,1)/F_{2^d}` | Manuscript | Exact equivalence | Analytic proof |
| Exact thresholds `t(4)=6`, `t(5)=7`, `t(6)=16` | `verifiers/mr_grid/verify_t6_eq_16.c` | Live C recomputation (~0.12s) plus archived 21-shard `t(5)` DRAT receipt | Exhaustive C search plus DRAT |
| `t(7)` bounds, cycle-bisection `U_4, U_6, U_8`, and `T_{3x17}/GF(256)` non-extendability | `verifiers/mr_grid/verify_grid_constructions.c` | `28 <= t(7) <= 34` (improved to `<= 33` in follow-up bounds); `12,752,041` filtered candidate pairs covering `256^4` (`0` valid 18th columns, ~0.7s) | Full `H_E` GE plus filtered C scan |
| Quaternary `3h/4` codes and Norm-One `T_{3x17}/GF(256)` (`0x11d` and `0x11b`) | `verifiers/mr_grid/verify_quaternary_and_norm_one.c` | `142,936 x 2` cores, `1,048,575` quaternary, `4M` extremal checks (~3.5s) | Exhaustive C check |
| `GF(32)` 7-column `h = 2` exclusion and `GF(64)` width-8 witness | `verifiers/mr_grid/gf32_h2_exclusion/` | Direct extension-graph clique checks, DRAT SHA-256 digests (`drat-trim` if installed), `5,404` cores on `GF(64)` | SAT with DRAT plus graph check |
| Characteristic-2 field-size atlas and C99 `GF(256)` codec | `verifiers/mr_grid/atlas/` | 94 cells (45 exact minima, 66 over fields `<= 256`); 30/30 presets, `3,145` recovery and negative-control checks | Schema plus C99 codec test |
| `T_{3x16}(1,1,6)/GF(2^{20})` Eulerian check | `verifiers/mr_grid/verify_m3_h6_N5.c` | `29,096,784` Eulerian supports, `150k` random GE, `K_{2,8}` negative control (~0.8s) | Exhaustive C verifier |
| Formalized statements | `lean/mr_grid_v437/` | 8 Lean 4.37.1 modules (`0` `sorry`; reflective checks flagged in `formalization.yaml`) | Lean 4 |

## Expanded Verifier Matrix: Papers `002` to `012`

Status labels:

- **Live:** runs in CI via `bash verifiers/verify_all.sh`. Stages 1–8 verify `001a`, `001b`, and `001c`; Stage 9 runs live C/Python verifiers for `003`, `005` (`near_mr_gf256.c`), `007` (`verify_flash_wa_limits.py`), and `010` (`verify_hi_nested_net.py`), audits all 9 staged pure-kernel Lean 4 modules (`0 sorry`, `0 custom axioms`, `0 native_decide`; all 9 also compile cleanly under Lean 4.37.1), and checks concrete schema and numerical invariants in frozen receipts for `004`, `005`, `006`, `008`, `011`, and `012` (`--full` also replays `008`'s 100-digit Darboux-Mills bounds).
- **Staged:** extended per-paper scripts or full trace-replay benchmarks held in each preprint folder. Some scripts run standalone without external data (`004` theory core, `006`, `008`, `011`, `012` synthetic suite), while others require external public datasets not committed to this repository (`004` raw 39-cluster dump, `005` raw Backblaze/Alibaba extracts, `007` external Mooncake/Qwen JSONL traces).
- **Hardware / Unbundled Kernels:** results that require named GPU, NVMe, or WAN hardware and do not run in GitHub Actions CI. **Important:** `002` (C GFNI/NEON codec) and `009` (CUDA kernels) are not bundled in this repository yet; those folders currently ship their manuscripts, Lean 4 formalizations (`lean/staged/`), and figure generators.

A result marked *Staged* or *Hardware* is reported by its paper. A passing CI badge does not re-execute staged scripts, external-data pipelines, or hardware kernels.

| Paper | Staged checks / bundled code | Recorded result | Hardware-dependent or external-data results |
|---|---|---|---|
| `002` | Manuscripts, figure scripts, 4 Lean modules in `lean/staged/` (C GFNI/NEON codec not bundled yet) | 10/10 exact cells; `11/11` Euler layouts checked to `161,051` words; `4,982` lines (`222` theorems) of pure-kernel Lean 4 | **Zen 5, Apple M4 Pro:** `1.29x` to `1.55x` vs. LESS. **Dual-KIOXIA Gen5 NVMe (`O_DIRECT`):** `1.36x` to `2.45x` |
| `003` | `libtrace_repair` C11 codec & `verify_balanced_clay.py` (run live in Stage 9) | 64 to 17 worst-case runs | **Normalized single-link WAN HTTP, 104.6 ms RTT:** `261.3 ms` (Norm-One 60b P1; 68b four-cycle), `921.8 ms` 64-GET Clay (`8` RTT batches), `318.4 ms` balanced Clay. **NVMe:** `7.15` to `3.57 ms` at `QD=1`. **CPU:** `23.2` to `88.5 GB/s` |
| `004` | `verify_nine_reversals_and_mixed.py` (runs standalone for theory/synthetic LPs; raw 39-cluster dump external) | `858` exact-rational primal-dual certificates, `85` Bernstein certificates | External anonymized 39-cluster topology dump for live-fleet sweep |
| `005` | `near_mr_gf256.c` (runs live in Stage 9); `analyze_durability_ceiling.py` (needs external raw extracts); `DurabilityDualCertificates.lean` | `52/52` exact rational Sturm duals, `26/26` rational primals; `4.24` nine ceiling at 95% confidence | Needs external Backblaze Drive Stats and Alibaba Cloud FAST '21 raw dataset extracts |
| `006` | `hamr_cloud_format_model.py` (standalone), `CloudFormatPMDS.lean`, receipt checked in Stage 9 | `70,403` rank checks; `1,750/1,750` SHA-256 checks; `13.71` nines (`+8.12` vs. 1 MiB RS; `+1.40` vs. 4 KiB RS); `+3.94%–12.45%` EOL-adjusted (`+6.63%–16.35%` pre-EOL); `398` lines of Lean 4 | **ARM64 NEON:** `45.6` to `57.7 GB/s` (C codec reported in paper) |
| `007` | `verify_flash_wa_limits.py` (runs live in Stage 9 when `numpy` installed); `verify_kv_matched_controls.py` (needs external JSONL traces) | `1,049` automated checks | External Mooncake/Qwen JSONL traces (`1.26M` KV-cache reuse spans, `4.0x` to `4.6x` matched-control excess WA jump) |
| `008` | `ForgeRepairSafety.lean`, `forge_dst_sim.py` (standalone), `certified_nines_bound.py` (`--full` in Stage 9) | `38` theorems; `10,000` histories and `800,000` steps with zero violations; `20/20` mutants caught; 100-digit enclosures | None |
| `009` | Manuscripts, figure scripts, 2 Lean modules in `lean/staged/` (CUDA kernels not bundled yet) | `1,011` lines (`42` public / `54` total theorems) of pure-kernel Lean 4 | **One 80 GB H100:** `BIGANN-1B` in `70.22 GB`, `10,000/10,000` exact at `359.5 QPS`; exact sparse top-k `B = 4 x 1M` contexts (vs. dense BF16, 1M perplexity `10.50 -> 15.21` uncompensated) |
| `010` | `verify_hi_nested_net.py` (runs live in Stage 9), C source (`canon_vamana*.c`) | Bit-exact canonical roots from `20K` to `1,000,000` vectors; `2.04 KB` proofs | **Zen 5 AVX-512 VNNI:** `0.50 ms` root updates (`1.41x` to `2.71x` vs. single-thread HNSW) |
| `011` | `sim_ouroboros_bifurcation.py` (standalone using bundled trace calibration), `OuroborosBifurcation.lean` | `262,309` trace requests; `0/48` simulated cap collapses; `815` lines of Lean 4 | Raw Mooncake/Qwen trace ingestion external (calibrated summary bundled in `ouroboros_results.json`) |
| `012` | `eval_certified_kv.py` (standalone Python/NumPy synthetic & brute-force suite) | `0/3,426` synthetic & vertex checks (`450` brute-force + `1,296` synthetic 16K + `1,680` argmax); `52.6%–57.2%` of FP8-KV on calibrated synthetic sink/retrieval heads; `0.018 ms` CPU argmax pass | **A100, 28-layer `Qwen2.5-7B-Instruct`:** `0/1,792` deterministic violations per length (`8K/16K`), `92.9%–95.8%` realized within-5% accuracy at `~58%–59%` of FP8-KV modeled packed payload, `6.14%–6.75%` strict deterministic 4-bit certification (`0.00%` all-layer linear proxy) |

### Reading the Hardware Results

- **`002` and `009`:** The C GFNI/NEON codec (`002`) and CUDA kernels (`009`) are not bundled in this repository yet; only the manuscripts, Lean 4 formalizations, and figure scripts are shipped here.
- **`003`:** Trace-repair helpers read their full local shard. NVMe layouts converge at deep queues (`QD=16..32` with `io_uring`), so the `QD=1` gain should not be extrapolated. The HDD figures (`515` to `186 ms`) come from a model.
- **`005`:** The analysis places virtual `RS(14,10)` stripes on public drive-failure data. It does not measure the durability of any production service.
- **`009`:** Exactness for 1M-token LLM serving is relative to sparse top-k selection, not full dense attention (`10.50 -> 15.21` perplexity at 1M uncompensated). The paper also includes a negative result on Hopper SM90a WGMMA, where the L2 epilogue sets the limit.
- **`010`:** Query speed is lower than that of unconstrained single-thread approximate graph indexes.
- **`012`:** The `52.6%–57.2%` sub-FP8 footprint and `0/3,426` checks come from calibrated synthetic heads and brute-force vertex verification (`eval_certified_kv.py`); on real `Qwen2.5-7B-Instruct` A100 activations, strict deterministic 4-bit certification passes on `6.14%–6.75%` of head queries (`0/1,792` violations per length).

## Reporting a Failure

Open a GitHub issue with the command, the mode, the commit hash, your operating system, compiler, and CPU, and the full output. For a suspected error in a proof, name the paper, version, and statement number. You can also write to [james@fil.org](mailto:james@fil.org).
