# Lean 4 Formalizations

This directory contains standalone Lean 4 formalizations (with no Mathlib dependency) for preprints `001a`, `001b`, and `001c`, together with the machine-readable manifest [`formalization.yaml`](formalization.yaml).

## Projects and Toolchains

1. **`mr_grid_v437/`** (`leanprover/lean4:v4.37.1`, 8 modules, 125 public / 247 total theorems):
   - Covers selected algebraic steps of `001a` and `001b`.
   - 7 of 8 modules are pure-kernel (`0 sorry`, `0 native_decide`, `0 custom axioms`).
   - 1 module (`Brief10Bijection.lean`) uses `native_decide` (9 occurrences) for Boolean search evaluation (`canReachF2_4`) and finite witness checks; its symbolic equivalence theorems (`mr_grid_3_iff_tcsf`, `tcsf_translate`) are pure-kernel.
2. **`trace_repair_v420/`** (`leanprover/lean4:v4.20.0`, pinned via `lean-toolchain`, 1 module, 39 public theorems):
   - Covers the 7 substantive trace-repair recovery and $\mathrm{GF}(256)[0\text{x}11\text{d}]$ field theorems of `001c` (plus arithmetic helper lemmas).
   - Pure-kernel (`0 sorry`, `0 native_decide`, `0 custom axioms`), accompanied by the recorded compiler and `#print axioms` output in `lean_trace_repair.log`.

## Building and Kernel Replay

Install `elan` (the Lean toolchain manager), then build and run Lean kernel replay:

```bash
# Build all 8 MR-grid modules (Lean 4.37.1; no Mathlib download required)
(cd lean/mr_grid_v437 && lake build)

# Replay compiled .olean declarations in the Lean kernel
(cd lean/mr_grid_v437 && lake env leanchecker StorageConjectures)

# Optional (slower): fresh-environment replay of the entire imported closure
(cd lean/mr_grid_v437 && lake env leanchecker --fresh MRGrid)
```

For `TraceRepair.lean` (Lean 4.20.0; `cd` into the directory so `elan` picks up `lean-toolchain`):

```bash
(cd lean/trace_repair_v420 && lean TraceRepair.lean)
```

Static checks (verifying declaration counts against [`formalization.yaml`](formalization.yaml), `0 sorry`, `0 custom axioms`, and `0 native_decide` across the 8 pure-kernel modules) also run inside `bash verifiers/verify_all.sh` when `lake`/`lean` are absent, and report live Lean builds as skipped unless those tools are installed.

## Verification Scope and Boundaries

The formalizations cover selected algebraic steps, not entire manuscripts. The table below separates what is proved in Lean from what is proved analytically in the manuscripts or checked by C/Python/DRAT verifiers. Module names such as `Brief10*` and `Moon05EvenWeightFrobenius` are historical internal names retained to preserve declaration paths. See [`formalization.yaml`](formalization.yaml) for the full per-module mapping.

| Module | Toolchain | Public / Total Theorems | Kernel Tier | Mechanized in Lean 4 | Remaining Analytic or C/DRAT Scope |
| :-- | :-- | :-: | :-- | :-- | :-- |
| `MRGrid1ACore.lean` | `v4.37.1` | 34 / 49 | Pure kernel (`0 sorry`, `0 native_decide`) | `001a` Lemma 3.1 base-$B$ digit-lifting induction, selected steps of Theorem 2 (falling-factorial/binomial degree drop and Newton finite-difference contradiction mod $p^s$), Proposition A.1 maximal-arc obstruction | Behrend-style $R$-solution-free density assembly, prime-power group-algebra embedding $(\mathbb{Z}/p^s\mathbb{Z})[\mathbb{F}_p^d]$, and asymptotic parameter optimization in `001a` |
| `MRGridV2Theorems.lean` | `v4.37.1` | 42 / 85 | Pure kernel (`0 sorry`, `0 native_decide`) | `001a` Theorem A.1 discrete Cauchy-Schwarz and shifted-quartic inequalities; `001b` cycle-bisection crossing sufficiency and $U_4, U_6, U_8$ checks; even-$h$ packing implication under explicit `Function.Injective` hypotheses (`001b` Thm. 4); Remark 3.1 algebraic implication from assumed energy inequalities | Incidence-geometry multiplicity derivation (`001a`), combinatorial injectivity of $\Phi$ (`001b` Thm. 4), energy inequalities (`001b` Rem. 3.1), general-$m \ge 9$ recursion, and C GE witness checks (`verify_grid_constructions.c`) |
| `Brief10Bijection.lean` | `v4.37.1` | 11 / 14 | Reflective (`0 sorry`, 9 `native_decide`) | Symbolic $T_{3\times n}(1,1,1) \iff \mathrm{TCSF}(\mathbb{F}_2^d)$ equivalence and translation invariance (pure kernel); `native_decide` evaluation of `canReachF2_4` and explicit small-field witnesses | Search completeness of `canReachF2_4` relative to the $\mathrm{TCSF}$ definition, analytic proof of $t(4) = 6$, and independent C full-$H_E$ GE re-verification (`verify_saved_witnesses.c`) |
| `Brief10MooreBridge.lean` | `v4.37.1` | 2 / 21 | Pure kernel (`0 sorry`, `0 native_decide`) | Arbitrary-$h$ $\mathbb{F}_2$-independence to $R$-linear independence for Frobenius/Moore towers; Eulerian nonvanishing implies unique recovery | Total unimodularity of the bipartite grid incidence matrix $H_{\text{grid}}$ (standard graph theory cited in `001b`) |
| `Brief10QuaternaryAndNormOne.lean` | `v4.37.1` | 7 / 23 | Pure kernel (`0 sorry`, `0 native_decide`) | $\mathbb{F}_4$ Frobenius moment closure, $(3/4)h$ dimension bound $D_4(h)$, norm-one 4-column $\theta$-singularity contradiction, pigeonhole implication $n^2 \le q$ from an assumed injective map $\mathrm{Fin}\,n \times \mathrm{Fin}\,n \to \mathrm{Fin}\,q$ | Analytic proof of injectivity of $(i,j) \mapsto a_i + b_j$ for Moore towers, complete rank-2 core case enumeration, and exhaustive $256^4$ non-extendability (`verify_quaternary_and_norm_one.c`, `verify_grid_constructions.c`) |
| `Brief10DegreeSensitive.lean` | `v4.37.1` | 11 / 23 | Pure kernel (`0 sorry`, `0 native_decide`) | Characteristic-2 cubic Sidon and Vandermonde elimination, Eulerian degree-4 cycle-rank classification for $h \in \{2, 3, 4, 6\}$, $K_{2,5}$ / $K_{2,6}$ threshold at $h = 5$ | Construction packaging and large-grid C verification (`verify_m3_h6_N5.c`, `m3_h6_N5_receipt.json`) |
| `Brief10SublinearH.lean` | `v4.37.1` | 5 / 5 | Pure kernel (`0 sorry`, `0 native_decide`) | General-$m$ Eulerian pigeonhole minimum row degree bound and improved linear exponent (slope $5/6$) table $D_3(h) = 2 + \lfloor (h-1)/2 \rfloor + \lfloor (h-1)/3 \rfloor$ | Connection to BCH parity-check columns (analytic in `001b` Appendix A) |
| `Moon05EvenWeightFrobenius.lean` | `v4.37.1` | 13 / 27 | Pure kernel (`0 sorry`, `0 native_decide`) | Even-weight Frobenius fixed-field moment closure, Vandermonde recovery, and double-counting implication $4n - 6 \le q$ under chord/hexagon-total and direction-capacity hypotheses | Geometric derivation of capacity hypotheses (`001b` Prop. B.2) and SAT/DRAT + 4-clique census excluding 7-column $T_{3\times 7}(1,1,2)/\mathrm{GF}(32)$ (`verifiers/mr_grid/gf32_h2_exclusion/`) |
| `TraceRepair.lean` | `v4.20.0` | 39 / 39 | Pure kernel (`0 sorry`, `0 native_decide`) | 7 substantive theorems: $\mathbb{F}_2^m$ dual-basis recovery, linear trace-repair reconstruction, subspace-compressed helper exactness, end-to-end compressed trace repair, and $\mathrm{GF}(256)[0\text{x}11\text{d}]$ trace nondegeneracy/biorthogonality; plus arithmetic consequences of assumed cardinality/bandwidth inequalities | MR-grid injectivity and lower-bound proofs (`001c` Sec. 3), general RS/MR-LRC repair constructions, exhaustive baseline/gateway searches, and C11 SIMD codecs (`verifiers/trace_repair/`) |
