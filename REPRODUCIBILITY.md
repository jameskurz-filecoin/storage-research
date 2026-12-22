# Reproducibility Guide & Theorem-to-Verifier Matrix

This document maps every computational claim and theorem across preprints `001a`, `001b`, and `001c` to its exact standalone verifier script, expected output line, and verification trust boundary.

## Verification Scope & Trust Boundaries

| Layer | Scope | Requirements / Trust Boundary |
| :-- | :-- | :-- |
| **Analytic proofs** | Asymptotic constructions, polynomial-method bounds, $Q^+(3,q)$ regulus rigidity, and combinatorial reductions in the manuscripts | Mathematical review |
| **Pure-kernel Lean 4** | Selected algebraic lemmas, binomial degree-drop identities, Frobenius moment closures, Moore-tower bridges, and binary trace-recovery identities | Lean 4 kernel (`v4.37.1` / `v4.20.0`; see [`lean/README.md`](lean/README.md)) |
| **Reflective Lean 4** | Finite search evaluation and witness checks in `Brief10Bijection.lean` using `native_decide` | Lean 4 compiler and kernel (flagged in [`lean/formalization.yaml`](lean/formalization.yaml)) |
| **Zero-import Python verifiers** | Exact finite-field arithmetic, rational Krawtchouk/MacWilliams checks, exhaustive $\mathrm{Aut}(Z)$-orbit elimination, and bit-exact binary basis codeword decoding for `001c` | Python 3.9+ standard library only (assertions enabled; do not pass `-O`) |
| **DRAT & exhaustive C search** | Exhaustive C enumeration for $t(4)=6, t(5)=7, t(6)=16$; compressed DRAT proofs and extension graphs for $\mathrm{GF}(32)$ 7-column $h=2$ exclusion; exhaustive $256^4$ non-extendability search for $T_{3\times 17}(1,1,2)/\mathrm{GF}(256)$ | C99/C11 compiler, `drat-trim` (optional replay) |
| **C full-matrix Gaussian elimination** | Explicit MR grid witnesses across minimal erasure cores with positive and negative controls, plus the C99 $\mathrm{GF}(256)[\texttt{0x11b}]$ atlas codec test suite | C99/C11 compiler |
| **Buffer-isolated SIMD codecs** | Trace-repair encoders and decoders with AVX-512 GFNI, ARM64 NEON, and portable scalar C11 checking bit-exact recovery via FIPS 180-4 SHA-256 digests and 1-bit corruption controls | C11 compiler and target CPU |

## One-Command Full Verification

```bash
# Default 8-stage suite (~15-30s on modern CPU):
bash verifiers/verify_all.sh

# Portable build (no -march=native; uses -DP2_PORTABLE_SCALAR for bench_normone_68b.c):
bash verifiers/verify_all.sh --portable

# Extended suite (adds all-pair MR-LRC sweep and 16 MiB throughput benchmarks):
bash verifiers/verify_all.sh --full
```

Live Lean builds (`lake`, `lean`) and `drat-trim` replay run automatically when those binaries are on `PATH`, and are reported explicitly as skipped otherwise.

---

## Theorem-to-Verifier Map

### Paper `001c` (v3): *Exact Bit-Level Trace-Repair Bandwidth on a Baer Subline, with Applications to Multi-Site Maximally Recoverable Grid Codes*

| Result in `001c/paper.pdf` | Command | Expected Verification Line |
| :--- | :--- | :--- |
| **Theorem 1** ($P_1^*, B_{\mathrm{unt}}^*$ all $s \ge 3$, $\Gamma$ adjoint identity, $s=3$ edge case, $Q^+(3,q)$ character bound) | `python3 verifiers/trace_repair/verify_infinite_normone.py` | `Boolean degree-<=2 character bound (n=5): ALL 32,767 nonzero forms satisfy \|sum\| <= 16` and `s=3 untouched B=16 survivors: R1=[2^5,3^2], R2=[2^6,4]; E=2 profile (5,4,4,4,3,3,3) fails 16 > 15 [PASS]` |
| **Proposition 3.1** (Complete mixed-alphabet Delsarte LP separation: row $A$, complementary $C$ with dist $\ge 4$, ordered integrality, Griesmer, $s \in \{3,4,5,6\}$) | `python3 verifiers/trace_repair/verify_infinite_normone.py` | `s=6 (forbidden B_unt*-1=345b, m1=33, m2=30): row A 0/1,054 neg duals, comp C (dim=387, dist>=4) 0/1,054 neg duals, all ordered counts integral >=0, Griesmer=128<345 [PASS]` |
| **Proposition 4.1** (Even-$s$ MR dichotomy; $142{,}936$ rank-2 cores at $s=4$; $249{,}984$ triples at $s=6$; $0/3{,}782$ at $s=3$ + tower rank-7 cert) | `python3 verifiers/trace_repair/verify_infinite_normone.py` | `s=4 ... checked ALL 3,360 normalized theta-core triples + ALL 142,936 rank-2 cores ... -> 0 failures` and `s=3 explicit tower-field certificate (r=2, t=4, cols=(1, 8, 22, 50)): syndromes (9, 8), (40, 5), det=0, rank(H_E)=7 < 8 [PASS]` |
| **Theorem 2 & Proposition 4.2** (Exact per-shard 4-cycle optimum $\mathrm{Total}^*(s)$ at $s=4,6,8$; endpoint-inclusive Site-0 full-symbol baseline $2s(q-1)=120/756/4{,}080$b; generalized-$k$ reduction $3 \le s \le 128$; rack-aware $6s$) | `python3 verifiers/trace_repair/verify_infinite_normone.py` | `s=4 ... P1=60b ... Total=68b ... Full_Site0=120b [rk=21/21]; w/S1-deliv=84/136b`, `s=6 ... Total=370b ... Full_Site0=756b [rk=69/69]`, `s=8 ... Total=1944b ... Full_Site0=4080b [rk=261/261]`, `Verified ALL 33,012 (s, k) pairs ... -> 0 exceptions [PASS]` |
| **Theorem 3 & Corollary 5.1** (M\"obius pullback, off-conic $(q+2)$-arc, $\mathbb{F}_q$ optimum $s 2^s$, $2^{s-1}-s$ separation, on-conic GRS targets) | `python3 verifiers/trace_repair/verify_infinite_normone.py` | `s=6 (q=64, n=65): Mobius U<->P^1(F_q) VERIFIED, (q+2)-arc MDS VERIFIED, P1*=358b vs F_q-opt=384b (separation=26b = 2^5-6)` |
| **Theorem 4** (Generalized $(q,\ell,z)$ anchor bound, $35/42/56/147/315$b, $52/52$ regression checks) | `python3 verifiers/trace_repair/verify_anchor_and_mrlrc.py` | `RS(32,28)/GF(65536) simultaneous-anchor 147b obstruction verified: b1=b2=b3=b4=4 => 259 > 255 [PASS]` and `52-case regression suite: 52/52 PASSED with 0 violations` |
| **Theorem 5** (4,112 Baer sublines, 1,820 tag sets, 79b universal LB, exhaustive 82/84b $\mathrm{Aut}(Z)$-orbit elimination, 110/110/110b witnesses across 66/66 pairs & 744 basis codewords) | `python3 verifiers/trace_repair/verify_anchor_and_mrlrc.py` | `EXHAUSTIVE affine-plane (LB=84b) ... 8,228 Aut(Z)-orbits = ALL 8,679,535 labeled candidates ... -> 0 valid pairs` and `site{0,1,2} ... WAN=110b, 66/66 pairs rank 8, 248/248 binary basis codewords bit-exact [PASS]` |
| **Companion SIMD Codecs & ISA-L `RS(20,16)`** (`bench_normone_68b.c`, `bench_trace_repair_simd.c`, `verify_lb_theorem.py`, `TraceRepair.lean`) | `bash verifiers/verify_all.sh` (Stages 1, 7, 8) | `[PASS] Stage 7` & `[PASS] Stage 8` (SHA-256 bit-exact + 1-bit flip negative controls; Lean `TraceRepair.lean` 10/10 axioms, 0 `sorry`) |

### Paper `001a` (v2): *An Unbounded Characteristic Gap for Maximally Recoverable Grid Codes*

| Result in `001a/paper.pdf` | Verifier / Module | Verification Scope |
| :--- | :--- | :--- |
| Odd-prime rank-1 ($T_{4\times 6}/\mathbb{F}_{257}$) & $h=2$ ($T_{3\times 5}/\mathbb{F}_{29}$) witnesses | `verifiers/mr_grid/verify_grid_constructions.c` (Stage 5) | Full $H_E$ Gaussian elimination (`0` failures) |
| Binomial degree-drop, group-algebra lifting, coupled-support $m=4$ slice rank | `lean/mr_grid_v437/` (`MRGrid1ACore.lean`, `MRGridV2Theorems.lean`) | Pure-kernel Lean 4.37.1 (`0` `sorry`, `0` custom axioms) |

### Paper `001b` (v2): *Characteristic-Two Maximally Recoverable Grid Codes over Small Fields*

| Result in `001b/paper.pdf` | Verifier / Module | Verification Scope |
| :--- | :--- | :--- |
| Exact TCSF thresholds $t(4)=6, t(5)=7, t(6)=16$ | `verifiers/mr_grid/verify_t6_eq_16.c` (Stage 3) | Exhaustive C enumeration + archived 21-shard $t(5)$ DRAT receipt |
| $t(7) \ge 28$, cycle-bisection $U_4, U_6, U_8$, exhaustive $256^4$ non-extendability of $T_{3\times 17}/\mathrm{GF}(256)$ | `verifiers/mr_grid/verify_grid_constructions.c` (Stage 5) | Full $H_E$ GE + 0/4.29B extensions |
| Norm-One $T_{3\times 17}/\mathrm{GF}(256)$ (`0x11d` & `0x11b`) + Quaternary $3h/4$ | `verifiers/mr_grid/verify_quaternary_and_norm_one.c` (Stage 4) | $142{,}936 \times 2$ cores, $1{,}048{,}575$ quaternary + $4\text{M}$ extremal checks |
| $\mathrm{GF}(32)$ 7-column $h=2$ exclusion & $\mathrm{GF}(64)$ width-8 witness | `verifiers/mr_grid/gf32_h2_exclusion/` (Stage 6) | Direct clique checks + SHA-256 DRAT digests + 5,404 cores |
| 94-cell MR-grid field-size atlas + C99 `GF(256)` codec | `verifiers/mr_grid/atlas/` (Stage 5) | 94-cell schema + 30/30 presets (3,145 recovery/neg-control checks) |
| $T_{3\times 16}(1,1,6)/\mathrm{GF}(2^{20})$ Eulerian check | `verifiers/mr_grid/verify_m3_h6_N5.c` (Stage 5) | 29,096,784 Eulerian supports + 150k GE + $K_{2,8}$ negative control |
