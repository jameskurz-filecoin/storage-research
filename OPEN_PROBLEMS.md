# Open Problems

Nine questions left open by the papers in this repository. Each entry gives the question, what we know, and why an answer would matter. Partial results, counterexamples, and negative results are all welcome.

| # | Problem | Papers |
|---|---|---|
| [1](#1-the-values-of-t7-and-t8) | The values of `t(7)` and `t(8)` | `001b` |
| [2](#2-the-t_3x12012-trace-repair-gap) | The `T_{3x12}(0,1,2)` trace-repair gap | `001c` |
| [3](#3-norm-one-mr-parity-for-odd-s) | Norm-One MR parity for odd `s` | `001c`, `001b` |
| [4](#4-subline-repair-at-higher-extension-and-redundancy) | Subline repair at higher extension and redundancy | `001c` |
| [5](#5-the-fixed-characteristic-exponent) | The fixed-characteristic exponent | `001a` |
| [6](#6-balanced-clay-run-counts) | Balanced Clay run counts | `002`, `003` |
| [7](#7-finite-block-write-amplification-under-correlated-lifetimes) | Finite-block write amplification under correlated lifetimes | `007` |
| [8](#8-the-query-cost-of-history-independence) | The query cost of history independence | `010` |
| [9](#9-concurrency-caps-for-mixed-tenants) | Concurrency caps for mixed tenants | `011`, `012` |

## Pillar 01: Multi-Region Coding and Repair

### 1. The values of `t(7)` and `t(8)`

**Question.** What is the exact value of `t(7)`, the tricolored sum-free quantity that governs `T_{3xn}(1,1,1)` grids over `F_{2^7}`? What bounds can be proved for `t(8)`?

**Status.** `28 <= t(7) <= 33`. Paper `001b` proves an upper bound of 34, and follow-up bounds improve it to 33. The smaller values are exact: `t(4) = 6`, `t(5) = 7` (DRAT), and `t(6) = 16` (exhaustive search).

**Why it matters.** The equivalence is exact, so each value settles which grids exist over that field. `t(8)` corresponds to `GF(256)`, the byte field used by most storage codecs.

### 2. The `T_{3x12}(0,1,2)` trace-repair gap

**Question.** For the non-aligned `T_{3x12}(0,1,2)` grid over `GF(256)`, what is the exact binary-linear repair bandwidth $B_{\mathrm{lin}}^{\ast}(Z)$?

**Status.** $84 \le B_{\mathrm{lin}}^{\ast}(Z) \le 110$ bits. The lower bound is computer-assisted, using `Aut(Z)`-orbit elimination. The upper bound comes from explicit witnesses at `110/110/110` bits, uniform across all `66/66` pairs per site. The universal analytic lower bound is 79 bits.

**Why it matters.** Paper `001c` finds exact optima where the code has subline structure. This grid tests whether similar precision is possible without that alignment, at a size close to practical three-site deployments.

### 3. Norm-One MR parity for odd `s`

**Question.** For odd `s >= 5`, is there a parity assignment that makes the Norm-One grid `T_{3 x (2^s+1)}(1,1,2)` over `F_{2^{2s}}` maximally recoverable, using multipliers outside the subfield `F_{2^s}`?

**Status.** Paper `001c` proves the exact even-`s` parity dichotomy for subfield multipliers and rules out all `3,782` unrestricted multiplier pairs at `s = 3`. Its subline repair optimum holds for all `s >= 3`, so the missing piece for odd `s >= 5` is whether non-subfield multipliers can form an MR grid. One structural difference is that 3 divides `2^s + 1` exactly when `s` is odd.

**Why it matters.** A construction would extend the exact repair result to the odd half of the family. An impossibility proof would show that the parity restriction is intrinsic.

### 4. Subline repair at higher extension and redundancy

**Question.** Let a Reed-Solomon code over `F_{q^t}` have its evaluation points on an `F_q`-subline, with redundancy `r`. What is the exact binary-linear repair bandwidth when `t >= 3` and `r >= 3`?

**Status.** Paper `001c` solves the quadratic-extension case `t = 2` for off-conic `[q+2, q-1]` codes, which have redundancy 3. The proof relies on the two reguli of the quadric $Q^+(3,q)$, a tool specific to that setting.

**Why it matters.** Wider codes with more parity are common in practice. An answer would also show whether the rigidity argument reflects a general principle or a feature of low dimension.

### 5. The fixed-characteristic exponent

**Question.** For fixed `m >= 5` and fixed characteristic `p`, what is the exact exponent of `n` in the minimum field size `q(m, n, 1, 1, 1)`?

**Status.** Paper `001a` proves a lower bound of $\Omega_{p,m}(n^{\Omega_p(m/\log m)})$, which grows without bound in `m`. At `m = 4` in characteristic 2, the bound is $\Omega(n^{1.2326...})$. There is a degree-4 rational obstruction at `m = 5, 6`. Matching upper bounds are open.

**Why it matters.** Storage hardware favors characteristic 2, while prime fields need only $n^{1+o(1)}$. The exact exponent would give the true cost of staying in binary fields.

### 6. Balanced Clay run counts

**Question.** Order the sub-chunks of a Clay code on the grid `[r]^d` along a line. For general `(d, r)`, what is the smallest possible worst-case number of contiguous runs that any single repair must read, and which orderings attain it?

**Status.** Paper `002` proves a universal minimax lower bound, exactness for the two-dimensional serpentine family for all `r >= 2`, an Euler-tour construction when `r` is at least twice the dimension, and 10 exact small cases, including `R(3,3)=4`, `R(3,4)=7`, and `R(3,5)=17`. Paper `003` gives a balanced `[4]^4` ordering with 17 runs, down from 64.

**Why it matters.** Each run is a separate seek or ranged GET. In paper `003`, reordering alone cut Clay WAN transfer latency from `921.8` to `318.4 ms` at `c=8`, with no change to the code.

## Pillar 02: Durability, Flash, and Hardware Physics

### 7. Finite-block write amplification under correlated lifetimes

**Question.** For a device with finitely many erase blocks and a fixed number of NVMe FDP streams, what is the best achievable write amplification when data lifetimes are correlated? Is there an explicit, non-asymptotic converse?

**Status.** Paper `007` gives the critical active physical-RU count $S_c(\rho) = e^{h_{1/2}(T)} / (2\rho L)$, which evaluates to `28.57` at `7%` over-provisioning with exponential lifetimes. Its trace study finds a `4.0x` to `4.6x` excess write-amplification jump from correlated group deaths. A finite-block converse that includes this correlation is open.

**Why it matters.** LLM KV-cache entries often die in groups. A finite converse would tell device and host designers how much of the measured excess can be removed by better placement.

## Pillar 03: AI Serving and Vector Search

### 8. The query cost of history independence

**Question.** Must a strongly history-independent index for approximate nearest neighbor search be slower to query than an unconstrained one at the same recall and space? Prove a lower bound, or give an index that closes the gap.

**Status.** Paper `010` builds an index whose 256-bit Merkle root is identical for any insert/delete order, up to `1,000,000` vectors. It reports a query-speed cost relative to unconstrained single-thread approximate graph indexes. We have no lower bound showing that this cost is necessary.

**Why it matters.** Verifiable deletion is useful wherever data must be provably removed. A lower bound would set its price, and a faster index would widen its use.

### 9. Concurrency caps for mixed tenants

**Question.** When tenants have different prompt lengths, reuse patterns, and service targets, and KV-cache blocks can be offloaded to a slower tier, what admission rule prevents throughput collapse at the lowest capacity cost? Is a static cap per tenant enough?

**Status.** Paper `011` treats a single scalar model. The static cap $N^{\ast} = \lfloor (M_T - M^{\ast})/L_a \rfloor$ gives `0/48` simulated collapses, sheds `0%` of requests, and costs `0.060%` of analytical peak capacity. Mixed tenants and offloading add dimensions, and the one-curve reduction may no longer apply.

**Why it matters.** Production clusters are shared and tiered. The paper also shows that better eviction policies widen the collapse window, so improving the cache alone may not stabilize the system.

## How to Contribute or Claim Progress

- **Open an issue** with the problem number in the title. Partial bounds and failed approaches are useful.
- **Send a pull request** if you have a proof, certificate, or program. Include the exact claim, a way to check it, and the expected result.
- **Email** [james@fil.org](mailto:james@fil.org) to discuss an idea before making it public.

State which parts are proved, which are computed, and which are conjectured. Accepted progress will be credited here and recorded in [ERRATA.md](ERRATA.md).
