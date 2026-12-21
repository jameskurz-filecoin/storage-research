# History

Material releases, manuscript splits, corrections, and Zenodo DOI updates are recorded below in reverse chronological order.

## 2026-12-21

- **Zenodo publications (Published Dec 21, 2026) and v1/v2 manuscript split:**
  - Split the v1 characteristic-2 MR grid preprint (`10.5281/zenodo.25495425`, Concept DOI `10.5281/zenodo.25495424`) into two published manuscripts:
    - `001a` (`10.5281/zenodo.25500824`, Published Dec 21, 2026): *An Unbounded Characteristic Gap for Maximally Recoverable Grid Codes* (23 pp), settling $q(m, n, 1, 1, 1) = n^{1+o(1)}$ outright for every fixed $m \ge 3$ (attained over growing prime fields), proving the fixed-characteristic group-algebra lower bounds and coupled-support $m = 4$ slice-rank upgrade, and establishing characteristic-free $h \ge 2$ lower bounds. Updated `001a` for arXiv submission to highlight settling $q(m, n, 1, 1, 1) = n^{1+o(1)}$ outright in the Abstract and Section 1.1, cite `001b` Version 2 (`10.5281/zenodo.25501121`, Concept DOI `10.5281/zenodo.25495424`, v1 `10.5281/zenodo.25495425`), and link this public repository directly in the verification disclosure.
    - `001b` v2 (`10.5281/zenodo.25501121`, Published Dec 21, 2026; Version 2 of `10.5281/zenodo.25495425`, Concept DOI `10.5281/zenodo.25495424`): *Characteristic-Two Maximally Recoverable Grid Codes over Small Fields* (22 pp full + 6 pp ISIT 2027), covering the TCSF equivalence, $t(4..6)$ and $28 \le t(7) \le 34$, cycle-bisection tensor codes, quaternary $(3/4)h$ construction, norm-one family, $\mathrm{GF}(32)$ 7-column DRAT exclusion, and 94-cell field-size atlas.
  - Published `001c` (`10.5281/zenodo.25495473`, Published Dec 21, 2026): *Zero-Migration Trace Repair for Multi-Site Maximally Recoverable Grid Codes and Wide-Stripe Reed-Solomon Arrays* (21 pp full + 6 pp ISIT 2027).
- **Pre-release verification and errata cleanup:**
  - Corrected the $T_{3\times 3}(1,1,2)$ total erasure core count in `001b` and `mr_grid_field_atlas_receipt.json` from 36 to 39 (15 rank-1 + 24 rank-2), and corrected check counts at $n = 8$ (5,404) and $n = 10$ (14,760).
  - Reconciled `mr_grid_field_atlas_receipt.json` schema (`q_verified_ub: null` with separate `analytic_ub: 32768` on the analytic-only $T_{3\times 32}(1,1,3)$ cell; explicit `q_min_exact: 64` on $T_{4\times 8}(1,1,1)$; separated heuristic search lower bounds from proven lower bounds on nonexact $a = 2$ cells).
  - Included the C99 $\mathrm{GF}(256)[0\text{x}11\text{b}]$ atlas codec sources (`mr_grid_gf256_codec.{h,c}`, `test_and_bench_codec.c`, `atlas_search.c`, `atlas_precision.c`), `verify_m3_h6_N5.c`, and `gf32_h2_exclusion/q64_affine_n8.json`, integrating their checks into `verifiers/verify_all.sh`.
  - Removed an unused, invalid $h = 3$ prototype from `verifiers/trace_repair/mr_grid_trace_repair.py`, standardized MR-LRC topology labels to $T_{3\times n}(0, 1, 2)$, fixed Linux CPU metadata detection in `verify_exact_baselines_and_pairs.py`, pinned `lean/trace_repair_v420/lean-toolchain` to `v4.20.0`, updated `lean/README.md` to invoke `lake env leanchecker StorageConjectures`, and narrowed theorem boundary descriptions in `lean/formalization.yaml`.
