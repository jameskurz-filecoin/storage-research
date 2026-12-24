<p align="center">
  <img src="assets/social_preview_1280x640.png" alt="Storage Research: 14 papers with proofs, verifiers, and notebooks" width="100%">
</p>

# Storage Research

Fourteen papers on erasure coding, storage durability, flash, and AI serving, published with Lean 4 proofs, C and Python verifiers, and notebooks.

[Interactive Guide](https://jameskurz-filecoin.github.io/storage-research/) | [Papers](CONTENTS.md) | [Notebooks](notebooks/) | [Verifiers](REPRODUCIBILITY.md) | [Lean 4](lean/) | [Open Problems](OPEN_PROBLEMS.md) | [Errata](ERRATA.md) | [arXiv:2612.39280](https://arxiv.org/abs/2612.39280) | [ORCID](https://orcid.org/0009-0005-1784-7675)

## Start Here

- **[`001c`: Exact trace-repair bandwidth](preprints/001c-mr-grid-trace-repair/).** How few bits must cross the WAN to repair a multi-site code? For an infinite code family we prove the exact binary-linear direct-helper optimum without an intra-site relay: 68 bits vs. 120 at `s = 4`, a 43.3% cut (a stateful relay inside each site reduces wire traffic to 24 bits). Helpers still read their full local shard.
- **[`001a`: An unbounded characteristic gap](preprints/001a-mr-grid-characteristic-gap/).** Maximally recoverable grid codes need only $n^{1+o(1)}$ field size over growing prime fields, for every fixed `m >= 4`. Over any fixed characteristic, the required polynomial degree grows without bound as `m` grows.
- **[`005`: The durability certification ceiling](preprints/005-durability-certification-ceiling/).** Direct observation of 267.4M Backblaze drive-days certifies at most 4.24 nines at 95% confidence. Across public Backblaze HDD and 965k Alibaba Cloud FAST '21 SSD datasets, local-domain pair correlations fall outside standard mixing classes, so higher durability targets depend on stated tail-correlation assumptions.

## Visual Previews

| Repair over a WAN | Durability estimates | Prefix-cache collapse |
|:---:|:---:|:---:|
| <img src="assets/wan_race.gif" alt="Trace repair and Clay repair over a WAN link" width="260"> | <img src="assets/durability_reality_gap.gif" alt="Observed and extrapolated durability" width="260"> | <img src="assets/ouroboros_fold.gif" alt="Fold in the prefix-cache throughput curve" width="260"> |
| One contiguous read vs. many small reads at 104.6 ms RTT (`003`) | What fleet data certifies vs. what models extrapolate (`005`) | Active requests evict the cached prefixes they rely on (`011`) |

## Papers by Pillar

All 14 manuscripts are archived on Zenodo with permanent DOIs (`001a`–`001c` at v3; `002`–`012` at v1). See [CONTENTS.md](CONTENTS.md) for full summaries and scope notes.

### 01: Multi-Region Coding and Repair

| ID | Paper | Key result | Status |
|---|---|---|---|
| `001c` | [Exact Bit-Level Trace-Repair Bandwidth on a Baer Subline](preprints/001c-mr-grid-trace-repair/) | Exact repair optimum for all `s >= 3`; 43.3% to 52.4% less cross-site traffic at `s = 4, 6, 8` | [v3 DOI](https://doi.org/10.5281/zenodo.25509271) |
| `001a` | [An Unbounded Characteristic Gap for MR Grid Codes](preprints/001a-mr-grid-characteristic-gap/) | Near-linear prime fields suffice; fixed characteristic does not keep up | [arXiv:2612.39280](https://arxiv.org/abs/2612.39280) / [v3 DOI](https://doi.org/10.5281/zenodo.25509164) |
| `002` | [Seek-Optimal Byte-Field MSR and Mosaic Codes](preprints/002-seek-optimal-msr-mosaic-codes/) | Four seek-optimality theorems; `GF(256)` codecs 1.29x to 1.55x faster than LESS; 221 Lean 4 theorems | [v1 DOI](https://doi.org/10.5281/zenodo.25526006) |
| `003` | [Zero-Migration Direct-Helper Trace Repair and Balanced Clay Layouts](preprints/003-zero-migration-trace-repair-systems/) | 261.3 ms normalized 60b P1 1-GET vs. 921.8 ms 64-GET Clay on a 104.6 ms RTT WAN link (68b four-cycle) | [v1 DOI](https://doi.org/10.5281/zenodo.25528444) |
| `001b` | [Characteristic-Two MR Grid Codes over Small Fields](preprints/001b-mr-grid-char2-small-fields/) | Exact sum-free equivalence; 94-cell atlas with 45 exact minima | [v3 DOI](https://doi.org/10.5281/zenodo.25509194) |
| `004` | [Nine Reversals and Two-Width Optimality](preprints/004-two-width-erasure-coding/) | Pairing two widths recovers up to +16.00% usable capacity (restricted pair; +0.53% over full menu) | [v1 DOI](https://doi.org/10.5281/zenodo.25531571) |

### 02: Durability, Flash, and Hardware Physics

| ID | Paper | Key result | Status |
|---|---|---|---|
| `005` | [The Certification Ceiling for Storage Durability](preprints/005-durability-certification-ceiling/) | Fleet observation alone certifies at most 4.24 nines at 95% confidence | [v1 DOI](https://doi.org/10.5281/zenodo.25533548) |
| `006` | [Cloud-Format HAMR Density Scaling via Byte-Field PMDS Codes](preprints/006-hamr-byte-field-pmds/) | Models +3.9% to +12.5% EOL-adjusted (+6.6% to +16.4% pre-EOL) usable HDD capacity (OEM-conditional) while holding 13.71 nines (+8.12 vs. 1 MiB RS; +1.40 vs. 4 KiB RS) at 1.25% overhead | [v1 DOI](https://doi.org/10.5281/zenodo.25537448) |
| `007` | [Limits of Write Amplification in Log-Structured Flash](preprints/007-flash-write-amplification-limits/) | Exact critical stream count; 28.57 at 7% over-provisioning | [v1 DOI](https://doi.org/10.5281/zenodo.25538346) |
| `008` | [Proved Nines](preprints/008-proved-nines-dst/) | 38 machine-checked repair-safety theorems; 20/20 seeded mutants caught | [v1 DOI](https://doi.org/10.5281/zenodo.25538407) |

### 03: AI Serving and Vector Search

| ID | Paper | Key result | Status |
|---|---|---|---|
| `009` | [Certified 4-Bit Sparse Attention and Billion-Scale Vector Screening](preprints/009-certified-gpu-attention-and-bigann/) | `BIGANN-1B` on one 80 GB H100 (10,000/10,000 exact at 359.5 QPS); exact sparse top-k `B = 4 x 1M` LLM serving (not dense attention) | [v1 DOI](https://doi.org/10.5281/zenodo.25538545) |
| `010` | [History-Independent Vector Indexes and Verifiable Deletion](preprints/010-history-independent-vector-indexes/) | Canonical Merkle root independent of insert/delete order, up to 1,000,000 vectors | [v1 DOI](https://doi.org/10.5281/zenodo.25538779) |
| `011` | [The Ouroboros Bifurcation in Prefix-Cache Serving](preprints/011-ouroboros-prefix-cache-bifurcation/) | Exact fold geometry, 1.26x–7.47x eviction paradox (262k traces), and static concurrency cap (0/48 collapses, 0.060% cost; concurrent cap proof credited) | [v1 DOI](https://doi.org/10.5281/zenodo.25538885) |
| `012` | [Exact Key+Value Softmax Certificates](preprints/012-softmax-certificates-subfp8-paging/) | 52.6%–57.2% of FP8-KV on calibrated synthetic heads (0/3,426 checks); real Qwen2.5-7B A100 certifies 6.1%–6.8% deterministically (0/1,792 violations) | [v1 DOI](https://doi.org/10.5281/zenodo.25538934) |

## Quickstart

```bash
git clone https://github.com/jameskurz-filecoin/storage-research.git
cd storage-research

bash verifiers/verify_all.sh             # default 9-stage suite across all 14 papers (~20-35s)
bash verifiers/verify_all.sh --portable  # portable scalar build (no -march=native)
bash verifiers/verify_all.sh --full      # extended benchmarks, 100-digit bounds, and all-pair sweeps
```

Stages 1 through 8 verify `001a`, `001b`, and `001c` in full; Stage 9 runs live C and Python verifiers for `003`, `005`, `007`, and `010`, audits all 9 staged Lean 4 modules (`0 sorry`, `0 custom axioms`), and checks numerical invariants in frozen receipts across `004`, `005`, `006`, `008`, `011`, and `012` plus `docs/CLAIMS.json`. [REPRODUCIBILITY.md](REPRODUCIBILITY.md) lists every stage, which scripts need external datasets, which kernels (`002`, `009`) are not yet bundled, and hardware requirements.

## Verification Scope and Peer-Review Status

The analytic proofs in these papers have not been peer reviewed. Lean 4 checks the specific statements listed in [`lean/formalization.yaml`](lean/formalization.yaml), and does not cover every theorem in every paper. C and Python programs check finite cases, certificates, and codec correctness; a finite check supports an infinite-family theorem without proving it. Performance figures are measurements on named hardware and will vary on other systems.

## Citation

All 14 papers have permanent Zenodo DOIs. Cite the version DOI for the version you read; the Concept DOI always resolves to the latest version.

<details>
<summary>BibTeX for all 14 Zenodo-archived papers</summary>

```bibtex
@misc{kurz2026tracerepairmrgrid,
  author       = {Kurz, James},
  title        = {Exact Bit-Level Trace-Repair Bandwidth on a {Baer} Subline, with Applications to Multi-Site {Maximally Recoverable} Grid Codes},
  year         = {2026},
  month        = dec,
  version      = {v3},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25509271},
  url          = {https://doi.org/10.5281/zenodo.25509271},
  note         = {Concept DOI: 10.5281/zenodo.25495472; repository: https://github.com/jameskurz-filecoin/storage-research}
}
@misc{kurz2026mrgridgap,
  author       = {Kurz, James},
  title        = {An Unbounded Characteristic Gap for {Maximally Recoverable} Grid Codes},
  year         = {2026},
  month        = dec,
  eprint       = {2612.39280},
  archivePrefix = {arXiv},
  primaryClass = {cs.IT},
  doi          = {10.5281/zenodo.25509164},
  url          = {https://arxiv.org/abs/2612.39280},
  note         = {Zenodo v3 DOI: 10.5281/zenodo.25509164 (Concept DOI: 10.5281/zenodo.25500823); repository: https://github.com/jameskurz-filecoin/storage-research}
}
@misc{kurz2026mrgridchar2,
  author       = {Kurz, James},
  title        = {Characteristic-Two {Maximally Recoverable} Grid Codes over Small Fields},
  year         = {2026},
  month        = dec,
  version      = {v3},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25509194},
  url          = {https://doi.org/10.5281/zenodo.25509194},
  note         = {Concept DOI: 10.5281/zenodo.25495424; repository: https://github.com/jameskurz-filecoin/storage-research}
}
@misc{kurz2026seekoptimalmsr,
  author       = {Kurz, James},
  title        = {Seek-Optimal Byte-Field {MSR} and {Mosaic} Array Codes: Exact Combinatorial Limits, Pure-Kernel {Lean} 4 Proofs, and Bare-Metal {NVMe/GFNI} Evaluation},
  year         = {2026},
  month        = dec,
  version      = {v1},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25526006},
  url          = {https://doi.org/10.5281/zenodo.25526006},
  note         = {Concept DOI: 10.5281/zenodo.25526005; repository: https://github.com/jameskurz-filecoin/storage-research}
}
@misc{kurz2026zeromigrationtrace,
  author       = {Kurz, James},
  title        = {Zero-Migration Direct-Helper Trace Repair: {SIMD} Silicon Performance, the Bandwidth-{I/O}-Seek Trilemma, and \texttt{libtrace\_repair}},
  year         = {2026},
  month        = dec,
  version      = {v1},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25528444},
  url          = {https://doi.org/10.5281/zenodo.25528444},
  note         = {Concept DOI: 10.5281/zenodo.25528443; repository: https://github.com/jameskurz-filecoin/storage-research}
}
@misc{kurz2026twowidtherasure,
  author       = {Kurz, James},
  title        = {Nine Reversals and Two-Width Optimality: Exact Permutohedron Capacity Laws for Erasure Coding on Skewed Failure Domains},
  year         = {2026},
  month        = dec,
  version      = {v1},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25531571},
  url          = {https://doi.org/10.5281/zenodo.25531571},
  note         = {Concept DOI: 10.5281/zenodo.25531570; repository: https://github.com/jameskurz-filecoin/storage-research}
}
@misc{kurz2026durabilityceiling,
  author       = {Kurz, James},
  title        = {The Certification Ceiling for Storage Durability: Moment Bounds, Priced Excitation Assumptions, and Zero-Gap Small-Field {MR} Grids},
  year         = {2026},
  month        = dec,
  version      = {v1},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25533548},
  url          = {https://doi.org/10.5281/zenodo.25533548},
  note         = {Concept DOI: 10.5281/zenodo.25533547; repository: https://github.com/jameskurz-filecoin/storage-research}
}
@misc{kurz2026hamrpmds,
  author       = {Kurz, James},
  title        = {Cloud-Format {HAMR} Density Scaling via Byte-Field {GF(256)} {PMDS} Codes},
  year         = {2026},
  month        = dec,
  version      = {v1},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25537448},
  url          = {https://doi.org/10.5281/zenodo.25537448},
  note         = {Concept DOI: 10.5281/zenodo.25537447; repository: https://github.com/jameskurz-filecoin/storage-research}
}
@misc{kurz2026flashwalimits,
  author       = {Kurz, James},
  title        = {Information-Theoretic and Finite-Stream Limits of Write Amplification in Log-Structured Flash Storage},
  year         = {2026},
  month        = dec,
  version      = {v1},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25538346},
  url          = {https://doi.org/10.5281/zenodo.25538346},
  note         = {Concept DOI: 10.5281/zenodo.25538345; repository: https://github.com/jameskurz-filecoin/storage-research}
}
@misc{kurz2026provednines,
  author       = {Kurz, James},
  title        = {Proved Nines: Machine-Checked Repair Safety, Deterministic Simulation Testing, and Certified Correlated Durability Bounds for Distributed Object Storage},
  year         = {2026},
  month        = dec,
  version      = {v1},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25538407},
  url          = {https://doi.org/10.5281/zenodo.25538407},
  note         = {Concept DOI: 10.5281/zenodo.25538406; repository: https://github.com/jameskurz-filecoin/storage-research}
}
@misc{kurz2026cert4gpu,
  author       = {Kurz, James},
  title        = {{Cert4}: Certified 4-Bit Exact Sparse {GPU} Attention Serving and Single-{GPU} Billion-Scale Vector Screening},
  year         = {2026},
  month        = dec,
  version      = {v1},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25538545},
  url          = {https://doi.org/10.5281/zenodo.25538545},
  note         = {Concept DOI: 10.5281/zenodo.25538544; repository: https://github.com/jameskurz-filecoin/storage-research}
}
@misc{kurz2026shiann,
  author       = {Kurz, James},
  title        = {Strongly History-Independent Approximate Nearest Neighbor Search: Navigating Nets, Opaque-Handle Separations, and Cryptographically Auditable Erasure},
  year         = {2026},
  month        = dec,
  version      = {v1},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25538779},
  url          = {https://doi.org/10.5281/zenodo.25538779},
  note         = {Concept DOI: 10.5281/zenodo.25538778; repository: https://github.com/jameskurz-filecoin/storage-research}
}
@misc{kurz2026ouroboros,
  author       = {Kurz, James},
  title        = {The {Ouroboros} Bifurcation: Exact Fold Catastrophes, Concurrency Capping, and the Eviction Paradox in Disaggregated {LLM} Prefix-Cache Serving},
  year         = {2026},
  month        = dec,
  version      = {v1},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25538885},
  url          = {https://doi.org/10.5281/zenodo.25538885},
  note         = {Concept DOI: 10.5281/zenodo.25538884; repository: https://github.com/jameskurz-filecoin/storage-research}
}
@misc{kurz2026softmaxcert,
  author       = {Kurz, James},
  title        = {Exact Key+Value Softmax Certificates: Sub-{FP8} {HBM} Attention Paging with Deterministic Error and Argmax Guarantees},
  year         = {2026},
  month        = dec,
  version      = {v1},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25538934},
  url          = {https://doi.org/10.5281/zenodo.25538934},
  note         = {Concept DOI: 10.5281/zenodo.25538933; repository: https://github.com/jameskurz-filecoin/storage-research}
}
```

</details>

## Author, AI Assistance, and License

**Author:** James Kurz, Filecoin Foundation, [james@fil.org](mailto:james@fil.org), ORCID [0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

**AI assistance:** Large language models assisted with verification tooling, Lean 4 proof engineering, C/SIMD implementation, and drafting under author direction and review. The author takes full responsibility for all mathematical statements, proofs, and code.

**License:** Manuscripts, PDFs, LaTeX sources, figures, and documentation (`*.md`, `*.bib`) are CC BY 4.0. Lean 4 proofs, C/Python/shell code, DRAT artifacts, and JSON receipts are MIT Licensed. See [LICENSE](LICENSE).
