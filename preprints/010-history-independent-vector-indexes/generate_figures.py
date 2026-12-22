#!/usr/bin/env python3
"""
Generate 2 publication-grade STIXGeneral vector PDF figures (zero Type 3 fonts!)
from hi_ann_scale_1m_results.json (Zen 5 SIFT-1M 20K->1M) and
hi_ann_matched_results.json (Apple M4 Pro WikiText-20.5K & Cohere-100K).
"""

import json
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

SPRINT = os.path.dirname(os.path.abspath(__file__))

# Strict STIXGeneral / Type 42 vector PDF styling (ZERO Type 3 fonts)
plt.rcParams.update({
    "font.family": "STIXGeneral",
    "mathtext.fontset": "stix",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.size": 9.5,
    "axes.titlesize": 10.0,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.0,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.grid": True,
    "grid.alpha": 0.28,
    "grid.linestyle": "--",
    "lines.linewidth": 1.8,
    "lines.markersize": 5.5,
})

C_BLUE   = "#1f4e79"
C_TEAL   = "#1b7837"
C_ORANGE = "#d95f02"
C_RED    = "#b2182b"
C_PURPLE = "#6a3d9a"
C_GRAY   = "#555555"


def make_fig1_scale_1m(scale_data):
    scales = [20_000, 100_000, 500_000, 1_000_000]
    x_k = [s / 1000.0 for s in scales]
    x_lbls = ["20K", "100K", "500K", "1M"]

    cv_1t_mean  = [scale_data["scales"][str(s)]["canon_vamana_deletes_1t"]["wall_ms"]["mean"] for s in scales]
    cv_1t_p99   = [scale_data["scales"][str(s)]["canon_vamana_deletes_1t"]["wall_ms"]["p99"]  for s in scales]
    cv_12t_mean = [scale_data["scales"][str(s)]["canon_vamana_deletes_12t"]["wall_ms"]["mean"] for s in scales]
    cv_12t_p99  = [scale_data["scales"][str(s)]["canon_vamana_deletes_12t"]["wall_ms"]["p99"]  for s in scales]
    hw_b_mean   = [scale_data["scales"][str(s)]["hnswlib_workloads_1t"]["workload_b_replace_deleted_ms"]["mean"] for s in scales]

    mc_us_mean  = [scale_data["scales"][str(s)]["merkle_cid"]["incremental_update_us"]["mean"] for s in scales]
    mc_us_p99   = [scale_data["scales"][str(s)]["merkle_cid"]["incremental_update_us"]["p99"]  for s in scales]
    mc_rehashed = [scale_data["scales"][str(s)]["merkle_cid"]["total_treap_nodes_rehashed"]["mean"] for s in scales]
    mc_leaves   = [scale_data["scales"][str(s)]["merkle_cid"]["changed_leaves"]["mean"] for s in scales]

    incl_b_mean = [scale_data["scales"][str(s)]["merkle_cid"]["inclusion_proofs"]["wire_bytes"]["mean"] for s in scales]
    nonm_b_mean = [scale_data["scales"][str(s)]["merkle_cid"]["nonmembership_proofs"]["wire_bytes"]["mean"] for s in scales]
    nonm_b_p99  = [scale_data["scales"][str(s)]["merkle_cid"]["nonmembership_proofs"]["wire_bytes"]["p99"]  for s in scales]

    fig, axes = plt.subplots(1, 3, figsize=(10.5, 3.15))

    # Panel (a): Delete latency vs N
    ax = axes[0]
    ax.plot(x_k, cv_1t_mean,  marker="o", color=C_BLUE,   label="CanonVamana 1T (mean)")
    ax.plot(x_k, cv_12t_mean, marker="s", color=C_TEAL,   label="CanonVamana 12T (mean)")
    ax.plot(x_k, cv_12t_p99,  marker="^", color=C_TEAL,   linestyle=":", alpha=0.85, label="CanonVamana 12T (p99)")
    ax.plot(x_k, hw_b_mean,   marker="D", color=C_ORANGE, linestyle="--", label="hnswlib 1T replace_del (non-HI)")
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xticks(x_k)
    ax.set_xticklabels(x_lbls)
    ax.set_xlabel("Corpus Size $N$ (SIFT-1M, 128d)")
    ax.set_ylabel("Delete Latency (ms / delete)")
    ax.set_title("(a) Exact SHI Delete Scaling")
    ax.legend(loc="upper left", frameon=True, framealpha=0.92, borderpad=0.3)

    # Panel (b): Incremental Merkle CID update time & treap nodes rehashed
    ax = axes[1]
    l1 = ax.plot(x_k, mc_us_mean, marker="o", color=C_PURPLE, label="CID update mean ($\\mu$s)")
    l2 = ax.plot(x_k, mc_us_p99,  marker="^", color=C_PURPLE, linestyle=":", alpha=0.8, label="CID update p99 ($\\mu$s)")
    ax.set_xscale("log")
    ax.set_xticks(x_k)
    ax.set_xticklabels(x_lbls)
    ax.set_xlabel("Corpus Size $N$ (SIFT-1M, 128d)")
    ax.set_ylabel("Incremental CID Update ($\\mu$s / delete)", color=C_PURPLE)
    ax.tick_params(axis="y", labelcolor=C_PURPLE)
    ax.set_ylim(0, max(mc_us_p99) * 1.45)
    ax2 = ax.twinx()
    ax2.spines["top"].set_visible(False)
    l3 = ax2.plot(x_k, mc_rehashed, marker="s", color=C_GRAY, linestyle="--", label="Treap nodes rehashed (mean)")
    ax2.set_ylabel("Mean Treap Nodes Rehashed", color=C_GRAY)
    ax2.tick_params(axis="y", labelcolor=C_GRAY)
    ax2.set_ylim(0, max(mc_rehashed) * 1.85)
    ax2.grid(False)
    lines = l1 + l2 + l3
    labels = [l.get_label() for l in lines]
    ax.legend(lines, labels, loc="upper left", frameon=True, framealpha=0.92, borderpad=0.3)
    ax.set_title("(b) SHI Merkle Treap CID Overhead")

    # Panel (c): Standalone proof wire size vs log N
    ax = axes[2]
    ax.plot(x_k, incl_b_mean, marker="o", color=C_BLUE, label="Inclusion proof (mean B)")
    ax.plot(x_k, nonm_b_mean, marker="s", color=C_RED,  label="Non-membership proof (mean B)")
    ax.plot(x_k, nonm_b_p99,  marker="^", color=C_RED,  linestyle=":", alpha=0.85, label="Non-membership proof (p99 B)")
    # O(log N) reference line fitted to non-membership mean
    logn = np.log2(np.array(scales, dtype=float))
    coef = np.polyfit(logn, np.array(nonm_b_mean), 1)
    fit_y = coef[0] * logn + coef[1]
    ax.plot(x_k, fit_y, color=C_GRAY, linestyle="-.", linewidth=1.2,
            label=f"$O(\\log_2 N)$ fit ({coef[0]:.0f} B/bit)")
    ax.set_xscale("log")
    ax.set_xticks(x_k)
    ax.set_xticklabels(x_lbls)
    ax.set_xlabel("Corpus Size $N$ (SIFT-1M, 128d)")
    ax.set_ylabel("Serialized Proof Size (bytes)")
    ax.set_ylim(1000, max(nonm_b_p99) * 1.18)
    ax.set_title("(c) Standalone Audit Proof Size")
    ax.legend(loc="upper left", frameon=True, framealpha=0.92, borderpad=0.3)

    fig.tight_layout(w_pad=1.6)
    out = os.path.join(SPRINT, "fig1_scale_1m.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")


def make_fig2_query_and_audit(matched_data, scale_data):
    fig, axes = plt.subplots(1, 2, figsize=(10.2, 3.25))

    # Panel (a): Approximate equal-recall 1T query latency across corpora
    ax = axes[0]
    m_wt = matched_data["matched_benchmarks"]["wikitext_20_5k"]["approximate_equal_recall_1t_query_comparison"]["operating_points"]
    m_co = matched_data["matched_benchmarks"]["cohere_100k"]["approximate_equal_recall_1t_query_comparison"]["operating_points"]

    labels = [
        "WikiText-20.5K\n(99.7% R@10)",
        "Cohere-100K\n(94.5% R@10)",
        "Cohere-100K\n(97.6% R@10)",
        "SIFT-100K\n(98.7% R@10)",
        "SIFT-500K\n(98.9% R@10)",
        "SIFT-1M\n(~97% R@10)",
    ]
    # Pick SIFT-1M closest match to ef=128 (mid-high recall)
    s100 = scale_data["scales"]["100000"]["approx_equal_recall_post_delete_1t"][0]  # hnsw ef=64 (~98.6%)
    s500 = scale_data["scales"]["500000"]["approx_equal_recall_post_delete_1t"][1]  # hnsw ef=128 (~98.9%)
    s1m  = scale_data["scales"]["1000000"]["approx_equal_recall_post_delete_1t"][1] # hnsw ef=128
    labels[5] = f"SIFT-1M\n({100*s1m['hnsw_recall_at_10']:.1f}% R@10)"

    hnsw_q = [
        m_wt["approx_match_hnsw_ef_64"]["after_random_deletions_pure"]["hnswlib_query_ms_1t"],
        m_co["approx_match_hnsw_ef_64"]["after_random_deletions_pure"]["hnswlib_query_ms_1t"],
        m_co["approx_match_hnsw_ef_128"]["after_random_deletions_pure"]["hnswlib_query_ms_1t"],
        s100["hnsw_query_ms_1t"],
        s500["hnsw_query_ms_1t"],
        s1m["hnsw_query_ms_1t"],
    ]
    cv_q = [
        m_wt["approx_match_hnsw_ef_64"]["after_random_deletions_pure"]["cert8_query_ms_1t"],
        m_co["approx_match_hnsw_ef_64"]["after_random_deletions_pure"]["cert8_query_ms_1t"],
        m_co["approx_match_hnsw_ef_128"]["after_random_deletions_pure"]["cert8_query_ms_1t"],
        s100["cv_query_ms_1t"],
        s500["cv_query_ms_1t"],
        s1m["cv_query_ms_1t"],
    ]

    x = np.arange(len(labels))
    w = 0.36
    b1 = ax.bar(x - w / 2, hnsw_q, width=w, color=C_ORANGE, edgecolor="black", linewidth=0.5, label="hnswlib 1T (non-HI)")
    b2 = ax.bar(x + w / 2, cv_q,   width=w, color=C_BLUE,   edgecolor="black", linewidth=0.5, label="CanonVamana 1T (SHI)")
    ax.set_xticks(x)
    ax.set_xticklabels(labels, fontsize=7.6)
    ax.set_ylabel("Post-Delete 1T Query Latency (ms)")
    ax.set_title("(a) Approximate Equal-Recall 1T Query Latency")
    ax.set_ylim(0, max(max(hnsw_q), max(cv_q)) * 1.24)
    for rect in list(b1) + list(b2):
        h = rect.get_height()
        ax.text(rect.get_x() + rect.get_width() / 2, h + 0.025, f"{h:.2f}", ha="center", va="bottom", fontsize=6.8)
    ax.legend(loc="upper right", frameon=True, framealpha=0.92, borderpad=0.3)

    # Panel (b): Apple M4 Pro random-delete scan vs prune breakdown (1T & 14T) + Int8-Cert exact pruning %
    ax = axes[1]
    wt1  = matched_data["matched_benchmarks"]["wikitext_20_5k"]["cert8_vamana"]["zero_slack_1t"]["random_delete"]
    wt14 = matched_data["matched_benchmarks"]["wikitext_20_5k"]["cert8_vamana"]["zero_slack_14t"]["random_delete"]
    co1  = matched_data["matched_benchmarks"]["cohere_100k"]["cert8_vamana"]["zero_slack_1t"]["random_delete"]
    co14 = matched_data["matched_benchmarks"]["cohere_100k"]["cert8_vamana"]["zero_slack_14t"]["random_delete"]

    cats = ["WikiText\n1T", "WikiText\n14T", "Cohere-100K\n1T", "Cohere-100K\n14T"]
    scans  = [wt1["pooled_scan_ms"]["mean"],  wt14["pooled_scan_ms"]["mean"],  co1["pooled_scan_ms"]["mean"],  co14["pooled_scan_ms"]["mean"]]
    prunes = [wt1["pooled_prune_ms"]["mean"], wt14["pooled_prune_ms"]["mean"], co1["pooled_prune_ms"]["mean"], co14["pooled_prune_ms"]["mean"]]
    other  = [
        max(0.0, wt1["pooled_wall_ms"]["mean"] - scans[0] - prunes[0]),
        max(0.0, wt14["pooled_wall_ms"]["mean"] - scans[1] - prunes[1]),
        max(0.0, co1["pooled_wall_ms"]["mean"] - scans[2] - prunes[2]),
        max(0.0, co14["pooled_wall_ms"]["mean"] - scans[3] - prunes[3]),
    ]
    pruned_pcts = [
        wt1["fp32_pruning_rate_pct"], wt14["fp32_pruning_rate_pct"],
        co1["fp32_pruning_rate_pct"], co14["fp32_pruning_rate_pct"],
    ]

    x2 = np.arange(len(cats))
    ax.bar(x2, scans, width=0.52, color=C_BLUE, edgecolor="black", linewidth=0.5, label="Int8-Cert exact scan")
    ax.bar(x2, prunes, bottom=scans, width=0.52, color=C_TEAL, edgecolor="black", linewidth=0.5, label="Canonical RobustPrune")
    ax.bar(x2, other, bottom=np.array(scans) + np.array(prunes), width=0.52, color=C_GRAY, edgecolor="black", linewidth=0.5, label="Bookkeeping + zero-wipe")
    ax.set_xticks(x2)
    ax.set_xticklabels(cats, fontsize=8.3)
    ax.set_ylabel("Mean Random-Delete Latency (ms)")
    ax.set_ylim(0, max(np.array(scans) + np.array(prunes) + np.array(other)) * 1.28)
    for i, (tot, pct) in enumerate(zip(np.array(scans) + np.array(prunes) + np.array(other), pruned_pcts)):
        ax.text(i, tot + 0.35, f"{tot:.2f} ms\n({pct:.2f}% pruned)", ha="center", va="bottom", fontsize=7.3)
    ax.set_title("(b) Delete Breakdown & Int8-Cert Pruning (M4 Pro)")
    ax.legend(loc="upper left", frameon=True, framealpha=0.92, borderpad=0.3)

    fig.tight_layout(w_pad=1.8)
    out = os.path.join(SPRINT, "fig2_query_and_audit.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")


def main():
    with open(os.path.join(SPRINT, "hi_ann_matched_results.json")) as f:
        matched_data = json.load(f)
    with open(os.path.join(SPRINT, "hi_ann_scale_1m_results.json")) as f:
        scale_data = json.load(f)
    make_fig1_scale_1m(scale_data)
    make_fig2_query_and_audit(matched_data, scale_data)


if __name__ == "__main__":
    main()
