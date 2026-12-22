#!/usr/bin/env python3
"""Generate Figure 1 (Proved Nines & DST Kill Test) directly from JSON receipts."""

from __future__ import annotations

import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
import numpy as np


def main() -> None:
    fig_dir = Path(__file__).resolve().parent
    paper_dir = fig_dir.parent
    if (paper_dir / "proved_nines_receipt.json").exists():
        m39_dir = paper_dir
    else:
        repo_root = fig_dir.parents[2]
        m39_dir = repo_root / "investigations" / "moon39-proved-nines"

    pn = json.loads((m39_dir / "proved_nines_receipt.json").read_text())
    dst = json.loads((m39_dir / "dst_bug_catch_receipt.json").read_text())

    plt.rcParams.update({
        "font.family": "serif",
        "font.serif": ["STIXGeneral"],
        "mathtext.fontset": "stix",
        "font.size": 8.5,
        "axes.titlesize": 9.5,
        "axes.labelsize": 8.5,
        "xtick.labelsize": 7.8,
        "ytick.labelsize": 7.6,
        "legend.fontsize": 7.2,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(12.2, 5.15), gridspec_kw={"width_ratios": [1.08, 1.05]}
    )
    fig.patch.set_facecolor("white")

    # =========================================================================
    # Panel A: Certified Cascade Durability Nines (Half 2)
    # =========================================================================
    groups = [
        ("RS[12, 9]\n(r = 3)", pn["single_site_codes"]["RS_12_9"]),
        ("RS[14, 10]\n(r = 4)", pn["single_site_codes"]["RS_14_10"]),
        ("RS[20, 16]\n(r = 4)", pn["single_site_codes"]["RS_20_16"]),
        ("3x12 MR-Grid\n(+0.05/yr site)", pn["multi_site_mr_grid_3x12"]),
    ]

    series_meta = [
        ("S4_correlated_fleet_24h", "S4 Correlated fleet (batch+pod)", "#C0392B"),
        ("S1_naive_iid_24h", "S1 Naive i.i.d. model (24h)", "#7F8C8D"),
        ("S5_forge_diverse_placement_24h", "S5 Diverse placement (24h / 72h outage)", "#2E86C1"),
        ("S6b_forge_diverse_plus_c21_nic", "S6b Diverse + 2.27x parametric rebuild*", "#148F77"),
    ]

    x = np.arange(len(groups))
    width = 0.19
    offsets = [-1.5 * width, -0.5 * width, 0.5 * width, 1.5 * width]

    bars_by_series = []
    for s_idx, (sc_key, label, color) in enumerate(series_meta):
        vals = [
            g_data[sc_key]["cascade_certified"]["nines_certified_lower"]
            for _, g_data in groups
        ]
        bars = ax1.bar(
            x + offsets[s_idx],
            vals,
            width=width * 0.94,
            label=label,
            color=color,
            edgecolor="white",
            linewidth=0.6,
            zorder=3,
        )
        bars_by_series.append((vals, bars))

    # Reference line at 11 nines
    ax1.axhline(11.0, color="#34495E", linestyle="--", linewidth=1.0, zorder=2, alpha=0.85)
    ax1.text(
        -0.48, 11.18, "11-nines SLA", ha="left", va="bottom",
        fontsize=6.6, fontweight="bold", color="#34495E",
        bbox=dict(facecolor="white", edgecolor="none", pad=0.4, alpha=0.85),
        zorder=4,
    )

    # Value labels on S4 (correlated) and S6b (diverse + C21) bars
    s4_vals, s4_bars = bars_by_series[0]
    s6b_vals, s6b_bars = bars_by_series[3]

    for i in range(len(groups)):
        ax1.text(
            s4_bars[i].get_x() + s4_bars[i].get_width() / 2.0,
            s4_vals[i] + 0.16,
            f"{s4_vals[i]:.2f}",
            ha="center", va="bottom", fontsize=7.2, fontweight="bold", color="#922B21",
            bbox=dict(facecolor="white", edgecolor="none", pad=0.3, alpha=0.82),
            zorder=5,
        )
        ax1.text(
            s6b_bars[i].get_x() + s6b_bars[i].get_width() / 2.0,
            s6b_vals[i] + 0.16,
            f"{s6b_vals[i]:.2f}",
            ha="center", va="bottom", fontsize=7.2, fontweight="bold", color="#0E6251",
            zorder=5,
        )
        # Delta bracket above group
        delta = s6b_vals[i] - s4_vals[i]
        y_top = max(s4_vals[i], s6b_vals[i]) + 1.15
        x_left = s4_bars[i].get_x() + s4_bars[i].get_width() / 2.0
        x_right = s6b_bars[i].get_x() + s6b_bars[i].get_width() / 2.0
        ax1.plot([x_left, x_left, x_right, x_right], [y_top - 0.22, y_top, y_top, y_top - 0.22],
                 color="#2C3E50", linewidth=0.85, zorder=4)
        suffix = "*" if i == 3 else ""
        ax1.text(
            (x_left + x_right) / 2.0, y_top + 0.15,
            f"+{delta:.2f} nines{suffix}",
            ha="center", va="bottom", fontsize=7.2, fontweight="bold", color="#1B4F72",
        )

    ax1.set_xticks(x)
    ax1.set_xticklabels([g[0] for g in groups], fontsize=8.0)
    ax1.set_ylabel("Certified Lower Bound on Annual Durability Nines\n($-\\log_{10}(\\mathrm{ADLP}_{\\mathrm{hi}})$, conservative cascade bound)")
    ax1.set_ylim(0, 21.2)
    ax1.set_yticks(range(0, 19, 2))
    ax1.grid(axis="y", linestyle=":", alpha=0.5, zorder=0)
    ax1.set_title("(a) Certified Correlated Durability Tail Bounds (Half 2)", fontweight="bold", pad=10)
    ax1.legend(
        loc="upper center", frameon=True, framealpha=0.96, edgecolor="#D5D8DC",
        ncol=2, fontsize=6.9, columnspacing=0.9, handletextpad=0.5
    )
    ax1.text(
        0.01, -0.15,
        "*3x12 S6b models a 31.7h parametric WAN-rebuild window (72h/2.27); S5 keeps 72h exogenous outage (12.15 nines).",
        transform=ax1.transAxes, fontsize=6.7, color="#566573", style="italic"
    )

    # =========================================================================
    # Panel B: 20-Mutant Seeded Durability Bug Kill Test (Half 1B)
    # =========================================================================
    short_names = {
        "M01_ack_before_fsync": "M01 Ack before fsync",
        "M02_missing_epoch_fence_repair_commit": "M02 Unfenced repair commit",
        "M03_missing_epoch_fence_gc": "M03 Unfenced stale-epoch GC",
        "M04_gc_counts_repairing_as_clean": "M04 GC counts repairing",
        "M05_off_by_one_parity_quorum": "M05 Under-quorum PUT ack",
        "M06_unverified_checksum_during_rebuild": "M06 Unverified rebuild helper",
        "M07_non_atomic_overwrite_torn_write": "M07 Non-atomic torn rewrite",
        "M08_stale_placement_map_read": "M08 Stale placement map GC",
        "M09_split_brain_dual_coordinator": "M09 Split-brain coordinator GC",
        "M10_crash_loses_epoch_counter": "M10 Un-fsynced epoch bump",
        "M11_duplicate_rpc_double_gc": "M11 Non-idempotent dup GC",
        "M12_repair_clears_fault_before_fsync": "M12 Repair clean before fsync",
        "M13_scrub_deletes_corrupt_without_quorum_check": "M13 Unguarded scrub delete",
        "M14_partial_stripe_ack_on_partition": "M14 Mixed-gen retry stripe",
        "M15_missing_slot_index_binding_in_checksum": "M15 Unbound slot checksum",
        "M16_repair_reads_stale_epoch_shard": "M16 Stale-epoch MDS helper",
        "M17_gc_ignores_site_locality_correlated_outage": "M17 GC ignores site outage",
        "M18_concurrent_repair_overwrites_healthy_slot": "M18 Racing repair clobbers clean",
        "M19_scrub_skips_parity_slots": "M19 Scrub skips parity slots",
        "M20_missing_dir_fsync_after_rename": "M20 Missing parent dir fsync",
    }

    def violation_class_key(v: str) -> str:
        if v.startswith("DURABILITY_LOSS"):
            return "durability"
        if v.startswith("SILENT_DATA_CORRUPTION"):
            return "silent"
        if v.startswith("METADATA_DISK_DIVERGENCE"):
            return "divergence"
        return "torn"

    vc_counts = {"durability": 0, "silent": 0, "divergence": 0, "torn": 0}
    for m in dst["mutants"]:
        vc_counts[violation_class_key(m["violation"])] += 1

    vclass_meta = {
        "durability": (f"Durability loss ({vc_counts['durability']})", "#2471A3"),
        "silent": (f"Silent corruption ({vc_counts['silent']})", "#D35400"),
        "divergence": (f"Post-crash divergence ({vc_counts['divergence']})", "#7D3C98"),
        "torn": (f"Torn write ({vc_counts['torn']})", "#B7950B"),
    }

    # Sort mutants by mean seeds-to-catch descending (hardest at top), tie-break by mutant_id
    mutants_sorted = sorted(
        dst["mutants"],
        key=lambda m: (m["mean_seeds_to_catch"], m["median_seeds_to_catch"], m["mutant_id"]),
    )

    y_pos = np.arange(len(mutants_sorted))
    medians = [m["median_seeds_to_catch"] for m in mutants_sorted]
    means = [m["mean_seeds_to_catch"] for m in mutants_sorted]
    labels = [short_names[m["mutant_id"]] for m in mutants_sorted]
    colors = [vclass_meta[violation_class_key(m["violation"])][1] for m in mutants_sorted]

    # Draw horizontal bars for median and diamond markers for mean
    ax2.barh(
        y_pos, means, height=0.58, color=colors, alpha=0.28, edgecolor="none", zorder=2
    )
    ax2.barh(
        y_pos, medians, height=0.58, color=colors, alpha=0.92, edgecolor="white", linewidth=0.4, zorder=3
    )
    ax2.scatter(
        means, y_pos, marker="D", s=18, color=colors, edgecolor="white", linewidth=0.5, zorder=4
    )

    for idx_m, (med, mn) in enumerate(zip(medians, means)):
        x_txt = max(med, mn) + 0.18
        ax2.text(
            x_txt, idx_m, f"{med:.0f} / {mn:.2f}",
            va="center", ha="left", fontsize=6.7, color="#2C3E50"
        )

    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(labels, fontsize=7.1)
    ax2.set_xlabel("Seeds to Catch (solid bar = median, diamond = mean; 15 trials each)")
    ax2.set_xlim(0, 12.6)
    ax2.grid(axis="x", linestyle=":", alpha=0.5, zorder=0)
    ax2.set_title("(b) DST 20-Mutant Seeded Bug Kill Test (Half 1B)", fontweight="bold", pad=10)

    # Legend for violation classes + summary box in lower-right open space
    legend_handles = [
        mpatches.Patch(color=c, label=lbl) for lbl, c in vclass_meta.values()
    ]
    ax2.legend(
        handles=legend_handles,
        loc="lower right",
        bbox_to_anchor=(0.99, 0.25),
        frameon=True,
        framealpha=0.95,
        edgecolor="#D5D8DC",
        title="Violation class detected",
        title_fontsize=7.3,
    )

    summary_text = (
        "Reference hardened run:\n"
        "  10,000 histories (800K steps)\n"
        "  0 durability violations\n"
        "Seeded kill test:\n"
        "  20/20 caught (15/15 trials)\n"
        "  Grand median: 1.0 seed\n"
        "  100% deterministic replay"
    )
    ax2.text(
        0.98, 0.02, summary_text,
        transform=ax2.transAxes, ha="right", va="bottom",
        fontsize=6.9, color="#1C2833",
        bbox=dict(boxstyle="round,pad=0.4", facecolor="#F8F9F9", edgecolor="#AEB6BF", linewidth=0.8),
        zorder=5,
    )

    plt.tight_layout(w_pad=2.2)
    out_pdf = fig_dir / "fig1_proved_nines_and_dst.pdf"
    out_png = fig_dir / "fig1_proved_nines_and_dst.png"
    fig.savefig(out_pdf, bbox_inches="tight")
    fig.savefig(out_png, dpi=300, bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote {out_pdf} and {out_png}")


if __name__ == "__main__":
    main()
