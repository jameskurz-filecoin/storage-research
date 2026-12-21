#!/usr/bin/env python3
"""Generate publication figures for Paper 2 (Zero-Migration Trace Repair).

Reads exact receipts from verifiers/trace_repair/ and exports
fig1_mr_grid_and_rs_bandwidth.{pdf,png} and fig2_simd_split_slice_throughput.{pdf,png}
using TrueType fonts (pdf.fonttype = 42, zero Type 3 fonts).
"""

from pathlib import Path
import json
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

# Embed TrueType fonts (eliminates Type 3 fonts in PDF/PS outputs)
matplotlib.rcParams["pdf.fonttype"] = 42
matplotlib.rcParams["ps.fonttype"] = 42
matplotlib.rcParams["font.family"] = "serif"
matplotlib.rcParams["font.serif"] = ["DejaVu Serif", "Times New Roman", "serif"]
matplotlib.rcParams["mathtext.fontset"] = "dejavuserif"
matplotlib.rcParams["axes.linewidth"] = 0.9

FIG_DIR = Path(__file__).resolve().parent
REPO_ROOT = FIG_DIR.parents[2]
TR_DIR = REPO_ROOT / "verifiers" / "trace_repair"


def make_fig1(opt: dict, rs1: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(13.6, 4.7), gridspec_kw={"width_ratios": [1.02, 1.0]}
    )

    # --- Panel (a): Multi-Site MR-Grid Single-Target WAN Wire Traffic ---
    mr_rows = opt["mr_lrc_h2_joint3"]
    c22 = opt["c22_norm_one_t3x17"]

    labels = [
        r"$T_{3\times 6}$" + "\n(0, 1, 2)",
        r"$T_{3\times 8}$" + "\n(0, 1, 2)",
        r"$T_{3\times 12}$" + "\n(0, 1, 2)",
        r"$T_{3\times 16}$" + "\n(0, 1, 2)",
        r"Norm-One $T_{3\times 17}$" + "\n(1, 1, 2) 4-cyc*",
    ]
    baselines = [r["naive_wan_drop_bits"] for r in mr_rows] + [c22["naive_2glob_wan_bits"]]
    analytical = [12 * (r["n"] - 1) for r in mr_rows] + [90]
    optimized = [r["wan_bits"] for r in mr_rows] + [c22["wan_bits"]]
    lbs = [r["counting_lb_bits"] for r in mr_rows]
    cuts = [r["savings_vs_drop_pct"] for r in mr_rows] + [c22["savings_vs_2glob_pct"]]

    x = np.arange(len(labels))
    w = 0.25

    ax1.bar(
        x - w,
        baselines,
        width=w,
        color="#c9d3e0",
        edgecolor="#4a5568",
        linewidth=0.8,
        label="Full-symbol baseline (drop-1 / 2-glob)",
        zorder=3,
    )
    ax1.bar(
        x,
        analytical,
        width=w,
        color="#5b9bd5",
        edgecolor="#2b5b84",
        linewidth=0.8,
        label=r"Analytical $12(n-1)$ / Stage-1 (Norm-One)",
        zorder=3,
    )
    ax1.bar(
        x + w,
        optimized,
        width=w,
        color="#0f766e",
        edgecolor="#0b4f4a",
        linewidth=0.8,
        label="Joint-3 / GL(8,2) Trace Repair",
        zorder=3,
    )
    ax1.scatter(
        x[:4] + w,
        lbs,
        marker="D",
        s=58,
        color="#b91c1c",
        edgecolor="#7f1d1d",
        linewidth=0.7,
        zorder=5,
        label="MR-LRC counting lower bound",
    )

    for xi, val, cut in zip(x, optimized, cuts):
        ax1.text(
            xi + w,
            val + 5.5,
            f"{val}b\n(-{cut:.1f}%)",
            ha="center",
            va="bottom",
            fontsize=9.5,
            fontweight="bold",
            color="#0b4f4a",
            bbox=dict(boxstyle="round,pad=0.12", facecolor="white", edgecolor="none", alpha=0.78),
            zorder=6,
        )

    ax1.set_title(
        "(a) Multi-Site MR-Grid Single-Target WAN Wire Traffic",
        fontsize=12,
        fontweight="bold",
        pad=8,
    )
    ax1.set_ylabel("Cross-site WAN wire bits / symbol byte", fontsize=11)
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=10)
    ax1.set_ylim(0, 295)
    ax1.tick_params(axis="y", labelsize=10)
    ax1.grid(axis="y", linestyle="--", alpha=0.35, zorder=0)
    ax1.legend(loc="upper left", fontsize=9.3, framealpha=0.95)

    # --- Panel (b): Wide-Stripe RS(20,16) ISA-L Cauchy All-Position Repair ---
    rs20_s1 = next(r for r in rs1["gf256_rs"] if r["code"] == "RS(20,16)")
    rs20_s2 = next(r for r in opt["rs_isal_cauchy_all_pos"] if r["code"] == "RS(20,16)")
    pos = np.arange(20)
    s1_vals = rs20_s1["isal_cauchy_all_pos_bits"]
    s2_vals = rs20_s2["all_pos_bits"]

    ax2.axvspan(-0.5, 15.5, color="#eff6ff", alpha=0.85, zorder=0)
    ax2.axvspan(15.5, 19.5, color="#fef2f2", alpha=0.85, zorder=0)
    ax2.axvline(15.5, color="#475569", linestyle="--", linewidth=1.1, zorder=2)

    ax2.axhline(
        128, color="#334155", linestyle="-.", linewidth=1.2, label="Naive full-symbol (128b)", zorder=2
    )
    ax2.plot(
        pos,
        s1_vals,
        marker="o",
        markersize=5,
        linestyle="--",
        color="#d97706",
        linewidth=1.5,
        label=f"Stage-1 uniform-5b (avg {rs20_s1['isal_cauchy_avg_bits']:.2f}b)",
        zorder=4,
    )
    ax2.plot(
        pos,
        s2_vals,
        marker="s",
        markersize=5.2,
        linestyle="-",
        color="#0f766e",
        linewidth=1.8,
        label=r"$U_4$-Berman + GL(8,2) " + f"(avg {rs20_s2['avg_bits']:.2f}b)",
        zorder=5,
    )
    ax2.axhline(
        52, color="#b91c1c", linestyle=":", linewidth=1.5, label="GW counting LB (52b)", zorder=2
    )

    data_avg = sum(s2_vals[:16]) / 16.0
    data_cut = 100.0 * (128.0 - data_avg) / 128.0
    ax2.text(
        7.5,
        111,
        r"Data shards $0..15 \in U_4$" + f"\n84-87b (avg {data_avg:.2f}b, -{data_cut:.1f}%)",
        ha="center",
        va="center",
        fontsize=9.8,
        color="#1e40af",
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#dbeafe", edgecolor="#93c5fd", alpha=0.92),
        zorder=6,
    )
    ax2.text(
        17.5,
        68,
        "Parity\n16..19\n(94b)",
        ha="center",
        va="center",
        fontsize=9.8,
        color="#991b1b",
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#fee2e2", edgecolor="#fca5a5", alpha=0.92),
        zorder=6,
    )

    ax2.set_title(
        "(b) Wide-Stripe RS(20,16) ISA-L Cauchy All-Position Repair",
        fontsize=12,
        fontweight="bold",
        pad=8,
    )
    ax2.set_xlabel(r"Erased shard index $i^* \in \{0, \dots, 19\}$", fontsize=11)
    ax2.set_ylabel("Total wire bits / symbol byte", fontsize=11)
    ax2.set_xticks(np.arange(0, 20, 2))
    ax2.set_xlim(-0.5, 19.5)
    ax2.set_ylim(45, 138)
    ax2.tick_params(labelsize=10)
    ax2.grid(axis="y", linestyle="--", alpha=0.35, zorder=1)
    ax2.legend(loc="lower left", fontsize=9.3, framealpha=0.95)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(FIG_DIR / "fig1_mr_grid_and_rs_bandwidth.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig1_mr_grid_and_rs_bandwidth.png", dpi=220, bbox_inches="tight")
    plt.close(fig)


def make_fig2(simd: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.6, 4.7))

    labels = [
        "RS(14,10)\n51b",
        "RS(16,12)\n59b",
        "RS(20,16)\n85b",
        r"$T_{3\times 12}(0,1,2)$" + "\n110b WAN",
        r"Norm-One $T_{3\times 17}$" + "\n78b WAN*",
    ]
    x = np.arange(len(labels))
    w = 0.25

    z5 = simd["simd_benchmarks"]["zen5_epyc_9355p_avx512_gfni"]["schemes"]
    m4 = simd["simd_benchmarks"]["apple_m4_pro_arm64_neon"]["schemes"]

    # --- Panel (a): Zen 5 AVX-512 GFNI ---
    z5_s1 = [s.get("prev_1t_rec_wire_gbs", 0.0) for s in z5]
    z5_1t = [s["new_1t_rec_wire_gbs"] for s in z5]
    z5_4t = [s["new_4t_rec_wire_gbs"] for s in z5]
    z5_wan = [
        z5[3]["new_4t_rec_wire_gbs"] * z5[3]["wan_bits"] / z5[3]["total_bits"],
        z5[4]["new_4t_rec_wire_gbs"] * z5[4]["wan_bits"] / z5[4]["total_bits"],
    ]

    ax1.bar(
        x[:4] - w,
        z5_s1[:4],
        width=w,
        color="#c9d3e0",
        edgecolor="#4a5568",
        linewidth=0.8,
        label=r"Stage-1 1T (scalar pack $b \notin \{4, 8\}$)",
        zorder=3,
    )
    ax1.bar(
        x,
        z5_1t,
        width=w,
        color="#3b82f6",
        edgecolor="#1d4ed8",
        linewidth=0.8,
        label="Split-Slice GFNI 1T (total input)",
        zorder=3,
    )
    ax1.bar(
        x + w,
        z5_4t,
        width=w,
        color="#0f766e",
        edgecolor="#0b4f4a",
        linewidth=0.8,
        label="Split-Slice GFNI 4T (total input)",
        zorder=3,
    )
    ax1.scatter(
        x[3:] + w,
        z5_wan,
        marker="D",
        s=75,
        color="#f59e0b",
        edgecolor="#78350f",
        linewidth=0.9,
        zorder=5,
        label="4T WAN-equiv. (multi-site)",
    )

    for i, val in enumerate(z5_4t):
        txt = f"{val:.2f}" if i < 3 else f"{val:.2f}\n(WAN {z5_wan[i - 3]:.1f})"
        ax1.text(
            x[i] + w,
            val + 1.8,
            txt,
            ha="center",
            va="bottom",
            fontsize=9.4,
            fontweight="bold",
            color="#0b4f4a",
            zorder=6,
        )

    ax1.set_title(
        "(a) Zen 5 AVX-512 GFNI (VGF2P8AFFINEQB, 16 MiB)",
        fontsize=12,
        fontweight="bold",
        pad=8,
    )
    ax1.set_ylabel("Total decoder input (GB/s, in-memory)", fontsize=11)
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=9.8)
    ax1.set_xlim(-0.55, 4.72)
    ax1.set_ylim(0, 95)
    ax1.tick_params(axis="y", labelsize=10)
    ax1.grid(axis="y", linestyle="--", alpha=0.35, zorder=0)
    ax1.legend(loc="upper center", ncol=2, fontsize=8.8, framealpha=0.95)

    # --- Panel (b): Apple M4 Pro ARM64 NEON ---
    m4_1t = [s["new_1t_rec_wire_gbs"] for s in m4]
    m4_4t = [s["new_4t_rec_wire_gbs"] for s in m4]
    m4_10t = [s["new_10t_rec_wire_gbs"] for s in m4]
    m4_wan = [
        m4[3]["new_10t_rec_wire_gbs"] * m4[3]["wan_bits"] / m4[3]["total_bits"],
        m4[4]["new_10t_rec_wire_gbs"] * m4[4]["wan_bits"] / m4[4]["total_bits"],
    ]

    ax2.bar(
        x - w,
        m4_1t,
        width=w,
        color="#93c5fd",
        edgecolor="#2563eb",
        linewidth=0.8,
        label="Split-Slice NEON 1T (total input)",
        zorder=3,
    )
    ax2.bar(
        x,
        m4_4t,
        width=w,
        color="#2563eb",
        edgecolor="#1e3a8a",
        linewidth=0.8,
        label="Split-Slice NEON 4T (total input)",
        zorder=3,
    )
    ax2.bar(
        x + w,
        m4_10t,
        width=w,
        color="#0f766e",
        edgecolor="#0b4f4a",
        linewidth=0.8,
        label="Split-Slice NEON 10T (total input)",
        zorder=3,
    )
    ax2.scatter(
        x[3:] + w,
        m4_wan,
        marker="D",
        s=75,
        color="#f59e0b",
        edgecolor="#78350f",
        linewidth=0.9,
        zorder=5,
        label="10T WAN-equiv. (multi-site)",
    )

    for i, val in enumerate(m4_10t):
        txt = f"{val:.1f}" if i < 3 else f"{val:.1f}\n(WAN {m4_wan[i - 3]:.1f})"
        ax2.text(
            x[i] + w,
            val + 4.0,
            txt,
            ha="center",
            va="bottom",
            fontsize=9.4,
            fontweight="bold",
            color="#0b4f4a",
            zorder=6,
        )

    ax2.set_title(
        "(b) Apple M4 Pro ARM64 NEON (vqtbl1q_u8, 16 MiB)",
        fontsize=12,
        fontweight="bold",
        pad=8,
    )
    ax2.set_ylabel("Total decoder input (GB/s, in-memory)", fontsize=11)
    ax2.set_xticks(x)
    ax2.set_xticklabels(labels, fontsize=9.8)
    ax2.set_xlim(-0.55, 4.72)
    ax2.set_ylim(0, 215)
    ax2.tick_params(axis="y", labelsize=10)
    ax2.grid(axis="y", linestyle="--", alpha=0.35, zorder=0)
    ax2.legend(loc="upper center", ncol=2, fontsize=8.8, framealpha=0.95)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(FIG_DIR / "fig2_simd_split_slice_throughput.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig2_simd_split_slice_throughput.png", dpi=220, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    opt = json.loads((TR_DIR / "optimality_push_results.json").read_text())
    rs1 = json.loads((TR_DIR / "rs_trace_results.json").read_text())
    simd = json.loads((TR_DIR / "simd_trace_repair_receipt.json").read_text())
    make_fig1(opt, rs1)
    make_fig2(simd)
    print("Generated fig1 and fig2 PDF/PNG with pdf.fonttype=42 and clean Norm-One labels.")


if __name__ == "__main__":
    main()
