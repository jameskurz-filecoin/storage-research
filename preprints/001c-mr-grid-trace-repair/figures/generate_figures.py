#!/usr/bin/env python3
"""Generate publication figures for Paper 2 v2 (Zero-Migration Trace Repair).

Reads exact receipts from verifiers/trace_repair/ and exports:
  - fig1_mr_grid_and_rs_bandwidth.{pdf,png}
  - fig2_simd_split_slice_throughput.{pdf,png}
  - fig_isit_mr_grid_overview.{pdf,png} (two-panel MR-grid bandwidth + codec figure for ISIT 2027)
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


def find_data_dir() -> Path:
    path = REPO_ROOT / "verifiers" / "trace_repair"
    if (path / "normone_all_8_orbits_receipt.json").is_file():
        return path
    raise FileNotFoundError(
        "Could not locate trace-repair receipts in verifiers/trace_repair/."
    )


def make_fig1(opt: dict, rs1: dict, normone: dict, rs20_h2h: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(13.8, 4.85), gridspec_kw={"width_ratios": [1.08, 1.0]}
    )

    # --- Panel (a): Multi-Site MR-Grid Direct-Helper WAN Wire Traffic ---
    mr_rows = opt["mr_lrc_h2_joint3"]
    no_sum = normone["summary"]

    labels = [
        r"$T_{3\times 6}$" + "\n(0, 1, 2)",
        r"$T_{3\times 8}$" + "\n(0, 1, 2)",
        r"$T_{3\times 12}$" + "\n(0, 1, 2)",
        r"$T_{3\times 16}$" + "\n(0, 1, 2)",
        r"Norm-One $T_{3\times 17}$" + "\n(1, 1, 2), all 408",
    ]

    # Exact 2-global full-symbol remote minimums: 8*(2n-3) for MR-LRC, 120b for Norm-One
    exact_2g = [8 * (2 * r["n"] - 3) for r in mr_rows] + [120]
    mr_analyt = [12 * (r["n"] - 1) for r in mr_rows]
    no_4cyc = no_sum["total_4cycle_achieved_upper_bound_min_bits"]  # 68
    mr_opt = [r["wan_bits"] for r in mr_rows]
    no_p1 = no_sum["p1_achieved_upper_bound_min_bits"]  # 60 (= Exact OPT by Kernel-Intersection Theorem)
    mr_lbs = [r["counting_lb_bits"] for r in mr_rows]
    no_p1_ki_lb = 60  # Exact global optimum (ceil((9*17-34)/2) = 60)
    no_4c_ki_lb = 67  # Two-stage Site-2-absorbed LB (ceil((9*15-34)/2) + 16 = 67)

    x = np.array([0.0, 1.0, 2.0, 3.0, 4.25])
    w = 0.25

    # Bar 1: Exact 2-global full-symbol min (all 5 codes)
    ax1.bar(
        x - w,
        exact_2g,
        width=w,
        color="#cbd5e1",
        edgecolor="#475569",
        linewidth=0.8,
        label="Exact 2-global full-symbol min",
        zorder=3,
    )
    # Bar 2a: Analytical 12(n-1) for MR-LRC
    ax1.bar(
        x[:4],
        mr_analyt,
        width=w,
        color="#60a5fa",
        edgecolor="#1d4ed8",
        linewidth=0.8,
        label=r"MR-LRC analytical $12(n-1)$",
        zorder=3,
    )
    # Bar 2b: Completed 4-cycle (68b) for Norm-One
    ax1.bar(
        x[4],
        no_4cyc,
        width=w,
        color="#4f46e5",
        edgecolor="#312e81",
        linewidth=0.8,
        label="Norm-One completed 4-cycle (68b)",
        zorder=3,
    )
    # Bar 3: Optimized single-target / Joint-3 trace repair
    ax1.bar(
        x + w,
        mr_opt + [no_p1],
        width=w,
        color="#0f766e",
        edgecolor="#0b4f4a",
        linewidth=0.8,
        label="Joint-3 / Single-target P1 (60b OPT)",
        zorder=3,
    )
    # Red diamonds: F_2-linear lower bounds (GW counting on MR-LRC; Kernel-Intersection 60b/67b on Norm-One)
    lb_xs = list(x[:4] + w) + [x[4], x[4] + w]
    lb_ys = mr_lbs + [no_4c_ki_lb, no_p1_ki_lb]
    ax1.scatter(
        lb_xs,
        lb_ys,
        marker="D",
        s=56,
        color="#dc2626",
        edgecolor="#7f1d1d",
        linewidth=0.75,
        zorder=6,
        label=r"$\mathbb{F}_2$-linear LB (GW / KI: 60b, 67b)",
    )

    # Visual divider between MR-LRC and 2D Norm-One grid
    ax1.axvline(3.62, color="#64748b", linestyle="--", linewidth=1.0, alpha=0.8, zorder=2)

    # Annotate MR-LRC Joint-3 bars (cut vs exact 2-global full-symbol min)
    for i in range(4):
        val = mr_opt[i]
        cut = 100.0 * (exact_2g[i] - val) / exact_2g[i]
        ax1.text(
            x[i] + w + 0.06,
            val + 4.5,
            f"{val}b\n(-{cut:.1f}%)",
            ha="center",
            va="bottom",
            fontsize=8.1,
            fontweight="bold",
            color="#0b4f4a",
            bbox=dict(boxstyle="round,pad=0.08", facecolor="white", edgecolor="none", alpha=0.86),
            zorder=7,
        )

    # Annotate Norm-One 120b, 68b (LB 67b), and 60b (= Exact OPT) cleanly with zero overlap
    ax1.text(
        x[4] - w,
        120 + 5.0,
        "120b",
        ha="center",
        va="bottom",
        fontsize=8.8,
        fontweight="bold",
        color="#334155",
        zorder=7,
    )
    ax1.text(
        x[4] - 0.02,
        no_4cyc + 88.0,
        "68b 4-cyc\n(-43.3%, LB 67b)",
        ha="center",
        va="bottom",
        fontsize=8.0,
        fontweight="bold",
        color="#312e81",
        bbox=dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor="#c7d2fe", alpha=0.94),
        zorder=7,
    )
    ax1.annotate(
        "",
        xy=(x[4], no_4cyc + 2.5),
        xytext=(x[4] - 0.02, no_4cyc + 86.0),
        arrowprops=dict(arrowstyle="-", color="#4f46e5", lw=0.9),
        zorder=5,
    )
    ax1.text(
        x[4] + w + 0.02,
        no_p1 + 148.0,
        "60b P1 (-50.0%)\n= Exact OPT",
        ha="center",
        va="bottom",
        fontsize=8.1,
        fontweight="bold",
        color="#0b4f4a",
        bbox=dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor="#99f6e4", alpha=0.95),
        zorder=7,
    )
    ax1.annotate(
        "",
        xy=(x[4] + w, no_p1 + 3.5),
        xytext=(x[4] + w + 0.02, no_p1 + 146.0),
        arrowprops=dict(arrowstyle="-", color="#0f766e", lw=0.9),
        zorder=5,
    )

    ax1.set_title(
        "(a) Multi-Site MR-Grid Direct-Helper WAN Wire Traffic",
        fontsize=11.6,
        fontweight="bold",
        pad=8,
    )
    ax1.set_ylabel("Cross-site WAN wire bits / symbol byte", fontsize=10.5)
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=9.4)
    ax1.set_xlim(-0.52, 4.92)
    ax1.set_ylim(0, 295)
    ax1.tick_params(axis="y", labelsize=9.8)
    ax1.grid(axis="y", linestyle="--", alpha=0.35, zorder=0)
    ax1.legend(loc="upper left", fontsize=8.1, framealpha=0.95)

    # --- Panel (b): Wide-Stripe RS(20,16) ISA-L Cauchy All-Position Repair ---
    rs20_s1 = next(r for r in rs1["gf256_rs"] if r["code"] == "RS(20,16)")
    rs20_s2 = next(r for r in opt["rs_isal_cauchy_all_pos"] if r["code"] == "RS(20,16)")
    pos = np.arange(20)
    u5_vals = rs20_s1["isal_cauchy_all_pos_bits"]
    opt_vals = rs20_s2["all_pos_bits"]
    h2h_vals = rs20_h2h["combined_sy_sa3"]["per_node"]
    h2h_avg = rs20_h2h["combined_sy_sa3"]["avg"]

    ax2.axvspan(-0.5, 15.5, color="#eff6ff", alpha=0.85, zorder=0)
    ax2.axvspan(15.5, 19.5, color="#fef2f2", alpha=0.85, zorder=0)
    ax2.axvline(15.5, color="#475569", linestyle="--", linewidth=1.1, zorder=2)

    ax2.axhline(
        128,
        color="#334155",
        linestyle="-.",
        linewidth=1.2,
        label="Naive full-symbol (128b)",
        zorder=2,
    )
    ax2.plot(
        pos,
        u5_vals,
        marker="o",
        markersize=4.5,
        linestyle="--",
        color="#d97706",
        linewidth=1.4,
        label=f"Uniform-$U_5$ baseline (avg {rs20_s1['isal_cauchy_avg_bits']:.2f}b)",
        zorder=4,
    )
    ax2.plot(
        pos,
        opt_vals,
        marker="s",
        markersize=4.7,
        linestyle="-",
        color="#0f766e",
        linewidth=1.7,
        label=r"$U_4$-Berman + GL(8,2) " + f"(avg {rs20_s2['avg_bits']:.2f}b)",
        zorder=5,
    )
    ax2.plot(
        pos,
        h2h_vals,
        marker="^",
        markersize=5.0,
        linestyle="-",
        color="#4f46e5",
        linewidth=1.7,
        label=r"rs-repair $S_Y{+}\mathrm{sa3}$ " + f"(avg {h2h_avg:.2f}b)",
        zorder=6,
    )
    ax2.axhline(
        52,
        color="#dc2626",
        linestyle=":",
        linewidth=1.5,
        label="GW counting LB (52b)",
        zorder=2,
    )

    data_avg = sum(opt_vals[:16]) / 16.0
    h2h_data_avg = sum(h2h_vals[:16]) / 16.0
    ax2.text(
        7.5,
        112.5,
        r"Data shards $0..15 \in U_4$"
        + f"\nGL(8,2): {data_avg:.2f}b | "
        + r"$S_Y{+}\mathrm{sa3}$: "
        + f"{h2h_data_avg:.2f}b (83b on 8..11)",
        ha="center",
        va="center",
        fontsize=8.6,
        color="#1e40af",
        bbox=dict(boxstyle="round,pad=0.30", facecolor="#dbeafe", edgecolor="#93c5fd", alpha=0.92),
        zorder=7,
    )
    ax2.text(
        17.5,
        69,
        "Parity\n16..19\n(94b vs 88b)",
        ha="center",
        va="center",
        fontsize=8.8,
        color="#991b1b",
        bbox=dict(boxstyle="round,pad=0.30", facecolor="#fee2e2", edgecolor="#fca5a5", alpha=0.92),
        zorder=7,
    )

    ax2.set_title(
        "(b) Wide-Stripe RS(20,16) ISA-L Cauchy All-Position Repair",
        fontsize=11.6,
        fontweight="bold",
        pad=8,
    )
    ax2.set_xlabel(r"Erased shard index $i^* \in \{0, \dots, 19\}$", fontsize=10.5)
    ax2.set_ylabel("Total wire bits / symbol byte", fontsize=10.5)
    ax2.set_xticks(np.arange(0, 20, 2))
    ax2.set_xlim(-0.5, 19.5)
    ax2.set_ylim(45, 138)
    ax2.tick_params(labelsize=9.8)
    ax2.grid(axis="y", linestyle="--", alpha=0.35, zorder=1)
    ax2.legend(loc="lower left", fontsize=8.3, framealpha=0.95)

    fig.tight_layout(w_pad=2.0)
    fig.savefig(FIG_DIR / "fig1_mr_grid_and_rs_bandwidth.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig1_mr_grid_and_rs_bandwidth.png", dpi=220, bbox_inches="tight")
    plt.close(fig)


def make_fig2(simd: dict, normone_simd: dict, normone_scalar: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(13.8, 4.75), gridspec_kw={"width_ratios": [1.05, 1.0]}
    )

    # --- Panel (a): Split-Slice RS & MR-LRC Recovered-Output Throughput ---
    z5 = simd["simd_benchmarks"]["zen5_epyc_9355p_avx512_gfni"]["schemes"][:4]
    m4 = simd["simd_benchmarks"]["apple_m4_pro_arm64_neon"]["schemes"][:4]

    labels_a = [
        "RS(14,10)\n51b",
        "RS(16,12)\n59b",
        "RS(20,16)\n85b",
        r"$T_{3\times 12}(0,1,2)$" + "\n110b WAN",
    ]
    x_a = np.arange(len(labels_a))
    w_a = 0.20

    z5_1t = [s["new_1t_rec_out_gbs"] for s in z5]
    z5_4t = [s["new_4t_rec_out_gbs"] for s in z5]
    m4_1t = [s["new_1t_rec_out_gbs"] for s in m4]
    m4_10t = [s["new_10t_rec_out_gbs"] for s in m4]

    ax1.bar(
        x_a - 1.5 * w_a,
        z5_1t,
        width=w_a,
        color="#cbd5e1",
        edgecolor="#475569",
        linewidth=0.8,
        label="Zen 5 AVX-512 GFNI 1T",
        zorder=3,
    )
    ax1.bar(
        x_a - 0.5 * w_a,
        z5_4t,
        width=w_a,
        color="#f59e0b",
        edgecolor="#92400e",
        linewidth=0.8,
        label="Zen 5 AVX-512 GFNI 4T",
        zorder=3,
    )
    ax1.bar(
        x_a + 0.5 * w_a,
        m4_1t,
        width=w_a,
        color="#60a5fa",
        edgecolor="#1d4ed8",
        linewidth=0.8,
        label="M4 Pro ARM64 NEON 1T",
        zorder=3,
    )
    ax1.bar(
        x_a + 1.5 * w_a,
        m4_10t,
        width=w_a,
        color="#0f766e",
        edgecolor="#0b4f4a",
        linewidth=0.8,
        label="M4 Pro ARM64 NEON 10T",
        zorder=3,
    )

    for i in range(len(labels_a)):
        ax1.text(
            x_a[i] - 0.5 * w_a,
            z5_4t[i] + 0.45,
            f"{z5_4t[i]:.2f}",
            ha="center",
            va="bottom",
            fontsize=8.3,
            fontweight="bold",
            color="#92400e",
            zorder=6,
        )
        ax1.text(
            x_a[i] + 1.5 * w_a,
            m4_10t[i] + 0.45,
            f"{m4_10t[i]:.2f}",
            ha="center",
            va="bottom",
            fontsize=8.6,
            fontweight="bold",
            color="#0b4f4a",
            zorder=6,
        )

    ax1.set_title(
        "(a) RS & MR-LRC Split-Slice SIMD (Recovered Output, 16 MiB)",
        fontsize=11.4,
        fontweight="bold",
        pad=8,
    )
    ax1.set_ylabel("Recovered output throughput (GB/s, RAM)", fontsize=10.5)
    ax1.set_xticks(x_a)
    ax1.set_xticklabels(labels_a, fontsize=9.6)
    ax1.set_ylim(0, 29.0)
    ax1.tick_params(axis="y", labelsize=9.8)
    ax1.grid(axis="y", linestyle="--", alpha=0.35, zorder=0)
    ax1.legend(loc="upper right", fontsize=8.6, framealpha=0.95)

    # --- Panel (b): Norm-One T_{3x17}(1,1,2) Buffer-Isolated 60b / 68b Codec ---
    oa = normone_simd["orbits"][0]
    ob = normone_simd["orbits"][1]

    labels_b = [
        "Orbit A (QR, d=1)\nP1 60b (16 MiB)",
        "Orbit B (QNR, d=3)\nP1 60b (16 MiB)",
        "Orbit A (QR, d=1)\n4-Cyc 68b (64 MiB)",
        "Orbit B (QNR, d=3)\n4-Cyc 68b (64 MiB)",
    ]
    x_b = np.arange(len(labels_b))
    w_b = 0.24

    t1_b = [
        oa["phase1_60b_decode"]["1t_recovered_out_gbps"],
        ob["phase1_60b_decode"]["1t_recovered_out_gbps"],
        oa["completed_4cycle_68b_decode"]["1t_recovered_out_gbps"],
        ob["completed_4cycle_68b_decode"]["1t_recovered_out_gbps"],
    ]
    t4_b = [
        oa["phase1_60b_decode"]["4t_recovered_out_gbps"],
        ob["phase1_60b_decode"]["4t_recovered_out_gbps"],
        oa["completed_4cycle_68b_decode"]["4t_recovered_out_gbps"],
        ob["completed_4cycle_68b_decode"]["4t_recovered_out_gbps"],
    ]
    t10_b = [
        oa["phase1_60b_decode"]["mt_recovered_out_gbps"],
        ob["phase1_60b_decode"]["mt_recovered_out_gbps"],
        oa["completed_4cycle_68b_decode"]["mt_recovered_out_gbps"],
        ob["completed_4cycle_68b_decode"]["mt_recovered_out_gbps"],
    ]
    # Portable scalar C11 10T recovered output loaded directly from normone_68b_scalar_receipt.json
    scalar_10t_4c = [
        normone_scalar["orbits"][0]["completed_4cycle_68b_decode"]["mt_recovered_out_gbps"],
        normone_scalar["orbits"][1]["completed_4cycle_68b_decode"]["mt_recovered_out_gbps"],
    ]

    ax2.bar(
        x_b - w_b,
        t1_b,
        width=w_b,
        color="#93c5fd",
        edgecolor="#2563eb",
        linewidth=0.8,
        label="M4 Pro NEON 1T",
        zorder=3,
    )
    ax2.bar(
        x_b,
        t4_b,
        width=w_b,
        color="#2563eb",
        edgecolor="#1e3a8a",
        linewidth=0.8,
        label="M4 Pro NEON 4T",
        zorder=3,
    )
    ax2.bar(
        x_b + w_b,
        t10_b,
        width=w_b,
        color="#0f766e",
        edgecolor="#0b4f4a",
        linewidth=0.8,
        label="M4 Pro NEON 10T",
        zorder=3,
    )
    ax2.scatter(
        x_b[2:] + w_b,
        scalar_10t_4c,
        marker="D",
        s=60,
        color="#dc2626",
        edgecolor="#7f1d1d",
        linewidth=0.8,
        zorder=6,
        label=f"Portable scalar C11 10T ({scalar_10t_4c[0]:.2f} / {scalar_10t_4c[1]:.2f})",
    )

    for i in range(len(labels_b)):
        ax2.text(
            x_b[i] + w_b,
            t10_b[i] + 0.35,
            f"{t10_b[i]:.2f}",
            ha="center",
            va="bottom",
            fontsize=8.8,
            fontweight="bold",
            color="#0b4f4a",
            zorder=6,
        )
        ax2.text(
            x_b[i],
            t4_b[i] + 0.35,
            f"{t4_b[i]:.2f}",
            ha="center",
            va="bottom",
            fontsize=8.0,
            color="#1e3a8a",
            zorder=6,
        )

    ax2.text(
        0.52,
        11.2,
        "Site-2 helper extract (10T NEON):\n109.86 / 97.72 GB/s scan\n(Site-1 WAN = 0 bytes)",
        ha="center",
        va="center",
        fontsize=8.5,
        color="#0f172a",
        bbox=dict(boxstyle="round,pad=0.30", facecolor="#f1f5f9", edgecolor="#94a3b8", alpha=0.95),
        zorder=6,
    )

    ax2.set_title(
        r"(b) Norm-One $T_{3\times 17}(1,1,2)$ 60b/68b Buffer-Isolated Codec",
        fontsize=11.4,
        fontweight="bold",
        pad=8,
    )
    ax2.set_ylabel("Recovered output throughput (GB/s, RAM)", fontsize=10.5)
    ax2.set_xticks(x_b)
    ax2.set_xticklabels(labels_b, fontsize=9.0)
    ax2.set_ylim(0, 17.5)
    ax2.tick_params(axis="y", labelsize=9.8)
    ax2.grid(axis="y", linestyle="--", alpha=0.35, zorder=0)
    ax2.legend(loc="upper left", fontsize=8.4, framealpha=0.95)

    fig.tight_layout(w_pad=2.0)
    fig.savefig(FIG_DIR / "fig2_simd_split_slice_throughput.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig2_simd_split_slice_throughput.png", dpi=220, bbox_inches="tight")
    plt.close(fig)


def make_fig_isit(opt: dict, normone: dict, normone_simd: dict, normone_scalar: dict) -> None:
    """Two-panel MR-grid-only figure for the 5+1 page ISIT 2027 cut."""
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(13.8, 4.55), gridspec_kw={"width_ratios": [1.08, 1.0]}
    )

    # Panel (a): Multi-Site MR-Grid Direct-Helper WAN Wire Traffic
    mr_rows = opt["mr_lrc_h2_joint3"]
    no_sum = normone["summary"]
    labels = [
        r"$T_{3\times 6}$" + "\n(0, 1, 2)",
        r"$T_{3\times 8}$" + "\n(0, 1, 2)",
        r"$T_{3\times 12}$" + "\n(0, 1, 2)",
        r"$T_{3\times 16}$" + "\n(0, 1, 2)",
        r"Norm-One $T_{3\times 17}$" + "\n(1, 1, 2), all 408",
    ]
    exact_2g = [8 * (2 * r["n"] - 3) for r in mr_rows] + [120]
    mr_analyt = [12 * (r["n"] - 1) for r in mr_rows]
    no_4cyc = no_sum["total_4cycle_achieved_upper_bound_min_bits"]
    mr_opt = [r["wan_bits"] for r in mr_rows]
    no_p1 = no_sum["p1_achieved_upper_bound_min_bits"]
    mr_lbs = [r["counting_lb_bits"] for r in mr_rows]
    no_p1_ki_lb = 60
    no_4c_ki_lb = 67

    x = np.array([0.0, 1.0, 2.0, 3.0, 4.25])
    w = 0.25
    ax1.bar(x - w, exact_2g, width=w, color="#cbd5e1", edgecolor="#475569", linewidth=0.8,
            label="Exact 2-global full-symbol min", zorder=3)
    ax1.bar(x[:4], mr_analyt, width=w, color="#60a5fa", edgecolor="#1d4ed8", linewidth=0.8,
            label=r"MR-LRC analytical $12(n-1)$", zorder=3)
    ax1.bar(x[4], no_4cyc, width=w, color="#4f46e5", edgecolor="#312e81", linewidth=0.8,
            label="Norm-One completed 4-cycle (68b)", zorder=3)
    ax1.bar(x + w, mr_opt + [no_p1], width=w, color="#0f766e", edgecolor="#0b4f4a", linewidth=0.8,
            label="Joint-3 / Single-target P1 (60b OPT)", zorder=3)
    lb_xs = list(x[:4] + w) + [x[4], x[4] + w]
    lb_ys = mr_lbs + [no_4c_ki_lb, no_p1_ki_lb]
    ax1.scatter(lb_xs, lb_ys, marker="D", s=56, color="#dc2626", edgecolor="#7f1d1d", linewidth=0.75,
                zorder=6, label=r"$\mathbb{F}_2$-linear LB (GW / KI: 60b, 67b)")
    ax1.axvline(3.62, color="#64748b", linestyle="--", linewidth=1.0, alpha=0.8, zorder=2)

    for i in range(4):
        val = mr_opt[i]
        cut = 100.0 * (exact_2g[i] - val) / exact_2g[i]
        ax1.text(x[i] + w + 0.06, val + 4.5, f"{val}b\n(-{cut:.1f}%)", ha="center", va="bottom",
                 fontsize=8.1, fontweight="bold", color="#0b4f4a",
                 bbox=dict(boxstyle="round,pad=0.08", facecolor="white", edgecolor="none", alpha=0.86),
                 zorder=7)

    ax1.text(x[4] - w, 125.0, "120b", ha="center", va="bottom", fontsize=8.8, fontweight="bold",
             color="#334155", zorder=7)
    ax1.text(x[4] - 0.02, no_4cyc + 88.0, "68b 4-cyc\n(-43.3%, LB 67b)", ha="center", va="bottom", fontsize=8.0,
             fontweight="bold", color="#312e81",
             bbox=dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor="#c7d2fe", alpha=0.94),
             zorder=7)
    ax1.annotate("", xy=(x[4], no_4cyc + 2.5), xytext=(x[4] - 0.02, no_4cyc + 86.0),
                 arrowprops=dict(arrowstyle="-", color="#4f46e5", lw=0.9), zorder=5)
    ax1.text(x[4] + w + 0.02, no_p1 + 148.0, "60b P1 (-50.0%)\n= Exact OPT", ha="center", va="bottom", fontsize=8.1,
             fontweight="bold", color="#0b4f4a",
             bbox=dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor="#99f6e4", alpha=0.95),
             zorder=7)
    ax1.annotate("", xy=(x[4] + w, no_p1 + 3.5), xytext=(x[4] + w + 0.02, no_p1 + 146.0),
                 arrowprops=dict(arrowstyle="-", color="#0f766e", lw=0.9), zorder=5)

    ax1.set_title("(a) Multi-Site MR-Grid Direct-Helper WAN Wire Traffic",
                  fontsize=11.4, fontweight="bold", pad=8)
    ax1.set_ylabel("Cross-site WAN wire bits / symbol byte", fontsize=10.5)
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=9.2)
    ax1.set_xlim(-0.52, 4.92)
    ax1.set_ylim(0, 295)
    ax1.tick_params(axis="y", labelsize=9.8)
    ax1.grid(axis="y", linestyle="--", alpha=0.35, zorder=0)
    ax1.legend(loc="upper left", fontsize=8.0, framealpha=0.95)

    # Panel (b): Norm-One T_{3x17}(1,1,2) Buffer-Isolated 60b / 68b Codec
    oa = normone_simd["orbits"][0]
    ob = normone_simd["orbits"][1]
    labels_b = [
        "Orbit A (QR, d=1)\nP1 60b (16 MiB)",
        "Orbit B (QNR, d=3)\nP1 60b (16 MiB)",
        "Orbit A (QR, d=1)\n4-Cyc 68b (64 MiB)",
        "Orbit B (QNR, d=3)\n4-Cyc 68b (64 MiB)",
    ]
    x_b = np.arange(len(labels_b))
    w_b = 0.24
    t1_b = [
        oa["phase1_60b_decode"]["1t_recovered_out_gbps"],
        ob["phase1_60b_decode"]["1t_recovered_out_gbps"],
        oa["completed_4cycle_68b_decode"]["1t_recovered_out_gbps"],
        ob["completed_4cycle_68b_decode"]["1t_recovered_out_gbps"],
    ]
    t4_b = [
        oa["phase1_60b_decode"]["4t_recovered_out_gbps"],
        ob["phase1_60b_decode"]["4t_recovered_out_gbps"],
        oa["completed_4cycle_68b_decode"]["4t_recovered_out_gbps"],
        ob["completed_4cycle_68b_decode"]["4t_recovered_out_gbps"],
    ]
    t10_b = [
        oa["phase1_60b_decode"]["mt_recovered_out_gbps"],
        ob["phase1_60b_decode"]["mt_recovered_out_gbps"],
        oa["completed_4cycle_68b_decode"]["mt_recovered_out_gbps"],
        ob["completed_4cycle_68b_decode"]["mt_recovered_out_gbps"],
    ]
    scalar_10t_4c = [
        normone_scalar["orbits"][0]["completed_4cycle_68b_decode"]["mt_recovered_out_gbps"],
        normone_scalar["orbits"][1]["completed_4cycle_68b_decode"]["mt_recovered_out_gbps"],
    ]

    ax2.bar(x_b - w_b, t1_b, width=w_b, color="#93c5fd", edgecolor="#2563eb", linewidth=0.8,
            label="M4 Pro NEON 1T", zorder=3)
    ax2.bar(x_b, t4_b, width=w_b, color="#2563eb", edgecolor="#1e3a8a", linewidth=0.8,
            label="M4 Pro NEON 4T", zorder=3)
    ax2.bar(x_b + w_b, t10_b, width=w_b, color="#0f766e", edgecolor="#0b4f4a", linewidth=0.8,
            label="M4 Pro NEON 10T", zorder=3)
    ax2.scatter(x_b[2:] + w_b, scalar_10t_4c, marker="D", s=60, color="#dc2626", edgecolor="#7f1d1d",
                linewidth=0.8, zorder=6,
                label=f"Portable scalar C11 10T ({scalar_10t_4c[0]:.2f} / {scalar_10t_4c[1]:.2f})")

    for i in range(len(labels_b)):
        ax2.text(x_b[i] + w_b, t10_b[i] + 0.35, f"{t10_b[i]:.2f}", ha="center", va="bottom",
                 fontsize=8.8, fontweight="bold", color="#0b4f4a", zorder=6)
        ax2.text(x_b[i], t4_b[i] + 0.35, f"{t4_b[i]:.2f}", ha="center", va="bottom",
                 fontsize=8.0, color="#1e3a8a", zorder=6)

    ax2.text(0.52, 11.2, "Site-2 helper extract (10T NEON):\n109.86 / 97.72 GB/s scan\n(Site-1 WAN = 0 bytes)",
             ha="center", va="center", fontsize=8.4, color="#0f172a",
             bbox=dict(boxstyle="round,pad=0.30", facecolor="#f1f5f9", edgecolor="#94a3b8", alpha=0.95),
             zorder=6)

    ax2.set_title(r"(b) Norm-One $T_{3\times 17}(1,1,2)$ 60b/68b Buffer-Isolated Codec",
                  fontsize=11.4, fontweight="bold", pad=8)
    ax2.set_ylabel("Recovered output throughput (GB/s, RAM)", fontsize=10.5)
    ax2.set_xticks(x_b)
    ax2.set_xticklabels(labels_b, fontsize=9.0)
    ax2.set_ylim(0, 17.5)
    ax2.tick_params(axis="y", labelsize=9.8)
    ax2.grid(axis="y", linestyle="--", alpha=0.35, zorder=0)
    ax2.legend(loc="upper left", fontsize=8.3, framealpha=0.95)

    fig.tight_layout(w_pad=2.0)
    fig.savefig(FIG_DIR / "fig_isit_mr_grid_overview.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig_isit_mr_grid_overview.png", dpi=220, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    data_dir = find_data_dir()
    opt = json.loads((data_dir / "optimality_push_results.json").read_text())
    rs1 = json.loads((data_dir / "rs_trace_results.json").read_text())
    simd = json.loads((data_dir / "simd_trace_repair_receipt.json").read_text())
    normone = json.loads((data_dir / "normone_all_8_orbits_receipt.json").read_text())
    normone_simd = json.loads((data_dir / "normone_68b_simd_receipt.json").read_text())
    normone_scalar = json.loads((data_dir / "normone_68b_scalar_receipt.json").read_text())
    rs20_h2h = json.loads((data_dir / "rs20_16_rsrepair_results.json").read_text())
    make_fig1(opt, rs1, normone, rs20_h2h)
    make_fig2(simd, normone_simd, normone_scalar)
    make_fig_isit(opt, normone, normone_simd, normone_scalar)
    print(f"Generated v2 fig1, fig2, and fig_isit PDF/PNG from {data_dir} with pdf.fonttype=42.")


if __name__ == "__main__":
    main()
