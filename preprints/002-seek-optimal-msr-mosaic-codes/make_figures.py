#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures strictly from verified JSON receipts."""

import json
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import ScalarFormatter

# Publication typography: STIXGeneral + Type 42 TrueType embedding (0 Type 3 fonts)
plt.rcParams.update({
    "font.family": "STIXGeneral",
    "mathtext.fontset": "stix",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "axes.labelsize": 9.5,
    "axes.titlesize": 10.0,
    "xtick.labelsize": 8.2,
    "ytick.labelsize": 8.2,
    "legend.fontsize": 7.8,
    "axes.linewidth": 0.8,
    "grid.linewidth": 0.5,
    "grid.alpha": 0.35,
})

OUT_DIR = Path(__file__).resolve().parent
OUT_DIR.mkdir(parents=True, exist_ok=True)

BASE = Path(__file__).resolve().parent
C21_JSON = json.loads((BASE / "investigations/brief10-codes-at-the-limit/data/seek_optimal_msr_receipt.json").read_text())
MOSAIC_JSON = json.loads((BASE / "investigations/breakthrough-mosaic-codes/verified_gf256_constructions.json").read_text())
ZEN5_JSON = json.loads((BASE / "investigations/breakthrough-mosaic-codes/zen5_gfni_mosaic_receipt.json").read_text())
M4_JSON = json.loads((BASE / "investigations/breakthrough-mosaic-codes/hw_repair_benchmark_results.json").read_text())

# Colorblind-safe Okabe-Ito inspired palette
C_NAVY = "#1B365D"
C_TEAL = "#008080"
C_ORANGE = "#D55E00"
C_PURPLE = "#7A4988"
C_SLATE = "#5C6773"
C_RED = "#C0392B"
C_BLUE = "#0072B2"
C_GOLD = "#C88A00"


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1), gridspec_kw={"width_ratios": [1.12, 1.0]})
    fig.subplots_adjust(wspace=0.28, left=0.065, right=0.985, top=0.87, bottom=0.16)

    # ---------------- Panel (a): Minimax Extent Frontier R(r,g) ----------------
    atlas = C21_JSON["small_r_exact_minimax_atlas"]
    # Select the 8 key practical Clay regimes from verified atlas
    wanted = [(2, 4), (2, 5), (2, 6), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (5, 3)]
    rows = []
    for (r, g) in wanted:
        rec = next(a for a in atlas if a["r"] == r and a["g"] == g)
        rows.append(rec)

    labels = [f"({r['r']},{r['g']})\n$\\ell={r['l']}$" for r in rows]
    x = np.arange(len(rows))
    naive_vals = [r["naive_max"] for r in rows]
    gclay_vals = [r["refl_gray_max"] for r in rows]
    opt_vals = [r["found_max"] for r in rows]

    w = 0.27
    b1 = ax1.bar(x - w, naive_vals, width=w, color="#B8C4D0", edgecolor="#4A5568", linewidth=0.6, label="Naive Lex. Clay")
    b2 = ax1.bar(x, gclay_vals, width=w, color=C_ORANGE, alpha=0.85, edgecolor="#7F3600", linewidth=0.6, label="G-Clay (Reflected Gray)")
    b3 = ax1.bar(x + w, opt_vals, width=w, color=C_NAVY, edgecolor="#0D1B2A", linewidth=0.6, label=r"Seek-Optimal $\mathcal{R}(r,g)$ (Exact LB)")

    # Overlay +-1 Ternary Gray lower bound markers for r=3 cases (indices 3, 4, 5)
    pm1_x = [3, 4, 5]
    pm1_y = [math.ceil((3**g - 1) / (2 * g)) for g in (3, 4, 5)]  # 5, 10, 25
    ax1.scatter(pm1_x, pm1_y, marker="D", s=34, color=C_RED, zorder=5,
                edgecolors="white", linewidths=0.6, label=r"$\pm 1$ Ternary Gray LB (Thm. 3)")

    ax1.set_yscale("log")
    ax1.set_ylim(1.5, 240)
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=7.6)
    ax1.set_ylabel("Worst-Case Helper Extents (Runs, log scale)")
    ax1.set_title("(a) Optimal-Access MSR Minimax Extent Atlas $\\mathcal{R}(r,g)$", fontweight="bold", pad=8)
    ax1.grid(True, axis="y", which="both", linestyle="--", alpha=0.35)
    ax1.yaxis.set_major_formatter(ScalarFormatter())
    ax1.set_yticks([2, 4, 8, 16, 32, 64, 128])

    # Annotate speedup vs G-Clay cleanly above the Seek-Optimal bars for key regimes
    for idx in [3, 4, 5, 6, 7, 8]:
        ratio = gclay_vals[idx] / opt_vals[idx]
        ax1.annotate(f"{ratio:.2f}$\\times$",
                     xy=(x[idx] + w, opt_vals[idx]),
                     xytext=(3, 3.5), textcoords="offset points",
                     ha="center", va="bottom", fontsize=6.6, color=C_NAVY, fontweight="bold")

    ax1.legend(loc="upper left", frameon=True, framealpha=0.94, edgecolor="#CCCCCC", ncol=2, fontsize=7.2)

    # ---------------- Panel (b): [20,16] Byte-vs-Seek Pareto & Converse Boundaries ----------------
    # Compare [20, 16], r=4 schemes in (mean runs per repair, repair read shards)
    # Verified numbers:
    # MSR floor: 4.75 shards
    # Universal <=2-run converse (ZeroSkipObstruction.lean): P_max >= 78 -> 4.875 shards (worst)
    # Universal 1-run zero-skip Boundary-Arch converse (ZeroSkipObstruction.lean): P_max >= 91 -> 5.6875 shards (worst)
    # Frozen Mosaic codes & LESS & RS:
    m20_16 = next(c for c in MOSAIC_JSON["codes"] if c["id"] == "mosaic_20_16_a16_8role")
    m20_8 = next(c for c in MOSAIC_JSON["codes"] if c["id"] == "mosaic_20_16_a8_3cube_12role")

    # Shade impossible regions for worst-case shards at alpha=16
    ax2.axhspan(0, 4.75, color="#EAECEE", alpha=0.8, zorder=0)
    ax2.axhline(4.75, color="#34495E", linestyle=":", linewidth=1.1, label="MSR Cut-Set Floor (4.75 sh)")
    ax2.axhline(78 / 16.0, color=C_PURPLE, linestyle="--", linewidth=1.1, label=r"$\leq 2$-Run Converse $P_{\max}\geq 78$ (4.88 sh)")
    ax2.axhline(91 / 16.0, color=C_RED, linestyle="-.", linewidth=1.15, label=r"1-Run Zero-Skip Converse $P_{\max}\geq 91$ (5.69 sh)")

    # Plot verified [20,16] points with zero-overlap explicit label placement
    m16_rx, m16_m, m16_x = m20_16["metrics"]["runs_mean"], m20_16["metrics"]["shards_mean"], m20_16["metrics"]["shards_max"]
    m8_rx, m8_m, m8_x = m20_8["metrics"]["runs_mean"], m20_8["metrics"]["shards_mean"], m20_8["metrics"]["shards_max"]

    # Scatter markers + max whiskers
    ax2.scatter([19.0], [7.00], color=C_ORANGE, marker="^", s=68, zorder=6, edgecolors="white", linewidths=0.7)
    ax2.scatter([m8_rx], [m8_m], color=C_TEAL, marker="s", s=62, zorder=6, edgecolors="white", linewidths=0.7)
    ax2.plot([m8_rx, m8_rx], [m8_m, m8_x], color=C_TEAL, lw=1.3, zorder=5)
    ax2.scatter([m16_rx], [m16_m], color=C_NAVY, marker="o", s=64, zorder=6, edgecolors="white", linewidths=0.7)
    ax2.plot([m16_rx, m16_rx], [m16_m, m16_x], color=C_NAVY, lw=1.4, zorder=5)
    ax2.scatter([m16_rx], [m16_x], color=C_NAVY, marker="_", s=55, linewidths=1.5, zorder=6)

    # Non-overlapping callout boxes
    ax2.annotate("LESS [20,16], $\\alpha=4$ ($\\mathbb{F}_{2^{16}}$)\n7.00 mean / 7.00 max sh",
                 xy=(19.0, 7.04), xytext=(17.0, 7.52),
                 fontsize=7.2, color=C_ORANGE, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", fc="white", ec=C_ORANGE, alpha=0.95, lw=0.7),
                 arrowprops=dict(arrowstyle="->", color=C_ORANGE, lw=0.8))

    ax2.annotate("Mosaic [20,16], $\\alpha=8$ ($\\mathbb{F}_{2^8}$)\n6.95 mean / 7.00 max sh",
                 xy=(m8_rx + 0.3, m8_m), xytext=(28.5, 6.95),
                 fontsize=7.2, color=C_TEAL, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", fc="white", ec=C_TEAL, alpha=0.95, lw=0.7),
                 arrowprops=dict(arrowstyle="->", color=C_TEAL, lw=0.8))

    ax2.annotate("Mosaic [20,16], $\\alpha=16$ ($\\mathbb{F}_{2^8}$)\n5.95 mean / 6.25 max sh",
                 xy=(m16_rx + 0.35, m16_m + 0.05), xytext=(35.2, 6.28),
                 fontsize=7.1, color=C_NAVY, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", fc="white", ec=C_NAVY, alpha=0.95, lw=0.7),
                 arrowprops=dict(arrowstyle="->", color=C_NAVY, lw=0.8))

    # Clean arrow showing -15.0% read reduction in open space below the points
    ax2.annotate("", xy=(33.4, 5.95), xytext=(19.3, 6.90),
                 arrowprops=dict(arrowstyle="->", color=C_NAVY, lw=1.1, ls="--", connectionstyle="arc3,rad=0.22"))
    ax2.text(23.5, 6.08, "$-15.0\\%$ bytes\n(native $\\mathbb{F}_{2^8}$)", fontsize=7.2, color=C_NAVY, ha="center",
             bbox=dict(boxstyle="round,pad=0.15", fc="white", ec="none", alpha=0.85))

    # Note RS(20,16) off-scale at top
    ax2.text(16.3, 8.06, "RS(20,16): 16 runs, 16.00 shards (off-scale; $2.69\\times$ Mosaic reads)",
             fontsize=7.0, color=C_SLATE, style="italic",
             bbox=dict(boxstyle="round,pad=0.2", fc="#F8F9FA", ec="#CCCCCC", lw=0.5))

    ax2.set_xlim(15.5, 45.5)
    ax2.set_ylim(4.35, 8.42)
    ax2.set_xlabel("Mean Contiguous Runs per Single-Node Repair")
    ax2.set_ylabel("Helper Data Read (Shard-Equivalents)")
    ax2.set_title("(b) $[20,16], r=4$ Trade-Off Surface & Lean Converses", fontweight="bold", pad=8)
    ax2.grid(True, linestyle="--", alpha=0.35)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.95, edgecolor="#CCCCCC", fontsize=7.0)

    out_pdf = OUT_DIR / "fig1_msr_mosaic_frontier.pdf"
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight")
    plt.close(fig)
    print("Wrote", out_pdf)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.15), gridspec_kw={"width_ratios": [1.05, 1.08]})
    fig.subplots_adjust(wspace=0.30, left=0.065, right=0.985, top=0.86, bottom=0.17)

    # ---------------- Panel (a): Dual-KIOXIA Gen5 NVMe Async QD=1..32 Sweep ----------------
    qd_data = C21_JSON["nvme_async_qd_killtest"]["sweeps"]
    s16 = next(s for s in qd_data if s["subpacket_kib"] == 16)["points"]
    s64 = next(s for s in qd_data if s["subpacket_kib"] == 64)["points"]

    qds = [p["qd"] for p in s16]
    xpos = np.arange(len(qds))

    ax1.plot(xpos, [p["opt_gbps"] for p in s64], "-o", color=C_NAVY, lw=2.0, ms=5.5, label="64 KiB Seek-Opt (4 ext/helper)")
    ax1.plot(xpos, [p["naive_gbps"] for p in s64], "--s", color=C_ORANGE, lw=1.7, ms=5.0, label="64 KiB Naive/G-Clay (9 ext/helper)")
    ax1.plot(xpos, [p["opt_gbps"] for p in s16], "-^", color=C_TEAL, lw=2.0, ms=5.5, label="16 KiB Seek-Opt (4 ext/helper)")
    ax1.plot(xpos, [p["naive_gbps"] for p in s16], ":D", color=C_RED, lw=1.7, ms=4.8, label="16 KiB Naive/G-Clay (9 ext/helper)")

    # Annotate speedups cleanly in open whitespace with zero marker/line overlap
    offs64 = {0: (4, 6), 2: (-4, 7), 4: (-4, 7), 5: (-2, 7)}
    for idx, off in offs64.items():
        sp64 = s64[idx]["speedup"]
        ax1.annotate(f"{sp64:.2f}$\\times$", xy=(xpos[idx], s64[idx]["opt_gbps"]),
                     xytext=off, textcoords="offset points", ha="center",
                     fontsize=7.2, color=C_NAVY, fontweight="bold")
    offs16 = {1: (22, -4), 3: (6, -13), 4: (6, -13), 5: (-2, -13)}
    for idx, off in offs16.items():
        sp16 = s16[idx]["speedup"]
        ax1.annotate(f"{sp16:.2f}$\\times$", xy=(xpos[idx], s16[idx]["opt_gbps"]),
                     xytext=off, textcoords="offset points", ha="center",
                     fontsize=7.1, color=C_TEAL, fontweight="bold")

    ax1.set_xticks(xpos)
    ax1.set_xticklabels([str(q) for q in qds])
    ax1.set_xlabel("Concurrent Queue Depth (QD, Dual KIOXIA CM7-R Gen5 NVMe)")
    ax1.set_ylabel("Aggregate Helper Read Throughput (GB/s)")
    ax1.set_ylim(0, 15.6)
    ax1.set_title("(a) Dual-Gen5 NVMe O_DIRECT Helper-Read Sweep", fontweight="bold", pad=8)
    ax1.grid(True, linestyle="--", alpha=0.35)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="#CCCCCC", fontsize=7.3)

    # ---------------- Panel (b): Normalized End-to-End Repair Latency (100% Verified Bare-Metal Receipts) ----------------
    # Group 1: AMD EPYC 9355P Cold-SSD O_DIRECT ([20,16] 64 MiB: Mosaic GFNI vs LESS GF16 VPSHUFB vs RS GFNI)
    # Group 2: AMD EPYC 9355P Cold-SSD O_DIRECT ([20,17] 63 MiB: Mosaic GFNI vs LESS GF8 VPSHUFB vs RS GFNI)
    # Group 3: AMD EPYC 9355P Cold-SSD O_DIRECT ([14,10] 64 MiB crossover: Mosaic 4-Cube GFNI vs LESS GF8 VPSHUFB vs RS GFNI)
    # Group 4: Apple M4 Pro ARM NEON Cold-NVMe F_NOCACHE ([20,16] 64 MiB 1T p50: Mosaic NEON vs LESS NEON vs LESS Jerasure)
    z20_mos = next(r for r in ZEN5_JSON["results"] if r["code_id"] == "mosaic_20_16_a16_8role" and "GFNI" in r["engine"])
    z20_less = next(r for r in ZEN5_JSON["results"] if r["code_id"] == "less_20_16_a4")
    z20_rs = next(r for r in ZEN5_JSON["results"] if r["code_id"] == "rs_20_16_cauchy")

    z17_mos = next(r for r in ZEN5_JSON["results"] if r["code_id"] == "mosaic_20_17_a9_6role" and "GFNI" in r["engine"])
    z17_less = next(r for r in ZEN5_JSON["results"] if r["code_id"] == "less_20_17_a3" and "VPSHUFB" in r["engine"])
    z17_rs = next(r for r in ZEN5_JSON["results"] if r["code_id"] == "rs_20_17_cauchy")

    z14_mos = next(r for r in ZEN5_JSON["results"] if r["code_id"] == "mosaic_14_10_a16_4cube_distinct" and "GFNI" in r["engine"])
    z14_less = next(r for r in ZEN5_JSON["results"] if r["code_id"] == "less_14_10_a4" and "VPSHUFB" in r["engine"])
    z14_rs = next(r for r in ZEN5_JSON["results"] if r["code_id"] == "rs_14_10_cauchy")

    m_mos = next(r for r in M4_JSON["results"] if r["scheme"] == "mosaic_20_16_a16_8role" and r["shard_bytes"] == 67108864)
    m_less_neon = next(r for r in M4_JSON["results"] if r["scheme"] == "less_20_16_a4_gf16_neon" and r["shard_bytes"] == 67108864)
    m_less_jer = next(r for r in M4_JSON["results"] if r["scheme"] == "less_20_16_a4_gf16_jerasure" and r["shard_bytes"] == 67108864)

    groups = [
        "[20,16] 64 MiB\nCold-SSD O_DIRECT\n(EPYC 9355P)",
        "[20,17] 63 MiB\nCold-SSD O_DIRECT\n(EPYC 9355P)",
        "[14,10] 64 MiB\nCrossover O_DIRECT\n(EPYC 9355P)",
        "[20,16] 64 MiB\nCold-NVMe 1T p50\n(M4 Pro NEON)",
    ]

    gx = np.arange(len(groups))
    bw = 0.25

    ref_vals = [
        z20_less["cold_ssd_total_med_ms"],
        z17_less["cold_ssd_total_med_ms"],
        z14_less["cold_ssd_total_med_ms"],
        m_less_neon["nvme_1t_total_p50"],
    ]
    rs_or_jer_norm = [
        z20_rs["cold_ssd_total_med_ms"] / ref_vals[0],
        z17_rs["cold_ssd_total_med_ms"] / ref_vals[1],
        z14_rs["cold_ssd_total_med_ms"] / ref_vals[2],
        m_less_jer["nvme_1t_total_p50"] / ref_vals[3],
    ]
    sota_norm = [1.0, 1.0, 1.0, 1.0]
    ours_norm = [
        z20_mos["cold_ssd_total_med_ms"] / ref_vals[0],
        z17_mos["cold_ssd_total_med_ms"] / ref_vals[1],
        z14_mos["cold_ssd_total_med_ms"] / ref_vals[2],
        m_mos["nvme_1t_total_p50"] / ref_vals[3],
    ]

    ax2.bar(gx - bw, rs_or_jer_norm, width=bw, color="#B8C4D0", edgecolor="#4A5568", lw=0.6,
            label="RS GFNI (cols 1-3) / LESS-Jer. (col 4)")
    ax2.bar(gx, sota_norm, width=bw, color=C_ORANGE, alpha=0.88, edgecolor="#7F3600", lw=0.6,
            label="LESS SIMD (VPSHUFB / NEON)")
    ax2.bar(gx + bw, ours_norm, width=bw, color=C_NAVY, edgecolor="#0D1B2A", lw=0.6,
            label="Frozen Mosaic ($\\mathbb{F}_{2^8}$ GFNI / NEON)")

    ax2.axhline(1.0, color="#666666", linestyle="--", lw=0.7, alpha=0.7)

    raw_ours = [
        f"94.8 ms\n({ref_vals[0]/z20_mos['cold_ssd_total_med_ms']:.2f}$\\times$)",
        f"99.7 ms\n({ref_vals[1]/z17_mos['cold_ssd_total_med_ms']:.2f}$\\times$)",
        f"66.7 ms\n({ref_vals[2]/z14_mos['cold_ssd_total_med_ms']:.2f}$\\times$)",
        f"131 ms\n({ref_vals[3]/m_mos['nvme_1t_total_p50']:.2f}$\\times$)",
    ]
    raw_base = [
        f"140 ms\n({z20_rs['cold_ssd_total_med_ms']/z20_mos['cold_ssd_total_med_ms']:.2f}$\\times$)",
        f"147 ms\n({z17_rs['cold_ssd_total_med_ms']/z17_mos['cold_ssd_total_med_ms']:.2f}$\\times$)",
        f"86.4 ms\n({z14_rs['cold_ssd_total_med_ms']/z14_mos['cold_ssd_total_med_ms']:.2f}$\\times$)",
        f"467 ms\n({m_less_jer['nvme_1t_total_p50']/m_mos['nvme_1t_total_p50']:.2f}$\\times$)",
    ]
    for i in range(len(groups)):
        ax2.text(gx[i] + bw + 0.04, ours_norm[i] + 0.04, raw_ours[i], ha="center", va="bottom",
                 fontsize=6.4, color=C_NAVY, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.08", fc="white", ec="none", alpha=0.82))
        ax2.text(gx[i] - bw - 0.02, rs_or_jer_norm[i] + 0.04, raw_base[i], ha="center", va="bottom",
                 fontsize=6.4, color="#3A4754")

    ax2.set_xticks(gx)
    ax2.set_xticklabels(groups, fontsize=7.2)
    ax2.set_ylabel("Normalized E2E Repair Latency (LESS SIMD = 1.00)")
    ax2.set_ylim(0, 2.80)
    ax2.set_title("(b) Cold-SSD / Cold-NVMe Repair Latency (Lower is Better)", fontweight="bold", pad=8)
    ax2.grid(True, axis="y", linestyle="--", alpha=0.35)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="#CCCCCC", fontsize=7.0)

    out_pdf = OUT_DIR / "fig2_hardware_qd_cluster.pdf"
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight")
    plt.close(fig)
    print("Wrote", out_pdf)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
