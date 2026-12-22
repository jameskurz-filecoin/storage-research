#!/usr/bin/env python3
"""
Generate 2 publication-grade vector PDF figures for Paper 2S (Systems Companion)
directly from the verified JSON receipts.
- pdf.fonttype = 42 (TrueType, 0 Type 3 fonts)
- STIX math fontset
- Clean, colorblind-safe Okabe-Ito palette
"""
import json
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches

OUT_DIR = Path(__file__).resolve().parent
m4 = json.loads((OUT_DIR / "m4pro_neon_receipt.json").read_text())
z5 = json.loads((OUT_DIR / "zen5_gfni_receipt.json").read_text())

plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "serif",
    "font.serif": ["STIXGeneral", "DejaVu Serif", "Times New Roman"],
    "mathtext.fontset": "stix",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.0,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
})

# Colorblind-safe palette
C_BASE   = "#6C7A89"  # slate gray (full-symbol baseline)
C_TRACE  = "#0072B2"  # strong blue (libtrace_repair)
C_P1     = "#009E73"  # teal green (Phase-1 / M4 Pro)
C_LB     = "#D55E00"  # vermilion (lower bound / Zen 5)
C_ACCENT = "#E69F00"  # amber (HDD / highlight)
C_PURPLE = "#CC79A7"  # muted magenta

# ============================================================================
# FIGURE 1: Cross-AZ WAN Egress Reduction & SIMD Throughput Roofline
# ============================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 3.85), gridspec_kw={"width_ratios": [1.05, 1.15]})

# --- Panel (a): Cross-AZ / WAN Egress (bits per GF(256) byte) ---
cats = [
    "ISA-L Cauchy\nRS(20,16)",
    "3-Site MR-LRC\n$T_{3\\times 12}(0,1,2)$",
    "Norm-One 4-Cycle\n$T_{3\\times 17}(1,1,2)$",
    "Norm-One Phase-1\n$T_{3\\times 17}(1,1,2)$",
]
full_sym = [128.0, 168.0, 120.0, 120.0]
trace_bw = [85.0,  110.0,  68.0,  60.0]
lb_bw    = [56.0,   84.0,  68.0,  60.0]  # exact F_2-linear LBs (Norm-One 60/68 exact in Paper 2T)
savings  = ["-33.6%", "-34.5%\n(-42.7% vs 192b)", "-43.3%", "-50.0%"]

x = np.arange(len(cats))
w = 0.28

b1 = ax1.bar(x - w/2, full_sym, w, color=C_BASE, edgecolor="black", linewidth=0.6,
             label="Full-symbol exact min (WAN)")
b2 = ax1.bar(x + w/2, trace_bw, w, color=C_TRACE, edgecolor="black", linewidth=0.6,
             label="libtrace_repair (0% format change)")

# Plot 192b naive marker for MR-LRC
ax1.plot([1 - w, 1], [192, 192], color="#333333", linestyle=":", linewidth=1.3)
ax1.text(1 - w/2, 194.5, "192b\n(all 24)", ha="center", va="bottom", fontsize=7.0, color="#333333")

# Plot F_2-linear lower-bound markers
for i, lb in enumerate(lb_bw):
    ax1.hlines(lb, x[i] - 0.02, x[i] + w + 0.02, colors=C_LB, linewidth=2.0, zorder=5)
ax1.plot([], [], color=C_LB, linewidth=2.0, label=r"$\mathbb{F}_2$-linear LB (exact for Norm-One)")

# Value annotations
for i in range(len(cats)):
    ax1.text(x[i] - w/2, full_sym[i] + 2.5, f"{full_sym[i]:.0f}b", ha="center", va="bottom", fontsize=7.8, color="#333333")
    y_t = trace_bw[i] + 2.5
    ax1.text(x[i] + w/2, y_t, f"{trace_bw[i]:.0f}b", ha="center", va="bottom", fontsize=8.0, fontweight="bold", color=C_TRACE)
    # Savings badge inside bar
    ax1.text(x[i] + w/2, trace_bw[i] * 0.50, savings[i].split("\n")[0],
             ha="center", va="center", fontsize=7.6, fontweight="bold", color="white")

ax1.text(1 + w/2 + 0.02, 125.0, "(-42.7%\nvs 192b)", ha="center", va="bottom", fontsize=6.5, color="#333333",
         linespacing=0.95)

ax1.set_xticks(x)
ax1.set_xticklabels(cats, fontsize=8.2)
ax1.set_ylabel("Cross-AZ / WAN Repair Egress (bits / byte)")
ax1.set_ylim(0, 220)
ax1.set_title("(a) Direct-Helper WAN Egress Reduction", fontweight="bold", pad=8)
ax1.legend(loc="upper right", frameon=True, framealpha=0.92, edgecolor="#CCCCCC")

# --- Panel (b): Measured SIMD Throughput (Full-Symbol vs Trace, M4 Pro NEON & Zen 5 GFNI) ---
workloads = [
    "RS(20,16)\n(1 shard)",
    "MR-LRC\n(1 shard)",
    "Norm-One P1\n(1 shard)",
    "Norm-One 4C\n(4 shards)",
]
m4_fs  = [m4["rs2016_node0"]["fullsym_mt"]["mean_gbps"], m4["mrlrc_site0"]["fullsym_mt"]["mean_gbps"],
          m4["normone_orbit_a"]["fullsym_p1_mt"]["mean_gbps"], m4["normone_orbit_a"]["fullsym_4c_mt"]["mean_gbps"]]
m4_fs_s = [m4["rs2016_node0"]["fullsym_mt"]["std_gbps"], m4["mrlrc_site0"]["fullsym_mt"]["std_gbps"],
           m4["normone_orbit_a"]["fullsym_p1_mt"]["std_gbps"], m4["normone_orbit_a"]["fullsym_4c_mt"]["std_gbps"]]

m4_tr  = [m4["rs2016_node0"]["trace_mt"]["mean_gbps"], m4["mrlrc_site0"]["trace_mt"]["mean_gbps"],
          m4["normone_orbit_a"]["trace_p1_mt"]["mean_gbps"], m4["normone_orbit_a"]["trace_4c_mt"]["mean_gbps"]]
m4_tr_s = [m4["rs2016_node0"]["trace_mt"]["std_gbps"], m4["mrlrc_site0"]["trace_mt"]["std_gbps"],
           m4["normone_orbit_a"]["trace_p1_mt"]["std_gbps"], m4["normone_orbit_a"]["trace_4c_mt"]["std_gbps"]]

z5_fs  = [z5["rs2016_node0"]["fullsym_mt"]["mean_gbps"], z5["mrlrc_site0"]["fullsym_mt"]["mean_gbps"],
          z5["normone_orbit_a"]["fullsym_p1_mt"]["mean_gbps"], z5["normone_orbit_a"]["fullsym_4c_mt"]["mean_gbps"]]
z5_fs_s = [z5["rs2016_node0"]["fullsym_mt"]["std_gbps"], z5["mrlrc_site0"]["fullsym_mt"]["std_gbps"],
           z5["normone_orbit_a"]["fullsym_p1_mt"]["std_gbps"], z5["normone_orbit_a"]["fullsym_4c_mt"]["std_gbps"]]

z5_tr  = [z5["rs2016_node0"]["trace_mt"]["mean_gbps"], z5["mrlrc_site0"]["trace_mt"]["mean_gbps"],
          z5["normone_orbit_a"]["trace_p1_mt"]["mean_gbps"], z5["normone_orbit_a"]["trace_4c_mt"]["mean_gbps"]]
z5_tr_s = [z5["rs2016_node0"]["trace_mt"]["std_gbps"], z5["mrlrc_site0"]["trace_mt"]["std_gbps"],
           z5["normone_orbit_a"]["trace_p1_mt"]["std_gbps"], z5["normone_orbit_a"]["trace_4c_mt"]["std_gbps"]]

x2 = np.arange(len(workloads))
w2 = 0.19
kw_err = dict(elinewidth=0.9, capsize=2.2, ecolor="#222222")

ax2.bar(x2 - 1.5*w2, z5_fs, w2, yerr=z5_fs_s, error_kw=kw_err, color="#F4A582", edgecolor="black", linewidth=0.5,
        label="Zen 5 GFNI (8T) Full-Sym")
ax2.bar(x2 - 0.5*w2, z5_tr, w2, yerr=z5_tr_s, error_kw=kw_err, color=C_LB, edgecolor="black", linewidth=0.5,
        label="Zen 5 GFNI (8T) Trace")
ax2.bar(x2 + 0.5*w2, m4_fs, w2, yerr=m4_fs_s, error_kw=kw_err, color="#92C5DE", edgecolor="black", linewidth=0.5,
        label="M4 Pro NEON (10T) Full-Sym")
ax2.bar(x2 + 1.5*w2, m4_tr, w2, yerr=m4_tr_s, error_kw=kw_err, color=C_TRACE, edgecolor="black", linewidth=0.5,
        label="M4 Pro NEON (10T) Trace")

# Horizontal NIC reference lines with clean non-overlapping pill labels
ax2.axhline(1.25, color="#555555", linestyle=":", linewidth=1.1, zorder=2)
ax2.text(3.52, 1.25, "10 GbE", ha="left", va="center", fontsize=7.2, color="#444444",
         bbox=dict(facecolor="white", alpha=0.9, edgecolor="none", pad=0.8))
ax2.axhline(3.125, color="#555555", linestyle="-.", linewidth=1.0, zorder=2)
ax2.text(3.52, 3.125, "25 GbE", ha="left", va="center", fontsize=7.2, color="#444444",
         bbox=dict(facecolor="white", alpha=0.9, edgecolor="none", pad=0.8))

# Annotate Zen 5 speedups cleanly (nudged slightly left to stay well clear of adjacent M4 Pro bars)
z5_gains = ["+53%", "+28%", "+30%", "+2%"]
z5_xoff  = [-0.78*w2, -0.58*w2, -0.58*w2, -0.68*w2]
for i, g in enumerate(z5_gains):
    ax2.text(x2[i] + z5_xoff[i], z5_tr[i] + z5_tr_s[i] + 0.28, g, ha="center", va="bottom",
             fontsize=7.1, fontweight="bold", color=C_LB)

ax2.set_xticks(x2)
ax2.set_xticklabels(workloads, fontsize=8.2)
ax2.set_ylabel("Coordinator Decode Throughput (GB/s)")
ax2.set_xlim(-0.52, 3.92)
ax2.set_ylim(0, 14.5)
ax2.set_title("(b) SIMD Decode Throughput (30 Trials, Mean $\\pm$ SD)", fontweight="bold", pad=8)
ax2.legend(loc="upper left", ncol=2, frameon=True, framealpha=0.92, edgecolor="#CCCCCC", fontsize=7.3)

fig.tight_layout(w_pad=2.0)
fig.savefig(OUT_DIR / "fig1_egress_and_roofline.pdf", bbox_inches="tight")
fig.savefig(OUT_DIR / "fig1_egress_and_roofline.png", dpi=200, bbox_inches="tight")
plt.close(fig)

# ============================================================================
# FIGURE 2: Bandwidth-I/O-Seek Trilemma Frontier & Real Disk Seek Reality Check
# ============================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 3.85), gridspec_kw={"width_ratios": [1.0, 1.18]})

# --- Panel (a): Exact [6,4] Trilemma Pareto Frontier (alpha=8, beta=4) ---
# Shaded impossible region under exact MSR bandwidth (beta = alpha/2 = 4)
# For s_max = 1 on [6,4], Theorem 2 gives L_max / beta >= 4/3 (L_max >= ceil(16/3) = 6 = 1.5*beta at alpha=8).
# For any s_max >= 1, L_max / beta >= 1.0 (cannot read less than transmitted beta).
ax1.fill_between([0.7, 2.6], [0.7, 0.7], [1.0, 1.0], color="#EEEEEE", hatch="///", edgecolor="#BBBBBB", linewidth=0.5)
ax1.fill_between([0.7, 1.98], [1.0, 1.0], [1.5, 1.5], color="#FADBD8", alpha=0.55, edgecolor="none")
ax1.text(1.30, 1.15, "Impossible at $\\alpha=8$\n(Prop. 1 & Thm. 2:\n$L_j \\geq \\lceil 16/3\\rceil = 6 = 1.5\\beta$)",
         ha="center", va="center", fontsize=7.4, color="#922B21", fontweight="bold")

# Pareto frontier line connecting exact [6,4] optimal points
ax1.plot([1.0, 2.0], [1.5, 1.0], color=C_TRACE, linestyle="--", linewidth=1.6, zorder=3,
         label="[6,4] Exact MSR Pareto frontier ($\\alpha=8$)")

# Points on [6,4] frontier
ax1.scatter([1.0], [1.5], s=85, color=C_TRACE, edgecolor="black", zorder=5)
ax1.annotate("Tailored Clay [6,4]\n(1 seek, $L=1.5\\beta=6$,\n8 total runs; Thm. 2 opt.)",
             xy=(1.0, 1.5), xytext=(1.22, 1.78), fontsize=7.5,
             arrowprops=dict(arrowstyle="->", color="#333333", lw=0.8))

ax1.scatter([2.0], [1.0], s=85, color=C_P1, edgecolor="black", zorder=5)
ax1.annotate("Helper-Reflected Gray [6,4]\n(2 seeks, $L=1.0\\beta=4$,\n7 total runs; Prop. 1 opt.)",
             xy=(2.0, 1.0), xytext=(1.66, 1.46), fontsize=7.5,
             arrowprops=dict(arrowstyle="->", color="#333333", lw=0.8))

# Dominated full-read reference point
ax1.scatter([1.0], [2.0], s=55, marker="s", color=C_BASE, edgecolor="black", zorder=4)
ax1.text(1.06, 2.02, "Full-shard 1-seek\n($L=\\alpha=2\\beta$; dominated)", fontsize=7.2, color="#555555", va="center")

# Impossible corner (1 seek, 1.0 beta)
ax1.scatter([1.0], [1.0], s=95, marker="X", color="#C0392B", edgecolor="black", zorder=6)
ax1.text(1.06, 0.89, "Impossible for $k\\geq 3, r\\geq 2$\n(Achieved only for $k=2$: XOR [4,2])",
         fontsize=7.2, color="#922B21", va="top")

ax1.set_xlim(0.75, 2.55)
ax1.set_ylim(0.72, 2.22)
ax1.set_xticks([1, 2])
ax1.set_xticklabels(["1 run (contiguous)", "2 runs (scattered)"])
ax1.set_xlabel("Worst-Case Runs per Helper Repair ($s_{\\max}$)")
ax1.set_ylabel("Worst-Case Per-Helper Read ($L_j / \\beta$)")
ax1.set_title("(a) Exact [6,4] Bandwidth–I/O–Seek Frontier", fontweight="bold", pad=8)

# --- Panel (b): Direct Linux io_uring + O_DIRECT NVMe (QD=1, 4, 32; 30 trials) vs Analytical HDD ---
nvme_qd = json.loads((OUT_DIR / "zen5_nvme_qd_receipt.json").read_text())["results"]
def get_nvme(runs_val, qd_val, pat_sub=""):
    for r in nvme_qd:
        if r["runs"] == runs_val and r["qd"] == qd_val and pat_sub in r["pattern"]:
            return r["mean_ms"], r["std_ms"]
    raise ValueError(f"missing {runs_val} {qd_val} {pat_sub}")

runs_scatter = np.array([4, 17, 64, 256])
nvme_qd1 = np.array([get_nvme(int(s), 1)[0] for s in runs_scatter])
nvme_qd4 = np.array([get_nvme(int(s), 4)[0] for s in runs_scatter])
nvme_qd32 = np.array([get_nvme(int(s), 32)[0] for s in runs_scatter])
nvme_full_qd1, _ = get_nvme(1, 1, "64 MiB")   # 6.79 ms

# Analytical enterprise archival HDD model: 7.0 ms average seek+rotational latency, 250 MB/s sequential
hdd_seek_ms = 7.0
hdd_seq_mbps = 250.0
hdd_scatter_ms = runs_scatter * hdd_seek_ms + (16.0 * 1048576.0 / (hdd_seq_mbps * 1e6)) * 1000.0
hdd_full_ms    = 1.0 * hdd_seek_ms + (64.0 * 1048576.0 / (hdd_seq_mbps * 1e6)) * 1000.0   # 275.4 ms

ax2.plot(runs_scatter, hdd_scatter_ms, "-^", color=C_LB, linewidth=1.8, markersize=5.4,
         label="Archival HDD model (7 ms seek): 16 MiB")
ax2.axhline(hdd_full_ms, color=C_LB, linestyle="--", linewidth=1.2,
            label=f"Archival HDD model: 64 MiB 1-seek ({hdd_full_ms:.0f} ms)")

ax2.plot(runs_scatter, nvme_qd1, "-o", color=C_TRACE, linewidth=1.8, markersize=5.4,
         label="NVMe io_uring O_DIRECT QD=1: 16 MiB")
ax2.plot(runs_scatter, nvme_qd4, "-s", color=C_PURPLE, linewidth=1.5, markersize=4.6,
         label="NVMe io_uring O_DIRECT QD=4: 16 MiB")
ax2.plot(runs_scatter, nvme_qd32, "-D", color=C_P1, linewidth=1.5, markersize=4.4,
         label="NVMe io_uring O_DIRECT QD=32: 16 MiB")
ax2.axhline(nvme_full_qd1, color=C_TRACE, linestyle="--", linewidth=1.2,
            label=f"NVMe O_DIRECT: 64 MiB 1-seek ({nvme_full_qd1:.1f} ms)")

# Highlight our exact 17-run Balanced Clay [4]^4 optimum vertically
ax2.axvline(17, color=C_ACCENT, linestyle=":", linewidth=1.3, zorder=1)

# Clean annotations (zero overlap)
ax2.annotate("HDD: Bal. Clay 17 runs (186 ms)\n2.77$\\times$ faster than Lex. 64 (515 ms)",
             xy=(17, hdd_scatter_ms[1]), xytext=(26, 2000), fontsize=6.8, fontweight="bold", color=C_LB,
             arrowprops=dict(arrowstyle="->", color=C_LB, lw=0.85))

ax2.annotate("NVMe QD=1: Bal. 17 (3.6 ms) = 2.0$\\times$\nfaster than Lex. 64 (7.1 ms > 6.8 ms scan)",
             xy=(17, nvme_qd1[1]), xytext=(21, 24), fontsize=6.7, fontweight="bold", color=C_TRACE,
             bbox=dict(facecolor="white", alpha=0.88, edgecolor="none", pad=1.0),
             arrowprops=dict(arrowstyle="->", color=C_TRACE, lw=0.85))

ax2.annotate("NVMe QD=32 hides scatter\n(1.25\u20131.80 ms < 6.8 ms)",
             xy=(64, nvme_qd32[2]), xytext=(24, 0.50), fontsize=6.8, fontweight="bold", color=C_P1,
             arrowprops=dict(arrowstyle="->", color=C_P1, lw=0.85))

ax2.set_xscale("log", base=2)
ax2.set_yscale("log")
ax2.set_xticks([4, 17, 64, 256])
ax2.set_xticklabels(["4\n(Thm. 1 min)", "17\n(Bal. Clay)", "64\n(Lex. Clay)", "256\n(Unopt.)"])
ax2.set_xlabel("Disjoint Disk Runs per 64 MiB Helper Shard ($s_{i,j}$)")
ax2.set_ylabel("Per-Helper Disk Read Time (ms, log scale)")
ax2.set_ylim(0.38, 13000)
ax2.set_title("(b) Multi-QD NVMe (io_uring) & HDD Seek Crossover", fontweight="bold", pad=8)
ax2.legend(loc="upper left", ncol=1, frameon=True, framealpha=0.94, edgecolor="#CCCCCC", fontsize=6.2)

fig.tight_layout(w_pad=2.0)
fig.savefig(OUT_DIR / "fig2_trilemma_frontier.pdf", bbox_inches="tight")
fig.savefig(OUT_DIR / "fig2_trilemma_frontier.png", dpi=200, bbox_inches="tight")
plt.close(fig)

print("Generated fig1_egress_and_roofline.pdf and fig2_trilemma_frontier.pdf")
