#!/usr/bin/env python3
"""
Generate 3 publication-grade STIXGeneral vector PDF figures for
"The Ouroboros Bifurcation" (SIGMETRICS / SOSP).
Zero Type 3 fonts (pdf.fonttype = 42).
"""

import json
import math
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
RESULTS_PATH = os.path.join(OUT_DIR, "ouroboros_results.json")

# Publication-grade STIXGeneral rcParams
plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["STIXGeneral", "DejaVu Serif"],
    "mathtext.fontset": "stix",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.size": 9.5,
    "axes.titlesize": 10.0,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.0,
    "axes.linewidth": 0.8,
    "xtick.major.width": 0.7,
    "ytick.major.width": 0.7,
    "lines.linewidth": 1.6,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
    "grid.linewidth": 0.5,
})

# Colorblind-safe Okabe-Ito / publication palette
C_BLUE = "#0072B2"
C_RED = "#D55E00"
C_GREEN = "#009E73"
C_PURPLE = "#CC79A7"
C_ORANGE = "#E69F00"
C_CYAN = "#56B4E9"
C_DARK = "#222222"
C_GRAY = "#666666"


def load_results():
    with open(RESULTS_PATH, "r") as f:
        return json.load(f)


def make_fig1(data):
    """
    Fig 1: (a) Exact Fold-Bifurcation S-Curve Lambda(M) = 1/Phi(M) overlaid with
           discrete-event stochastic equilibria;
           (b) Throughput Hysteresis Loop (warm vs. collapsed ramp) vs. Concurrency-Cap Plateau.
    """
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.65), dpi=300)
    plt.subplots_adjust(wspace=0.28, left=0.07, right=0.98, top=0.89, bottom=0.15)

    zlru = data["zipf_workload_theory"]["lru_scurve"]
    M_grid = np.array(zlru["grid_M"])
    Lam_grid = np.array(zlru["grid_Lam"])
    M_star = zlru["M_star"]
    lam_fold = zlru["lam_fold"]
    lam_low = zlru["lam_low"]

    # Split S-curve into unstable (M < M*) and stable (M >= M*)
    mask_u = M_grid <= M_star
    mask_s = M_grid >= M_star

    # Panel (a): M vs Lambda (classic bifurcation diagram: arrival rate on x-axis, cache M on y-axis!)
    # Shaded bistable window
    ax1.axvspan(lam_low, lam_fold, color="#FDEBD0", alpha=0.55, zorder=0, label="Bistable window")

    # Collapsed stable branch M = 0 for lam >= lam_low
    ax1.plot([lam_low, 9.4], [0.0, 0.0], color=C_RED, lw=2.3, zorder=3, label="Collapsed branch ($M=0$, stable)")
    # Unstable separatrix M_mid(lam)
    ax1.plot(Lam_grid[mask_u], M_grid[mask_u], color=C_DARK, ls="--", lw=1.6, zorder=3, label="Unstable separatrix $M_{\\mathrm{mid}}(\\lambda)$")
    # Stable upper branch M_high(lam)
    ax1.plot(Lam_grid[mask_s], M_grid[mask_s], color=C_BLUE, lw=2.2, zorder=3, label="Warm branch $M_{\\mathrm{high}}(\\lambda)$ (stable)")
    # Fold point marker
    ax1.scatter([lam_fold], [M_star], color=C_DARK, s=48, zorder=6, marker="D")
    ax1.annotate(f"Fold $(M^*,\\lambda_{{\\mathrm{{fold}}}})$\n({M_star:.0f} GB, {lam_fold:.2f})",
                 xy=(lam_fold, M_star), xytext=(lam_fold + 0.32, M_star - 32),
                 fontsize=7.8, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=C_DARK, lw=0.9))

    # Overlay DES k=4 equilibria (warm-start and collapsed-start)
    hk4 = data["des_hysteresis_k4"]
    lams = np.array(hk4["lams"])
    M_warm = np.array([r["ss_M_gb"] for r in hk4["lru_warm"]])
    M_cold = np.array([r["ss_M_gb"] for r in hk4["lru_cold"]])
    ax1.scatter(lams, M_warm, color=C_BLUE, edgecolor="white", linewidth=0.5, s=36, zorder=5,
                marker="o", label="DES warm-start ($k=4$)")
    ax1.scatter(lams, M_cold, color=C_RED, edgecolor="white", linewidth=0.5, s=34, zorder=5,
                marker="s", label="DES collapsed-start ($k=4$)")

    ax1.axvline(lam_low, color=C_GRAY, ls=":", lw=1.0)
    ax1.text(lam_low + 0.06, 255, f"$\\lambda_{{\\mathrm{{low}}}}={lam_low:.2f}$", fontsize=7.8, color=C_GRAY)
    ax1.set_xlim(3.9, 9.4)
    ax1.set_ylim(-14, 275)
    ax1.set_xlabel("Offered arrival rate $\\lambda$ (req/s per GPU)")
    ax1.set_ylabel("Resident HBM prefix cache $M$ (GB/GPU)")
    ax1.set_title("(a) Fold-Bifurcation S-Curve & DES Equilibria")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.1, handlelength=1.8)

    # Panel (b): Goodput Hysteresis Loop vs Concurrency-Cap Plateau
    gp_warm = np.array([r["ss_goodput_per_gpu"] for r in hk4["lru_warm"]])
    gp_cold = np.array([r["ss_goodput_per_gpu"] for r in hk4["lru_cold"]])
    gp_cap = np.array([r["ss_goodput_per_gpu"] for r in hk4["lru_cap"]])

    ax2.axvspan(lam_low, lam_fold, color="#FDEBD0", alpha=0.55, zorder=0)
    # Theoretical reference lines
    lam_ref = np.linspace(4.0, 9.4, 200)
    ax2.plot(lam_ref, np.minimum(lam_ref, lam_fold), color=C_GREEN, ls=":", lw=1.3, alpha=0.85,
             label="Theory cap plateau $\\min(\\lambda,\\lambda_{\\mathrm{fold}})$")
    ax2.hlines(lam_low, lam_low, 9.4, colors=C_RED, linestyles=":", lw=1.2, alpha=0.8)

    # DES curves
    ax2.plot(lams, gp_warm, "-o", color=C_BLUE, ms=4.5, lw=1.8, label="Uncontrolled LRU (warm ramp-up)")
    ax2.plot(lams, gp_cold, "--s", color=C_RED, ms=4.3, lw=1.7, label="Uncontrolled LRU (collapsed ramp-down)")
    ax2.plot(lams, gp_cap, "-^", color=C_GREEN, ms=5.0, lw=2.0, label=f"Concurrency cap $N^*={zlru['N_star']}$ (from collapsed)")

    # Hysteresis arrows
    ax2.annotate("", xy=(7.95, 5.25), xytext=(7.65, 7.25),
                 arrowprops=dict(arrowstyle="->", color=C_BLUE, lw=1.5))
    ax2.text(8.02, 6.25, "Fold drop\n($-33\\%$)", fontsize=7.6, color=C_BLUE, fontweight="bold")
    ax2.annotate("", xy=(4.75, 4.78), xytext=(5.15, 5.10),
                 arrowprops=dict(arrowstyle="->", color=C_RED, lw=1.3))

    ax2.set_xlim(3.9, 9.4)
    ax2.set_ylim(3.6, 8.6)
    ax2.set_xlabel("Offered arrival rate $\\lambda$ (req/s per GPU)")
    ax2.set_ylabel("Steady-state goodput (req/s per GPU)")
    ax2.set_title("(b) Hysteresis Collapse vs. Concurrency-Cap Plateau")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.1)

    out_pdf = os.path.join(OUT_DIR, "fig1_fold_bifurcation_scurve.pdf")
    fig.savefig(out_pdf)
    plt.close(fig)
    print(f"Saved {out_pdf}")


def make_fig2(data):
    """
    Fig 2: (a) Post-stall recovery trajectories across 6 controllers (60s Tier-2/HBM stall);
           (b) The Eviction Paradox phase diagram (LRU vs LFU-Oracle vs Belady).
    """
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.75), dpi=300)
    plt.subplots_adjust(wspace=0.28, left=0.07, right=0.98, top=0.89, bottom=0.15)

    # Panel (a): Resident cache M(t) after 60s stall at t in [100, 160]
    w = data["des_wipe_trajectories"]
    ax1.axvspan(100, 160, color="#FADBD8", alpha=0.65, zorder=0, label="60 s cache stall / flush")

    series = [
        ("cap", f"Concurrency cap $N^*={w['N_cap']}$ (0.0% shed)", C_GREEN, "-", 2.1),
        ("shed_opt", "Shed 35% $> f^*$ (3.5% total shed)", C_CYAN, "-.", 1.8),
        ("lfu_uncontrolled", "LFU-Oracle uncontrolled (Thm. 5)", C_PURPLE, "--", 1.7),
        ("shed_naive", "Naive shed 10% $< f^*$ (trapped)", C_ORANGE, ":", 1.8),
        ("uncontrolled", "Uncontrolled LRU (trapped)", C_BLUE, "-", 1.5),
        ("write_block", "Prefix-write block (Thm. 3a)", C_RED, "--", 1.5),
    ]
    for key, lbl, col, ls, lw in series:
        ts = w[key]["timeseries"]
        t_arr = [pt["t"] for pt in ts]
        m_arr = [pt["M_gb"] for pt in ts]
        ax1.plot(t_arr, m_arr, color=col, ls=ls, lw=lw, label=lbl)

    ax1.axhline(48.0, color=C_GRAY, ls=":", lw=0.9, alpha=0.8)
    ax1.text(285, 53.5, "Separatrix $M_{\\mathrm{mid}}$", fontsize=7.5, color=C_GRAY)

    ax1.set_xlim(0, 420)
    ax1.set_ylim(-12, 298)
    ax1.set_xlabel("Simulation time $t$ (s)")
    ax1.set_ylabel("Resident HBM prefix cache $M(t)$ (GB/GPU)")
    ax1.set_title(f"(a) Recovery After 60 s Stall ($\\lambda={w['lam_wipe']:.1f}$, $f^*={100*w['f_star']:.1f}\\%$)")
    ax1.legend(loc="upper center", frameon=True, framealpha=0.95, fontsize=6.4, ncol=2, columnspacing=0.9, handlelength=1.6)

    # Panel (b): Eviction Paradox (LRU vs LFU-Oracle vs Belady S-curves & DES hysteresis)
    zt = data["zipf_workload_theory"]
    zlru = zt["lru_scurve"]
    zlfu = zt["lfu_scurve"]
    zbel = zt["belady_scurve"]
    lam_low = zlru["lam_low"]

    # Shade LRU bistable window & LFU extra widened window
    ax2.axvspan(lam_low, zlru["lam_fold"], color="#D6EAF8", alpha=0.55, zorder=0, label="LRU bistable window")
    ax2.axvspan(zlru["lam_fold"], zlfu["lam_fold"], color="#E8DAEF", alpha=0.60, zorder=0, label="Widened LFU trap zone")

    def plot_scurve(sc, col, ls, lbl):
        Mg = np.array(sc["grid_M"])
        Lg = np.array(sc["grid_Lam"])
        ms = sc["M_star"]
        ax2.plot(Lg[Mg >= ms], Mg[Mg >= ms], color=col, ls=ls, lw=2.0, label=lbl)
        ax2.plot(Lg[Mg <= ms], Mg[Mg <= ms], color=col, ls=":", lw=1.2, alpha=0.8)
        ax2.scatter([sc["lam_fold"]], [ms], color=col, s=36, marker="D", zorder=6)

    plot_scurve(zlru, C_BLUE, "-", f"LRU ($\\lambda_{{\\mathrm{{fold}}}}={zlru['lam_fold']:.2f}$)")
    plot_scurve(zlfu, C_PURPLE, "-", f"LFU-Oracle ($\\lambda_{{\\mathrm{{fold}}}}={zlfu['lam_fold']:.2f}$)")
    plot_scurve(zbel, C_DARK, "--", f"Belady/MIN ($\\lambda_{{\\mathrm{{fold}}}}={zbel['lam_fold']:.2f}$)")

    # Overlay DES points for LFU warm & collapsed
    hk4 = data["des_hysteresis_k4"]
    lams = np.array(hk4["lams"])
    M_lfu_w = np.array([r["ss_M_gb"] for r in hk4["lfu_warm"]])
    M_lfu_c = np.array([r["ss_M_gb"] for r in hk4["lfu_cold"]])
    ax2.scatter(lams, M_lfu_w, color=C_PURPLE, edgecolor="white", lw=0.4, s=28, zorder=5, marker="o", label="DES LFU warm ($k=4$)")
    ax2.scatter(lams, M_lfu_c, color=C_RED, lw=1.1, s=26, zorder=5, marker="x", label="DES LFU collapsed ($k=4$)")

    # Invariant lam_low marker
    ax2.axvline(lam_low, color=C_RED, ls="--", lw=1.2)
    ax2.annotate(f"Invariant $\\lambda_{{\\mathrm{{low}}}}={lam_low:.2f}$\n(all policies collapse!)",
                 xy=(lam_low, 18), xytext=(lam_low + 0.25, 25),
                 fontsize=7.3, color=C_RED, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=C_RED, lw=0.9))

    ax2.set_xlim(4.0, 9.8)
    ax2.set_ylim(-14, 305)
    ax2.set_xlabel("Offered arrival rate $\\lambda$ (req/s per GPU)")
    ax2.set_ylabel("Resident HBM prefix cache $M$ (GB/GPU)")
    ax2.set_title("(b) Eviction Paradox: Higher Fold, Wider Trap")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=6.4)

    out_pdf = os.path.join(OUT_DIR, "fig2_control_and_eviction_paradox.pdf")
    fig.savefig(out_pdf)
    plt.close(fig)
    print(f"Saved {out_pdf}")


def make_fig3(data):
    """
    Fig 3: (a) Real 5-Trace Mooncake & Qwen-Bailian Amdahl Eviction Bounds (262,309 reqs);
           (b) Stochastic Metastability: Birth-Death log10(MTTC) vs DES Monte Carlo MLE.
    """
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.65), dpi=300)
    plt.subplots_adjust(wspace=0.29, left=0.07, right=0.98, top=0.89, bottom=0.18)

    # Panel (a): 5-trace Amdahl law validation
    trs = data["real_traces_5x"]["traces"]
    short_names = ["Mooncake\nConv.", "Mooncake\nToolAgent", "Bailian\nTo-C", "Bailian\nTo-B", "Bailian\nThinking"]
    x = np.arange(len(trs))
    gains = [t["eviction_paradox"]["gain"] for t in trs]
    lo_b = [t["eviction_paradox"]["amdahl_lo"] for t in trs]
    hi_b = [t["eviction_paradox"]["amdahl_hi"] for t in trs]
    naive = [t["eviction_paradox"]["naive_1_over_r_O"] for t in trs]

    w_bar = 0.34
    ax1.bar(x - w_bar / 2, gains, width=w_bar, color=C_BLUE, edgecolor=C_DARK, lw=0.6,
            label="Actual $\\lambda_{\\mathrm{fold}}^{\\mathrm{Bel}}/\\lambda_{\\mathrm{fold}}^{\\mathrm{LRU}}$")
    ax1.bar(x + w_bar / 2, naive, width=w_bar, color="#E69F00", alpha=0.8, edgecolor=C_DARK, lw=0.6,
            label="Naive miss-ratio $1/r(M^*_O)$")

    # Overlay Theorem 4 Amdahl bracket [lo, hi] as bold red errorbar on the actual gain bar!
    yerr_lo = [max(0.0, g - l) for g, l in zip(gains, lo_b)]
    yerr_hi = [max(0.0, h - g) for g, h in zip(gains, hi_b)]
    ax1.errorbar(x - w_bar / 2, gains, yerr=[yerr_lo, yerr_hi], fmt="none",
                 ecolor=C_RED, elinewidth=2.0, capsize=4.5, capthick=1.6, zorder=6,
                 label="Thm. 4 Amdahl bracket")

    ax1.axhline(1.0, color=C_GRAY, ls="--", lw=0.8)
    ax1.set_xticks(x)
    ax1.set_xticklabels(short_names, fontsize=8.0)
    ax1.set_ylim(0.95, 1.48)
    ax1.set_ylabel("Fold-throughput multiplier (Belady / LRU)")
    ax1.set_title("(a) Theorem 4 on 5 Real Traces (262,309 Reqs)")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.0)

    # Panel (b): Stochastic MTTC (Birth-Death k=1, k=4 vs DES Monte Carlo k=1)
    bd1 = data["analytical"]["birth_death_mttc"]["k1"]
    bd4 = data["analytical"]["birth_death_mttc"]["k4"]
    mc1 = data["des_mc_mttc_k1"]

    # Plot vs normalized distance to fold: (lam_fold - lam) so rational baseline & Zipf align cleanly!
    lf_base = data["analytical"]["baseline_ps"]["lam_fold"]
    lf_zipf = data["zipf_workload_theory"]["lru_scurve"]["lam_fold"]

    dlam_1 = [lf_base - r["lam_per_gpu"] for r in bd1]
    log_mttc_1 = [r["log10_mttc_s"] for r in bd1]
    dlam_4 = [lf_base - r["lam_per_gpu"] for r in bd4]
    log_mttc_4 = [r["log10_mttc_s"] for r in bd4]

    dlam_mc = [lf_zipf - r["lam"] for r in mc1 if r["mle_mttc_s"] is not None]
    log_mc = [math.log10(r["mle_mttc_s"]) for r in mc1 if r["mle_mttc_s"] is not None]

    ax2.plot(dlam_4, log_mttc_4, "-s", color=C_PURPLE, ms=4.5, lw=1.8, label="Birth-death theory ($k=4$ GPUs)")
    ax2.plot(dlam_1, log_mttc_1, "-o", color=C_BLUE, ms=4.5, lw=1.8, label="Birth-death theory ($k=1$ GPU)")
    ax2.scatter(dlam_mc, log_mc, color=C_RED, edgecolor="white", lw=0.6, s=52, marker="^", zorder=6,
                label="DES Monte Carlo MLE ($k=1$, 24 runs)")

    # Reference time horizons
    for y_val, txt in [(3.556, "1 hr"), (4.937, "1 day"), (7.499, "1 yr")]:
        ax2.axhline(y_val, color=C_GRAY, ls=":", lw=0.7, alpha=0.7)
        ax2.text(0.06, y_val + 0.18, txt, fontsize=7.0, color=C_GRAY)

    ax2.annotate("Cap $N^*$ ($k=1$): 0/48 collapses\n($\\mathrm{MTTC}=\\infty$)",
                 xy=(1.05, 5.5), xytext=(1.02, 5.7),
                 fontsize=7.4, color=C_GREEN, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.3", fc="#E8F8F5", ec=C_GREEN, lw=0.8))

    ax2.set_xlim(0.0, 2.0)
    ax2.set_ylim(1.4, 15.8)
    ax2.set_xlabel("Safety margin below fold $\\lambda_{\\mathrm{fold}} - \\lambda$ (req/s per GPU)")
    ax2.set_ylabel("$\\log_{10}(\\mathrm{MTTC})$ (seconds)")
    ax2.set_title("(b) Metastable Escape Time & Scale Margin")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.94, fontsize=7.0)

    out_pdf = os.path.join(OUT_DIR, "fig3_real_traces_and_metastability.pdf")
    fig.savefig(out_pdf)
    plt.close(fig)
    print(f"Saved {out_pdf}")


def main():
    data = load_results()
    make_fig1(data)
    make_fig2(data)
    make_fig3(data)


if __name__ == "__main__":
    main()
