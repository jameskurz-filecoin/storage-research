#!/usr/bin/env python3
"""
Generate publication-grade STIXGeneral vector PDF figures (pdf.fonttype = 42,
0 Type 3 fonts) from `skewed_domain_results.json`.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as Q
from pathlib import Path
from typing import List, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.gridspec as gridspec
import numpy as np

OUT_DIR = Path(__file__).resolve().parent
RES = json.loads((OUT_DIR / "skewed_domain_results.json").read_text())

plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "STIXGeneral",
    "mathtext.fontset": "stix",
    "font.size": 9.5,
    "axes.labelsize": 10.0,
    "axes.titlesize": 10.2,
    "xtick.labelsize": 8.8,
    "ytick.labelsize": 8.8,
    "legend.fontsize": 8.2,
    "axes.linewidth": 0.8,
    "grid.linewidth": 0.45,
    "grid.alpha": 0.35,
})

NAVY = "#1B365D"
VERMILION = "#C84B31"
TEAL = "#1B7A6E"
AMBER = "#D48A1F"
SLATE = "#4A5568"
BG_W = "#DCE7F5"
BG_N = "#FCE2DA"


def build_step_curve(intervals: list, key: str, x_min: float, x_max: float) -> Tuple[List[float], List[float]]:
    xs: List[float] = []
    ys: List[float] = []
    for iv in intervals:
        hi = iv["eps_upper_float"]
        lo = iv["eps_lower_float"]
        if hi <= 0:
            continue
        x_hi = min(x_max, np.log10(hi))
        x_lo = max(x_min, np.log10(lo)) if lo > 0 else x_min
        if x_hi <= x_lo:
            continue
        val = iv[key]
        xs.extend([x_hi, x_lo])
        ys.extend([val, val])
    return xs, ys


def make_fig1() -> None:
    sys.path.insert(0, str(OUT_DIR))
    from verify_nine_reversals_and_mixed import full_exact_sweep, DATA_DIR, PIB

    cl_fc = json.loads((DATA_DIR / "production_clusters.json").read_text())
    w_prod_39 = sorted([Q(int(c["raw_power_bytes"]), PIB) for c in cl_fc["clusters"]], reverse=True)
    sw_fil39 = full_exact_sweep(10, 14, 4, w_prod_39, Q(1, 1000))

    ivs_ext = RES["fig1_r4_p001_intervals"]
    phases_ext = RES["reversal_witnesses"]["r4_p001"]["phases"]
    ivs_fil = sw_fil39["intervals"]
    phases_fil = sw_fil39["phases"]

    x_left = -2.5
    x_right = -13.0

    fig = plt.figure(figsize=(7.6, 6.05))
    outer = gridspec.GridSpec(2, 1, height_ratios=[1.16, 0.94], hspace=0.27)
    gs_top = gridspec.GridSpecFromSubplotSpec(2, 1, subplot_spec=outer[0], height_ratios=[3.3, 0.44], hspace=0.06)
    gs_bot = gridspec.GridSpecFromSubplotSpec(2, 1, subplot_spec=outer[1], height_ratios=[2.6, 0.44], hspace=0.06)

    ax1 = fig.add_subplot(gs_top[0])
    ax_rib1 = fig.add_subplot(gs_top[1], sharex=ax1)
    ax2 = fig.add_subplot(gs_bot[0], sharex=ax1)
    ax_rib2 = fig.add_subplot(gs_bot[1], sharex=ax1)

    # --- Panel (a) ---
    for ph in phases_ext:
        hi = min(x_left, np.log10(ph["eps_upper_float"]))
        lo = max(x_right, np.log10(ph["eps_lower_float"])) if ph["eps_lower_float"] > 0 else x_right
        col = BG_W if ph["winner"] == "W" else BG_N
        ax1.axvspan(hi, lo, color=col, alpha=0.68, lw=0)
        mid = 0.5 * (hi + lo)
        rib_col = NAVY if ph["winner"] == "W" else VERMILION
        ax_rib1.axvspan(hi, lo, facecolor=rib_col, alpha=0.90, edgecolor="white", lw=0.7)
        span = abs(hi - lo)
        lbl = f"{ph['winner']}{ph['phase_index']}" if span >= 0.36 else f"{ph['phase_index']}"
        ax_rib1.text(mid, 0.5, lbl, color="white", ha="center", va="center",
                     fontsize=7.5 if span >= 0.36 else 6.8, fontweight="bold")

    last_lo = np.log10(phases_ext[-1]["eps_lower_float"])
    ax1.axvspan(last_lo, x_right, color="#E2E8F0", alpha=0.7, lw=0)
    ax_rib1.axvspan(last_lo, x_right, facecolor="#CBD5E1", alpha=0.9, edgecolor="white", lw=0.6)

    xN, yN = build_step_curve(ivs_ext, "U_N_float", x_right, x_left)
    xW, yW = build_step_curve(ivs_ext, "U_W_float", x_right, x_left)
    ax1.plot(xW, yW, color=NAVY, lw=2.0, label=r"Wide $(14,10)$: $U_W(\varepsilon)$", zorder=4)
    ax1.plot(xN, yN, color=VERMILION, lw=2.0, ls="--", dashes=(5, 2), label=r"Narrow $(10,6)$: $U_N(\varepsilon)$", zorder=5)

    for ph in phases_ext[:-1]:
        ax1.axvline(np.log10(ph["eps_lower_float"]), color=SLATE, lw=0.55, ls=":", alpha=0.65, zorder=2)

    ax1.text(-2.78, 191, r"$186.4$", fontsize=7.6, color=NAVY, ha="center")
    ax1.text(-4.10, 166, r"$161$", fontsize=7.8, color=NAVY, ha="center")
    ax1.text(-4.10, 142, r"$156.6$", fontsize=7.8, color=VERMILION, ha="center")
    ax1.text(-6.45, 146, r"$139$", fontsize=7.8, color=NAVY, ha="center")
    ax1.text(-6.25, 124, r"$138$", fontsize=7.8, color=VERMILION, ha="center")
    ax1.text(-8.90, 127, r"$120$", fontsize=7.8, color=NAVY, ha="center")
    ax1.text(-9.25, 105, r"$119.14$", fontsize=7.6, color=VERMILION, ha="center")
    ax1.text(-11.05, 115, r"$109.09$", fontsize=7.6, color=NAVY, ha="center")
    ax1.text(-12.15, 109, r"$102.86$", fontsize=7.6, color=VERMILION, ha="center")
    ax1.annotate("Wide dead\n" + r"($U_W = 0$)", xy=(-12.05, 2.5), xytext=(-10.85, 36), fontsize=7.5,
                 color=NAVY, ha="center",
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.75, connectionstyle="arc3,rad=0.15"))

    ax1.set_ylim(-6, 206)
    ax1.set_ylabel(r"Logical Capacity $U(\varepsilon)$")
    ax1.set_title(r"(a) Extremal 9-Reversal Witness: $w = (100, 22, 19, 10^{12})$, $p = 10^{-3}$ (10 Alternating Phases $\mathrm{W}\!\to\!\mathrm{N}\!\to\!\cdots\!\to\!\mathrm{N}$)",
                  loc="left", pad=6, fontweight="bold")
    ax1.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.94, edgecolor="#CBD5E1")
    ax1.grid(True, axis="y")
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.tick_params(axis="x", which="both", bottom=False, labelbottom=False)

    ax_rib1.set_ylim(0, 1)
    ax_rib1.set_yticks([])
    ax_rib1.set_ylabel("Win", rotation=0, labelpad=14, va="center", fontsize=8.0, color=SLATE)
    ax_rib1.tick_params(axis="x", which="both", bottom=False, labelbottom=False)
    for sp in ("top", "right", "left", "bottom"):
        ax_rib1.spines[sp].set_visible(False)

    # --- Panel (b) ---
    for ph in phases_fil:
        hi = min(x_left, np.log10(ph["eps_upper_float"]))
        lo = max(x_right, np.log10(ph["eps_lower_float"])) if ph["eps_lower_float"] > 0 else x_right
        col = BG_W if ph["winner"] == "W" else BG_N
        ax2.axvspan(hi, lo, color=col, alpha=0.68, lw=0)
        mid = 0.5 * (hi + lo)
        rib_col = NAVY if ph["winner"] == "W" else VERMILION
        ax_rib2.axvspan(hi, lo, facecolor=rib_col, alpha=0.90, edgecolor="white", lw=0.7)
        span = abs(hi - lo)
        lbl = f"{ph['winner']}{ph['phase_index']}" if span >= 0.45 else f"{ph['phase_index']}"
        ax_rib2.text(mid, 0.5, lbl, color="white", ha="center", va="center",
                     fontsize=7.6 if span >= 0.45 else 6.8, fontweight="bold")

    last_lo_f = np.log10(phases_fil[-1]["eps_lower_float"])
    ax2.axvspan(last_lo_f, x_right, color="#E2E8F0", alpha=0.7, lw=0)
    ax_rib2.axvspan(last_lo_f, x_right, facecolor="#CBD5E1", alpha=0.9, edgecolor="white", lw=0.6)

    xNf, yNf = build_step_curve(ivs_fil, "U_N_float", x_right, x_left)
    xWf, yWf = build_step_curve(ivs_fil, "U_W_float", x_right, x_left)
    ax2.plot(xWf, yWf, color=NAVY, lw=2.0, zorder=4)
    ax2.plot(xNf, yNf, color=VERMILION, lw=2.0, ls="--", dashes=(5, 2), zorder=5)

    for ph in phases_fil[:-1]:
        ax2.axvline(np.log10(ph["eps_lower_float"]), color=SLATE, lw=0.55, ls=":", alpha=0.65, zorder=2)

    ax2.text(-6.80, 472, r"N: $444.0$ vs $418.3$ PiB", fontsize=7.6, color=VERMILION, ha="center")
    ax2.text(-9.20, 422, r"N: $402.9$ vs $376.5$ PiB", fontsize=7.6, color=VERMILION, ha="center")
    ax2.text(-10.95, 368, r"W: $340.8$ vs $322.7$", fontsize=7.5, color=NAVY, ha="center")

    ax2.set_ylim(-18, 565)
    ax2.set_ylabel("Logical Cap. (PiB)")
    ax2.set_title(r"(b) Production 39-Cluster Heterogeneous Multi-Region Fleet ($W = 740.03$ PiB, $p = 10^{-3}$): 5 Strict Reversals (6 Phases)",
                  loc="left", pad=6, fontweight="bold")
    ax2.grid(True, axis="y")
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.tick_params(axis="x", which="both", bottom=False, labelbottom=False)

    ax_rib2.set_ylim(0, 1)
    ax_rib2.set_yticks([])
    ax_rib2.set_ylabel("Win", rotation=0, labelpad=14, va="center", fontsize=8.0, color=SLATE)
    for sp in ("top", "right", "left", "bottom"):
        ax_rib2.spines[sp].set_visible(False)

    ax_rib2.set_xlim(x_left, x_right)
    ticks = [-3, -4, -5, -6, -7, -8, -9, -10, -11, -12, -13]
    ax_rib2.set_xticks(ticks)
    ax_rib2.set_xticklabels([rf"$10^{{{t}}}$" for t in ticks])
    ax_rib2.set_xlabel(r"Target Stripe Loss Probability $\varepsilon$ (Decreasing Left $\to$ Right, Stricter SLA)")

    fig.subplots_adjust(left=0.095, right=0.985, top=0.945, bottom=0.085)
    out_pdf = OUT_DIR / "fig1_nine_reversals_staircase.pdf"
    fig.savefig(out_pdf, format="pdf")
    plt.close(fig)
    print(f"Saved {out_pdf}")


def make_fig2() -> None:
    fleets = RES["real_fleet_mixed_width_evaluation"]
    sla_fc = RES["production_39_sla_sublinear_portfolios"]

    fig, (ax1, ax2) = plt.subplots(
        1, 2,
        figsize=(7.6, 3.75),
        gridspec_kw={"width_ratios": [1.02, 1.22], "wspace": 0.25},
    )

    # --- Panel (a): Normalized tail capacity T_s / W vs s ---
    s_grid = np.arange(0, 15)
    ax1.plot(s_grid, np.maximum(0.0, 1.0 - s_grid / 14.0), color="#94A3B8", ls=":", lw=1.35,
             label=r"Uniform ($M=14$)")

    curves = [
        ("Bimodal_14_Racks", r"Bimodal 14-rack $(19^{10},15^4)$", AMBER, "-", "s", 3.5),
        ("Production_74_Zones", r"Prod. 74-Zone Fleet ($\mathrm{iHHI}=22.7$)", TEAL, "-", "o", 3.2),
        ("Production_39_Clusters", r"Prod. 39-Cluster Fleet ($\mathrm{iHHI}=9.0$)", NAVY, "-", "^", 3.5),
        ("Cloud_ASN_B_Synthetic", r"Cloud/ASN B, synth. ($\mathrm{iHHI}=10.7$)", "#6B46C1", "--", None, 0),
        ("Cloud_ASN_A_Synthetic", r"Cloud/ASN A, synth. ($\mathrm{iHHI}=6.2$)", VERMILION, "-.", "d", 3.2),
    ]
    for key, lbl, col, ls, mk, ms in curves:
        vals = fleets[key]["lorenz_T_s_normalized"][:15]
        s_len = len(vals)
        ax1.plot(np.arange(s_len), vals, color=col, ls=ls, lw=1.7,
                 marker=mk, markersize=ms, markevery=2 if mk else None, label=lbl, zorder=4)

    ax1.axvline(4, color="#1E293B", lw=1.1, ls="--", zorder=3)
    ax1.axvspan(0, 4, color=BG_W, alpha=0.35, lw=0)
    ax1.axvspan(4, 14, color=BG_N, alpha=0.22, lw=0)
    ax1.text(2.0, 0.04, "Head ($s<4$)\nWide edge", ha="center", va="bottom", fontsize=7.4, color=NAVY)
    ax1.text(8.8, 0.04, "Tail ($s>4$): Narrow edge", ha="center", va="bottom", fontsize=7.5, color=VERMILION)
    ax1.annotate(r"Pivot $s=r=4$" + "\n" + r"(Ceiling $T_4/W$)", xy=(4, 0.461), xytext=(0.25, 0.27),
                 fontsize=7.1, color="#1E293B",
                 arrowprops=dict(arrowstyle="->", color="#1E293B", lw=0.75))

    ax1.set_xlim(0, 14)
    ax1.set_ylim(0, 1.03)
    ax1.set_xticks([0, 2, 4, 6, 8, 10, 12, 14])
    ax1.set_xlabel(r"Excluded Top Domains $s$")
    ax1.set_ylabel(r"Normalized Tail Capacity $T_s / W$")
    ax1.set_title("(a) Lorenz Tail Profiles & Switching Pivot", loc="left", pad=6, fontweight="bold")
    ax1.legend(loc="upper right", fontsize=6.7, frameon=True,
               facecolor="white", framealpha=0.94, edgecolor="#CBD5E1", handlelength=1.6, labelspacing=0.32)
    ax1.grid(True)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    # --- Panel (b): Usable Logical Capacity (% Raw) ---
    labels = [
        "Bimodal\n14-Rack",
        "Prod.\n74 Zones",
        "Prod.\n39 Clust.",
        "Cloud-B\n39 ASNs",
        "Cloud-A\n39 ASNs",
        "Prod39\n" + r"$10^{-5}$",
        "Prod39\n" + r"$10^{-9}$",
    ]
    fkeys = ["Bimodal_14_Racks", "Production_74_Zones", "Production_39_Clusters", "Cloud_ASN_B_Synthetic", "Cloud_ASN_A_Synthetic"]
    y_fixed14 = [fleets[k]["single_14_10"]["pct_raw"] for k in fkeys]
    y_best_s = []
    y_opt_mix = []
    for k in fkeys:
        if fleets[k]["full_r4_menu_mix"] is not None:
            bs = fleets[k]["full_r4_menu_mix"]["best_single"]["U_float"]
            om = fleets[k]["full_r4_menu_mix"]["U_mix_float"]
        else:
            bs = fleets[k]["pair_10_14_mix"]["best_single"]["U_float"]
            om = fleets[k]["pair_10_14_mix"]["U_mix_float"]
        W = fleets[k]["W_total_float"]
        y_best_s.append(100.0 * bs / W)
        y_opt_mix.append(100.0 * om / W)

    W_fc = fleets["Production_39_Clusters"]["W_total_float"]
    for skey in ("eps_1e-5", "eps_1e-9"):
        y_fixed14.append(0.0)
        y_best_s.append(100.0 * sla_fc[skey]["best_single"]["U_float"] / W_fc)
        y_opt_mix.append(100.0 * sla_fc[skey]["U_mix_float"] / W_fc)

    x = np.arange(len(labels))
    w_bar = 0.25

    ax2.bar(x[:5] - w_bar, y_fixed14[:5], width=w_bar, color=NAVY, alpha=0.90,
            label=r"Fixed Wide $(14,10)$")
    ax2.bar(x[:5], y_best_s[:5], width=w_bar, color=AMBER, alpha=0.90,
            label="Best Single Width")
    ax2.bar(x[:5] + w_bar, y_opt_mix[:5], width=w_bar, color=TEAL, alpha=0.92,
            label="Optimal Mixed Portfolio")

    ax2.bar(x[5:] - 0.5 * w_bar, y_best_s[5:], width=w_bar, color=AMBER, alpha=0.90)
    ax2.bar(x[5:] + 0.5 * w_bar, y_opt_mix[5:], width=w_bar, color=TEAL, alpha=0.92, hatch="//", edgecolor="white")

    ax2.axvline(4.5, color=SLATE, ls="--", lw=0.85, alpha=0.75)
    ax2.text(2.0, 90.0, r"Equal Parity $r=4$ ($\leq 2$ widths, hits $T_4$)",
             ha="center", va="top", fontsize=7.5, color="#1E293B", fontweight="bold")
    ax2.text(5.5, 90.0, "SLA Menu\n(Convex)", ha="center", va="top", fontsize=7.4, color=TEAL, fontweight="bold")

    gains_lbl = [
        (0 + w_bar, y_opt_mix[0], "+16.0%\nvs best"),
        (1 + w_bar, y_opt_mix[1], "+2.0%\nvs W14"),
        (2 + w_bar, y_opt_mix[2], r"$=T_4$"),
        (3 + w_bar, y_opt_mix[3], "+12.3%\nvs W14"),
        (4 + 0.14, y_opt_mix[4], "+13.3%\nvs W14"),
        (5 + 0.5 * w_bar, y_opt_mix[5], "+6.5%\n(2w)"),
        (6 + 0.5 * w_bar, y_opt_mix[6], "+4.7%\n(4w)"),
    ]
    for gx, gy, gl in gains_lbl:
        ax2.text(gx, gy + 1.5, gl, ha="center", va="bottom", fontsize=6.7, color=TEAL, fontweight="bold")

    ax2.set_ylim(0, 93)
    ax2.set_xticks(x)
    ax2.set_xticklabels(labels, fontsize=7.3)
    ax2.set_ylabel("Usable Logical Capacity (% Raw $W$)")
    ax2.set_title("(b) Single-Width vs. Optimal Mixed Portfolios", loc="left", pad=6, fontweight="bold")
    ax2.legend(loc="upper center", bbox_to_anchor=(0.555, 0.905), ncol=1, fontsize=6.7, frameon=True,
               facecolor="white", framealpha=0.95, edgecolor="#CBD5E1", labelspacing=0.24)
    ax2.grid(True, axis="y")
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    fig.subplots_adjust(left=0.075, right=0.985, top=0.905, bottom=0.16)
    out_pdf = OUT_DIR / "fig2_mixed_width_lorenz_and_fleet.pdf"
    fig.savefig(out_pdf, format="pdf")
    plt.close(fig)
    print(f"Saved {out_pdf}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
