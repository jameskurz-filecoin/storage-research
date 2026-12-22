#!/usr/bin/env python3
"""
Generate 2 publication-grade STIXGeneral vector figures (pdf.fonttype=42, 0 Type 3 fonts)
for Bet #3: Information-Theoretic Write Amplification & Finite-Stream NVMe FDP.

  - fig1_finite_s_wa_curves.pdf
  - fig2_fdp_signal_vs_streams.pdf
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib as mpl
import matplotlib.pyplot as plt
import numpy as np

from verify_bet3_unified import (
    exp_causal_m_star,
    exp_point,
    pareto_causal_m_star,
    pareto_point,
    solve_oracle_recurrence,
)

# Strict publication typography: STIXGeneral, TrueType (Type 42), 0 Type 3 fonts
mpl.rcParams.update(
    {
        "font.family": "serif",
        "font.serif": ["STIXGeneral"],
        "mathtext.fontset": "stix",
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "axes.labelsize": 10.5,
        "axes.titlesize": 11.0,
        "xtick.labelsize": 9.0,
        "ytick.labelsize": 9.0,
        "legend.fontsize": 8.5,
        "axes.linewidth": 0.8,
        "grid.linewidth": 0.5,
        "lines.linewidth": 1.8,
        "figure.dpi": 300,
    }
)

# Colorblind-safe Okabe-Ito palette
C_BLUE = "#0072B2"
C_ORANGE = "#D55E00"
C_GREEN = "#009E73"
C_PURPLE = "#CC79A7"
C_SKY = "#56B4E9"
C_AMBER = "#E69F00"
C_DARK = "#222222"
C_GRAY = "#666666"


def make_fig1(out_dir: Path, verified: dict) -> None:
    """
    Fig 1: Two-panel comparison of exact finite-stream WA curves & dynamic vs fixed-role gap.
      (a) Exact oracle excess WA Q_S(rho) vs stream count S (rho = 0.07, 0.14) with S_c markers
          and causal m*(rho) baselines.
      (b) Excess WA (WA - 1) at rho = 0.10 comparing Oracle Q_1, Q_2 vs Causal dynamic m*
          (all S >= 1) vs Fixed-role S=1, S=2 across 4 canonical workloads.
    """
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), gridspec_kw={"width_ratios": [1.12, 1.0]})

    # --- Panel (a): Q_S(rho) vs S at rho = 0.07 and 0.14 ---
    S_vals = np.arange(1, 33)
    rho_a = 0.07
    rho_b = 0.14

    q_exp_07 = [max(solve_oracle_recurrence(lambda u, s=int(s): exp_point(u, s), rho_a)["Q_S"], 1e-6) for s in S_vals]
    q_p15_07 = [max(solve_oracle_recurrence(lambda u, s=int(s): pareto_point(u, s, 1.5), rho_a)["Q_S"], 1e-6) for s in S_vals]
    q_p20_07 = [max(solve_oracle_recurrence(lambda u, s=int(s): pareto_point(u, s, 2.0), rho_a)["Q_S"], 1e-6) for s in S_vals]

    q_exp_14 = [max(solve_oracle_recurrence(lambda u, s=int(s): exp_point(u, s), rho_b)["Q_S"], 1e-6) for s in S_vals]
    q_p20_14 = [max(solve_oracle_recurrence(lambda u, s=int(s): pareto_point(u, s, 2.0), rho_b)["Q_S"], 1e-6) for s in S_vals]

    # Plot rho = 0.07 solid, rho = 0.14 dashed
    ax1.semilogy(S_vals, q_exp_07, color=C_BLUE, lw=2.0, marker="o", ms=3.5, markevery=2, label=r"Exp(1), $\rho=0.07$ ($S_c\approx 28.6$)")
    ax1.semilogy(S_vals, q_p15_07, color=C_ORANGE, lw=2.0, marker="s", ms=3.5, markevery=2, label=r"Pareto(1.5), $\rho=0.07$ ($S_c\approx 57.1$)")
    ax1.semilogy(S_vals, q_p20_07, color=C_GREEN, lw=2.0, marker="^", ms=3.8, markevery=2, label=r"Pareto(2), $\rho=0.07$ ($S_c\approx 28.6$)")

    ax1.semilogy(S_vals[:18], q_exp_14[:18], color=C_BLUE, lw=1.5, ls="--", alpha=0.85, label=r"Exp(1), $\rho=0.14$ ($S_c\approx 14.3$)")
    ax1.semilogy(S_vals[:18], q_p20_14[:18], color=C_GREEN, lw=1.5, ls="--", alpha=0.85, label=r"Pareto(2), $\rho=0.14$ ($S_c\approx 14.3$)")

    # Causal m*(0.07) reference lines at top
    m_exp_07, _ = exp_causal_m_star(rho_a)
    m_p20_07, _, _ = pareto_causal_m_star(2.0, rho_a)
    ax1.axhline(m_exp_07, color=C_BLUE, ls=":", lw=1.1, alpha=0.75)
    ax1.text(31.7, m_exp_07 * 0.86, r"Causal Exp(1) $m^*(0.07)=6.82$", color=C_BLUE, fontsize=7.8, ha="right", va="top")

    ax1.axhline(m_p20_07, color=C_GREEN, ls=":", lw=1.1, alpha=0.75)
    ax1.text(31.7, m_p20_07 * 0.86, r"Causal Pareto(2) $m^*(0.07)=2.96$", color=C_GREEN, fontsize=7.8, ha="right", va="top")

    # Vertical S_c markers placed in open whitespace (zero curve collisions)
    ax1.axvline(2.0 / 0.14, color=C_GRAY, ls="-.", lw=1.0, alpha=0.7)
    ax1.text(2.0 / 0.14 + 0.35, 1.45, r"$S_c(\mathrm{Exp},\,0.14)=14.3$", color=C_GRAY, fontsize=7.6, ha="left", va="center")

    ax1.axvline(2.0 / 0.07, color=C_DARK, ls="-.", lw=1.0, alpha=0.7)
    ax1.text(2.0 / 0.07 - 0.35, 0.72, r"$S_c(\mathrm{Exp},\,0.07)=28.6$", color=C_DARK, fontsize=7.6, ha="right", va="center")

    # Annotate S=8 enterprise FDP point in clean upper-left whitespace
    ax1.scatter([8], [q_exp_07[7]], color=C_ORANGE, s=44, zorder=6, edgecolor="black", lw=0.7)
    ax1.annotate(
        r"$S=8$: $Q_8=0.229$" + "\n" + r"($\mathrm{WA} \geq 1.229$)",
        xy=(8, q_exp_07[7]),
        xytext=(5.2, 0.95),
        fontsize=7.9,
        color=C_DARK,
        ha="center",
        arrowprops=dict(arrowstyle="->", color=C_DARK, lw=0.85),
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#BBBBBB", lw=0.6),
    )

    ax1.set_xlim(0.5, 32.5)
    ax1.set_ylim(1.5e-5, 16.0)
    ax1.set_xlabel(r"Simultaneously open erase blocks (streams) $S$")
    ax1.set_ylabel(r"Excess write amplification $\mathrm{WA} - 1$")
    ax1.set_title(r"(a) Oracle $Q_S(\rho)$ collapse across $S_c(\rho)$ vs. causal $m^*(\rho)$")
    ax1.grid(True, which="major", alpha=0.28)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.94, edgecolor="#CCCCCC", fontsize=7.6)

    # --- Panel (b): Grouped bar comparison at rho = 0.10 ---
    t01 = verified["table_rho_01"]
    laws = ["Exponential", "Pareto(1.5)", "Pareto(2.0)", "Bimodal {0.1, 10}"]
    short_labels = ["Exp(1)", "Pareto(1.5)", "Pareto(2)", r"$\{0.1,\,10\}$"]

    x = np.arange(len(laws))
    width = 0.155

    vals_q1 = [t01[k]["Q1"] for k in laws]
    vals_q2 = [max(t01[k]["Q2"], 1.4e-2) for k in laws]  # bimodal Q2=0 annotated explicitly
    vals_mstar = [t01[k]["causal_m_star"] for k in laws]
    vals_fix2 = [t01[k]["fixed_s2_unconv"] for k in laws]
    vals_fix1 = [t01[k]["fixed_s1_conv"] for k in laws]

    b1 = ax2.bar(x - 2 * width, vals_q1, width, color=C_SKY, edgecolor=C_DARK, lw=0.5, label=r"Oracle $Q_1$ ($S=1$)")
    b2 = ax2.bar(x - 1 * width, vals_q2, width, color=C_BLUE, edgecolor=C_DARK, lw=0.5, label=r"Oracle $Q_2$ ($S=2$)")
    b3 = ax2.bar(x + 0 * width, vals_mstar, width, color=C_GREEN, edgecolor=C_DARK, lw=0.5, label=r"Causal dyn. $m^*$ (all $S\geq 1$)")
    b4 = ax2.bar(x + 1 * width, vals_fix2, width, color=C_AMBER, edgecolor=C_DARK, lw=0.5, label=r"Causal fixed $S=2$ (unconv.)")
    b5 = ax2.bar(x + 2 * width, vals_fix1, width, color=C_ORANGE, edgecolor=C_DARK, lw=0.5, label=r"Causal fixed $S=1$ (conv.)")

    # Mark exact zero for Bimodal Q2
    ax2.text(x[3] - 1 * width, 0.022, r"$0$", ha="center", va="bottom", fontsize=8.0, fontweight="bold", color=C_BLUE)

    # Annotate dynamic S=1 vs fixed S=1 gap on bimodal
    ax2.annotate(
        r"$47\times$ lower" + "\n" + r"($0.090$ vs $4.24$)",
        xy=(x[3], vals_mstar[3]),
        xytext=(x[3] - 0.42, 0.62),
        fontsize=7.8,
        color=C_DARK,
        ha="center",
        arrowprops=dict(arrowstyle="->", color=C_DARK, lw=0.85),
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#BBBBBB", lw=0.6),
    )

    ax2.set_yscale("log")
    ax2.set_ylim(0.015, 42.0)
    ax2.set_xticks(x)
    ax2.set_xticklabels(short_labels)
    ax2.set_ylabel(r"Excess write amplification $\mathrm{WA} - 1$ at $\rho = 0.10$")
    ax2.set_title(r"(b) Dynamic vs. fixed-role separation at $\rho = 0.10$")
    ax2.grid(True, axis="y", which="major", alpha=0.28)
    ax2.legend(loc="upper center", frameon=True, framealpha=0.95, edgecolor="#CCCCCC", fontsize=7.3, ncol=2)

    fig.tight_layout(pad=1.2)
    out_pdf = out_dir / "fig1_finite_s_wa_curves.pdf"
    fig.savefig(out_pdf, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out_pdf}")


def make_fig2(out_dir: Path, verified: dict) -> None:
    """
    Fig 2: Two-axis NVMe FDP Design Phase Diagram (Signal vs. Streams).
      (a) (rho, S) phase diagram showing S_c(rho) = e^{h_{1/2}(T)} / (2 rho L) boundaries
          for Exp(1)/Pareto(2) and Pareto(1.5), shaded regimes, and hardware FDP operating points.
      (b) Excess WA vs S at rho = 0.07 contrasting Signal-Absent (causal dynamic + fixed-role)
          against Signal-Rich (oracle Q_S + closed-form Neyman-Pearson floor), highlighting
          why streams without arrival hints stall at m*(rho).
    """
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), gridspec_kw={"width_ratios": [1.02, 1.1]})

    # --- Panel (a): (rho, S) Phase Diagram ---
    rhos = np.linspace(0.04, 0.35, 300)
    sc_exp = 2.0 / rhos          # Exp(1) and Pareto(2)
    sc_p15 = 4.0 / rhos          # Pareto(1.5)
    sc_exp_001 = (1.0 - math.sqrt(0.01)) ** 2 * sc_exp  # S_{0.01} for Exp(1) (WA <= 1.01)

    ax1.fill_between(rhos * 100.0, 1.0, sc_exp, color=C_ORANGE, alpha=0.11, label=r"Sub-critical ($S < S_c$, Exp): $\mathrm{WA} \geq 1 + q(S/S_c)$")
    ax1.fill_between(rhos * 100.0, sc_exp, 110.0, color=C_GREEN, alpha=0.10, label=r"Super-critical ($S > S_c$, Exp): oracle $\mathrm{WA}\to 1$")

    ax1.plot(rhos * 100.0, sc_p15, color=C_ORANGE, lw=2.0, ls="--", label=r"$S_c(\rho)=4/\rho$ (Pareto $1.5$)")
    ax1.plot(rhos * 100.0, sc_exp, color=C_BLUE, lw=2.2, label=r"$S_c(\rho)=2/\rho$ (Exp(1) & Pareto $2$)")
    ax1.plot(rhos * 100.0, sc_exp_001, color=C_BLUE, lw=1.2, ls=":", label=r"$S_{0.01}(\rho)=0.81\,S_c$ (Exp $\mathrm{WA}\leq 1.01$)")

    # Hardware single-RG NVMe FDP active-RU reference lines
    for s_hw, lbl in [(8, "8 active RUs (1 RG)"), (16, "16 active RUs (1 RG)")]:
        ax1.axhline(s_hw, color=C_GRAY, ls="-.", lw=0.85, alpha=0.75)
        ax1.text(34.6, s_hw * 1.06, lbl, color=C_GRAY, fontsize=7.6, ha="right", va="bottom")

    # Enterprise single-RG operating points: (7%, 8), (14%, 16), (28%, 8)
    pts = [
        (7.0, 8.0, "7% OP, 8 active RUs\n" + r"($Q_8=0.229$)", (8.3, 4.0)),
        (14.0, 16.0, "14% OP, 16 active RUs\n" + r"($Q_{16}=2.2\times 10^{-6}$)", (16.5, 29.0)),
        (28.0, 8.0, "28% OP, 8 active RUs\n" + r"($Q_8=4.4\times 10^{-4}$)", (24.0, 2.3)),
    ]
    for rx, sy, txt, (tx, ty) in pts:
        ax1.scatter([rx], [sy], color=C_DARK, s=36, zorder=6)
        ax1.annotate(
            txt,
            xy=(rx, sy),
            xytext=(tx, ty),
            fontsize=7.6,
            color=C_DARK,
            arrowprops=dict(arrowstyle="->", color=C_DARK, lw=0.8),
            bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#BBBBBB", lw=0.6),
        )

    ax1.set_yscale("log")
    ax1.set_xlim(4.0, 35.0)
    ax1.set_ylim(1.5, 110.0)
    ax1.set_xlabel(r"Over-provisioning factor $\rho$ (%)")
    ax1.set_ylabel(r"Simultaneously open FDP streams $S$")
    ax1.set_title(r"(a) NVMe FDP phase diagram: $S_c(\rho) = e^{h_{1/2}(T)} / (2\rho L)$")
    ax1.grid(True, which="major", alpha=0.25)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.94, edgecolor="#CCCCCC", fontsize=7.2)

    # --- Panel (b): Signal vs. Streams at rho = 0.07 ---
    S_grid = np.arange(1, 33)
    rho = 0.07

    # Exponential(1): Causal dynamic & fixed (flat at 6.817), Oracle Q_S, NP bound
    m_exp, _ = exp_causal_m_star(rho)
    q_exp = [max(solve_oracle_recurrence(lambda u, s=int(s): exp_point(u, s), rho)["Q_S"], 1e-5) for s in S_grid]
    np_exp = [max(max(0.0, 1.0 - math.sqrt(s * rho / 2.0)) ** 2, 1e-5) for s in S_grid]

    # Pareto(1.5): Causal dynamic (flat at m*(0.07)), Causal fixed-role J_S/(2 rho) scaled to m*, Oracle Q_S
    m_p15, _, _ = pareto_causal_m_star(1.5, rho)
    js_p15_ratios = verified["JS_over_Jinf"]["Pareto(1.5)"]
    s_fix_pts = np.array([1, 2, 3, 4, 8, 16, 32], dtype=float)
    # Use exact computed ratios for 1,2,3,4,8,16 and asymptotic 1 + 9/(4*(2a-1)^2*(S-1)^2) for 32
    r_32 = 1.0 + 9.0 / (4.0 * ((2.0 * 1.5 - 1.0) ** 2) * (31.0 ** 2))
    fix_p15_vals = [m_p15 * js_p15_ratios[str(int(s))] if str(int(s)) in js_p15_ratios else m_p15 * r_32 for s in s_fix_pts]
    q_p15 = [max(solve_oracle_recurrence(lambda u, s=int(s): pareto_point(u, s, 1.5), rho)["Q_S"], 1e-5) for s in S_grid]

    # Plot Causal no-hint regime (top band)
    ax2.semilogy(S_grid, np.full_like(S_grid, m_exp, dtype=float), color=C_BLUE, lw=1.9, ls="--", label=r"No-hint Exp(1): dyn. & fixed ($m^*=6.82$)")
    ax2.semilogy(s_fix_pts, fix_p15_vals, color=C_ORANGE, lw=1.8, ls="-.", marker="D", ms=3.8, label=r"No-hint Pareto(1.5): fixed-role ($\approx J_S/J_\infty \cdot m^*$)")
    ax2.semilogy(S_grid, np.full_like(S_grid, m_p15, dtype=float), color=C_ORANGE, lw=1.9, ls="--", label=r"No-hint Pareto(1.5): dyn. ($m^*=3.44$, all $S\geq 1$)")

    # Plot Oracle arrival-hinted regime (bottom curves)
    ax2.semilogy(S_grid, q_exp, color=C_BLUE, lw=2.2, label=r"Arrival-hinted oracle Exp(1): $Q_S(0.07)$")
    ax2.semilogy(S_grid, np_exp, color=C_SKY, lw=1.4, ls=":", label=r"Closed-form NP floor $[1-\sqrt{S\rho/2}]_+^2$")
    ax2.semilogy(S_grid, q_p15, color=C_ORANGE, lw=2.2, label=r"Arrival-hinted oracle Pareto(1.5): $Q_S(0.07)$")

    # Shaded gap emphasizing "Arrival hints unlock S"
    ax2.annotate(
        "",
        xy=(16, q_exp[15]),
        xytext=(16, m_exp),
        arrowprops=dict(arrowstyle="<->", color=C_DARK, lw=1.2),
    )
    ax2.text(
        16.6,
        math.sqrt(q_exp[15] * m_exp),
        r"$99\times$ excess-WA drop" + "\n" + r"(requires arrival hints)",
        fontsize=7.8,
        color=C_DARK,
        va="center",
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#BBBBBB", lw=0.6),
    )

    ax2.annotate(
        r"No-hint fixed-role" + "\n" + r"saturates by $S\approx 4$",
        xy=(4, fix_p15_vals[3]),
        xytext=(5.8, 12.5),
        fontsize=7.6,
        color=C_ORANGE,
        arrowprops=dict(arrowstyle="->", color=C_ORANGE, lw=0.8),
    )

    ax2.set_xlim(0.5, 32.5)
    ax2.set_ylim(2e-4, 34.0)
    ax2.set_xlabel(r"Simultaneously open FDP streams $S$")
    ax2.set_ylabel(r"Excess write amplification $\mathrm{WA} - 1$ at $\rho = 0.07$")
    ax2.set_title(r"(b) Arrival signal vs. stream count at $\rho = 0.07$")
    ax2.grid(True, which="major", alpha=0.28)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.94, edgecolor="#CCCCCC", fontsize=7.1)

    fig.tight_layout(pad=1.2)
    out_pdf = out_dir / "fig2_fdp_signal_vs_streams.pdf"
    fig.savefig(out_pdf, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out_pdf}")


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    verified = json.loads((out_dir / "flash_wa_verified_results.json").read_text())
    make_fig1(out_dir, verified)
    make_fig2(out_dir, verified)


if __name__ == "__main__":
    main()
