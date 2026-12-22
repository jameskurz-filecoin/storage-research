#!/usr/bin/env python3
"""Generate museum-grade publication figures for Paper 2T v3 (IEEE Trans. IT & ISIT 2027).

Exports (with pdf.fonttype = 42, STIXGeneral / stix math, zero Type 3 fonts):
  - fig_q3q_regulus_architecture.{pdf,png}        (full paper numbering)
  - fig_q3q_regulus_architecture_isit.{pdf,png}   (ISIT 2027 numbering)
  - fig1_infinite_normone_scaling.{pdf,png}
  - fig2_anchor_and_mrlrc_bounds.{pdf,png}
"""

from pathlib import Path
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch, Patch, Circle, Rectangle
from matplotlib.lines import Line2D

# Unified IEEE Trans. IT / Quanta-grade visual system (zero Type 3 fonts)
matplotlib.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "serif",
    "font.serif": ["STIXGeneral", "Nimbus Roman", "Times New Roman", "DejaVu Serif"],
    "mathtext.fontset": "stix",
    "axes.linewidth": 0.8,
    "axes.edgecolor": "#334155",
    "xtick.color": "#1E293B",
    "ytick.color": "#1E293B",
    "text.color": "#0F172A",
    "xtick.major.width": 0.75,
    "ytick.major.width": 0.75,
    "xtick.minor.width": 0.5,
    "ytick.minor.width": 0.5,
    "legend.frameon": True,
    "legend.framealpha": 0.96,
    "legend.edgecolor": "#CBD5E1",
    "legend.borderpad": 0.42,
})

FIG_DIR = Path(__file__).resolve().parent

# Colorblind-safe & grayscale-verified editorial palette
NAVY = "#0F4C81"
NAVY_DARK = "#082F49"
TEAL = "#0D9488"
TEAL_DARK = "#115E59"
OCHRE = "#D97706"
OCHRE_DARK = "#B45309"
PLUM = "#6D28D9"
PLUM_DARK = "#4C1D95"
CRIMSON = "#C81E1E"
CRIMSON_DARK = "#7F1D1D"
COBALT = "#3B82F6"
COBALT_DARK = "#1D4ED8"
SLATE = "#64748B"
SLATE_LIGHT = "#CBD5E1"
INK = "#0F172A"
MUTED = "#475569"


def _add_card(ax, x, y, w, h, fc="#FFFFFF", ec="#CBD5E1", lw=1.0, radius=0.015, zorder=2):
    patch = FancyBboxPatch(
        (x, y), w, h,
        boxstyle=f"round,pad=0.0,rounding_size={radius}",
        facecolor=fc, edgecolor=ec, linewidth=lw, zorder=zorder
    )
    ax.add_patch(patch)
    return patch


def _add_arrow(ax, x0, y0, x1, y1, color=NAVY, lw=1.4, style="-|>", rad=0.0, zorder=6):
    arr = FancyArrowPatch(
        (x0, y0), (x1, y1),
        arrowstyle=style,
        mutation_scale=11.5,
        color=color,
        linewidth=lw,
        connectionstyle=f"arc3,rad={rad}",
        zorder=zorder,
    )
    ax.add_patch(arr)
    return arr


def make_fig_architecture(isit_mode: bool = False) -> None:
    """Signature Schematic: 4-Stage Geometric Reduction + Doubly-Ruled Q^+(3,q) Saddle
    and 3-Rung Barrier Contrasts (Rack-Aware vs. Mixed-Alphabet Delsarte LP vs. F_q-Subfield)."""
    lbl_lem = "Lem.\n1" if isit_mode else "Lem.\n2.1"
    lbl_rack = "4-cycle WAN on even-$s$ MR grids (Thm. 2):" if isit_mode else "4-cycle WAN on even-$s$ MR grids (Prop. 4.2):"
    lbl_lp = r"Forbidden profile $R_1$ ($16, 51, 138, 345$b; Prop. 1):" if isit_mode else r"Forbidden profile $R_1$ ($16, 51, 138, 345$b; Prop. 3.1):"
    out_stem = "fig_q3q_regulus_architecture_isit" if isit_mode else "fig_q3q_regulus_architecture"
    fig = plt.figure(figsize=(9.2, 4.85))
    ax = fig.add_axes([0.0, 0.0, 1.0, 1.0])
    ax.set_xlim(0.0, 1.0)
    ax.set_ylim(0.0, 1.0)
    ax.axis("off")

    # =========================================================================
    # TIER A: Four-Stage Proof Architecture (y = 0.44 .. 0.97)
    # =========================================================================
    ax.text(
        0.012, 0.968,
        r"A.  GEOMETRIC PROOF ARC: MULTI-SITE GRID REDUCTION, $Q^+(3,q)$ REGULUS RIGIDITY & EXACT $\mathbb{F}_2$-LINEAR OPTIMUM",
        fontsize=8.3, fontweight="bold", color=NAVY_DARK, va="top", ha="left"
    )

    yA, hA = 0.455, 0.485
    cards_A = [
        (0.010, 0.218),  # Stage 1
        (0.264, 0.218),  # Stage 2
        (0.518, 0.232),  # Stage 3 (wider for Q+(3,q) showstopper)
        (0.786, 0.204),  # Stage 4
    ]

    # --- Stage 1: 3-Site Grid + Column-Parity Absorption ---
    x1, w1 = cards_A[0]
    _add_card(ax, x1, yA, w1, hA, fc="#F8FAFC", ec="#94A3B8", lw=0.95)
    _add_card(ax, x1, yA + hA - 0.068, w1, 0.068, fc="#E2E8F0", ec="#94A3B8", lw=0.8, radius=0.012, zorder=3)
    ax.text(x1 + w1 / 2, yA + hA - 0.034, "1. Multi-Site Grid & Absorption",
            fontsize=8.2, fontweight="bold", color=INK, ha="center", va="center", zorder=4)
    ax.text(x1 + w1 / 2, yA + hA - 0.095, r"$T_{3\times(q+1)}(1,1,2)/\mathbb{F}_{q^2}$ (even $s\!\geq\!4$)",
            fontsize=7.6, color=MUTED, ha="center", va="center", zorder=4)

    # Mini 3x5 grid schematic
    gx0, gy0 = x1 + 0.044, yA + 0.165
    cw, ch, gapx, gapy = 0.029, 0.047, 0.004, 0.009
    row_labels = ["S0", "S1", "S2"]
    col_labels = [r"$x_0$", "", "", "", r"$x_d$"]
    erased_set = {(0, 0), (0, 4), (1, 0), (1, 4)}
    for r in range(3):
        ry = gy0 + (2 - r) * (ch + gapy)
        ax.text(gx0 - 0.008, ry + ch / 2, row_labels[r], fontsize=7.2, fontweight="bold",
                color=NAVY_DARK if r == 2 else MUTED, ha="right", va="center", zorder=4)
        for c in range(5):
            cx = gx0 + c * (cw + gapx)
            if (r, c) in erased_set:
                fc, ec = "#FEE2E2", CRIMSON
            elif r == 0:
                fc, ec = "#FFFFFF", "#94A3B8"
            elif r == 1:
                fc, ec = "#F1F5F9", "#94A3B8"
            else:
                fc, ec = ("#BFDBFE" if c in (0, 4) else "#DBEAFE"), NAVY
            rect = Rectangle((cx, ry), cw, ch, facecolor=fc, edgecolor=ec, linewidth=0.85, zorder=4)
            ax.add_patch(rect)
            if (r, c) in erased_set:
                ax.text(cx + cw / 2, ry + ch / 2, r"$\times$", fontsize=8.5, fontweight="bold",
                        color=CRIMSON, ha="center", va="center", zorder=5)
            elif r == 1:
                ax.text(cx + cw / 2, ry + ch / 2, "0", fontsize=7.2, color="#64748B",
                        ha="center", va="center", zorder=5)
            elif r == 2:
                txt = r"$s$" if c in (0, 4) else r"$s{-}1$" if c in (1, 3) else r"$s$"
                ax.text(cx + cw / 2, ry + ch / 2, txt, fontsize=6.4, fontweight="bold",
                        color=NAVY_DARK, ha="center", va="center", zorder=5)
            if r == 0 and col_labels[c]:
                ax.text(cx + cw / 2, ry + ch + 0.017, col_labels[c], fontsize=7.4, color=CRIMSON_DARK,
                        ha="center", va="center", zorder=4)

    # Downward absorption arrow cleanly across gap between S1 and S2 (avoiding '0' glyph)
    mid_col_x = gx0 + 1 * (cw + gapx) + cw + gapx * 0.5
    _add_arrow(ax, mid_col_x, gy0 + ch + gapy + 0.015, mid_col_x, gy0 + ch - 0.008,
               color=NAVY, lw=1.25, zorder=6)

    ax.text(x1 + w1 / 2, yA + 0.118, r"Absorb $C_x \Rightarrow$ Site 1 sends $0$b",
            fontsize=7.6, fontweight="bold", color=NAVY, ha="center", va="center", zorder=4)
    ax.text(x1 + w1 / 2, yA + 0.068, "Cleaned target $t = A+B+C$\n$k \\geq 1$ ruled out $\\Rightarrow b_0=b_d=2s$",
            fontsize=7.2, color=MUTED, ha="center", va="center", linespacing=1.3, zorder=4)

    # Arrow 1 -> 2
    _add_arrow(ax, x1 + w1 + 0.003, yA + hA * 0.50, cards_A[1][0] - 0.003, yA + hA * 0.50, color=NAVY, lw=1.5)
    ax.text((x1 + w1 + cards_A[1][0]) / 2, yA + hA * 0.50 + 0.030, lbl_lem,
            fontsize=6.9, fontweight="bold", color=NAVY, ha="center", va="bottom", linespacing=1.05)

    # --- Stage 2: Baer Subline & Mobius Pullback ---
    x2, w2 = cards_A[1]
    _add_card(ax, x2, yA, w2, hA, fc="#F8FAFC", ec="#94A3B8", lw=0.95)
    _add_card(ax, x2, yA + hA - 0.068, w2, 0.068, fc="#E2E8F0", ec="#94A3B8", lw=0.8, radius=0.012, zorder=3)
    ax.text(x2 + w2 / 2, yA + hA - 0.034, r"2. Baer Subline & Off-Conic $P_T$",
            fontsize=8.2, fontweight="bold", color=INK, ha="center", va="center", zorder=4)
    ax.text(x2 + w2 / 2, yA + hA - 0.095, r"$U = \{x : x^{q+1}=1\} \leftrightarrow \mathbb{P}^1(\mathbb{F}_q)$",
            fontsize=7.6, color=MUTED, ha="center", va="center", zorder=4)

    # Circle U with 12 nodes + off-conic star P_T
    cx2, cy2 = x2 + 0.092, yA + 0.258
    rx2, ry2 = 0.056, 0.092
    theta_c = np.linspace(0, 2 * np.pi, 120)
    ax.plot(cx2 + rx2 * np.cos(theta_c), cy2 + ry2 * np.sin(theta_c),
            color="#94A3B8", lw=1.1, ls="-", zorder=3)
    angles = np.linspace(0, 2 * np.pi, 12, endpoint=False)
    for idx_a, ang in enumerate(angles):
        px = cx2 + rx2 * np.cos(ang)
        py = cy2 + ry2 * np.sin(ang)
        if idx_a in (1, 11):
            col_n, sz = CRIMSON, 30
        elif idx_a % 2 == 0:
            col_n, sz = TEAL, 26
        else:
            col_n, sz = NAVY, 26
        ax.scatter([px], [py], s=sz, color=col_n, edgecolors="white", linewidths=0.5, zorder=5)

    # Off-conic star P_T
    sx2, sy2 = x2 + 0.178, yA + 0.285
    ax.scatter([sx2], [sy2], s=85, marker="*", color=OCHRE, edgecolors=CRIMSON_DARK, linewidths=0.7, zorder=6)
    ax.text(sx2, sy2 - 0.034, r"$P_T$", fontsize=8.0, fontweight="bold", color=CRIMSON_DARK, ha="center", va="top", zorder=6)
    ax.text(sx2, sy2 - 0.068, "off-conic\n$(q{+}2)$-arc", fontsize=6.6, color=MUTED, ha="center", va="top", linespacing=1.1, zorder=5)
    ax.text(cx2, cy2, r"$U$" + "\n" + r"$q{+}1$", fontsize=7.6, fontweight="bold", color=NAVY_DARK,
            ha="center", va="center", linespacing=1.05, zorder=4)

    # Tiny legend dots inside Stage 2
    ax.text(x2 + w2 / 2, yA + 0.125, r"$\phi(u)=\frac{u+\rho}{u+\rho^q}$   $\bullet$ $\frac{q}{2}$ at $s{-}1$,  $\bullet$ $\frac{q}{2}{+}1$ at $s$",
            fontsize=7.0, color=INK, ha="center", va="center", zorder=4)
    ax.text(x2 + w2 / 2, yA + 0.066,
            r"$d_x(v) = \sigma(v) + a(v)x + b(v)x^{-1}$" + "\n" + r"$\leq 2$ zeros $\Rightarrow$ Grassmann leaves $1$b slack",
            fontsize=7.1, color=MUTED, ha="center", va="center", linespacing=1.3, zorder=4)

    # Arrow 2 -> 3
    _add_arrow(ax, x2 + w2 + 0.003, yA + hA * 0.50, cards_A[2][0] - 0.003, yA + hA * 0.50, color=CRIMSON, lw=1.5)
    ax.text((x2 + w2 + cards_A[2][0]) / 2, yA + hA * 0.50 + 0.030, "$1$b\nslack",
            fontsize=6.9, fontweight="bold", color=CRIMSON, ha="center", va="bottom", linespacing=1.05)

    # --- Stage 3: Q^+(3,q) Doubly-Ruled Hyperbolic Quadric Saddle (SHOWSTOPPER!) ---
    x3, w3 = cards_A[2]
    _add_card(ax, x3, yA, w3, hA, fc="#FFFFFF", ec=NAVY, lw=1.45)
    _add_card(ax, x3, yA + hA - 0.068, w3, 0.068, fc=NAVY, ec=NAVY, lw=0.8, radius=0.012, zorder=3)
    ax.text(x3 + w3 / 2, yA + hA - 0.034, r"3. $Q^+(3,q)$ Two-Regulus Rigidity",
            fontsize=8.2, fontweight="bold", color="white", ha="center", va="center", zorder=4)
    ax.text(x3 + w3 / 2, yA + hA - 0.095, r"$\Psi(v) = \mathrm{N}(a)+\mathrm{N}(\beta) \equiv 0$ on $K_i$",
            fontsize=7.6, color=NAVY_DARK, ha="center", va="center", zorder=4)

    # Parametric doubly-ruled hyperbolic paraboloid saddle z = x * y
    cx3, cy3 = x3 + w3 * 0.50, yA + 0.272
    sx3, sy3 = 0.070, 0.084
    u_vals = np.linspace(-1.0, 1.0, 6)
    t_grid = np.linspace(-1.0, 1.0, 50)

    def proj(xv, yv, zv):
        return (
            cx3 + sx3 * (0.85 * xv - 0.52 * yv),
            cy3 + sy3 * (0.28 * xv + 0.34 * yv + 0.62 * zv),
        )

    # Subtle translucent saddle silhouette fill using boundary loop
    bx = np.concatenate([t_grid, np.ones_like(t_grid), t_grid[::-1], -np.ones_like(t_grid)])
    by = np.concatenate([-np.ones_like(t_grid), t_grid, np.ones_like(t_grid), t_grid[::-1]])
    bpx, bpy = proj(bx, by, bx * by)
    ax.fill(bpx, bpy, facecolor="#EFF6FF", edgecolor="none", alpha=0.55, zorder=2.5)

    # Regulus R1 (dashed crimson: constant 2nd root, EXCLUDED)
    for u in u_vals:
        px, py = proj(np.full_like(t_grid, u), t_grid, u * t_grid)
        ax.plot(px, py, color=CRIMSON, ls="--", lw=0.95, alpha=0.82, zorder=4)
    # Regulus R2 (bold solid navy: b = c a^q trace schemes, FORCED!)
    for v in u_vals:
        px, py = proj(t_grid, np.full_like(t_grid, v), t_grid * v)
        ax.plot(px, py, color=NAVY, ls="-", lw=1.35, alpha=0.95, zorder=5)

    # Direct regulus callout labels flanking the saddle
    ax.text(x3 + 0.012, yA + 0.148, r"$\mathcal{R}_1$: $(\alpha, y\alpha)$  [excluded]",
            fontsize=7.2, fontweight="bold", color=CRIMSON, ha="left", va="center", zorder=6)
    ax.text(x3 + 0.012, yA + 0.104, r"$\mathcal{R}_2$: $(\alpha, z\alpha^q)$  [forced]",
            fontsize=7.2, fontweight="bold", color=NAVY, ha="left", va="center", zorder=6)
    ax.text(x3 + w3 / 2, yA + 0.048,
            r"Forces $b = c\,a^q,\; b_x \leq s$ $\Rightarrow$ kills $Q_2, R_1, R_2$",
            fontsize=7.2, fontweight="bold", color=INK, ha="center", va="center", zorder=6)

    # Arrow 3 -> 4
    _add_arrow(ax, x3 + w3 + 0.003, yA + hA * 0.50, cards_A[3][0] - 0.003, yA + hA * 0.50, color=TEAL_DARK, lw=1.5)
    ax.text((x3 + w3 + cards_A[3][0]) / 2, yA + hA * 0.50 + 0.030, "Exact\nopt.",
            fontsize=6.9, fontweight="bold", color=TEAL_DARK, ha="center", va="bottom", linespacing=1.05)

    # --- Stage 4: Exact Optimum & Explicit Gamma ---
    x4, w4 = cards_A[3]
    _add_card(ax, x4, yA, w4, hA, fc="#F0FDFA", ec=TEAL_DARK, lw=1.45)
    _add_card(ax, x4, yA + hA - 0.068, w4, 0.068, fc=TEAL, ec=TEAL_DARK, lw=0.8, radius=0.012, zorder=3)
    ax.text(x4 + w4 / 2, yA + hA - 0.034, r"4. Exact Optimum via $\Gamma$",
            fontsize=8.2, fontweight="bold", color="white", ha="center", va="center", zorder=4)

    # Formula pill for Gamma
    _add_card(ax, x4 + 0.009, yA + 0.300, w4 - 0.018, 0.095, fc="#FFFFFF", ec=TEAL, lw=0.9, radius=0.010, zorder=4)
    ax.text(x4 + w4 / 2, yA + 0.365, "4-line trace-adjoint map:", fontsize=7.0, color=MUTED, ha="center", va="center", zorder=5)
    ax.text(x4 + w4 / 2, yA + 0.326, r"$\Gamma(u^2{+}u{+}\varepsilon\sqrt{\delta}) = u^2{+}\varepsilon\theta$",
            fontsize=7.9, fontweight="bold", color=TEAL_DARK, ha="center", va="center", zorder=5)

    # Main exact optima
    ax.text(x4 + w4 / 2, yA + 0.244, r"$P_1^*(s) = (2s{-}1)2^{s-1} + s$",
            fontsize=8.0, fontweight="bold", color=NAVY_DARK, ha="center", va="center", zorder=5)
    ax.text(x4 + w4 / 2, yA + 0.188, r"$B_{\mathrm{unt}}^*(s) = (2s{-}1)2^{s-1} - s$",
            fontsize=8.0, fontweight="bold", color=NAVY_DARK, ha="center", va="center", zorder=5)
    ax.text(x4 + w4 / 2, yA + 0.130, r"$\mathrm{Total}^*(s) = (2s{-}1)2^{s-1} + 3s$",
            fontsize=8.0, fontweight="bold", color=TEAL_DARK, ha="center", va="center", zorder=5)
    ax.text(x4 + w4 / 2, yA + 0.056,
            "All $s \\geq 3$ (MDS); even $s \\geq 4$ (MR)\n$60/68$b, $358/370$b, $1{,}928/1{,}944$b",
            fontsize=6.9, color=MUTED, ha="center", va="center", linespacing=1.25, zorder=5)

    # =========================================================================
    # CLEAN HORIZONTAL SEPARATOR (no arrows crossing text!)
    # =========================================================================
    ax.plot([0.010, 0.990], [0.432, 0.432], color="#CBD5E1", lw=0.85, ls="-", zorder=1)

    # =========================================================================
    # TIER B: Three Aligned Barrier-Contrast Cards (y = 0.02 .. 0.38)
    # =========================================================================
    ax.text(
        0.012, 0.418,
        r"B.  THREE FUNDAMENTAL BANDWIDTH SEPARATIONS (ARCHITECTURAL, LINEAR-PROGRAMMING & ALGEBRAIC)",
        fontsize=8.3, fontweight="bold", color=NAVY_DARK, va="top", ha="left"
    )

    yB, hB = 0.022, 0.358
    wB = 0.312
    xsB = [0.010, 0.344, 0.678]

    # --- Barrier (a): Rack-Aware Aggregated Relay vs Direct Per-Shard Pull ---
    xb = xsB[0]
    _add_card(ax, xb, yB, wB, hB, fc="#FAF5FF", ec=PLUM, lw=1.1)
    ax.text(xb + 0.014, yB + hB - 0.032, "(a) Architectural: Direct Pull vs. Relay",
            fontsize=8.0, fontweight="bold", color=PLUM_DARK, ha="left", va="top")
    ax.text(xb + wB - 0.012, yB + hB - 0.032, "[Stage 1]",
            fontsize=6.7, fontweight="bold", color=PLUM, ha="right", va="top")
    ax.text(xb + 0.014, yB + hB - 0.084, lbl_rack,
            fontsize=7.3, color=MUTED, ha="left", va="top")

    # Mini visual comparison bars inside card (a)
    bar_y1, bar_y2 = yB + 0.168, yB + 0.105
    ax.add_patch(Rectangle((xb + 0.016, bar_y1), 0.048, 0.038, fc=PLUM, ec=PLUM_DARK, lw=0.7, zorder=4))
    ax.text(xb + 0.072, bar_y1 + 0.019, r"Site-aggregated relay: $6s$ ($24/36/48$b)",
            fontsize=7.3, fontweight="bold", color=PLUM_DARK, va="center", ha="left")
    ax.add_patch(Rectangle((xb + 0.016, bar_y2), 0.118, 0.038, fc=NAVY, ec=NAVY_DARK, lw=0.7, zorder=4))
    ax.text(xb + 0.142, bar_y2 + 0.019, r"Direct pull: $\mathrm{Total}^*$ ($68/370/1{,}944$b)",
            fontsize=7.3, fontweight="bold", color=NAVY_DARK, va="center", ha="left")
    ax.text(xb + 0.014, yB + 0.046,
            r"Site-level linear relays achieve $O(s)$ WAN;" + "\n" + "direct pull avoids cross-shard relay proxies.",
            fontsize=7.0, color=MUTED, ha="left", va="center", linespacing=1.22)

    # --- Barrier (b): 3-Rung LP Separation (Grassmann + Delsarte LP vs Q^+(3,q)) ---
    xb = xsB[1]
    _add_card(ax, xb, yB, wB, hB, fc="#FEF2F2", ec=CRIMSON, lw=1.2)
    ax.text(xb + 0.014, yB + hB - 0.032, r"(b) 3-Rung LP Separation ($B_{\mathrm{unt}}^*(s)\!-\!1$)",
            fontsize=8.0, fontweight="bold", color=CRIMSON_DARK, ha="left", va="top")
    ax.text(xb + wB - 0.012, yB + hB - 0.032, "[Stage 3]",
            fontsize=6.7, fontweight="bold", color=CRIMSON, ha="right", va="top")
    ax.text(xb + 0.014, yB + hB - 0.084, lbl_lp,
            fontsize=7.3, color=MUTED, ha="left", va="top")

    # 3-rung visual ladder inside card (b)
    rungs = [
        (yB + 0.186, "#E2E8F0", "#475569", "1. Grassmann chord:", "FEASIBLE (1b slack)", MUTED),
        (yB + 0.130, "#FEE2E2", CRIMSON,   "2. Mixed-alphabet LP:", "FEASIBLE (0 neg. duals*)", CRIMSON_DARK),
        (yB + 0.074, "#DBEAFE", NAVY,      r"3. $Q^+(3,q)$ regulus:", r"IMPOSSIBLE (all $s \geq 3$)", NAVY_DARK),
    ]
    for ry, fc_r, ec_r, lbl_l, lbl_r, col_r in rungs:
        _add_card(ax, xb + 0.014, ry, wB - 0.028, 0.044, fc=fc_r, ec=ec_r, lw=0.75, radius=0.006, zorder=4)
        ax.text(xb + 0.022, ry + 0.022, lbl_l, fontsize=7.1, fontweight="bold", color=INK, va="center", ha="left", zorder=5)
        ax.text(xb + wB - 0.022, ry + 0.022, lbl_r, fontsize=7.0, fontweight="bold", color=col_r, va="center", ha="right", zorder=5)
    ax.text(xb + 0.014, yB + 0.035,
            r"*Verified $s\!\in\!\{3..6\}$: row $A$ & comp. $C$ (dist$\geq$4) + Griesmer.",
            fontsize=6.7, color=MUTED, ha="left", va="center")

    # --- Barrier (c): F_2 Bit-Level Beats Optimal F_q-Subfield by 2^{s-1} - s ---
    xb = xsB[2]
    _add_card(ax, xb, yB, wB, hB, fc="#FFFBEB", ec=OCHRE, lw=1.1)
    ax.text(xb + 0.014, yB + hB - 0.032, r"(c) Algebraic: $\mathbb{F}_2$ Bits Beat $\mathbb{F}_q$",
            fontsize=8.0, fontweight="bold", color=OCHRE_DARK, ha="left", va="top")
    ax.text(xb + wB - 0.012, yB + hB - 0.032, "[Stage 4]",
            fontsize=6.7, fontweight="bold", color=OCHRE_DARK, ha="right", va="top")
    ax.text(xb + 0.014, yB + hB - 0.084, r"Exact optima on all $s \geq 3$ (Thm. 3):",
            fontsize=7.3, color=MUTED, ha="left", va="top")

    # Visual gap bar inside card (c)
    bar_c1, bar_c2 = yB + 0.168, yB + 0.105
    ax.add_patch(Rectangle((xb + 0.016, bar_c1), 0.175, 0.038, fc="#FDE68A", ec=OCHRE_DARK, lw=0.8, zorder=4))
    ax.text(xb + 0.024, bar_c1 + 0.019, r"$\mathbb{F}_q$-opt: $s\cdot 2^s$ ($64 / 384 / 2{,}048$b)",
            fontsize=7.2, fontweight="bold", color=OCHRE_DARK, va="center", ha="left", zorder=5)
    ax.add_patch(Rectangle((xb + 0.016, bar_c2), 0.145, 0.038, fc="#CCFBF1", ec=TEAL_DARK, lw=0.85, zorder=4))
    ax.text(xb + 0.024, bar_c2 + 0.019, r"$\mathbb{F}_2$-opt $\Gamma$: $P_1^*$ ($60 / 358 / 1{,}928$b)",
            fontsize=7.2, fontweight="bold", color=TEAL_DARK, va="center", ha="left", zorder=5)
    # Gap badge
    _add_card(ax, xb + 0.200, yB + 0.106, 0.098, 0.098, fc=TEAL, ec=TEAL_DARK, lw=0.9, radius=0.010, zorder=5)
    ax.text(xb + 0.249, yB + 0.171, r"$2^{s-1}\!-\!s$", fontsize=8.4, fontweight="bold", color="white", ha="center", va="center", zorder=6)
    ax.text(xb + 0.249, yB + 0.130, "bits saved\n(4/26/120b)", fontsize=6.5, color="#CCFBF1", ha="center", va="center", linespacing=1.1, zorder=6)

    ax.text(xb + 0.014, yB + 0.046,
            r"Exact separation $2^{s-1}\!-\!s$ bits ($+1/2$b per helper" + "\n" + r"asymptotically, $1/(2s)$ below optimal $\mathbb{F}_q$-repair).",
            fontsize=7.0, color=MUTED, ha="left", va="center", linespacing=1.22)

    fig.savefig(FIG_DIR / f"{out_stem}.pdf", bbox_inches="tight", pad_inches=0.03)
    fig.savefig(FIG_DIR / f"{out_stem}.png", dpi=240, bbox_inches="tight", pad_inches=0.03)
    plt.close(fig)


def make_fig1() -> None:
    """Figure 2 (data plot 1): (a) Even-s Norm-One MR grid 4-cycle scaling (s = 4, 6, 8)
    and (b) strict F_2-linear vs. F_q-linear bit-level separation 2^{s-1} - s across uniform s = 3..8."""
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(8.9, 3.50), gridspec_kw={"width_ratios": [1.14, 1.06], "wspace": 0.27}
    )

    # --- Panel (a): Concrete Even-s Norm-One MR Grid 4-Cycle Scaling (s = 4, 6, 8) ---
    s_even = np.array([4, 6, 8])
    x_even = np.arange(len(s_even))
    q_even = 2 ** s_even

    full_4c = 2 * s_even * (q_even - 1)                         # 120, 756, 4,080 (exact Site-0 full-symbol 4C min!)
    fq_tot = s_even * (q_even + 2)                              # 72, 396, 2064
    f2_tot = (2 * s_even - 1) * (q_even // 2) + 3 * s_even      # 68, 370, 1944
    rack_agg = 6 * s_even                                       # 24, 36, 48

    ax1.plot(
        x_even, full_4c, color=SLATE, linestyle="--", linewidth=1.6,
        marker="o", markersize=5.6, label=r"Full-symbol Site-0 min $2s(2^s{-}1)$", zorder=3
    )
    ax1.plot(
        x_even, fq_tot, color=OCHRE, linestyle="-.", linewidth=1.7,
        marker="^", markerfacecolor="white", markeredgewidth=1.4, markersize=6.2,
        label=r"$\mathbb{F}_q$-subfield opt. $s(2^s{+}2)$", zorder=6
    )
    ax1.plot(
        x_even, f2_tot, color=NAVY, linestyle="-", linewidth=2.1,
        marker="s", markersize=5.8, label=r"$\mathbb{F}_2$-opt. $\mathrm{Total}^*(s)$ (Thm. 2)", zorder=5
    )
    ax1.plot(
        x_even, rack_agg, color=PLUM, linestyle=":", linewidth=1.9,
        marker="D", markersize=5.4, label=r"Rack-aware relay $6s$", zorder=4
    )

    ax1.fill_between(x_even, rack_agg, f2_tot, color=PLUM, alpha=0.075, zorder=1)

    # Narrate the shaded lavender aggregation-gap wedge
    ax1.text(
        1.08, 128,
        "Direct-helper vs. site-relay gap\n" + r"($44\mathrm{b} \to 334\mathrm{b} \to 1{,}896\mathrm{b}$ above $6s$)",
        fontsize=7.3, fontstyle="italic", color=PLUM_DARK, ha="center", va="center", linespacing=1.18, zorder=4
    )

    # Crisp magnified callout pill placed cleanly in upper-center open whitespace bridging Panel (a) -> Panel (b)
    ax1.annotate(
        r"$\mathbb{F}_q$: $2{,}064$ vs. $\mathbb{F}_2$: $1{,}944$" + "\n" + r"($-120$b $\rightarrow$ Panel (b))",
        xy=(1.96, 2120), xytext=(1.22, 4700),
        ha="center", va="center", fontsize=7.1, color=OCHRE_DARK,
        bbox=dict(boxstyle="round,pad=0.25", fc="#FFFBEB", ec=OCHRE, lw=0.85),
        arrowprops=dict(arrowstyle="->", color=OCHRE_DARK, lw=1.0, connectionstyle="arc3,rad=-0.12"),
        zorder=7,
    )

    # Disciplined label rhythm
    for idx, (s, full, fq, f2, rk) in enumerate(zip(s_even, full_4c, fq_tot, f2_tot, rack_agg)):
        pct = 100.0 * (full - f2) / full
        ax1.annotate(
            f"{full:,}", (x_even[idx], full), textcoords="offset points",
            xytext=(0, 6.5), ha="center", fontsize=7.8, color="#475569"
        )
        if idx == 0:
            x_off, y_off = 12, -16
        elif idx == 1:
            x_off, y_off = 12, -16
        else:
            x_off, y_off = -2, -18
        ax1.annotate(
            f"{f2:,} (-{pct:.1f}%)", (x_even[idx], f2), textcoords="offset points",
            xytext=(x_off, y_off), ha="center", fontsize=7.6, fontweight="bold", color=NAVY
        )
        ax1.annotate(
            f"{rk}", (x_even[idx], rk), textcoords="offset points",
            xytext=(0, -12.5), ha="center", fontsize=7.8, color=PLUM_DARK
        )

    ax1.set_yscale("log")
    ax1.minorticks_on()
    ax1.tick_params(axis="x", which="minor", bottom=False)
    ax1.set_xlim(-0.35, 2.48)
    ax1.set_ylim(12, 14000)
    ax1.set_xticks(x_even)
    ax1.set_xticklabels([
        r"$s=4$" + "\n" + r"$\mathrm{GF}(256)$" + "\n" + r"$T_{3\times 17}$",
        r"$s=6$" + "\n" + r"$\mathrm{GF}(4096)$" + "\n" + r"$T_{3\times 65}$",
        r"$s=8$" + "\n" + r"$\mathrm{GF}(65536)$" + "\n" + r"$T_{3\times 257}$",
    ], fontsize=8.0)
    ax1.tick_params(axis="y", labelsize=8.0)
    ax1.set_ylabel("Cross-Site 4-Cycle WAN (bits / symbol)", fontsize=8.8)
    ax1.set_title("(a) Even-$s$ Norm-One MR Grid Scaling", fontsize=9.3, pad=7, fontweight="bold")
    ax1.grid(True, which="major", axis="y", linestyle=":", alpha=0.45)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="upper left", fontsize=7.2, handlelength=2.1)

    # --- Panel (b): Strict bit-level vs. subfield-linear separation 2^{s-1} - s (UNIFORM s = 3..8!) ---
    s_vals = np.array([3, 4, 5, 6, 7, 8])
    x_pos = np.arange(len(s_vals))
    q_vals = 2 ** s_vals
    sep_bits = (q_vals // 2) - s_vals
    is_even = (s_vals % 2 == 0)

    bar_colors = [TEAL if ev else SLATE_LIGHT for ev in is_even]
    bar_edges = [TEAL_DARK if ev else "#475569" for ev in is_even]
    bar_hatches = ["" if ev else "///" for ev in is_even]

    # Subtle dotted theoretical law curve y = 2^{s-1} - s
    s_dense = np.linspace(3, 8, 80)
    ax2.plot(s_dense - 3.0, (2.0 ** (s_dense - 1.0)) - s_dense,
             color=TEAL_DARK, lw=1.1, ls=":", alpha=0.65, zorder=2)

    bars = ax2.bar(
        x_pos, sep_bits, width=0.58, color=bar_colors, edgecolor=bar_edges, linewidth=1.0, zorder=3
    )
    for b, h in zip(bars, bar_hatches):
        if h:
            b.set_hatch(h)

    for idx, (s, sep, p1_fq) in enumerate(zip(s_vals, sep_bits, s_vals * q_vals)):
        pct = 100.0 * sep / p1_fq
        # Nudge s=7 label slightly left/up with clean white halo so dotted 2^{s-1}-s curve never touches '(6.4%)'
        x_off_b = -6.0 if s == 7 else 0.0
        y_off_b = 7.0 if s == 7 else 4.5
        bbox_b = dict(fc="white", ec="none", pad=0.8, alpha=0.94) if s == 7 else None
        ax2.annotate(
            f"+{sep}b\n({pct:.1f}%)",
            (x_pos[idx], sep),
            textcoords="offset points",
            xytext=(x_off_b, y_off_b),
            ha="center",
            fontsize=7.6,
            fontweight="bold" if is_even[idx] else "normal",
            color=TEAL_DARK if is_even[idx] else MUTED,
            bbox=bbox_b,
            zorder=6,
        )

    ax2.set_ylim(0, 150)
    ax2.set_xticks(x_pos)
    ax2.set_xticklabels([
        r"$s=3$" + "\n(odd)",
        r"$s=4$" + "\n(MR)",
        r"$s=5$" + "\n(odd)",
        r"$s=6$" + "\n(MR)",
        r"$s=7$" + "\n(odd)",
        r"$s=8$" + "\n(MR)",
    ], fontsize=8.0)
    ax2.tick_params(axis="y", labelsize=8.0)
    ax2.set_ylabel(r"Bit-Level Gain $P_1^{\mathbb{F}_q}(s) - P_1^*(s)$ (bits)", fontsize=8.8)
    ax2.set_title(r"(b) $\mathbb{F}_2$ vs. $\mathbb{F}_q$ Separation ($2^{s-1} - s$ bits)", fontsize=9.3, pad=7, fontweight="bold")
    ax2.grid(True, axis="y", linestyle=":", alpha=0.45)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    legend_b = [
        Patch(facecolor=TEAL, edgecolor=TEAL_DARK, label=r"Even $s$: MR Grid & off-conic $[q{+}2,q{-}1]$ MDS"),
        Patch(facecolor=SLATE_LIGHT, edgecolor="#475569", hatch="///", label=r"Odd $s$: Off-conic $[q{+}2,q{-}1]$ MDS (all $s\!\geq\!3$)"),
    ]
    ax2.legend(handles=legend_b, loc="upper left", fontsize=7.2)

    fig.subplots_adjust(left=0.075, right=0.985, top=0.90, bottom=0.18, wspace=0.27)
    fig.savefig(FIG_DIR / "fig1_infinite_normone_scaling.pdf", bbox_inches="tight", pad_inches=0.04)
    fig.savefig(FIG_DIR / "fig1_infinite_normone_scaling.png", dpi=240, bbox_inches="tight", pad_inches=0.04)
    plt.close(fig)


def make_fig2() -> None:
    """Figure 3 (data plot 2): (a) Shortened-RS F_2-linear lower-bound comparison (3 clean bars + 1/4 line)
    and (b) MR-LRC T_{3x12}(0,1,2) bandwidth hierarchy grouped into 3 semantic bands."""
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(9.0, 3.68), gridspec_kw={"width_ratios": [1.26, 1.04], "wspace": 0.34}
    )

    # --- Panel (a): Shortened-RS Lower-Bound Comparison ---
    codes = [
        "RS(14,10)\nGF(256)",
        "RS(16,12)\nGF(256)",
        "RS(20,16)\nGF(256)",
        "RS(32,28)\nGF(65536)",
        "RS(64,60)\nGF(65536)",
    ]
    N_arr = np.array([13, 15, 19, 31, 63], dtype=float)
    ell_arr = np.array([8, 8, 8, 16, 16], dtype=float)
    denom = N_arr * ell_arr

    gw16 = np.array([27.26, 34.49, 50.03, 104.44, 276.69])
    dm17 = np.array([28.0, 36.0, 52.0, 107.0, 282.0])
    anchor_all = np.array([35.0, 42.0, 56.0, 147.0, 315.0])
    achieved_idx = np.array([0, 1, 2])
    achieved_vals = np.array([50.0, 57.0, 83.0])

    x = np.arange(len(codes))
    w = 0.25

    ax1.bar(
        x - w, gw16 / denom, width=w, facecolor="#E2E8F0", edgecolor="#475569",
        hatch="///", lw=0.75, label="GW (2016) continuous", zorder=3
    )
    ax1.bar(
        x, dm17 / denom, width=w, facecolor="#60A5FA", edgecolor=COBALT_DARK,
        lw=0.75, label=r"DM (2017) integral $b_{\mathrm{AVE}}$", zorder=3
    )
    ax1.bar(
        x + w, anchor_all / denom, width=w, facecolor=NAVY, edgecolor=NAVY_DARK,
        lw=0.85, label="Simultaneous-Anchor (Thm. 4)", zorder=4
    )

    # Crisp 1/4 MDS cut-set reference line (replaces redundant constant yellow bars!)
    ax1.axhline(0.25, color=OCHRE_DARK, linestyle="--", linewidth=1.2, alpha=0.85, zorder=2.5,
                label="MDS cut-set ($1/4$)")

    # Achieved linear upper bounds on GF(256) ISA-L Cauchy codes (single-node min: 50/57/83b)
    ax1.scatter(
        achieved_idx, achieved_vals / denom[achieved_idx],
        color=CRIMSON, edgecolor=CRIMSON_DARK, marker="D", s=38, zorder=6,
        label=r"ISA-L Cauchy min (rs-repair/$S_Y$)"
    )
    for i, val in zip(achieved_idx, achieved_vals):
        ax1.annotate(
            f"{int(val)}b", (i, val / denom[i]), textcoords="offset points",
            xytext=(0, 5.5), ha="center", fontsize=7.6, fontweight="bold", color=CRIMSON_DARK
        )

    # Open upper bound markers on GF(65536)
    ax1.text(x[3], 0.460, "open\n(<448b)", fontsize=6.9, fontstyle="italic", color=SLATE, ha="center", va="center")
    ax1.text(x[4], 0.425, "open\n(<960b)", fontsize=6.9, fontstyle="italic", color=SLATE, ha="center", va="center")

    # Exact total bit counts above DM17 and Anchor bars (white halo on 107 clears 0.25 dashed line!)
    for i in range(len(codes)):
        bbox_dm = dict(fc="white", ec="none", pad=0.5, alpha=0.92) if i == 3 else None
        ax1.annotate(
            f"{int(dm17[i])}", (x[i], dm17[i] / denom[i]),
            textcoords="offset points", xytext=(0, 3.0), ha="center", fontsize=7.3,
            color=COBALT_DARK, bbox=bbox_dm, zorder=6
        )
        ax1.annotate(
            f"{int(anchor_all[i])}", (x[i] + w, anchor_all[i] / denom[i]),
            textcoords="offset points", xytext=(0, 3.0), ha="center", fontsize=7.7,
            fontweight="bold", color=NAVY_DARK, zorder=6
        )

    # Clean C=142 -> 147 callout with downward arrow
    ax1.annotate(
        r"$C{=}142 \to 147$",
        xy=(x[3] + w, anchor_all[3] / denom[3] + 0.042),
        xytext=(x[3] + 0.22, 0.395),
        ha="center", va="center", fontsize=7.1, fontweight="bold", color=NAVY_DARK,
        bbox=dict(boxstyle="round,pad=0.20", fc="#EFF6FF", ec="#93C5FD", lw=0.75),
        arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.9),
        zorder=7,
    )

    ax1.set_ylim(0, 0.72)
    ax1.set_xticks(x)
    ax1.set_xticklabels(codes, fontsize=7.8)
    ax1.tick_params(axis="y", labelsize=8.0)
    ax1.set_ylabel(r"Normalized Bandwidth $B / ((n-1)\ell)$", fontsize=8.8)
    ax1.set_title(r"(a) Shortened-RS $\mathbb{F}_2$-Linear Lower Bounds", fontsize=9.3, pad=7, fontweight="bold")
    ax1.grid(True, axis="y", linestyle=":", alpha=0.45)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="upper right", fontsize=6.9, ncol=1, handlelength=1.8)

    # --- Panel (b): MR-LRC T_{3x12}(0,1,2)/GF(256) 3-Band Semantic Hierarchy ---
    # Explicit semantic spacing: Aggregated | Lower Bounds | Achievable Schemes
    y_pos = np.array([0.0, 1.35, 2.20, 3.05, 4.35, 5.20, 6.05])
    categories = [
        "Rack-aware\nstar gateway",
        "GW-style\ncounting LB",
        "Universal\npair LB",
        "Baer coset LB\n(all Z / Z*)",
        "Uniform all-site\n(S0/S1/S2)",
        "Closed-form\n12(n-1)",
        "Exact 2g min\n/ Drop-1",
    ]
    vals_b = [16, 72, 79, 84, 110, 132, 168]
    colors_b = [PLUM, SLATE_LIGHT, "#60A5FA", NAVY, TEAL, OCHRE, "#E2E8F0"]
    edges_b = [PLUM_DARK, "#475569", COBALT_DARK, NAVY_DARK, TEAL_DARK, OCHRE_DARK, "#475569"]

    # Translucent crimson feasibility gap band between 84b LB and 110b achieved
    ax2.axvspan(84, 110, ymin=0.22, ymax=0.58, color=CRIMSON, alpha=0.085, zorder=1)

    bars_b = ax2.barh(y_pos, vals_b, height=0.56, color=colors_b, edgecolor=edges_b, linewidth=0.9, zorder=3)

    # Subtle hatched extension cap 168 -> 176b for Drop-1 (instead of floating dashed line!)
    ax2.barh(
        [6.05], [8], left=[168], height=0.56, facecolor="#FFFFFF", edgecolor="#475569",
        hatch="///", linewidth=0.85, zorder=3.5
    )
    # White notch at 82b inside 84b Baer-coset bar
    ax2.plot([82, 82], [3.05 - 0.28, 3.05 + 0.28], color="white", linewidth=1.6, linestyle="--", zorder=5)

    # Regime divider dashed lines
    ax2.axhline(0.68, color="#94A3B8", linestyle="--", linewidth=0.85, zorder=2)
    ax2.text(224, 0.56, r"Per-shard direct-helper model $\downarrow$", fontsize=6.8, fontstyle="italic",
             color=MUTED, ha="right", va="bottom")

    # 26b open gap double arrow centered cleanly between y=3.05 and y=4.35
    ax2.annotate(
        "", xy=(110, 3.70), xytext=(84, 3.70),
        arrowprops=dict(arrowstyle="<->", color=CRIMSON, lw=1.4), zorder=6
    )
    ax2.text(114, 3.70, "26b open gap", ha="left", va="center", fontsize=7.5, fontweight="bold", color=CRIMSON_DARK)

    annots_b = [
        "16b (exact)",
        "72b",
        "79b",
        "82b / 84b*",
        "110b (Z)",
        "132b",
        "168b / 176b",
    ]
    for yi, val, txt in zip(y_pos, vals_b, annots_b):
        x_txt = (176 if yi > 5.8 else val) + 4
        ax2.text(
            x_txt, yi, txt, va="center", ha="left", fontsize=7.7,
            fontweight="bold" if yi in (3.05, 4.35) else "normal",
            color=NAVY_DARK if yi == 3.05 else (TEAL_DARK if yi == 4.35 else INK)
        )

    # Self-contained footnote inside Panel (b)
    ax2.text(
        225, 6.80,
        "*82b universal (1,820 tag sets); 84b affine-plane Z.",
        fontsize=6.5, fontstyle="italic", color=MUTED, ha="right", va="top"
    )

    ax2.set_xlim(0, 228)
    ax2.set_ylim(-0.55, 7.20)
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(categories, fontsize=7.6)
    ax2.invert_yaxis()
    ax2.tick_params(axis="x", labelsize=8.0)
    ax2.set_xlabel("Cross-Site WAN (bits / byte)", fontsize=8.8)
    ax2.set_title(r"(b) MR-LRC $T_{3\times 12}(0,1,2)/\mathrm{GF}(256)$ Hierarchy", fontsize=9.3, pad=7, fontweight="bold")
    ax2.grid(True, axis="x", linestyle=":", alpha=0.45)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    fig.subplots_adjust(left=0.075, right=0.985, top=0.90, bottom=0.17, wspace=0.34)
    fig.savefig(FIG_DIR / "fig2_anchor_and_mrlrc_bounds.pdf", bbox_inches="tight", pad_inches=0.04)
    fig.savefig(FIG_DIR / "fig2_anchor_and_mrlrc_bounds.png", dpi=240, bbox_inches="tight", pad_inches=0.04)
    plt.close(fig)


def main() -> None:
    make_fig_architecture(isit_mode=False)
    make_fig_architecture(isit_mode=True)
    make_fig1()
    make_fig2()
    print(f"Generated all 4 museum-grade figures (incl. ISIT Fig. 1 variant) in {FIG_DIR}")


if __name__ == "__main__":
    main()
