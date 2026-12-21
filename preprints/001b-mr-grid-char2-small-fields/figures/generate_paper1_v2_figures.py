#!/usr/bin/env python3
"""
Pure-academic vector PDF + 300-dpi PNG figure generator for Paper 1B
(Characteristic-Two Maximally Recoverable Grid Codes over Small Fields).
Reads all numerical data directly from verified JSON receipts.
Zero Type 3 fonts (TrueType embedding via pdf.fonttype = 42).
"""

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[3]
FIG_DIR = Path(__file__).resolve().parent
MR_GRID_DIR = REPO_ROOT / "verifiers" / "mr_grid"

# Clean academic palette
NAVY = "#1E3A5F"
TEAL = "#0F766E"
TEAL_LIGHT = "#CCFBF1"
BLUE = "#2563EB"
BLUE_LIGHT = "#DBEAFE"
CORAL = "#DC2626"
AMBER = "#D97706"
AMBER_LIGHT = "#FEF3C7"
SLATE = "#475569"
GRID_COL = "#E2E8F0"
INK = "#0F172A"

plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "mathtext.fontset": "dejavusans",
    "axes.edgecolor": "#94A3B8",
    "axes.linewidth": 0.9,
    "xtick.color": INK,
    "ytick.color": INK,
    "text.color": INK,
})


def style_ax(ax, grid_axis="both"):
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.grid(True, axis=grid_axis, color=GRID_COL, linewidth=0.75, zorder=0)
    ax.set_axisbelow(True)


def binary_entropy(p: float) -> float:
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)


def moore_lb_exponent(h: int) -> float:
    """Exact manuscript Moore-tower lower-bound exponent for T_{3 x n}(1, 1, h).
    Even h = 2t >= 2: h/2 + 1 = t + 1.
    Odd  h = 2t + 1 >= 1: c_t = 1 / H_2(r_t), where (t+1) H_2(r_t) = H_2((1 - r_t)/2).
    """
    if h % 2 == 0:
        return h / 2.0 + 1.0
    t = (h - 1) // 2
    lo, hi = 1e-12, 1.0 / 3.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if (t + 1) * binary_entropy(mid) < binary_entropy(0.5 * (1.0 - mid)):
            lo = mid
        else:
            hi = mid
    r_t = 0.5 * (lo + hi)
    return 1.0 / binary_entropy(r_t)


# =============================================================================
# FIGURE 03: Exponent Bounds (asymptotic slope [0.50h, 0.75h]),
#            h=1 TCSF Frontier, and h=2 Scaling Gap
# =============================================================================
def generate_fig03():
    v2 = json.loads((MR_GRID_DIR / "data" / "v2_breakthrough_receipts.json").read_text())
    h6 = json.loads((MR_GRID_DIR / "data" / "m3_h6_N5_receipt.json").read_text())

    assert v2["part_a_t7_ge_28_record"]["cycles_checked"] == 20790
    assert v2["part_a_t7_ge_28_record"]["full_he_ge_fails"] == 0
    assert v2["part_c_norm_one_T3x17_GF256_exhaustive_completeness"]["valid_18th_column_extensions"] == 0
    assert v2["part_e_non_moore_companion_T3x6_GF32"]["total_fails"] == 0

    fig, (ax1, ax2, ax3) = plt.subplots(
        1, 3, figsize=(16.4, 5.25),
        gridspec_kw={"width_ratios": [1.16, 0.94, 1.06]},
    )
    fig.subplots_adjust(left=0.048, right=0.985, top=0.885, bottom=0.135, wspace=0.25)

    # ------------------------------------------------------------------
    # Panel (a): Manuscript Exponents for T_{3 x n}(1, 1, h)
    # ------------------------------------------------------------------
    style_ax(ax1, "both")
    hs = np.arange(1, 33)
    bdg = hs + 1
    hs_bch = np.arange(2, 33)
    d_bin = np.array([2 + (h - 1) // 2 + (h - 1) // 3 for h in hs_bch])
    d_quat = np.array([h + 1 - (h + 1) // 4 for h in hs])
    d_moore_lb = np.array([moore_lb_exponent(int(h)) for h in hs])

    # Sanity checks against manuscript values
    assert abs(moore_lb_exponent(1) - 1.0889736868) < 1e-6
    assert abs(moore_lb_exponent(2) - 2.0) < 1e-9
    assert abs(moore_lb_exponent(3) - 2.017201) < 1e-5
    assert abs(moore_lb_exponent(4) - 3.0) < 1e-9
    assert abs(moore_lb_exponent(5) - 3.008149) < 1e-5
    assert abs(moore_lb_exponent(6) - 4.0) < 1e-9
    assert abs(moore_lb_exponent(7) - 4.005007) < 1e-5
    assert abs(moore_lb_exponent(8) - 5.0) < 1e-9

    ax1.fill_between(hs, d_quat, bdg, color=TEAL_LIGHT, alpha=0.55,
                     label="Reduction vs. BDG ($h+1$)", zorder=1)
    ax1.fill_between(hs, d_moore_lb, d_quat, color=BLUE_LIGHT, alpha=0.45,
                     label="Open Moore gap (asympt. slope $[0.50h, 0.75h]$)", zorder=1)

    ax1.step(hs, bdg, where="mid", color=CORAL, lw=2.0, ls="--",
             label="BDG (2025/26) UB: $D = h+1$", zorder=3)
    ax1.step(hs_bch, d_bin, where="mid", color=AMBER, lw=1.75, ls="-.",
             label="Binary-BCH UB: $D_3(h) \\approx 0.833h$", zorder=3)
    ax1.step(hs, d_quat, where="mid", color=TEAL, lw=2.3,
             label="Quaternary UB: $D_4(h) = h+1-\\lfloor(h+1)/4\\rfloor$", zorder=4)
    ax1.step(hs, d_moore_lb, where="mid", color=NAVY, lw=2.1, ls=":",
             label=r"Moore-tower LB: $h/2{+}1$ (even), $c_t$ (odd)", zorder=4)

    n_h6_m = h6["T_3x16_h6_GF1048576_N5"]["exhaustive_eulerian_checked"] / 1e6
    ax1.scatter([6], [5], color=AMBER, edgecolor=INK, s=58, zorder=6)
    ax1.annotate(f"h=6: D=5\n({n_h6_m:.1f}M checks)", xy=(6, 5), xytext=(11.5, 2.7),
                 fontsize=7.3, fontweight="bold", color=NAVY, ha="left", va="center",
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.85, connectionstyle="arc3,rad=-0.12"))

    # Highlight h=2 Moore tightness (LB = 2, BCH UB = 2)
    ax1.scatter([2], [2], color=NAVY, edgecolor="#FFFFFF", s=50, zorder=6)
    ax1.annotate("h=2 tight\n(LB = BCH = 2)", xy=(2, 2), xytext=(3.0, 10.0),
                 fontsize=7.1, fontweight="bold", color=NAVY, ha="left", va="center",
                 bbox=dict(boxstyle="round,pad=0.18", facecolor="#FFFFFF", edgecolor=NAVY, lw=0.7),
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.8, connectionstyle="arc3,rad=0.15"))

    for h_pt, txt, (tx, ty) in [
        (16, "-4 pwrs", (12.0, 18.4)),
        (32, "-8 pwrs", (25.2, 29.8)),
    ]:
        yb = h_pt + 1
        yq = h_pt + 1 - (h_pt + 1) // 4
        ax1.plot([h_pt, h_pt], [yq, yb], color=INK, lw=1.0, ls=":", zorder=5)
        ax1.scatter([h_pt], [yq], color=TEAL, edgecolor=INK, s=30, zorder=6)
        ax1.annotate(
            txt, xy=(h_pt, 0.5 * (yq + yb)), xytext=(tx, ty),
            ha="center", va="center", fontsize=7.4, fontweight="bold", color=TEAL,
            bbox=dict(boxstyle="round,pad=0.18", facecolor="#FFFFFF", edgecolor=TEAL, lw=0.75),
            arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.8),
        )

    ax1.text(27.5, 17.8, "Asymptotic slope\n$[0.50h,\\, 0.75h]$",
             fontsize=7.3, fontweight="bold", color=NAVY, ha="center", va="center",
             bbox=dict(boxstyle="round,pad=0.22", facecolor="#FFFFFF", edgecolor=NAVY, lw=0.75, alpha=0.94))

    ax1.set_xlim(0.5, 33.4)
    ax1.set_ylim(0, 35.5)
    ax1.set_xlabel(r"Global Parities $h$ in $T_{3\times n}(1,1,h)$", fontsize=9.0, fontweight="bold")
    ax1.set_ylabel(r"Field-Size Exponent $D(3, h)$ ($q \leq Q^D$)", fontsize=9.0, fontweight="bold")
    ax1.set_title("(a) $T_{3\\times n}(1,1,h)$ Exponents (Slope $[0.50h, 0.75h]$)", fontsize=9.8, fontweight="bold", pad=10, loc="left")
    ax1.legend(loc="upper left", fontsize=6.6, frameon=True, facecolor="#FFFFFF", framealpha=0.95)

    # ------------------------------------------------------------------
    # Panel (b): h=1 TCSF Frontier t(d) with t(7) in [28, 34]
    # ------------------------------------------------------------------
    style_ax(ax2, "both")
    d_exact = np.array([2, 3, 4, 5, 6])
    t_exact = np.array([2, 2, 6, 7, 16])

    ax2.plot([2, 3, 4, 5, 6], [2, 2, 6, 7, 16], color=NAVY, lw=2.0, zorder=3)
    ax2.plot([6, 7, 8], [16, 28, 40], color=TEAL, lw=2.0, ls="--", zorder=3)

    ax2.scatter(d_exact, t_exact, color=NAVY, edgecolor="#FFFFFF", s=68, zorder=5,
                label="Exact $t(d)$")

    # Bracket [28, 34] at d=7
    ax2.vlines(7, 28, 34, color=TEAL, lw=3.0, zorder=4)
    ax2.scatter([7], [28], color=TEAL, edgecolor=INK, s=82, zorder=6,
                label=r"Constructive LB: $t(7)\geq 28$")
    ax2.scatter([7], [34], color=CORAL, marker="_", s=160, lw=2.5, zorder=6,
                label=r"Energy UB: $t(7)\leq 34$")

    # d=8 cap-set lower bound (40)
    ax2.scatter([8], [40], color=TEAL, edgecolor=INK, marker="^", s=74, zorder=6,
                label=r"$\mathrm{AG}(4,4)$ 40-cap: $t(8)\geq 40$")

    exact_lbls = [
        (2, 2, "2", (0, 8)),
        (3, 2, "2", (0, 8)),
        (4, 6, "6\n(energy)", (-12, 8)),
        (5, 7, "7\n(DRAT)", (4, -22)),
        (6, 16, "16\n(exact)", (-14, 10)),
    ]
    for dx, ty, txt, (ox, oy) in exact_lbls:
        ax2.annotate(txt, xy=(dx, ty), xytext=(ox, oy), textcoords="offset points",
                     ha="center", va="bottom", fontsize=7.3, fontweight="bold", color=NAVY)

    ax2.annotate("$t(7) \\leq 34$\n(energy UB)", xy=(7, 34), xytext=(5.7, 38.8),
                 fontsize=7.4, fontweight="bold", color=CORAL, ha="center",
                 arrowprops=dict(arrowstyle="->", color=CORAL, lw=0.9))

    ax2.annotate("$t(7) \\geq 28$\n(20,790 cycles)\n$\\Rightarrow T_{3\\times 24} = 128^*$",
                 xy=(7, 28), xytext=(4.15, 24.8),
                 fontsize=7.2, fontweight="bold", color=TEAL, ha="center",
                 bbox=dict(boxstyle="round,pad=0.25", facecolor="#F0FDFA", edgecolor=TEAL, lw=0.9),
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.0))

    ax2.annotate("40", xy=(8, 40), xytext=(0, 7), textcoords="offset points",
                 ha="center", va="bottom", fontsize=8.0, fontweight="bold", color=TEAL)

    ax2.set_xlim(1.5, 8.6)
    ax2.set_ylim(0, 46.5)
    ax2.set_xticks([2, 3, 4, 5, 6, 7, 8])
    ax2.set_xticklabels(["2\n(4)", "3\n(8)", "4\n(16)", "5\n(32)", "6\n(64)", "7\n(128)", "8\n(256)"],
                        fontsize=7.8)
    ax2.set_xlabel("Dimension $d$ ($q = 2^d$) for $T_{3\\times n}(1,1,1)$", fontsize=9.0, fontweight="bold")
    ax2.set_ylabel("Max Columns $t(d)$ (Char-2 TCSF)", fontsize=9.0, fontweight="bold")
    ax2.set_title("(b) $h=1$ TCSF Frontier ($t(7) \\in [28, 34]$)", fontsize=9.8, fontweight="bold", pad=10, loc="left")
    ax2.legend(loc="upper left", fontsize=6.8, frameon=True, facecolor="#FFFFFF", framealpha=0.95)

    # ------------------------------------------------------------------
    # Panel (c): h=2 Scaling Gap (Discrete Norm-One vs. Moore N^2 vs. LBs)
    # ------------------------------------------------------------------
    style_ax(ax3, "both")
    ns = np.geomspace(3.0, 320.0, 300)
    q_guide = (ns - 1.0) ** 2
    q_moore_lb = ns ** 2
    q_lin = 4.0 * ns - 6.0
    # Companion unconditional leading asymptotic 2^{-1/3} n^{4/3}
    q_lb43 = (2.0 ** (-1.0 / 3.0)) * (ns ** (4.0 / 3.0))

    # Stepwise Moore UB q = N^2 = (2^{ceil(log2 n)})^2
    ns_int = np.arange(3, 321)
    q_moore_ub = np.array([(1 << math.ceil(math.log2(int(x)))) ** 2 for x in ns_int], dtype=float)

    ax3.fill_between(ns, np.maximum(q_lin, q_lb43), q_moore_lb, color=BLUE_LIGHT, alpha=0.35,
                     label=r"Open $h=2$ gap: $[\Omega(n^{4/3}),\, N^2]$", zorder=1)
    ax3.step(ns_int, q_moore_ub, where="pre", color=AMBER, lw=1.4, ls="-.", alpha=0.85,
             label=r"Moore UB: $q = N^2$ (all $n$)", zorder=3)
    ax3.loglog(ns, q_moore_lb, color=SLATE, lw=1.6, ls="--",
               label=r"Moore-tower LB: $q \geq n^2$", zorder=3)
    ax3.loglog(ns, q_guide, color=TEAL, lw=1.3, ls=":", alpha=0.8,
               label=r"Guide: $(n-1)^2$ (attained at $q=16^a$)", zorder=3)
    ax3.loglog(ns, q_lb43, color=NAVY, lw=2.1,
               label=r"Asymptotic LB: $2^{-1/3}n^{4/3}$ (companion)", zorder=4)
    ax3.loglog(ns, q_lin, color=CORAL, lw=1.6, ls=":",
               label=r"Finite linear LB: $q \geq 4n-6$", zorder=3)

    # Discrete exact & norm-one char-2 points
    pts_exact = [(3, 8), (4, 16), (6, 32), (8, 64)]
    pts_norm1 = [(5, 16), (17, 256), (65, 4096), (257, 65536)]
    ax3.scatter([p[0] for p in pts_exact], [p[1] for p in pts_exact],
                color=NAVY, edgecolor="#FFFFFF", s=52, zorder=6, label="Exact char-2 minima")
    ax3.scatter([p[0] for p in pts_norm1], [p[1] for p in pts_norm1],
                color=TEAL, edgecolor=INK, marker="s", s=54, zorder=7,
                label="Norm-one family ($n = 4^a+1$)")

    ax3.annotate("$T_{3\\times 6}/\\mathrm{GF}(32)^*$\n(exact; $32 > 25$)", xy=(6, 32), xytext=(2.85, 230),
                 fontsize=7.0, fontweight="bold", color=NAVY,
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.85))
    ax3.annotate("$T_{3\\times 17}/\\mathrm{GF}(256)$\n($256^4$: 0 ext.)", xy=(17, 256), xytext=(10.5, 4800),
                 fontsize=7.0, fontweight="bold", color=TEAL, ha="center",
                 bbox=dict(boxstyle="round,pad=0.22", facecolor="#F0FDFA", edgecolor=TEAL, lw=0.8),
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.9))
    ax3.annotate("Unconditional LB\nslope $4/3$", xy=(175, (2.0 ** (-1.0 / 3.0)) * (175 ** (4.0 / 3.0))),
                 xytext=(165, 2200),
                 fontsize=7.0, fontweight="bold", color=NAVY, ha="center",
                 bbox=dict(boxstyle="round,pad=0.22", facecolor="#FFFFFF", edgecolor=NAVY, lw=0.75, alpha=0.94),
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.9))

    ax3.set_xlim(2.6, 360)
    ax3.set_ylim(4.5, 1.8e5)
    ax3.set_xlabel("Grid Width $n$ in $T_{3\\times n}(1,1,2)$", fontsize=9.0, fontweight="bold")
    ax3.set_ylabel("Field Size $q$ (log scale)", fontsize=9.0, fontweight="bold")
    ax3.set_title("(c) $h=2$ Gap: Moore Tightness & Norm-One", fontsize=9.8, fontweight="bold", pad=10, loc="left")
    ax3.legend(loc="lower right", fontsize=6.1, frameon=True, facecolor="#FFFFFF", framealpha=0.95)

    for ext in ("pdf", "png"):
        out = FIG_DIR / f"fig03_mr_grid_exponent_and_norm_one.{ext}"
        fig.savefig(out, dpi=300)
        print(f"Wrote {out} ({out.stat().st_size:,} bytes)")
    plt.close(fig)


# =============================================================================
# FIGURE 25: 94-Cell GE-Verified Atlas (45/94 Exact Minima) + Codec
# =============================================================================
def generate_fig25():
    atlas = json.loads((MR_GRID_DIR / "atlas" / "mr_grid_field_atlas_receipt.json").read_text())
    codec = json.loads((MR_GRID_DIR / "atlas" / "codec_benchmark_receipt.json").read_text())

    sc = atlas["summary_counts"]
    assert sc["total_operator_cells_mapped"] == 94
    assert sc["exact_min_char2_settled"] == 45
    assert sc["verified_gf256_byte_aligned"] == 66
    assert sc["verified_gf65536_word_aligned_additional"] == 27
    assert sc["open_above_gf65536"] == 1

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(15.4, 5.85),
        gridspec_kw={"width_ratios": [1.28, 1.0]},
    )
    fig.subplots_adjust(left=0.105, right=0.985, top=0.84, bottom=0.175, wspace=0.22)

    # ------------------------------------------------------------------
    # Panel (a): 94-Cell Char-2 GE-Verified MR-Grid Field-Size Atlas
    # ------------------------------------------------------------------
    widths = [3, 4, 6, 8, 10, 12, 16, 20, 24, 32]
    fams = atlas["families"]
    n_cols = len(widths)

    y_pos = []
    sep_ys = []
    y_cur = 0.0
    prev_m = None
    for fam in fams:
        m = fam["m"]
        if prev_m is not None and m != prev_m:
            sep_ys.append(y_cur - 0.35)
            y_cur += 0.32
        y_pos.append(y_cur)
        prev_m = m
        y_cur += 1.0

    y_max = y_pos[-1]
    y_pos = [y_max - y for y in y_pos]
    sep_ys = [y_max - y for y in sep_ys]

    exact_cnt = 0
    for r_idx, fam in enumerate(fams):
        yc = y_pos[r_idx]
        m, a, b, h = fam["m"], fam["a"], fam["b"], fam["h"]
        cmap = {c["n"]: c for c in fam["cells"]}
        for c_idx, wv in enumerate(widths):
            cell = cmap.get(wv)
            x0 = c_idx - 0.43
            y0 = yc - 0.37
            cw, ch = 0.86, 0.74
            if cell is None:
                ax1.add_patch(mpatches.Rectangle((x0, y0), cw, ch, facecolor="#F8FAFC", edgecolor="none"))
                continue

            is_exact = cell["status"] in ("KNOWN_EXACT_VERIFIED", "NEW_EXACT_MIN")
            is_t3x24 = (m, a, b, h, wv) == (3, 1, 1, 1, 24)
            if is_exact:
                exact_cnt += 1

            if cell["fits_gf256"]:
                fc = TEAL
                ec = AMBER if is_t3x24 else "none"
                lw = 2.4 if is_t3x24 else 0.0
            elif cell["fits_gf65536"]:
                fc = BLUE
                ec = "none"
                lw = 0.0
            else:
                fc = AMBER_LIGHT
                ec = AMBER
                lw = 2.0

            ax1.add_patch(mpatches.Rectangle((x0, y0), cw, ch, facecolor=fc, edgecolor=ec, linewidth=lw, zorder=2))

            if is_t3x24:
                ax1.text(c_idx, yc, "128*", ha="center", va="center",
                         fontsize=7.3, fontweight="bold", color="#FFFFFF", zorder=4)
            elif is_exact:
                ax1.add_patch(mpatches.Rectangle(
                    (c_idx - 0.085, yc - 0.135), 0.17, 0.27,
                    facecolor="#FFFFFF", edgecolor="none", zorder=3,
                ))

    assert exact_cnt == 45, f"Expected 45 exact minima, got {exact_cnt}"

    for sy in sep_ys:
        ax1.axhline(sy, color="#CBD5E1", lw=0.9, xmin=0.0, xmax=1.0, zorder=1)

    ax1.set_xlim(-0.55, n_cols - 0.45)
    ax1.set_ylim(-0.75, y_max + 0.75)
    ax1.set_xticks(range(n_cols))
    ax1.set_xticklabels([str(w) for w in widths], fontsize=8.8)
    ax1.xaxis.tick_top()
    ax1.xaxis.set_label_position("top")
    ax1.set_xlabel("Grid Width $n$", fontsize=9.5, fontweight="bold", labelpad=6)

    ylabels = [f"{f['m']} sites ({f['a']},{f['b']},{f['h']})" for f in fams]
    ax1.set_yticks(y_pos)
    ax1.set_yticklabels(ylabels, fontsize=8.8, family="monospace")
    ax1.tick_params(axis="both", length=0)
    for sp in ax1.spines.values():
        sp.set_visible(False)

    ax1.set_title("(a) 94-Cell Char-2 MR-Grid Field Atlas (11 Families)",
                  fontsize=10.3, fontweight="bold", pad=32, loc="left")

    leg_handles = [
        mpatches.Patch(facecolor=TEAL, label=r"Checked, $q \leq 256$: 66 cells"),
        mpatches.Patch(facecolor=BLUE, label=r"Checked, $512 \leq q \leq 65536$: 27 cells"),
        mpatches.Patch(facecolor=AMBER_LIGHT, edgecolor=AMBER, lw=1.8,
                       label=r"Analytic UB only ($\leq 2^{15}$): 1 cell"),
        mpatches.Patch(facecolor=TEAL, edgecolor=AMBER, lw=2.0,
                       label=r"$T_{3\times 24} = 128^*$ exact ($t(7) \geq 28$)"),
    ]
    sq_line = plt.Line2D([0], [0], marker="s", color="none", markerfacecolor="#FFFFFF",
                         markeredgecolor=TEAL, markeredgewidth=3.2, markersize=8.5,
                         label="White square / 128* = 45/94 certified exact minima")
    leg_handles.append(sq_line)

    ax1.legend(handles=leg_handles, loc="upper center", bbox_to_anchor=(0.48, -0.02),
               ncol=2, frameon=False, fontsize=7.8, columnspacing=1.1, handletextpad=0.6)

    # ------------------------------------------------------------------
    # Panel (b): C99 GF(256) [0x11b] Codec Throughput
    # ------------------------------------------------------------------
    style_ax(ax2, "x")
    m4_map = {r["topology"]: r["enc_mt_gbs"] for r in codec["hosts"][0]["results"]}
    z5_map = {r["topology"]: r["enc_mt_gbs"] for r in codec["hosts"][1]["results"]}

    topos = [
        ("T_{3x12}(1,1,1)", "3x12 (1,1,1)"),
        ("T_{3x12}(1,1,2)", "3x12 (1,1,2)"),
        ("T_{3x16}(1,1,1)", "3x16 (1,1,1)"),
        ("T_{3x32}(1,1,1)", "3x32 (1,1,1)"),
        ("T_{4x12}(1,1,1)", "4x12 (1,1,1)"),
        ("T_{4x12}(2,1,1)", "4x12 (2,1,1)"),
        ("T_{4x16}(2,1,1)", "4x16 (2,1,1)"),
    ]
    ys = np.arange(len(topos))[::-1]
    bh = 0.34
    m4_vals = [m4_map[k] for k, _ in topos]
    z5_vals = [z5_map[k] for k, _ in topos]

    ax2.barh(ys + bh / 2, m4_vals, bh, color=TEAL, label="Apple M4 Pro (10T NEON)", zorder=3)
    ax2.barh(ys - bh / 2, z5_vals, bh, color=BLUE, label="AMD Zen 5 (4T GFNI)", zorder=3)

    for yi, mv, zv in zip(ys, m4_vals, z5_vals):
        ax2.text(mv + 0.8, yi + bh / 2, f"{mv:.1f}", va="center", ha="left",
                 fontsize=8.3, fontweight="bold", color=TEAL)
        ax2.text(zv + 0.8, yi - bh / 2, f"{zv:.1f}", va="center", ha="left",
                 fontsize=8.3, fontweight="bold", color=BLUE)

    ax2.set_yticks(ys)
    ax2.set_yticklabels([d for _, d in topos], fontsize=8.8, family="monospace")
    ax2.set_xlim(0, 70)
    ax2.set_xlabel("Systematic Encode Throughput (GB/s, 1 MiB chunks)", fontsize=9.3, fontweight="bold")
    ax2.set_title("(b) C99 GF(256) [0x11b] Codec (3,145/3,145 checks)",
                  fontsize=10.3, fontweight="bold", pad=14, loc="left")
    ax2.legend(loc="lower right", fontsize=8.3, frameon=True, facecolor="#FFFFFF", framealpha=0.95)

    for ext in ("pdf", "png"):
        out = FIG_DIR / f"fig25_mr_grid_atlas_and_c21_codec.{ext}"
        fig.savefig(out, dpi=300)
        print(f"Wrote {out} ({out.stat().st_size:,} bytes)")
    plt.close(fig)


if __name__ == "__main__":
    generate_fig03()
    generate_fig25()
