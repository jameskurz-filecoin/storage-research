#!/usr/bin/env python3
"""
Generate publication-grade vector PDF figures (plus 300-dpi PNG previews)
for Paper 1A: "An Unbounded Characteristic Gap for Maximally Recoverable Grid Codes".

All mathematical quantities are computed exactly from first principles.
Embeds TrueType fonts only (pdf.fonttype = 42, ps.fonttype = 42; 0 Type 3 fonts).
"""

import math
from fractions import Fraction
from pathlib import Path

import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.patches import Patch, Rectangle
import numpy as np


# ---------------------------------------------------------------------------
# Global publication typography & style (IEEE / FOCS standards)
# ---------------------------------------------------------------------------
mpl.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "sans-serif",
    "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica"],
    "mathtext.fontset": "dejavusans",
    "axes.edgecolor": "#334155",
    "axes.linewidth": 0.9,
    "axes.facecolor": "#FFFFFF",
    "figure.facecolor": "#FFFFFF",
    "axes.labelsize": 10.5,
    "axes.titlesize": 11.2,
    "xtick.labelsize": 9.3,
    "ytick.labelsize": 9.3,
    "legend.fontsize": 8.4,
    "xtick.color": "#1E293B",
    "ytick.color": "#1E293B",
    "text.color": "#0F172A",
    "grid.color": "#E2E8F0",
    "grid.linewidth": 0.75,
})

# Refined academic palette
NAVY = "#1B365D"
CRIMSON = "#C0392B"
TEAL = "#0E7C7B"
SLATE = "#4A5568"
LIGHT_SLATE = "#94A3B8"
AMBER = "#D97706"
GRID_COLOR = "#E2E8F0"

OUT_DIR = Path(__file__).resolve().parent


# ---------------------------------------------------------------------------
# Exact mathematical helpers
# ---------------------------------------------------------------------------
def binary_entropy(x: float) -> float:
    return -x * math.log2(x) - (1.0 - x) * math.log2(1.0 - x)


def c2_exponent(m: int) -> float:
    """Exact characteristic-2 lower-bound exponent for T_{m x n}(1, 1, 1)."""
    km = (m + 3) // 2
    val = 1.0 / binary_entropy(1.0 / km)
    if m >= 4:
        val = max(val, 1.0 / binary_entropy(0.25))
    return val


def gamma_p_k(p: int, k: int) -> float:
    """
    High-precision numerical minimization (golden-section search) of
        Gamma_{p, K} = min_{0 < x < 1} (1 + x + ... + x^{p-1}) / x^{(p-1)/K},
    cross-checked to 1e-14 accuracy.
    """
    def f(x: float) -> float:
        num = sum(x ** j for j in range(p))
        return num / (x ** ((p - 1.0) / k))

    phi = (math.sqrt(5.0) - 1.0) / 2.0
    a, b = 1e-12, 1.0 - 1e-12
    c = b - phi * (b - a)
    d = a + phi * (b - a)
    fc, fd = f(c), f(d)
    for _ in range(120):
        if fc < fd:
            b, d, fd = d, c, fc
            c = b - phi * (b - a)
            fc = f(c)
        else:
            a, c, fc = c, d, fd
            d = a + phi * (b - a)
            fd = f(d)
    x_opt = 0.5 * (a + b)
    val = f(x_opt)

    # Cross-check against exact closed-form root for p = 3:
    # 2(K-1)x^2 + (K-2)x - 2 = 0
    if p == 3:
        x_exact = (-(k - 2) + math.sqrt((k - 2) ** 2 + 16 * (k - 1))) / (4 * (k - 1))
        val_exact = f(x_exact)
        assert abs(val - val_exact) < 1e-12, f"Mismatch for p=3, K={k}: {val} vs {val_exact}"
        return val_exact
    return val


def c3_exponent(m: int) -> float:
    """Exact characteristic-3 lower-bound exponent for T_{m x n}(1, 1, 1)."""
    km = (m + 3) // 2
    k_eff = max(km, 4) if m >= 4 else km
    return 1.0 / (math.log(gamma_p_k(3, k_eff)) / math.log(3.0))


def cycle_bisection_char2_upper(m: int) -> float:
    """Exact Cycle-Bisection characteristic-2 upper-bound exponent (companion work)."""
    explicit = {
        3: 1.0 / binary_entropy(1.0 / 3.0),
        4: 2.0,
        5: 3.0,
        6: 3.0,
        7: 4.0,
        8: 4.0,
    }
    if m in explicit:
        return explicit[m]
    return float(m - 1 - int(math.floor(math.log2(m - 1))))


def exact_h2_3n_lower_bound(n: float) -> float:
    """
    Exact finite lower bound q >= q*(n) from the Cauchy-Schwarz inequality:
        2 M^2 <= q^2(q - 2n + 1) + (2q + 3n - 6) M - n(q - 2n + 1),
    where M = n(n - 1)/2. Asymptotically 2^{-1/3} n^{4/3} + (2/3) n - o(n).
    """
    M = 0.5 * n * (n - 1.0)

    def rhs_minus_lhs(q: float) -> float:
        return (
            q * q * (q - 2.0 * n + 1.0)
            + (2.0 * q + 3.0 * n - 6.0) * M
            - n * (q - 2.0 * n + 1.0)
            - 2.0 * M * M
        )

    lo = 1.0
    hi = max(20.0, (n + 5.0) ** 1.6)
    while rhs_minus_lhs(hi) < 0.0:
        hi *= 2.0
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if rhs_minus_lhs(mid) >= 0.0:
            hi = mid
        else:
            lo = mid
    return hi


# ---------------------------------------------------------------------------
# Figure 1: Unbounded Characteristic Separation & Small-m Regime at h = 1
# ---------------------------------------------------------------------------
def build_figure1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4))
    fig.subplots_adjust(left=0.062, right=0.985, top=0.885, bottom=0.145, wspace=0.22)

    # ---- Panel (a): m in [3, 65], h = 1 ----
    ms_a = np.arange(3, 66)
    y_prime = np.ones_like(ms_a, dtype=float)
    y_p2 = np.array([c2_exponent(int(m)) for m in ms_a])
    y_p3 = np.array([c3_exponent(int(m)) for m in ms_a])

    # Shaded separation region between growing primes (1.00) and fixed p = 2
    ax1.fill_between(
        ms_a, y_prime, y_p2,
        color=NAVY, alpha=0.085, zorder=1,
    )

    # Curves
    ax1.plot(
        ms_a, y_p2,
        color=NAVY, lw=2.2, zorder=4,
        label=r"Char $p = 2$ LB: $1/H_2(1/\tilde{K}_m)$ (Thms. 2–3)",
    )
    ax1.plot(
        ms_a, y_p3,
        color=TEAL, lw=1.85, ls="--", zorder=3,
        label=r"Char $p = 3$ LB: $1/\log_3 \Gamma_{3, \tilde{K}_m}$ (Thms. 2–3)",
    )
    ax1.plot(
        ms_a, y_prime,
        color=CRIMSON, lw=2.3, zorder=5,
        label=r"Growing primes: $1 + o(1)$ (Thm. 1)",
    )

    # Highlighted exact points on p = 2 curve
    hi_ms = [3, 4, 7, 15, 31, 61]
    hi_ys = [c2_exponent(m) for m in hi_ms]
    ax1.scatter(
        hi_ms, hi_ys,
        s=34, color=NAVY, edgecolor="white", linewidth=0.9, zorder=6,
    )

    arrow_kw = dict(arrowstyle="-", color="#64748B", lw=0.8, shrinkA=1, shrinkB=3.5)

    # Carefully non-overlapping annotations for the 6 highlighted points (char 2)
    ax1.annotate(
        r"$m=3\;(p=2):\;1.089$",
        xy=(3, c2_exponent(3)), xytext=(8.5, 0.72),
        fontsize=7.7, color="#1E293B", ha="left", va="center",
        arrowprops=dict(arrowstyle="-", color="#64748B", lw=0.8,
                        connectionstyle="arc3,rad=-0.12", shrinkA=1, shrinkB=3.5),
    )
    ax1.annotate(
        "$m=4\\;(p=2):\\;1.233$\n(Thm. 3 slice rank;\n$p=3:\\;1.158$)",
        xy=(4, c2_exponent(4)), xytext=(2.2, 2.98),
        fontsize=7.2, color=NAVY, fontweight="medium", ha="left", va="center",
        arrowprops=dict(arrowstyle="-", color=NAVY, lw=0.85, shrinkA=2, shrinkB=3.5),
    )
    ax1.annotate(
        r"$m=7:\;1.385$",
        xy=(7, c2_exponent(7)), xytext=(14.0, 1.32),
        fontsize=7.9, color="#1E293B", ha="left", va="center",
        arrowprops=arrow_kw,
    )
    ax1.annotate(
        r"$m=15:\;1.987$",
        xy=(15, c2_exponent(15)), xytext=(24.8, 3.22),
        fontsize=7.9, color="#1E293B", ha="center", va="center",
        arrowprops=arrow_kw,
    )
    ax1.annotate(
        r"$m=31:\;3.098$",
        xy=(31, c2_exponent(31)), xytext=(30.0, 4.02),
        fontsize=7.9, color="#1E293B", ha="center", va="center",
        arrowprops=arrow_kw,
    )
    ax1.annotate(
        r"$m=61:\;4.98$",
        xy=(61, c2_exponent(61)), xytext=(52.5, 5.42),
        fontsize=8.0, color=NAVY, fontweight="medium", ha="center", va="center",
        arrowprops=arrow_kw,
    )

    # Clarify \tilde{K}_m directly below legend
    ax1.text(
        2.5, 4.46,
        r"$\tilde{K}_3 = 3,\; \tilde{K}_m = \max(\lfloor (m+3)/2 \rfloor,\, 4)\;(m \geq 4)$",
        fontsize=7.1, color="#334155", ha="left", va="top",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#F8FAFC",
                  edgecolor="#CBD5E1", alpha=0.92, lw=0.6),
        zorder=5,
    )

    # Shaded-region callout with vertical double-headed arrow
    arrow_x = 56
    y_top_arrow = c2_exponent(arrow_x) - 0.08
    ax1.annotate(
        "", xy=(arrow_x, y_top_arrow), xytext=(arrow_x, 1.06),
        arrowprops=dict(arrowstyle="<->", color=NAVY, lw=1.15, alpha=0.68),
        zorder=2,
    )
    ax1.text(
        53.2, 2.08,
        "Unbounded separation:\n" + r"$n^{\Omega_p(m/\log m)}$ vs. $n^{1+o(1)}$",
        fontsize=8.2, color=NAVY, fontweight="semibold",
        ha="right", va="center",
        bbox=dict(boxstyle="round,pad=0.32", facecolor="#FFFFFF",
                  edgecolor="#CBD5E1", alpha=0.94, lw=0.75),
        zorder=5,
    )

    ax1.set_title(r"(a) Unbounded Characteristic Separation at $h = 1$", fontweight="semibold", pad=9)
    ax1.set_xlabel(r"Number of grid rows $m$")
    ax1.set_ylabel(r"Field-size exponent $\log_n q$")
    ax1.set_xlim(1.5, 67.0)
    ax1.set_ylim(0.52, 5.82)
    ax1.set_xticks([3, 10, 20, 30, 40, 50, 60])
    ax1.set_yticks([1, 2, 3, 4, 5])
    ax1.grid(True, linestyle="-", color=GRID_COLOR, zorder=0)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(
        loc="upper left", frameon=True, facecolor="#FFFFFF",
        edgecolor="#CBD5E1", framealpha=0.95, borderpad=0.40,
        handlelength=1.9, fontsize=7.4,
    )

    # ---- Panel (b): Small-m regime m in {3..12}, h = 1 ----
    ms_b = np.arange(3, 13)
    y_bdg = (ms_b - 1).astype(float)
    y_cb = np.array([cycle_bisection_char2_upper(int(m)) for m in ms_b])
    y_lb2 = np.array([c2_exponent(int(m)) for m in ms_b])
    y_pr = np.ones_like(ms_b, dtype=float)

    # Subtle shading for remaining char-2 gap
    ax2.fill_between(ms_b, y_lb2, y_cb, color=TEAL, alpha=0.075, zorder=1)

    ax2.plot(
        ms_b, y_bdg,
        color=SLATE, lw=1.75, ls="--", marker="o", ms=5.0,
        mfc="white", mec=SLATE, mew=1.25, zorder=3,
        label=r"BDG 2025 upper bound: $m - 1$",
    )
    ax2.plot(
        ms_b, y_cb,
        color=TEAL, lw=2.0, ls="-", marker="s", ms=5.2,
        mfc=TEAL, mec="white", mew=0.6, zorder=4,
        label=r"Cycle-Bisection char-2 upper bound",
    )
    ax2.plot(
        ms_b, y_lb2,
        color=NAVY, lw=2.2, ls="-", marker="o", ms=5.2,
        mfc=NAVY, mec="white", mew=0.6, zorder=5,
        label=r"Fixed char-2 lower bound (this paper)",
    )
    ax2.plot(
        ms_b, y_pr,
        color=CRIMSON, lw=2.3, ls="-", marker="D", ms=4.8,
        mfc=CRIMSON, mec="white", mew=0.6, zorder=6,
        label=r"Growing primes: $1 + o(1)$ (Thm. 1)",
    )

    # Crisp non-overlapping annotations in Panel (b)
    ax2.annotate(
        "Tight char-2 at $m=3$:\n$1.089$ (TCSF)",
        xy=(3.08, c2_exponent(3) + 0.08), xytext=(5.45, 2.24),
        fontsize=7.7, color=TEAL, fontweight="medium", ha="left", va="center",
        arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.95,
                        connectionstyle="arc3,rad=0.14", shrinkA=2, shrinkB=4),
    )

    ax2.text(
        9.75, 3.85,
        "Open char-2 gap",
        fontsize=8.0, color=TEAL, style="italic", ha="center", va="center",
        rotation=22,
    )

    ax2.annotate(
        r"$n^{1+o(1)}$ over growing primes",
        xy=(7.75, 0.96), xytext=(7.75, 0.42),
        fontsize=7.9, color=CRIMSON, fontweight="semibold", ha="center", va="center",
        arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.95, shrinkA=2, shrinkB=3),
    )

    ax2.set_title(r"(b) Small-$m$ Exponents at $h = 1$: Closing $n$ vs. $n^{m-1}$", fontweight="semibold", pad=9)
    ax2.set_xlabel(r"Number of grid rows $m$")
    ax2.set_ylabel(r"Field-size exponent $\log_n q$")
    ax2.set_xlim(2.55, 12.45)
    ax2.set_ylim(0.15, 11.75)
    ax2.set_xticks(ms_b)
    ax2.set_yticks([1, 3, 5, 7, 9, 11])
    ax2.grid(True, linestyle="-", color=GRID_COLOR, zorder=0)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(
        loc="upper left", frameon=True, facecolor="#FFFFFF",
        edgecolor="#CBD5E1", framealpha=0.95, borderpad=0.45,
        handlelength=2.1, fontsize=7.9,
    )

    pdf_path = OUT_DIR / "fig1_unbounded_characteristic_gap.pdf"
    png_path = OUT_DIR / "fig1_unbounded_characteristic_gap.png"
    fig.savefig(pdf_path, format="pdf", bbox_inches="tight", pad_inches=0.06)
    fig.savefig(png_path, format="png", dpi=300, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)
    print(f"Saved {pdf_path} and {png_path}")


# ---------------------------------------------------------------------------
# Figure 2: Characteristic-Free (m, h) Lower Bounds & T_{3 x n}(1, 1, 2) Gap
# ---------------------------------------------------------------------------
def compute_mh_tables():
    """Return exact BDG 2025 vs. new characteristic-free exponents for m=3..9, h=1..7."""
    ms = list(range(3, 10))
    hs = list(range(1, 8))
    bdg = np.zeros((len(ms), len(hs)), dtype=object)
    new = np.zeros((len(ms), len(hs)), dtype=object)
    improved = np.zeros((len(ms), len(hs)), dtype=bool)

    for i, m in enumerate(ms):
        for j, h in enumerate(hs):
            if h == 1:
                b = Fraction(1)
            else:
                if h >= 3 and m >= (h - 1) ** 2:
                    b_val = h - 1
                else:
                    b_val = min(math.isqrt(m - 2), h - 1)
                b = Fraction(max(1, b_val))

            cands = [b]
            if h >= 2:
                cands.append(Fraction(2) - Fraction(2, min(m, h + 1)))
            if h >= 3:
                cands.append(Fraction(min(math.isqrt(m - 1), h - 1)))
            n_val = max(cands)

            bdg[i, j] = b
            new[i, j] = n_val
            improved[i, j] = n_val > b

    return ms, hs, bdg, new, improved


def build_figure2() -> None:
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.5, 4.5),
        gridspec_kw={"width_ratios": [1.05, 1.15]},
    )
    fig.subplots_adjust(left=0.055, right=0.985, top=0.875, bottom=0.165, wspace=0.28)

    # ---- Panel (a): Heatmap of characteristic-free lower-bound exponents ----
    ms, hs, bdg, new, improved = compute_mh_tables()
    vals = np.array([[float(new[i, j]) for j in range(len(hs))] for i in range(len(ms))])

    cmap = LinearSegmentedColormap.from_list(
        "academic_navy",
        [
            (0.00, "#F8FAFC"),  # 1.0
            (0.20, "#DCE8F4"),  # ~1.4
            (0.40, "#A9C6E2"),  # ~1.8
            (0.60, "#5B87B5"),  # ~2.2
            (1.00, "#1B365D"),  # 3.0
        ],
    )

    im = ax1.imshow(vals, cmap=cmap, vmin=1.0, vmax=3.0, aspect="auto", origin="upper")

    # Subtle internal cell gridlines
    ax1.set_xticks(np.arange(len(hs)))
    ax1.set_yticks(np.arange(len(ms)))
    ax1.set_xticklabels([str(h) for h in hs])
    ax1.set_yticklabels([str(m) for m in ms])
    ax1.set_xticks(np.arange(-0.5, len(hs), 1), minor=True)
    ax1.set_yticks(np.arange(-0.5, len(ms), 1), minor=True)
    ax1.grid(which="minor", color="#CBD5E1", linestyle="-", linewidth=0.75)
    ax1.tick_params(which="minor", bottom=False, left=False)

    # Cell text & crisp bold crimson outline on every strictly improved cell
    for i in range(len(ms)):
        for j in range(len(hs)):
            frac = new[i, j]
            v = float(frac)
            label = f"{frac.numerator}/{frac.denominator}" if frac.denominator != 1 else f"{frac.numerator}"
            txt_color = "#FFFFFF" if v >= 1.95 else "#0F172A"
            weight = "bold" if improved[i, j] else "medium"
            ax1.text(
                j, i, label,
                ha="center", va="center",
                fontsize=9.6, fontweight=weight, color=txt_color, zorder=4,
            )
            if improved[i, j]:
                # Inset slightly so adjacent red borders stay crisp and legible
                rect = Rectangle(
                    (j - 0.455, i - 0.455), 0.91, 0.91,
                    fill=False, edgecolor=CRIMSON, linewidth=2.0, zorder=5,
                )
                ax1.add_patch(rect)

    # Colorbar next to Panel (a)
    cbar = fig.colorbar(im, ax=ax1, fraction=0.048, pad=0.03)
    cbar.set_ticks([1.0, 4.0 / 3.0, 1.5, 2.0, 3.0])
    cbar.set_ticklabels(["1", "4/3", "3/2", "2", "3"])
    cbar.ax.tick_params(labelsize=8.1)
    cbar.set_label("Lower-bound exponent", fontsize=9.0, labelpad=6)
    cbar.outline.set_edgecolor("#94A3B8")
    cbar.outline.set_linewidth(0.75)

    ax1.set_title(r"(a) Characteristic-Free Exponents Across $(m, h)$", fontweight="semibold", pad=10)
    ax1.set_xlabel(r"Global parities $h$")
    ax1.set_ylabel(r"Number of grid rows $m$")

    # Clear legend below Panel (a) explaining the bold crimson border
    legend_handle = Patch(facecolor="#DCE8F4", edgecolor=CRIMSON, linewidth=2.0,
                          label="Bold crimson border = strict improvement over BDG 2025")
    ax1.legend(
        handles=[legend_handle],
        loc="upper center", bbox_to_anchor=(0.50, -0.155),
        frameon=False, fontsize=7.8, handlelength=1.4,
    )

    # ---- Panel (b): T_{3 x n}(1, 1, 2) Field-Size Gap (Log-Log q vs. n) ----
    ns_full = np.geomspace(3.0, 500.0, 400)
    ns_ub = np.geomspace(5.0, 500.0, 350)

    q_ub_guide = (ns_ub - 1.0) ** 2
    q_lb_exact = np.array([exact_h2_3n_lower_bound(float(n)) for n in ns_full])
    q_lb_asymp = (2.0 ** (-1.0 / 3.0)) * (ns_full ** (4.0 / 3.0)) + (2.0 / 3.0) * ns_full
    q_cond_finite = (ns_full - 1.0) * np.sqrt(ns_full)
    q_lin = 4.0 * ns_full - 6.0

    # Subtle shading between Norm-One visual guide and finite lower bound (n >= 5)
    q_lb_on_ub = np.array([exact_h2_3n_lower_bound(float(n)) for n in ns_ub])
    ax2.fill_between(ns_ub, q_lb_on_ub, q_ub_guide, color=NAVY, alpha=0.055, zorder=1)

    # Curves: distinguish finite cubic root vs asymptotic expansion, finite (n-1)sqrt(n),
    # and label (n-1)^2 explicitly as a visual guide for admissible widths n = 4^a + 1
    (h_ub,) = ax2.loglog(
        ns_ub, q_ub_guide,
        color=NAVY, lw=1.35, ls="-.", alpha=0.72, zorder=3,
        label=r"Visual guide: $(n-1)^2$ ($n = 4^a + 1$ only)",
    )
    (h_cond,) = ax2.loglog(
        ns_full, q_cond_finite,
        color=AMBER, lw=1.9, ls="--", zorder=4,
        label=r"Conditional char-2 $(0,d)$-arc LB: $(n-1)\sqrt{n}$",
    )
    (h_lb,) = ax2.loglog(
        ns_full, q_lb_exact,
        color=CRIMSON, lw=2.3, ls="-", zorder=5,
        label=r"Unconditional finite LB: cubic root of (5)",
    )
    (h_lb_as,) = ax2.loglog(
        ns_full, q_lb_asymp,
        color="#F87171", lw=1.2, ls=":", zorder=4,
        label=r"Two-term asympt.: $2^{-1/3} n^{4/3} + \frac{2}{3}n$",
    )
    (h_lin,) = ax2.loglog(
        ns_full, q_lin,
        color=LIGHT_SLATE, lw=1.55, ls=":", zorder=3,
        label=r"Prior linear baseline: $4n - 6$ / MR-LRC $O(n)$",
    )

    # Discrete Norm-One family at admissible widths n = 4^a + 1:
    # 1. Verified stars at a = 1, 2 (n = 5, 17; q = 16, 256)
    h_star = ax2.scatter(
        [5, 17], [16, 256],
        marker="*", s=115, color=NAVY, edgecolor="white", linewidth=0.6, zorder=8,
        label=r"Norm-One verified ($a{=}1,2$): $\mathrm{GF}(16), \mathrm{GF}(256)$",
    )
    # 2. Analytic Norm-One family at a = 3, 4 (n = 65, 257; q = 4096, 65536)
    h_sq = ax2.scatter(
        [65, 257], [4096, 65536],
        marker="s", s=40, facecolor="#FFFFFF", edgecolor=NAVY, linewidth=1.5, zorder=8,
        label=r"Norm-One family ($a{=}3,4$): $n = 65, 257$",
    )
    # 3. Diamond at 3x6 / GF(32)*
    h_diam = ax2.scatter(
        [6], [32],
        marker="D", s=42, color=TEAL, edgecolor="white", linewidth=0.7, zorder=8,
        label=r"Verified $3\times 6/\mathrm{GF}(32)^*$",
    )
    # 4. Circles at verified prime-field witnesses: F_13(4), F_19(5), F_29(5)
    h_circ = ax2.scatter(
        [4, 5, 5], [13, 19, 29],
        marker="o", s=32, facecolor="#FFFFFF", edgecolor=SLATE, linewidth=1.35, zorder=7,
        label=r"Verified prime fields: $\mathbb{F}_{13}, \mathbb{F}_{19}, \mathbb{F}_{29}$",
    )

    # Crisp non-overlapping callouts for the verified witnesses
    ax2.annotate(
        r"$3\times 17\,/\,\mathrm{GF}(256)$",
        xy=(17, 256), xytext=(15.5, 1650),
        fontsize=7.6, color=NAVY, fontweight="medium", ha="center", va="center",
        arrowprops=dict(arrowstyle="-", color=NAVY, lw=0.8, shrinkA=2, shrinkB=5),
    )
    ax2.annotate(
        r"$3\times 6\,/\,\mathrm{GF}(32)^*$",
        xy=(6, 32), xytext=(7.2, 420),
        fontsize=7.4, color=TEAL, fontweight="medium", ha="center", va="center",
        arrowprops=dict(arrowstyle="-", color=TEAL, lw=0.8, shrinkA=2, shrinkB=4),
    )
    ax2.annotate(
        r"$\mathbb{F}_{29}(5)$",
        xy=(5, 29), xytext=(3.10, 175),
        fontsize=7.2, color="#1E293B", ha="left", va="center",
        arrowprops=dict(arrowstyle="-", color="#64748B", lw=0.7, shrinkA=1, shrinkB=3.5),
    )
    ax2.annotate(
        r"$\mathbb{F}_{19}(5)$",
        xy=(5, 19), xytext=(3.10, 68),
        fontsize=7.2, color="#1E293B", ha="left", va="center",
        arrowprops=dict(arrowstyle="-", color="#64748B", lw=0.7, shrinkA=1, shrinkB=3.5),
    )
    ax2.annotate(
        r"$3\times 5\,/\,\mathrm{GF}(16)$",
        xy=(5, 16), xytext=(12.2, 11.2),
        fontsize=7.5, color=NAVY, fontweight="medium", ha="left", va="center",
        arrowprops=dict(arrowstyle="-", color=NAVY, lw=0.8, shrinkA=2, shrinkB=5),
    )
    ax2.annotate(
        r"$\mathbb{F}_{13}(4)$",
        xy=(4, 13), xytext=(3.10, 27.5),
        fontsize=7.2, color="#1E293B", ha="left", va="center",
        arrowprops=dict(arrowstyle="-", color="#64748B", lw=0.7, shrinkA=1, shrinkB=3.5),
    )

    # Open gap annotation cleanly centered inside shaded region at large n
    ax2.text(
        245, 12800,
        "Open gap:\n" + r"$\Omega(n^{4/3})$ to $O(n^2)$",
        fontsize=7.8, color=NAVY, fontweight="semibold", ha="center", va="center",
        bbox=dict(boxstyle="round,pad=0.26", facecolor="#FFFFFF",
                  edgecolor="#CBD5E1", alpha=0.93, lw=0.75),
        zorder=6,
    )

    ax2.set_title("(b) The " + r"$T_{3\times n}(1, 1, 2)$" + " Field-Size Gap (Log\u2013Log " + r"$q$ vs. $n$)",
                  fontweight="semibold", pad=10)
    ax2.set_xlabel(r"Number of grid columns $n$")
    ax2.set_ylabel(r"Field size $q$")
    ax2.set_xlim(2.8, 560.0)
    ax2.set_ylim(2.8, 1.3e6)
    ax2.grid(True, which="major", linestyle="-", color=GRID_COLOR, zorder=0)
    ax2.grid(True, which="minor", linestyle="-", color="#F1F5F9", linewidth=0.45, zorder=0)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    # Two clean, completely non-overlapping legends: curves upper-left, witnesses lower-right
    leg_curves = ax2.legend(
        handles=[h_ub, h_cond, h_lb, h_lb_as, h_lin],
        loc="upper left", frameon=True, facecolor="#FFFFFF",
        edgecolor="#CBD5E1", framealpha=0.95, borderpad=0.34,
        handlelength=1.8, fontsize=6.7, labelspacing=0.25,
    )
    ax2.add_artist(leg_curves)
    ax2.legend(
        handles=[h_star, h_sq, h_diam, h_circ],
        loc="lower right", frameon=True, facecolor="#FFFFFF",
        edgecolor="#CBD5E1", framealpha=0.95, borderpad=0.34,
        handlelength=1.4, fontsize=6.7, labelspacing=0.25,
    )

    pdf_path = OUT_DIR / "fig2_mh_lower_bound_landscape.pdf"
    png_path = OUT_DIR / "fig2_mh_lower_bound_landscape.png"
    fig.savefig(pdf_path, format="pdf", bbox_inches="tight", pad_inches=0.06)
    fig.savefig(png_path, format="png", dpi=300, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)
    print(f"Saved {pdf_path} and {png_path}")


if __name__ == "__main__":
    build_figure1()
    build_figure2()
