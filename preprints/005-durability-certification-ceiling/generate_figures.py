#!/usr/bin/env python3
"""Generate publication-grade Figure 1 and Figure 2 for Bet #2 manuscript."""
import json
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches

ROOT = Path(__file__).resolve().parent
with open(ROOT / "durability_ceiling_results.json") as f:
    RES = json.load(f)

plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "sans-serif",
    "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
    "axes.edgecolor": "#333333",
    "axes.linewidth": 0.9,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "axes.labelsize": 10.5,
    "axes.titlesize": 11.2,
    "legend.fontsize": 8.6,
})

# Colorblind-safe palette (Okabe-Ito inspired)
C_POD   = "#D55E00"  # vermilion
C_VAULT = "#0072B2"  # blue
C_FLEET = "#009E73"  # bluish green
C_REF   = "#4D4D4D"  # charcoal
C_WARN  = "#CC79A7"  # reddish purple
C_GOLD  = "#E69F00"  # orange/gold


def bisect(g, lo, hi):
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if g(mid) > 0:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


def make_fig1():
    ann = 365.25
    n, r, t = 14, 4, 5
    rs14 = RES["bet2_single_site"]["RS_14_10"]["24h"]
    ro3_nines = RES["data_only_rule_of_three"]["RS_14_10"]["ro3_95_nines_all"]  # 4.242
    p8_nines = RES["paper8_parametric_reference"]["RS_14_10"]["S5_diverse_24h_parallel"]  # 15.4657

    placements = [
        ("same_pod", "Same-Pod", C_POD, "o"),
        ("same_vault_cross_pod", "Same-Vault (Cross-Pod)", C_VAULT, "s"),
        ("fleet_cross_pod", "Fleet-Diverse (Cross-Pod)", C_FLEET, "^"),
    ]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.6, 5.1), gridspec_kw={"width_ratios": [1.08, 1.0]})
    fig.subplots_adjust(left=0.055, right=0.985, top=0.88, bottom=0.15, wspace=0.21)

    # ---------- Panel (a): Certification Ladder ----------
    # Assumed Nines Gap band above Rule-of-Three (4.24)
    ax1.axhspan(ro3_nines, p8_nines, color="#FFF3CD", alpha=0.50, zorder=0)
    ax1.axhline(ro3_nines, color="#B85D00", linestyle="--", linewidth=1.4, zorder=2)
    ax1.axhline(11.0, color="#666666", linestyle=":", linewidth=1.1, zorder=2)
    ax1.axhline(p8_nines, color="#222222", linestyle="-.", linewidth=1.2, zorder=2)

    x_labels = ["i.i.d. Zero-Loss\nBenchmark", "Moment\nm=1", "Moment\nm=2", "Moment\nm=3",
                "Moment\nm=4", "Monotone\n(Thm 2B)", "Parametric\nBaseline"]
    xs = np.arange(len(x_labels))

    # Plot Data-Only point
    ax1.scatter([0], [ro3_nines], s=85, color="#B85D00", marker="D", zorder=6, edgecolors="white", linewidths=0.8)
    ax1.annotate(f"{ro3_nines:.2f}", (0, ro3_nines), xytext=(0, 9), textcoords="offset points",
                 ha="center", fontsize=8.8, fontweight="bold", color="#8A4500")

    # Plot Parametric Paper 8 point
    ax1.scatter([6], [p8_nines], s=105, color="#222222", marker="*", zorder=6)
    ax1.annotate(f"{p8_nines:.2f}", (6, p8_nines), xytext=(-2, -15), textcoords="offset points",
                 ha="center", fontsize=8.8, fontweight="bold", color="#222222")

    # Plot curves for m=1..4 and Thm 2B
    for pl_key, pl_label, col, mk in placements:
        rec = rs14[pl_key]
        lps = rec["exact_rational_lps"]
        y_m = [lps[f"m{m}"]["robust_nines"] for m in [1, 2, 3, 4]]
        ax1.plot([1, 2, 3, 4], y_m, color=col, marker=mk, markersize=6.8, linewidth=2.0,
                 label=pl_label, zorder=5, markeredgecolor="white", markeredgewidth=0.6)

        # Compute exact Thm 2B ceiling
        S1 = rec["factorial_moments"]["S1"]["point"]
        S2 = rec["factorial_moments"]["S2"]["point"]
        rho = bisect(lambda x: sum(i * x**i for i in range(r + 1)) / sum(x**i for i in range(r + 1)) - S2 / S1, 0.0, 1.0)
        G1s = S1 / sum(rho**i for i in range(r + 1))
        nines_2b = -math.log10(G1s * (rho**r) * ann)
        emp_g5 = rec["empirical_tails"]["P_ge_5"]["point"]
        nines_emp = -math.log10(emp_g5 * ann)

        if pl_key == "fleet_cross_pod":
            ax1.plot([4, 5], [y_m[-1], nines_2b], color=col, linestyle="--", linewidth=1.6, zorder=4)
            ax1.scatter([5], [nines_2b], s=70, color=col, marker=mk, zorder=6, edgecolors="white", linewidths=0.7)
            ax1.annotate(f"{nines_2b:.2f} (cond.)", (5, nines_2b), xytext=(-8, 7),
                         textcoords="offset points", ha="center", fontsize=7.8, fontweight="bold", color=col)
        else:
            # Falsified Thm 2B: hollow marker + red X, plus virtual-placement 5-fail tick
            ax1.plot([4, 5], [y_m[-1], nines_2b], color=col, linestyle=":", linewidth=1.3, alpha=0.65, zorder=3)
            ax1.scatter([5], [nines_2b], s=85, facecolors="white", edgecolors=col, marker="X", linewidths=1.5, zorder=6)
            off_y = 8
            ax1.annotate(f"{nines_2b:.2f} (falsified!\nv-p: {nines_emp:.2f})",
                         (5, nines_2b), xytext=(2, off_y), textcoords="offset points",
                         ha="center", fontsize=7.4, color=col, fontweight="bold")

    # End-of-m4 value callouts
    ax1.annotate("5.45", (4, rs14["same_pod"]["exact_rational_lps"]["m4"]["robust_nines"]),
                 xytext=(-2, -13), textcoords="offset points", ha="center", fontsize=8.0, color=C_POD, fontweight="bold")
    ax1.annotate("8.38", (4, rs14["same_vault_cross_pod"]["exact_rational_lps"]["m4"]["robust_nines"]),
                 xytext=(0, -13), textcoords="offset points", ha="center", fontsize=8.0, color=C_VAULT, fontweight="bold")
    ax1.annotate("12.06", (4, rs14["fleet_cross_pod"]["exact_rational_lps"]["m4"]["robust_nines"]),
                 xytext=(-8, 7), textcoords="offset points", ha="center", fontsize=8.0, color=C_FLEET, fontweight="bold")

    # Region labels (placed in clean open whitespace)
    ax1.text(-0.32, 12.65, "Assumed Nines Gap\n(every nine > 4.24\nrequires an assumption)",
             fontsize=8.4, fontweight="bold", color="#7A4400",
             bbox=dict(boxstyle="round,pad=0.32", facecolor="#FFF8E1", edgecolor="#D4A017", alpha=0.95))
    ax1.text(-0.32, 11.22, "11-nine target", fontsize=8.0, color="#555555")
    ax1.text(2.68, 3.55, "Optimistic i.i.d. 95% CP benchmark (4.24)", fontsize=7.5, color="#8A4500")
    ax1.text(2.10, p8_nines + 0.35, "Parametric diverse-parallel (15.47 nines)", fontsize=8.0, color="#222222")

    ax1.set_xticks(xs)
    ax1.set_xticklabels(x_labels, fontsize=8.4)
    ax1.set_xlim(-0.5, 6.55)
    ax1.set_ylim(0.5, 17.1)
    ax1.set_ylabel("Certified Annualized Durability (Nines, $-\\log_{10}\\mathrm{ADLP}$)")
    ax1.set_title("(a) Certification Ladder for RS(14,10) (24h Repair)", fontweight="bold", pad=10, fontsize=10.8)
    ax1.grid(axis="y", alpha=0.25, linewidth=0.7)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.95, edgecolor="#CCCCCC")

    # ---------- Panel (b): Priced Bounded-Excitation Curves (Thm 2A) ----------
    ax2.axhspan(ro3_nines, p8_nines, color="#FFF3CD", alpha=0.45, zorder=0)
    ax2.axhline(ro3_nines, color="#B85D00", linestyle="--", linewidth=1.4, zorder=2)
    ax2.axhline(11.0, color="#666666", linestyle=":", linewidth=1.1, zorder=2)
    ax2.axhline(p8_nines, color="#222222", linestyle="-.", linewidth=1.2, zorder=2)

    kt_grid = np.logspace(0, 3, 500)
    for pl_key, pl_label, col, mk in placements:
        rec = rs14[pl_key]
        S1 = rec["factorial_moments"]["S1"]["point"]
        S2 = rec["factorial_moments"]["S2"]["point"]
        pW = rec["per_drive_p_W"]
        be = rec["bounded_excitation"]
        kt1 = be["tail_norm_ktilde1"]
        kt2 = be["tail_norm_ktilde2"]
        kmin = be["thm2A_cone_feasibility_floor_Kmin"]

        def eval_2a(kt_val):
            aj = [min(1.0, kt_val * (n - j) * pW / (j + 1)) for j in range(1, r + 1)]
            A = [math.prod(aj[j - 1:]) for j in range(1, t)] + [1.0]
            B1 = sum(1.0 / A[j - 1] for j in range(1, t + 1))
            B2 = sum((j - 1) / A[j - 1] for j in range(2, t + 1))
            S1_vn = B1 + (n - t)
            S2_vn = B2 + (n - t) * (n + t - 1) / 2.0
            if S2 / S1 <= B2 / B1:
                return -math.log10((S2 / B2) * ann)
            elif S2 / S1 <= S2_vn / S1_vn:
                c = (n + t - 1) / 2.0
                gt = (c * S1 - S2) / (c * B1 - B2)
                return -math.log10(gt * ann)
            return None

        feas_x, feas_y = [], []
        # Include exact left endpoint kmin + grid points >= kmin
        pts = sorted(set([kmin * 1.0002] + [float(x) for x in kt_grid if x >= kmin]))
        for kt in pts:
            yv = eval_2a(kt)
            if yv is not None:
                feas_x.append(kt)
                feas_y.append(yv)

        ax2.plot(feas_x, feas_y, color=col, linewidth=2.2, label=pl_label, zorder=5)

        y_kmin = feas_y[0]
        y_kt2 = eval_2a(kt2)
        ax2.scatter([kmin], [y_kmin], s=65, color=col, marker=mk, zorder=7, edgecolors="white", linewidths=0.8)
        ax2.scatter([kt2], [y_kt2], s=80, facecolors="white", edgecolors=col, marker="D", linewidths=1.8, zorder=7)

        # Connect cone floor K_min -> observed tail ktilde_2 with an arrow for pod and vault
        if pl_key in ("same_pod", "same_vault_cross_pod"):
            ax2.annotate("", xy=(kt2, y_kt2 + 0.14), xytext=(kmin, y_kmin + 0.14),
                         arrowprops=dict(arrowstyle="->", color=col, lw=1.3, ls="--", connectionstyle="arc3,rad=-0.18"),
                         zorder=6)

    # Clear, non-overlapping annotations on Panel (b) using exact TAIL-normalized ktilde & descriptive bootstrap support
    ax2.annotate(r"Same-pod: $\tilde{\kappa}_1=56.9 \to \tilde{\kappa}_2=290.5$" + "\n" + r"($K_{\min}=61.95$; $\kappa_2=3.40\kappa_1$, boot 1/2000)",
                 xy=(140, 8.0), xytext=(7.5, 4.85),
                 fontsize=7.6, fontweight="bold", color=C_POD,
                 bbox=dict(boxstyle="round,pad=0.28", facecolor="white", edgecolor=C_POD, alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color=C_POD, lw=1.1))

    ax2.annotate(r"Same-vault: $\tilde{\kappa}_1=6.61 \to \tilde{\kappa}_2=36.4$" + "\n" + r"($K_{\min}=6.68$; $\kappa_2=3.67\kappa_1$, boot 0/2000)",
                 xy=(16.5, 11.75), xytext=(22, 13.05),
                 fontsize=7.6, fontweight="bold", color=C_VAULT,
                 bbox=dict(boxstyle="round,pad=0.28", facecolor="white", edgecolor=C_VAULT, alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color=C_VAULT, lw=1.1))

    ax2.annotate(r"Fleet-diverse: $\tilde{\kappa}_1=1.28$, $\kappa_2=0.81\kappa_1$ (boot 2000/2000)",
                 xy=(1.56, 15.30), xytext=(3.1, 15.95),
                 fontsize=7.6, fontweight="bold", color=C_FLEET,
                 arrowprops=dict(arrowstyle="->", color=C_FLEET, lw=1.1))

    ax2.text(1.16, 1.50, "Slope: $-(r-1) = -3$ nines/decade of $\\tilde{\\kappa}$\nCurves start at cone floor $K_{\\min}$ (smaller $\\tilde{\\kappa}$ refuted by $S_1, S_2$)",
             fontsize=7.7, color="#333333",
             bbox=dict(boxstyle="round,pad=0.28", facecolor="#F8F9FA", edgecolor="#CCCCCC"))

    # Marker legend handles placed in open middle-left whitespace
    h_k1 = plt.Line2D([0], [0], marker="o", color="#555555", linestyle="None", markersize=6.5, label=r"Thm 2A cone floor $K_{\min}$ (from $S_1,S_2$)")
    h_k2 = plt.Line2D([0], [0], marker="D", markerfacecolor="white", markeredgecolor="#555555", markeredgewidth=1.6,
                      linestyle="None", markersize=6.5, label=r"Observed tail $\tilde{\kappa}_2 = 3\kappa_2$")
    ax2.legend(handles=[h_k1, h_k2], loc="center left", bbox_to_anchor=(0.01, 0.54), frameon=True, framealpha=0.95, edgecolor="#CCCCCC")

    ax2.set_xscale("log")
    ax2.set_xlim(1.0, 1000.0)
    ax2.set_ylim(0.5, 17.1)
    ax2.set_xlabel(r"Assumed Tail-Normalized Excitation Cap $\tilde{\kappa}$ (log scale)")
    ax2.set_title(r"(b) Priced Excitation Ceilings (Thm 2A) & Falsification", fontweight="bold", pad=10, fontsize=10.8)
    ax2.grid(True, which="major", alpha=0.25, linewidth=0.7)

    fig.savefig(ROOT / "fig1_durability_certification_ladder.pdf")
    fig.savefig(ROOT / "fig1_durability_certification_ladder.png", dpi=240)
    plt.close(fig)
    print("Saved fig1_durability_certification_ladder.{pdf,png}")


def make_fig2():
    emr = RES["bonus_cross_pollination_1_epsilon_mr"]
    census = emr["exact_core_census"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.6, 4.9), gridspec_kw={"width_ratios": [1.05, 1.0]})
    fig.subplots_adjust(left=0.06, right=0.985, top=0.87, bottom=0.17, wspace=0.22)

    # ---------- Panel (a): Real Backblaze Multi-DC Durability Comparison ----------
    scenarios = [
        (r"$T_{5\times 8}(1,1,1)$" + "\nCross-Pod",
         emr["T5x8_1_1_1"]["T5x8_cross_pod_per_site"]["models"]["T_5x8_1_1_1_gf256_thm3d_product"]["true_mr_nines_1out"],
         emr["T5x8_1_1_1"]["T5x8_cross_pod_per_site"]["models"]["T_5x8_1_1_1_gf256_thm3d_product"]["nearmr_nines_1out"],
         emr["T5x8_1_1_1"]["T5x8_cross_pod_per_site"]["models"]["T_5x8_1_1_1_gf256_random_20x"]["nearmr_nines_1out"],
         "0 gap\n(exact)"),
        (r"$T_{5\times 8}(1,1,1)$" + "\nSame-Pod",
         emr["T5x8_1_1_1"]["T5x8_same_pod_per_site"]["models"]["T_5x8_1_1_1_gf256_thm3d_product"]["true_mr_nines_1out"],
         emr["T5x8_1_1_1"]["T5x8_same_pod_per_site"]["models"]["T_5x8_1_1_1_gf256_thm3d_product"]["nearmr_nines_1out"],
         emr["T5x8_1_1_1"]["T5x8_same_pod_per_site"]["models"]["T_5x8_1_1_1_gf256_random_20x"]["nearmr_nines_1out"],
         "0 gap\n(exact)"),
        (r"$T_{3\times 20}(1,1,2)$" + "\nCross-Pod",
         emr["T3x20_1_1_2"]["T3x20_cross_pod_per_site"]["models"]["T_3x20_1_1_2_gf256_best_ext"]["combined_outage_plus_3up"]["true_mr_nines"],
         emr["T3x20_1_1_2"]["T3x20_cross_pod_per_site"]["models"]["T_3x20_1_1_2_gf256_best_ext"]["combined_outage_plus_3up"]["nearmr_nines"],
         emr["T3x20_1_1_2"]["T3x20_cross_pod_per_site"]["models"]["T_3x20_1_1_2_gf256_random_20x"]["combined_outage_plus_3up"]["nearmr_nines"],
         "<5e-5\ngap"),
        (r"$T_{3\times 20}(1,1,2)$" + "\nSame-Pod",
         emr["T3x20_1_1_2"]["T3x20_same_pod_per_site"]["models"]["T_3x20_1_1_2_gf256_best_ext"]["combined_outage_plus_3up"]["true_mr_nines"],
         emr["T3x20_1_1_2"]["T3x20_same_pod_per_site"]["models"]["T_3x20_1_1_2_gf256_best_ext"]["combined_outage_plus_3up"]["nearmr_nines"],
         emr["T3x20_1_1_2"]["T3x20_same_pod_per_site"]["models"]["T_3x20_1_1_2_gf256_random_20x"]["combined_outage_plus_3up"]["nearmr_nines"],
         "<2e-6\ngap"),
    ]

    x = np.arange(len(scenarios))
    w = 0.255
    mr_vals = [s[1] for s in scenarios]
    st_vals = [s[2] for s in scenarios]
    rn_vals = [s[3] for s in scenarios]

    b1 = ax1.bar(x - w, mr_vals, width=w, color=C_VAULT, label="Ideal MR (GF(512) / GF(4096) ref.)", edgecolor="white", linewidth=0.7)
    b2 = ax1.bar(x,     st_vals, width=w, color=C_FLEET, label=r"Structured GF(256) (Thm 3D prod. / $U_{17}$-ext)", edgecolor="white", linewidth=0.7)
    b3 = ax1.bar(x + w, rn_vals, width=w, color=C_POD,   label="Random GF(256) (20-trial mean)", edgecolor="white", linewidth=0.7)

    for i, (lbl, v_mr, v_st, v_rn, gap_lbl) in enumerate(scenarios):
        gap_rn = v_mr - v_rn
        ax1.text(x[i] - w - 0.02, v_mr + 0.14, f"{v_mr:.2f}", ha="center", va="bottom", fontsize=7.6, color=C_VAULT, fontweight="bold")
        ax1.text(x[i],            v_st + 0.28, gap_lbl, ha="center", va="bottom", fontsize=7.0, color="#006B4F", fontweight="bold")
        ax1.text(x[i] + w + 0.03, v_rn + 0.14, f"-{gap_rn:.3f}", ha="center", va="bottom", fontsize=7.5, color=C_POD, fontweight="bold")

    ax1.set_xticks(x)
    ax1.set_xticklabels([s[0] for s in scenarios], fontsize=9.0)
    ax1.set_ylim(5.0, 13.5)
    ax1.set_ylabel("Annualized Multi-DC Durability (Nines, 72h Outage)")
    ax1.set_title(r"(a) Backblaze Multi-DC Durability: $\epsilon$-MR vs. Ideal MR", fontweight="bold", pad=10, fontsize=10.8)
    ax1.grid(axis="y", alpha=0.25, linewidth=0.7)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="#CCCCCC")

    # ---------- Panel (b): Singular (Deficit) Fractions by Pattern Family ----------
    # Compare Random GF(256) vs Structured GF(256) on critical small patterns
    cats = [
        r"$T_{5\times 8}$" + "\n4-cycle",
        r"$T_{5\times 8}$" + "\n6-cycle",
        r"$T_{3\times 20}$" + "\n1-site+(3,0)",
        r"$T_{3\times 20}$" + "\nB1 (w=6)",
        r"$T_{3\times 20}$" + "\nC1 (w=6)",
        r"$T_{3\times 20}$" + "\n1-site+(2,2)",
    ]
    def frac(model, key):
        num, den = census[model][key]
        return 100.0 * num / den  # percentage

    rand_pct = [
        frac("T_5x8_1_1_1_gf256_random_20x", "cyc4"),
        frac("T_5x8_1_1_1_gf256_random_20x", "cyc6"),
        frac("T_3x20_1_1_2_gf256_random_20x", "site1_plus_3_0"),
        frac("T_3x20_1_1_2_gf256_random_20x", "B1_w6"),
        frac("T_3x20_1_1_2_gf256_random_20x", "C1_w6"),
        frac("T_3x20_1_1_2_gf256_random_20x", "site1_plus_2_2"),
    ]
    struct_pct = [
        frac("T_5x8_1_1_1_gf256_thm3d_product", "cyc4"),
        frac("T_5x8_1_1_1_gf256_thm3d_product", "cyc6"),
        frac("T_3x20_1_1_2_gf256_best_ext", "site1_plus_3_0"),
        frac("T_3x20_1_1_2_gf256_best_ext", "B1_w6"),
        frac("T_3x20_1_1_2_gf256_best_ext", "C1_w6"),
        frac("T_3x20_1_1_2_gf256_best_ext", "site1_plus_2_2"),
    ]

    x2 = np.arange(len(cats))
    w2 = 0.34
    ax2.bar(x2 - w2 / 2, rand_pct, width=w2, color=C_POD, alpha=0.90, label="Random GF(256)", edgecolor="white", linewidth=0.7)
    ax2.bar(x2 + w2 / 2, struct_pct, width=w2, color=C_FLEET, alpha=0.95, label="Structured GF(256)", edgecolor="white", linewidth=0.7)

    for i, (rp, sp) in enumerate(zip(rand_pct, struct_pct)):
        ax2.text(x2[i] - w2 / 2, rp + 0.015, f"{rp:.2f}%", ha="center", va="bottom", fontsize=7.6, color=C_POD, fontweight="bold")
        if sp == 0.0:
            ax2.text(x2[i] + w2 / 2 + 0.04, 0.016, "0.00%\n(EXACT)", ha="center", va="bottom", fontsize=7.0, color="#006B4F", fontweight="bold")
        else:
            ax2.text(x2[i] + w2 / 2, sp + 0.015, f"{sp:.2f}%", ha="center", va="bottom", fontsize=7.6, color="#006B4F", fontweight="bold")

    ax2.axvline(1.5, color="#999999", linestyle="--", linewidth=1.0)
    ax2.text(0.5, 0.655, r"$h=1$ Grid ($T_{5\times 8}$)", ha="center", fontsize=8.8, fontweight="bold", color="#333333")
    ax2.text(3.5, 0.655, r"$h=2$ Grid ($T_{3\times 20}$)", ha="center", fontsize=8.8, fontweight="bold", color="#333333")

    ax2.set_xticks(x2)
    ax2.set_xticklabels(cats, fontsize=8.3)
    ax2.set_ylim(0.0, 0.72)
    ax2.set_ylabel("Singular (Deficit) Pattern Fraction (%)")
    ax2.set_title("(b) Exact Deficit Census Across Dominant Erasure Cores", fontweight="bold", pad=10)
    ax2.grid(axis="y", alpha=0.25, linewidth=0.7)
    ax2.legend(loc="upper right", bbox_to_anchor=(0.99, 0.90), frameon=True, framealpha=0.95, edgecolor="#CCCCCC")

    fig.savefig(ROOT / "fig2_epsilon_mr_zero_gap.pdf")
    fig.savefig(ROOT / "fig2_epsilon_mr_zero_gap.png", dpi=240)
    plt.close(fig)
    print("Saved fig2_epsilon_mr_zero_gap.{pdf,png}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
