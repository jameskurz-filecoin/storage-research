#!/usr/bin/env python3
"""
Generate publication-grade STIXGeneral vector PDF figures (pdf.fonttype = 42, 0 Type 3 fonts)
for "Exact Key+Value Softmax Certificates: Sub-FP8 HBM Attention Paging with Deterministic
Error and Argmax Guarantees".
"""

import json
import math
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as mticker

# Import benchmark helpers to generate deterministic query-level scatter points for Fig 2A
import sys
OUT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, OUT_DIR)
import eval_certified_kv as eckv

# Strict publication styling: STIXGeneral, TrueType (Type 42), zero Type 3 fonts
plt.rcParams.update({
    "font.family": "STIXGeneral",
    "mathtext.fontset": "stix",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "axes.labelsize": 10.5,
    "axes.titlesize": 11.0,
    "xtick.labelsize": 9.2,
    "ytick.labelsize": 9.2,
    "legend.fontsize": 8.6,
    "axes.linewidth": 0.9,
    "grid.linewidth": 0.5,
    "grid.alpha": 0.35,
    "figure.dpi": 300,
})

# Colorblind-safe Okabe-Ito inspired palette
COLORS = {
    "sink_heavy": "#0072B2",   # deep blue
    "retrieval":  "#D55E00",   # vermilion
    "diffuse":    "#009E73",   # teal green
    "ref":        "#4D4D4D",   # dark gray
    "accent":     "#CC79A7",   # reddish purple
}
MARKERS = {
    "K3V3": "s",
    "K4V4": "o",
    "K5V4": "^",
    "K6V6": "D",
}
REGIME_LABELS = {
    "sink_heavy": r"Sink-Heavy ($\alpha=2.0$)",
    "retrieval":  r"Sparse Retrieval ($\alpha=1.65$)",
    "diffuse":    r"Diffuse / Broad ($\alpha=1.25$)",
}
BIT_LABELS = {
    "K3V3": "3+3b",
    "K4V4": "4+4b",
    "K5V4": "5+4b",
    "K6V6": "6+6b",
}


def make_fig1(data: dict):
    grid = data["long_context_benchmark"]["grid"]["n4096_d64"]
    bit_order = ["K3V3", "K4V4", "K5V4", "K6V6"]
    regimes = ["sink_heavy", "retrieval", "diffuse"]

    fig, axes = plt.subplots(1, 2, figsize=(10.2, 4.15), sharey=True)
    plt.subplots_adjust(left=0.075, right=0.985, top=0.86, bottom=0.14, wspace=0.08)

    for ax, tau_str, panel_title in [
        (axes[0], "0.05", r"(a) Tight Error Budget ($\tau = 0.05$, $n=4096$, $d=64$)"),
        (axes[1], "0.1",  r"(b) Moderate Error Budget ($\tau = 0.10$, $n=4096$, $d=64$)"),
    ]:
        # Shaded sub-FP8 certified region
        ax.axhspan(0, 100, color="#E8F4F8", alpha=0.55, zorder=0)
        ax.axhline(100.0, color=COLORS["ref"], linestyle="--", linewidth=1.15, zorder=1)
        ax.text(
            0.095, 102.5, "FP8-KV baseline (100%, uncertified)",
            fontsize=8.3, color=COLORS["ref"], ha="left", va="bottom",
            style="italic"
        )
        ax.text(
            98.0, 43.0, "Sub-FP8 Certified Region",
            fontsize=8.4, color="#1F5A7A", ha="right", va="bottom", fontweight="bold"
        )

        for reg in regimes:
            xs = [100.0 * grid[reg][bk]["by_tau"][tau_str]["mean_fetch_frac"] for bk in bit_order]
            ys = [100.0 * grid[reg][bk]["by_tau"][tau_str]["mean_hbm_ratio_vs_fp8"] for bk in bit_order]
            ax.plot(
                xs, ys,
                color=COLORS[reg], linewidth=1.8, alpha=0.88,
                label=REGIME_LABELS[reg], zorder=3
            )
            for bk, x, y in zip(bit_order, xs, ys):
                ax.scatter(
                    [x], [y],
                    color=COLORS[reg], marker=MARKERS[bk],
                    s=54, edgecolor="white", linewidth=0.7, zorder=4
                )

                # Careful non-overlapping direct labels
                dx, dy, ha = 0, 7, "center"
                if reg == "sink_heavy":
                    if bk == "K3V3":
                        dx, dy, ha = 6, 4, "left"
                    elif bk == "K4V4":
                        dx, dy, ha = 0, -11, "center"
                    elif bk == "K5V4":
                        dx, dy, ha = -6, -9, "right"
                    elif bk == "K6V6":
                        dx, dy, ha = 5, 6, "left"
                elif reg == "retrieval":
                    if bk == "K3V3":
                        dx, dy, ha = 6, 4, "left"
                    elif bk == "K4V4":
                        dx, dy, ha = 7, 5, "left"
                    elif bk == "K5V4":
                        dx, dy, ha = 5, 8, "left"
                    elif bk == "K6V6":
                        dx, dy, ha = 6, 5, "left"
                elif reg == "diffuse":
                    if bk == "K3V3":
                        dx, dy, ha = -7, -9, "right"
                    elif bk == "K4V4":
                        dx, dy, ha = -7, 6, "right"
                    elif bk == "K5V4":
                        dx, dy, ha = -7, 6, "right"
                    elif bk == "K6V6":
                        dx, dy, ha = 6, 5, "left"

                # Keep labels inside axes bounds
                if y <= 212:
                    ax.annotate(
                        BIT_LABELS[bk],
                        xy=(x, y),
                        xytext=(dx, dy),
                        textcoords="offset points",
                        fontsize=7.6,
                        color=COLORS[reg],
                        ha=ha,
                        va="center",
                        fontweight="bold" if bk in ("K4V4", "K5V4") else "normal",
                    )

        ax.set_xscale("log")
        ax.set_xlim(0.06, 125.0)
        ax.set_ylim(38.0, 218.0)
        ax.xaxis.set_major_formatter(mticker.FuncFormatter(lambda v, _: f"{v:g}%"))
        ax.set_xlabel(r"Certified Cold-Fetch Fraction $|S|/n$ (%, log scale)")
        ax.set_title(panel_title, pad=8)
        ax.grid(True, which="major", linestyle="-", alpha=0.35)
        ax.grid(True, which="minor", linestyle=":", alpha=0.2)
        ax.spines["top"].set_visible(False)
        ax.spines["right"].set_visible(False)

    axes[0].set_ylabel("Total HBM Footprint (% of FP8-KV)")

    # Unified top legend (regimes + bitwidth markers)
    handles_reg, labels_reg = axes[0].get_legend_handles_labels()
    marker_handles = [
        plt.Line2D([0], [0], marker=MARKERS[bk], color="none", markerfacecolor="#333333",
                   markeredgecolor="white", markersize=6.5, label=BIT_LABELS[bk])
        for bk in bit_order
    ]
    fig.legend(
        handles_reg + marker_handles,
        labels_reg + [BIT_LABELS[bk] for bk in bit_order],
        loc="upper center",
        bbox_to_anchor=(0.53, 0.995),
        ncol=7,
        frameon=False,
        columnspacing=1.1,
        handletextpad=0.4,
    )

    out_path = os.path.join(OUT_DIR, "fig1_hbm_vs_fp8_pareto.pdf")
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote {out_path}")


def make_fig2(data: dict):
    # Generate deterministic query-level scatter for Panel A (n=1024, d=64, 3 regimes, K4V4 & K5V4 across fetch levels)
    rng = np.random.default_rng(20261299)
    n_sc, d_sc = 1024, 64
    scatter_pts = {"sink_heavy": [], "retrieval": [], "diffuse": []}
    spec_vs_tri = []

    for reg in ["sink_heavy", "retrieval", "diffuse"]:
        for _ in range(12):
            q, K, V = eckv.generate_calibrated_head(rng, n_sc, d_sc, reg)
            s_true = (K @ q) / math.sqrt(d_sc)
            w_true = np.exp(s_true - float(np.max(s_true)))
            y_true = (w_true / np.sum(w_true)) @ V

            for b_k, b_v in [(4, 4), (5, 4)]:
                R_k = float(np.max(np.abs(K)))
                K_hat, _, k_cb = eckv.midpoint_quantize(K, b_k, R_k)
                gamma_i = (k_cb @ np.abs(q)) / math.sqrt(d_sc) + 1e-12
                s_hat = (K_hat @ q) / math.sqrt(d_sc)
                R_vc = float(np.max(np.abs(V)))
                V_hat, _, _ = eckv.midpoint_quantize(V, b_v, R_vc)
                e_i = np.linalg.norm(V - V_hat, axis=1) * (1.0 + 1e-3) + 1e-7

                s_ref = float(np.max(s_hat + gamma_i))
                a_init = np.exp(s_hat - gamma_i - s_ref)
                b_init = np.exp(s_hat + gamma_i - s_ref)
                w_exact = np.exp(s_true - s_ref)

                m_init = 0.5 * (a_init + b_init)
                h_init = 0.5 * (b_init - a_init)
                c_init = (m_init @ V_hat) / float(np.sum(m_init))
                sigma_init = h_init * np.linalg.norm(V_hat - c_init[None, :], axis=1) + b_init * e_i
                order = np.argsort(sigma_init)[::-1]

                for frac in [0.01, 0.03, 0.10, 0.25]:
                    m_cnt = int(round(frac * n_sc))
                    a = a_init.copy()
                    b = b_init.copy()
                    v_cur = V_hat.copy()
                    e_cur = e_i.copy()
                    fetched = order[:m_cnt]
                    a[fetched] = w_exact[fetched]
                    b[fetched] = w_exact[fetched]
                    v_cur[fetched] = V[fetched]
                    e_cur[fetched] = 0.0

                    # Compute both triangle and spectral on a subset for annotation
                    comp_spec = (frac == 0.03 and b_k == 4)
                    c, lam_tri, lam_spec, _, _ = eckv.theorem3_certificates(
                        a, b, v_cur, e_cur, compute_spec=comp_spec
                    )
                    act = float(np.linalg.norm(y_true - c))
                    assert act <= lam_tri + 1e-11
                    if comp_spec:
                        assert act <= lam_spec + 1e-11
                        spec_vs_tri.append(lam_spec / max(lam_tri, 1e-12))
                    scatter_pts[reg].append((act, lam_tri))

    mean_spec_ratio = float(np.mean(spec_vs_tri))
    print(f"  Fig2A scatter points: {sum(len(v) for v in scatter_pts.values())}, 0 violations, mean lam_spec/lam_tri={mean_spec_ratio:.3f}")

    fig, axes = plt.subplots(1, 2, figsize=(10.2, 4.15))
    plt.subplots_adjust(left=0.075, right=0.985, top=0.87, bottom=0.14, wspace=0.22)

    # --- Panel A: Certificate Radius vs. True FP64 Error ---
    ax = axes[0]
    lo_xy, hi_xy = 1.5e-3, 1.5e0
    xx = np.logspace(math.log10(lo_xy), math.log10(hi_xy), 200)
    # Soundness forbidden zone below y=x
    ax.fill_between(xx, lo_xy, xx, color="#FDECEC", alpha=0.75, zorder=0)
    ax.plot(xx, xx, color="#B22222", linestyle="-", linewidth=1.2, zorder=2, label=r"Soundness boundary ($\lambda = \|y-c\|_2$)")
    ax.plot(xx, 3.0 * xx, color="#888888", linestyle="--", linewidth=0.9, zorder=1)
    ax.plot(xx, 10.0 * xx, color="#888888", linestyle=":", linewidth=0.9, zorder=1)

    for reg, mk in [("sink_heavy", "o"), ("retrieval", "^"), ("diffuse", "s")]:
        pts = np.array(scatter_pts[reg])
        ax.scatter(
            pts[:, 0], pts[:, 1],
            color=COLORS[reg], marker=mk, s=22, alpha=0.68,
            edgecolor="none", label=REGIME_LABELS[reg], zorder=3
        )

    ax.text(0.08, 0.0042, "Unsafe region\n(0 / 288 violations)", fontsize=8.3, color="#9A1B1B", ha="left", va="bottom", fontweight="bold")
    ax.text(0.22, 0.78, r"$3\times$", fontsize=8.3, color="#555555", rotation=36)
    ax.text(0.085, 1.05, r"$10\times$", fontsize=8.3, color="#555555", rotation=36)
    ax.text(
        0.0020, 0.72,
        f"Spectral $N_{{\\mathrm{{spec}}}}$ tightens $\\lambda$\nby {(1.0 - mean_spec_ratio)*100:.1f}% avg. vs. $N_{{\\mathrm{{tri}}}}$",
        fontsize=8.0, color="#222222",
        bbox=dict(boxstyle="round,pad=0.3", facecolor="white", edgecolor="#CCCCCC", alpha=0.92)
    )

    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(lo_xy, 0.6)
    ax.set_ylim(lo_xy, 1.8)
    ax.set_xlabel(r"True FP64 Softmax Error $\|y - c\|_2$")
    ax.set_ylabel(r"Sound $\ell_2$ Certificate Radius $\lambda_{\mathrm{tri}}$")
    ax.set_title(r"(a) Theorem 3 Soundness & Tightness ($n=1024, d=64$)", pad=8)
    ax.grid(True, which="major", linestyle="-", alpha=0.32)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    # --- Panel B: Partition-Free Exact Argmax Certification (Theorem 8) ---
    ax2 = axes[1]
    am = data["argmax_benchmark"]["by_regime"]
    fbs = [0.0, 0.005, 0.01, 0.02, 0.04, 0.08, 0.16]
    xs_pct = [100.0 * f for f in fbs]

    for reg in ["sink_heavy", "retrieval", "diffuse"]:
        y_k5 = [100.0 * am[reg]["K5V4"]["argmax_cert_rate_by_fetch"][str(f)] for f in fbs]
        y_k4 = [100.0 * am[reg]["K4V4"]["argmax_cert_rate_by_fetch"][str(f)] for f in fbs]
        ax2.plot(
            xs_pct, y_k5,
            color=COLORS[reg], linestyle="-", marker="^", markersize=5.5,
            linewidth=1.9, label=f"{REGIME_LABELS[reg]} (5+4b)" if reg == "sink_heavy" else None, zorder=4
        )
        ax2.plot(
            xs_pct, y_k4,
            color=COLORS[reg], linestyle="--", marker="o", markersize=4.8,
            linewidth=1.5, alpha=0.82, zorder=3
        )

    # Custom clean legend inside Panel B for line styles (5+4b vs 4+4b)
    style_handles = [
        plt.Line2D([0], [0], color="#333333", linestyle="-", marker="^", markersize=5.5, linewidth=1.8, label="5-bit K + 4-bit V"),
        plt.Line2D([0], [0], color="#333333", linestyle="--", marker="o", markersize=4.8, linewidth=1.5, label="4-bit K + 4-bit V"),
    ]
    ax2.legend(handles=style_handles, loc="lower right", frameon=True, facecolor="white", edgecolor="#DDDDDD", fontsize=8.4)

    # Callout annotation for 99.7% pruning & 0 violations (placed cleanly above curves)
    ax2.annotate(
        "99.7% competitors pruned\n(87.5% exact argmax @ 2% fetch)",
        xy=(2.0, 88.2), xytext=(3.8, 106.5),
        fontsize=7.9, color=COLORS["sink_heavy"], fontweight="bold",
        arrowprops=dict(arrowstyle="->", color=COLORS["sink_heavy"], lw=0.95, connectionstyle="arc3,rad=0.12"),
        ha="left", va="center"
    )
    ax2.text(
        15.6, 36.0, "0 / 1,680 argmax\nviolations",
        fontsize=8.0, color="#222222", ha="right", va="bottom",
        bbox=dict(boxstyle="round,pad=0.28", facecolor="#F4F9F4", edgecolor="#B5D6B5", alpha=0.92)
    )

    ax2.set_xlim(-0.4, 16.6)
    ax2.set_ylim(-3.0, 116.0)
    ax2.set_yticks([0, 20, 40, 60, 80, 100])
    ax2.xaxis.set_major_formatter(mticker.FuncFormatter(lambda v, _: f"{v:g}%"))
    ax2.yaxis.set_major_formatter(mticker.FuncFormatter(lambda v, _: f"{v:g}%"))
    ax2.set_xlabel(r"Cold-Fetch Fraction $|S|/n$ (%)")
    ax2.set_ylabel("Exact Argmax Certification Rate (%)")
    ax2.set_title(r"(b) Theorem 8 Exact Argmax Rate ($n=4096, V=256$)", pad=8)
    ax2.grid(True, linestyle="-", alpha=0.35)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    # Shared top legend for the 3 regimes
    reg_handles = [
        plt.Line2D([0], [0], color=COLORS[r], marker=m, markersize=5.8, linewidth=1.8, label=REGIME_LABELS[r])
        for r, m in [("sink_heavy", "o"), ("retrieval", "^"), ("diffuse", "s")]
    ]
    fig.legend(
        handles=reg_handles,
        loc="upper center",
        bbox_to_anchor=(0.52, 0.995),
        ncol=3,
        frameon=False,
        columnspacing=1.5,
    )

    out_path = os.path.join(OUT_DIR, "fig2_certificate_tightness_and_argmax.pdf")
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote {out_path}")


def main():
    with open(os.path.join(OUT_DIR, "certified_kv_results.json")) as f:
        data = json.load(f)
    make_fig1(data)
    make_fig2(data)


if __name__ == "__main__":
    main()
