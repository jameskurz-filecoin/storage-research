#!/usr/bin/env python3
"""
Generate 2 publication-grade vector PDF figures directly from verified JSON receipts:
  - fig1_durability_uber_scaling.pdf
  - fig2_codec_and_density_tradeoffs.pdf

Typography & PDF hygiene:
  - pdf.fonttype = 42 (TrueType; 0 Type 3 fonts)
  - STIXGeneral serif + STIX mathtext
  - Colorblind-safe Okabe-Ito palette
"""
import json
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

SRC_DIR = Path(__file__).resolve().parent
OUT_DIR = Path(__file__).resolve().parent

hamr = json.loads((OUT_DIR / "cloud_format_hamr_receipt.json").read_text(encoding="utf-8"))
codec = json.loads((SRC_DIR / "pmds_codec_benchmark_receipt.json").read_text(encoding="utf-8"))

plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "serif",
    "font.serif": ["STIXGeneral", "DejaVu Serif", "Times New Roman"],
    "mathtext.fontset": "stix",
    "font.size": 9.2,
    "axes.titlesize": 10.2,
    "axes.labelsize": 9.2,
    "xtick.labelsize": 8.4,
    "ytick.labelsize": 8.4,
    "legend.fontsize": 7.6,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
})

# Colorblind-safe Okabe-Ito palette
C_BLUE   = "#0072B2"
C_TEAL   = "#009E73"
C_VERM   = "#D55E00"
C_AMBER  = "#E69F00"
C_PURPLE = "#CC79A7"
C_SLATE  = "#5D6D7E"
C_SKY    = "#56B4E9"

# ============================================================================
# FIGURE 1: 50-Digit Certified Durability Nines vs. Raw Media UBER
# ============================================================================
dur = hamr["durability_50digit_certified"]

def extract_series(code_key: str, fleet_key: str):
    rows = dur[code_key][fleet_key]
    x = [np.log10(r["uber"]) for r in rows]
    y = [r["nines_certified_lower"] for r in rows]
    return np.array(x), np.array(y)

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.05), sharey=True)

xticks_log = [-15, -12, -11, -10, -9, -8, -7]
xtick_labels = [r"$10^{-15}$", r"$10^{-12}$", r"$10^{-11}$", r"$10^{-10}$",
                r"$10^{-9}$", r"$10^{-8}$", r"$10^{-7}$"]

# --- Panel (a): [14, 10] Stripe Family (Batch-Diverse Placement) ---
x, y_pmds2 = extract_series("PMDS_16x14_r4_h2", "forge_diverse_30tb_14d_scrub")
_, y_pmds1 = extract_series("PMDS_16x14_r4_h1", "forge_diverse_30tb_14d_scrub")
_, y_sec1m = extract_series("RS_14_10_sector_4K_1MiB_eq", "forge_diverse_30tb_14d_scrub")
_, y_sec10 = extract_series("RS_14_10_sector_4K", "forge_diverse_30tb_14d_scrub")
_, y_chunk = extract_series("RS_14_10_chunk_1MiB", "forge_diverse_30tb_14d_scrub")

ax1.axvspan(-10.15, -8.85, color=C_SKY, alpha=0.11, zorder=0)
ax1.axhline(12.0, color="#444444", linestyle=":", linewidth=1.1, zorder=1)
ax1.text(-14.85, 12.18, "12-nine cloud SLA threshold", fontsize=7.3, color="#444444", style="italic")

ax1.plot(x, y_pmds2, color=C_BLUE, marker="o", markersize=5.2, linewidth=2.2,
         label=r"GF(256) PMDS(16,14,4,2) ($h=2$, $-1.25\%$ rate)", zorder=5)
ax1.plot(x, y_pmds1, color=C_TEAL, marker="s", markersize=4.4, linewidth=1.6, linestyle="--",
         label=r"GF(256) PMDS(16,14,4,1) ($h=1$, $-0.63\%$ rate)", zorder=4)
ax1.plot(x, y_sec1m, color=C_AMBER, marker="^", markersize=4.8, linewidth=1.6, linestyle="-.",
         label=r"RS[14,10] 4 KiB sector, 1 MiB (26 rows; unbatched)", zorder=3)
ax1.plot(x, y_sec10, color=C_PURPLE, marker="v", markersize=4.4, linewidth=1.5, linestyle=":",
         label=r"RS[14,10] 4 KiB sector, 10 MiB (256 rows; unbatched)", zorder=3)
ax1.plot(x, y_chunk, color=C_VERM, marker="D", markersize=4.8, linewidth=2.0,
         label=r"RS[14,10] 1 MiB production chunk (10 MiB stripe)", zorder=4)

# Annotate exact verified rescue at UBER = 10^-9 (13.7081 - 5.5833 = 8.1248 -> +8.12)
ax1.annotate("", xy=(-9.0, 13.71), xytext=(-9.0, 5.58),
             arrowprops=dict(arrowstyle="<->", color=C_VERM, lw=1.35, shrinkA=3, shrinkB=3))
ax1.text(-8.82, 8.2, "+8.12 nines\n(13.71 vs 5.58)", ha="left", va="center",
         fontsize=7.3, fontweight="bold", color=C_VERM,
         bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor=C_VERM, alpha=0.95, lw=0.7))

ax1.annotate("13.71 (2-dec.)\n(13.47 @ $10^{-8}$)", xy=(-9.0, 13.71), xytext=(-12.3, 14.35),
             fontsize=7.5, fontweight="bold", color=C_BLUE,
             arrowprops=dict(arrowstyle="->", color=C_BLUE, lw=0.9))

ax1.annotate("12.31 (+1.40 gap)", xy=(-9.0, 12.31), xytext=(-13.8, 10.65),
             fontsize=7.2, fontweight="bold", color="#8A5A00",
             bbox=dict(boxstyle="round,pad=0.18", facecolor="white", edgecolor="none", alpha=0.85),
             arrowprops=dict(arrowstyle="->", color=C_AMBER, lw=0.9))

ax1.text(-9.5, 0.55, "Target\nwindow", ha="center", va="bottom", fontsize=7.2, color="#1B5E8A", fontweight="bold")

ax1.set_xticks(xticks_log)
ax1.set_xticklabels(xtick_labels)
ax1.set_xlim(-15.3, -6.7)
ax1.set_ylim(-0.3, 15.6)
ax1.set_xlabel("Raw Single-Drive Media UBER (bits$^{-1}$)")
ax1.set_ylabel(r"Model-Conditional Durability Nines ($-\log_{10}\mathrm{ADLP}_{\mathrm{hi}}$)")
ax1.set_title(r"(a) $[14,10]$ Stripe Family (30 TB Drive, Batch-Diverse)", fontweight="bold", pad=7)
ax1.legend(loc="lower left", frameon=True, framealpha=0.94, edgecolor="#CCCCCC")

# --- Panel (b): Wide-Stripe [20, 16] Diverse & Correlated Fleet Ceiling ---
_, y20_pmds = extract_series("PMDS_8x20_r4_h2", "forge_diverse_30tb_14d_scrub")
_, y20_sec1 = extract_series("RS_20_16_sector_4K_1MiB_eq", "forge_diverse_30tb_14d_scrub")
_, y20_chk  = extract_series("RS_20_16_chunk_1MiB", "forge_diverse_30tb_14d_scrub")
_, y14_pmds_cor = extract_series("PMDS_16x14_r4_h2", "correlated_estiba_tremor_30tb_14d_scrub")
_, y14_chk_cor  = extract_series("RS_14_10_chunk_1MiB", "correlated_estiba_tremor_30tb_14d_scrub")

ax2.axvspan(-10.15, -8.85, color=C_SKY, alpha=0.11, zorder=0)
ax2.axhline(12.0, color="#444444", linestyle=":", linewidth=1.1, zorder=1)

ax2.plot(x, y20_pmds, color=C_BLUE, marker="o", markersize=5.0, linewidth=2.1,
         label=r"PMDS(8,20,4,2) diverse ($h=2$, $-1.56\%$ rate)", zorder=5)
ax2.plot(x, y20_sec1, color=C_AMBER, marker="^", markersize=4.6, linewidth=1.6, linestyle="-.",
         label=r"RS[20,16] 4 KiB sector, 1 MiB (16 rows)", zorder=3)
ax2.plot(x, y20_chk, color=C_VERM, marker="D", markersize=4.6, linewidth=1.9,
         label=r"RS[20,16] 1 MiB chunk (16 MiB stripe)", zorder=4)
ax2.plot(x, y14_pmds_cor, color=C_SLATE, marker="s", markersize=4.5, linewidth=1.8, linestyle="--",
         label=r"PMDS(16,14,4,2) correlated fleet ($\hat{\sigma}=0.507$, $\mathrm{IRR}=3.59$)", zorder=4)
ax2.plot(x, y14_chk_cor, color=C_PURPLE, marker="x", markersize=5.0, linewidth=1.4, linestyle=":",
         label=r"RS[14,10] 1 MiB chunk, correlated fleet", zorder=3)

ax2.annotate("12.84 (2-dec.)\n(12.66 @ $10^{-8}$)", xy=(-9.0, 12.84), xytext=(-12.15, 14.0),
             fontsize=7.5, fontweight="bold", color=C_BLUE,
             arrowprops=dict(arrowstyle="->", color=C_BLUE, lw=0.9))

ax2.annotate("Correlated ceiling:\n10.44 @ $10^{-9}$ (2-dec.)", xy=(-9.0, 10.44), xytext=(-14.7, 7.6),
             fontsize=7.3, fontweight="bold", color=C_SLATE,
             arrowprops=dict(arrowstyle="->", color=C_SLATE, lw=0.9))

ax2.annotate("4.72 @ $10^{-9}$", xy=(-9.0, 4.72), xytext=(-8.55, 5.8),
             fontsize=7.3, color=C_VERM, fontweight="bold",
             bbox=dict(boxstyle="round,pad=0.18", facecolor="white", edgecolor="none", alpha=0.85),
             arrowprops=dict(arrowstyle="->", color=C_VERM, lw=0.9))

ax2.set_xticks(xticks_log)
ax2.set_xticklabels(xtick_labels)
ax2.set_xlim(-15.3, -6.7)
ax2.set_xlabel("Raw Single-Drive Media UBER (bits$^{-1}$)")
ax2.set_title(r"(b) Wide-Stripe $[20,16]$ & Correlated Fleet Ceiling", fontweight="bold", pad=7)
ax2.legend(loc="lower left", frameon=True, framealpha=0.94, edgecolor="#CCCCCC")

plt.tight_layout(w_pad=1.6)
fig.savefig(OUT_DIR / "fig1_durability_uber_scaling.pdf", bbox_inches="tight")
plt.close(fig)

# ============================================================================
# FIGURE 2: C11 NEON SIMD Codec Throughput & Modeled Net CMR Capacity Trade-Offs
# ============================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 3.95), gridspec_kw={"width_ratios": [1.12, 1.0]})

# --- Panel (a): Bare-Metal C11 ARM64 NEON PMDS Codec Throughput ---
presets = codec["presets"]
p_labels = [
    "16x14\n$r=4,h=2$\n(1.25%)",
    "16x14\n$r=4,h=1$\n(0.63%)",
    "16x16\n$r=4,h=2$\n(1.04%)",
    "8x20\n$r=4,h=2$\n(1.56%)",
    "16x12\n$r=3,h=2$\n(1.39%)",
]
enc_mt  = [p["enc_mt_gbs"] for p in presets]
loc_1t  = [p["local_1sec_read_1t_gbs"] for p in presets]
enc_1t  = [p["enc_1t_gbs"] for p in presets]
mix_1t  = [p["mixed_global_1t_gbs"] for p in presets]
mix_us  = [p["mixed_4k_stripe_group_decode_us"] for p in presets]

x = np.arange(len(presets))
w = 0.21

b1 = ax1.bar(x - 1.5*w, enc_mt, w, color=C_BLUE, edgecolor="black", linewidth=0.55,
             label="10T bulk encode (64 KiB slots)")
b2 = ax1.bar(x - 0.5*w, loc_1t, w, color=C_TEAL, edgecolor="black", linewidth=0.55,
             label="1T local 1-sector repair read")
b3 = ax1.bar(x + 0.5*w, enc_1t, w, color=C_AMBER, edgecolor="black", linewidth=0.55,
             label="1T bulk encode")
b4 = ax1.bar(x + 1.5*w, mix_1t, w, color=C_VERM, edgecolor="black", linewidth=0.55,
             label="1T mixed $r$-drv+$h$-sec decode")

for i in range(len(presets)):
    ax1.text(x[i] - 1.5*w, enc_mt[i] + 1.0, f"{enc_mt[i]:.1f}", ha="center", va="bottom",
             fontsize=7.0, fontweight="bold", color=C_BLUE)
    ax1.text(x[i] - 0.5*w, loc_1t[i] + 1.0, f"{loc_1t[i]:.1f}", ha="center", va="bottom",
             fontsize=7.0, fontweight="bold", color=C_TEAL)
    ax1.text(x[i] + 1.5*w, mix_1t[i] + 1.1, f"{mix_us[i]:.0f}\u00b5s", ha="center", va="bottom",
             fontsize=6.5, color=C_VERM, rotation=90)

ax1.set_xticks(x)
ax1.set_xticklabels(p_labels, fontsize=7.8)
ax1.set_ylabel("Measured Throughput (GB/s)")
ax1.set_ylim(0, 80)
ax1.set_title("(a) C11 ARM64 NEON GF(256) PMDS Codec (Apple M4 Pro)", fontweight="bold", pad=7)
ax1.legend(loc="upper left", ncol=2, frameon=True, framealpha=0.94, edgecolor="#CCCCCC", fontsize=7.1)

# --- Panel (b): Proven Lever 1 Floor vs Modeled OEM-Conditional Net CMR Gain ---
nd = hamr["net_density_and_fab_multiplier"]
eol = {r["regime"]: r for r in hamr["oem_engineering_caveats"]["eol_thermal_nft_drift_sensitivity"]}

u_keys = ["UBER_1e-10", "UBER_1e-9", "UBER_1e-8"]
u_labels = [r"$10^{-10}$", r"$10^{-9}$ (target)", r"$10^{-8}$"]
xu = np.arange(len(u_keys))
wb = 0.24

l1_nom   = [nd[u]["nominal"]["net_lever1_only_16x14_pct"] for u in u_keys]
cons_cmr = [nd[u]["conservative"]["net_usable_drive_gain_cmr_16x14_pct"] for u in u_keys]
nom_cmr  = [nd[u]["nominal"]["net_usable_drive_gain_cmr_16x14_pct"] for u in u_keys]

ax2.axhline(3.0, color="#444444", linestyle=":", linewidth=1.1, zorder=1)
ax2.text(-0.44, 3.25, "+3.0% gate", ha="left", va="bottom", fontsize=7.2, color="#444444", style="italic")
ax2.axhline(0.0, color="#222222", linewidth=0.7, zorder=1)

ax2.bar(xu - wb, l1_nom, wb, color=C_SLATE, edgecolor="black", linewidth=0.55,
        label="Lever 1 only (+BCH, fixed BPI/TPI)")
ax2.bar(xu, cons_cmr, wb, color=C_TEAL, edgecolor="black", linewidth=0.55,
        label=r"Conservative modeled ($\alpha_{\mathrm{CMR}}=1.80$)")
ax2.bar(xu + wb, nom_cmr, wb, color=C_BLUE, edgecolor="black", linewidth=0.55,
        label=r"Nominal modeled ($\alpha_{\mathrm{CMR}}=1.35$)")

# Overlay 0.20 dB EOL drift reserve markers at UBER = 10^-9
cons_eol = eol["conservative"]["budgeted_0_2db_reserve_net_cmr_gain_pct"]
nom_eol  = eol["nominal"]["budgeted_0_2db_reserve_net_cmr_gain_pct"]
ax2.scatter([1.0, 1.0 + wb], [cons_eol, nom_eol], color=C_VERM, marker="D", s=34, zorder=6,
            edgecolor="white", linewidth=0.6, label=r"With 0.20 dB EOL drift reserve ($10^{-9}$)")

for i in range(len(u_keys)):
    ax2.text(xu[i] - wb, l1_nom[i] + 0.35, f"+{l1_nom[i]:.2f}%", ha="center", va="bottom",
             fontsize=6.9, color=C_SLATE)
    ax2.text(xu[i], cons_cmr[i] + 0.35, f"+{cons_cmr[i]:.2f}%", ha="center", va="bottom",
             fontsize=7.2, fontweight="bold", color=C_TEAL)
    ax2.text(xu[i] + wb, nom_cmr[i] + 0.35, f"+{nom_cmr[i]:.2f}%", ha="center", va="bottom",
             fontsize=7.2, fontweight="bold", color=C_BLUE)

ax2.annotate(f"+{cons_eol:.2f}%", xy=(1.0, cons_eol), xytext=(0.48, cons_eol + 0.5),
             fontsize=6.8, fontweight="bold", color=C_VERM,
             arrowprops=dict(arrowstyle="->", color=C_VERM, lw=0.75))
ax2.annotate(f"+{nom_eol:.2f}%", xy=(1.0 + wb, nom_eol), xytext=(1.55, nom_eol - 1.5),
             fontsize=6.8, fontweight="bold", color=C_VERM,
             arrowprops=dict(arrowstyle="->", color=C_VERM, lw=0.75))

ax2.text(0.02, -1.65, "Pure PPV w/o BCH: -0.54% to -0.50% (below 0%)",
         fontsize=6.9, color="#666666", style="italic")

ax2.set_xticks(xu)
ax2.set_xticklabels(u_labels, fontsize=8.3)
ax2.set_xlabel("Target Cloud-Format UBER")
ax2.set_ylabel("Net Usable CMR Gain vs. RS[14,10] (%)")
ax2.set_ylim(-2.2, 22.8)
ax2.set_title("(b) Net Usable CMR Gain (PMDS 16x14; OEM-Conditional)", fontweight="bold", pad=7)
ax2.legend(loc="upper left", frameon=True, framealpha=0.94, edgecolor="#CCCCCC", fontsize=7.0)

plt.tight_layout(w_pad=1.6)
fig.savefig(OUT_DIR / "fig2_codec_and_density_tradeoffs.pdf", bbox_inches="tight")
plt.close(fig)
print("Generated fig1_durability_uber_scaling.pdf and fig2_codec_and_density_tradeoffs.pdf")
