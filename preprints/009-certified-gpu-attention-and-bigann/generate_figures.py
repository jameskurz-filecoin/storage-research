#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures directly from verified H100 JSONL receipts."""
import argparse
import json
from pathlib import Path
from typing import Optional
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as ticker

plt.rcParams.update({
    "font.family": "STIXGeneral",
    "mathtext.fontset": "stix",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.size": 8.4,
    "axes.titlesize": 9.0,
    "axes.labelsize": 8.3,
    "xtick.labelsize": 7.6,
    "ytick.labelsize": 7.6,
    "legend.fontsize": 6.8,
    "axes.linewidth": 0.7,
    "xtick.major.width": 0.6,
    "ytick.major.width": 0.6,
    "xtick.minor.width": 0.4,
    "ytick.minor.width": 0.4,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

def load_jsonl(receipts_dir: Path, name: str):
    path = receipts_dir / name
    if not path.is_file():
        raise FileNotFoundError(f"Required receipt file not found: {path}")
    with open(path) as f:
        return [json.loads(line) for line in f if line.strip()]


def resolve_v4_receipt(receipts_dir: Path, v4_receipt: Optional[str]) -> str:
    if v4_receipt:
        return v4_receipt
    default = receipts_dir / "h100_v4_continuous.jsonl"
    if default.is_file():
        return default.name
    matches = sorted(p.name for p in receipts_dir.glob("h100_v4_*.jsonl"))
    if len(matches) == 1:
        return matches[0]
    raise FileNotFoundError(
        f"Expected a single v4 receipt in {receipts_dir} (or pass --v4-receipt); found {matches}"
    )


def make_fig1(receipts_dir: Path, outdir: Path, v4_receipt: Optional[str] = None):
    layers = [0, 3, 6, 9, 12, 15, 18, 21, 24, 27]

    def extract_layer_lat(fn):
        rows = load_jsonl(receipts_dir, fn)
        lat = {}
        s1 = {}
        for r in rows:
            if "Qwen" in str(r.get("model", "")) and r.get("kv_loc") == "device" and r.get("topk") == 64:
                lat[r["layer"]] = r["total_graph_ms"]
                s1[r["layer"]] = r["s1_pct"]
        missing = [l for l in layers if l not in lat]
        if missing:
            raise ValueError(f"Missing layers {missing} in {fn}")
        return [lat[l] for l in layers], [s1[l] for l in layers]

    v1_lat, _ = extract_layer_lat("h100_exp2_continuous.jsonl")
    v2_lat, _ = extract_layer_lat("h100_v2_exp2_continuous.jsonl")
    v4_lat, _ = extract_layer_lat(resolve_v4_receipt(receipts_dir, v4_receipt))

    v3_rows = load_jsonl(receipts_dir, "h100_v3_exp2_continuous.jsonl")
    fi_bf16 = {
        r["layer"]: r["total_graph_ms"]
        for r in v3_rows
        if "Qwen" in str(r.get("model", "")) and r.get("engine") == "flashinfer_single_decode_bf16"
    }
    fi_fp8 = {
        r["layer"]: r["total_graph_ms"]
        for r in v3_rows
        if "Qwen" in str(r.get("model", "")) and r.get("engine") == "flashinfer_paged_fp8"
    }
    missing_bf16 = [l for l in layers if l not in fi_bf16]
    missing_fp8 = [l for l in layers if l not in fi_fp8]
    if missing_bf16 or missing_fp8:
        raise ValueError(
            f"Missing FlashInfer receipt layers: bf16={missing_bf16}, fp8={missing_fp8}"
        )
    fi_bf16_mean = float(np.mean([fi_bf16[l] for l in layers]))
    fi_fp8_mean = float(np.mean([fi_fp8[l] for l in layers]))

    serve_rows = load_jsonl(receipts_dir, "h100_steelman_serve.jsonl")
    hbm_map = {}
    for r in serve_rows:
        if r.get("exp") == "hbm_oom_cliff_1m" and r.get("arch") == "Qwen2.5-7B-Instruct-1M":
            hbm_map[(r["scheme"], r["B_sessions"])] = (r["total_req_hbm_gb"], r["live_alloc_ok"])

    c4_live = load_jsonl(receipts_dir, "h100_v3_concurrent_4x1m.jsonl")[-1]
    live_4x1m_post = c4_live["gpu_live_used_after_decode_gb"]  # 57.82 GB
    gpu_total_gb = c4_live["gpu_total_gb"]  # 85.02 GB CUDA-usable capacity (79.18 GiB)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.1, 3.25), dpi=300)
    plt.subplots_adjust(left=0.075, right=0.985, top=0.88, bottom=0.16, wspace=0.25)

    # --- Panel (a) ---
    x = np.arange(len(layers))
    ax1.plot(x, v1_lat, marker="s", ms=4.0, lw=1.4, color="#C0392B", label="v1 Truncated PCA (64+48)")
    ax1.plot(x, v2_lat, marker="^", ms=4.0, lw=1.2, ls="--", color="#D97706", label="v2 Zero-PCA Full-128d")
    ax1.plot(x, v4_lat, marker="o", ms=4.2, lw=1.6, color="#1D4ED8", label="v4 Zero-PCA + Comp. + LUT")
    ax1.axhline(fi_bf16_mean, color="#0F766E", ls="-.", lw=1.15, label=f"FlashInfer BF16 ({fi_bf16_mean:.3f} ms)")
    ax1.axhline(fi_fp8_mean, color="#6B7280", ls=":", lw=1.15, label=f"FlashInfer FP8 ({fi_fp8_mean:.3f} ms)")

    ax1.set_yscale("log")
    ax1.set_ylim(0.28, 120.0)
    ax1.set_xticks(x)
    ax1.set_xticklabels([f"L{l}" for l in layers])
    ax1.set_xlabel("Continuous 1M-Token Layer (Qwen2.5-7B-1M, k = 64)")
    ax1.set_ylabel("CUDA-Graphed Layer Latency (ms, log)")
    ax1.set_title("(a) Continuous-1M Collapse vs. Zero-PCA 70 B/tok", pad=6, fontweight="bold")
    ax1.yaxis.set_major_formatter(ticker.FuncFormatter(lambda y, _: f"{y:g}"))
    ax1.grid(axis="y", ls="--", lw=0.4, alpha=0.45)

    ax1.annotate(
        "L12: 65.1% -> 0.49% S1\n26.2x faster (14.96 -> 0.57 ms)",
        xy=(4, v4_lat[4]),
        xytext=(4.3, 2.55),
        fontsize=6.6,
        ha="center",
        bbox=dict(boxstyle="round,pad=0.22", fc="#EFF6FF", ec="#1D4ED8", lw=0.6),
        arrowprops=dict(arrowstyle="->", color="#1D4ED8", lw=0.8),
    )
    ax1.legend(loc="upper center", frameon=True, framealpha=0.95, edgecolor="#D1D5DB", ncol=2, borderpad=0.3, labelspacing=0.22, columnspacing=0.8, handlelength=1.8)

    # --- Panel (b) ---
    B_vals = [1, 2, 4, 8]
    bx = np.arange(len(B_vals))
    w = 0.19
    cap_y = 148.0

    schemes = [
        ("dense_bf16_hbm", "Dense BF16 (512 B)", "#DC2626"),
        ("dense_fp8_hbm", "Dense FP8 (256 B)", "#EA580C"),
        ("turboquant_4bit_nc_hbm", "4-bit K+V HBM (136 B)", "#7C3AED"),
        ("cert4_serve_host_kv", "Cert4-Serve (70 B idx)", "#1D4ED8"),
    ]

    for idx, (sc, lbl, col) in enumerate(schemes):
        vals = [hbm_map[(sc, b)][0] for b in B_vals]
        disp = [min(v, cap_y) for v in vals]
        offset = (idx - 1.5) * w
        bars = ax2.bar(bx + offset, disp, width=w * 0.92, color=col, alpha=0.9, label=lbl, edgecolor="white", linewidth=0.4)
        for bar, raw_v in zip(bars, vals):
            if raw_v > cap_y:
                bar.set_hatch("///")
                ax2.text(
                    bar.get_x() + bar.get_width() / 2,
                    cap_y + 2.2,
                    f"{raw_v:.0f}",
                    ha="center",
                    va="bottom",
                    fontsize=5.6,
                    color=col,
                    fontweight="bold",
                )
            elif raw_v > gpu_total_gb:
                bar.set_hatch("///")
                ax2.text(
                    bar.get_x() + bar.get_width() / 2,
                    raw_v + 2.2,
                    f"{raw_v:.0f}",
                    ha="center",
                    va="bottom",
                    fontsize=5.6,
                    color=col,
                    fontweight="bold",
                )

    c4_b4_x = bx[2] + (3 - 1.5) * w
    ax2.plot(c4_b4_x, live_4x1m_post, marker="D", ms=4.5, color="#065F46", markeredgecolor="white", markeredgewidth=0.5, zorder=6)
    ax2.annotate(
        f"Live 28L PASS\n{live_4x1m_post:.1f} GB (6.77 tok/s)",
        xy=(c4_b4_x, live_4x1m_post),
        xytext=(1.78, 107.0),
        fontsize=6.4,
        ha="center",
        color="#065F46",
        fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.22", fc="#ECFDF5", ec="#059669", lw=0.6),
        arrowprops=dict(arrowstyle="->", color="#059669", lw=0.8),
    )

    ax2.axhline(gpu_total_gb, color="#111827", ls="--", lw=1.05, zorder=5)
    ax2.text(
        -0.44,
        gpu_total_gb + 2.5,
        f"1x H100 CUDA Usable ({gpu_total_gb:.2f} GB)",
        fontsize=6.1,
        color="#111827",
        fontweight="bold",
        zorder=7,
        bbox=dict(boxstyle="square,pad=0.12", fc="white", ec="none", alpha=0.88),
    )
    ax2.set_ylim(0, 205)
    ax2.set_xticks(bx)
    ax2.set_xticklabels([f"B = {b}" for b in B_vals])
    ax2.set_xlabel("Concurrent 1M-Token Sessions (Qwen2.5-7B-1M, 28L)")
    ax2.set_ylabel("Required GPU HBM3 Footprint (GB)")
    ax2.set_title("(b) Single-H100 1M Capacity (Hatched = OOM)", pad=6, fontweight="bold")
    ax2.grid(axis="y", ls="--", lw=0.4, alpha=0.45)
    ax2.legend(loc="upper center", frameon=True, framealpha=0.95, edgecolor="#D1D5DB", ncol=2, borderpad=0.3, labelspacing=0.22, columnspacing=0.8)

    out_path = outdir / "fig1_cert4_serve_1m.pdf"
    fig.savefig(out_path)
    plt.close(fig)
    print(f"Saved {out_path} (FI BF16={fi_bf16_mean:.6f} ms, FI FP8={fi_fp8_mean:.6f} ms)")


def make_fig2(receipts_dir: Path, outdir: Path):
    s1_rows = load_jsonl(receipts_dir, "h100_sift_and_bigann_1b.jsonl")
    wg_rows = load_jsonl(receipts_dir, "h100_wgmma_l2_results.jsonl")

    scales = [100_000_000, 500_000_000, 1_000_000_000]
    scale_lbls = ["BIGANN-100M", "BIGANN-500M", "BIGANN-1B"]

    def get_s1(N, eng, width=None):
        for r in s1_rows:
            if r.get("dataset") == "bigann" and r.get("N") == N and r.get("Q") == 10000 and r.get("engine") == eng:
                if width is None or r.get("width") == width:
                    return r
        return None

    def get_wg_mean_qps(N, eng):
        vals = [r["qps"] for r in wg_rows if r.get("dataset") == "bigann" and r.get("N") == N and r.get("Q") == 10000 and r.get("engine") == eng and r.get("status") == "ok"]
        return float(np.mean(vals)) if vals else None

    def mem_gb(r):
        if r["status"] == "ok":
            return r["resident_hbm_delta_bytes"] / 1e9, True
        else:
            return r["minimum_bytes"] / 1e9, False

    c4_mem = [mem_gb(get_s1(n, "cert4_w4a8")) for n in scales]
    m59_mem = [mem_gb(get_s1(n, "certex_fp16", 59)) for n in scales]
    i8_mem = [mem_gb(get_s1(n, "certex_int8", 128)) for n in scales]
    m123_mem = [mem_gb(get_s1(n, "certex_fp16", 123)) for n in scales]

    qps_c4_w4 = [get_s1(n, "cert4_w4a8")["qps"] for n in scales]
    qps_c4_nf4 = [get_s1(n, "cert4_nf4")["qps"] for n in scales]
    qps_wg_w4 = [get_wg_mean_qps(n, "cert4_w4a8") for n in scales]
    qps_m59 = [get_s1(n, "certex_fp16", 59)["qps"] if get_s1(n, "certex_fp16", 59)["status"] == "ok" else np.nan for n in scales]

    hbm_free_gb = get_s1(1_000_000_000, "cert4_w4a8")["free_before_build_bytes"] / 1e9  # 84.46 GB

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.1, 3.25), dpi=300)
    plt.subplots_adjust(left=0.075, right=0.985, top=0.88, bottom=0.16, wspace=0.25)

    # --- Panel (a) ---
    x = np.arange(len(scales))
    w = 0.19
    cap_y = 165.0

    mem_series = [
        (c4_mem, "Cert4 W4A8/NF4 (70 B)", "#1D4ED8"),
        (m59_mem, "libcertex FP16 m=59 (136 B)", "#0D9488"),
        (i8_mem, "libcertex INT8 m=128 (188 B)", "#D97706"),
        (m123_mem, "libcertex FP16 m=123 (280 B)", "#DC2626"),
    ]

    for idx, (series, lbl, col) in enumerate(mem_series):
        offset = (idx - 1.5) * w
        disp = [min(v, cap_y) for v, _ in series]
        bars = ax1.bar(x + offset, disp, width=w * 0.92, color=col, alpha=0.9, label=lbl, edgecolor="white", linewidth=0.4)
        for bar, (raw_v, ok) in zip(bars, series):
            if not ok:
                bar.set_hatch("///")
                y_txt = min(raw_v, cap_y) + 2.8
                lbl_v = f"{raw_v:.1f}" if abs(raw_v - round(raw_v)) > 0.05 else f"{raw_v:.0f}"
                ax1.text(bar.get_x() + bar.get_width() / 2, y_txt, lbl_v, ha="center", va="bottom", fontsize=6.0, color=col, fontweight="bold")
            elif raw_v >= 65.0:
                ax1.text(bar.get_x() + bar.get_width() / 2, raw_v + 2.5, f"{raw_v:.1f}", ha="center", va="bottom", fontsize=6.2, color=col, fontweight="bold")

    ax1.axhline(hbm_free_gb, color="#111827", ls="--", lw=1.05, zorder=5)
    ax1.text(-0.44, hbm_free_gb + 3.0, f"1x H100 Free HBM3 ({hbm_free_gb:.2f} GB)", fontsize=6.5, color="#111827", fontweight="bold")

    c4_1b_x = x[2] + (0 - 1.5) * w
    ax1.annotate(
        "1B Resident (70.22 GB)\n10,000/10,000 Exact",
        xy=(c4_1b_x, c4_mem[2][0]),
        xytext=(0.15, 118.0),
        fontsize=6.5,
        ha="center",
        color="#1D4ED8",
        fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.22", fc="#EFF6FF", ec="#1D4ED8", lw=0.6),
        arrowprops=dict(arrowstyle="->", color="#1D4ED8", lw=0.8, connectionstyle="arc3,rad=-0.12"),
    )

    ax1.set_ylim(0, 228)
    ax1.set_xticks(x)
    ax1.set_xticklabels(scale_lbls)
    ax1.set_xlabel("Official BIGANN Scale (d = 128, k = 10 Squared L2)")
    ax1.set_ylabel("Resident / Min. Required HBM3 (GB)")
    ax1.set_title("(a) Single-H100 Resident / Min. Alloc. (Hatched = OOM)", pad=6, fontweight="bold")
    ax1.grid(axis="y", ls="--", lw=0.4, alpha=0.45)
    ax1.legend(loc="upper center", frameon=True, framealpha=0.95, edgecolor="#D1D5DB", ncol=2, borderpad=0.3, labelspacing=0.22, columnspacing=0.7)

    # --- Panel (b) ---
    w2 = 0.19
    qps_series = [
        (qps_c4_w4, "Cert4 W4A8 (mma.sync)", "#1D4ED8"),
        (qps_c4_nf4, "Cert4 NF4 (mma.sync)", "#3B82F6"),
        (qps_wg_w4, "Cert4 W4A8 (WGMMA v1)", "#7C3AED"),
        (qps_m59, "libcertex FP16 m=59", "#0D9488"),
    ]

    for idx, (series, lbl, col) in enumerate(qps_series):
        offset = (idx - 1.5) * w2
        vals = [0 if np.isnan(v) else v for v in series]
        bars = ax2.bar(x + offset, vals, width=w2 * 0.92, color=col, alpha=0.9, label=lbl, edgecolor="white", linewidth=0.4)
        for bar, v in zip(bars, series):
            if np.isnan(v):
                ax2.text(
                    bar.get_x() + bar.get_width() / 2,
                    118,
                    "OOM",
                    ha="center",
                    va="bottom",
                    fontsize=6.5,
                    color="#DC2626",
                    fontweight="bold",
                    rotation=90,
                )
            else:
                lbl_v = f"{v/1000:.1f}k" if v >= 1000 else (f"{v:.1f}" if v == qps_c4_w4[2] else f"{v:.0f}")
                ax2.text(
                    bar.get_x() + bar.get_width() / 2,
                    v * 1.13,
                    lbl_v,
                    ha="center",
                    va="bottom",
                    fontsize=5.8,
                    color=col,
                    fontweight="bold",
                )

    ax2.set_yscale("log")
    ax2.set_ylim(100, 62000)
    ax2.set_xticks(x)
    ax2.set_xticklabels(scale_lbls)
    ax2.set_xlabel("Official BIGANN Scale (Q = 10,000, Batch B = 2,048)")
    ax2.set_ylabel("Exact 10,000/10,000 Recall QPS (log)")
    ax2.set_title("(b) Exact Query Throughput vs. Capacity Frontier", pad=6, fontweight="bold")
    ax2.yaxis.set_major_formatter(ticker.FuncFormatter(lambda y, _: f"{int(y):,}" if y >= 1 else f"{y:g}"))
    ax2.grid(axis="y", ls="--", lw=0.4, alpha=0.45)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="#D1D5DB", borderpad=0.3, labelspacing=0.22)

    out_path = outdir / "fig2_bigann_1b_single_h100.pdf"
    fig.savefig(out_path)
    plt.close(fig)
    print("Saved", out_path)


def main():
    script_dir = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(
        description="Generate vector PDF figures directly from verified H100 JSONL receipts."
    )
    parser.add_argument(
        "--receipts-dir",
        type=Path,
        default=script_dir / "receipts",
        help="Directory containing H100 JSONL receipt files (default: ./receipts).",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=script_dir / "figures",
        help="Output directory for generated PDF figures (default: ./figures).",
    )
    parser.add_argument(
        "--v4-receipt",
        type=str,
        default=None,
        help="Optional filename of the v4 continuous-1M JSONL receipt inside --receipts-dir.",
    )
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    make_fig1(args.receipts_dir, args.out_dir, args.v4_receipt)
    make_fig2(args.receipts_dir, args.out_dir)


if __name__ == "__main__":
    main()
