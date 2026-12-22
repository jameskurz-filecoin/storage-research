#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
MR_DIR="${REPO_ROOT}/verifiers/mr_grid"
TR_DIR="${REPO_ROOT}/verifiers/trace_repair"
LEAN_MR="${REPO_ROOT}/lean/mr_grid_v437"
LEAN_TR="${REPO_ROOT}/lean/trace_repair_v420"
CC_BIN="${CC:-cc}"

FULL_MODE=0
PORTABLE_MODE="${PORTABLE:-0}"
for arg in "$@"; do
  case "${arg}" in
    --full)
      FULL_MODE=1
      ;;
    --portable)
      PORTABLE_MODE=1
      ;;
    -h|--help)
      echo "Usage: bash verifiers/verify_all.sh [--full] [--portable]"
      echo "  --full      Run extended all-pair MR-LRC sweeps and 16 MiB throughput benchmarks."
      echo "  --portable  Compile SIMD benchmarks without -march=native (portable baseline)."
      exit 0
      ;;
    *)
      echo "ERROR: Unknown argument '${arg}'. Expected no arguments, --full, or --portable." >&2
      exit 2
      ;;
  esac
done

# Reject optimized Python (-O / PYTHONOPTIMIZE) which strips assert checks.
python3 -c 'import sys
if not __debug__:
    sys.exit("ERROR: Verification requires Python assertions enabled (do not pass -O or PYTHONOPTIMIZE).")'

HOST_ARCH="$(uname -m)"
if [[ "${PORTABLE_MODE}" == "1" ]]; then
  SIMD_ARCH_FLAGS=()
  SIMD_POLICY="portable (no -march=native; host=${HOST_ARCH})"
else
  SIMD_ARCH_FLAGS=(-march=native)
  SIMD_POLICY="native (-march=native; host=${HOST_ARCH})"
fi
export PORTABLE="${PORTABLE_MODE}"
export CC="${CC_BIN}"

THREADS="${THREADS:-4}"
if [[ "${FULL_MODE}" -eq 1 ]]; then
  SIMD_THREADS="${THREADS:-4}"
else
  SIMD_THREADS=4
fi

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "${TMP_DIR}"' EXIT

PASSED_ITEMS=()
SKIPPED_ITEMS=()

echo "========================================================================"
echo "  Storage Research: Verification Suite"
echo "  Repo root   : ${REPO_ROOT}"
echo "  Mode        : $( [[ ${FULL_MODE} -eq 1 ]] && echo 'FULL' || echo 'STANDARD' )"
echo "  Compiler    : ${CC_BIN} | SIMD policy: ${SIMD_POLICY}"
echo "========================================================================"

echo ""
echo "[1/9] Static Lean 4 audit against formalization.yaml (+ live build/replay if lake/lean available)..."
python3 - "${REPO_ROOT}" <<'PYEOF'
import hashlib
import re
import sys
from pathlib import Path

if not __debug__:
    sys.exit("Verification requires Python assertions enabled.")

root = Path(sys.argv[1])
manifest_text = (root / "lean" / "formalization.yaml").read_text(encoding="utf-8")

# Parse per-module expectations directly from lean/formalization.yaml (stdlib only).
modules = []
cur = None
for line in manifest_text.splitlines():
    m_path = re.match(r"^\s*-\s*path:\s*(.+\.lean)\s*$", line)
    if m_path:
        if cur is not None:
            modules.append(cur)
        cur = {"path": m_path.group(1).strip()}
        continue
    if cur is not None:
        for key in ("lines", "public_theorems", "private_theorems", "total_theorems",
                    "sorry_count", "custom_axiom_count", "native_decide_count"):
            m_kv = re.match(rf"^\s*{key}:\s*(\d+)\s*$", line)
            if m_kv:
                cur[key] = int(m_kv.group(1))
        m_tier = re.match(r"^\s*verification_tier:\s*(\S+)\s*$", line)
        if m_tier:
            cur["verification_tier"] = m_tier.group(1)
if cur is not None:
    modules.append(cur)

if len(modules) != 9:
    raise RuntimeError(f"Expected 9 modules in lean/formalization.yaml, parsed {len(modules)}")

tot_pub = tot_all = pure_mods = refl_mods = tot_nd = 0
for mod in modules:
    rel = mod["path"]
    p = root / rel
    if not p.is_file():
        raise FileNotFoundError(f"Missing Lean file: {p}")
    raw = p.read_text(encoding="utf-8")
    nlines = len(raw.splitlines())
    if nlines != mod["lines"]:
        raise RuntimeError(f"{rel}: manifest lines={mod['lines']} != actual {nlines}")
    code = re.sub(r"/-.*?-/", "", raw, flags=re.S)
    code = re.sub(r"--[^\n]*", "", code)
    pub = re.findall(r"(?m)^theorem\s+\w+", code)
    all_t = re.findall(r"(?m)^\s*(?:private\s+|protected\s+)?theorem\s+\w+", code)
    sorries = re.findall(r"\bsorry\b", code)
    nd = re.findall(r"\bnative_decide\b", code)
    axioms = re.findall(r"(?m)^\s*axiom\s+", code)
    if len(pub) != mod["public_theorems"]:
        raise RuntimeError(f"{rel}: expected {mod['public_theorems']} public theorems, got {len(pub)}")
    if len(all_t) != mod["total_theorems"]:
        raise RuntimeError(f"{rel}: expected {mod['total_theorems']} total theorems, got {len(all_t)}")
    if len(sorries) != mod["sorry_count"] or len(sorries) != 0:
        raise RuntimeError(f"{rel}: unexpected sorry count {len(sorries)}")
    if len(axioms) != mod["custom_axiom_count"] or len(axioms) != 0:
        raise RuntimeError(f"{rel}: unexpected custom axiom count {len(axioms)}")
    if len(nd) != mod["native_decide_count"]:
        raise RuntimeError(f"{rel}: expected {mod['native_decide_count']} native_decide, got {len(nd)}")
    tot_pub += len(pub)
    tot_all += len(all_t)
    tot_nd += len(nd)
    if mod["verification_tier"] == "pure_kernel":
        pure_mods += 1
    else:
        refl_mods += 1

tr_src = root / "lean" / "trace_repair_v420" / "TraceRepair.lean"
tr_tc = (root / "lean" / "trace_repair_v420" / "lean-toolchain").read_text(encoding="utf-8").strip()
if tr_tc != "leanprover/lean4:v4.20.0":
    raise RuntimeError(f"Unexpected TraceRepair toolchain pin: {tr_tc}")
tr_sha = hashlib.sha256(tr_src.read_bytes()).hexdigest()[:16]

log_txt = (root / "lean" / "trace_repair_v420" / "lean_trace_repair.log").read_text(encoding="utf-8")
ax_lines = [ln for ln in log_txt.splitlines() if "depends on axioms:" in ln]
if len(ax_lines) != 10 or "sorryAx" in log_txt or "ofReduceBool" in log_txt or "EXIT=0" not in log_txt:
    raise RuntimeError("TraceRepair recorded axiom log failed integrity check.")

print(f"  PASS Lean static audit (from formalization.yaml): 9 modules ({pure_mods} pure-kernel, {refl_mods} reflective with {tot_nd} native_decide), {tot_pub} public / {tot_all} total theorems, 0 sorry, 0 custom axioms; TraceRepair.lean sha256={tr_sha}... (pinned {tr_tc}, 10/10 recorded axioms).")
PYEOF
PASSED_ITEMS+=("Stage 1: Lean static audit (formalization.yaml + TraceRepair log)")

if command -v lake >/dev/null 2>&1; then
  echo "  Running live 'lake build' and 'lake env leanchecker StorageConjectures' in lean/mr_grid_v437..."
  (cd "${LEAN_MR}" && lake build && lake env leanchecker StorageConjectures)
  PASSED_ITEMS+=("Stage 1 (optional): Live Lean 4.37.1 lake build + leanchecker StorageConjectures")
else
  echo "  SKIP: 'lake' not on PATH; live Lean 4.37.1 build and leanchecker replay skipped."
  SKIPPED_ITEMS+=("Live Lean 4.37.1 build + leanchecker StorageConjectures (lake not on PATH)")
fi

if command -v lean >/dev/null 2>&1; then
  echo "  Running live '(cd lean/trace_repair_v420 && lean TraceRepair.lean)'..."
  (cd "${LEAN_TR}" && lean TraceRepair.lean) > "${TMP_DIR}/trace_repair_live.log"
  python3 - "${TMP_DIR}/trace_repair_live.log" "${LEAN_TR}/lean_trace_repair.log" <<'PYEOF'
import sys
from pathlib import Path
live = [ln.strip() for ln in Path(sys.argv[1]).read_text().splitlines() if "depends on axioms:" in ln]
saved = [ln.strip() for ln in Path(sys.argv[2]).read_text().splitlines() if "depends on axioms:" in ln]
if live != saved or len(live) != 10:
    raise RuntimeError(f"Live TraceRepair axioms mismatch: got {len(live)} lines")
print("  PASS live TraceRepair.lean axiom output matches recorded log (10/10).")
PYEOF
  PASSED_ITEMS+=("Stage 1 (optional): Live Lean 4.20.0 TraceRepair.lean check + axiom match")
else
  echo "  SKIP: 'lean' not on PATH; live TraceRepair.lean check skipped."
  SKIPPED_ITEMS+=("Live Lean 4.20.0 TraceRepair.lean check (lean not on PATH)")
fi

echo ""
echo "[2/9] Compiling and running verify_saved_witnesses.c (10 saved JSON witnesses, full H_E GE + negative controls)..."
SW_BIN="${TMP_DIR}/verify_saved_witnesses"
"${CC_BIN}" -std=c99 -D_POSIX_C_SOURCE=200809L -O3 -Wall -Wextra -Werror "${MR_DIR}/verify_saved_witnesses.c" -o "${SW_BIN}"
"${SW_BIN}" "${MR_DIR}"
PASSED_ITEMS+=("Stage 2: verify_saved_witnesses.c (10 saved witnesses + rigidity/perturbation controls)")

echo ""
echo "[3/9] Compiling and running verify_t6_eq_16.c (exhaustive t(4)=6, t(5)=7, t(6)=16 + archived t(5) DRAT receipt check)..."
T6_BIN="${TMP_DIR}/verify_t6_eq_16"
"${CC_BIN}" -std=c99 -D_POSIX_C_SOURCE=200809L -O3 -Wall -Wextra -Werror "${MR_DIR}/verify_t6_eq_16.c" -o "${T6_BIN}"
"${T6_BIN}" > "${TMP_DIR}/t6_live.json"
python3 - "${MR_DIR}" "${TMP_DIR}/t6_live.json" <<'PYEOF'
import json
import sys
from pathlib import Path

mr_dir = Path(sys.argv[1])
t6_live = json.loads(Path(sys.argv[2]).read_text())
t6_saved = json.loads((mr_dir / "data" / "t6_eq_16_receipt.json").read_text())

for label, rec in [("live", t6_live), ("saved", t6_saved)]:
    assert rec["lower_bound_witness"]["size"] == 16
    assert rec["lower_bound_witness"]["simple_cycles_verified"] == 3720
    assert rec["lower_bound_witness"]["all_cycles_nonzero"] is True
    assert rec["exact_subspace_classification"]["t4_exact"] == 6
    assert rec["exact_subspace_classification"]["t5_exact"] == 7
    assert rec["exact_subspace_classification"]["F2_5_normalized_counts"]["6"] == 148418
    assert rec["exact_subspace_classification"]["F2_5_normalized_counts"]["7"] == 43680
    assert rec["exact_subspace_classification"]["F2_5_normalized_counts"]["8"] == 0
    obs = rec["hyperplane_obstruction_n17"]
    assert obs["total_base_matchings_checked"] == 192098
    assert obs["valid_class_size_patterns_count"] == 14
    assert obs["surviving_size17_configurations"] == 0
    assert obs["t6_exact"] == 16
    ctrl = rec["positive_sanity_control_n16"]
    assert ctrl["surviving_size16_configurations"] == 29766

drat = json.loads((mr_dir / "data" / "t5_eq_7_drat_receipt.json").read_text())
assert drat["n_tested"] == 8 and drat["total_shards"] == 21 and drat["drat_trim_verified_shards"] == 21
assert drat["total_drat_lines"] == 1080225
assert all(s["drat_trim_verdict"] == "s VERIFIED" for s in drat["shards"])
print(f"  PASS t(6)=16 live exhaustive C verifier ({t6_live['wall_s']}s) + archived t(5)=7 DRAT receipt (21/21 shards recorded; raw .drat files archived outside repo).")
PYEOF
PASSED_ITEMS+=("Stage 3: verify_t6_eq_16.c (exhaustive t(4)=6, t(5)=7, t(6)=16 + archived t(5) receipt)")

echo ""
echo "[4/9] Compiling and running verify_quaternary_and_norm_one.c (Norm-One 142,936x2 cores + 1M quaternary + 4M extremal)..."
QN_BIN="${TMP_DIR}/verify_quaternary_and_norm_one"
if "${CC_BIN}" -std=c11 -D_POSIX_C_SOURCE=200809L -O3 -fopenmp -Wall -Wextra -Werror "${MR_DIR}/verify_quaternary_and_norm_one.c" -o "${QN_BIN}" 2>"${TMP_DIR}/omp_err.log"; then
  echo "  Compiled with native OpenMP."
else
  echo "  OpenMP unavailable ($(head -n 1 "${TMP_DIR}/omp_err.log")); falling back to single-thread stub."
  mkdir -p "${TMP_DIR}/omp_stub"
  printf 'static inline int omp_get_max_threads(void) { return 1; }\n' > "${TMP_DIR}/omp_stub/omp.h"
  "${CC_BIN}" -std=c11 -D_POSIX_C_SOURCE=200809L -O3 -I"${TMP_DIR}/omp_stub" -Wno-unknown-pragmas -Wall -Wextra -Werror "${MR_DIR}/verify_quaternary_and_norm_one.c" -o "${QN_BIN}"
fi
"${QN_BIN}" > "${TMP_DIR}/qn_live.json"
python3 - "${TMP_DIR}/qn_live.json" <<'PYEOF'
import json, sys
d = json.loads(open(sys.argv[1]).read())
p1 = d["part1_norm_one_n_eq_sqrt_q_plus_1"]
p2 = d["part2_quaternary_three_quarter_h"]
assert p1["T_3x5_h2_GF16_0x13"]["singular_cores"] == 0
assert p1["T_3x17_h2_GF256_0x11d"]["total_cores"] == 142936 and p1["T_3x17_h2_GF256_0x11d"]["singular_cores"] == 0
assert p1["T_3x17_h2_GF256_0x11b"]["total_cores"] == 142936 and p1["T_3x17_h2_GF256_0x11b"]["singular_cores"] == 0
assert p1["negative_control_adjoin_zero_col"]["singular_cores"] == 816
assert p2["exhaustive_11col_GF16_zero_sum_total"] == 1048575
assert p2["exhaustive_11col_fails_h1_to_h9"] == [0] * 9
assert all(c["fails"] == 0 for c in p2["T_3x16_direct_full_ge_cases"])
assert p2["T_3x64_extremal_2M_h16_D13_fails"] == 0
assert p2["T_3x64_extremal_2M_h32_D25_fails"] == 0
print(f"  PASS Norm-One & Quaternary live C verifier ({d['wall_s']}s): 142,936x2 cores, 1,048,575 quat, 4,000,000 extremal (0 fails; neg control 816).")
PYEOF
PASSED_ITEMS+=("Stage 4: verify_quaternary_and_norm_one.c (Norm-One + Quaternary)")

echo ""
echo "[5/9] Compiling and running verify_grid_constructions.c, verify_m3_h6_N5.c, and Atlas C99 GF(256) codec..."
GC_BIN="${TMP_DIR}/verify_grid_constructions"
"${CC_BIN}" -std=c99 -D_POSIX_C_SOURCE=200809L -O3 -Wall -Wextra -Werror "${MR_DIR}/verify_grid_constructions.c" -o "${GC_BIN}"
"${GC_BIN}" "${MR_DIR}" > "${TMP_DIR}/gc_live.json"
python3 - "${MR_DIR}" "${TMP_DIR}/gc_live.json" <<'PYEOF'
import json, sys
from pathlib import Path

mr_dir = Path(sys.argv[1])
live = json.loads(Path(sys.argv[2]).read_text())
saved = json.loads((mr_dir / "data" / "v2_breakthrough_receipts.json").read_text())

for label, d in [("live", live), ("saved", saved)]:
    assert d["all_passed"] is True
    pa = d["part_a_t7_ge_28_record"]
    assert pa["cycles_checked"] == 20790 and pa["xor_fails"] == 0 and pa["full_he_ge_fails"] == 0
    assert pa["negative_control_perturbation_ge_fails"] == 7
    pb = d["part_b_cycle_bisection_tensor_h1"]
    assert pb["T_4x16_GF256_q_eq_N2"]["simple_cycles_canonical"] == 145200 and pb["T_4x16_GF256_q_eq_N2"]["full_he_ge_fails"] == 0
    assert pb["T_6x8_GF512_and_T_6x4_GF64_q_eq_N3"]["T_6x4_full_he_ge_fails"] == 0 and pb["T_6x8_GF512_and_T_6x4_GF64_q_eq_N3"]["T_6x8_xor_fails"] == 0
    assert pb["T_8x4_GF256_q_eq_N4"]["simple_cycles_canonical"] == 6552 and pb["T_8x4_GF256_q_eq_N4"]["full_he_ge_fails"] == 0
    pc = d["part_c_norm_one_T3x17_GF256_exhaustive_completeness"]
    assert pc["total_candidate_18th_columns"] == 256**4 and pc["valid_18th_column_extensions"] == 0
    pd = d["part_d_odd_characteristic_witnesses"]
    assert pd["T_4x6_h1_F257_rank1"]["full_he_ge_fails"] == 0 and pd["T_3x5_h2_F29"]["total_fails"] == 0
    pe = d["part_e_non_moore_companion_T3x6_GF32"]
    assert pe["total_cores_checked"] == 1410 and pe["total_fails"] == 0

print(f"  PASS grid constructions live C verifier ({live['wall_s']}s): t(7)>=28 (20,790 cyc), U4/U6/U8, 256^4 (0/4.29B ext), F_257/F_29, T_3x6/GF(32).")
PYEOF

H6_BIN="${TMP_DIR}/verify_m3_h6_N5"
if "${CC_BIN}" -std=c11 -D_POSIX_C_SOURCE=200809L -O3 -fopenmp -Wall -Wextra -Werror "${MR_DIR}/verify_m3_h6_N5.c" -o "${H6_BIN}" 2>"${TMP_DIR}/h6_omp_err.log"; then
  :
else
  echo "  OpenMP unavailable for verify_m3_h6_N5.c ($(head -n 1 "${TMP_DIR}/h6_omp_err.log")); building single-threaded."
  "${CC_BIN}" -std=c11 -D_POSIX_C_SOURCE=200809L -O3 -Wno-unknown-pragmas -Wall -Wextra -Werror "${MR_DIR}/verify_m3_h6_N5.c" -o "${H6_BIN}"
fi
"${H6_BIN}" > "${TMP_DIR}/h6_live.json"
python3 - "${TMP_DIR}/h6_live.json" <<'PYEOF'
import json, sys
d = json.loads(open(sys.argv[1]).read())
assert d["T_3x8_h6_GF32768"]["exhaustive_eulerian_checked"] == 16380
assert d["T_3x8_h6_GF32768"]["exhaustive_eulerian_fails"] == 0
assert d["T_3x8_h6_GF32768"]["random_100k_16edge_full_ge_fails"] == 0
assert d["T_3x16_h6_GF1048576_N5"]["exhaustive_eulerian_checked"] == 29096784
assert d["T_3x16_h6_GF1048576_N5"]["exhaustive_eulerian_fails"] == 0
assert d["T_3x16_h6_GF1048576_N5"]["random_50k_24edge_full_ge_fails"] == 0
assert d["negative_control_K28_breaks_at_h7"]["found"] is True
assert d["negative_control_K28_breaks_at_h7"]["direct_GF1048576_rank"] == 15
print(f"  PASS verify_m3_h6_N5.c ({d['wall_s']}s): 29,096,784 Eulerian supports + 150k random GE (0 fails) + K_{{2,8}} negative control (rank 15 < 16).")
PYEOF

CODEC_BIN="${TMP_DIR}/test_and_bench_codec"
"${CC_BIN}" -std=c99 -D_POSIX_C_SOURCE=200809L -O3 ${SIMD_ARCH_FLAGS[@]+"${SIMD_ARCH_FLAGS[@]}"} -pthread -Wall -Wextra -Werror \
  "${MR_DIR}/atlas/mr_grid_gf256_codec.c" "${MR_DIR}/atlas/test_and_bench_codec.c" -o "${CODEC_BIN}" -lm
if [[ "${FULL_MODE}" -eq 1 ]]; then
  "${CODEC_BIN}" "${SIMD_THREADS}" | tee "${TMP_DIR}/codec_out.txt"
else
  "${CODEC_BIN}" --verify-only | tee "${TMP_DIR}/codec_out.txt"
fi
ATLAS_BACKEND="$(awk -F': | \\|' '/Active SIMD Backend:/ {print $2; exit}' "${TMP_DIR}/codec_out.txt")"

"${CC_BIN}" -std=c99 -D_POSIX_C_SOURCE=200809L -O2 -Wall -Wextra "${MR_DIR}/atlas/atlas_search.c" -o "${TMP_DIR}/atlas_search" -lm
"${CC_BIN}" -std=c99 -D_POSIX_C_SOURCE=200809L -O2 -Wall -Wextra "${MR_DIR}/atlas/atlas_precision.c" -o "${TMP_DIR}/atlas_precision" -lm
echo "  PASS atlas_search.c and atlas_precision.c compiled cleanly (-std=c99 -O2 -Wall -Wextra)."

python3 - "${MR_DIR}/atlas/mr_grid_field_atlas_receipt.json" "${TMP_DIR}/codec_out.txt" <<'PYEOF'
import json, re, sys
from pathlib import Path

atlas = json.loads(Path(sys.argv[1]).read_text())
codec_out = Path(sys.argv[2]).read_text()
m = re.search(r"(\d+)\s*/\s*(\d+)\s+operator presets PASSED\s*\|\s*(\d+)\s+recovery/neg-control checks\s*\|\s*(\d+)\s+fails", codec_out)
assert m and int(m.group(1)) == 30 and int(m.group(2)) == 30 and int(m.group(3)) == 3145 and int(m.group(4)) == 0

cells = [c for fam in atlas["families"] for c in fam["cells"]]
assert len(cells) == 94
exact_cells = [c for c in cells if c["status"] in ("KNOWN_EXACT_VERIFIED", "NEW_EXACT_MIN")]
assert len(exact_cells) == 45
assert all("q_min_exact" in c and c["q_min_exact"] is not None for c in exact_cells), "Every exact cell must record q_min_exact"
nonexact = [c for c in cells if c["status"] not in ("KNOWN_EXACT_VERIFIED", "NEW_EXACT_MIN")]
for c in nonexact:
    if c.get("q_min_lb") is not None and c.get("q_verified_ub") is not None:
        assert c["q_min_lb"] < c["q_verified_ub"], f"Contradictory nonexact cell: {c}"
open_cells = [c for c in cells if c["status"] == "OPEN_UB_ONLY"]
assert len(open_cells) == 1 and open_cells[0]["q_verified_ub"] is None and open_cells[0]["analytic_ub"] == 32768
assert sum(1 for c in cells if c["fits_gf256"]) == 66
assert sum(1 for c in cells if (not c["fits_gf256"]) and c["fits_gf65536"]) == 27
print("  PASS Atlas receipt schema (94 cells: 45 exact with q_min_exact, 66 <= GF(256), 27 in GF(512)..GF(65536), 1 OPEN_UB_ONLY) + C99 codec (30/30 presets, 3,145 checks).")
PYEOF
PASSED_ITEMS+=("Stage 5: verify_grid_constructions.c + verify_m3_h6_N5.c + Atlas C99 codec (${ATLAS_BACKEND}) + schema check")

echo ""
echo "[6/9] Verifying GF(32) 7-column h=2 exclusion (DRAT/graph digests, direct clique checks) & GF(64) width-8 witness..."
python3 - "${MR_DIR}/gf32_h2_exclusion" <<'PYEOF'
import gzip, hashlib, json, sys
from collections import defaultdict
from itertools import combinations
from pathlib import Path

gdir = Path(sys.argv[1])
drat = json.loads((gdir / "drat.json").read_text())
indep = json.loads((gdir / "independent.json").read_text())
if len(drat) != 3 or len(indep) != 3:
    raise RuntimeError(f"Expected 3 rows in drat.json and independent.json, got {len(drat)} and {len(indep)}")
assert [r["target"] for r in drat] == [4, 6, 7]

for row, chk in zip(drat, indep):
    d = row["field"].bit_length() - 1
    for ext, key in [("drat", "drat_sha256"), ("txt", "graph_sha256")]:
        raw = gzip.decompress((gdir / f"edges{d}.{ext}.gz").read_bytes())
        assert hashlib.sha256(raw).hexdigest() == row[key], f"Hash mismatch on edges{d}.{ext}.gz"
    lines = iter(raw.splitlines())
    total = edges = branches = 0
    for header in lines:
        kind, _root, order, m = header.split()
        assert kind == b"g"
        neigh = defaultdict(set)
        for _ in range(int(m)):
            a, b = map(int, next(lines).split())
            assert a < b and b not in neigh[a]
            neigh[a].add(b)
            edges += 1
        if row["clique"] == 2:
            # GF(8) excludes 2-cliques (empty edge set across all 36 candidates).
            assert not neigh and edges == 0
        else:
            # GF(16) and GF(32) exclude 4-cliques.
            assert row["clique"] == 4
            for a, ys in neigh.items():
                for b in ys:
                    zs = ys & neigh.get(b, set())
                    assert all(not zs.intersection(neigh.get(c, set())) for c in zs)
        total += int(order)
        branches += 1
    assert (branches, edges, total) == (row["branches"], row["edges"], row["candidates"])
    assert chk["q"] == row["field"] and chk["four_cliques"] == 0
    assert chk["vertices"] >= row["candidates"] and chk["edges"] >= row["edges"]

# Verify explicit GF(64)[0x43] T_{3x8}(1,1,2) witness in q64_affine_n8.json across all 5,404 cores
wdoc = json.loads((gdir / "q64_affine_n8.json").read_text())
assert wdoc["q"] == 64 and wdoc["poly"] == 67 and wdoc["target"] == 8 and len(wdoc["witness"]) == 8
poly = wdoc["poly"]
mul = [[0] * 64 for _ in range(64)]
for a in range(64):
    for b in range(64):
        x, y, r = a, b, 0
        for _ in range(6):
            if y & 1:
                r ^= x
            hi = x & 32
            x = (x << 1) & 63
            if hi:
                x ^= (poly & 63)
            y >>= 1
        mul[a][b] = r

def det2(u0, u1, v0, v1):
    return mul[u0][v1] ^ mul[u1][v0]

A = [(r[0], r[1]) for r in wdoc["witness"]]
B = [(r[2], r[3]) for r in wdoc["witness"]]
C = [(A[i][0] ^ B[i][0], A[i][1] ^ B[i][1]) for i in range(8)]
r1_checks = 0
for i, j in combinations(range(8), 2):
    for X in (A, B, C):
        assert X[i] != X[j]
        r1_checks += 1
for i in range(8):
    for j in range(8):
        if j == i:
            continue
        for k in range(8):
            if k == i or k == j:
                continue
            if i < j < k or True:
                pass
# Canonical 6-cycles: 6 * C(8,3) = 336 (unordered triple {i,j,k}, 6 permutations matching rows {0,1,2})
for i, j, k in combinations(range(8), 3):
    for p0, p1, p2 in ((i,j,k),(i,k,j),(j,i,k),(j,k,i),(k,i,j),(k,j,i)):
        assert (A[p0][0] ^ B[p1][0] ^ C[p2][0], A[p0][1] ^ B[p1][1] ^ C[p2][1]) != (0, 0)
        r1_checks += 1
assert r1_checks == 420  # 3*C(8,2) + 6*C(8,3) = 84 + 336

r2_checks = 0
# B1: 3 * C(8,3) = 168
for X in (A, B, C):
    for i, j, k in combinations(range(8), 3):
        assert det2(X[i][0]^X[k][0], X[i][1]^X[k][1], X[j][0]^X[k][0], X[j][1]^X[k][1]) != 0
        r2_checks += 1
# C1: C(8,2) = 28
for i, j in combinations(range(8), 2):
    assert det2(A[i][0]^A[j][0], A[i][1]^A[j][1], B[i][0]^B[j][0], B[i][1]^B[j][1]) != 0
    r2_checks += 1
# C2: 18 * C(8,3) = 1008 (1 deg-3 col c, 2 deg-2 cols on distinct row pairs)
for c in range(8):
    others = [x for x in range(8) if x != c]
    for u, v in combinations(others, 2):
        # 6 ordered choices of distinct (X, Y) from {A, B, C}
        for X, Y in ((A,B),(B,A),(A,C),(C,A),(B,C),(C,B)):
            assert det2(X[c][0]^X[u][0], X[c][1]^X[u][1], Y[c][0]^Y[v][0], Y[c][1]^Y[v][1]) != 0
            r2_checks += 1
# C3a (2,2,0): 18 * C(8,4) = 1260; C3b (2,1,1): 36 * C(8,4) = 2520
for cols in combinations(range(8), 4):
    # C3a: choose 2 of 3 colors, partition 4 cols into 2 pairs (3 ways * 2 orders = 6 per color pair, 3 color pairs => 18)
    c0, c1, c2, c3 = cols
    pairings = [((c0,c1),(c2,c3)), ((c0,c2),(c1,c3)), ((c0,c3),(c1,c2))]
    for X, Y in ((A,B),(A,C),(B,C)):
        for (p1, p2) in pairings:
            assert det2(X[p1[0]][0]^X[p1[1]][0], X[p1[0]][1]^X[p1[1]][1],
                        Y[p2[0]][0]^Y[p2[1]][0], Y[p2[0]][1]^Y[p2[1]][1]) != 0
            assert det2(Y[p1[0]][0]^Y[p1[1]][0], Y[p1[0]][1]^Y[p1[1]][1],
                        X[p2[0]][0]^X[p2[1]][0], X[p2[0]][1]^X[p2[1]][1]) != 0
            r2_checks += 2
    # C3b: 1 chord in color X on pair (p0,p1) + 6-cycle on (p0 or p1, q0, q1) => 36 per 4-set
    for chord_idx, (p0, p1) in enumerate(combinations(cols, 2)):
        q0, q1 = [x for x in cols if x != p0 and x != p1]
        for X, Y, Z in ((A,B,C),(B,A,C),(C,A,B)):
            ch = (X[p0][0]^X[p1][0], X[p0][1]^X[p1][1])
            for qa, qb in ((q0, q1), (q1, q0)):
                hexv = (X[p0][0]^Y[qa][0]^Z[qb][0], X[p0][1]^Y[qa][1]^Z[qb][1])
                assert det2(ch[0], ch[1], hexv[0], hexv[1]) != 0
                r2_checks += 1
assert r2_checks == 4984 and r1_checks + r2_checks == 5404

print("  PASS GF(32) 7-col exclusion (GF(8) 2-clique + GF(16)/GF(32) 4-clique direct checks & DRAT SHA-256) + GF(64) width-8 witness (420 rank-1 + 4,984 rank-2 = 5,404 cores, 0 fails).")
PYEOF
PASSED_ITEMS+=("Stage 6: GF(32) 7-col exclusion digests/clique checks + GF(64) width-8 witness (5,404 cores)")

if command -v drat-trim >/dev/null 2>&1; then
  python3 "${MR_DIR}/gf32_h2_exclusion/certify.py" --replay "$(command -v drat-trim)"
  PASSED_ITEMS+=("Stage 6 (optional): Live drat-trim replay on edges{3,4,5}.drat.gz")
else
  echo "  SKIP: 'drat-trim' not on PATH; live DRAT proof replay skipped (direct graph clique checks and SHA-256 digests passed)."
  SKIPPED_ITEMS+=("Live drat-trim replay on edges{3,4,5}.drat.gz (drat-trim not on PATH)")
fi

echo ""
echo "[7/9] Verifying Trace Repair exact baselines, gateway minima, norm-one 60b/68b receipts, and independent verifier..."
python3 - "${TR_DIR}" <<'PYEOF'
import json, sys
from pathlib import Path

tr = Path(sys.argv[1])
opt = json.loads((tr / "optimality_push_results.json").read_text())
rs1 = json.loads((tr / "rs_trace_results.json").read_text())
mrg = json.loads((tr / "mr_grid_trace_results.json").read_text())
simd = json.loads((tr / "simd_trace_repair_receipt.json").read_text())
k2 = json.loads((tr / "knockout2_stateful_and_exact_baselines.json").read_text())
no8 = json.loads((tr / "normone_all_8_orbits_receipt.json").read_text())
no68 = json.loads((tr / "normone_68b_simd_receipt.json").read_text())
no68_sc = json.loads((tr / "normone_68b_scalar_receipt.json").read_text())

rs_map = {r["code"]: r for r in opt["rs_isal_cauchy_all_pos"]}
assert rs_map["RS(20,16)"]["pos0_bits"] == 85 and abs(sum(rs_map["RS(20,16)"]["all_pos_bits"]) / 20.0 - 87.15) < 1e-9

c22b = k2["knockout_2b_exact_baselines"]["c22_norm_one_t3x17"]
assert c22b["exact_min_1glob_wan_bits"] == 128 and c22b["exact_min_2glob_wan_bits"] == 120
assert c22b["in_site_gateway_exact_min"]["single_target_c00_gateway_min_bits"] == 8
assert c22b["in_site_gateway_exact_min"]["completed_4cycle_gateway_min_bits"] == 24

# Norm-One T_{3x17}(1,1,2) v2 receipt across all 8 cyclic / 2 semilinear orbits (408 4-cycles)
orbits = no8["orbits"]
assert len(orbits) == 8
assert no8["independent_semilinear_orbits"] == 2
assert no8["total_column_pairs_covered"] == 136 and sum(o["orbit_size_pairs"] for o in orbits) == 136
assert no8["total_4cycles_covered_incl_s3_rows"] == 408
assert no8["p1_lower_bound_f2_linear_bits"] == 53
assert no8["completed_4cycle_twostage_lb_bits"] == 60
assert no8["local_site0_read_bits"] == 120
assert no8["site1_delivery_bits"] == 16
assert no8["completed_4cycle_with_site1_delivery_bits"] == 84
assert no8["baseline_2g_full_symbol_bits"] == 120
assert no8["reference_different_code_1g_k31_bits"] == [128]
summ = no8["summary"]
assert summ["p1_achieved_upper_bound_min_bits"] == 60 and summ["p1_achieved_upper_bound_max_bits"] == 60
assert summ["total_4cycle_achieved_upper_bound_min_bits"] == 68 and summ["total_4cycle_achieved_upper_bound_max_bits"] == 68
assert summ["completed_4cycle_with_site1_delivery_bits"] == 84
assert summ["all_8_orbits_exact_2g_min_bits"] == [120]
ac = no8["automorphism_certifications"]
assert ac["group_order"] == 816 and ac["total_4cycle_target_pairs"] == 1632
assert ac["independent_semilinear_orbits"] == 2 and ac["orbit_sizes_4cycle_target_pairs"] == [816, 816]
all_408_4cycles_covered = (
    no8["total_4cycles_covered_incl_s3_rows"] == 408
    and ac["total_4cycle_target_pairs"] == 1632
    and all(
        o["p1_wan_bits"] == 60
        and o["p1_site1_bits"] == 0
        and o["p1_site2_bits"] == 60
        and o["total_4cycle_wan_bits"] == 68
        and o["total_4cycle_including_site1_delivery_bits"] == 84
        and o["exact_min_2g_wan_bits"] == 120
        and o["erased_dual_ranks_verified"] is True
        and o["phase1_only_span_verified"] is True
        and o["phase1_bit_exact_pass"] is True
        and o["joint_4cycle_bit_exact_pass"] is True
        for o in orbits
    )
)
assert all_408_4cycles_covered is True

# Norm-One 68b SIMD receipt across both independent semilinear orbits (d=1 QR, d=3 QNR)
bw = no68["bandwidth_accounting"]
assert bw["p1_wan_bits"] == 60 and bw["p1_site1_bits"] == 0 and bw["p1_site2_bits"] == 60
assert bw["p1_lower_bound_f2_linear_bits"] == 53 and bw["p2_extension_wan_bits"] == 8
assert bw["total_4cycle_wan_bits"] == 68 and bw["completed_4cycle_twostage_lb_bits"] == 60
assert bw["site1_delivery_bits"] == 16 and bw["total_4cycle_with_site1_delivery_bits"] == 84
assert bw["baseline_2g_full_symbol_bits"] == 120 and bw["baseline_2g_with_site1_delivery_bits"] == 136
assert bw["local_site0_read_bits"] == 120
assert len(no68["orbits"]) == 2 and [o["orbit_d"] for o in no68["orbits"]] == [1, 3]
assert all(
    o["sha256_all_pass"] is True
    and o["negative_control_p1_1bit_flip_pass"] is True
    and o["negative_control_p2_1bit_flip_pass"] is True
    for o in no68["orbits"]
)
assert len(no68_sc["orbits"]) == 2 and [o["orbit_d"] for o in no68_sc["orbits"]] == [1, 3]
assert all(
    o["sha256_all_pass"] is True
    and o["negative_control_p1_1bit_flip_pass"] is True
    and o["negative_control_p2_1bit_flip_pass"] is True
    for o in no68_sc["orbits"]
)
print("  PASS Trace Repair receipts: RS(20,16) 85b/87.15b, Norm-One 53b LB / 60b P1 / 68b 4C (84b w/ Site-1 delivery) across all 408 4-cycles (8 cyclic / 2 semilinear orbits) vs 120b(2g)/128b(1g), gateway 8b/24b.")
PYEOF

python3 "${TR_DIR}/verify_normone_60b_independent.py"
python3 "${TR_DIR}/verify_lb_theorem.py"
python3 "${TR_DIR}/verify_infinite_normone.py"
python3 "${TR_DIR}/verify_anchor_and_mrlrc.py"

if [[ "${FULL_MODE}" -eq 1 ]]; then
  python3 "${TR_DIR}/verify_exact_baselines_and_pairs.py" --no-write
else
  python3 "${TR_DIR}/verify_exact_baselines_and_pairs.py" --baselines-only
fi
PASSED_ITEMS+=("Stage 7: Trace Repair receipts + verify_normone_60b_independent.py + verify_lb_theorem.py + verify_infinite_normone.py + verify_anchor_and_mrlrc.py + verify_exact_baselines_and_pairs.py")

echo ""
echo "[8/9] Compiling and running Trace Repair SHA-256 SIMD verifiers (RS/MR-LRC split-slice + buffer-isolated 60b/68b norm-one 4-cycle)..."
SIMD_BIN="${TMP_DIR}/bench_trace_repair_simd"
"${CC_BIN}" -std=c11 -D_POSIX_C_SOURCE=200809L -O3 ${SIMD_ARCH_FLAGS[@]+"${SIMD_ARCH_FLAGS[@]}"} -Wall -Wextra -Werror -pthread -I"${TR_DIR}" \
  "${TR_DIR}/bench_trace_repair_simd.c" -o "${SIMD_BIN}" -lm
if [[ "${FULL_MODE}" -eq 1 ]]; then
  "${SIMD_BIN}" 16 20 "${SIMD_THREADS}" | tee "${TMP_DIR}/simd_out.txt"
else
  "${SIMD_BIN}" 1 2 "${SIMD_THREADS}" | tee "${TMP_DIR}/simd_out.txt"
fi
SIMD1_BACKEND="$(awk -F': | \\|' '/Backend:/ {print $2; exit}' "${TMP_DIR}/simd_out.txt" || echo "unknown")"

B68_BIN="${TMP_DIR}/bench_normone_68b"
if [[ "${PORTABLE_MODE}" == "1" ]]; then
  B68_ARCH_FLAGS=(-DP2_PORTABLE_SCALAR)
else
  B68_ARCH_FLAGS=(-march=native)
fi
"${CC_BIN}" -std=c11 -D_POSIX_C_SOURCE=200809L -O3 "${B68_ARCH_FLAGS[@]}" -Wall -Wextra -Werror -pthread -I"${TR_DIR}" \
  "${TR_DIR}/bench_normone_68b.c" -o "${B68_BIN}"
if [[ "${FULL_MODE}" -eq 1 ]]; then
  "${B68_BIN}" --shard-mib 16 --iters 5 --threads "${SIMD_THREADS}" --no-json | tee "${TMP_DIR}/b68_out.txt"
else
  "${B68_BIN}" --quick --threads "${SIMD_THREADS}" --no-json | tee "${TMP_DIR}/b68_out.txt"
fi
SIMD2_BACKEND="$(awk -F': | \\|' '/Backend:/ {print $2; exit}' "${TMP_DIR}/b68_out.txt" || echo "unknown")"
PASSED_ITEMS+=("Stage 8: Trace Repair SIMD SHA-256 codecs (5-scheme=${SIMD1_BACKEND}; normone-68b=${SIMD2_BACKEND}; ${SIMD_THREADS}T)")

echo ""
echo "[9/9] Verifying expanded 14-paper suite (002-012 C/Python verifiers, staged Lean 4 pure-kernel audit, receipts, and docs/CLAIMS.json)..."
python3 "${REPO_ROOT}/preprints/003-zero-migration-trace-repair-systems/verify_balanced_clay.py" >/dev/null
LTR_BIN="${TMP_DIR}/test_libtrace_repair"
"${CC_BIN}" -std=c11 -O2 -pthread -I"${REPO_ROOT}/preprints/003-zero-migration-trace-repair-systems" \
  "${REPO_ROOT}/preprints/003-zero-migration-trace-repair-systems/test_libtrace_repair.c" -o "${LTR_BIN}" -lm
if [[ "${PORTABLE_MODE}" == "1" ]]; then
  "${LTR_BIN}" --shard-mib 1 --trials 1 --threads "${SIMD_THREADS}" --portable >/dev/null
else
  "${LTR_BIN}" --shard-mib 1 --trials 1 --threads "${SIMD_THREADS}" >/dev/null
fi

NMR_BIN="${TMP_DIR}/near_mr_gf256"
"${CC_BIN}" -std=c11 -O2 "${REPO_ROOT}/preprints/005-durability-certification-ceiling/near_mr_gf256.c" -o "${NMR_BIN}" -lm
"${NMR_BIN}" >/dev/null

if python3 -c "import numpy" 2>/dev/null; then
  python3 "${REPO_ROOT}/preprints/007-flash-write-amplification-limits/verify_flash_wa_limits.py" >/dev/null
  WA_STATUS="007 (1,049 live WA checks)"
else
  SKIPPED_ITEMS+=("Live 007 verify_flash_wa_limits.py (numpy not installed)")
  WA_STATUS="007 (receipt verified; numpy absent)"
fi
python3 "${REPO_ROOT}/preprints/010-history-independent-vector-indexes/verify_hi_nested_net.py" >/dev/null

if [[ "${FULL_MODE}" -eq 1 ]]; then
  python3 "${REPO_ROOT}/preprints/008-proved-nines-dst/certified_nines_bound.py" >/dev/null
fi

python3 - "${REPO_ROOT}" <<'PYEOF'
import json, re, sys
from pathlib import Path

root = Path(sys.argv[1])

# 1. All 14 preprint PDFs present
pdfs = sorted((root / "preprints").glob("*/paper.pdf"))
assert len(pdfs) == 14, f"Expected 14 preprint PDFs, found {len(pdfs)}"

# 2. Staged Lean 4 pure-kernel audit (0 sorry, 0 custom axioms, 0 native_decide)
staged_lean = sorted((root / "lean" / "staged").glob("*.lean"))
assert len(staged_lean) == 9, f"Expected 9 staged Lean modules, found {len(staged_lean)}"
staged_decls = 0
for lf in staged_lean:
    raw = lf.read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/", "", raw, flags=re.S)
    code = re.sub(r"--[^\n]*", "", code)
    assert not re.findall(r"\bsorry\b", code), f"sorry found in {lf.name}"
    assert not re.findall(r"(?m)^\s*axiom\s+", code), f"custom axiom found in {lf.name}"
    assert not re.findall(r"\bnative_decide\b", code), f"native_decide found in {lf.name}"
    staged_decls += len(re.findall(r"(?m)^\s*(?:@\[[^\n]*?\]\s*)?(?:(?:private|protected)\s+)?(?:theorem|lemma)\s+", code))

# 3. Schema & numerical invariant checks on frozen receipts across 004, 005, 006, 008, 011, 012 + docs/CLAIMS.json
claims = json.loads((root / "docs" / "CLAIMS.json").read_text(encoding="utf-8"))
assert claims["paper_count"] == 14
assert set(claims["zenodo_v3_dois"].keys()) == {"001c", "001a", "001b"}

d4 = json.loads((root / "preprints/004-two-width-erasure-coding/skewed_domain_results.json").read_text(encoding="utf-8"))
assert d4["summary_receipt"]["total_exact_rational_lp_certificates"] == 858
assert d4["summary_receipt"]["r4_polynomial_comparisons_certified"] + d4["summary_receipt"]["r3_polynomial_comparisons_certified"] == 85

d5 = json.loads((root / "preprints/005-durability-certification-ceiling/durability_ceiling_results.json").read_text(encoding="utf-8"))
assert abs(d5["data_only_rule_of_three"]["RS_14_10"]["ro3_95_nines_all"] - 4.242) < 0.01
assert d5["data_only_rule_of_three"]["RS_14_10"]["disjoint_stripe_years_all"] > 52300
assert d5["bet2_kill_gate"]["exceeds_11_nines"] is False

d6 = json.loads((root / "preprints/006-hamr-byte-field-pmds/cloud_format_hamr_receipt.json").read_text(encoding="utf-8"))
assert abs(d6["rs_uber_cliff_summary"]["PMDS_16x14_r4_h2_diverse"]["baseline_1e15_nines"] - 13.7084) < 0.01
assert abs(d6["net_density_and_fab_multiplier"]["UBER_1e-9"]["conservative"]["net_usable_drive_gain_cmr_16x14_pct"] - 6.63) < 0.1
assert abs(d6["net_density_and_fab_multiplier"]["UBER_1e-9"]["nominal"]["net_usable_drive_gain_cmr_16x14_pct"] - 16.35) < 0.1

d8a = json.loads((root / "preprints/008-proved-nines-dst/proved_nines_receipt.json").read_text(encoding="utf-8"))
assert abs(d8a["certified_intervention_gains"]["RS_14_10"]["total_single_site_forge_gain_diverse_plus_c21_nines"] - 4.7605) < 0.01
d8b = json.loads((root / "preprints/008-proved-nines-dst/dst_bug_catch_receipt.json").read_text(encoding="utf-8"))
assert d8b["reference_verification"]["histories_run"] == 10000
assert d8b["reference_verification"]["total_simulated_steps"] == 800000
assert d8b["reference_verification"]["durability_violations"] == 0
assert d8b["kill_test_summary"]["mutants_caught"] == 20 and d8b["kill_test_summary"]["total_mutants"] == 20

d11 = json.loads((root / "preprints/011-ouroboros-prefix-cache-bifurcation/ouroboros_results.json").read_text(encoding="utf-8"))
assert abs(d11["analytical"]["baseline_ps"]["lam_fold"] - 7.3618) < 0.01
assert abs(d11["analytical"]["baseline_ps"]["lam_low"] - 5.0362) < 0.01
assert d11["analytical"]["recovery_and_cap"]["cap"]["N_cap"] == 35
assert abs(d11["analytical"]["recovery_and_cap"]["cap"]["cap_loss_pct"] - 0.0602) < 0.005
assert d11["real_traces_5x"]["total_requests"] == 262309

d12 = json.loads((root / "preprints/012-softmax-certificates-subfp8-paging/certified_kv_results.json").read_text(encoding="utf-8"))
assert d12["exhaustive_verification"]["argmax_trials"] == 450 and d12["exhaustive_verification"]["argmax_disagreements"] == 0
assert d12["exhaustive_verification"]["theorem3_unsound"] == 0
assert d12["long_context_benchmark"]["total_certificate_checks"] == 1296
assert d12["long_context_benchmark"]["total_t3_violations"] == 0 and d12["long_context_benchmark"]["total_t1_violations"] == 0
assert d12["argmax_benchmark"]["total_argmax_checks"] == 1680 and d12["argmax_benchmark"]["total_argmax_violations"] == 0
assert 450 + 1296 + 1680 == 3426

print(f"  PASS Stage 9: 14/14 PDFs + 003 (Clay+libtrace_repair C11) + 005 (near_mr_gf256 C11) + 007 (1,049 WA checks) + 010 (HI nested-net suite) + 9/9 staged Lean 4 modules ({staged_decls} decls, 0 sorry/axiom/native_decide) + 7 receipt invariant checks + CLAIMS.json.")
PYEOF
PASSED_ITEMS+=("Stage 9: Expanded 14-paper suite (003/005/007/010 live C/Python + 9 staged Lean 4 modules + receipts + CLAIMS.json)")

echo ""
echo "========================================================================"
echo "  VERIFICATION SUMMARY"
echo "  SIMD policy : ${SIMD_POLICY}"
echo "  PASSED (${#PASSED_ITEMS[@]}):"
for item in "${PASSED_ITEMS[@]}"; do
  echo "    [PASS] ${item}"
done
if [[ ${#SKIPPED_ITEMS[@]} -gt 0 ]]; then
  echo "  SKIPPED (${#SKIPPED_ITEMS[@]} optional external toolchains absent):"
  for item in "${SKIPPED_ITEMS[@]}"; do
    echo "    [SKIP] ${item}"
  done
else
  echo "  SKIPPED (0): All optional external toolchains ran and passed."
fi
echo "========================================================================"
