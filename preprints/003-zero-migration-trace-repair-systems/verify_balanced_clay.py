#!/usr/bin/env python3
"""
Verify the explicit [4]^3 (max 6 runs) and [4]^4 (max 17 runs) balanced Hamiltonian
certificates from balanced_clay_witnesses.md, confirm exact lexicographic
vs balanced run statistics, and emit C arrays for the exact 17-run hyperplane byte ranges
on a 64 MiB shard (256 sub-chunks of 256 KiB each).
"""
import re
from pathlib import Path

md = (Path(__file__).resolve().parent / "balanced_clay_witnesses.md").read_text()

# Extract first [4]^3 block and first [4]^4 block
m43 = re.search(r"For \\\(\[4\]\^3\\\), use\s*```text\s*(.*?)```", md, re.S)
m44 = re.search(r"proves \\\(S_\{\\max\}\(4,4\)=17\\\)\.\s*```text\s*(.*?)```", md, re.S)
assert m43 and m44

def verify_grid(seq_str, d, r):
    verts = seq_str.split()
    N = r ** d
    assert len(verts) == N and len(set(verts)) == N, f"Not bijection: {len(verts)} / {len(set(verts))}"
    for v in verts:
        assert len(v) == d and all(ch in "0123" for ch in v)
    for i in range(N - 1):
        dh = sum(a != b for a, b in zip(verts[i], verts[i + 1]))
        assert dh == 1, f"Step {i}: Hamming dist {dh} != 1"
    runs_mat = []
    for c in range(d):
        row = []
        for val in range(r):
            ch = str(val)
            cnt = 0
            in_run = False
            for v in verts:
                if v[c] == ch:
                    if not in_run:
                        cnt += 1
                        in_run = True
                else:
                    in_run = False
            row.append(cnt)
        runs_mat.append(row)
    tot = sum(sum(row) for row in runs_mat)
    mx = max(max(row) for row in runs_mat)
    mean = tot / (d * r)
    assert tot == N + d - 1, f"tot={tot} != {N+d-1}"
    return verts, runs_mat, tot, mx, mean

v43, rm43, tot43, mx43, mean43 = verify_grid(m43.group(1), 3, 4)
v44, rm44, tot44, mx44, mean44 = verify_grid(m44.group(1), 4, 4)

# Lexicographic baseline on [4]^4
lex_runs = [1]*4 + [4]*4 + [16]*4 + [64]*4
lex_mean = sum(lex_runs) / 16.0
lex_max = max(lex_runs)

print(f"[PASS] [4]^3 verified: N=64, sum={tot43} (=64+3-1), max={mx43}, mean={mean43:.4f}")
print(f"[PASS] [4]^4 verified: N=256, sum={tot44} (=256+4-1), max={mx44}, mean={mean44:.4f}")
print(f"       vs Lexicographic [4]^4: max {lex_max} -> {mx44} ({lex_max/mx44:.2f}x), mean {lex_mean:.2f} -> {mean44:.2f} ({lex_mean/mean44:.2f}x)")

# Extract exact 17 runs (start_slot, len_slots) for hyperplane (c=0, val='2')
runs_17 = []
i = 0
while i < 256:
    if v44[i][0] == '2':
        j = i
        while j < 256 and v44[j][0] == '2':
            j += 1
        runs_17.append((i, j - i))
        i = j
    else:
        i += 1
assert len(runs_17) == 17 and sum(l for _, l in runs_17) == 64
print("Exact 17-run hyperplane (c=0, v=2) slot intervals (start, count):", runs_17)
