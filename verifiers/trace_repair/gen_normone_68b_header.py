#!/usr/bin/env python3
"""
Generate bench_normone_68b_tables.h directly from normone_all_8_orbits_receipt.json.

Produces pre-verified algebraic tables (zero hand-copied magic bytes) for BOTH
independent semilinear orbit representatives of Norm-One T_{3x17}(1, 1, 2) over
GF(256) [0x11d]:
  - Scheme 0: Orbit A (QR, d=1), erased 4-cycle {(0,0), (0,1), (1,0), (1,1)}
  - Scheme 1: Orbit B (QNR, d=3), erased 4-cycle {(0,0), (0,3), (1,0), (1,3)}

For each representative, exports:
  - Exact 21 x 51 parity-check matrix H
  - Erased 4-cycle indices, col_d, target index
  - Direct 8x8 F_2 linear maps (8 basis images) for the 15 surviving local Site-0 shards
  - Phase-1 remote Site-2 helper bit widths b_bits[17] (sum = 60b; Site 1 = 0b),
    trace extraction betas[17][8], and dual-basis reconstruction weights[17][8]
  - Phase-2 complementary Site-2 betas (4b on (2,0) + 4b on (2,col_d) = 8b) and
    exact biorthogonal trace-dual basis weights completing (2,0) and (2,col_d)
"""

import json
from pathlib import Path


class GF256:
    def __init__(self, poly: int = 0x11d):
        self.mul_tbl = [[0] * 256 for _ in range(256)]
        for a in range(256):
            for b in range(256):
                res, aa, bb = 0, a, b
                for _ in range(8):
                    if bb & 1:
                        res ^= aa
                    hi = aa & 0x80
                    aa = (aa << 1) & 0xff
                    if hi:
                        aa ^= (poly & 0xff)
                    bb >>= 1
                self.mul_tbl[a][b] = res
        self.inv_tbl = [0] * 256
        for a in range(1, 256):
            for b in range(1, 256):
                if self.mul_tbl[a][b] == 1:
                    self.inv_tbl[a] = b
                    break
        self.tr_tbl = [0] * 256
        for a in range(256):
            s, cur = 0, a
            for _ in range(8):
                s ^= cur
                cur = self.mul_tbl[cur][cur]
            self.tr_tbl[a] = s

    def mul(self, a: int, b: int) -> int:
        return self.mul_tbl[a][b]

    def inv(self, a: int) -> int:
        assert a != 0
        return self.inv_tbl[a]

    def trace(self, a: int) -> int:
        return self.tr_tbl[a]

    def dual_basis(self, basis):
        assert len(basis) == 8
        aug = []
        for i in range(8):
            row = 0
            for k in range(8):
                if self.tr_tbl[self.mul_tbl[basis[i]][1 << k]]:
                    row |= (1 << k)
            aug.append([row, 1 << i])
        for col in range(8):
            piv = next(r for r in range(col, 8) if (aug[r][0] >> col) & 1)
            aug[col], aug[piv] = aug[piv], aug[col]
            for r in range(8):
                if r != col and ((aug[r][0] >> col) & 1):
                    aug[r][0] ^= aug[col][0]
                    aug[r][1] ^= aug[col][1]
        out = []
        for j in range(8):
            dj = 0
            for k in range(8):
                if (aug[k][1] >> j) & 1:
                    dj |= (1 << k)
            out.append(dj)
        for i in range(8):
            for j in range(8):
                assert self.tr_tbl[self.mul_tbl[basis[i]][out[j]]] == (1 if i == j else 0)
        return out


def f2_rank_bytes(vals):
    basis = []
    for x in vals:
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def extract_helper_params(gf: GF256, dual_51, erased4, target_idx):
    erased_set = set(erased4)
    target_basis = [dual_51[t][target_idx] for t in range(8)]
    assert f2_rank_bytes(target_basis) == 8
    db = gf.dual_basis(target_basis)

    b_bits = [0] * 51
    betas = [[0] * 8 for _ in range(51)]
    weights = [[0] * 8 for _ in range(51)]

    for j in range(51):
        if j in erased_set:
            if j != target_idx:
                assert all(dual_51[t][j] == 0 for t in range(8))
            continue
        vals = [dual_51[t][j] for t in range(8)]
        basis = []
        piv_bits = []
        for v in vals:
            x = v
            for bi, b in enumerate(basis):
                if (x >> piv_bits[bi]) & 1:
                    x ^= b
            if x:
                basis.append(x)
                piv_bits.append(x.bit_length() - 1)
        b_len = len(basis)
        b_bits[j] = b_len
        for bi in range(b_len):
            betas[j][bi] = basis[bi]
        # Compute fused reconstruction weight W[j][bi] = XOR_{t : coeff(t, bi)==1} db[t]
        for t in range(8):
            x = vals[t]
            for bi, b in enumerate(basis):
                if (x >> piv_bits[bi]) & 1:
                    x ^= b
                    weights[j][bi] ^= db[t]
            assert x == 0
    return b_bits, betas, weights


def build_H_normone(gf: GF256, U, omega):
    omega2 = gf.mul(omega, omega)
    H = []
    for i in range(3):
        row = [0] * 51
        for j in range(17):
            row[i * 17 + j] = 1
        H.append(row)
    for j in range(16):
        row = [0] * 51
        for i in range(3):
            row[i * 17 + j] = 1
        H.append(row)
    g1 = [0] * 51
    g2 = [0] * 51
    for j, x in enumerate(U):
        g1[j] = x
        g1[17 + j] = gf.mul(omega, x)
        g2[j] = gf.inv(x)
        g2[17 + j] = gf.mul(omega2, gf.inv(x))
    H.append(g1)
    H.append(g2)
    return H


def fmt_u8_arr(vals):
    return "{" + ", ".join(str(v) for v in vals) + "}"


def main():
    base_dir = Path(__file__).resolve().parent
    receipt_path = base_dir / "normone_all_8_orbits_receipt.json"
    with open(receipt_path) as f:
        receipt = json.load(f)

    gf = GF256(0x11d)
    U = receipt["subgroup_U_sorted"]
    omega = receipt["omega"]
    H = build_H_normone(gf, U, omega)

    schemes = []
    for key, name in [
        ("d1_qr", "Norm-One T_{3x17}(1,1,2) Orbit A (QR, d=1, cols {0,1})"),
        ("d3_qnr", "Norm-One T_{3x17}(1,1,2) Orbit B (QNR, d=3, cols {0,3})"),
    ]:
        w = receipt["witnesses"][key]
        col_d = w["rep_cols"][1]
        erased4 = w["erased_4cycle"]
        target = w["target_idx"]
        dual_51 = w["dual_51"]
        p2_specs = w["p2_specs"]

        b_bits, betas, weights = extract_helper_params(gf, dual_51, erased4, target)
        # Verify Site 1 == 0b and Site 2 == 60b
        assert sum(b_bits[17:34]) == 0
        assert sum(b_bits[34:51]) == 60
        assert b_bits[34 + 0] == 4 and b_bits[34 + col_d] == 4

        # Direct 8-bit linear map on each of the 17 Site-0 positions:
        # local_basis_img[j][k] = contribution to rec_00 when cw[j] == (1 << k)
        local_basis_img = [[0] * 8 for _ in range(17)]
        for j in range(17):
            if j in (0, col_d):
                continue
            for k in range(8):
                val = 0
                x = 1 << k
                for s in range(b_bits[j]):
                    if gf.trace(gf.mul(betas[j][s], x)):
                        val ^= weights[j][s]
                local_basis_img[j][k] = val

        # Phase-2 complementary betas on shard (2,0)=34 and (2,col_d)=34+col_d
        p2_a_betas = [sp["beta"] for sp in p2_specs if sp["shard"] == 34]
        p2_b_betas = [sp["beta"] for sp in p2_specs if sp["shard"] == 34 + col_d]
        assert len(p2_a_betas) == 4 and len(p2_b_betas) == 4

        full_basis_a = betas[34][:4] + p2_a_betas
        full_basis_b = betas[34 + col_d][:4] + p2_b_betas
        assert f2_rank_bytes(full_basis_a) == 8
        assert f2_rank_bytes(full_basis_b) == 8
        dual_a = gf.dual_basis(full_basis_a)
        dual_b = gf.dual_basis(full_basis_b)

        schemes.append({
            "name": name,
            "orbit_d": w["orbit_d"],
            "col_d": col_d,
            "erased4": erased4,
            "target": target,
            "local_basis_img": local_basis_img,
            "s2_b_bits": b_bits[34:51],
            "s2_betas": betas[34:51],
            "s2_weights": weights[34:51],
            "p2_a_betas": p2_a_betas,
            "p2_b_betas": p2_b_betas,
            "dual_a_p1": dual_a[:4],
            "dual_a_p2": dual_a[4:],
            "dual_b_p1": dual_b[:4],
            "dual_b_p2": dual_b[4:],
        })

    lines = []
    lines.append("/*")
    lines.append(" * Auto-generated by gen_normone_68b_header.py from normone_all_8_orbits_receipt.json.")
    lines.append(" * DO NOT EDIT BY HAND.")
    lines.append(" *")
    lines.append(" * Pre-verified algebraic tables for Norm-One T_{3x17}(1, 1, 2) over GF(256)[0x11d]:")
    lines.append(" *   - Phase 1: 60 WAN bits/byte (Site 1 = 0b, Site 2 = 60b) + 120 local Site-0 bits")
    lines.append(" *   - Phase 2: +8 WAN bits/byte (+4b on (2,0), +4b on (2,col_d)) -> 68b 4-cycle WAN")
    lines.append(" *   - Covers both independent semilinear orbit representatives: d=1 (QR) and d=3 (QNR)")
    lines.append(" */")
    lines.append("")
    lines.append("#ifndef BENCH_NORMONE_68B_TABLES_H")
    lines.append("#define BENCH_NORMONE_68B_TABLES_H")
    lines.append("")
    lines.append("#include <stdint.h>")
    lines.append("")
    lines.append("#define NORMONE_M 3")
    lines.append("#define NORMONE_COLS 17")
    lines.append("#define NORMONE_N 51")
    lines.append("#define NORMONE_R 21")
    lines.append("#define NORMONE_K 30")
    lines.append("#define NORMONE_NUM_ORBITS 2")
    lines.append("")
    lines.append("static const uint8_t NORMONE_H[NORMONE_R][NORMONE_N] = {")
    for r in range(21):
        comma = "," if r < 20 else ""
        lines.append("    " + fmt_u8_arr(H[r]) + comma)
    lines.append("};")
    lines.append("")
    lines.append("typedef struct {")
    lines.append("    const char *name;")
    lines.append("    int orbit_d;")
    lines.append("    int col_d;")
    lines.append("    int erased4[4];")
    lines.append("    int target_idx;")
    lines.append("    /* Direct 8-bit F_2-linear images for Site-0 local shards j=0..16 (zero on erased cols) */")
    lines.append("    uint8_t local_basis_img[NORMONE_COLS][8];")
    lines.append("    /* Phase-1 Site-2 remote helper specs (Site 1 is identically 0 bits across all 17 cols) */")
    lines.append("    uint8_t s2_b_bits[NORMONE_COLS];")
    lines.append("    uint8_t s2_betas[NORMONE_COLS][8];")
    lines.append("    uint8_t s2_weights[NORMONE_COLS][8];")
    lines.append("    /* Phase-2 complementary 4b specs & biorthogonal dual weights on (2,0) and (2,col_d) */")
    lines.append("    uint8_t p2_a_betas[4];")
    lines.append("    uint8_t p2_b_betas[4];")
    lines.append("    uint8_t dual_a_p1[4];")
    lines.append("    uint8_t dual_a_p2[4];")
    lines.append("    uint8_t dual_b_p1[4];")
    lines.append("    uint8_t dual_b_p2[4];")
    lines.append("} NormOne68bScheme;")
    lines.append("")
    lines.append("static const NormOne68bScheme NORMONE_68B_SCHEMES[NORMONE_NUM_ORBITS] = {")

    for idx, sc in enumerate(schemes):
        lines.append("    {")
        lines.append(f'        "{sc["name"]}",')
        lines.append(f'        {sc["orbit_d"]}, {sc["col_d"]},')
        lines.append("        " + fmt_u8_arr(sc["erased4"]) + f', {sc["target"]},')
        lines.append("        {")
        for j in range(17):
            c = "," if j < 16 else ""
            lines.append("            " + fmt_u8_arr(sc["local_basis_img"][j]) + c)
        lines.append("        },")
        lines.append("        " + fmt_u8_arr(sc["s2_b_bits"]) + ",")
        lines.append("        {")
        for j in range(17):
            c = "," if j < 16 else ""
            lines.append("            " + fmt_u8_arr(sc["s2_betas"][j]) + c)
        lines.append("        },")
        lines.append("        {")
        for j in range(17):
            c = "," if j < 16 else ""
            lines.append("            " + fmt_u8_arr(sc["s2_weights"][j]) + c)
        lines.append("        },")
        lines.append("        " + fmt_u8_arr(sc["p2_a_betas"]) + ",")
        lines.append("        " + fmt_u8_arr(sc["p2_b_betas"]) + ",")
        lines.append("        " + fmt_u8_arr(sc["dual_a_p1"]) + ",")
        lines.append("        " + fmt_u8_arr(sc["dual_a_p2"]) + ",")
        lines.append("        " + fmt_u8_arr(sc["dual_b_p1"]) + ",")
        lines.append("        " + fmt_u8_arr(sc["dual_b_p2"]))
        end_c = "," if idx + 1 < len(schemes) else ""
        lines.append("    }" + end_c)

    lines.append("};")
    lines.append("")
    lines.append("#endif /* BENCH_NORMONE_68B_TABLES_H */")
    lines.append("")

    out_path = base_dir / "bench_normone_68b_tables.h"
    out_path.write_text("\n".join(lines))
    print(f"Generated {out_path} ({len(lines)} lines) for {len(schemes)} semilinear orbit representatives.")


if __name__ == "__main__":
    main()
