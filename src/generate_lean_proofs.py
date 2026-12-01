#!/usr/bin/env python3
"""Generate formal Lean 4 certificate proofs (lean/VdwCerts/Certificates.lean)
directly from verified JSON certificates in certificates/ and exact enumerated
extremal k-AP-free bitmask families S_17(54), S_18(57), S_19(62).
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from diagonal_constructive import (
    build_rabung_4ap,
    build_rabung_cyclic_4ap,
    build_w24_coloring,
    find_alpha4_subset_zm,
)
from offdiag_exact_packing import enumerate_exact_kap_free

CERTS_DIR = ROOT / "certificates"
OUT_PATH = ROOT / "lean" / "VdwCerts" / "Certificates.lean"
ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"


def _fmt_flat_array(xs: list[int], per_line: int = 32, indent: str = "  ") -> str:
    if not xs:
        return "#[]"
    chunks = []
    for i in range(0, len(xs), per_line):
        chunks.append(", ".join(str(v) for v in xs[i : i + per_line]))
    if len(chunks) == 1:
        return f"#[{chunks[0]}]"
    joined = (",\n" + indent).join(chunks)
    return f"#[\n{indent}{joined}\n]"


def fmt_array(xs: list[int], per_line: int = 32, indent: str = "  ", max_chunk: int = 100) -> str:
    if len(xs) <= max_chunk:
        return _fmt_flat_array(xs, per_line=per_line, indent=indent)
    parts = [_fmt_flat_array(xs[i : i + max_chunk], per_line=per_line, indent=indent) for i in range(0, len(xs), max_chunk)]
    return "(\n" + ("\n++\n").join(parts) + "\n)"


def fmt_triples(ts: list[tuple[int, int, int]], per_line: int = 8, indent: str = "  ") -> str:
    chunks = []
    for i in range(0, len(ts), per_line):
        chunks.append(", ".join(f"({a}, {b}, {c})" for a, b, c in ts[i : i + per_line]))
    joined = (",\n" + indent).join(chunks)
    return f"#[\n{indent}{joined}\n]"


def load_col(filename: str) -> tuple[dict, list[int]]:
    data = json.loads((CERTS_DIR / filename).read_text())
    key = "palette" if "palette" in data else "coloring"
    arr = [ALPHABET.index(ch) for ch in data[key]]
    return data, arr


def rado_edges(k: int, N: int) -> list[tuple[int, int, int]]:
    edges = set()
    for shape in ([0, 1, k + 1], [0, k, k + 1]):
        amax = max(shape)
        for d in range(1, (N - 1) // amax + 1):
            for b in range(N - d * amax):
                edges.add(tuple(b + d * s for s in shape))
    return sorted(edges)


def main() -> None:
    lines: list[str] = []
    add = lines.append

    add("import VdwCerts.Basic")
    add("")
    add("namespace VdwCerts")
    add("")
    add("/-! ## 1. Exact Small Benchmark W(2, 3) = 9 & Sparse 9-Point 2-Forcing Shape -/")
    add("")
    add("def w23_witness : Array Nat := #[0, 0, 1, 1, 0, 0, 1, 1]")
    add("")
    add("theorem W_2_3_eq_9 : IsKapFreeColoring 2 3 8 w23_witness ∧ checkAll2ColoringsHave3AP 9 = true := by")
    add("  refine ⟨checkKapFreeColoring_sound 2 3 8 w23_witness (by omega) ?_, ?_⟩ <;> native_decide")
    add("")
    add("def sparse9_pts : Array Nat := #[0, 2, 3, 4, 5, 6, 7, 8, 10]")
    add("")
    add("theorem sparse9_2forcing : checkSubset2Forcing sparse9_pts = true := by native_decide")
    add("")

    add("/-! ## 2. Restricted-Gap Ceilings (kappa_sum) & Periodic Palettes -/")
    add("")
    ksum_specs = [
        ("ksum34_period37.json", "ksum34_pal", "ksum_3_4_ge_36", 76),
        ("ksum43_period97.json", "ksum43_pal", "ksum_4_3_ge_96", 293),
        ("ksum52_K43_period44.json", "ksum52_pal", "ksum_5_2_ge_43", 178),
        ("ksum62_K225_period226.json", "ksum62_pal", "ksum_6_2_ge_225", 1132),
    ]
    for fname, var, thm, wrt in ksum_specs:
        d, pal = load_col(fname)
        r, t, K, m = d["r"], d["t"], d["K"], len(pal)
        add(f"def {var} : Array Nat := {fmt_array(pal)}")
        add(f"theorem {thm} : IsPeriodicRestrictedGapFree {r} {t} {K} {m} {var} := by")
        add(f"  exact checkPeriodicKapFree_sound {r} {t} {K} {m} {var} (by native_decide)")
        add(f"theorem {thm}_infinite : ∀ a d, 1 ≤ d → d ≤ {K} → ¬ (∀ j, j < {t} → periodicExt {var} (a + j * d) = periodicExt {var} a) :=")
        add(f"  periodicExt_avoids_gap {r} {t} {K} {m} {var} {thm}")
        add(f"theorem {thm}_ceiling : ∀ a d, d > 0 → a + ({t} - 1) * d < {wrt} → 1 ≤ d ∧ d ≤ {K + 1} :=")
        add(f"  ksum_upper_bound_from_vdw {t} {K + 1} {wrt} (by omega) (by omega)")
        add("")

    add("/-! ## 3. Off-Diagonal Avoidance Certificates -/")
    add("")
    offdiag_specs = [
        ("offdiag_w22_2x20_3_3_N53.json", "col_w22_53", "w22_2x20_3_3_gt_53"),
        ("offdiag_w23_2x21_3_3_N56.json", "col_w23_56", "w23_2x21_3_3_gt_56"),
        ("offdiag_w24_2x22_3_3_N57.json", "col_w24_57", "w24_2x22_3_3_gt_57"),
        ("offdiag_w25_2x23_3_3_N58.json", "col_w25_58", "w25_2x23_3_3_gt_58"),
        ("offdiag_w26_2x24_3_3_N61.json", "col_w26_61", "w26_2x24_3_3_gt_61"),
        ("offdiag_w27_2x25_3_3_N62.json", "col_w27_62", "w27_2x25_3_3_gt_62"),
        ("offdiag_w10_2x7_3x3_N55.json", "col_w10_333_55", "w10_2x7_333_gt_55"),
        ("offdiag_w11_2x8_3x3_N56.json", "col_w11_333_56", "w11_2x8_333_gt_56"),
        ("offdiag_w9_2x7_4_4_N67.json", "col_w9_44_67", "w9_2x7_44_gt_67"),
        ("offdiag_w10_2x8_4_4_N68.json", "col_w10_44_68", "w10_2x8_44_gt_68"),
    ]
    for fname, var, thm in offdiag_specs:
        d, col = load_col(fname)
        ks = d["ks"]
        k_big = ks[0]
        s = sum(1 for x in ks if x == k_big)
        t = len(ks) - s
        N = d["N"]
        assert ks == [k_big] * s + [2] * t
        add(f"def {var} : Array Nat := {fmt_array(col)}")
        add(f"theorem {thm} : IsOffDiagColoring {s} {t} {k_big} {N} {var} := by")
        add(f"  exact checkOffDiagColoring_sound {s} {t} {k_big} {N} {var} (by omega) (by native_decide)")
        add("")

    add("/-! ## 4. Off-Diagonal Extremal Bitmask Non-Disjointness Certificates -/")
    add("")
    enum_specs = [
        (54, 3, 17, "S17_54"),
        (57, 3, 18, "S18_57"),
        (62, 3, 19, "S19_62"),
    ]
    for N, k, size, var in enum_specs:
        res = enumerate_exact_kap_free(N, k, size, time_budget=60.0, max_sets=5000)
        assert res["complete"] and res["dual_verified"], f"Failed enum {var}"
        masks = res["masks"]
        add(f"def {var}_masks : Array Nat := {fmt_array(masks, per_line=8, max_chunk=80)}")
        add(f"theorem {var}_valid_family : checkMasksFamily {N} {k} {size} {var}_masks = true := by native_decide")
        add(f"theorem {var}_no_disjoint_pair : ∀ i j, i < {len(masks)} → j < {len(masks)} → Nat.land (idx {var}_masks i) (idx {var}_masks j) ≠ 0 :=")
        add(f"  checkNoDisjointPairN_sound {len(masks)} {var}_masks (by native_decide)")
        add("")

    add("/-! ## 5. Gallai & Rado Avoidance Certificates + Exact R_2(k=6,7,8) UNSAT Proofs -/")
    add("")
    hom_specs = [
        ("frontier_G3_0_1_7_N96.json", "col_G3_017_96", "shapes_G3_017", "G3_017_gt_96"),
        ("frontier_G3_0_2_7_N100.json", "col_G3_027_100", "shapes_G3_027", "G3_027_gt_100"),
        ("frontier_G4_0_1_3_N96.json", "col_G4_013_96", "shapes_G4_013", "G4_013_gt_96"),
        ("rado_R2_k6_N28.json", "col_R2_k6_28", "shapes_R2_k6", "R2_k6_gt_28"),
        ("rado_R2_k7_N32.json", "col_R2_k7_32", "shapes_R2_k7", "R2_k7_gt_32"),
        ("rado_R2_k8_N34.json", "col_R2_k8_34", "shapes_R2_k8", "R2_k8_gt_34"),
        ("rado_R3_k6_N68.json", "col_R3_k6_68", "shapes_R3_k6", "R3_k6_gt_68"),
        ("rado_R3_k7_N96.json", "col_R3_k7_96", "shapes_R3_k7", "R3_k7_gt_96"),
    ]
    for fname, cvar, svar, thm in hom_specs:
        d, col = load_col(fname)
        shapes = d["shapes"]
        r = d["r"]
        N = d["N"]
        sh_lit = "#[" + ", ".join("#[" + ", ".join(str(x) for x in sh) + "]" for sh in shapes) + "]"
        add(f"def {svar} : Array (Array Nat) := {sh_lit}")
        add(f"def {cvar} : Array Nat := {fmt_array(col)}")
        add(f"theorem {thm} : IsHomothetFree {r} {N} {svar} {cvar} := by")
        add(f"  exact checkHomothetFree_sound {r} {N} {svar} {cvar} (by native_decide)")
        add("")

    for k, N, thm in [(6, 29, "R2_k6_le_29"), (7, 33, "R2_k7_le_33"), (8, 35, "R2_k8_le_35")]:
        es = rado_edges(k, N)
        evar = f"rado_edges_k{k}_N{N}"
        add(f"def {evar} : Array (Nat × Nat × Nat) := {fmt_triples(es)}")
        add(f"theorem {thm} : ∀ target, ValidPalette 2 {N} target → (∀ i, i < {len(es)} → let e := idxTriple {evar} i; ¬ (idx target e.1 = idx target e.2.1 ∧ idx target e.2.1 = idx target e.2.2)) → False :=")
        add(f"  dfs2Unsat_refutes {N} {evar} 2000 (by native_decide) (by native_decide)")
        add("")

    add("/-! ## 6. Diagonal k=4 Constructive Building Blocks & Fractional Blow-Up Proofs -/")
    add("")
    c24 = build_w24_coloring()
    add(f"def w24_witness : Array Nat := {fmt_array(c24)}")
    add("theorem W_2_4_gt_34 : IsKapFreeColoring 2 4 34 w24_witness := by")
    add("  exact checkKapFreeColoring_sound 2 4 34 w24_witness (by omega) (by native_decide)")
    add("")

    chi349 = build_rabung_cyclic_4ap(349, 4, 2)
    xu_pals = [[c, c + 4] for c in chi349]
    xu_chunks = []
    for i in range(0, len(xu_pals), 80):
        block = ",\n  ".join("#[" + ", ".join(str(x) for x in row) + "]" for row in xu_pals[i : i + 80])
        xu_chunks.append(f"#[\n  {block}\n]")
    xu_lit = "(\n" + "\n++\n".join(xu_chunks) + "\n)"
    add(f"def z349_reverse_xu_pals : Array (Array Nat) := {xu_lit}")
    add("theorem Z349_reverse_xu_supports_valid : CyclicSupportAvoidsAP 349 4 2 8 z349_reverse_xu_pals := by")
    add("  exact checkCyclicSupports_sound 349 4 2 8 z349_reverse_xu_pals (by native_decide)")
    add("")
    add("theorem W_8_4_gt_11866_via_blowup : IsKapFreeFn 8 4 (349 * 34) (blowupAt z349_reverse_xu_pals w24_witness 349) :=")
    add("  fractional_blowup_sound 349 34 2 8 4 z349_reverse_xu_pals w24_witness (by omega) Z349_reverse_xu_supports_valid (array_to_fn_kapfree 2 4 34 w24_witness W_2_4_gt_34)")
    add("")

    bct_pals = [[3, 4, 5, 6, 7, 8], [0, 1, 2, 6, 7, 8], [0, 1, 2, 3, 4, 5]]
    bct_lit = "#[" + ", ".join("#[" + ", ".join(str(x) for x in row) + "]" for row in bct_pals) + "]"
    add(f"def bct3_pals_9_6 : Array (Array Nat) := {bct_lit}")
    add("theorem BCT_q3_9_6_supports_valid : CyclicSupportAvoidsAP 3 4 6 9 bct3_pals_9_6 := by")
    add("  exact checkCyclicSupports_sound 3 4 6 9 bct3_pals_9_6 (by native_decide)")
    add("")

    supports_10 = [{c % 5, (c + 1) % 5, (c + 2) % 5} for c in range(5)] * 2
    pals_10 = [[c for c in range(10) if j in supports_10[c]] for j in range(5)]
    p10_lit = "#[\n  " + ",\n  ".join("#[" + ", ".join(str(x) for x in row) + "]" for row in pals_10) + "\n]"
    add(f"def z5_pals_10_6 : Array (Array Nat) := {p10_lit}")
    add("theorem Z5_fractional_supports_valid : CyclicSupportAvoidsAP 5 4 6 10 z5_pals_10_6 := by")
    add("  exact checkCyclicSupports_sound 5 4 6 10 z5_pals_10_6 (by native_decide)")
    add("")

    s11 = find_alpha4_subset_zm(11, 6)
    shifts_11 = [{(a + c) % 11 for a in s11} for c in range(11)]
    pals_11 = [[c for c in range(11) if j in shifts_11[c]] for j in range(11)]
    p11_lit = "#[\n  " + ",\n  ".join("#[" + ", ".join(str(x) for x in row) + "]" for row in pals_11) + "\n]"
    add(f"def z11_pals_11_6 : Array (Array Nat) := {p11_lit}")
    add("theorem Z11_fractional_supports_valid : CyclicSupportAvoidsAP 11 4 6 11 z11_pals_11_6 := by")
    add("  exact checkCyclicSupports_sound 11 4 6 11 z11_pals_11_6 (by native_decide)")
    add("")

    c64 = build_rabung_4ap(3259, 6, 3)
    c64_str = "".join(str(x) for x in c64)
    add(f'def rabung_w64_witness : Array Nat := decodeDigits "{c64_str}"')
    add("theorem W_6_4_gt_9778 : IsKapFreeColoring 6 4 9778 rabung_w64_witness := by")
    add("  exact checkKapFreeColoring_sound 6 4 9778 rabung_w64_witness (by omega) (by native_decide)")
    add("")
    add("theorem W_9_4_gt_29334_via_blowup : IsKapFreeFn 9 4 (3 * 9778) (blowupAt bct3_pals_9_6 rabung_w64_witness 3) :=")
    add("  fractional_blowup_sound 3 9778 6 9 4 bct3_pals_9_6 rabung_w64_witness (by omega) BCT_q3_9_6_supports_valid (array_to_fn_kapfree 6 4 9778 rabung_w64_witness W_6_4_gt_9778)")
    add("")
    add("theorem W_10_4_gt_48890_via_blowup : IsKapFreeFn 10 4 (5 * 9778) (blowupAt z5_pals_10_6 rabung_w64_witness 5) :=")
    add("  fractional_blowup_sound 5 9778 6 10 4 z5_pals_10_6 rabung_w64_witness (by omega) Z5_fractional_supports_valid (array_to_fn_kapfree 6 4 9778 rabung_w64_witness W_6_4_gt_9778)")
    add("")
    add("theorem W_11_4_gt_107558_via_blowup : IsKapFreeFn 11 4 (11 * 9778) (blowupAt z11_pals_11_6 rabung_w64_witness 11) :=")
    add("  fractional_blowup_sound 11 9778 6 11 4 z11_pals_11_6 rabung_w64_witness (by omega) Z11_fractional_supports_valid (array_to_fn_kapfree 6 4 9778 rabung_w64_witness W_6_4_gt_9778)")
    add("")
    add("end VdwCerts")
    add("")

    OUT_PATH.write_text("\n".join(lines))
    print(f"Wrote {len(lines)} lines to {OUT_PATH}")


if __name__ == "__main__":
    main()
