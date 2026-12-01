#!/usr/bin/env python3
"""Generate Section 5 of lean/VdwCerts/AdvancedFrontiers.lean from Cycle 5 verified
JSON artifacts (offdiag_plateau20.json, rado_and_cyclic_frontiers.json,
essential_gap_anatomy.json, and certificates/*.json).
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERTS_DIR = ROOT / "certificates"
RESULTS_DIR = ROOT / "results"
LEAN_PATH = ROOT / "lean" / "VdwCerts" / "AdvancedFrontiers.lean"
ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"
MARKER = "/-! ## 5. Cycle 5 Kernel-Verified Certificates & UNSAT Refutations -/"


def fmt_array(xs: list[int], per_line: int = 32, indent: str = "  ", max_chunk: int = 80) -> str:
    def flat(sub: list[int]) -> str:
        if not sub:
            return "#[]"
        chunks = [", ".join(str(v) for v in sub[i : i + per_line]) for i in range(0, len(sub), per_line)]
        if len(chunks) == 1:
            return f"#[{chunks[0]}]"
        return "#[\n" + indent + (",\n" + indent).join(chunks) + "\n]"

    if len(xs) <= max_chunk:
        return flat(xs)
    parts = [flat(xs[i : i + max_chunk]) for i in range(0, len(xs), max_chunk)]
    return "(\n" + "\n++\n".join(parts) + "\n)"


def fmt_triples(ts: list[list[int]] | list[tuple[int, int, int]], per_line: int = 8) -> str:
    chunks = [", ".join(f"({a}, {b}, {c})" for a, b, c in ts[i : i + per_line]) for i in range(0, len(ts), per_line)]
    return "#[\n  " + (",\n  ").join(chunks) + "\n]"


def fmt_quads(qs: list[list[int]] | list[tuple[int, int, int, int]], per_line: int = 6, max_chunk: int = 75) -> str:
    def flat(sub) -> str:
        chunks = [", ".join(f"({a}, {b}, {c}, {d})" for a, b, c, d in sub[i : i + per_line]) for i in range(0, len(sub), per_line)]
        return "#[\n  " + (",\n  ").join(chunks) + "\n]"

    if len(qs) <= max_chunk:
        return flat(qs)
    parts = [flat(qs[i : i + max_chunk]) for i in range(0, len(qs), max_chunk)]
    return "(\n" + "\n++\n".join(parts) + "\n)"


def sim_dfs2_fix0(N: int, edges: list[list[int]]) -> tuple[bool, int]:
    """Exact mirror of Lean's dfs2UnsatFix0 to find exact minimal DFS steps."""
    steps = 0
    sys.setrecursionlimit(10000)

    def rec(col: list[int]) -> bool:
        nonlocal steps
        steps += 1
        for a, b, c in edges:
            va = col[a]
            if va < 2 and col[b] == va and col[c] == va:
                return True
        for i in range(len(edges) - 1, -1, -1):
            a, b, c = edges[i]
            va, vb, vc = col[a], col[b], col[c]
            if va < 2 and vb == va and vc == 2:
                nc = list(col); nc[c] = 1 - va
                return rec(nc)
            if va < 2 and vc == va and vb == 2:
                nc = list(col); nc[b] = 1 - va
                return rec(nc)
            if vb < 2 and vc == vb and va == 2:
                nc = list(col); nc[a] = 1 - vb
                return rec(nc)
        u = next((i for i in range(N - 1, -1, -1) if col[i] >= 2), None)
        if u is None:
            return False
        c0 = list(col); c0[u] = 0
        if not rec(c0):
            return False
        c1 = list(col); c1[u] = 1
        return rec(c1)

    init = [2] * N
    init[0] = 0
    ok = rec(init)
    return ok, steps


def sim_dfs2_4_fix0(N: int, quads: list[list[int]], max_calls: int = 200000) -> tuple[bool, int]:
    """Exact mirror of Lean's dfs2Unsat4Fix0."""
    steps = 0

    def rec(col: list[int]) -> bool:
        nonlocal steps
        steps += 1
        if steps > max_calls:
            return False
        for a, b, c, d in quads:
            va = col[a]
            if va < 2 and col[b] == va and col[c] == va and col[d] == va:
                return True
        for i in range(len(quads) - 1, -1, -1):
            a, b, c, d = quads[i]
            va, vb, vc, vd = col[a], col[b], col[c], col[d]
            if va < 2 and vb == va and vc == va and vd == 2:
                nc = list(col); nc[d] = 1 - va
                return rec(nc)
            if va < 2 and vb == va and vd == va and vc == 2:
                nc = list(col); nc[c] = 1 - va
                return rec(nc)
            if va < 2 and vc == va and vd == va and vb == 2:
                nc = list(col); nc[b] = 1 - va
                return rec(nc)
            if vb < 2 and vc == vb and vd == vb and va == 2:
                nc = list(col); nc[a] = 1 - vb
                return rec(nc)
        u = next((i for i in range(N - 1, -1, -1) if col[i] >= 2), None)
        if u is None:
            return False
        c0 = list(col); c0[u] = 0
        if not rec(c0):
            return False
        c1 = list(col); c1[u] = 1
        return rec(c1)

    init = [2] * N
    init[0] = 0
    ok = rec(init)
    return ok, steps


def load_col(filename: str) -> tuple[dict, list[int]]:
    data = json.loads((CERTS_DIR / filename).read_text())
    key = "palette" if "palette" in data else "coloring"
    return data, [ALPHABET.index(ch) for ch in data[key]]


def main() -> None:
    text = LEAN_PATH.read_text(encoding="utf-8")
    idx = text.find(MARKER)
    assert idx != -1, f"Marker not found in {LEAN_PATH}"
    prefix = text[: idx + len(MARKER)]

    lines = [prefix, ""]
    add = lines.append

    # 1. Off-diagonal plateau-20 certificates + S_20(67) non-disjointness
    offdiag_specs = [
        ("offdiag_w28_2x26_3_3_N63.json", "col_w28_63", "w28_2x26_3_3_gt_63"),
        ("offdiag_w29_2x27_3_3_N64.json", "col_w29_64", "w29_2x27_3_3_gt_64"),
        ("offdiag_w30_2x28_3_3_N67.json", "col_w30_67", "w30_2x28_3_3_gt_67"),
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

    p20 = json.loads((RESULTS_DIR / "offdiag_plateau20.json").read_text())
    masks_67 = p20["s20_67_masks"]
    add(f"def s20_67_masks : Array Nat := {fmt_array(masks_67, per_line=8, max_chunk=80)}")
    add("theorem S20_67_valid_family : checkMasksFamily 67 3 20 s20_67_masks = true := by native_decide")
    add(f"theorem S20_67_no_disjoint_pair : ∀ i j, i < {len(masks_67)} → j < {len(masks_67)} → Nat.land (idx s20_67_masks i) (idx s20_67_masks j) ≠ 0 :=")
    add(f"  checkNoDisjointPairN_sound {len(masks_67)} s20_67_masks (by native_decide)")
    add("")

    # 2. New Rado avoidance certificates + MUS 4k+3 UNSAT proofs
    hom_specs = [
        ("rado_R2_k4_N18.json", "col_R2_k4_18", "shapes_R2_k4", "R2_k4_gt_18"),
        ("rado_R2_k9_N40.json", "col_R2_k9_40", "shapes_R2_k9", "R2_k9_gt_40"),
        ("rado_R2_k10_N44.json", "col_R2_k10_44", "shapes_R2_k10", "R2_k10_gt_44"),
        ("rado_R2_k11_N48.json", "col_R2_k11_48", "shapes_R2_k11", "R2_k11_gt_48"),
        ("rado_R2_k12_N50.json", "col_R2_k12_50", "shapes_R2_k12", "R2_k12_gt_50"),
        ("rado_R3_k8_N89.json", "col_R3_k8_89", "shapes_R3_k8", "R3_k8_gt_89"),
    ]
    for fname, cvar, svar, thm in hom_specs:
        d, col = load_col(fname)
        shapes, r, N = d["shapes"], d["r"], d["N"]
        sh_lit = "#[" + ", ".join("#[" + ", ".join(str(x) for x in sh) + "]" for sh in shapes) + "]"
        add(f"def {svar} : Array (Array Nat) := {sh_lit}")
        add(f"def {cvar} : Array Nat := {fmt_array(col)}")
        add(f"theorem {thm} : IsHomothetFree {r} {N} {svar} {cvar} := by")
        add(f"  exact checkHomothetFree_sound {r} {N} {svar} {cvar} (by native_decide)")
        add("")

    r2res = json.loads((RESULTS_DIR / "rado_and_cyclic_frontiers.json").read_text())
    mus_cores = r2res["rado2_universal"]["mus_cores"]
    for key, var, thm in [
        ("k4_N19", "rado_mus_k4_N19", "R2_k4_le_19"),
        ("k12_N51", "rado_mus_k12_N51", "R2_k12_le_51"),
        ("k16_N67", "rado_mus_k16_N67", "R2_k16_le_67"),
    ]:
        info = mus_cores.get(key)
        if not info or "mus_edges" not in info:
            continue
        k_val, N_val, edges = info["k"], info["N"], info["mus_edges"]
        ok, steps = sim_dfs2_fix0(N_val, edges)
        print(f"  Sim dfs2UnsatFix0 {key}: ok={ok}, steps={steps}", flush=True)
        if ok and steps <= 15000:
            fuel = max(500, steps + 100)
            add(f"def {var} : Array (Nat × Nat × Nat) := {fmt_triples(edges)}")
            add(f"theorem {thm} : ∀ f, AvoidsRado2Fn {k_val} {N_val} f → False :=")
            add(f"  refute_avoidsRado2_of_dfs {k_val} {N_val} {fuel} {var} (by omega) (by native_decide) (by native_decide) (by native_decide)")
            add("")

    # 3. Sparse minimal difference set UNSAT for W(2, 4) = 35
    gap_path = RESULTS_DIR / "essential_gap_anatomy.json"
    if gap_path.exists():
        gres = json.loads(gap_path.read_text())
        lat24 = gres["minimal_forcing_families"]["W24_lattice"]
        quads = lat24["best_D_quads"]
        best_D = lat24["best_D"]
        ok4, steps4 = sim_dfs2_4_fix0(35, quads)
        print(f"  Sim dfs2Unsat4Fix0 W(2,4; D={best_D}): ok={ok4}, steps={steps4}, quads={len(quads)}", flush=True)
        assert ok4, "Sparse W(2,4) quads failed dfs2Unsat4Fix0!"
        fuel4 = max(1000, steps4 + 200)
        add(f"def w24_sparse_quads : Array (Nat × Nat × Nat × Nat) := {fmt_quads(quads)}")
        add("theorem W_2_4_sparse_diff_le_35 : ∀ col, ValidPalette 2 35 col →")
        add("    (∀ i, i < w24_sparse_quads.size → let q := idxQuad w24_sparse_quads i;")
        add("      ¬ (idx col q.1 = idx col q.2.1 ∧ idx col q.2.1 = idx col q.2.2.1 ∧ idx col q.2.2.1 = idx col q.2.2.2)) → False :=")
        add(f"  dfs2Unsat4Fix0_refutes 35 w24_sparse_quads {fuel4} (by native_decide) (by native_decide)")
        add("")

    # 4. Injective cyclic witness matching cyclic_Wc_5_2_M176.json byte-for-byte
    d_wc52, col_wc52 = load_col("cyclic_Wc_5_2_M176.json")
    assert d_wc52["M"] == 176
    add(f"def wc52_cert_arr : Array Nat := {fmt_array(col_wc52)}")
    add("theorem Wc_5_2_gt_176_cert : IsInjectiveCyclicKapFree 2 5 176 wc52_cert_arr :=")
    add("  checkInjectiveCyclicKapFree_sound 2 5 176 wc52_cert_arr (by native_decide)")
    add("")

    add("end VdwCerts")
    add("")
    LEAN_PATH.write_text("\n".join(lines), encoding="utf-8")
    print(f"Wrote {len(lines)} lines to {LEAN_PATH}", flush=True)


if __name__ == "__main__":
    main()
