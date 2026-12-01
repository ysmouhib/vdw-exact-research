#!/usr/bin/env python3
"""Cycle 4: Independent clean-room UNSAT refutation audit & dual-solver verification.

Re-encodes small/medium exact UNSAT theorems from first principles (without relying on
advanced solver heuristics) and confirms UNSAT on two independent solvers (cadical195 + glucose42).
Also audits all exact set-packing UNSAT records in results/offdiag_exact_packing.json.
"""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from offdiag_exact_packing import enumerate_exact_kap_free, verify_subset_kap_free
from vdw_unsat_engine import encode_coloring_cnf, solve_cms511, solve_single

RESULTS_PATH = ROOT / "results" / "cleanroom_unsat_audit.json"
PACKING_RESULTS = ROOT / "results" / "offdiag_exact_packing.json"
CYCLE3_RESULTS = ROOT / "results" / "gallai_rado_cycle3.json"


def cleanroom_unbroken_cnf(shapes: list[tuple[int, ...]], r: int, N: int) -> list[list[int]]:
    """Minimal textbook exactly-one definition CNF with zero symmetry breaking or aux variables."""
    v = lambda p, c: p * r + c + 1
    cls: list[list[int]] = []
    for p in range(N):
        cls.append([v(p, c) for c in range(r)])
        for c1 in range(r):
            for c2 in range(c1 + 1, r):
                cls.append([-v(p, c1), -v(p, c2)])
    seen: set[tuple[int, ...]] = set()
    for s in shapes:
        amax = max(s)
        for k in range(1, (N - 1) // amax + 1):
            for b in range(N - k * amax):
                H = tuple(b + k * a for a in s)
                if H in seen:
                    continue
                seen.add(H)
                for c in range(r):
                    cls.append([-v(pos, c) for pos in H])
    return cls


def verify_triple_unsat(
    name: str, shapes: list[tuple[int, ...]], r: int, N: int, *, use_linear_sym: bool = False
) -> dict:
    if not use_linear_sym:
        cls = cleanroom_unbroken_cnf(shapes, r, N)
        mode = "cleanroom_unbroken"
    else:
        cls, _, _ = encode_coloring_cnf(shapes, r, N, sym_mode="linear", order_mode="center_out")
        mode = "linear_center_out"

    st_cad, _, i_cad = solve_single(cls, "cadical195", time_limit=150.0)
    st_glu, _, i_glu = solve_single(cls, "glucose42", time_limit=150.0)
    cms_threads = 4 if use_linear_sym else 2
    cms_limit = 420.0 if use_linear_sym else (240.0 if N >= 57 else 150.0)
    st_cms, _, i_cms = solve_cms511(cls, time_limit=cms_limit, threads=cms_threads)
    assert st_cad == "UNSAT" and st_glu == "UNSAT" and st_cms == "UNSAT", (
        f"Cleanroom UNSAT failed for {name} (N={N}, mode={mode}): "
        f"cadical195={st_cad}, glucose42={st_glu}, cms511={st_cms}"
    )
    print(
        f"  [UNSAT OK] {name:20s} N={N:3d} ({mode}): "
        f"cadical195={i_cad['time']:.3f}s, glucose42={i_glu['time']:.3f}s, "
        f"cms511(t={cms_threads})={i_cms['time']:.3f}s",
        flush=True,
    )
    return {
        "name": name,
        "N": N,
        "r": r,
        "shapes": [list(s) for s in shapes],
        "mode": mode,
        "cadical195": st_cad,
        "cadical195_time": round(i_cad["time"], 3),
        "glucose42": st_glu,
        "glucose42_time": round(i_glu["time"], 3),
        "cms511": st_cms,
        "cms511_threads": cms_threads,
        "cms511_time": round(i_cms["time"], 3),
    }


def verify_cms511_enum_52() -> dict:
    """Cross-check extremal 3-AP-free set count on N=52, size=17 with direct pycryptosat."""
    import pycryptosat

    N, size = 52, 17
    t0 = time.perf_counter()
    base_cls = [
        [-(a), -(a + d), -(a + 2 * d)]
        for d in range(1, (N - 1) // 2 + 1)
        for a in range(1, N + 1 - 2 * d)
    ]
    cnf = CardEnc.equals(lits=list(range(1, N + 1)), bound=size, top_id=N, encoding=EncType.totalizer)
    s = pycryptosat.Solver(threads=1, verbose=0)
    for c in base_cls + cnf.clauses:
        s.add_clause(c)
    cms_masks: list[int] = []
    while True:
        sat, sol = s.solve()
        if not sat:
            assert sat is False
            break
        pts = [i for i in range(1, N + 1) if sol[i]]
        mask = sum(1 << (i - 1) for i in pts)
        assert len(pts) == size and verify_subset_kap_free(mask, N, 3)
        cms_masks.append(mask)
        s.add_clause([-i for i in pts])
    dt = time.perf_counter() - t0

    ref = enumerate_exact_kap_free(N, 3, size)
    assert len(cms_masks) == 50 and set(cms_masks) == set(ref["masks"])
    print(f"  [CMS511 ENUM OK] S_17(52): {len(cms_masks)} sets match dual PySAT enum identically ({dt:.3f}s)", flush=True)
    return {"N": N, "size": size, "count": len(cms_masks), "exact_match_pysat": True, "time_s": round(dt, 3)}


def main() -> None:
    print("=== 1. Clean-Room Triple-Solver UNSAT Verification ===", flush=True)
    cases = [
        ("W(2,3)", [(0, 1, 2)], 2, 9, False),
        ("W(3,3)", [(0, 1, 2)], 3, 27, False),
        ("W(2,4)", [(0, 1, 2, 3)], 2, 35, False),
        ("R3(z+2x=3y)", [(0, 1, 3), (0, 2, 3)], 3, 29, False),
        ("G2({0,1,6})", [(0, 1, 6)], 2, 25, False),
        ("G2({0,1,7})", [(0, 1, 7)], 2, 29, False),
        ("G2({0,2,7})", [(0, 2, 7)], 2, 29, False),
        ("G3({0,1,4})", [(0, 1, 4)], 3, 57, False),
        ("G3({0,2,5})", [(0, 2, 5)], 3, 77, True),
    ]

    # Add newly settled Rado / Gallai exact UNSAT claims from Cycle 3
    if CYCLE3_RESULTS.exists():
        c3 = json.loads(CYCLE3_RESULTS.read_text())
        for key, rec in c3.get("rado_exact", {}).items():
            if "exact_value" in rec:
                r = 2 if key.startswith("R2_") else 3
                shapes = [tuple(s) for s in rec["shapes"]]
                cases.append((rec["name"], shapes, r, rec["exact_value"], r >= 3))
        for fname, frec in c3.get("frontiers", {}).items():
            if "exact_value" in frec:
                # Re-check exact frontier UNSAT if any settled!
                if fname == "G3({0,1,7})":
                    cases.append((fname, [(0, 1, 7)], 3, frec["exact_value"], True))
                elif fname == "G3({0,2,7})":
                    cases.append((fname, [(0, 2, 7)], 3, frec["exact_value"], True))
                elif fname == "G3({0,1,6})":
                    cases.append((fname, [(0, 1, 6)], 3, frec["exact_value"], True))

    unsat_audit = [verify_triple_unsat(n, sh, r, N, use_linear_sym=lin) for n, sh, r, N, lin in cases]
    cms_enum_check = verify_cms511_enum_52()

    print("\n=== 2. Auditing Set-Packing Dual-Verification Records ===", flush=True)
    pack_audit = {}
    if PACKING_RESULTS.exists():
        pr = json.loads(PACKING_RESULTS.read_text())
        thresholds = pr.get("campaign_1a", {}).get("thresholds", {})
        for tkey, trec in thresholds.items():
            if "exact_w" not in trec and tkey != "t19_N52_calib":
                continue
            if tkey == "t19_N52_calib":
                step = trec
                w_val = 52
            else:
                w_val = trec["exact_w"]
                step = trec["steps"][str(w_val)]
            pairs = step.get("pairs", [])
            all_dual = all(
                p.get("dual0", False)
                and (p.get("dual1", False) if p.get("mode") == "all_pairs_disjoint" else p.get("mode") == "dual_solver_residual_unsat")
                for p in pairs
            )
            assert step.get("status") == "UNSAT" and all_dual and len(pairs) > 0, f"Audit failed for {tkey}"
            pack_audit[tkey] = {"exact_w": w_val, "pairs_count": len(pairs), "dual_verified_all": all_dual}
            print(f"  [PACKING AUDIT OK] {tkey}: exact_w={w_val}, checked_pairs={len(pairs)}, dual={all_dual}", flush=True)

    payload = {"cleanroom_unsat": unsat_audit, "cms511_enum_52": cms_enum_check, "packing_audit": pack_audit}
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"\nSaved clean-room UNSAT audit to {RESULTS_PATH}")


if __name__ == "__main__":
    main()
