#!/usr/bin/env python3
"""Controlled UNSAT ablation benchmark comparing ysmouhib baseline vs new methods."""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from vdw_unsat_engine import encode_coloring_cnf, portfolio_solve, solve_single

RESULTS_PATH = ROOT / "results" / "ablation_benchmark.json"


def run_benchmark() -> None:
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)

    # First verify that {0,2,3,4,5,6,7,8,10} is 2-forcing for 3-APs
    from vdw_unsat_engine import verify_coloring_direct
    c_sparse, _, _ = encode_coloring_cnf(
        [(0, 1, 2)], 2, 11, sym_mode="none", at_most_one=True
    )
    # Build explicit 2-coloring check on {0,2,3,4,5,6,7,8,10}
    sparse_pts = (0, 2, 3, 4, 5, 6, 7, 8, 10)
    aps_sparse = [
        (a, b, c)
        for i, a in enumerate(sparse_pts)
        for j, b in enumerate(sparse_pts[i + 1 :], i + 1)
        for c in sparse_pts[j + 1 :]
        if b - a == c - b
    ]
    sparse_2forcing = all(
        any(len({(mask >> idx) & 1 for idx in (sparse_pts.index(a), sparse_pts.index(b), sparse_pts.index(c))}) == 1 for a, b, c in aps_sparse)
        for mask in range(1 << 9)
    )
    print(f"Verified sparse 9-point shape {sparse_pts} 2-forcing for 3-APs: {sparse_2forcing} ({len(aps_sparse)} 3-APs)")

    # Benchmark instances
    # For W(4,3)=76: r=4, so W(3,3)=27 -> every 27-AP has all 4 colors >= 1 time!
    # Also w(4; 2, 3,3,3)=40 -> every 40-AP has each color >= 2 times; w(5; 2,2, 3,3,3)=41 -> >= 3 times!
    # Also W(2,3)=9 -> every 9-AP has at least 1 of any 2 colors, and r_3(13)=7, r_3(20)=9, r_3(32)=13, r_3(51)=19.
    instances = [
        {
            "name": "W(3,3)=27",
            "shapes": [(0, 1, 2)],
            "r": 3,
            "N": 27,
            "sym_z2": True,
            "lbs": {9: 1, 14: 2, 17: 3, 20: 4, 21: 5, 24: 6, 25: 7},
            "ubs": {8: 4, 13: 7, 20: 9},
            "cover_shapes": [(0, 1, 2, 3, 4, 5, 6, 7, 8)],
            "timeout": 30.0,
        },
        {
            "name": "R3(z+2x=3y)=29",
            "shapes": [(0, 1, 3), (0, 2, 3)],
            "r": 3,
            "N": 29,
            "sym_z2": True,
            "lbs": {13: 1},
            "ubs": {},
            "cover_shapes": None,
            "timeout": 30.0,
        },
        {
            "name": "G3({0,1,4})=57",
            "shapes": [(0, 1, 4)],
            "r": 3,
            "N": 57,
            "sym_z2": False,
            "lbs": {17: 1},
            "ubs": {},
            "cover_shapes": None,
            "timeout": 60.0,
        },
        {
            "name": "G3({0,2,5})=77",
            "shapes": [(0, 2, 5)],
            "r": 3,
            "N": 77,
            "sym_z2": False,
            "lbs": {21: 1},  # G2({0,2,5}) = 4*5 + 1 = 21
            "ubs": {},
            "cover_shapes": None,
            "timeout": 40.0,
        },
        {
            "name": "W(4,3)=76",
            "shapes": [(0, 1, 2)],
            "r": 4,
            "N": 76,
            "sym_z2": True,
            "lbs": {27: 1, 40: 2, 41: 3},
            "ubs": {20: 9, 32: 13, 51: 19},
            "cover_shapes": None,
            "timeout": 40.0,
        },
    ]

    configs = [
        ("C0_ysmouhib_baseline", {"sym_mode": "quadratic_l2r", "order_mode": "left_to_right", "z2_pairs": 0, "use_cuts": False}),
        ("C1_linear_center_out", {"sym_mode": "linear", "order_mode": "center_out", "z2_pairs": 0, "use_cuts": False}),
        ("C2_center_out_Z2", {"sym_mode": "linear", "order_mode": "center_out", "z2_pairs": 18, "use_cuts": False}),
        ("C3_dyadic_center_Z2", {"sym_mode": "linear", "order_mode": "dyadic_center", "z2_pairs": 18, "use_cuts": False}),
        ("C4_full_cuts_center_Z2", {"sym_mode": "linear", "order_mode": "center_out", "z2_pairs": 18, "use_cuts": True}),
    ]

    records = []
    for inst in instances:
        print(f"\n=== {inst['name']} (r={inst['r']}, N={inst['N']}) ===", flush=True)
        for cname, cfg in configs:
            if not inst["sym_z2"] and cname in ("C2_center_out_Z2", "C3_dyadic_center_Z2"):
                continue
            z2 = cfg["z2_pairs"] if inst["sym_z2"] else 0
            lbs = inst["lbs"] if cfg["use_cuts"] else None
            ubs = inst["ubs"] if cfg["use_cuts"] else None
            cov = inst["cover_shapes"] if cfg["use_cuts"] else None
            clauses, nv, _ = encode_coloring_cnf(
                inst["shapes"],
                inst["r"],
                inst["N"],
                sym_mode=cfg["sym_mode"],
                order_mode=cfg["order_mode"],
                z2_pairs=z2,
                at_most_one=True,
                window_color_lb=lbs,
                window_color_ub=ubs,
                color_cover_shapes=cov,
                ladder_strides=(1, 2),
            )
            st, _, info = solve_single(clauses, "cadical195", time_limit=inst["timeout"])
            confl = info.get("stats", {}).get("conflicts")
            rec = {
                "instance": inst["name"],
                "config": cname,
                "vars": nv,
                "clauses": len(clauses),
                "status": st,
                "time_s": round(info["time"], 4),
                "conflicts": confl,
                "solver": "cadical195",
            }
            records.append(rec)
            print(
                f"  {cname:24s} vars={nv:5d} cls={len(clauses):6d} -> {st:7s} "
                f"{info['time']:7.3f}s  conflicts={confl}",
                flush=True,
            )

        # Also benchmark 12-worker parallel portfolio on W(4,3)=76 with C4 and C2!
        if inst["name"] in ("G3({0,2,5})=77", "W(4,3)=76"):
            for cname in ("C2_center_out_Z2", "C4_full_cuts_center_Z2"):
                cfg = dict(configs)[cname]
                z2 = cfg["z2_pairs"] if inst["sym_z2"] else 0
                lbs = inst["lbs"] if cfg["use_cuts"] else None
                ubs = inst["ubs"] if cfg["use_cuts"] else None
                clauses, nv, _ = encode_coloring_cnf(
                    inst["shapes"],
                    inst["r"],
                    inst["N"],
                    sym_mode=cfg["sym_mode"],
                    order_mode=cfg["order_mode"],
                    z2_pairs=z2,
                    at_most_one=True,
                    window_color_lb=lbs,
                    window_color_ub=ubs,
                    ladder_strides=(1, 2),
                )
                st, _, info = portfolio_solve(clauses, budget_seconds=60.0)
                rec = {
                    "instance": inst["name"],
                    "config": cname + "_portfolio",
                    "vars": nv,
                    "clauses": len(clauses),
                    "status": st,
                    "time_s": round(info["time"], 4),
                    "conflicts": info.get("stats", {}).get("conflicts"),
                    "solver": info.get("solver"),
                }
                records.append(rec)
                print(
                    f"  {cname+'_portfolio':24s} -> {st:7s} {info['time']:7.3f}s  winner={info.get('solver')}",
                    flush=True,
                )

    RESULTS_PATH.write_text(json.dumps({"sparse_2forcing": sparse_2forcing, "records": records}, indent=2) + "\n")
    print(f"\nSaved ablation benchmark to {RESULTS_PATH}")


def run_c5_supplement() -> None:
    """Benchmark C5_zero_aux_cover (no prefix ladders) and append to ablation_benchmark.json."""
    existing = json.loads(RESULTS_PATH.read_text()) if RESULTS_PATH.exists() else {"sparse_2forcing": True, "records": []}
    records = [r for r in existing["records"] if not r["config"].startswith("C5_zero_aux_cover")]

    c5_targets = [
        {"name": "G3({0,1,4})=57", "shapes": [(0, 1, 4)], "r": 3, "N": 57, "sym_z2": False, "M": 17, "timeout": 60.0, "portfolio_budget": None},
        {"name": "G3({0,2,5})=77", "shapes": [(0, 2, 5)], "r": 3, "N": 77, "sym_z2": False, "M": 21, "timeout": 40.0, "portfolio_budget": 60.0},
        {"name": "W(4,3)=76", "shapes": [(0, 1, 2)], "r": 4, "N": 76, "sym_z2": True, "M": 27, "timeout": 40.0, "portfolio_budget": 90.0},
    ]

    for inst in c5_targets:
        print(f"\n=== C5_zero_aux_cover: {inst['name']} (M={inst['M']}) ===", flush=True)
        clauses, nv, _ = encode_coloring_cnf(
            inst["shapes"],
            inst["r"],
            inst["N"],
            sym_mode="linear",
            order_mode="center_out",
            z2_pairs=18 if inst["sym_z2"] else 0,
            at_most_one=True,
            window_color_lb=None,
            window_color_ub=None,
            color_cover_shapes=[tuple(range(inst["M"]))],
        )
        st, _, info = solve_single(clauses, "cadical195", time_limit=inst["timeout"])
        confl = info.get("stats", {}).get("conflicts")
        records.append({
            "instance": inst["name"],
            "config": "C5_zero_aux_cover",
            "vars": nv,
            "clauses": len(clauses),
            "status": st,
            "time_s": round(info["time"], 4),
            "conflicts": confl,
            "solver": "cadical195",
        })
        print(f"  C5_zero_aux_cover        vars={nv:5d} cls={len(clauses):6d} -> {st:7s} {info['time']:7.3f}s  conflicts={confl}", flush=True)

        if inst["portfolio_budget"] is not None:
            st_p, _, info_p = portfolio_solve(clauses, budget_seconds=inst["portfolio_budget"])
            records.append({
                "instance": inst["name"],
                "config": "C5_zero_aux_cover_portfolio",
                "vars": nv,
                "clauses": len(clauses),
                "status": st_p,
                "time_s": round(info_p["time"], 4),
                "conflicts": info_p.get("stats", {}).get("conflicts"),
                "solver": info_p.get("solver"),
            })
            print(f"  C5_zero_aux_cover_portf  -> {st_p:7s} {info_p['time']:7.3f}s  winner={info_p.get('solver')}", flush=True)

    RESULTS_PATH.write_text(json.dumps({"sparse_2forcing": existing.get("sparse_2forcing", True), "records": records}, indent=2) + "\n")
    print(f"\nAppended C5_zero_aux_cover records to {RESULTS_PATH}")


if __name__ == "__main__":
    if "--c5-only" in sys.argv:
        run_c5_supplement()
    else:
        run_benchmark()
