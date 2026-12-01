#!/usr/bin/env python3
"""CryptoMiniSat 5.11 (pycryptosat==5.11.21) ablation & frontier campaign."""
from __future__ import annotations

import hashlib
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from offdiag_exact_packing import decode_joker_model, encode_joker_lean, save_offdiag_cert, verify_offdiag_coloring
from vdw_unsat_engine import (
    encode_coloring_cnf,
    extract_coloring,
    portfolio_solve,
    solve_cms511,
    solve_single,
    verify_coloring_direct,
)

RESULTS_PATH = ROOT / "results" / "cms511_campaign.json"
CERTS_DIR = ROOT / "certificates"


def save_frontier_cert(filename: str, name: str, shapes: list[tuple[int, ...]], r: int, col: list[int], method: str) -> str:
    col_str = "".join(str(c) for c in col)
    sha = hashlib.sha256(col_str.encode()).hexdigest()
    path = CERTS_DIR / filename
    payload = {
        "name": name,
        "shapes": [list(s) for s in shapes],
        "r": r,
        "N": len(col),
        "coloring": col_str,
        "sha256": sha,
        "method": method,
    }
    path.write_text(json.dumps(payload, indent=2) + "\n")
    return sha


def run_cms_ablation() -> list[dict]:
    print("=== 1. CryptoMiniSat 5.11 Ablation Benchmark ===", flush=True)
    instances = [
        {"name": "W(3,3)=27", "shapes": [(0, 1, 2)], "r": 3, "N": 27, "sym_z2": True, "M": 9, "timeout": 30.0},
        {"name": "R3(z+2x=3y)=29", "shapes": [(0, 1, 3), (0, 2, 3)], "r": 3, "N": 29, "sym_z2": True, "M": 13, "timeout": 30.0},
        {"name": "G3({0,1,4})=57", "shapes": [(0, 1, 4)], "r": 3, "N": 57, "sym_z2": False, "M": 17, "timeout": 60.0},
        {"name": "G3({0,2,5})=77", "shapes": [(0, 2, 5)], "r": 3, "N": 77, "sym_z2": False, "M": 21, "timeout": 90.0},
    ]

    configs = [
        ("C0_ysmouhib_baseline", {"sym_mode": "quadratic_l2r", "order_mode": "left_to_right", "z2_pairs": 0, "use_cov": False}),
        ("C1_linear_center_out", {"sym_mode": "linear", "order_mode": "center_out", "z2_pairs": 0, "use_cov": False}),
        ("C2_center_out_Z2", {"sym_mode": "linear", "order_mode": "center_out", "z2_pairs": 18, "use_cov": False}),
        ("C5_zero_aux_cover", {"sym_mode": "linear", "order_mode": "center_out", "z2_pairs": 18, "use_cov": True}),
    ]

    records = []
    for inst in instances:
        print(f"\n  --- {inst['name']} (timeout={inst['timeout']}s) ---", flush=True)
        for cname, cfg in configs:
            if not inst["sym_z2"] and cname == "C2_center_out_Z2":
                continue
            z2 = cfg["z2_pairs"] if inst["sym_z2"] else 0
            cov = [tuple(range(inst["M"]))] if cfg["use_cov"] else None
            cls, nv, _ = encode_coloring_cnf(
                inst["shapes"],
                inst["r"],
                inst["N"],
                sym_mode=cfg["sym_mode"],
                order_mode=cfg["order_mode"],
                z2_pairs=z2,
                at_most_one=True,
                color_cover_shapes=cov,
            )
            for threads in (1, 4):
                st, _, info = solve_cms511(cls, time_limit=inst["timeout"], threads=threads)
                rec = {
                    "instance": inst["name"],
                    "config": cname,
                    "threads": threads,
                    "vars": nv,
                    "clauses": len(cls),
                    "status": st,
                    "time_s": round(info["time"], 4),
                    "solver": f"cms511(t={threads})",
                }
                records.append(rec)
                print(
                    f"    {cname:22s} t={threads} vars={nv:4d} cls={len(cls):5d} -> {st:7s} {info['time']:7.3f}s",
                    flush=True,
                )
    return records


def run_cms_frontiers() -> dict:
    print("\n=== 2. CryptoMiniSat 5.11 Open & Single-Solver Frontiers ===", flush=True)
    out: dict = {}

    # A. Save verified N=68 and N=96 R3 certificates if missing, then test R3(z+6x=7y) N=69 with CMS 5.11!
    for k_rado, n_sat, fname, r_name in [
        (6, 68, "rado_R3_k6_N68.json", "R3(z+6x=7y)"),
        (7, 96, "rado_R3_k7_N96.json", "R3(z+7x=8y)"),
    ]:
        shapes = [(0, 1, k_rado + 1), (0, k_rado, k_rado + 1)]
        cp = CERTS_DIR / fname
        if not cp.exists():
            cls_s, _, _ = encode_coloring_cnf(shapes, 3, n_sat, sym_mode="linear", order_mode="center_out", z2_pairs=18)
            st_s, mod_s, info_s = portfolio_solve(cls_s, budget_seconds=60.0)
            assert st_s == "SAT" and mod_s is not None
            col_s = extract_coloring(mod_s, 3, n_sat)
            assert verify_coloring_direct(shapes, 3, col_s) == 0
            sha = save_frontier_cert(fname, r_name, shapes, 3, col_s, f"cdcl({info_s['solver']})")
            print(f"  Saved {fname} (SAT in {info_s['time']:.2f}s, sha={sha[:12]}...)", flush=True)
            out[f"cert_{fname}"] = {"N": n_sat, "status": "SAT", "sha256": sha}

    print("\n  --- Testing R3(z+6x=7y) at N=69 with CMS 5.11 (threads=4, 120s) ---", flush=True)
    shapes_r3k6 = [(0, 1, 7), (0, 6, 7)]
    cls_69, _, _ = encode_coloring_cnf(shapes_r3k6, 3, 69, sym_mode="linear", order_mode="center_out", z2_pairs=18)
    st_69, mod_69, info_69 = solve_cms511(cls_69, time_limit=120.0, threads=4)
    print(f"    R3(z+6x=7y) N=69 cms511(t=4): {st_69} in {info_69['time']:.2f}s", flush=True)
    r3k6_rec = {"N": 69, "status": st_69, "solver": "cms511(t=4)", "time_s": round(info_69["time"], 3)}
    if st_69 == "UNSAT":
        # Verify on gluecard4 as well
        st_g, _, info_g = solve_single(cls_69, "gluecard4", time_limit=120.0)
        r3k6_rec["confirm_solver"] = "gluecard4"
        r3k6_rec["confirm_status"] = st_g
        r3k6_rec["confirm_time_s"] = round(info_g["time"], 3)
        print(f"    -> Confirm gluecard4: {st_g} ({info_g['time']:.2f}s)", flush=True)
        if st_g == "UNSAT":
            r3k6_rec["exact_value"] = 69
    out["R3_k6_N69"] = r3k6_rec

    # B. Off-diagonal & Gallai probes with CMS 5.11 (threads=4)
    probes = [
        ("w10_3x3_N56", [3, 3, 3] + [2] * 7, 3, 56, 3, 7, 27, 75.0, "offdiag_w10_2x7_3x3_N56.json", "offdiag_w10_2x7_3x3_N55.json"),
        ("w11_3x3_N57", [3, 3, 3] + [2] * 8, 3, 57, 3, 8, 27, 75.0, "offdiag_w11_2x8_3x3_N57.json", "offdiag_w11_2x8_3x3_N56.json"),
        ("w9_44_N68", [4, 4] + [2] * 7, 2, 68, 4, 7, 35, 75.0, "offdiag_w9_2x7_4_4_N68.json", "offdiag_w9_2x7_4_4_N67.json"),
    ]
    for label, ks, s, N, k_ap, t, w_sk, budget, new_fname, old_fname in probes:
        cls, _ = encode_joker_lean(s, N, k_ap, t, known_w_sk=w_sk)
        st, mod, info = solve_cms511(cls, time_limit=budget, threads=4)
        print(f"  {label}: cms511(t=4) -> {st} ({info['time']:.2f}s)", flush=True)
        rec = {"N": N, "status": st, "solver": "cms511(t=4)", "time_s": round(info["time"], 3)}
        if st == "SAT" and mod is not None:
            col = decode_joker_model(mod, s, N)
            assert verify_offdiag_coloring(ks, col) == 0
            sha = save_offdiag_cert(new_fname, ks, col, {"t": t, "s": s, "k": k_ap, "method": "cms511_t4"})
            old_p = CERTS_DIR / old_fname
            if old_p.exists():
                old_p.unlink()
            rec["sha256"] = sha
            rec["cert_file"] = new_fname
        elif st == "UNSAT":
            st2, _, i2 = solve_single(cls, "gluecard4", time_limit=120.0)
            rec["confirm_solver"] = "gluecard4"
            rec["confirm_status"] = st2
            rec["confirm_time_s"] = round(i2["time"], 3)
            print(f"    -> Confirm gluecard4: {st2} ({i2['time']:.2f}s)", flush=True)
        out[label] = rec

    # C. Gallai G3({0,1,6}) at N=82
    cls82, _, _ = encode_coloring_cnf(
        [(0, 1, 6)], 3, 82, sym_mode="linear", order_mode="center_out", z2_pairs=0, color_cover_shapes=[tuple(range(25))]
    )
    st82, mod82, info82 = solve_cms511(cls82, time_limit=90.0, threads=4)
    print(f"  G3({{0,1,6}}) N=82: cms511(t=4) -> {st82} ({info82['time']:.2f}s)", flush=True)
    rec82 = {"N": 82, "status": st82, "solver": "cms511(t=4)", "time_s": round(info82["time"], 3)}
    if st82 == "SAT" and mod82 is not None:
        col82 = extract_coloring(mod82, 3, 82)
        assert verify_coloring_direct([(0, 1, 6)], 3, col82) == 0
        sha82 = save_frontier_cert("frontier_G3_0_1_6_N82.json", "G3({0,1,6})", [(0, 1, 6)], 3, col82, "cms511_t4")
        rec82["sha256"] = sha82
    elif st82 == "UNSAT":
        st82_2, _, i82_2 = solve_single(cls82, "gluecard4", time_limit=120.0)
        rec82["confirm_solver"] = "gluecard4"
        rec82["confirm_status"] = st82_2
        rec82["confirm_time_s"] = round(i82_2["time"], 3)
        print(f"    -> Confirm gluecard4: {st82_2} ({i82_2['time']:.2f}s)", flush=True)
    out["G3_016_N82"] = rec82

    return out


def main() -> None:
    CERTS_DIR.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()
    ab = run_cms_ablation()
    fr = run_cms_frontiers()
    payload = {"ablation": ab, "frontiers": fr, "total_time_s": round(time.perf_counter() - t0, 2)}
    RESULTS_PATH.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"\nSaved CryptoMiniSat 5.11 campaign to {RESULTS_PATH} in {payload['total_time_s']}s")


if __name__ == "__main__":
    main()
