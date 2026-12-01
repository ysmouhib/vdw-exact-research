#!/usr/bin/env python3
"""Cycle 5 Step 3: Essential Common-Difference Cores D*(r, k) & Restricted-Gap Phase Curves W(r, k; K).

1. Single-gap essentiality & redundancy spectrum at N = W(r, k) for:
   (2,3)=9, (3,3)=27, (2,4)=35, (4,3)=76, and (2,5)=178.
2. Exact minimal forcing difference families (matroid / hitting-set anatomy) on W(3,3)=27 and W(2,4)=35
   + export minimum-size forcing difference quad list for Lean 4 verification (`W_2_4_sparse_diff_le_35`).
3. Restricted-gap phase curves W(r, k; K) and sparse-difference thresholds W(2, 4; D).
"""
from __future__ import annotations

import itertools
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from vdw_unsat_engine import extract_coloring, make_vertex_order, solve_cms511, solve_single

RESULTS_PATH = ROOT / "results" / "essential_gap_anatomy.json"


def verify_subset_gaps(col: list[int], r: int, k: int, diffs: list[int]) -> int:
    """Direct verification checking only progressions whose gap d lies in `diffs`."""
    N = len(col)
    bad = 0
    for d in diffs:
        for a in range(N - (k - 1) * d):
            c0 = col[a]
            if all(col[a + j * d] == c0 for j in range(1, k)):
                bad += 1
    return bad


def encode_diff_subset_cnf(
    r: int, N: int, k: int, diffs: list[int], *, sym_mode: str = "linear", order_mode: str = "center_out"
) -> tuple[list[list[int]], int]:
    """One-hot + RGS CNF forbidding monochromatic k-APs only for common differences in `diffs`."""
    v = lambda pos, c: pos * r + c + 1
    top = N * r
    clauses: list[list[int]] = []
    for pos in range(N):
        clauses.append([v(pos, c) for c in range(r)])
        for c1 in range(r):
            for c2 in range(c1 + 1, r):
                clauses.append([-v(pos, c1), -v(pos, c2)])

    for d in diffs:
        for a in range(N - (k - 1) * d):
            for c in range(r):
                clauses.append([-v(a + j * d, c) for j in range(k)])

    if r > 1 and sym_mode == "linear":
        order = make_vertex_order(N, order_mode)
        p0 = order[0]
        clauses.append([v(p0, 0)])
        for c in range(1, r):
            clauses.append([-v(p0, c)])
        if r > 2:
            u_prev: dict[int, int] = {}
            for t in range(1, N):
                pt = order[t]
                for c in range(2, r):
                    if c - 1 in u_prev:
                        clauses.append([-v(pt, c), u_prev[c - 1]])
                    else:
                        clauses.append([-v(pt, c)])
                if t < N - 1:
                    u_cur: dict[int, int] = {}
                    for c in range(1, r - 1):
                        if c == 1 and t == 1:
                            u_cur[1] = v(pt, 1)
                        elif c in u_prev:
                            top += 1
                            uc = top
                            u_cur[c] = uc
                            clauses.append([-uc, u_prev[c], v(pt, c)])
                            clauses.append([-u_prev[c], uc])
                            clauses.append([-v(pt, c), uc])
                        elif c <= t:
                            u_cur[c] = v(pt, c)
                    u_prev = u_cur
    return clauses, top


def single_gap_spectrum(
    r: int, k: int, W: int, *, budget: float = 8.0, use_cms: bool = False
) -> dict:
    """Classify every single difference d in 1..D_max at N=W as essential, redundant, or unknown."""
    dmax = (W - 1) // (k - 1)
    all_d = list(range(1, dmax + 1))
    essential = []
    redundant = []
    unknown = []
    details = []
    t0 = time.perf_counter()

    for d_skip in all_d:
        keep = [d for d in all_d if d != d_skip]
        cls, _ = encode_diff_subset_cnf(r, W, k, keep, sym_mode="linear", order_mode="center_out")
        st1, mod1, inf1 = solve_single(cls, "cadical195", time_limit=budget)
        if st1 == "SAT" and mod1 is not None:
            col = extract_coloring(mod1, r, W)
            assert verify_subset_gaps(col, r, k, keep) == 0
            essential.append(d_skip)
            details.append({"d": d_skip, "status": "ESSENTIAL", "solver": "cadical195", "time": round(inf1["time"], 4)})
        elif st1 == "UNSAT":
            st2, _, inf2 = solve_single(cls, "glucose42", time_limit=max(budget, 12.0))
            st3 = "SKIP"
            t3 = 0.0
            if use_cms:
                st3, _, inf3 = solve_cms511(cls, time_limit=max(budget, 12.0), threads=1)
                t3 = round(inf3["time"], 4)
            is_dual = (st2 == "UNSAT") and ((not use_cms) or (st3 == "UNSAT"))
            if is_dual:
                redundant.append(d_skip)
                details.append({
                    "d": d_skip,
                    "status": "REDUNDANT_CERTIFIED",
                    "cadical195": round(inf1["time"], 4),
                    "glucose42": round(inf2["time"], 4),
                    "cms511": t3 if use_cms else None,
                })
            else:
                unknown.append(d_skip)
                details.append({
                    "d": d_skip,
                    "status": "PARTIAL_UNSAT",
                    "cadical195": round(inf1["time"], 4),
                    "glucose42": st2,
                    "cms511": st3 if use_cms else None,
                })
        else:
            st2, mod2, inf2 = solve_single(cls, "glucose42", time_limit=budget)
            if st2 == "SAT" and mod2 is not None:
                col = extract_coloring(mod2, r, W)
                assert verify_subset_gaps(col, r, k, keep) == 0
                essential.append(d_skip)
                details.append({"d": d_skip, "status": "ESSENTIAL", "solver": "glucose42", "time": round(inf2["time"], 4)})
            elif st2 == "UNSAT":
                st3, _, inf3 = solve_single(cls, "gluecard4", time_limit=budget * 1.5)
                if st3 == "UNSAT":
                    redundant.append(d_skip)
                    details.append({"d": d_skip, "status": "REDUNDANT_CERTIFIED", "glucose42": round(inf2["time"], 4), "gluecard4": round(inf3["time"], 4)})
                else:
                    unknown.append(d_skip)
                    details.append({"d": d_skip, "status": "PARTIAL_UNSAT", "glucose42": round(inf2["time"], 4), "gluecard4": st3})
            else:
                unknown.append(d_skip)
                details.append({"d": d_skip, "status": "UNKNOWN", "cadical195": st1, "glucose42": st2})

    print(
        f"  W({r},{k})={W} (D_max={dmax}): essential={len(essential)} {essential}, "
        f"redundant={len(redundant)} {redundant}, unknown={len(unknown)} ({time.perf_counter()-t0:.2f}s)",
        flush=True,
    )
    return {
        "r": r,
        "k": k,
        "W": W,
        "dmax": dmax,
        "essential": essential,
        "redundant": redundant,
        "unknown": unknown,
        "details": details,
        "time": round(time.perf_counter() - t0, 3),
    }


def minimal_forcing_subsets_w24() -> dict:
    """Test all 16 subsets between essential core {1,2,3,5,6,7,11} and {1..11} at W(2,4)=35."""
    print("\n=== Step 3B: Exact Minimal Forcing Difference Families on W(3,3)=27 and W(2,4)=35 ===", flush=True)
    # 1. W(3,3)=27 with redundant={10,13}
    cls_33_drop_both, _ = encode_diff_subset_cnf(3, 27, 3, [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12], sym_mode="linear")
    st_both, mod_both, _ = solve_single(cls_33_drop_both, "cadical195", time_limit=5.0)
    assert st_both == "SAT" and mod_both is not None
    col_both = extract_coloring(mod_both, 3, 27)
    assert verify_subset_gaps(col_both, 3, 3, [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12]) == 0
    w33_lattice = {
        "essential_core": [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12],
        "redundant_candidates": [10, 13],
        "drop_10_13_status": "SAT",
        "d_min": 12,
        "minimal_forcing_sets": [
            [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
            [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13],
        ],
    }
    print(f"  W(3,3)=27: drop {{10, 13}} is SAT => d_min = 12 (minimal forcing sets count = 2)", flush=True)

    # 2. W(2,4)=35: core={1,2,3,5,6,7,11}, redundant_cands={4,8,9,10}
    core = [1, 2, 3, 5, 6, 7, 11]
    cands = [4, 8, 9, 10]
    lattice = []
    unsat_sets: list[list[int]] = []
    for mask in range(16):
        add = [cands[i] for i in range(4) if (mask >> i) & 1]
        diffs = sorted(core + add)
        cls, _ = encode_diff_subset_cnf(2, 35, 4, diffs, sym_mode="linear")
        st1, mod1, i1 = solve_single(cls, "cadical195", time_limit=5.0)
        if st1 == "SAT" and mod1 is not None:
            col = extract_coloring(mod1, 2, 35)
            assert verify_subset_gaps(col, 2, 4, diffs) == 0
            lattice.append({"diffs": diffs, "dropped": sorted(set(cands) - set(add)), "size": len(diffs), "status": "SAT"})
        else:
            assert st1 == "UNSAT"
            st2, _, _ = solve_single(cls, "glucose42", time_limit=5.0)
            st3, _, _ = solve_cms511(cls, time_limit=5.0, threads=1)
            assert st2 == "UNSAT" and st3 == "UNSAT"
            unsat_sets.append(diffs)
            lattice.append({"diffs": diffs, "dropped": sorted(set(cands) - set(add)), "size": len(diffs), "status": "TRIPLE_UNSAT"})

    minimal_sets = []
    for D in unsat_sets:
        Dset = set(D)
        if not any(set(D2) < Dset for D2 in unsat_sets):
            minimal_sets.append(D)
    d_min = min(len(D) for D in minimal_sets)
    best_D = next(D for D in minimal_sets if len(D) == d_min)
    best_quads = [[a, a + d, a + 2 * d, a + 3 * d] for d in best_D for a in range(35 - 3 * d)]

    print(
        f"  W(2,4)=35: d_min={d_min}, minimal_forcing_sets={minimal_sets} "
        f"(best_D={best_D} has {len(best_quads)} quads vs 187 full quads)",
        flush=True,
    )
    return {
        "W33_lattice": w33_lattice,
        "W24_lattice": {
            "essential_core": core,
            "redundant_candidates": cands,
            "all_16_subsets": lattice,
            "minimal_forcing_sets": minimal_sets,
            "d_min": d_min,
            "best_D": best_D,
            "best_D_quad_count": len(best_quads),
            "full_quad_count": sum(35 - 3 * d for d in range(1, 12)),
            "best_D_quads": best_quads,
        },
    }


def check_extra_redundant_25_and_43(spec43: dict, spec25: dict) -> dict:
    """If (4,3) or (2,5) has multiple redundant gaps, test dropping pairs / subsets up to 15s."""
    out = {}
    for label, spec in [("W(4,3)=76", spec43), ("W(2,5)=178", spec25)]:
        red = spec["redundant"]
        r, k, W, dmax = spec["r"], spec["k"], spec["W"], spec["dmax"]
        if not red:
            out[label] = {"redundant_count": 0}
            continue
        all_d = list(range(1, dmax + 1))
        # Try dropping ALL redundant candidates together first
        keep_all = [d for d in all_d if d not in red]
        cls_all, _ = encode_diff_subset_cnf(r, W, k, keep_all, sym_mode="linear", order_mode="center_out")
        st_all, mod_all, i_all = solve_single(cls_all, "cadical195", time_limit=15.0)
        res = {"redundant": red, "drop_all_redundant": {"status": st_all, "time": round(i_all["time"], 3)}}
        if st_all == "SAT" and mod_all is not None:
            assert verify_subset_gaps(extract_coloring(mod_all, r, W), r, k, keep_all) == 0
        elif st_all == "UNSAT":
            st2, _, _ = solve_single(cls_all, "glucose42", time_limit=20.0)
            res["drop_all_redundant"]["glucose42"] = st2
        # Greedy drop as many as keep UNSAT
        cur_keep = list(all_d)
        dropped_greedily = []
        for d in red:
            trial = [x for x in cur_keep if x != d]
            cls_t, _ = encode_diff_subset_cnf(r, W, k, trial, sym_mode="linear", order_mode="center_out")
            stt, _, _ = solve_single(cls_t, "cadical195", time_limit=12.0)
            if stt == "UNSAT":
                cur_keep = trial
                dropped_greedily.append(d)
        if dropped_greedily:
            cls_g, _ = encode_diff_subset_cnf(r, W, k, cur_keep, sym_mode="linear", order_mode="center_out")
            st_g2, _, _ = solve_single(cls_g, "glucose42", time_limit=20.0)
        else:
            st_g2 = None
        res["greedy_simultaneous_drop"] = dropped_greedily
        res["greedy_remaining_count"] = len(cur_keep)
        res["greedy_dual_glucose42"] = st_g2
        print(f"  {label} simultaneous drop: drop_all={st_all}, greedy_dropped={dropped_greedily} (remaining={len(cur_keep)})", flush=True)
        out[label] = res
    return out


def compute_restricted_threshold(r: int, k: int, diffs_fn, n_lo: int, n_hi: int) -> dict:
    """Compute exact threshold W(r, k; diffs(N)) where diffs_fn(N) produces allowed gaps in [0..N)."""
    steps = {}
    sat_max = None
    exact_w = None
    for N in range(n_lo, n_hi + 1):
        diffs = diffs_fn(N)
        cls, _ = encode_diff_subset_cnf(r, N, k, diffs, sym_mode="linear", order_mode="center_out")
        st1, mod1, i1 = solve_single(cls, "cadical195", time_limit=15.0)
        if st1 == "SAT" and mod1 is not None:
            assert verify_subset_gaps(extract_coloring(mod1, r, N), r, k, diffs) == 0
            sat_max = N
            steps[str(N)] = {"status": "SAT", "time": round(i1["time"], 4)}
        elif st1 == "UNSAT":
            st2, _, i2 = solve_single(cls, "glucose42", time_limit=15.0)
            st3, _, i3 = solve_cms511(cls, time_limit=15.0, threads=1)
            assert st2 == "UNSAT" and st3 == "UNSAT"
            exact_w = N
            steps[str(N)] = {"status": "TRIPLE_UNSAT", "cadical195": round(i1["time"], 4), "glucose42": round(i2["time"], 4), "cms511": round(i3["time"], 4)}
            break
        else:
            steps[str(N)] = {"status": st1}
            break
    return {"sat_max": sat_max, "exact_threshold": exact_w, "steps": steps}


def run_phase_curves(best_D_24: list[int]) -> dict:
    print("\n=== Step 3C: Restricted-Gap Phase Curves W(r, k; K) & W(2, 4; D*) ===", flush=True)
    curves = {}
    # (2, 3): K=4
    curves["W(2,3; K=4)"] = compute_restricted_threshold(2, 3, lambda N: [1, 2, 3, 4], 7, 10)
    # (3, 3): K=12, 13
    curves["W(3,3; K=12)"] = compute_restricted_threshold(3, 3, lambda N: list(range(1, 13)), 25, 28)
    curves["W(3,3; K=13)"] = compute_restricted_threshold(3, 3, lambda N: list(range(1, 14)), 25, 28)
    # (2, 4): K=11 and sparse D*
    curves["W(2,4; K=11)"] = compute_restricted_threshold(2, 4, lambda N: list(range(1, 12)), 33, 36)
    curves[f"W(2,4; D*={best_D_24})"] = compute_restricted_threshold(2, 4, lambda N: best_D_24, 33, 36)
    for kname, info in curves.items():
        print(f"  {kname}: exact={info['exact_threshold']} (sat_max={info['sat_max']})", flush=True)
    return curves


def main() -> None:
    t0 = time.perf_counter()
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)

    print("=== Step 3A: Single-Gap Essentiality & Redundancy Spectra ===", flush=True)
    spec_23 = single_gap_spectrum(2, 3, 9, budget=5.0, use_cms=True)
    spec_33 = single_gap_spectrum(3, 3, 27, budget=5.0, use_cms=True)
    spec_24 = single_gap_spectrum(2, 4, 35, budget=5.0, use_cms=True)
    spec_43 = single_gap_spectrum(4, 3, 76, budget=8.0, use_cms=False)
    spec_25 = single_gap_spectrum(2, 5, 178, budget=8.0, use_cms=False)

    lat = minimal_forcing_subsets_w24()
    sim_drops = check_extra_redundant_25_and_43(spec_43, spec_25)
    curves = run_phase_curves(lat["W24_lattice"]["best_D"])

    payload = {
        "single_gap_spectra": {
            "W(2,3)": spec_23,
            "W(3,3)": spec_33,
            "W(2,4)": spec_24,
            "W(4,3)": spec_43,
            "W(2,5)": spec_25,
        },
        "minimal_forcing_families": lat,
        "simultaneous_drops_large": sim_drops,
        "restricted_gap_phase_curves": curves,
        "total_time_s": round(time.perf_counter() - t0, 2),
    }
    RESULTS_PATH.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"\nSaved Step 3 results to {RESULTS_PATH} in {payload['total_time_s']}s", flush=True)


if __name__ == "__main__":
    main()
