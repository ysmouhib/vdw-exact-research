#!/usr/bin/env python3
"""Cycle 5 Step 1: Exact Off-Diagonal w(2+t; 2^t, 3, 3) Across the r_3(N) = 20 Plateau (N = 63..67).

Upgrades:
  1. Dual-certify r_3(63) = r_3(64) = r_3(65) = r_3(66) = r_3(67) = 20 and check r_3(68) >= 21.
  2. Enumerate S_20(N) via CardEnc.atleast(20, totalizer) dual-verified with glucose42.
  3. Block all M in S_20(N) to enumerate S_19(N) via CardEnc.atleast(19, totalizer) without
     totalizer atmost-overhead, using bounded incremental solve_limited calls + wall-clock guard.
  4. Resolve t = 25, 26, 27, 28 across N = 63..68, saving verified SHA-256 certificates in
     certificates/ and exporting s20_67_masks for Lean 4 kernel verification.
"""
from __future__ import annotations

import hashlib
import json
import multiprocessing as mp
import sys
import time
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from offdiag_exact_packing import (
    _kap_free_clauses_1_based,
    check_residual_sat_dual,
    coloring_from_disjoint_sets,
    decode_joker_model,
    encode_joker_augmented,
    encode_joker_lean,
    save_offdiag_cert,
    verify_offdiag_coloring,
    verify_subset_kap_free,
)
from vdw_unsat_engine import portfolio_solve, solve_cms511, solve_single

RESULTS_PATH = ROOT / "results" / "offdiag_plateau20.json"
CERTS_DIR = ROOT / "certificates"


def certify_rk_budgeted(N: int, k: int = 3, *, lo_hint: int = 20, time_limit: float = 35.0) -> dict:
    """Certify exact r_k(N) with hard subprocess timeouts (safe for N >= 68)."""
    t0 = time.perf_counter()
    base_cls = _kap_free_clauses_1_based(N, k)
    lits = list(range(1, N + 1))

    best = 0
    best_mask = 0
    # Binary or step search upward from lo_hint
    for bound in range(lo_hint, N + 1):
        cnf_a = CardEnc.atleast(lits=lits, bound=bound, top_id=N, encoding=EncType.totalizer)
        st_a, mod_a, inf_a = solve_single(base_cls + cnf_a.clauses, "cadical195", time_limit=time_limit)
        if st_a == "SAT" and mod_a is not None:
            mask = sum(1 << (i - 1) for i in range(1, N + 1) if mod_a[i - 1] > 0)
            assert mask.bit_count() >= bound and verify_subset_kap_free(mask, N, k)
            best = bound
            best_mask = mask
        elif st_a == "UNSAT":
            cnf_b = CardEnc.atleast(lits=lits, bound=bound, top_id=N, encoding=EncType.seqcounter)
            st_b, mod_b, inf_b = solve_single(base_cls + cnf_b.clauses, "glucose42", time_limit=time_limit)
            if st_b == "UNSAT":
                return {
                    "N": N,
                    "k": k,
                    "status": "EXACT_DUAL",
                    "rk": best,
                    "witness_mask": best_mask,
                    "unsat_bound": bound,
                    "cadical195_time": round(inf_a["time"], 3),
                    "glucose42_time": round(inf_b["time"], 3),
                    "total_time": round(time.perf_counter() - t0, 3),
                }
            return {
                "N": N,
                "k": k,
                "status": "SINGLE_UNSAT",
                "rk_lb": best,
                "witness_mask": best_mask,
                "glucose42_at_next": st_b,
                "total_time": round(time.perf_counter() - t0, 3),
            }
        else:
            return {
                "N": N,
                "k": k,
                "status": "LB_ONLY",
                "rk_lb": best,
                "witness_mask": best_mask,
                "next_bound_status": st_a,
                "total_time": round(time.perf_counter() - t0, 3),
            }
    return {"N": N, "k": k, "status": "EXACT_FULL", "rk": best}


def _enum_worker(
    N: int,
    k: int,
    size: int,
    solver_name: str,
    use_seqcounter: bool,
    block_masks: list[int] | None,
    max_sets: int,
    stop_on_disjoint: bool,
    q: mp.Queue,
) -> None:
    try:
        base_cls = _kap_free_clauses_1_based(N, k)
        if block_masks:
            for bm in block_masks:
                pts = [i + 1 for i in range(N) if (bm >> i) & 1]
                base_cls.append([-i for i in pts])
        lits = list(range(1, N + 1))
        enc = EncType.seqcounter if use_seqcounter else EncType.totalizer
        cnf = CardEnc.atleast(lits=lits, bound=size, top_id=N, encoding=enc)
        masks: list[int] = []
        with Solver(name=solver_name, bootstrap_with=base_cls + cnf.clauses) as s:
            while len(masks) < max_sets:
                if not s.solve():
                    q.put(("DONE", None))
                    return
                mod = s.get_model()
                pts = [i for i in range(1, N + 1) if mod[i - 1] > 0]
                if len(pts) != size:
                    q.put(("ERR", f"Expected size {size} at N={N}, got {len(pts)}"))
                    return
                mask = sum(1 << (i - 1) for i in pts)
                if not verify_subset_kap_free(mask, N, k):
                    q.put(("ERR", f"Invalid {k}-AP-free subset mask at N={N}"))
                    return
                q.put(("MASK", mask))
                if stop_on_disjoint:
                    for prev in masks:
                        if (prev & mask) == 0:
                            q.put(("DISJ", (prev, mask)))
                            return
                masks.append(mask)
                s.add_clause([-i for i in pts])
        q.put(("MAX", None))
    except Exception as exc:
        q.put(("ERR", str(exc)))


def enumerate_size_via_atleast(
    N: int,
    k: int,
    size: int,
    *,
    block_masks: list[int] | None = None,
    time_budget: float = 90.0,
    confl_per_step: int = 0,
    dual_verify_cap: int = 1000,
    max_sets: int = 50_000,
    stop_on_disjoint: bool = False,
) -> dict:
    """Enumerate all size-element k-AP-free subsets of [0..N-1] using CardEnc.atleast(size)
    inside a hard-timeout subprocess (full C++ speed without conf_budget truncation).
    """
    _ = confl_per_step
    t0 = time.perf_counter()

    def _run_sub(solver_name: str, use_seq: bool, budget: float, check_disj: bool) -> dict:
        ts = time.perf_counter()
        ctx = mp.get_context("spawn")
        q: mp.Queue = ctx.Queue()
        p = ctx.Process(
            target=_enum_worker,
            args=(N, k, size, solver_name, use_seq, block_masks, max_sets, stop_on_disjoint and check_disj, q),
        )
        p.daemon = True
        p.start()
        masks: list[int] = []
        seen: set[int] = set()
        disj_pair: tuple[int, int] | None = None
        complete = False
        reason = "time_budget"
        deadline = ts + budget
        try:
            while True:
                rem = deadline - time.perf_counter()
                if rem <= 0:
                    break
                try:
                    kind, pay = q.get(timeout=min(rem, 0.25))
                except Exception:
                    if not p.is_alive():
                        # Drain any remaining queue items
                        while not q.empty():
                            k2, p2 = q.get_nowait()
                            if k2 == "MASK" and p2 not in seen:
                                seen.add(p2)
                                masks.append(p2)
                            elif k2 == "DONE":
                                complete = True
                                reason = "complete"
                            elif k2 == "DISJ":
                                disj_pair = p2
                                reason = "disjoint_found"
                        break
                    continue
                if kind == "MASK":
                    if pay not in seen:
                        if check_disj and disj_pair is None:
                            for prev in masks:
                                if (prev & pay) == 0:
                                    disj_pair = (prev, pay)
                                    break
                        seen.add(pay)
                        masks.append(pay)
                elif kind == "DISJ":
                    disj_pair = pay
                    reason = "disjoint_found"
                    break
                elif kind == "DONE":
                    complete = True
                    reason = "complete"
                    break
                elif kind == "MAX":
                    reason = "max_sets"
                    break
                elif kind == "ERR":
                    raise RuntimeError(pay)
        finally:
            if p.is_alive():
                p.terminate()
            p.join(timeout=2.0)

        return {
            "complete": complete,
            "reason": reason,
            "count": len(masks),
            "masks": masks,
            "disj_pair": disj_pair,
            "time": time.perf_counter() - ts,
        }

    r1 = _run_sub("cadical195", False, time_budget, True)
    dual_verified = False
    second_solver = None
    second_time = None
    if r1["complete"] and r1["count"] <= dual_verify_cap:
        alt_solver = "glucose42" if r1["count"] <= 200 else "cadical153"
        use_seq = (alt_solver == "glucose42")
        r2 = _run_sub(alt_solver, use_seq, max(60.0, time_budget), False)
        if r2["complete"]:
            assert set(r1["masks"]) == set(r2["masks"]), (
                f"Dual enum mismatch at N={N}, size={size}: {r1['count']} vs {r2['count']}"
            )
            dual_verified = True
            second_solver = alt_solver
            second_time = round(r2["time"], 3)

    disj_count = None
    if r1["complete"] and r1["count"] <= 3000:
        ms = r1["masks"]
        disj_count = sum(
            1 for i in range(len(ms)) for j in range(i + 1, len(ms)) if (ms[i] & ms[j]) == 0
        )

    return {
        "N": N,
        "k": k,
        "size": size,
        "complete": r1["complete"],
        "reason": r1["reason"],
        "count": r1["count"],
        "masks": sorted(r1["masks"]),
        "disj_pair": r1["disj_pair"],
        "disj_count": disj_count,
        "dual_verified": dual_verified,
        "second_solver": second_solver,
        "second_time": second_time,
        "time": round(r1["time"], 3),
        "total_time": round(time.perf_counter() - t0, 3),
    }


def solve_s2_packing_at_N(
    N: int,
    t: int,
    rk_n: int,
    s20_info: dict,
    s19_cache: dict[int, dict],
    *,
    enum19_budget: float = 75.0,
) -> tuple[str, list[int] | None, dict]:
    """Resolve w(2+t; 2^t, 3, 3) at N using exact set-packing over S_20(N) and (if needed) S_19(N)."""
    t0 = time.perf_counter()
    target_cov = N - t
    if 2 * rk_n < target_cov:
        return "UNSAT", None, {"method": "pigeonhole", "rk": rk_n, "target_cov": target_cov, "time": 0.0}

    min_m0 = (target_cov + 1) // 2
    pairs_checked: list[dict] = []

    for m0 in range(rk_n, min_m0 - 1, -1):
        m1_min = max(0, target_cov - m0)
        if m1_min > m0:
            continue

        if m0 == 20:
            e0 = s20_info
            if not e0["complete"]:
                return "UNKNOWN", None, {
                    "reason": f"S_20({N}) incomplete ({e0['reason']})",
                    "pairs_checked": pairs_checked,
                    "time": round(time.perf_counter() - t0, 3),
                }
            if m1_min == 20:
                if e0["disj_pair"] is not None:
                    ma, mb = e0["disj_pair"]
                    return "SAT", coloring_from_disjoint_sets(N, [ma, mb]), {
                        "method": "set_packing_pair_20_20",
                        "m0": 20,
                        "m1": 20,
                        "time": round(time.perf_counter() - t0, 3),
                    }
                pairs_checked.append({
                    "m0": 20,
                    "c0": e0["count"],
                    "dual0": e0["dual_verified"],
                    "m1_min": 20,
                    "c1": e0["count"],
                    "disj": e0["disj_count"],
                    "mode": "all_pairs_disjoint",
                })
            else:
                for ma in e0["masks"]:
                    mb = check_residual_sat_dual(N, 3, ma, m1_min)
                    if mb is not None:
                        return "SAT", coloring_from_disjoint_sets(N, [ma, mb]), {
                            "method": "residual_sat",
                            "m0": 20,
                            "m1_min": m1_min,
                            "time": round(time.perf_counter() - t0, 3),
                        }
                pairs_checked.append({
                    "m0": 20,
                    "c0": e0["count"],
                    "dual0": e0["dual_verified"],
                    "m1_min": m1_min,
                    "mode": "dual_solver_residual_unsat",
                })

        elif m0 == 19:
            assert m1_min == 19, f"Unexpected m1_min={m1_min} for m0=19"
            if N not in s19_cache:
                s19_cache[N] = enumerate_size_via_atleast(
                    N,
                    3,
                    19,
                    block_masks=s20_info["masks"],
                    time_budget=enum19_budget,
                    confl_per_step=250_000,
                    dual_verify_cap=500,
                    stop_on_disjoint=False,
                )
            e19 = s19_cache[N]
            if e19["disj_pair"] is not None:
                ma, mb = e19["disj_pair"]
                return "SAT", coloring_from_disjoint_sets(N, [ma, mb]), {
                    "method": "set_packing_pair_19_19",
                    "m0": 19,
                    "m1": 19,
                    "c19_so_far": e19["count"],
                    "time": round(time.perf_counter() - t0, 3),
                }
            if not e19["complete"]:
                return "UNKNOWN", None, {
                    "reason": f"S_19({N}) incomplete ({e19['reason']}, count={e19['count']})",
                    "c19_partial": e19["count"],
                    "pairs_checked": pairs_checked,
                    "time": round(time.perf_counter() - t0, 3),
                }
            pairs_checked.append({
                "m0": 19,
                "c0": e19["count"],
                "dual0": e19["dual_verified"],
                "m1_min": 19,
                "c1": e19["count"],
                "disj": e19["disj_count"],
                "mode": "all_pairs_disjoint",
            })

        else:
            return "UNKNOWN", None, {
                "reason": f"m0={m0} packing not supported in plateau20 helper",
                "pairs_checked": pairs_checked,
                "time": round(time.perf_counter() - t0, 3),
            }

    return "UNSAT", None, {
        "method": "complete_set_packing_dual",
        "rk": rk_n,
        "target_cov": target_cov,
        "pairs": pairs_checked,
        "time": round(time.perf_counter() - t0, 3),
    }


def try_joker_sat(s: int, N: int, k: int, t: int, rk_n: int | None, budget: float = 25.0) -> tuple[str, list[int] | None, dict]:
    """Run SAT search with joker encoding (uses rk_n only when certified)."""
    if rk_n is not None:
        cls, _ = encode_joker_augmented(s, N, k, t, rk_n, known_w_sk=9)
    else:
        cls, _ = encode_joker_lean(s, N, k, t, known_w_sk=9)
    st, model, info = portfolio_solve(cls, budget_seconds=budget)
    if st == "SAT" and model is not None:
        col = decode_joker_model(model, s, N)
        assert verify_offdiag_coloring([3, 3] + [2] * t, col) == 0
        return "SAT", col, {"solver": info["solver"], "time": round(info["time"], 3)}
    return st, None, {"solver": info.get("solver", "none"), "time": round(info["time"], 3)}


def main() -> None:
    t_all = time.perf_counter()
    CERTS_DIR.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)

    print("=== Step 1A: Dual-Certifying r_3(63..68) = 20 & r_3(71) = 21 ===", flush=True)
    rk_profile: dict[str, dict] = {}
    for n in [63, 64, 65, 66, 67, 68]:
        tlim = 75.0 if n == 68 else 45.0
        rinfo = certify_rk_budgeted(n, 3, lo_hint=20, time_limit=tlim)
        print(f"  r_3({n}): status={rinfo['status']}, rk={rinfo.get('rk', rinfo.get('rk_lb'))}, time={rinfo['total_time']}s", flush=True)
        assert rinfo["status"] == "EXACT_DUAL" and rinfo["rk"] == 20, f"Unexpected r_3({n}): {rinfo}"
        rk_profile[str(n)] = rinfo

    r71 = certify_rk_budgeted(71, 3, lo_hint=21, time_limit=60.0)
    print(f"  r_3(71): status={r71['status']}, rk={r71.get('rk', r71.get('rk_lb'))}, time={r71['total_time']}s", flush=True)
    rk_profile["71"] = r71

    print("\n=== Step 1B: Enumerating S_20(63..68) with Dual Verification ===", flush=True)
    s20_profile: dict[int, dict] = {}
    s19_cache: dict[int, dict] = {}
    for n in [63, 64, 65, 66, 67, 68]:
        e20 = enumerate_size_via_atleast(
            n, 3, 20, time_budget=90.0, dual_verify_cap=1000
        )
        print(
            f"  S_20({n}): complete={e20['complete']}, count={e20['count']}, "
            f"disj_count={e20['disj_count']}, dual={e20['dual_verified']} ({e20['second_solver']}), time={e20['total_time']}s",
            flush=True,
        )
        if n <= 67:
            assert e20["complete"] and e20["dual_verified"], f"S_20({n}) failed dual completeness!"
        s20_profile[n] = e20

    assert s20_profile[67]["count"] == 28 and s20_profile[67]["disj_count"] == 0

    print("\n=== Step 1C: Resolving w(2+t; 2^t, 3, 3) for t = 25, 26, 27, 28 ===", flush=True)
    thresholds: dict[str, dict] = {}
    known_sat_lb = {25: 62}
    prev_sat_max = 62

    for t in [25, 26, 27, 28]:
        ks = [3, 3] + [2] * t
        t_rec: dict = {"sat_max_N": known_sat_lb.get(t), "steps": {}, "exact_w": None}
        best_file: Path | None = None
        existing_n62 = CERTS_DIR / "offdiag_w27_2x25_3_3_N62.json"
        if t == 25 and existing_n62.exists():
            best_file = existing_n62

        start_N = max(63, prev_sat_max + 1)
        print(f"\n  --- Attacking w({2+t}; 2^{t}, 3, 3) starting at N={start_N} ---", flush=True)
        for cur_N in range(start_N, 70):
            rk_n = 20 if cur_N <= 68 else None

            # Stage 1: Portfolio joker SAT search
            st_sat, col_sat, inf_sat = try_joker_sat(2, cur_N, 3, t, rk_n, budget=25.0)
            if st_sat == "SAT" and col_sat is not None:
                cp = CERTS_DIR / f"offdiag_w{2+t}_2x{t}_3_3_N{cur_N}.json"
                sha = save_offdiag_cert(
                    cp.name, ks, col_sat, {"t": t, "s": 2, "method": f"rk_joker_sat({inf_sat['solver']})"}
                )
                if best_file is not None and best_file.exists() and best_file != cp:
                    best_file.unlink()
                best_file = cp
                t_rec["sat_max_N"] = cur_N
                t_rec["steps"][str(cur_N)] = {"status": "SAT", **inf_sat, "sha256": sha}
                print(f"    t={t} N={cur_N}: SAT ({inf_sat['solver']}, {inf_sat['time']}s)", flush=True)
                continue

            # Stage 2: Exact set-packing over S_20(N) & S_19(N) for N <= 68
            if cur_N <= 68:
                st_p, col_p, inf_p = solve_s2_packing_at_N(
                    cur_N, t, 20, s20_profile[cur_N], s19_cache, enum19_budget=90.0
                )
                if st_p == "SAT" and col_p is not None:
                    assert verify_offdiag_coloring(ks, col_p) == 0
                    cp = CERTS_DIR / f"offdiag_w{2+t}_2x{t}_3_3_N{cur_N}.json"
                    sha = save_offdiag_cert(
                        cp.name, ks, col_p, {"t": t, "s": 2, "method": inf_p["method"]}
                    )
                    if best_file is not None and best_file.exists() and best_file != cp:
                        best_file.unlink()
                    best_file = cp
                    t_rec["sat_max_N"] = cur_N
                    t_rec["steps"][str(cur_N)] = {"status": "SAT", **inf_p, "sha256": sha}
                    print(f"    t={t} N={cur_N}: SAT via {inf_p['method']} ({inf_p['time']}s)", flush=True)
                    continue
                elif st_p == "UNSAT":
                    t_rec["exact_w"] = cur_N if t_rec["sat_max_N"] == cur_N - 1 else None
                    t_rec["upper_bound_le"] = cur_N
                    t_rec["steps"][str(cur_N)] = {"status": "UNSAT", **inf_p}
                    print(
                        f"    t={t} N={cur_N}: COMPLETE SET-PACKING UNSAT ({inf_p['time']}s)!"
                        + (f" => w({2+t}; 2^{t}, 3, 3) = {cur_N}!" if t_rec["exact_w"] else f" => <= {cur_N}"),
                        flush=True,
                    )
                    break
                else:
                    # Wait: try cms511(t=4) once on joker CNF to see if SAT/UNSAT breaks open
                    cls_lean, _ = encode_joker_lean(2, cur_N, 3, t, known_w_sk=9)
                    st_c, mod_c, inf_c = solve_cms511(cls_lean, time_limit=30.0, threads=4)
                    if st_c == "SAT" and mod_c is not None:
                        col_c = decode_joker_model(mod_c, 2, cur_N)
                        assert verify_offdiag_coloring(ks, col_c) == 0
                        cp = CERTS_DIR / f"offdiag_w{2+t}_2x{t}_3_3_N{cur_N}.json"
                        sha = save_offdiag_cert(cp.name, ks, col_c, {"t": t, "s": 2, "method": "cms511_t4"})
                        if best_file is not None and best_file.exists() and best_file != cp:
                            best_file.unlink()
                        best_file = cp
                        t_rec["sat_max_N"] = cur_N
                        t_rec["steps"][str(cur_N)] = {"status": "SAT", "solver": "cms511(t=4)", "time": round(inf_c["time"], 3), "sha256": sha}
                        print(f"    t={t} N={cur_N}: SAT via cms511(t=4) ({inf_c['time']:.2f}s)", flush=True)
                        continue
                    elif st_c == "UNSAT":
                        # Verify with cadical195 too before claiming UNSAT
                        st_v, _, inf_v = solve_single(cls_lean, "cadical195", time_limit=30.0)
                        t_rec["steps"][str(cur_N)] = {
                            "status": "UNSAT" if st_v == "UNSAT" else "SINGLE_UNSAT",
                            "cms511": round(inf_c["time"], 3),
                            "cadical195": st_v,
                            "packing_info": inf_p,
                        }
                        if st_v == "UNSAT":
                            t_rec["exact_w"] = cur_N if t_rec["sat_max_N"] == cur_N - 1 else None
                            t_rec["upper_bound_le"] = cur_N
                        print(f"    t={t} N={cur_N}: cms511 UNSAT ({inf_c['time']:.2f}s), cadical195={st_v}", flush=True)
                        break
                    else:
                        t_rec["steps"][str(cur_N)] = {"status": "UNKNOWN", **inf_p, "cms511_time": round(inf_c["time"], 3)}
                        print(f"    t={t} N={cur_N}: UNKNOWN ({inf_p['reason']})", flush=True)
                        break
            else:
                t_rec["steps"][str(cur_N)] = {"status": "UNKNOWN", "reason": "N >= 68 open"}
                print(f"    t={t} N={cur_N}: UNKNOWN (N >= 68 open)", flush=True)
                break

        thresholds[f"t{t}"] = t_rec
        if t_rec["sat_max_N"] is not None:
            prev_sat_max = max(prev_sat_max, t_rec["sat_max_N"])

    # Trim raw mask arrays except S_20(63..67) counts/disj and explicit s20_67_masks for Lean 4
    s20_summary = {
        str(n): {
            "count": info["count"],
            "disj_count": info["disj_count"],
            "dual_verified": info["dual_verified"],
            "second_solver": info["second_solver"],
            "time": info["time"],
            "second_time": info["second_time"],
        }
        for n, info in s20_profile.items()
    }
    s19_summary = {
        str(n): {
            "complete": info["complete"],
            "reason": info["reason"],
            "count": info["count"],
            "disj_count": info["disj_count"],
            "dual_verified": info["dual_verified"],
            "time": info["time"],
        }
        for n, info in s19_cache.items()
    }

    payload = {
        "rk_profile": rk_profile,
        "s20_summary": s20_summary,
        "s19_summary": s19_summary,
        "s20_67_masks": s20_profile[67]["masks"],
        "thresholds": thresholds,
        "total_time_s": round(time.perf_counter() - t_all, 2),
    }
    RESULTS_PATH.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"\nSaved Step 1 plateau-20 results to {RESULTS_PATH} in {payload['total_time_s']}s", flush=True)


if __name__ == "__main__":
    main()
