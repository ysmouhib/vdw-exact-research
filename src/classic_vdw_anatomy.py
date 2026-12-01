#!/usr/bin/env python3
"""Quantitative Anatomy of Classical Van der Waerden Numbers W(r, k):
1. Exact solution-space counts |C_{r,k}(N)|, combinatorial entropy h(N), and survival ratios sigma(N).
2. Extremal witness geometry at N* = W(r, k) - 1: invariant backbone, self-duality, autocorrelation.
3. Exact Szemeredi numbers r_k(N) and partition utilization ratio eta(r, k) = (W(r,k)-1)/(r*r_k(W(r,k)-1)).
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from vdw_unsat_engine import encode_coloring_cnf, extract_coloring, solve_single

RESULTS_PATH = ROOT / "results" / "classic_vdw_anatomy.json"


def _precompute_ap_masks(k: int, N: int) -> list[list[int]]:
    out: list[list[int]] = [[] for _ in range(N)]
    for pos in range(k - 1, N):
        max_d = pos // (k - 1)
        lst = []
        for d in range(1, max_d + 1):
            m = 0
            for j in range(1, k):
                m |= 1 << (pos - j * d)
            lst.append(m)
        out[pos] = lst
    return out


def exact_count_dfs_rgs(r: int, k: int, N_max: int, node_cap: int = 3_000_000) -> dict[int, dict]:
    """Per-N bitmask RGS DFS counting exact canonical and labeled k-AP-free r-colorings."""
    ap_masks = _precompute_ap_masks(k, N_max)
    perm_weights = [math.perm(r, u) for u in range(r + 1)]
    results: dict[int, dict] = {}

    for N in range(1, N_max + 1):
        t0 = time.perf_counter()
        masks = [0] * r
        nodes = 0
        total_labeled = 0
        canon_count = 0
        aborted = False

        masks[0] = 1
        nodes += 1
        if N == 1:
            canon_count = 1
            total_labeled = r
        else:
            def dfs(pos: int, used: int) -> None:
                nonlocal nodes, total_labeled, canon_count, aborted
                if aborted:
                    return
                limit_c = used + 1 if used < r else r
                req_list = ap_masks[pos]
                if pos == N - 1:
                    for c in range(limit_c):
                        mc = masks[c]
                        bad = False
                        for am in req_list:
                            if (mc & am) == am:
                                bad = True
                                break
                        if not bad:
                            new_used = used + 1 if c == used else used
                            canon_count += 1
                            total_labeled += perm_weights[new_used]
                    return
                for c in range(limit_c):
                    mc = masks[c]
                    bad = False
                    for am in req_list:
                        if (mc & am) == am:
                            bad = True
                            break
                    if bad:
                        continue
                    nodes += 1
                    if nodes >= node_cap:
                        aborted = True
                        return
                    masks[c] = mc | (1 << pos)
                    dfs(pos + 1, used + 1 if c == used else used)
                    masks[c] = mc
                    if aborted:
                        return

            dfs(1, 1)

        dt = time.perf_counter() - t0
        if aborted:
            results[N] = {"status": "CAP_EXCEEDED", "nodes": nodes, "time": round(dt, 4)}
            break
        results[N] = {
            "status": "EXACT_DFS",
            "canonical_count": canon_count,
            "labeled_count": total_labeled,
            "nodes": nodes,
            "time": round(dt, 4),
        }
        if total_labeled == 0:
            for N2 in range(N + 1, N_max + 1):
                results[N2] = {
                    "status": "EXACT_ZERO",
                    "canonical_count": 0,
                    "labeled_count": 0,
                    "nodes": 0,
                    "time": 0.0,
                }
            break
    return results


def exact_enum_sat_rgs(
    r: int, k: int, N: int, max_canon: int = 50_000, time_limit: float = 10.0, per_call_confl: int = 100_000
) -> dict:
    """Enumerate canonical S_r-orbits using quadratic L2R RGS + bounded-conflict SAT blocking."""
    t0 = time.perf_counter()
    clauses, _, _ = encode_coloring_cnf(
        [tuple(range(k))],
        r,
        N,
        sym_mode="quadratic_l2r",
        order_mode="left_to_right",
        z2_pairs=0,
        at_most_one=True,
    )
    witnesses: list[list[int]] = []
    perm_weights = [math.perm(r, u) for u in range(r + 1)]
    labeled_total = 0
    exhausted = False
    timed_out = False

    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        while True:
            if time.perf_counter() - t0 >= time_limit:
                timed_out = True
                break
            if len(witnesses) >= max_canon:
                break
            s.conf_budget(per_call_confl)
            res = s.solve_limited()
            if res is None:
                timed_out = True
                break
            if res is False:
                exhausted = True
                break
            model = s.get_model()
            col = extract_coloring(model, r, N)
            u = max(col) + 1
            labeled_total += perm_weights[u]
            witnesses.append(col)
            s.add_clause([-(pos * r + col[pos] + 1) for pos in range(N)])

    dt = time.perf_counter() - t0
    return {
        "N": N,
        "status": "EXACT_SAT_ENUM" if exhausted else ("TIMEOUT" if timed_out else "CAPPED"),
        "exhausted": exhausted,
        "canonical_count": len(witnesses),
        "labeled_count": labeled_total if exhausted else None,
        "time": round(dt, 4),
        "witnesses": witnesses,
    }


def sample_w43_75_witnesses(count: int = 20, time_per_call: float = 4.0) -> list[list[int]]:
    """Sample distinct canonical W(4,3)>75 witnesses via incremental blocking + algebraic seed."""
    clauses, _, _ = encode_coloring_cnf(
        [(0, 1, 2)], 4, 75, sym_mode="linear", order_mode="center_out", z2_pairs=0, at_most_one=True
    )
    witnesses: list[list[int]] = []
    seen_tuples: set[tuple[int, ...]] = set()
    t0 = time.perf_counter()
    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        while len(witnesses) < count and (time.perf_counter() - t0) < 15.0:
            s.conf_budget(50_000)
            res = s.solve_limited()
            if res is True:
                col = extract_coloring(s.get_model(), 4, 75)
                tc = tuple(col)
                if tc not in seen_tuples:
                    seen_tuples.add(tc)
                    witnesses.append(col)
                s.add_clause([-(pos * 4 + col[pos] + 1) for pos in range(75)])
            else:
                break
    return witnesses


def analyze_extremal_geometry(witnesses: list[list[int]], r: int, k: int, N: int) -> dict:
    if not witnesses:
        return {"witness_count": 0, "N": N}
    m_w = len(witnesses)
    total_pairs = N * (N - 1) // 2

    eq_backbone = 0
    neq_backbone = 0
    for i in range(N):
        for j in range(i + 1, N):
            if all(w[i] == w[j] for w in witnesses):
                eq_backbone += 1
            elif all(w[i] != w[j] for w in witnesses):
                neq_backbone += 1

    self_dual = 0
    strict_palindrome = 0
    for w in witnesses:
        rev = w[::-1]
        if rev == w:
            strict_palindrome += 1
        mapping: dict[int, int] = {}
        ok = True
        for a, b in zip(w, rev):
            if a in mapping and mapping[a] != b:
                ok = False
                break
            mapping[a] = b
        if ok and len(set(mapping.values())) == len(mapping):
            self_dual += 1

    max_lag = N // 2
    lag_means: dict[int, float] = {}
    for lag in range(1, max_lag + 1):
        denom = N - lag
        lag_means[lag] = sum(
            sum(1 for i in range(denom) if w[i] == w[i + lag]) / denom for w in witnesses
        ) / m_w

    m_star = N // (k - 1)
    top_lags = sorted(lag_means.items(), key=lambda kv: (-kv[1], kv[0]))[:5]
    argmax_hist: dict[int, int] = {}
    for w in witnesses:
        best_lag = max(
            range(1, max_lag + 1),
            key=lambda lag: sum(1 for i in range(N - lag) if w[i] == w[i + lag]) / (N - lag),
        )
        argmax_hist[best_lag] = argmax_hist.get(best_lag, 0) + 1

    balances = [sorted(w.count(c) for c in range(r)) for w in witnesses]
    uniq_balances: dict[str, int] = {}
    for b in balances:
        key = str(b)
        uniq_balances[key] = uniq_balances.get(key, 0) + 1

    return {
        "witness_count": m_w,
        "N": N,
        "total_vertex_pairs": total_pairs,
        "equal_backbone_pairs": eq_backbone,
        "unequal_backbone_pairs": neq_backbone,
        "backbone_fraction": round((eq_backbone + neq_backbone) / total_pairs, 4),
        "strict_palindrome_count": strict_palindrome,
        "sr_reflection_self_dual_count": self_dual,
        "sr_self_dual_fraction": round(self_dual / m_w, 4),
        "expected_ksum_period_m_star": m_star,
        "lag_m_star_mean_agreement": round(lag_means.get(m_star, 0.0), 4),
        "top_5_mean_lags": [[lag, round(val, 4)] for lag, val in top_lags],
        "argmax_lag_histogram": sorted(argmax_hist.items(), key=lambda kv: -kv[1])[:5],
        "class_size_distributions": sorted(uniq_balances.items(), key=lambda kv: -kv[1])[:8],
    }


def _solve_rk_card(N: int, k: int, size: int, solver_name: str, enc_type: EncType, time_limit: float) -> tuple[str, list[int] | None, float]:
    lits = list(range(1, N + 1))
    clauses: list[list[int]] = []
    for d in range(1, (N - 1) // (k - 1) + 1):
        for a in range(N - (k - 1) * d):
            clauses.append([-(a + j * d + 1) for j in range(k)])
    cnf = CardEnc.atleast(lits=lits, bound=size, top_id=N, encoding=enc_type)
    clauses.extend(cnf.clauses)
    st, model, info = solve_single(clauses, solver_name, time_limit=time_limit)
    if st == "SAT" and model is not None:
        pos = {x for x in model if x > 0 and x <= N}
        subset = [i for i in range(N) if (i + 1) in pos]
        sset = set(subset)
        for d in range(1, (N - 1) // (k - 1) + 1):
            for a in range(N - (k - 1) * d):
                assert not all((a + j * d) in sset for j in range(k))
        return "SAT", subset[:size], info["time"]
    return st, None, info["time"]


def compute_exact_rk_dual(N: int, k: int, lo_guess: int, time_limit: float = 12.0) -> dict:
    cur = lo_guess
    best_witness: list[int] | None = None
    while True:
        st, sub, dt = _solve_rk_card(N, k, cur, "cadical195", EncType.totalizer, time_limit)
        if st == "SAT" and sub is not None:
            best_witness = sub
            cur += 1
        elif st == "UNSAT":
            st2, _, dt2 = _solve_rk_card(N, k, cur, "glucose42", EncType.seqcounter, time_limit)
            return {
                "N": N,
                "k": k,
                "status": "EXACT_DUAL" if st2 == "UNSAT" else f"SINGLE_UNSAT_{st2}",
                "r_k": cur - 1,
                "unsat_bound_tested": cur,
                "cadical_totalizer_time": round(dt, 4),
                "glucose_seqcounter_status": st2,
                "glucose_seqcounter_time": round(dt2, 4),
                "witness": best_witness,
            }
        else:
            return {
                "N": N,
                "k": k,
                "status": "LOWER_BOUND_ONLY",
                "r_k_ge": cur - 1,
                "unknown_at": cur,
                "time": round(dt, 4),
                "witness": best_witness,
            }


def verify_brute_force_count(r: int, k: int, N: int) -> int:
    cnt = 0
    for code in range(r ** N):
        col = []
        x = code
        for _ in range(N):
            col.append(x % r)
            x //= r
        ok = True
        for d in range(1, (N - 1) // (k - 1) + 1):
            for a in range(N - (k - 1) * d):
                c0 = col[a]
                if all(col[a + j * d] == c0 for j in range(1, k)):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            cnt += 1
    return cnt


def build_curve_summary(entries: dict[int, dict], r: int) -> list[dict]:
    rows = []
    prev_lbl = 1
    for N in sorted(entries):
        rec = entries[N]
        lbl = rec.get("labeled_count")
        if lbl is None:
            rows.append({"N": N, **rec})
            prev_lbl = None
            continue
        canon = rec["canonical_count"]
        if lbl > 0:
            h_N = math.log(lbl, r) / N
            sigma = (lbl / (r * prev_lbl)) if (prev_lbl is not None and prev_lbl > 0) else None
        else:
            h_N = 0.0
            sigma = 0.0
        rows.append({
            "N": N,
            "canonical_count": canon,
            "labeled_count": lbl,
            "entropy_per_site": round(h_N, 5),
            "step_survival_sigma": round(sigma, 5) if sigma is not None else None,
            "source": rec.get("status", "EXACT"),
        })
        prev_lbl = lbl
    return rows


def main() -> None:
    print("=== Step 0: Brute-Force Unit Verification ===", flush=True)
    for (r, k, nmax) in [(2, 3, 9), (3, 3, 9), (2, 4, 12)]:
        dfs_res = exact_count_dfs_rgs(r, k, nmax, node_cap=500_000)
        for N in range(1, nmax + 1):
            assert dfs_res[N]["labeled_count"] == verify_brute_force_count(r, k, N)
        print(f"  [PASS] (r={r}, k={k}, N=1..{nmax})", flush=True)

    print("\n=== Step 1: Exact Solution-Space & Entropy Curves ===", flush=True)
    res_23 = exact_count_dfs_rgs(2, 3, 9, node_cap=1_000_000)
    sat_23_8 = exact_enum_sat_rgs(2, 3, 8, max_canon=1000, time_limit=5.0)
    assert sat_23_8["labeled_count"] == res_23[8]["labeled_count"]
    print(f"  (2,3) complete N=1..9; N=8 canon={res_23[8]['canonical_count']}, lbl={res_23[8]['labeled_count']}", flush=True)

    # (3, 3) N=1..27: DFS handles low N, fill remaining via SAT enum backward from 27!
    res_33 = exact_count_dfs_rgs(3, 3, 27, node_cap=2_500_000)
    last_dfs_33 = max(N for N, v in res_33.items() if v["status"] == "EXACT_DFS")
    print(f"  (3,3) exact DFS completed up to N={last_dfs_33}", flush=True)
    for N in range(last_dfs_33 + 1, 28):
        s_info = exact_enum_sat_rgs(3, 3, N, max_canon=120_000, time_limit=15.0, per_call_confl=200_000)
        if s_info["exhausted"]:
            res_33[N] = {k2: v2 for k2, v2 in s_info.items() if k2 != "witnesses"}
        else:
            res_33[N] = {k2: v2 for k2, v2 in s_info.items() if k2 != "witnesses"}
        print(f"  (3,3) SAT N={N}: {s_info['status']} canon={s_info['canonical_count']} ({s_info['time']}s)", flush=True)
    w33_26 = exact_enum_sat_rgs(3, 3, 26, max_canon=1000, time_limit=5.0)["witnesses"]

    # (2, 4) N=1..35: DFS + fill entire remaining middle/tail via SAT enum!
    res_24 = exact_count_dfs_rgs(2, 4, 35, node_cap=2_500_000)
    last_dfs_24 = max(N for N, v in res_24.items() if v["status"] == "EXACT_DFS")
    print(f"  (2,4) exact DFS completed up to N={last_dfs_24}", flush=True)
    for N in range(last_dfs_24 + 1, 36):
        s_info = exact_enum_sat_rgs(2, 4, N, max_canon=120_000, time_limit=15.0, per_call_confl=200_000)
        res_24[N] = {k2: v2 for k2, v2 in s_info.items() if k2 != "witnesses"}
        print(f"  (2,4) SAT N={N}: {s_info['status']} canon={s_info['canonical_count']} ({s_info['time']}s)", flush=True)
    w24_34 = exact_enum_sat_rgs(2, 4, 34, max_canon=1000, time_limit=5.0)["witnesses"]

    # Sample (4, 3) N=75 (bounded conflicts) and (2, 5) N=177
    print("\n  Sampling extremal witnesses at (4,3) N=75 and (2,5) N=177...", flush=True)
    w43_75 = sample_w43_75_witnesses(count=20)
    print(f"  (4,3) N=75 fast sample count: {len(w43_75)}", flush=True)
    s25_177 = exact_enum_sat_rgs(2, 5, 177, max_canon=1000, time_limit=8.0, per_call_confl=100_000)
    print(f"  (2,5) N=177 sample: status={s25_177['status']}, canon>={s25_177['canonical_count']} ({s25_177['time']}s)", flush=True)

    print("\n=== Step 2: Extremal Witness Geometry ===", flush=True)
    geom = {
        "(2,3)_N8": analyze_extremal_geometry(sat_23_8["witnesses"], 2, 3, 8),
        "(3,3)_N26": analyze_extremal_geometry(w33_26, 3, 3, 26),
        "(2,4)_N34": analyze_extremal_geometry(w24_34, 2, 4, 34),
        "(4,3)_N75_sample": analyze_extremal_geometry(w43_75, 4, 3, 75),
        "(2,5)_N177_sample": analyze_extremal_geometry(s25_177["witnesses"], 2, 5, 177),
    }
    for name, g in geom.items():
        if g["witness_count"] == 0:
            print(f"  {name}: 0 witnesses captured", flush=True)
        else:
            print(f"  {name}: witnesses={g['witness_count']}, self_dual={g['sr_self_dual_fraction']}, backbone={g['backbone_fraction']}, m*={g['expected_ksum_period_m_star']} (agr={g['lag_m_star_mean_agreement']}), top={g['top_5_mean_lags'][:3]}", flush=True)

    print("\n=== Step 3: Exact Szemeredi r_k(N) & Partition Utilization ===", flush=True)
    rk_checks = [
        (3, 8, 4),
        (3, 26, 10),
        (3, 37, 13),
        (3, 75, 22),
        (4, 11, 8),
        (4, 34, 18),
        (5, 44, 28),
    ]
    rk_results = {}
    for k, N, lo in rk_checks:
        r_info = compute_exact_rk_dual(N, k, lo_guess=lo, time_limit=12.0)
        rk_results[f"r_{k}({N})"] = r_info
        val_str = f"exact {r_info['r_k']}" if "r_k" in r_info else f">= {r_info['r_k_ge']}"
        print(f"  r_{k}({N}): {val_str} [{r_info['status']}]", flush=True)

    exact_thresholds = [
        (2, 3, 9, rk_results["r_3(8)"].get("r_k")),
        (3, 3, 27, rk_results["r_3(26)"].get("r_k")),
        (4, 3, 76, rk_results["r_3(75)"].get("r_k", rk_results["r_3(75)"].get("r_k_ge"))),
        (2, 4, 35, rk_results["r_4(34)"].get("r_k")),
    ]
    utilization_rows = []
    for r, k, w_val, rk_val in exact_thresholds:
        n_star = w_val - 1
        rk_exact = rk_results[f"r_{k}({n_star})"].get("r_k")
        eta = round(n_star / (r * rk_exact), 4) if rk_exact else None
        utilization_rows.append({
            "r": r, "k": k, "W": w_val, "N_star": n_star,
            "r_k_N_star": rk_exact,
            "r_k_lower_if_open": rk_val if rk_exact is None else None,
            "pigeonhole_ceiling": r * rk_exact if rk_exact else None,
            "partition_utilization_eta": eta,
        })
        print(f"  Utilization eta({r},{k}): {n_star} / ({r} * {rk_val}) = {round(n_star/(r*rk_val), 4) if rk_val else None} (exact={rk_exact is not None})", flush=True)

    payload = {
        "curves": {
            "(2,3)": build_curve_summary(res_23, 2),
            "(3,3)": build_curve_summary(res_33, 3),
            "(2,4)": build_curve_summary(res_24, 2),
        },
        "near_threshold_probes": {
            "(4,3)_N75_sample": len(w43_75),
            "(2,5)_N177": {k2: v2 for k2, v2 in s25_177.items() if k2 != "witnesses"},
        },
        "extremal_geometry": geom,
        "szemeredi_rk": rk_results,
        "partition_utilization": utilization_rows,
        "extremal_samples": {
            "w23_8": ["".join(str(c) for c in w) for w in sat_23_8["witnesses"]],
            "w33_26_all": ["".join(str(c) for c in w) for w in w33_26],
            "w24_34_all": ["".join(str(c) for c in w) for w in w24_34],
            "w43_75_sample": ["".join(str(c) for c in w) for w in w43_75[:5]],
            "w25_177_sample": ["".join(str(c) for c in w) for w in s25_177["witnesses"][:5]],
        },
    }
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"\nSaved classical anatomy results to {RESULTS_PATH}", flush=True)


if __name__ == "__main__":
    main()
