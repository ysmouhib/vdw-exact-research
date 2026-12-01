#!/usr/bin/env python3
"""Cycle 5 Step 2:
1. Universal 2-color distinct Rado law R_2(z + kx = (k+1)y) verification (k=1..24 triple UNSAT,
   k=1..50 closed-form colorings, minimal UNSAT cores at k=4, 12, 16, certificates k=4,9..12).
2. 3-color Rado frontier check: R_3(z+6x=7y) at N=69 multi-solver audit & R_3(z+8x=9y) climb.
3. Complete prime-modulus cyclic classification P(r, k) across all six classical families.
4. Subgroup-coset attack on W_c(3, 4) at M = 75.
"""
from __future__ import annotations

import hashlib
import json
import random
import sys
import time
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from classic_cyclic_and_blowup import (
    build_power_residue,
    compute_exact_alpha_cyclic,
    encode_cyclic_cnf,
    triple_solve_cyclic,
    verify_cyclic_coloring,
)
from gallai_rado_sls_and_sat import (
    climb_gallai_frontier,
    save_frontier_cert,
)
from vdw_unsat_engine import (
    encode_coloring_cnf,
    extract_coloring,
    homothets,
    solve_cms511,
    solve_single,
    verify_coloring_direct,
)

RESULTS_PATH = ROOT / "results" / "rado_and_cyclic_frontiers.json"
CERTS_DIR = ROOT / "certificates"
ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"


def rado2_odd_col(k: int) -> list[int]:
    N = 4 * k + 4
    return [x % 2 if x < 2 * k + 2 else 1 - (x % 2) for x in range(N)]


def rado2_mod4_col(k: int) -> list[int]:
    N = 4 * k + 4
    return [1 if (x % 4 == 0 or x % 4 == 3) else 0 for x in range(N)]


def rado2_even_col(k: int) -> list[int]:
    return (
        [1 - (i % 2) for i in range(k)]
        + [i % 2 for i in range(k)]
        + [1, 0]
        + [i % 2 for i in range(k)]
        + [1 - (i % 2) for i in range(k)]
    )


def rado2_predicted_unsat(k: int) -> int:
    return 4 * k + 3 if (k % 4 == 0) else 4 * k + 5


def rado2_best_witness(k: int) -> list[int]:
    if k % 2 == 1:
        return rado2_odd_col(k)
    if k % 4 == 2:
        return rado2_mod4_col(k)
    return rado2_even_col(k)


def extract_mus_core_rado2(k: int, N: int) -> dict:
    """Extract a minimal UNSAT core of triples for 2-color Rado at (k, N)."""
    shapes = [(0, 1, k + 1), (0, k, k + 1)]
    edges = homothets(shapes, N)
    cls: list[list[int]] = []
    assumps: list[int] = []
    top = N
    for idx_e, (a, b, c) in enumerate(edges):
        sel = top + 1 + idx_e
        assumps.append(sel)
        cls.append([-sel, a + 1, b + 1, c + 1])
        cls.append([-sel, -(a + 1), -(b + 1), -(c + 1)])

    with Solver(name="cadical195", bootstrap_with=cls) as s:
        s.conf_budget(500_000)
        res = s.solve_limited(assumptions=assumps)
        if res is not False:
            return {"status": "NO_CORE", "edge_count": len(edges)}
        core = set(s.get_core())

    active = [i for i in range(len(edges)) if (top + 1 + i) in core]
    for i in list(active):
        cand = [top + 1 + j for j in active if j != i]
        with Solver(name="cadical195", bootstrap_with=cls) as s:
            s.conf_budget(200_000)
            res = s.solve_limited(assumptions=cand)
            if res is False:
                active.remove(i)

    mus_edges = [list(edges[i]) for i in active]
    verts = sorted({x for e in mus_edges for x in e})
    return {
        "status": "OK",
        "k": k,
        "N": N,
        "total_edges": len(edges),
        "mus_edge_count": len(mus_edges),
        "mus_vertex_count": len(verts),
        "mus_edges": mus_edges,
    }


def run_rado2_universal() -> dict:
    print("=== Step 2A: Universal 2-Color Rado Closed-Form Verification ===", flush=True)
    constructions = {}
    for k in range(1, 51):
        shapes = [(0, 1, k + 1), (0, k, k + 1)]
        col = rado2_best_witness(k)
        bad = verify_coloring_direct(shapes, 2, col)
        assert bad == 0, f"Closed-form R2 failed at k={k}, bad={bad}"
        constructions[str(k)] = {"N_sat": len(col), "bad": 0}
    print("  Verified closed-form constructions (bad=0) for all k = 1..50.", flush=True)

    triple_unsat = {}
    for k in range(1, 25):
        shapes = [(0, 1, k + 1), (0, k, k + 1)]
        N = rado2_predicted_unsat(k)
        # Unbroken (plus complementary vertex 0 = color 0 only for symmetry, or completely unbroken!)
        cls, _, _ = encode_coloring_cnf(shapes, 2, N, sym_mode="none", order_mode="left_to_right", at_most_one=True)
        st1, _, i1 = solve_single(cls, "cadical195", time_limit=15.0)
        st2, _, i2 = solve_single(cls, "glucose42", time_limit=15.0)
        st3, _, i3 = solve_cms511(cls, time_limit=15.0, threads=1)
        assert st1 == "UNSAT" and st2 == "UNSAT" and st3 == "UNSAT", f"R2({k}, {N}) UNSAT failed: {st1},{st2},{st3}"
        triple_unsat[str(k)] = {
            "N_unsat": N,
            "mod4": k % 4,
            "cadical195": round(i1["time"], 4),
            "glucose42": round(i2["time"], 4),
            "cms511": round(i3["time"], 4),
        }
    print("  Triple-solver clean-room UNSAT verified for all k = 1..24.", flush=True)

    # Extract MUS cores for k=4, 12, 16
    mus_cores = {}
    for k_mus in (4, 12, 16):
        N_mus = 4 * k_mus + 3
        m = extract_mus_core_rado2(k_mus, N_mus)
        print(f"  MUS R2(k={k_mus}, N={N_mus}): status={m['status']}, edges={m.get('mus_edge_count')}, verts={m.get('mus_vertex_count')}", flush=True)
        if k_mus == 16 and m.get("mus_edge_count", 999) > 150:
            m["mus_edges_omitted"] = True
            m.pop("mus_edges", None)
        mus_cores[f"k{k_mus}_N{N_mus}"] = m

    # Save explicit SHA-256 certificates for k=4 and k=9,10,11,12 (making k=6..12 contiguous!)
    certs = {}
    for k_c in (4, 9, 10, 11, 12):
        shapes = [(0, 1, k_c + 1), (0, k_c, k_c + 1)]
        col = rado2_best_witness(k_c)
        fname = f"rado_R2_k{k_c}_N{len(col)}.json"
        sha = save_frontier_cert(fname, f"R2(z+{k_c}x={k_c+1}y)", shapes, 2, col, "closed_form_theorem")
        certs[fname] = {"k": k_c, "N": len(col), "exact": 4 * k_c + 3 if k_c % 4 == 0 else 4 * k_c + 5, "sha256": sha}
        print(f"  Saved {fname} (sha={sha[:12]}...)", flush=True)

    return {
        "closed_form_k1_to_50_all_valid": True,
        "exact_unsat_k1_to_24": triple_unsat,
        "mus_cores": mus_cores,
        "certificates": certs,
    }


def run_rado3_frontiers() -> dict:
    print("\n=== Step 2B: R_3(z+6x=7y) at N=69 Multi-Solver Audit & R_3(z+8x=9y) Climb ===", flush=True)
    shapes6 = [(0, 1, 7), (0, 6, 7)]
    r3_k6_audit: dict = {}
    for cfg_name, z2p in [("C2_center_out_Z2", 18), ("C1_linear_center_out", 0)]:
        cls, _, _ = encode_coloring_cnf(
            shapes6, 3, 69, sym_mode="linear", order_mode="center_out", z2_pairs=z2p, at_most_one=True
        )
        cfg_res = {}
        for sname in ("gluecard4", "cadical153", "glucose42", "cadical195"):
            st, mod, info = solve_single(cls, sname, time_limit=80.0)
            print(f"  R3(k=6, N=69) [{cfg_name}] {sname}: {st} ({info['time']:.2f}s)", flush=True)
            cfg_res[sname] = {"status": st, "time": round(info["time"], 3)}
            if st == "SAT" and mod is not None:
                col = extract_coloring(mod, 3, 69)
                assert verify_coloring_direct(shapes6, 3, col) == 0
                cfg_res["witness_found"] = True
        st_cms, _, inf_cms = solve_cms511(cls, time_limit=80.0, threads=4)
        print(f"  R3(k=6, N=69) [{cfg_name}] cms511(t=4): {st_cms} ({inf_cms['time']:.2f}s)", flush=True)
        cfg_res["cms511_t4"] = {"status": st_cms, "time": round(inf_cms["time"], 3)}
        r3_k6_audit[cfg_name] = cfg_res
        # If >= 2 distinct solvers returned UNSAT under C2, no need to burn extra 400s on C1 unless fast
        unsat_solvers = [k for k, v in cfg_res.items() if isinstance(v, dict) and v.get("status") == "UNSAT"]
        if len(unsat_solvers) >= 2:
            print(f"  -> Confirmed R_3(z+6x=7y) = 69 by {len(unsat_solvers)} solvers: {unsat_solvers}!", flush=True)
            break

    # Climb R_3(z+8x=9y)
    shapes8 = [(0, 1, 9), (0, 8, 9)]
    # Quick warm seed search via cadical195 at N=90 first, then incremental tabu climb
    cls90, _, _ = encode_coloring_cnf(shapes8, 3, 90, sym_mode="linear", order_mode="center_out", z2_pairs=18)
    st90, m90, i90 = solve_single(cls90, "cadical195", time_limit=20.0)
    warm90 = extract_coloring(m90, 3, 90) if (st90 == "SAT" and m90 is not None) else None
    r3_k8_res = climb_gallai_frontier(
        "R3(z+8x=9y)",
        shapes8,
        3,
        n_start=91 if warm90 is not None else 85,
        n_max=135,
        warm_col_init=warm90,
        sym_z2=True,
        sls_seeds=4,
        sls_secs=3.0,
        cdcl_budget=15.0,
        final_budget=25.0,
        cert_prefix="rado_R3_k8",
        cleanup_glob="rado_R3_k8_N*.json",
    )
    return {"R3_k6_N69_audit": r3_k6_audit, "R3_k8_climb": r3_k8_res}


def _primes_in(lo: int, hi: int) -> list[int]:
    out = []
    for n in range(max(2, lo), hi + 1):
        if all(n % d != 0 for d in range(2, int(n**0.5) + 1)):
            out.append(n)
    return out


def run_prime_classification() -> dict:
    print("\n=== Step 2C: Complete Prime-Modulus Cyclic Classification P(r, k) ===", flush=True)
    specs = [
        ("(2,3)", 2, 3, 4),
        ("(3,3)", 3, 3, 13),
        ("(2,4)", 2, 4, 11),
        ("(4,3)", 4, 3, 37),
        ("(2,5)", 2, 5, 43),
        ("(3,4)", 3, 4, 97),
    ]
    all_res = {}
    for label, r, k, dmax in specs:
        primes = _primes_in(k, dmax)
        entries = []
        valid_primes = []
        unsat_primes = []
        open_primes = []
        for p in primes:
            # First check power residue heuristic mod p for instant algebraic SAT!
            found_alg = None
            for z0 in range(r):
                col = build_power_residue(p, r)
                col[0] = z0
                if verify_cyclic_coloring(col, r, k, injective_only=True) == 0:
                    found_alg = col
                    break
            if found_alg is not None:
                res = {"M": p, "status": "SAT", "solver": "power_residue", "time": 0.0, "witness": "".join(ALPHABET[c] for c in found_alg)}
            else:
                res = triple_solve_cyclic(r, k, p, injective_only=True, rgs_mode="linear", time_limit=10.0)
            entries.append(res)
            st = res["status"]
            if st == "SAT":
                valid_primes.append(p)
            elif st == "TRIPLE_UNSAT":
                unsat_primes.append(p)
            else:
                open_primes.append({"p": p, **res})
        print(f"  P{label} (p in [{k}..{dmax}]): SAT={valid_primes}, TRIPLE_UNSAT={unsat_primes}, OTHER={len(open_primes)}", flush=True)
        all_res[label] = {
            "r": r,
            "k": k,
            "ceiling_Dmax": dmax,
            "primes_ge_k": primes,
            "valid_primes": valid_primes,
            "unsat_primes": unsat_primes,
            "other_primes": open_primes,
            "details": entries,
        }
    return all_res


def cyclic_tabu_search(
    r: int, k: int, M: int, *, max_seconds: float = 15.0, seed: int = 1
) -> list[int] | None:
    """Fast incremental breakout tabu search on injective cyclic hypergraph Z_M."""
    rng = random.Random(seed)
    seen: set[tuple[int, ...]] = set()
    edges: list[tuple[int, ...]] = []
    for d in range(1, M):
        for b in range(M):
            pts = tuple(sorted({(b + j * d) % M for j in range(k)}))
            if len(pts) == k and pts not in seen:
                seen.add(pts)
                edges.append(pts)

    m_edges = len(edges)
    inc: list[list[int]] = [[] for _ in range(M)]
    for e_idx, H in enumerate(edges):
        for v in H:
            inc[v].append(e_idx)

    col = [rng.randrange(r) for _ in range(M)]
    edge_cnt = [[0] * r for _ in range(m_edges)]
    weights = [1] * m_edges
    bad_list: list[int] = []
    bad_pos = [-1] * m_edges

    def _add_bad(ei: int) -> None:
        if bad_pos[ei] == -1:
            bad_pos[ei] = len(bad_list)
            bad_list.append(ei)

    def _rem_bad(ei: int) -> None:
        pos = bad_pos[ei]
        if pos != -1:
            last = bad_list.pop()
            if pos < len(bad_list):
                bad_list[pos] = last
                bad_pos[last] = pos
            bad_pos[ei] = -1

    for ei, H in enumerate(edges):
        cnt = edge_cnt[ei]
        for v in H:
            cnt[col[v]] += 1
        if cnt[col[H[0]]] == k:
            _add_bad(ei)

    if not bad_list:
        return col

    best_bad = len(bad_list)
    best_col = list(col)
    tabu = [[0] * r for _ in range(M)]
    t0 = time.perf_counter()
    steps_since_best = 0
    step = 0

    while bad_list and (time.perf_counter() - t0) < max_seconds:
        step += 1
        e_pick = bad_list[rng.randrange(len(bad_list))]
        H = edges[e_pick]
        best_wdelta = 10**18
        cands: list[tuple[int, int]] = []
        cur_bad = len(bad_list)
        for v in H:
            old_c = col[v]
            for new_c in range(r):
                if new_c == old_c:
                    continue
                wdelta = 0
                udelta = 0
                for ei in inc[v]:
                    cnt = edge_cnt[ei]
                    if cnt[old_c] == k:
                        wdelta -= weights[ei]
                        udelta -= 1
                    elif cnt[new_c] == k - 1:
                        wdelta += weights[ei]
                        udelta += 1
                if tabu[v][new_c] > step and (cur_bad + udelta) >= best_bad:
                    continue
                if wdelta < best_wdelta:
                    best_wdelta = wdelta
                    cands = [(v, new_c)]
                elif wdelta == best_wdelta:
                    cands.append((v, new_c))
        if not cands:
            v_best = H[rng.randrange(k)]
            choices = [c for c in range(r) if c != col[v_best]]
            c_best = choices[rng.randrange(len(choices))]
        else:
            if best_wdelta >= 0 and rng.random() < 0.25:
                weights[e_pick] += 1
            v_best, c_best = cands[rng.randrange(len(cands))]

        old_c = col[v_best]
        col[v_best] = c_best
        tabu[v_best][old_c] = step + rng.randint(2, 8)
        for ei in inc[v_best]:
            cnt = edge_cnt[ei]
            was_bad = cnt[old_c] == k
            cnt[old_c] -= 1
            cnt[c_best] += 1
            now_bad = cnt[c_best] == k
            if was_bad and not now_bad:
                _rem_bad(ei)
            elif now_bad and not was_bad:
                _add_bad(ei)

        if len(bad_list) < best_bad:
            best_bad = len(bad_list)
            best_col = list(col)
            steps_since_best = 0
        else:
            steps_since_best += 1
            if steps_since_best >= 15_000:
                steps_since_best = 0
                col = list(best_col)
                for ei in range(m_edges):
                    bad_pos[ei] = -1
                    for c in range(r):
                        edge_cnt[ei][c] = 0
                bad_list.clear()
                for v in rng.sample(range(M), max(1, M // 12)):
                    col[v] = rng.randrange(r)
                for ei, H2 in enumerate(edges):
                    for v in H2:
                        edge_cnt[ei][col[v]] += 1
                    if edge_cnt[ei][col[H2[0]]] == k:
                        _add_bad(ei)

    return col if not bad_list else None


def run_wc34_coset_attack() -> dict:
    print("\n=== Step 2D: Subgroup-Coset Attack on W_c(3, 4) at M = 75 ===", flush=True)
    a5 = compute_exact_alpha_cyclic(3, 5, True, 5.0)
    a15 = compute_exact_alpha_cyclic(3, 15, True, 5.0)
    a25 = compute_exact_alpha_cyclic(3, 25, True, 5.0)
    print(f"  Dual-certified alpha_3^inj: Z_5={a5['alpha']}, Z_15={a15['alpha']}, Z_25={a25['alpha']}", flush=True)
    assert a5["status"] == "EXACT_DUAL" and a5["alpha"] == 2
    assert a15["status"] == "EXACT_DUAL" and a15["alpha"] == 4
    assert a25["status"] == "EXACT_DUAL" and a25["alpha"] == 7

    # 1) Incremental cyclic tabu attack (8 seeds x 2.0s = ~16s total)
    tabu_witness = None
    for seed in range(1, 9):
        w = cyclic_tabu_search(4, 3, 75, max_seconds=2.0, seed=7500 + seed)
        if w is not None:
            assert verify_cyclic_coloring(w, 4, 3, injective_only=True) == 0
            tabu_witness = w
            text = "".join(ALPHABET[c] for c in w)
            sha = hashlib.sha256(text.encode()).hexdigest()
            cp = CERTS_DIR / "cyclic_Wc_3_4_M75.json"
            cp.write_text(
                json.dumps(
                    {
                        "kind": "cyclic-van-der-Waerden-coloring",
                        "r": 4,
                        "k": 3,
                        "M": 75,
                        "coloring": text,
                        "sha256_coloring": sha,
                        "bad": 0,
                        "method": f"cyclic_tabu_seed_{7500+seed}",
                    },
                    indent=2,
                )
                + "\n"
            )
            print(f"  BREAKTHROUGH: W_c(3,4) M=75 SAT by cyclic_tabu! Saved {cp.name} => W_c(3,4)=76!", flush=True)
            return {
                "alpha_baselines": {"Z_5": a5, "Z_15": a15, "Z_25": a25},
                "M75_tabu_status": "SAT",
                "cert_file": cp.name,
                "sha256": sha,
            }
    print("  M=75 cyclic tabu found no witness across 8 seeds (16s); launching coset-cut CDCL...", flush=True)

    # 2) Sound subgroup-coset-cut CNF for M=75
    v = lambda pos, c: pos * 4 + c + 1
    cls, top = encode_cyclic_cnf(4, 3, 75, injective_only=True, rgs_mode="linear")
    # Add exact coset cuts for Z_5, Z_15, Z_25 (global <= 21 follows from summing 3 cosets of Z_25)
    for c in range(4):
        for r0 in range(15):
            cnf = CardEnc.atmost(lits=[v(r0 + 15 * j, c) for j in range(5)], bound=2, top_id=top, encoding=EncType.totalizer)
            cls.extend(cnf.clauses); top = max(top, cnf.nv)
        for r0 in range(5):
            cnf = CardEnc.atmost(lits=[v(r0 + 5 * j, c) for j in range(15)], bound=4, top_id=top, encoding=EncType.totalizer)
            cls.extend(cnf.clauses); top = max(top, cnf.nv)
        for r0 in range(3):
            cnf = CardEnc.atmost(lits=[v(r0 + 3 * j, c) for j in range(25)], bound=7, top_id=top, encoding=EncType.totalizer)
            cls.extend(cnf.clauses); top = max(top, cnf.nv)

    cdcl_res = {}
    for sname in ("gluecard4", "glucose42", "cadical195"):
        st, mod, info = solve_single(cls, sname, time_limit=60.0)
        print(f"  W_c(3,4) M=75 [coset_cuts] {sname}: {st} ({info['time']:.2f}s)", flush=True)
        cdcl_res[sname] = {"status": st, "time": round(info["time"], 3)}
        if st == "SAT" and mod is not None:
            w = extract_coloring(mod, 4, 75)
            assert verify_cyclic_coloring(w, 4, 3, injective_only=True) == 0
            text = "".join(ALPHABET[c] for c in w)
            sha = hashlib.sha256(text.encode()).hexdigest()
            cp = CERTS_DIR / "cyclic_Wc_3_4_M75.json"
            cp.write_text(
                json.dumps(
                    {
                        "kind": "cyclic-van-der-Waerden-coloring",
                        "r": 4,
                        "k": 3,
                        "M": 75,
                        "coloring": text,
                        "sha256_coloring": sha,
                        "bad": 0,
                        "method": f"coset_cut_cdcl({sname})",
                    },
                    indent=2,
                )
                + "\n"
            )
            cdcl_res["cert_file"] = cp.name
            cdcl_res["sha256"] = sha
            break

    return {
        "alpha_baselines": {"Z_5": a5, "Z_15": a15, "Z_25": a25},
        "M75_tabu_status": "UNKNOWN_16s",
        "M75_coset_cdcl": cdcl_res,
    }


def main() -> None:
    t0 = time.perf_counter()
    CERTS_DIR.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)

    r2 = run_rado2_universal()
    r3 = run_rado3_frontiers()
    primes = run_prime_classification()
    wc34 = run_wc34_coset_attack()

    payload = {
        "rado2_universal": r2,
        "rado3_frontiers": r3,
        "prime_classification": primes,
        "wc34_coset_attack": wc34,
        "total_time_s": round(time.perf_counter() - t0, 2),
    }
    RESULTS_PATH.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"\nSaved Step 2 results to {RESULTS_PATH} in {payload['total_time_s']}s", flush=True)


if __name__ == "__main__":
    main()
