#!/usr/bin/env python3
"""Cycle 3: Hybrid Incremental Hypergraph Tabu Search (hgls_w/vdw_tabu style) +
Portfolio CDCL on open Gallai and Rado frontiers.
"""
from __future__ import annotations

import hashlib
import json
import random
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from vdw_unsat_engine import (
    encode_coloring_cnf,
    extract_coloring,
    homothets,
    portfolio_solve,
    solve_single,
    verify_coloring_direct,
)

RESULTS_PATH = ROOT / "results" / "gallai_rado_cycle3.json"
CERTS_DIR = ROOT / "certificates"


def homothet_tabu_search(
    shapes: list[tuple[int, ...]],
    r: int,
    N: int,
    *,
    max_seconds: float = 10.0,
    warm_col: list[int] | None = None,
    seed: int = 1,
) -> list[int] | None:
    """Incremental weighted breakout tabu search on homothet hypergraphs."""
    rng = random.Random(seed)
    edges = homothets(shapes, N)
    m_edges = len(edges)
    inc: list[list[int]] = [[] for _ in range(N)]
    for e_idx, H in enumerate(edges):
        for v in H:
            inc[v].append(e_idx)

    if warm_col is not None and len(warm_col) == N:
        col = list(warm_col)
    elif warm_col is not None and len(warm_col) == N - 1:
        extra = rng.randrange(r)
        col = (list(warm_col) + [extra]) if (seed % 2 == 0) else ([extra] + list(warm_col))
    else:
        col = [rng.randrange(r) for _ in range(N)]

    edge_cnt = [[0] * r for _ in range(m_edges)]
    edge_len = [len(H) for H in edges]
    weights = [1] * m_edges
    bad_list: list[int] = []
    bad_pos = [-1] * m_edges

    def _add_bad(e_idx: int) -> None:
        if bad_pos[e_idx] == -1:
            bad_pos[e_idx] = len(bad_list)
            bad_list.append(e_idx)

    def _rem_bad(e_idx: int) -> None:
        pos = bad_pos[e_idx]
        if pos != -1:
            last = bad_list.pop()
            if pos < len(bad_list):
                bad_list[pos] = last
                bad_pos[last] = pos
            bad_pos[e_idx] = -1

    for e_idx, H in enumerate(edges):
        cnt = edge_cnt[e_idx]
        for v in H:
            cnt[col[v]] += 1
        if cnt[col[H[0]]] == edge_len[e_idx]:
            _add_bad(e_idx)

    if not bad_list:
        assert verify_coloring_direct(shapes, r, col) == 0
        return col

    best_bad = len(bad_list)
    best_col = list(col)
    tabu = [[0] * r for _ in range(N)]
    t0 = time.perf_counter()
    steps_since_best = 0
    step = 0

    while bad_list and (time.perf_counter() - t0) < max_seconds:
        step += 1
        e_pick = bad_list[rng.randrange(len(bad_list))]
        H = edges[e_pick]
        if rng.random() < 0.02:
            v_best = H[rng.randrange(len(H))]
            choices = [c for c in range(r) if c != col[v_best]]
            c_best = choices[rng.randrange(len(choices))]
        else:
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
                    for e_idx in inc[v]:
                        cnt = edge_cnt[e_idx]
                        L = edge_len[e_idx]
                        if cnt[old_c] == L:
                            wdelta -= weights[e_idx]
                            udelta -= 1
                        elif cnt[new_c] == L - 1:
                            wdelta += weights[e_idx]
                            udelta += 1
                    is_tabu = tabu[v][new_c] > step
                    if is_tabu and (cur_bad + udelta) >= best_bad:
                        continue
                    if wdelta < best_wdelta:
                        best_wdelta = wdelta
                        cands = [(v, new_c)]
                    elif wdelta == best_wdelta:
                        cands.append((v, new_c))

            if not cands:
                # Forced random escape from H
                v_best = H[rng.randrange(len(H))]
                choices = [c for c in range(r) if c != col[v_best]]
                c_best = choices[rng.randrange(len(choices))]
            else:
                if best_wdelta >= 0 and rng.random() < 0.25:
                    weights[e_pick] += 1
                v_best, c_best = cands[rng.randrange(len(cands))]

        old_c = col[v_best]
        col[v_best] = c_best
        tabu[v_best][old_c] = step + rng.randint(2, 8)
        for e_idx in inc[v_best]:
            cnt = edge_cnt[e_idx]
            L = edge_len[e_idx]
            was_bad = cnt[old_c] == L
            cnt[old_c] -= 1
            cnt[c_best] += 1
            now_bad = cnt[c_best] == L
            if was_bad and not now_bad:
                _rem_bad(e_idx)
            elif now_bad and not was_bad:
                _add_bad(e_idx)

        if len(bad_list) < best_bad:
            best_bad = len(bad_list)
            best_col = list(col)
            steps_since_best = 0
        else:
            steps_since_best += 1
            if steps_since_best >= 15_000:
                steps_since_best = 0
                col = list(best_col)
                # Rebuild counts & perturb slightly
                for e_idx in range(m_edges):
                    bad_pos[e_idx] = -1
                    for c in range(r):
                        edge_cnt[e_idx][c] = 0
                bad_list.clear()
                for v in rng.sample(range(N), max(1, N // 15)):
                    col[v] = rng.randrange(r)
                for e_idx, H2 in enumerate(edges):
                    for v in H2:
                        edge_cnt[e_idx][col[v]] += 1
                    if edge_cnt[e_idx][col[H2[0]]] == edge_len[e_idx]:
                        _add_bad(e_idx)

    if not bad_list:
        assert verify_coloring_direct(shapes, r, col) == 0
        return col
    return None


def save_frontier_cert(filename: str, name: str, shapes: list[tuple[int, ...]], r: int, col: list[int], method: str) -> str:
    alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"
    col_str = "".join(alphabet[c] for c in col)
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


def load_cert_coloring(path: Path) -> list[int] | None:
    if not path.exists():
        return None
    data = json.loads(path.read_text())
    return [int(ch) for ch in data["coloring"]]


def climb_gallai_frontier(
    name: str,
    shapes: list[tuple[int, ...]],
    r: int,
    n_start: int,
    n_max: int,
    *,
    warm_cert: Path | None = None,
    warm_col_init: list[int] | None = None,
    m_cov: int | None = None,
    sym_z2: bool = False,
    sls_seeds: int = 3,
    sls_secs: float = 8.0,
    cdcl_budget: float = 45.0,
    final_budget: float = 90.0,
    cert_prefix: str = "frontier",
    cleanup_glob: str | None = None,
) -> dict:
    print(f"\n--- Climbing {name} from N={n_start} (warm={warm_cert.name if warm_cert else 'init' if warm_col_init else 'none'}) ---", flush=True)
    cur_col = load_cert_coloring(warm_cert) if warm_cert else (list(warm_col_init) if warm_col_init else None)
    out: dict = {"max_sat_N": n_start - 1 if cur_col else None, "steps": {}}
    best_file: Path | None = warm_cert if (warm_cert and warm_cert.exists()) else None

    for N in range(n_start, n_max + 1):
        found_col = None
        how = ""
        # 1) Tabu SLS
        for s_idx in range(sls_seeds):
            found_col = homothet_tabu_search(
                shapes, r, N, max_seconds=sls_secs, warm_col=cur_col, seed=100 * N + s_idx + 1
            )
            if found_col is not None:
                how = f"tabu_sls(seed={100*N+s_idx+1})"
                break

        # 2) Portfolio CDCL fallback
        if found_col is None and cdcl_budget > 0:
            cov_shapes = [tuple(range(m_cov))] if m_cov else None
            cls, _, _ = encode_coloring_cnf(
                shapes,
                r,
                N,
                sym_mode="linear",
                order_mode="center_out",
                z2_pairs=18 if sym_z2 else 0,
                at_most_one=True,
                color_cover_shapes=cov_shapes,
            )
            st, model, info = portfolio_solve(cls, budget_seconds=cdcl_budget)
            if st == "SAT" and model is not None:
                found_col = extract_coloring(model, r, N)
                how = f"cdcl({info['solver']}, {info['time']:.2f}s)"
            elif st == "UNSAT":
                sec = "gluecard4" if info.get("solver") != "gluecard4" else "glucose42"
                st2, _, info2 = solve_single(cls, sec, time_limit=max(120.0, final_budget))
                out["exact_value"] = N
                out["steps"][str(N)] = {
                    "status": "UNSAT",
                    "solver": info.get("solver"),
                    "time": round(info["time"], 3),
                    "confirm_solver": sec,
                    "confirm_status": st2,
                    "confirm_time": round(info2["time"], 3),
                }
                print(f"  {name} N={N}: UNSAT ({info.get('solver')}, {info['time']:.2f}s) / confirm {sec}={st2}", flush=True)
                break

        if found_col is not None:
            assert verify_coloring_direct(shapes, r, found_col) == 0
            cur_col = found_col
            out["max_sat_N"] = N
            cp = CERTS_DIR / f"{cert_prefix}_N{N}.json"
            sha = save_frontier_cert(cp.name, name, shapes, r, cur_col, how)
            out["steps"][str(N)] = {"status": "SAT", "method": how, "sha256": sha}
            print(f"  {name} N={N}: SAT via {how}", flush=True)
            if best_file is not None and best_file.exists() and best_file != cp:
                best_file.unlink()
            best_file = cp
        else:
            # Final UNSAT/UNKNOWN check at stopping N
            if final_budget > 0:
                cov_shapes = [tuple(range(m_cov))] if m_cov else None
                cls, _, _ = encode_coloring_cnf(
                    shapes,
                    r,
                    N,
                    sym_mode="linear",
                    order_mode="center_out",
                    z2_pairs=18 if sym_z2 else 0,
                    at_most_one=True,
                    color_cover_shapes=cov_shapes,
                )
                st_f, mod_f, info_f = portfolio_solve(cls, budget_seconds=final_budget)
                if st_f == "SAT" and mod_f is not None:
                    cur_col = extract_coloring(mod_f, r, N)
                    assert verify_coloring_direct(shapes, r, cur_col) == 0
                    out["max_sat_N"] = N
                    cp = CERTS_DIR / f"{cert_prefix}_N{N}.json"
                    sha = save_frontier_cert(cp.name, name, shapes, r, cur_col, f"cdcl_final({info_f['solver']})")
                    out["steps"][str(N)] = {"status": "SAT", "method": f"cdcl_final({info_f['solver']})", "sha256": sha}
                    if best_file is not None and best_file.exists() and best_file != cp:
                        best_file.unlink()
                    best_file = cp
                    print(f"  {name} N={N}: SAT via final CDCL ({info_f['solver']}, {info_f['time']:.2f}s)", flush=True)
                    continue
                elif st_f == "UNSAT":
                    sec = "gluecard4" if info_f.get("solver") != "gluecard4" else "glucose42"
                    st2, _, info2 = solve_single(cls, sec, time_limit=120.0)
                    out["exact_value"] = N
                    out["steps"][str(N)] = {
                        "status": "UNSAT",
                        "solver": info_f.get("solver"),
                        "time": round(info_f["time"], 3),
                        "confirm_solver": sec,
                        "confirm_status": st2,
                        "confirm_time": round(info2["time"], 3),
                    }
                    print(f"  {name} N={N}: UNSAT ({info_f.get('solver')}, {info_f['time']:.2f}s) / confirm {sec}={st2}", flush=True)
                    break
            out["steps"][str(N)] = {"status": "UNKNOWN"}
            print(f"  {name} N={N}: UNKNOWN", flush=True)
            break

    if cleanup_glob and best_file is not None:
        for p in CERTS_DIR.glob(cleanup_glob):
            if p != best_file and p.exists():
                p.unlink()

    return out


def compute_exact_rado(r: int, k: int, n_start: int, n_max: int) -> dict:
    """Compute exact R_r(z + kx = (k+1)y) via shapes [(0, 1, k+1), (0, k, k+1)]."""
    name = f"R{r}(z+{k}x={k+1}y)"
    shapes = [(0, 1, k + 1), (0, k, k + 1)]
    print(f"\n--- Computing {name} from N={n_start} ---", flush=True)
    out: dict = {"name": name, "shapes": [list(s) for s in shapes], "steps": {}}
    best_col: list[int] | None = None
    best_N = 0

    for N in range(n_start, n_max + 1):
        cls, _, _ = encode_coloring_cnf(
            shapes, r, N, sym_mode="linear", order_mode="center_out", z2_pairs=18, at_most_one=True
        )
        st, model, info = portfolio_solve(cls, budget_seconds=60.0)
        if st == "SAT" and model is not None:
            col = extract_coloring(model, r, N)
            assert verify_coloring_direct(shapes, r, col) == 0
            best_col = col
            best_N = N
            out["steps"][str(N)] = {"status": "SAT", "solver": info["solver"], "time": round(info["time"], 3)}
            print(f"  {name} N={N}: SAT ({info['solver']}, {info['time']:.2f}s)", flush=True)
        elif st == "UNSAT":
            # Confirm UNSAT independently with cadical195 and glucose42!
            st_cad, _, i_cad = solve_single(cls, "cadical195", time_limit=60.0)
            st_glu, _, i_glu = solve_single(cls, "glucose42", time_limit=60.0)
            print(f"  {name} N={N}: UNSAT -> cadical195={st_cad} ({i_cad['time']:.2f}s), glucose42={st_glu} ({i_glu['time']:.2f}s)", flush=True)
            out["steps"][str(N)] = {
                "status": "UNSAT",
                "solver": info["solver"],
                "time": round(info["time"], 3),
                "cadical195": st_cad,
                "glucose42": st_glu,
            }
            if st_cad == "UNSAT" and st_glu == "UNSAT":
                out["exact_value"] = N
                if best_col is not None:
                    cp = CERTS_DIR / f"rado_R{r}_k{k}_N{best_N}.json"
                    sha = save_frontier_cert(cp.name, name, shapes, r, best_col, f"cdcl_exact({info['solver']})")
                    out["cert_file"] = cp.name
                    out["sha256"] = sha
            break
        else:
            out["steps"][str(N)] = {"status": "UNKNOWN", "time": round(info["time"], 3)}
            print(f"  {name} N={N}: UNKNOWN ({info['time']:.2f}s)", flush=True)
            break
    return out


def main() -> None:
    CERTS_DIR.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)

    print("=== 1. Calibrating homothet_tabu_search ===", flush=True)
    t0 = time.perf_counter()
    c_75 = None
    for s in range(1, 6):
        c_75 = homothet_tabu_search([(0, 2, 5)], 3, 75, max_seconds=4.0, seed=s)
        if c_75 is not None:
            break
    assert c_75 is not None, "Calibration G3({0,2,5}) N=75 failed"
    c_76 = homothet_tabu_search([(0, 2, 5)], 3, 76, max_seconds=6.0, warm_col=c_75, seed=76)
    if c_76 is None:
        cls76, _, _ = encode_coloring_cnf([(0, 2, 5)], 3, 76, sym_mode="linear", order_mode="center_out")
        st76, m76, _ = portfolio_solve(cls76, budget_seconds=30.0)
        assert st76 == "SAT" and m76 is not None
        c_76 = extract_coloring(m76, 3, 76)
        assert verify_coloring_direct([(0, 2, 5)], 3, c_76) == 0
    print(f"  G3({{0,2,5}}) N=75..76 SAT in {time.perf_counter()-t0:.2f}s", flush=True)

    t0 = time.perf_counter()
    c_58 = None
    for s in range(1, 6):
        c_58 = homothet_tabu_search([(0, 1, 3), (0, 2, 3)], 4, 58, max_seconds=4.0, seed=s)
        if c_58 is not None:
            break
    assert c_58 is not None, "Calibration R4(z+2x=3y) N=58 failed"
    print(f"  R4(z+2x=3y) N=58 SAT in {time.perf_counter()-t0:.2f}s", flush=True)

    res: dict = {"frontiers": {}, "rado_exact": {}}

    res["frontiers"]["G3({0,1,7})"] = climb_gallai_frontier(
        "G3({0,1,7})", [(0, 1, 7)], 3, 91, 120,
        warm_cert=CERTS_DIR / "frontier_G3_0_1_7_N90.json",
        m_cov=29, sym_z2=False, sls_seeds=3, sls_secs=8.0, cdcl_budget=45.0, final_budget=90.0,
        cert_prefix="frontier_G3_0_1_7", cleanup_glob="frontier_G3_0_1_7_N*.json",
    )
    res["frontiers"]["G3({0,2,7})"] = climb_gallai_frontier(
        "G3({0,2,7})", [(0, 2, 7)], 3, 91, 120,
        warm_cert=CERTS_DIR / "frontier_G3_0_2_7_N90.json",
        m_cov=29, sym_z2=False, sls_seeds=3, sls_secs=8.0, cdcl_budget=45.0, final_budget=90.0,
        cert_prefix="frontier_G3_0_2_7", cleanup_glob="frontier_G3_0_2_7_N*.json",
    )
    res["frontiers"]["G3({0,1,6})"] = climb_gallai_frontier(
        "G3({0,1,6})", [(0, 1, 6)], 3, 82, 95,
        warm_cert=None, m_cov=None, sym_z2=False, sls_seeds=5, sls_secs=10.0, cdcl_budget=0.0, final_budget=120.0,
        cert_prefix="frontier_G3_0_1_6", cleanup_glob="frontier_G3_0_1_6_N*.json",
    )
    res["frontiers"]["R4(z+2x=3y)"] = climb_gallai_frontier(
        "R4(z+2x=3y)", [(0, 1, 3), (0, 2, 3)], 4, 59, 75,
        warm_cert=None, warm_col_init=c_58, m_cov=29, sym_z2=True, sls_seeds=5, sls_secs=10.0, cdcl_budget=0.0, final_budget=0.0,
        cert_prefix="frontier_R4_z_2x_3y", cleanup_glob="frontier_R4_z_2x_3y_N*.json",
    )
    res["frontiers"]["G4({0,1,3})"] = climb_gallai_frontier(
        "G4({0,1,3})", [(0, 1, 3)], 4, 94, 110,
        warm_cert=None, m_cov=None, sym_z2=False, sls_seeds=5, sls_secs=10.0, cdcl_budget=0.0, final_budget=0.0,
        cert_prefix="frontier_G4_0_1_3", cleanup_glob="frontier_G4_0_1_3_N*.json",
    )

    # New Exact Rado numbers beyond ADDENDUM.md Sec 2 (k = 6, 7, 8)
    for r, k, n0, nmax in [
        (2, 6, 20, 45),
        (2, 7, 24, 50),
        (2, 8, 28, 60),
        (3, 6, 55, 90),
        (3, 7, 60, 100),
    ]:
        key = f"R{r}_k{k}"
        res["rado_exact"][key] = compute_exact_rado(r, k, n0, nmax)

    RESULTS_PATH.write_text(json.dumps(res, indent=2) + "\n")
    print(f"\nSaved Cycle 3 Gallai/Rado results to {RESULTS_PATH}")


if __name__ == "__main__":
    main()
