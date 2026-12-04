#!/usr/bin/env python3
"""
offdiag_w29_w31/verify_cert08_w32_w39_and_g3_025.py --
Independent certificate & parallel SAT verifier for CERT_08_vdw_and_gallai_exact_v2.json:
  - G_3({0, 2, 5}) = 77
  - r_3(71..73) = 21, r_3(74..81) = 22, r_3(82) = 23
  - w(32; 2^30, 3, 3) = 71
  - w(33; 2^31, 3, 3) = 73
  - w(39; 2^37, 3, 3) = 82
"""
from __future__ import annotations

import json
import os
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Iterable

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

CERT_PATH = Path(__file__).resolve().parent / "CERT_08_vdw_and_gallai_exact_v2.json"


def check_3ap_free(N: int, subset: Iterable[int]) -> list[int]:
    vals_raw = list(subset)
    vals = sorted(set(vals_raw))
    assert len(vals) == len(vals_raw), f"Duplicate elements in subset for N={N}"
    assert all(0 <= x < N for x in vals), f"Element out of range [0, {N - 1}]"
    s = set(vals)
    for i, a in enumerate(vals):
        for b in vals[i + 1 :]:
            if 2 * b - a in s:
                raise AssertionError(f"Forbidden 3-AP ({a}, {b}, {2 * b - a})")
    return vals


def _task_g3_025_unsat() -> str:
    N = 77

    def v3(x: int, col: int) -> int:
        return 3 * x + col + 1

    cl: list[list[int]] = []
    for x in range(N):
        cl.extend([
            [v3(x, 0), v3(x, 1), v3(x, 2)],
            [-v3(x, 0), -v3(x, 1)],
            [-v3(x, 0), -v3(x, 2)],
            [-v3(x, 1), -v3(x, 2)],
        ])
    for d in range(1, (N - 1) // 5 + 1):
        for u in range(N - 5 * d):
            for col in range(3):
                cl.append([-v3(u, col), -v3(u + 2 * d, col), -v3(u + 5 * d, col)])

    # Sound S_3 color-permutation RGS along center-outward ordering (NO spatial reflection)
    mid = N // 2
    order = [mid]
    for off in range(1, N):
        if mid - off >= 0:
            order.append(mid - off)
        if mid + off < N:
            order.append(mid + off)
    cl.extend([[v3(order[0], 0)], [-v3(order[0], 1)], [-v3(order[0], 2)], [-v3(order[1], 2)]])
    top = 3 * N
    prev_s1 = v3(order[1], 1)
    for k_i in range(2, len(order)):
        xk = order[k_i]
        cl.append([-v3(xk, 2), prev_s1])
        if k_i < len(order) - 1:
            top += 1
            cur_s1 = top
            cl.extend([[-prev_s1, cur_s1], [-v3(xk, 1), cur_s1]])
            prev_s1 = cur_s1

    with Solver(name="cadical195", bootstrap_with=cl) as sv:
        assert not sv.solve(), "G_3({0,2,5}) at N=77 unexpectedly SAT!"
    return "G_3({0,2,5}) <= 77 UNSAT (cadical195)"


def _task_r3_upper(N: int, k_ub: int) -> str:
    h = (N + 1) // 2
    k_try = k_ub + 1
    hlb_plus = (k_try + 1) // 2
    assert 2 * h >= N and 2 * (hlb_plus - 1) < k_try
    cl_base = [
        [-a, -(a + d), -(a + 2 * d)]
        for a in range(1, N + 1)
        for d in range(1, (N - a) // 2 + 1)
    ]
    c_tot = CardEnc.atleast(lits=list(range(1, N + 1)), bound=k_try, top_id=N, encoding=EncType.totalizer)
    c_h = CardEnc.atleast(lits=list(range(1, h + 1)), bound=hlb_plus, top_id=c_tot.nv, encoding=EncType.totalizer)
    with Solver(name="cadical195", bootstrap_with=cl_base + c_tot.clauses + c_h.clauses) as sv:
        assert not sv.solve(), f"r_3({N}) >= {k_try} unexpectedly SAT!"
    return f"r_3({N}) <= {k_ub} UNSAT (cadical195)"


def _task_exhaust_canonical(ckey: str, N_ex: int, r3_N: int, h: int, hlb: int, s_list: list[list[int]]) -> str:
    cl_base = [
        [-a, -(a + d), -(a + 2 * d)]
        for a in range(1, N_ex + 1)
        for d in range(1, (N_ex - a) // 2 + 1)
    ]
    eq_k = CardEnc.equals(lits=list(range(1, N_ex + 1)), bound=r3_N, top_id=N_ex, encoding=EncType.seqcounter)
    ch_k = CardEnc.atleast(lits=list(range(1, h + 1)), bound=hlb, top_id=eq_k.nv, encoding=EncType.totalizer)
    blocks = [[-(x + 1) for x in A_m] for A_m in s_list]
    with Solver(name="cadical195", bootstrap_with=cl_base + eq_k.clauses + ch_k.clauses + blocks) as sv:
        assert not sv.solve(), f"{ckey}: canonical list is NOT exhaustive!"
    return f"{ckey}: exhaustive S_{r3_N}({N_ex}) list ({len(s_list)} sets) UNSAT-verified"


def _task_residuals_batch(ckey: str, N_ex: int, max_res: int, subset_batch: list[list[int]]) -> str:
    for A_m in subset_batch:
        aset = set(A_m)
        rem = [i + 1 for i in range(N_ex) if i not in aset]
        rset = set(rem)
        cl_r = [
            [-a, -(a + d), -(a + 2 * d)]
            for a in rem
            for d in range(1, (N_ex - a) // 2 + 1)
            if (a + d) in rset and (a + 2 * d) in rset
        ]
        ca_r = CardEnc.atleast(lits=rem, bound=max_res + 1, top_id=N_ex, encoding=EncType.seqcounter)
        with Solver(name="glucose42", bootstrap_with=cl_r + ca_r.clauses) as svr:
            assert not svr.solve(), f"{ckey}: residual >= {max_res + 1} SAT!"
    return f"{ckey}: {len(subset_batch)} residual complement checks UNSAT (<= {max_res})"


def main() -> int:
    t0 = time.perf_counter()
    c = json.loads(CERT_PATH.read_text(encoding="utf-8"))

    # 1. Pure-Python witness check for G_3({0, 2, 5}) = 77
    g025 = c["gallai_3color_G3_025_exact_77"]
    assert int(g025["exact_value"]) == 77
    w76 = [int(ch) for ch in g025["N76_sharp_witness_coloring"]]
    assert len(w76) == 76 and all(x in (0, 1, 2) for x in w76)
    for d in range(1, 75 // 5 + 1):
        for u in range(76 - 5 * d):
            assert not (w76[u] == w76[u + 2 * d] == w76[u + 5 * d]), f"Mono {{0,2,5}} at u={u}, d={d}"
    print("[OK] G_3({0,2,5}) N=76 sharp 3-coloring witness verified (pure Python)")

    # 2. Szemeredi plateau lower witnesses
    plat = c["szemeredi_r3_frontier_plateaus"]
    w71 = check_3ap_free(71, plat["r3_71_73_eq_21"]["N71_witness_21"])
    w74 = check_3ap_free(74, plat["r3_74_81_eq_22"]["N74_witness_22"])
    w82 = check_3ap_free(82, plat["r3_82_eq_23"]["N82_witness_23"])
    assert len(w71) == 21 and len(w74) == 22 and len(w82) == 23
    print("[OK] Szemeredi witnesses r_3(71)>=21, r_3(74)>=22, r_3(82)>=23 verified")

    # 3. Structural and combinatorial checks for w(32)=71, w(33)=73, w(39)=82
    cases = [
        ("w32_2x30_3_3_exact_71", 71, 30, "N70_witness_A0_20", "N70_witness_A1_20", 20, 20, 21, "S21_71_sym_exhaustive_sets", 2),
        ("w33_2x31_3_3_exact_73", 73, 31, "N72_witness_A0_21", "N72_witness_A1_20", 21, 20, 21, "S21_73_sym_exhaustive_sets", 41),
        ("w39_2x37_3_3_exact_82", 82, 37, "N81_witness_A0_22", "N81_witness_A1_22", 22, 22, 23, "S23_82_sym_exhaustive_sets", 5),
    ]
    sat_futures = []
    workers = max(1, min(4, os.cpu_count() or 2))
    with ProcessPoolExecutor(max_workers=workers) as pool:
        sat_futures.append(pool.submit(_task_g3_025_unsat))
        sat_futures.append(pool.submit(_task_r3_upper, 81, 22))

        for ckey, N_ex, t_s, k_a0, k_a1, sz0, sz1, r3_N, skey, exp_cnt in cases:
            rec = c[ckey]
            assert rec["exact_value"] == N_ex and rec["t_singletons"] == t_s
            a0 = check_3ap_free(N_ex - 1, rec[k_a0])
            a1 = check_3ap_free(N_ex - 1, rec[k_a1])
            assert len(a0) == sz0 and len(a1) == sz1
            assert not (set(a0) & set(a1)), f"{ckey}: lower witnesses overlap"
            assert len(a0) + len(a1) >= (N_ex - 1) - t_s

            h = int(rec["midpoint_h"])
            hlb = int(rec["midpoint_half_lb"])
            assert 2 * h >= N_ex and 2 * (hlb - 1) < r3_N

            s_list = rec[skey]
            assert len(s_list) == exp_cnt
            seen: set[frozenset[int]] = set()
            for s_mem in s_list:
                s_chk = check_3ap_free(N_ex, s_mem)
                assert len(s_chk) == r3_N
                assert sum(1 for x in s_chk if x < h) >= hlb
                seen.add(frozenset(s_chk))
            assert len(seen) == exp_cnt

            max_res = int(rec["max_residual_in_complement"])
            m2_ub = max(2 * (r3_N - 1), r3_N + max_res)
            assert m2_ub < N_ex - t_s, f"{ckey}: M2_ub={m2_ub} >= {N_ex - t_s}"

            sat_futures.append(pool.submit(_task_r3_upper, N_ex, r3_N))
            sat_futures.append(pool.submit(_task_exhaust_canonical, ckey, N_ex, r3_N, h, hlb, s_list))
            batch_sz = 10
            for i in range(0, len(s_list), batch_sz):
                sat_futures.append(pool.submit(_task_residuals_batch, ckey, N_ex, max_res, s_list[i : i + batch_sz]))

        for fut in as_completed(sat_futures):
            msg = fut.result()
            print(f"[OK] {msg}", flush=True)

    print(f"ALL CERT_08 EXACT CHECKS PASSED 100% ({time.perf_counter() - t0:.2f}s)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
