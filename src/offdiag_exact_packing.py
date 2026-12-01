#!/usr/bin/env python3
"""Cycle 1: Exact off-diagonal van der Waerden numbers via extremal k-AP-free
set-packing decomposition and r_k(N)-augmented dual-solver verification.

Campaigns:
  1A. w(2+t; 2^t, 3, 3): calibrate t=19 (52), prove t=20 (=54), push t=21..25
  1B. w(3+t; 2^t, 3, 3, 3): calibrate t=6 (52), push t=7, 8
  1C. w(2+t; 2^t, 4, 4): calibrate t=6 (67), push t=7, 8
"""
from __future__ import annotations

import hashlib
import json
import sys
import time
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from vdw_unsat_engine import make_vertex_order, portfolio_solve, solve_single

RESULTS_PATH = ROOT / "results" / "offdiag_exact_packing.json"
CERTS_DIR = ROOT / "certificates"
ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"

_RK_CACHE: dict[tuple[int, int], int] = {}
_ENUM_CACHE: dict[tuple[int, int, int], dict] = {}


def verify_subset_kap_free(mask: int, N: int, k: int) -> bool:
    """Bitmask check that subset mask <= 2^N - 1 contains no k-term AP."""
    if mask.bit_count() < k:
        return True
    max_d = (N - 1) // (k - 1)
    for d in range(1, max_d + 1):
        cur = mask
        for j in range(1, k):
            cur &= mask >> (j * d)
            if not cur:
                break
        if cur:
            return False
    return True


def verify_offdiag_coloring(ks: list[int], col: list[int]) -> int:
    """Count monochromatic progressions of target length ks[c] for color c."""
    N = len(col)
    r = len(ks)
    if any(not (0 <= c < r) for c in col):
        raise ValueError("color out of range")
    bad = 0
    for c, k in enumerate(ks):
        if k == 2:
            cnt = sum(1 for x in col if x == c)
            if cnt >= 2:
                bad += cnt * (cnt - 1) // 2
        else:
            mask = 0
            for i, ci in enumerate(col):
                if ci == c:
                    mask |= 1 << i
            if mask.bit_count() >= k:
                for d in range(1, (N - 1) // (k - 1) + 1):
                    cur = mask
                    for j in range(1, k):
                        cur &= mask >> (j * d)
                        if not cur:
                            break
                    bad += cur.bit_count()
    return bad


def save_offdiag_cert(filename: str, ks: list[int], col: list[int], meta: dict) -> str:
    text = "".join(ALPHABET[c] for c in col)
    sha = hashlib.sha256(text.encode()).hexdigest()
    path = CERTS_DIR / filename
    payload = {
        "kind": "off-diagonal-vdw-coloring",
        "ks": ks,
        "r": len(ks),
        "N": len(col),
        "coloring": text,
        "sha256_coloring": sha,
        "bad": 0,
        **meta,
    }
    path.write_text(json.dumps(payload, indent=2) + "\n")
    return sha


def _kap_free_clauses_1_based(N: int, k: int) -> list[list[int]]:
    return [
        [-(a + j * d) for j in range(k)]
        for d in range(1, (N - 1) // (k - 1) + 1)
        for a in range(1, N + 1 - (k - 1) * d)
    ]


def certify_rk(N: int, k: int) -> int:
    """Compute exact r_k(N) with SAT witness check + dual-solver/dual-encoding UNSAT at R+1."""
    if (N, k) in _RK_CACHE:
        return _RK_CACHE[(N, k)]

    base_cls = _kap_free_clauses_1_based(N, k)
    lits = list(range(1, N + 1))

    def is_sat(bound: int, solver_name: str, enc: EncType) -> tuple[bool, int | None]:
        if bound > N:
            return False, None
        cnf = CardEnc.atleast(lits=lits, bound=bound, top_id=N, encoding=enc)
        with Solver(name=solver_name, bootstrap_with=base_cls + cnf.clauses) as s:
            if s.solve():
                m = s.get_model()
                mask = sum(1 << (i - 1) for i in range(1, N + 1) if m[i - 1] > 0)
                return True, mask
            return False, None

    lo, hi = 1, N
    best_mask = 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        ok, mask = is_sat(mid, "cadical195", EncType.totalizer)
        if ok:
            lo = mid
            best_mask = mask
        else:
            hi = mid - 1

    assert best_mask.bit_count() >= lo and verify_subset_kap_free(best_mask, N, k)
    # Dual-solver & dual-encoding UNSAT verification at lo + 1
    if lo + 1 <= N:
        ok_a, _ = is_sat(lo + 1, "cadical195", EncType.totalizer)
        ok_b, _ = is_sat(lo + 1, "glucose42", EncType.seqcounter)
        assert (not ok_a) and (not ok_b), f"r_{k}({N}) verification failed at {lo+1}: {ok_a}, {ok_b}"

    _RK_CACHE[(N, k)] = lo
    return lo


def enumerate_exact_kap_free(
    N: int, k: int, size: int, *, time_budget: float = 45.0, max_sets: int = 20000
) -> dict:
    """Exhaustively enumerate size-element k-AP-free subsets of {0..N-1} via SAT."""
    key = (N, k, size)
    if key in _ENUM_CACHE:
        return _ENUM_CACHE[key]

    base_cls = _kap_free_clauses_1_based(N, k)
    lits = list(range(1, N + 1))

    def _run_enum(solver_name: str, enc: EncType, budget: float | None, cap: int | None) -> tuple[bool, list[int], float]:
        t0 = time.perf_counter()
        cnf = CardEnc.equals(lits=lits, bound=size, top_id=N, encoding=enc)
        masks: list[int] = []
        complete = False
        with Solver(name=solver_name, bootstrap_with=base_cls + cnf.clauses) as s:
            while True:
                if budget is not None and (time.perf_counter() - t0) > budget:
                    break
                if cap is not None and len(masks) >= cap:
                    break
                if not s.solve():
                    complete = True
                    break
                m = s.get_model()
                pts = [i for i in range(1, N + 1) if m[i - 1] > 0]
                mask = sum(1 << (i - 1) for i in pts)
                assert len(pts) == size and verify_subset_kap_free(mask, N, k)
                masks.append(mask)
                s.add_clause([-i for i in pts])
        return complete, masks, time.perf_counter() - t0

    complete, masks, dt = _run_enum("cadical195", EncType.totalizer, time_budget, max_sets)
    dual_verified = False
    if complete and len(masks) <= 5000:
        c2, masks_g, dt2 = _run_enum("glucose42", EncType.seqcounter, max(time_budget, 60.0), None)
        assert c2 and set(masks) == set(masks_g), (
            f"Dual enum mismatch for (N={N}, k={k}, size={size}): {len(masks)} vs {len(masks_g)}"
        )
        dual_verified = True
        dt += dt2

    res = {
        "N": N,
        "k": k,
        "size": size,
        "complete": complete,
        "count": len(masks),
        "masks": masks,
        "dual_verified": dual_verified,
        "time": round(dt, 3),
    }
    _ENUM_CACHE[key] = res
    return res


def check_residual_sat_dual(
    N: int, k: int, forbid_mask: int, min_size_b: int
) -> int | None:
    """Check whether {0..N-1} \\ forbid_mask contains a k-AP-free set of size >= min_size_b.

    Uses both cadical195 (totalizer) and glucose42 (seqcounter) if UNSAT.
    """
    rem = [i for i in range(N) if not ((forbid_mask >> i) & 1)]
    m = len(rem)
    if m < min_size_b:
        return None
    idx = {v: i + 1 for i, v in enumerate(rem)}
    rset = set(rem)
    cls = [
        [-idx[a + j * d] for j in range(k)]
        for i, a in enumerate(rem)
        for b in rem[i + 1 :]
        if (d := b - a) > 0 and (a + (k - 1) * d) in rset
    ]
    lits = list(range(1, m + 1))

    cnf_a = CardEnc.atleast(lits=lits, bound=min_size_b, top_id=m, encoding=EncType.totalizer)
    with Solver(name="cadical195", bootstrap_with=cls + cnf_a.clauses) as sa:
        if sa.solve():
            mod = sa.get_model()
            mb = sum(1 << rem[i] for i in range(m) if mod[i] > 0)
            assert mb.bit_count() >= min_size_b and verify_subset_kap_free(mb, N, k)
            return mb

    cnf_b = CardEnc.atleast(lits=lits, bound=min_size_b, top_id=m, encoding=EncType.seqcounter)
    with Solver(name="glucose42", bootstrap_with=cls + cnf_b.clauses) as sb:
        if sb.solve():
            mod = sb.get_model()
            mb = sum(1 << rem[i] for i in range(m) if mod[i] > 0)
            assert mb.bit_count() >= min_size_b and verify_subset_kap_free(mb, N, k)
            return mb

    return None


def coloring_from_disjoint_sets(N: int, sets: list[int]) -> list[int]:
    """Construct an explicit (len(sets) + t)-coloring from disjoint bitmasks on [0..N-1]."""
    col = [-1] * N
    for c, mask in enumerate(sets):
        for p in range(N):
            if (mask >> p) & 1:
                assert col[p] == -1
                col[p] = c
    nxt = len(sets)
    for p in range(N):
        if col[p] == -1:
            col[p] = nxt
            nxt += 1
    return col


def encode_joker_augmented(
    s: int,
    N: int,
    k: int,
    max_jokers: int,
    rk_n: int,
    *,
    known_w_sk: int | None = None,
) -> tuple[list[list[int]], int]:
    """s colors avoiding k-APs + <= max_jokers jokers, with r_k(N) & |A_0|>=...|A_{s-1}| + Z2 on J.

    Does NOT add first-occurrence color symmetry breaking (incompatible with size ordering).
    """
    stride = s + 1
    vc = lambda p, c: p * stride + c + 1
    vj = lambda p: p * stride + s + 1
    top = N * stride
    clauses: list[list[int]] = []

    for p in range(N):
        lp = [vc(p, c) for c in range(s)] + [vj(p)]
        clauses.append(lp)
        for i in range(len(lp)):
            for j in range(i + 1, len(lp)):
                clauses.append([-lp[i], -lp[j]])

    for d in range(1, (N - 1) // (k - 1) + 1):
        for a in range(N - (k - 1) * d):
            for c in range(s):
                clauses.append([-vc(a + j * d, c) for j in range(k)])

    # Zero-aux L=1 joker cover over W(s, k)-APs
    if known_w_sk and N >= known_w_sk:
        for d in range(1, (N - 1) // (known_w_sk - 1) + 1):
            for a in range(N - (known_w_sk - 1) * d):
                clauses.append([vj(a + j * d) for j in range(known_w_sk)])

    def add_atmost(lits: list[int], bound: int) -> None:
        nonlocal top
        if bound < 0:
            clauses.append([])
        elif bound < len(lits):
            cnf = CardEnc.atmost(lits=lits, bound=bound, top_id=top, encoding=EncType.totalizer)
            clauses.extend(cnf.clauses)
            top = max(top, cnf.nv)

    def add_atleast(lits: list[int], bound: int) -> None:
        nonlocal top
        if bound > len(lits):
            clauses.append([])
        elif bound > 0:
            cnf = CardEnc.atleast(lits=lits, bound=bound, top_id=top, encoding=EncType.totalizer)
            clauses.extend(cnf.clauses)
            top = max(top, cnf.nv)

    all_j = [vj(p) for p in range(N)]
    add_atmost(all_j, max_jokers)

    # Z_2 reflection symmetry breaking ONLY on J
    if N >= 4:
        if N % 2 == 0:
            add_atmost([vj(p) for p in range(0, N, 2)], max_jokers // 2)
        else:
            add_atmost([vj(p) for p in range(N // 2)], max_jokers // 2)

    # Size-ordered r_k(N) bounds: |A_0| >= |A_1| >= ... >= |A_{s-1}|, all <= rk_n
    target_cov = N - max_jokers
    for c in range(s):
        add_atmost([vc(p, c) for p in range(N)], rk_n)
    add_atleast([vc(p, 0) for p in range(N)], (target_cov + s - 1) // s)
    if s == 2:
        add_atleast([vc(p, 1) for p in range(N)], target_cov - rk_n)
    elif s == 3:
        add_atleast([vc(p, 1) for p in range(N)], (target_cov - rk_n + 1) // 2)

    return clauses, top


def decode_joker_model(model: list[int], s: int, N: int) -> list[int]:
    pos = {x for x in model if x > 0}
    stride = s + 1
    out = []
    nxt = s
    for p in range(N):
        base = p * stride + 1
        found = None
        for c in range(s):
            if (base + c) in pos:
                found = c
                break
        if found is None:
            assert (base + s) in pos
            found = nxt
            nxt += 1
        out.append(found)
    return out


def prove_s2_unsat_packing(
    N: int, k: int, target_cov: int, rk_n: int, *, time_budget: float = 45.0
) -> tuple[str, list[int] | None, dict]:
    """Attempt complete UNSAT proof (or SAT witness) for mu_2(N; k) >= target_cov."""
    t0 = time.perf_counter()
    pairs_checked = []
    min_m0 = (target_cov + 1) // 2
    if rk_n * 2 < target_cov:
        return "UNSAT", None, {"method": "pigeonhole_2*rk < target_cov", "rk": rk_n, "target_cov": target_cov, "time": 0.0}

    for m0 in range(rk_n, min_m0 - 1, -1):
        m1_min = max(0, target_cov - m0)
        if m1_min > m0:
            continue
        e0 = enumerate_exact_kap_free(N, k, m0, time_budget=time_budget, max_sets=20000)
        if not e0["complete"]:
            return "UNKNOWN", None, {
                "reason": f"incomplete enum for size {m0} ({e0['count']} sets)",
                "pairs_checked": pairs_checked,
                "time": round(time.perf_counter() - t0, 3),
            }
        # Special fast check if m0 == m1_min and count <= 5000 (or enumerate m1_min too)
        e1 = None
        if m0 == m1_min:
            e1 = e0
        elif e0["count"] > 600:
            e1 = enumerate_exact_kap_free(N, k, m1_min, time_budget=time_budget, max_sets=20000)
            if not e1["complete"]:
                e1 = None

        if e1 is not None:
            masks_a = e0["masks"]
            masks_b = e1["masks"]
            for i, ma in enumerate(masks_a):
                start_j = i + 1 if e1 is e0 else 0
                for mb in masks_b[start_j:]:
                    if (ma & mb) == 0:
                        col = coloring_from_disjoint_sets(N, [ma, mb])
                        return "SAT", col, {"method": "set_packing_pair", "m0": m0, "m1": m1_min, "time": round(time.perf_counter() - t0, 3)}
            pairs_checked.append({
                "m0": m0,
                "c0": e0["count"],
                "dual0": e0["dual_verified"],
                "m1_min": m1_min,
                "c1": e1["count"],
                "dual1": e1["dual_verified"],
                "mode": "all_pairs_disjoint",
            })
        else:
            # Check residual [0..N-1] \ A for size >= m1_min on both cadical195 & glucose42
            for ma in e0["masks"]:
                mb = check_residual_sat_dual(N, k, ma, m1_min)
                if mb is not None:
                    col = coloring_from_disjoint_sets(N, [ma, mb])
                    return "SAT", col, {"method": "residual_sat", "m0": m0, "m1_min": m1_min, "time": round(time.perf_counter() - t0, 3)}
            pairs_checked.append({
                "m0": m0,
                "c0": e0["count"],
                "dual0": e0["dual_verified"],
                "m1_min": m1_min,
                "mode": "dual_solver_residual_unsat",
            })

    return "UNSAT", None, {
        "method": "complete_set_packing_dual",
        "rk": rk_n,
        "target_cov": target_cov,
        "pairs": pairs_checked,
        "time": round(time.perf_counter() - t0, 3),
    }


def run_campaign_1a() -> dict:
    print("=== Campaign 1A: Exact w(2+t; 2^t, 3, 3) ===", flush=True)
    out = {"rk_values": {}, "thresholds": {}}

    # Calibration t=19 at N=52 (Karki 2024: w(21; 2^19, 3, 3) = 52)
    rk52 = certify_rk(52, 3)
    out["rk_values"]["52"] = rk52
    st_cal, col_cal, info_cal = prove_s2_unsat_packing(52, 3, 52 - 19, rk52)
    print(f"  Calib t=19, N=52 (r_3={rk52}): {st_cal} in {info_cal['time']:.2f}s", flush=True)
    assert st_cal == "UNSAT", f"Calibration w(21)=52 failed: {st_cal}"
    out["thresholds"]["t19_N52_calib"] = {"status": st_cal, **info_cal}

    cur_N = 53
    for t in range(20, 26):
        ks = [3, 3] + [2] * t
        print(f"\n  --- Attacking w({2+t}; 2^{t}, 3, 3) from N={cur_N} ---", flush=True)
        t_rec = {"sat_max_N": None, "steps": {}}
        best_sat_file: Path | None = None
        while cur_N <= 65:
            rk_n = certify_rk(cur_N, 3)
            out["rk_values"][str(cur_N)] = rk_n
            target_cov = cur_N - t

            # 1) Fast SAT attempt via r_k-augmented CNF
            cls, _ = encode_joker_augmented(2, cur_N, 3, t, rk_n, known_w_sk=9)
            st, model, info = portfolio_solve(cls, budget_seconds=25.0)
            if st == "SAT":
                col = decode_joker_model(model, 2, cur_N)
                assert verify_offdiag_coloring(ks, col) == 0
                cert_p = CERTS_DIR / f"offdiag_w{2+t}_2x{t}_3_3_N{cur_N}.json"
                sha = save_offdiag_cert(cert_p.name, ks, col, {"t": t, "s": 2, "method": "rk_augmented_sat"})
                if best_sat_file is not None and best_sat_file.exists() and best_sat_file != cert_p:
                    best_sat_file.unlink()
                best_sat_file = cert_p
                t_rec["sat_max_N"] = cur_N
                t_rec["steps"][str(cur_N)] = {"status": "SAT", "solver": info["solver"], "time": round(info["time"], 3), "sha256": sha}
                print(f"    t={t} N={cur_N}: SAT ({info['solver']}, {info['time']:.2f}s)", flush=True)
                cur_N += 1
                continue

            # 2) Exact set-packing decomposition (also can find SAT!)
            st_p, col_p, info_p = prove_s2_unsat_packing(
                cur_N, 3, target_cov, rk_n, time_budget=(20.0 if cur_N >= 63 else 45.0)
            )
            if st_p == "SAT":
                assert col_p is not None and verify_offdiag_coloring(ks, col_p) == 0
                cert_p = CERTS_DIR / f"offdiag_w{2+t}_2x{t}_3_3_N{cur_N}.json"
                sha = save_offdiag_cert(cert_p.name, ks, col_p, {"t": t, "s": 2, "method": info_p["method"]})
                if best_sat_file is not None and best_sat_file.exists() and best_sat_file != cert_p:
                    best_sat_file.unlink()
                best_sat_file = cert_p
                t_rec["sat_max_N"] = cur_N
                t_rec["steps"][str(cur_N)] = {"status": "SAT", **info_p, "sha256": sha}
                print(f"    t={t} N={cur_N}: SAT via {info_p['method']} ({info_p['time']:.2f}s)", flush=True)
                cur_N += 1
                continue
            elif st_p == "UNSAT":
                t_rec["exact_w"] = cur_N
                t_rec["steps"][str(cur_N)] = {"status": "UNSAT", **info_p}
                print(f"    t={t} N={cur_N} (r_3={rk_n}): EXACT UNSAT in {info_p['time']:.2f}s -> w({2+t}; 2^{t}, 3, 3) = {cur_N}!", flush=True)
                break
            else:
                t_rec["steps"][str(cur_N)] = {"status": "UNKNOWN", **info_p}
                print(f"    t={t} N={cur_N} (r_3={rk_n}): UNKNOWN ({info_p['reason']})", flush=True)
                out["thresholds"][f"t{t}"] = t_rec
                return out

        out["thresholds"][f"t{t}"] = t_rec
    return out


def encode_joker_lean(
    s: int,
    N: int,
    k: int,
    max_jokers: int,
    *,
    known_w_sk: int | None = None,
) -> tuple[list[list[int]], int]:
    """Lean s-color + joker encoding: single global joker totalizer, Z2 on J, center_out RGS on colors."""
    stride = s + 1
    vc = lambda p, c: p * stride + c + 1
    vj = lambda p: p * stride + s + 1
    top = N * stride
    clauses: list[list[int]] = []

    for p in range(N):
        lp = [vc(p, c) for c in range(s)] + [vj(p)]
        clauses.append(lp)
        for i in range(len(lp)):
            for j in range(i + 1, len(lp)):
                clauses.append([-lp[i], -lp[j]])

    for d in range(1, (N - 1) // (k - 1) + 1):
        for a in range(N - (k - 1) * d):
            for c in range(s):
                clauses.append([-vc(a + j * d, c) for j in range(k)])

    if known_w_sk and N >= known_w_sk:
        for d in range(1, (N - 1) // (known_w_sk - 1) + 1):
            for a in range(N - (known_w_sk - 1) * d):
                clauses.append([vj(a + j * d) for j in range(known_w_sk)])

    if max_jokers < N:
        cnf = CardEnc.atmost(lits=[vj(p) for p in range(N)], bound=max_jokers, top_id=top, encoding=EncType.totalizer)
        clauses.extend(cnf.clauses)
        top = max(top, cnf.nv)

    if N >= 4:
        sub_j = [vj(p) for p in range(0, N, 2)] if N % 2 == 0 else [vj(p) for p in range(N // 2)]
        if max_jokers // 2 < len(sub_j):
            cnf_z = CardEnc.atmost(lits=sub_j, bound=max_jokers // 2, top_id=top, encoding=EncType.totalizer)
            clauses.extend(cnf_z.clauses)
            top = max(top, cnf_z.nv)

        order = make_vertex_order(N, "center_out")
        p0 = order[0]
        for c in range(1, s):
            clauses.append([-vc(p0, c)])
        u_prev: dict[int, int] = {0: vc(p0, 0)}
        for t in range(1, N):
            pt = order[t]
            for c in range(1, s):
                if c - 1 in u_prev:
                    clauses.append([-vc(pt, c), u_prev[c - 1]])
                else:
                    clauses.append([-vc(pt, c)])
            if t < N - 1:
                u_cur: dict[int, int] = {}
                for c in range(s - 1):
                    if c in u_prev:
                        top += 1
                        uc = top
                        u_cur[c] = uc
                        clauses.append([-uc, u_prev[c], vc(pt, c)])
                        clauses.append([-u_prev[c], uc])
                        clauses.append([-vc(pt, c), uc])
                    elif c <= t:
                        u_cur[c] = vc(pt, c)
                u_prev = u_cur

    return clauses, top


def run_campaign_1b() -> dict:
    print("\n=== Campaign 1B: Lean SAT/UNSAT w(3+t; 2^t, 3, 3, 3) ===", flush=True)
    out = {}
    # Calibrate Ahmed (2013): w(9; 2^6, 3^3) = 52
    cls51, _ = encode_joker_lean(3, 51, 3, 6, known_w_sk=27)
    st51, m51, i51 = portfolio_solve(cls51, budget_seconds=60.0)
    assert st51 == "SAT", f"Calibration w(9;2^6,3^3) N=51 expected SAT, got {st51}"
    col51 = decode_joker_model(m51, 3, 51)
    assert verify_offdiag_coloring([3, 3, 3] + [2] * 6, col51) == 0

    cls52, _ = encode_joker_lean(3, 52, 3, 6, known_w_sk=27)
    st52, _, i52 = portfolio_solve(cls52, budget_seconds=45.0)
    print(f"  Calib t=6: N=51->{st51} ({i51.get('solver')}, {i51['time']:.2f}s), N=52->{st52} ({i52.get('solver')}, {i52['time']:.2f}s)", flush=True)
    assert st52 in ("UNSAT", "UNKNOWN"), f"Calibration N=52 unexpected SAT!"
    cal = {"N51": st51, "N51_time": round(i51["time"], 3), "N52": st52, "N52_solver": i52.get("solver"), "N52_time": round(i52["time"], 3)}
    if st52 == "UNSAT":
        sec = "gluecard4" if i52.get("solver") != "gluecard4" else "glucose42"
        st52_c, _, i52_c = solve_single(cls52, sec, time_limit=90.0)
        cal["confirm_solver"] = sec
        cal["confirm_status"] = st52_c
        cal["confirm_time"] = round(i52_c["time"], 3)
        assert st52_c == "UNSAT"
    out["calib_t6_N52"] = cal

    cur_N = 52
    for t in (7, 8):
        ks = [3, 3, 3] + [2] * t
        n_cap = 58 if t == 7 else 60
        print(f"\n  --- Attacking w({3+t}; 2^{t}, 3, 3, 3) from N={cur_N} ---", flush=True)
        out[f"t{t}"] = {}
        best_file: Path | None = None
        while cur_N <= n_cap:
            cls, _ = encode_joker_lean(3, cur_N, 3, t, known_w_sk=27)
            st, model, info = portfolio_solve(cls, budget_seconds=45.0)
            print(f"    t={t} N={cur_N}: {st} ({info.get('solver')}, {info['time']:.2f}s)", flush=True)
            if st == "SAT":
                col = decode_joker_model(model, 3, cur_N)
                assert verify_offdiag_coloring(ks, col) == 0
                cp = CERTS_DIR / f"offdiag_w{3+t}_2x{t}_3x3_N{cur_N}.json"
                sha = save_offdiag_cert(cp.name, ks, col, {"t": t, "s": 3, "method": "lean_joker_sat"})
                if best_file is not None and best_file.exists() and best_file != cp:
                    best_file.unlink()
                best_file = cp
                out[f"t{t}"][str(cur_N)] = {"status": "SAT", "solver": info["solver"], "time": round(info["time"], 3), "sha256": sha}
                cur_N += 1
            elif st == "UNSAT":
                second = "gluecard4" if info.get("solver") != "gluecard4" else "glucose42"
                st2, _, info2 = solve_single(cls, second, time_limit=90.0)
                print(f"    -> confirm {second}: {st2} ({info2['time']:.2f}s)", flush=True)
                assert st2 == "UNSAT", f"Second solver disagreed on 1B t={t} N={cur_N}: {st2}"
                out[f"t{t}"][str(cur_N)] = {"status": "UNSAT", "solver": info["solver"], "time": round(info["time"], 3), "confirm_solver": second, "confirm_status": st2, "confirm_time": round(info2["time"], 3)}
                break
            else:
                out[f"t{t}"][str(cur_N)] = {"status": "UNKNOWN", "time": round(info["time"], 3)}
                break
    return out


def run_campaign_1c() -> dict:
    print("\n=== Campaign 1C: Lean Off-Diagonal 4-APs w(2+t; 2^t, 4, 4) ===", flush=True)
    out = {}
    cls66, _ = encode_joker_lean(2, 66, 4, 6, known_w_sk=35)
    st66, m66, i66 = portfolio_solve(cls66, budget_seconds=45.0)
    assert st66 == "SAT", f"Calibration w(8;2^6,4,4) N=66 expected SAT, got {st66}"
    assert verify_offdiag_coloring([4, 4] + [2] * 6, decode_joker_model(m66, 2, 66)) == 0

    cls67, _ = encode_joker_lean(2, 67, 4, 6, known_w_sk=35)
    st67, _, i67 = portfolio_solve(cls67, budget_seconds=45.0)
    print(f"  Calib t=6: N=66->{st66} ({i66.get('solver')}, {i66['time']:.2f}s), N=67->{st67} ({i67.get('solver')}, {i67['time']:.2f}s)", flush=True)
    assert st67 in ("UNSAT", "UNKNOWN"), "Calibration N=67 unexpected SAT!"
    cal = {"N66": st66, "N66_time": round(i66["time"], 3), "N67": st67, "N67_solver": i67.get("solver"), "N67_time": round(i67["time"], 3)}
    if st67 == "UNSAT":
        sec = "gluecard4" if i67.get("solver") != "gluecard4" else "glucose42"
        st67_c, _, i67_c = solve_single(cls67, sec, time_limit=90.0)
        cal["confirm_solver"] = sec
        cal["confirm_status"] = st67_c
        assert st67_c == "UNSAT"
    out["calib_t6_N67"] = cal

    cur_N = 67
    for t in (7, 8):
        ks = [4, 4] + [2] * t
        n_cap = 75 if t == 7 else 78
        print(f"\n  --- Attacking w({2+t}; 2^{t}, 4, 4) from N={cur_N} ---", flush=True)
        out[f"t{t}"] = {}
        best_file: Path | None = None
        while cur_N <= n_cap:
            cls, _ = encode_joker_lean(2, cur_N, 4, t, known_w_sk=35)
            st, model, info = portfolio_solve(cls, budget_seconds=45.0)
            print(f"    t={t} N={cur_N}: {st} ({info.get('solver')}, {info['time']:.2f}s)", flush=True)
            if st == "SAT":
                col = decode_joker_model(model, 2, cur_N)
                assert verify_offdiag_coloring(ks, col) == 0
                cp = CERTS_DIR / f"offdiag_w{2+t}_2x{t}_4_4_N{cur_N}.json"
                sha = save_offdiag_cert(cp.name, ks, col, {"t": t, "s": 2, "k": 4, "method": "lean_joker_sat"})
                if best_file is not None and best_file.exists() and best_file != cp:
                    best_file.unlink()
                best_file = cp
                out[f"t{t}"][str(cur_N)] = {"status": "SAT", "solver": info["solver"], "time": round(info["time"], 3), "sha256": sha}
                cur_N += 1
            elif st == "UNSAT":
                second = "gluecard4" if info.get("solver") != "gluecard4" else "glucose42"
                st2, _, info2 = solve_single(cls, second, time_limit=90.0)
                print(f"    -> confirm {second}: {st2} ({info2['time']:.2f}s)", flush=True)
                assert st2 == "UNSAT"
                out[f"t{t}"][str(cur_N)] = {"status": "UNSAT", "solver": info["solver"], "time": round(info["time"], 3), "confirm_solver": second, "confirm_status": st2, "confirm_time": round(info2["time"], 3)}
                break
            else:
                out[f"t{t}"][str(cur_N)] = {"status": "UNKNOWN", "time": round(info["time"], 3)}
                break
    return out


def main() -> None:
    CERTS_DIR.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()
    c1a = run_campaign_1a()
    c1b = run_campaign_1b()
    c1c = run_campaign_1c()
    payload = {"campaign_1a": c1a, "campaign_1b": c1b, "campaign_1c": c1c, "total_time_s": round(time.perf_counter() - t0, 2)}
    RESULTS_PATH.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"\nSaved Cycle 1 exact packing results to {RESULTS_PATH} in {payload['total_time_s']}s")


if __name__ == "__main__":
    main()
