#!/usr/bin/env python3
"""Core SAT/UNSAT engine for van der Waerden, Gallai homothety, and Rado numbers.

Features:
- One-hot CNF encoding with optional at-most-one clauses.
- Vertex ordering: left_to_right, center_out, dyadic_center.
- Linear O(r N) Prefix-OR RGS color-permutation symmetry breaking.
- Decoupled S_r-invariant Z_2 reflection symmetry breaking via equality indicators s_{u,v}.
- Shared Prefix-Sum Binary-Diffusion Ladders for sub-progression upper & lower bounds.
- 16-core PySAT portfolio runner (explicitly excluding crashing backends on Windows).
"""
from __future__ import annotations

import hashlib
import multiprocessing as mp
import random
import time
from typing import Iterable, Sequence

from pysat.solvers import Solver

# Confirmed stable complete CDCL/cardinality solvers on this Windows environment.
# NOTE: kissat404 and cadical300 crash with exit code 1 on this host; never use them.
SAFE_PORTFOLIO_SOLVERS = (
    "cadical195",
    "gluecard4",
    "glucose42",
    "cadical153",
    "maplechrono",
    "mergesat3",
    "lingeling",
    "cms",
)


def homothets(shapes: Sequence[tuple[int, ...]], N: int) -> list[tuple[int, ...]]:
    """All homothets {b + k*a : a in S} inside [0, N-1], k >= 1, b >= 0."""
    out: set[tuple[int, ...]] = set()
    for s in shapes:
        s_norm = tuple(a - min(s) for a in s)
        amax = max(s_norm)
        if amax == 0:
            continue
        for k in range(1, (N - 1) // amax + 1):
            for b in range(N - k * amax):
                out.add(tuple(b + k * a for a in s_norm))
    return sorted(out)


def is_reflection_symmetric(shapes: Sequence[tuple[int, ...]]) -> bool:
    """Return True iff the pattern family is closed under integer reflection."""
    normed = {tuple(sorted(a - min(s) for a in s)) for s in shapes}
    reflected = {tuple(sorted(max(s) - a for a in s)) for s in normed}
    return normed == reflected


def make_vertex_order(N: int, mode: str) -> list[int]:
    """Return a permutation of [0, ..., N-1] for symmetry breaking."""
    if mode == "left_to_right":
        return list(range(N))
    mid = N // 2
    center_out = [mid]
    for d in range(1, N):
        if mid - d >= 0:
            center_out.append(mid - d)
        if mid + d < N:
            center_out.append(mid + d)
    if mode == "center_out":
        return center_out
    if mode == "dyadic_center":
        evens = [p for p in center_out if p % 2 == 0]
        odds = [p for p in center_out if p % 2 == 1]
        return evens + odds
    raise ValueError(f"unknown order mode: {mode}")


def add_prefix_ladder(
    clauses: list[list[int]],
    top_id: int,
    lits: Sequence[int],
    ub_global: int | None,
    window_lbs: dict[int, int] | None = None,
    window_ubs: dict[int, int] | None = None,
) -> int:
    """Encode prefix sums P[i][k] <-> sum(lits[0..i]) >= k and emit window bounds.

    Every sub-interval [a, b] of length M = b - a + 1 gets O(K) binary clauses
    for sum >= L (window_lbs[M]) and sum <= U (window_ubs[M]).
    """
    m = len(lits)
    if m == 0:
        return top_id
    window_lbs = window_lbs or {}
    window_ubs = window_ubs or {}
    has_active_cuts = any(M <= m and L > 0 for M, L in window_lbs.items()) or any(
        M <= m and U < M for M, U in window_ubs.items()
    )
    if ub_global is None and not has_active_cuts:
        return top_id

    K = min(m, ub_global + 1) if ub_global is not None else m
    if K <= 0:
        # Global upper bound is 0 -> all lits must be false
        for lit in lits:
            clauses.append([-lit])
        return top_id

    P = [[0] * (K + 1) for _ in range(m)]
    for i in range(m):
        for k in range(1, min(i + 1, K) + 1):
            top_id += 1
            P[i][k] = top_id

    # i = 0
    clauses.append([-P[0][1], lits[0]])
    clauses.append([-lits[0], P[0][1]])

    for i in range(1, m):
        x = lits[i]
        max_k_prev = min(i, K)
        max_k_cur = min(i + 1, K)
        # k = 1: P[i][1] <-> P[i-1][1] OR x
        clauses.append([-P[i][1], P[i - 1][1], x])
        clauses.append([-P[i - 1][1], P[i][1]])
        clauses.append([-x, P[i][1]])
        for k in range(2, max_k_cur + 1):
            cur = P[i][k]
            # Monotonicity P[i][k] -> P[i][k-1]
            clauses.append([-cur, P[i][k - 1]])
            prev = P[i - 1][k] if k <= max_k_prev else 0
            prev_low = P[i - 1][k - 1]
            if prev:
                clauses.append([-cur, prev, x])
                clauses.append([-cur, prev, prev_low])
                clauses.append([-prev, cur])
                clauses.append([-x, -prev_low, cur])
            else:
                # k == i + 1: cur <-> x AND prev_low
                clauses.append([-cur, x])
                clauses.append([-cur, prev_low])
                clauses.append([-x, -prev_low, cur])

    if ub_global is not None and ub_global < m:
        clauses.append([-P[m - 1][ub_global + 1]])

    # Window lower bounds: sum(lits[a..b]) >= L
    for M, L in window_lbs.items():
        if L <= 0 or M > m:
            continue
        if L > K:
            clauses.append([])  # immediate UNSAT
            continue
        for a in range(m - M + 1):
            b = a + M - 1
            clauses.append([P[b][L]])
            if a > 0:
                max_k_a = min(a, K)
                for k in range(1, max_k_a + 1):
                    if k + L <= K and (ub_global is None or k + L <= ub_global):
                        clauses.append([-P[a - 1][k], P[b][k + L]])
                    elif ub_global is not None and k + L > ub_global:
                        clauses.append([-P[a - 1][k]])

    # Window upper bounds: sum(lits[a..b]) <= U
    for M, U in window_ubs.items():
        if U >= M or M > m:
            continue
        if U < 0:
            clauses.append([])
            continue
        for a in range(m - M + 1):
            b = a + M - 1
            if a == 0:
                if U + 1 <= min(b + 1, K):
                    clauses.append([-P[b][U + 1]])
            else:
                max_kp = min(a + 1, min(b + 1, K) - U)
                for kp in range(1, max_kp + 1):
                    if kp <= a:
                        clauses.append([-P[b][kp + U], P[a - 1][kp]])
                    else:
                        clauses.append([-P[b][a + U + 1]])

    return top_id


def encode_coloring_cnf(
    shapes: Sequence[tuple[int, ...]],
    r: int,
    N: int,
    *,
    sym_mode: str = "linear",
    order_mode: str = "center_out",
    z2_pairs: int = 0,
    at_most_one: bool = True,
    window_color_lb: dict[int, int] | None = None,
    window_color_ub: dict[int, int] | None = None,
    color_cover_shapes: Sequence[tuple[int, ...]] | None = None,
    ladder_strides: Sequence[int] = (1, 2),
) -> tuple[list[list[int]], int, list[tuple[int, ...]]]:
    """Build CNF for r-coloring [0, N-1] avoiding all homothets of shapes.

    Returns (clauses, num_vars, homothets_list).
    Primary color variables are v(pos, c) = pos * r + c + 1 in 1..N*r.
    """
    hyps = homothets(shapes, N)
    var = lambda pos, c: pos * r + c + 1
    top = N * r
    clauses: list[list[int]] = []

    for pos in range(N):
        clauses.append([var(pos, c) for c in range(r)])
        if at_most_one:
            for c1 in range(r):
                for c2 in range(c1 + 1, r):
                    clauses.append([-var(pos, c1), -var(pos, c2)])

    for H in hyps:
        for c in range(r):
            clauses.append([-var(pos, c) for pos in H])

    # S_r color-permutation symmetry breaking
    if r > 1 and sym_mode != "none":
        order = make_vertex_order(N, order_mode)
        if sym_mode == "quadratic_l2r":
            for i in range(r):
                for j in range(i + 1, r):
                    for idx in range(N):
                        p = order[idx]
                        clauses.append([-var(p, j)] + [var(order[h], i) for h in range(idx)])
        elif sym_mode == "linear":
            # Fix order[0] to color 0
            p0 = order[0]
            clauses.append([var(p0, 0)])
            for c in range(1, r):
                clauses.append([-var(p0, c)])

            # u[t][c] <-> color c appeared in order[0..t] for c in 1..r-2, t in 1..N-2
            u_prev: dict[int, int] = {}
            for t in range(1, N):
                pt = order[t]
                # c = 1 is always allowed (color 0 appeared at t=0).
                # For c >= 2, require color c-1 in u_prev.
                for c in range(2, r):
                    if c - 1 in u_prev:
                        clauses.append([-var(pt, c), u_prev[c - 1]])
                    else:
                        clauses.append([-var(pt, c)])
                if t < N - 1:
                    u_cur: dict[int, int] = {}
                    for c in range(1, r - 1):
                        if c == 1 and t == 1:
                            # u[1][1] <-> var(p1, 1) directly, no aux variable needed
                            u_cur[1] = var(pt, 1)
                        elif c in u_prev:
                            top += 1
                            uc = top
                            u_cur[c] = uc
                            prev_lit = u_prev[c]
                            x_lit = var(pt, c)
                            clauses.append([-uc, prev_lit, x_lit])
                            clauses.append([-prev_lit, uc])
                            clauses.append([-x_lit, uc])
                        elif c <= t:
                            # First time color c is reachable at step t
                            u_cur[c] = var(pt, c)
                    u_prev = u_cur
        else:
            raise ValueError(f"unknown sym_mode: {sym_mode}")

    # Decoupled S_r-invariant Z_2 reflection breaking
    if z2_pairs > 0 and is_reflection_symmetric(shapes) and N >= 4:
        if not at_most_one:
            raise ValueError("z2_pairs requires at_most_one=True")
        mid = N // 2
        pair_list: list[tuple[tuple[int, int], tuple[int, int]]] = []
        seen_canon: set[tuple[int, int]] = set()

        def try_add_pair(u: int, v: int) -> None:
            if len(pair_list) >= z2_pairs:
                return
            if not (0 <= u < N and 0 <= v < N and u != v):
                return
            a, b = (u, v) if u < v else (v, u)
            ru, rv = N - 1 - u, N - 1 - v
            ra, rb = (ru, rv) if ru < rv else (rv, ru)
            if (a, b) == (ra, rb):
                return
            if (a, b) in seen_canon or (ra, rb) in seen_canon:
                return
            seen_canon.add((a, b))
            seen_canon.add((ra, rb))
            pair_list.append(((u, v), (ru, rv)))

        if N % 2 == 1:
            for d in range(1, mid + 1):
                try_add_pair(mid, mid - d)
            for off in range(1, min(mid, 6)):
                for d in range(1, mid - off + 1):
                    try_add_pair(mid - off, mid - off - d)
        else:
            for d in range(1, mid):
                try_add_pair(mid - 1, mid - 1 - d)
            for d in range(0, mid - 1):
                try_add_pair(mid - 1, mid + 1 + d)
            for off in range(1, min(mid - 1, 5)):
                for d in range(1, mid - off):
                    try_add_pair(mid - 1 - off, mid - 1 - off - d)

        if pair_list:
            eq_var: dict[tuple[int, int], int] = {}

            def get_s(u: int, v: int) -> int:
                nonlocal top
                key = (u, v) if u < v else (v, u)
                if key not in eq_var:
                    top += 1
                    sv = top
                    eq_var[key] = sv
                    for c in range(r):
                        clauses.append([-var(u, c), -var(v, c), sv])
                        clauses.append([-sv, -var(u, c), var(v, c)])
                return eq_var[key]

            a_vars = [get_s(u, v) for (u, v), _ in pair_list]
            b_vars = [get_s(ru, rv) for _, (ru, rv) in pair_list]
            # Lex-leader: a_vars <=_lex b_vars
            clauses.append([-a_vars[0], b_vars[0]])
            e_prev = None
            for t in range(len(pair_list) - 1):
                top += 1
                e_next = top
                at, bt = a_vars[t], b_vars[t]
                if e_prev is None:
                    clauses.append([-at, -bt, e_next])
                    clauses.append([at, bt, e_next])
                else:
                    clauses.append([-e_prev, -at, -bt, e_next])
                    clauses.append([-e_prev, at, bt, e_next])
                clauses.append([-e_next, -a_vars[t + 1], b_vars[t + 1]])
                e_prev = e_next

    # Sub-progression forcing / packing cuts via Shared Prefix-Sum Ladders
    if window_color_lb or window_color_ub:
        if not at_most_one:
            raise ValueError("window cardinality cuts require at_most_one=True")
        lbs = window_color_lb or {}
        ubs = window_color_ub or {}
        for d in ladder_strides:
            for rem in range(d):
                chain = list(range(rem, N, d))
                if len(chain) < 3:
                    continue
                for c in range(r):
                    lits = [var(pos, c) for pos in chain]
                    top = add_prefix_ladder(clauses, top, lits, None, lbs, ubs)

    # Sparse/lower-color positive color-cover clauses (e.g. from W(r-1, k) or sparse cores)
    if color_cover_shapes:
        cover_hyps = homothets(color_cover_shapes, N)
        for H in cover_hyps:
            for c in range(r):
                clauses.append([var(pos, c) for pos in H])

    return clauses, top, hyps


def verify_coloring_direct(
    shapes: Sequence[tuple[int, ...]], r: int, coloring: Sequence[int]
) -> int:
    """Pure stdlib check returning count of monochromatic homothets (must be 0)."""
    N = len(coloring)
    if any(not (0 <= c < r) for c in coloring):
        raise ValueError("color out of range")
    hyps = homothets(shapes, N)
    bad = 0
    for H in hyps:
        c0 = coloring[H[0]]
        if all(coloring[pos] == c0 for pos in H[1:]):
            bad += 1
    return bad


def solve_single(
    clauses: list[list[int]],
    solver_name: str = "cadical195",
    *,
    time_limit: float | None = None,
    confl_limit: int | None = None,
) -> tuple[str, list[int] | None, dict]:
    """Run a single PySAT solver with hard subprocess wall-clock timeout or conflict budget."""
    if time_limit is not None and confl_limit is None:
        return portfolio_solve(
            clauses,
            budget_seconds=time_limit,
            workers=[(solver_name, None)],
        )

    t0 = time.perf_counter()
    with Solver(name=solver_name, bootstrap_with=clauses) as s:
        if confl_limit is not None:
            s.conf_budget(confl_limit)
            res = s.solve_limited()
        else:
            res = s.solve()
        dt = time.perf_counter() - t0
        stats = {}
        try:
            stats = s.accum_stats()
        except Exception:
            pass
        if res is True:
            return "SAT", list(s.get_model()), {"time": dt, "stats": stats, "solver": solver_name}
        if res is False:
            return "UNSAT", None, {"time": dt, "stats": stats, "solver": solver_name}
        return "UNKNOWN", None, {"time": dt, "stats": stats, "solver": solver_name}


def _cms511_worker(
    clauses: list[list[int]],
    time_limit: float | None,
    confl_limit: int | None,
    threads: int,
    seed: int | None,
    q: mp.Queue,
) -> None:
    import pycryptosat

    t0 = time.perf_counter()
    work_clauses = clauses
    if seed is not None:
        rng = random.Random(seed)
        work_clauses = [list(c) for c in clauses]
        rng.shuffle(work_clauses)
    try:
        kwargs: dict = {"threads": threads, "verbose": 0}
        if time_limit is not None:
            kwargs["time_limit"] = float(time_limit)
        if confl_limit is not None:
            kwargs["confl_limit"] = int(confl_limit)
        s = pycryptosat.Solver(**kwargs)
        for c in work_clauses:
            s.add_clause(c)
        sat, solution = s.solve()
        dt = time.perf_counter() - t0
        if sat is True and solution is not None:
            model = [v if solution[v] else -v for v in range(1, len(solution))]
            q.put(("SAT", model, dt))
        elif sat is False:
            q.put(("UNSAT", None, dt))
        else:
            q.put(("UNKNOWN", None, dt))
    except Exception as exc:
        q.put(("ERROR", str(exc), time.perf_counter() - t0))


def solve_cms511(
    clauses: list[list[int]],
    *,
    time_limit: float | None = None,
    confl_limit: int | None = None,
    threads: int = 1,
    seed: int | None = None,
) -> tuple[str, list[int] | None, dict]:
    """Run CryptoMiniSat 5.11 (pycryptosat) in a spawned process with hard timeout."""
    if any(len(c) == 0 for c in clauses):
        return "UNSAT", None, {"time": 0.0, "solver": f"cms511(t={threads})", "stats": {}}

    ctx = mp.get_context("spawn")
    q: mp.Queue = ctx.Queue()
    p = ctx.Process(
        target=_cms511_worker,
        args=(clauses, time_limit, confl_limit, threads, seed, q),
    )
    p.daemon = True
    t0 = time.perf_counter()
    p.start()
    status = "UNKNOWN"
    payload = None
    try:
        rem = time_limit if time_limit is not None else 86400.0
        while True:
            left = (t0 + rem) - time.perf_counter()
            if left <= 0:
                break
            try:
                st, pay, dt = q.get(timeout=min(left, 0.25))
                if st in ("SAT", "UNSAT", "UNKNOWN"):
                    status = st
                    payload = pay
                    return status, payload, {"time": dt, "wall_time": time.perf_counter() - t0, "solver": f"cms511(t={threads})", "stats": {}}
                if st == "ERROR":
                    raise RuntimeError(f"cms511 worker error: {pay}")
            except Exception as exc:
                if isinstance(exc, RuntimeError) and str(exc).startswith("cms511 worker error"):
                    raise
                if not p.is_alive():
                    break
                continue
    finally:
        if p.is_alive():
            p.terminate()
        p.join(timeout=1.0)
    return "UNKNOWN", None, {"time": time.perf_counter() - t0, "solver": f"cms511(t={threads})", "stats": {}}


def _portfolio_worker(
    worker_id: int,
    solver_name: str,
    clauses: list[list[int]],
    shuffle_seed: int | None,
    q: mp.Queue,
) -> None:
    t0 = time.perf_counter()
    work_clauses = clauses
    if shuffle_seed is not None:
        rng = random.Random(shuffle_seed)
        work_clauses = [list(c) for c in clauses]
        rng.shuffle(work_clauses)
    try:
        with Solver(name=solver_name, bootstrap_with=work_clauses) as s:
            res = s.solve()
            dt = time.perf_counter() - t0
            stats = {}
            try:
                stats = s.accum_stats()
            except Exception:
                pass
            if res is True:
                q.put((worker_id, solver_name, "SAT", list(s.get_model()), dt, stats))
            elif res is False:
                q.put((worker_id, solver_name, "UNSAT", None, dt, stats))
    except Exception as exc:
        q.put((worker_id, solver_name, "ERROR", str(exc), time.perf_counter() - t0, {}))


def portfolio_solve(
    clauses: list[list[int]],
    *,
    budget_seconds: float = 60.0,
    workers: Sequence[tuple[str, int | None]] | None = None,
) -> tuple[str, list[int] | None, dict]:
    """Race multiple PySAT solvers across CPU cores; first definitive SAT/UNSAT wins."""
    if workers is None:
        workers = [
            ("cadical195", None),
            ("gluecard4", None),
            ("glucose42", None),
            ("cadical153", None),
            ("maplechrono", None),
            ("mergesat3", None),
            ("lingeling", None),
            ("cadical195", 101),
            ("cadical195", 202),
            ("cadical195", 303),
            ("gluecard4", 404),
            ("glucose42", 505),
            ("glucose42", 606),
            ("glucose42", 707),
            ("cms", None),
            ("cms", 808),
        ]

    ctx = mp.get_context("spawn")
    q: mp.Queue = ctx.Queue()
    procs: list[mp.Process] = []
    t0 = time.perf_counter()
    for wid, (sname, seed) in enumerate(workers):
        p = ctx.Process(target=_portfolio_worker, args=(wid, sname, clauses, seed, q))
        p.daemon = True
        p.start()
        procs.append(p)

    outcome = ("UNKNOWN", None, {"time": budget_seconds, "solver": "none", "stats": {}})
    deadline = t0 + budget_seconds
    finished = 0
    try:
        while finished < len(procs):
            rem = deadline - time.perf_counter()
            if rem <= 0:
                break
            try:
                wid, sname, status, payload, dt, stats = q.get(timeout=min(rem, 0.25))
            except Exception:
                if not any(p.is_alive() for p in procs):
                    break
                continue
            finished += 1
            if status in ("SAT", "UNSAT"):
                outcome = (
                    status,
                    payload,
                    {
                        "time": time.perf_counter() - t0,
                        "worker_time": dt,
                        "solver": sname,
                        "worker_id": wid,
                        "stats": stats,
                    },
                )
                break
    finally:
        for p in procs:
            if p.is_alive():
                p.terminate()
        for p in procs:
            p.join(timeout=1.0)
    return outcome


def extract_coloring(model: Iterable[int], r: int, N: int) -> list[int]:
    """Decode one-hot model into list of colors in 0..r-1."""
    pos_set = set(x for x in model if x > 0)
    cols = []
    for pos in range(N):
        chosen = [c for c in range(r) if (pos * r + c + 1) in pos_set]
        if not chosen:
            raise ValueError(f"missing color at position {pos}")
        cols.append(chosen[0])
    return cols


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()
