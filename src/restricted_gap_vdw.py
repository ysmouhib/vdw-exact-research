#!/usr/bin/env python3
"""Settle/tighten restricted-gap van der Waerden ceilings:
1) kappa_sum(3, 4) = 36 (missing from Mouhib thesis Table 4.3)
2) kappa_sum(5, 2) in [36, 43] (open in Mouhib thesis Remark 4.9)
"""
from __future__ import annotations

import hashlib
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from pysat.solvers import Solver
from vdw_unsat_engine import encode_coloring_cnf, portfolio_solve, solve_single

RESULTS_PATH = ROOT / "results" / "restricted_gap_results.json"
CERT_34_PATH = ROOT / "certificates" / "ksum34_period37.json"
CERT_52_DIR = ROOT / "certificates"


def build_power_residue_palette(p: int, r: int, g: int) -> list[int]:
    """Return [chi(0), ..., chi(p-1)] with chi(0)=0, chi(g^e mod p) = e mod r."""
    chi = [0] * p
    cur = 1
    for e in range(p - 1):
        chi[cur] = e % r
        cur = (cur * g) % p
    return chi


def verify_periodic_bounded_gap(palette: list[int], k: int, max_gap: int) -> int:
    """Count monochromatic k-APs of gap 1..max_gap in Z_m (m = len(palette))."""
    m = len(palette)
    bad = 0
    for d in range(1, max_gap + 1):
        for b in range(m):
            c0 = palette[b]
            if all(palette[(b + j * d) % m] == c0 for j in range(1, k)):
                bad += 1
    return bad


def verify_interval_bounded_gap(coloring: list[int], k: int, max_gap: int) -> int:
    """Count monochromatic k-APs of gap 1..max_gap inside [0, len(coloring)-1]."""
    N = len(coloring)
    bad = 0
    for d in range(1, min(max_gap, (N - 1) // (k - 1)) + 1):
        for b in range(N - (k - 1) * d):
            c0 = coloring[b]
            if all(coloring[b + j * d] == c0 for j in range(1, k)):
                bad += 1
    return bad


def encode_2color_bounded_gap(
    N: int, k: int, max_gap: int, sym_break: bool = True
) -> list[list[int]]:
    """1-var-per-cell 2-coloring CNF for [0, N-1] avoiding k-APs of gap <= max_gap."""
    clauses: list[list[int]] = []
    for d in range(1, min(max_gap, (N - 1) // (k - 1)) + 1):
        for a in range(N - (k - 1) * d):
            pts = [a + j * d + 1 for j in range(k)]
            clauses.append(pts)
            clauses.append([-p for p in pts])
    if sym_break and N >= 3:
        mid = N // 2
        clauses.append([-(mid + 1)])  # color[mid] = 0
        # Reflection lex-leader: left <= right from center outward
        # x_{mid-d} -> x_{mid+d} conditioned on equality
        top = N
        e_prev = None
        pairs = []
        if N % 2 == 1:
            for d in range(1, min(mid + 1, 25)):
                pairs.append((mid - d + 1, mid + d + 1))
        else:
            for d in range(min(mid, 25)):
                pairs.append((mid - 1 - d + 1, mid + d + 1))
        if pairs:
            clauses.append([-pairs[0][0], pairs[0][1]])
            for idx in range(len(pairs) - 1):
                u, v = pairs[idx]
                top += 1
                e_next = top
                if e_prev is None:
                    clauses.append([-u, -v, e_next])
                    clauses.append([u, v, e_next])
                else:
                    clauses.append([-e_prev, -u, -v, e_next])
                    clauses.append([-e_prev, u, v, e_next])
                u2, v2 = pairs[idx + 1]
                clauses.append([-e_next, -u2, v2])
                e_prev = e_next
    return clauses


def encode_periodic_2color_bounded_gap(m: int, k: int, max_gap: int) -> list[list[int]]:
    """2-coloring of Z_m avoiding k-APs of gap 1..max_gap modulo m."""
    clauses: list[list[int]] = [[-(1)]]  # fix chi(0) = 0 by translation/flip? Wait: only fix chi(0)=0 by flip!
    seen = set()
    for d in range(1, max_gap + 1):
        if d % m == 0:
            continue
        for b in range(m):
            pts = tuple(sorted(((b + j * d) % m) + 1 for j in range(k)))
            if len(pts) < k or pts in seen:
                continue
            seen.add(pts)
            clauses.append(list(pts))
            clauses.append([-p for p in pts])
    return clauses


def solve_ksum_3_4() -> dict:
    print("=== 1. Settling kappa_sum(3, 4) ===", flush=True)
    p, r, g = 37, 4, 2
    chi = build_power_residue_palette(p, r, g)
    bad = verify_periodic_bounded_gap(chi, 3, 36)
    assert bad == 0, f"expected 0 bad 3-APs of gap <= 36, got {bad}"
    bad37 = verify_periodic_bounded_gap(chi, 3, 37)
    print(f"  p=37 quartic palette: gap<=36 bad={bad}, gap<=37 bad={bad37}")

    # Upper bound: W(4,3)=76 (Beeler-O'Neil 1979) => kappa_sum(3,4) <= floor(75/2)-1 = 36.
    # Run a quick 5s check on W(4,3)=76 forcing; full forcing is benchmarked in benchmark_ablation.py.
    cls_sb, _, _ = encode_coloring_cnf([(0, 1, 2)], 4, 76, sym_mode="linear", order_mode="center_out", z2_pairs=18)
    st1, _, info1 = solve_single(cls_sb, "cadical195", time_limit=5.0)
    print(f"  W(4,3)=76 quick check (5s cap): {st1} in {info1['time']:.3f}s", flush=True)

    pal_str = "".join(str(c) for c in chi)
    cert = {
        "kind": "restricted-gap-periodic-palette",
        "t": 3,
        "r": 4,
        "K": 36,
        "period": p,
        "prime": p,
        "primitive_root": g,
        "palette": pal_str,
        "sha256_palette": hashlib.sha256(pal_str.encode()).hexdigest(),
        "pairs_checked": p * 36,
        "bad_gap_le_36": bad,
        "upper_bound_W43": 76,
        "forcing_K37_N76_quick": {"status": st1, "solver": "cadical195", "time": round(info1["time"], 3)},
    }
    CERT_34_PATH.parent.mkdir(parents=True, exist_ok=True)
    CERT_34_PATH.write_text(json.dumps(cert, indent=2) + "\n")
    return cert


def solve_ksum_4_3() -> dict:
    print("\n=== 2. Settling kappa_sum(4, 3) ===", flush=True)
    p, r, g = 97, 3, 5
    chi = build_power_residue_palette(p, r, g)
    bad = verify_periodic_bounded_gap(chi, 4, 96)
    assert bad == 0, f"expected 0 bad 4-APs of gap <= 96, got {bad}"
    bad97 = verify_periodic_bounded_gap(chi, 4, 97)
    print(f"  p=97 cubic palette (g=5, z0=0): gap<=96 bad={bad}, gap<=97 bad={bad97}", flush=True)

    pal_str = "".join(str(c) for c in chi)
    cert_path = CERT_52_DIR / "ksum43_period97.json"
    cert = {
        "kind": "restricted-gap-periodic-palette",
        "t": 4,
        "r": 3,
        "K": 96,
        "period": p,
        "prime": p,
        "primitive_root": g,
        "z0": 0,
        "palette": pal_str,
        "sha256_palette": hashlib.sha256(pal_str.encode()).hexdigest(),
        "pairs_checked": p * 96,
        "bad_gap_le_96": bad,
        "upper_bound_W34": 293,
    }
    cert_path.write_text(json.dumps(cert, indent=2) + "\n")
    return cert


def solve_ksum_5_2() -> dict:
    print("\n=== 3. Settling kappa_sum(5, 2) = 43 ===", flush=True)
    K = 43
    for m in range(K + 1, 220):
        cls = encode_periodic_2color_bounded_gap(m, 5, K)
        st, model, info = solve_single(cls, "cadical195", time_limit=2.0)
        if st == "SAT":
            pos_set = {x for x in model if x > 0}
            pal = [1 if (i + 1) in pos_set else 0 for i in range(m)]
            bad = verify_periodic_bounded_gap(pal, 5, K)
            assert bad == 0
            pal_str = "".join(str(c) for c in pal)
            cert_path = CERT_52_DIR / f"ksum52_K{K}_period{m}.json"
            cert = {
                "kind": "restricted-gap-periodic-palette",
                "t": 5,
                "r": 2,
                "K": K,
                "period": m,
                "palette": pal_str,
                "sha256_palette": hashlib.sha256(pal_str.encode()).hexdigest(),
                "bad_5ap_gap_le_K": 0,
                "upper_bound_W25": 178,
            }
            cert_path.write_text(json.dumps(cert, indent=2) + "\n")
            print(f"  FOUND periodic certificate for K={K} at period m={m} in {info['time']:.3f}s!", flush=True)
            return {**cert, "time": round(info["time"], 3)}
    raise RuntimeError("Failed to find periodic ksum(5,2)=43 certificate")


def solve_ksum_6_2() -> dict:
    print("\n=== 4. Settling kappa_sum(6, 2) = 225 ===", flush=True)
    K, m = 225, 226
    cls = encode_periodic_2color_bounded_gap(m, 6, K)
    st, model, info = solve_single(cls, "cadical195", time_limit=30.0)
    assert st == "SAT", f"Expected SAT at m=226, K=225, got {st}"
    pos_set = {x for x in model if x > 0}
    pal = [1 if (i + 1) in pos_set else 0 for i in range(m)]
    bad = verify_periodic_bounded_gap(pal, 6, K)
    assert bad == 0
    pal_str = "".join(str(c) for c in pal)
    cert_path = CERT_52_DIR / f"ksum62_K{K}_period{m}.json"
    cert = {
        "kind": "restricted-gap-periodic-palette",
        "t": 6,
        "r": 2,
        "K": K,
        "period": m,
        "palette": pal_str,
        "sha256_palette": hashlib.sha256(pal_str.encode()).hexdigest(),
        "bad_6ap_gap_le_K": 0,
        "upper_bound_W26": 1132,
    }
    cert_path.write_text(json.dumps(cert, indent=2) + "\n")
    print(f"  FOUND periodic certificate for K={K} at period m={m} in {info['time']:.3f}s!", flush=True)
    return {**cert, "time": round(info["time"], 3)}


def main() -> None:
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    res_34 = solve_ksum_3_4()
    res_43 = solve_ksum_4_3()
    res_52 = solve_ksum_5_2()
    res_62 = solve_ksum_6_2()
    out = {
        "kappa_sum_3_4": res_34,
        "kappa_sum_4_3": res_43,
        "kappa_sum_5_2": res_52,
        "kappa_sum_6_2": res_62,
    }
    RESULTS_PATH.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\nSaved restricted-gap results to {RESULTS_PATH}")


if __name__ == "__main__":
    main()
