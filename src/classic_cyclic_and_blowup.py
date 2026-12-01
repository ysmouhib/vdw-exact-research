#!/usr/bin/env python3
"""Three-Tier Periodic / Cyclic / Linear Hierarchy & Multi-Color Blow-Up Study:
1. Exact Burkert-Johnson injective cyclic van der Waerden numbers W_c(k, r) & full spectra.
2. Strict vs. Injective cyclic separation & Spliced-Multiples (k-1)m + 1 unrolling verification.
3. Exact cyclic fractional independence alpha_k(Z_m) and multi-color W(r, 4) / W(r, 5) search.
"""
from __future__ import annotations

import hashlib
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from pysat.card import CardEnc, EncType
from vdw_unsat_engine import encode_coloring_cnf, extract_coloring, solve_cms511, solve_single

RESULTS_PATH = ROOT / "results" / "classic_cyclic_and_blowup.json"
CERTS_DIR = ROOT / "certificates"
ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"


def verify_cyclic_coloring(col: list[int], r: int, k: int, injective_only: bool = True) -> int:
    """Count monochromatic cyclic k-APs in Z_M (M = len(col))."""
    M = len(col)
    if any(not (0 <= c < r) for c in col):
        return 10**9
    bad = 0
    seen: set[tuple[int, ...]] = set()
    for d in range(1, M):
        for b in range(M):
            pts_raw = [(b + j * d) % M for j in range(k)]
            if injective_only and len(set(pts_raw)) < k:
                continue
            pts = tuple(sorted(pts_raw))
            if pts in seen:
                continue
            seen.add(pts)
            c0 = col[pts[0]]
            if all(col[p] == c0 for p in pts[1:]):
                bad += 1
    return bad


def verify_linear_coloring(col: list[int], r: int, k: int) -> int:
    """Fast O(r * N^2 / 64) bitmask check for linear monochromatic k-APs in [0, N-1]."""
    N = len(col)
    masks = [0] * r
    for i, c in enumerate(col):
        masks[c] |= 1 << i
    bad = 0
    for c in range(r):
        m = masks[c]
        if m.bit_count() < k:
            continue
        for d in range(1, (N - 1) // (k - 1) + 1):
            cur = m
            for j in range(1, k):
                cur &= m >> (j * d)
                if not cur:
                    break
            if cur:
                bad += cur.bit_count()
    return bad


def encode_cyclic_cnf(
    r: int, k: int, M: int, *, injective_only: bool = True, rgs_mode: str = "minimal"
) -> tuple[list[list[int]], int]:
    """Encode cyclic k-AP-free r-coloring of Z_M with S_r-sound symmetry breaking."""
    v = lambda pos, c: pos * r + c + 1
    top = M * r
    clauses: list[list[int]] = []
    for pos in range(M):
        clauses.append([v(pos, c) for c in range(r)])
        for c1 in range(r):
            for c2 in range(c1 + 1, r):
                clauses.append([-v(pos, c1), -v(pos, c2)])

    seen: set[tuple[int, ...]] = set()
    for d in range(1, M):
        for b in range(M):
            pts_raw = [(b + j * d) % M for j in range(k)]
            if injective_only and len(set(pts_raw)) < k:
                continue
            pts = tuple(sorted(set(pts_raw)))
            if pts in seen:
                continue
            seen.add(pts)
            for c in range(r):
                clauses.append([-v(p, c) for p in pts])

    # S_r-sound symmetry breaking (only breaks color relabeling on Z_M!)
    if r >= 2 and M >= 1:
        clauses.append([v(0, 0)])
        for c in range(1, r):
            clauses.append([-v(0, c)])
    if rgs_mode == "minimal" and r >= 3 and M >= 2:
        # color[1] in {0, 1}
        for c in range(2, r):
            clauses.append([-v(1, c)])
    elif rgs_mode == "linear" and r >= 3 and M >= 2:
        u_prev: dict[int, int] = {}
        for t in range(1, M):
            for c in range(2, r):
                if (c - 1) in u_prev:
                    clauses.append([-v(t, c), u_prev[c - 1]])
                else:
                    clauses.append([-v(t, c)])
            if t < M - 1:
                u_cur: dict[int, int] = {}
                for c in range(1, r - 1):
                    if c == 1 and t == 1:
                        u_cur[1] = v(1, 1)
                    elif c in u_prev:
                        top += 1
                        uc = top
                        u_cur[c] = uc
                        clauses.append([-uc, u_prev[c], v(t, c)])
                        clauses.append([-u_prev[c], uc])
                        clauses.append([-v(t, c), uc])
                    elif c <= t:
                        u_cur[c] = v(t, c)
                u_prev = u_cur

    return clauses, top


def triple_solve_cyclic(
    r: int, k: int, M: int, *, injective_only: bool = True, rgs_mode: str = "minimal", time_limit: float = 15.0
) -> dict:
    """Check SAT/UNSAT for cyclic Z_M with triple-solver confirmation on UNSAT or large SAT."""
    cls, nvars = encode_cyclic_cnf(r, k, M, injective_only=injective_only, rgs_mode=rgs_mode)
    st1, mod1, info1 = solve_single(cls, "cadical195", time_limit=time_limit)
    if st1 == "SAT" and mod1 is not None:
        col = extract_coloring(mod1, r, M)
        bad = verify_cyclic_coloring(col, r, k, injective_only=injective_only)
        assert bad == 0, f"Invalid cyclic witness at r={r},k={k},M={M}"
        return {
            "M": M,
            "status": "SAT",
            "solver": "cadical195",
            "time": round(info1["time"], 4),
            "witness": "".join(ALPHABET[c] for c in col),
        }
    if st1 == "UNSAT":
        st2, _, info2 = solve_single(cls, "glucose42", time_limit=time_limit)
        st3, _, info3 = solve_cms511(cls, time_limit=time_limit, threads=1)
        all_unsat = (st2 == "UNSAT" and st3 == "UNSAT")
        return {
            "M": M,
            "status": "TRIPLE_UNSAT" if all_unsat else "PARTIAL_UNSAT",
            "cadical195": round(info1["time"], 4),
            "glucose42": f"{st2} ({info2['time']:.4f}s)",
            "cms511": f"{st3} ({info3['time']:.4f}s)",
        }
    # cadical195 timed out -> try glucose42 and cms511(t=4)
    st2, mod2, info2 = solve_single(cls, "glucose42", time_limit=time_limit)
    if st2 == "SAT" and mod2 is not None:
        col = extract_coloring(mod2, r, M)
        assert verify_cyclic_coloring(col, r, k, injective_only=injective_only) == 0
        return {
            "M": M,
            "status": "SAT",
            "solver": "glucose42",
            "time": round(info2["time"], 4),
            "witness": "".join(ALPHABET[c] for c in col),
        }
    st3, mod3, info3 = solve_cms511(cls, time_limit=time_limit, threads=4)
    if st3 == "SAT" and mod3 is not None:
        col = extract_coloring(mod3, r, M)
        assert verify_cyclic_coloring(col, r, k, injective_only=injective_only) == 0
        return {
            "M": M,
            "status": "SAT",
            "solver": "cms511(t=4)",
            "time": round(info3["time"], 4),
            "witness": "".join(ALPHABET[c] for c in col),
        }
    return {
        "M": M,
        "status": "UNKNOWN",
        "cadical195": f"{st1} ({info1['time']:.2f}s)",
        "glucose42": f"{st2} ({info2['time']:.2f}s)",
        "cms511_t4": f"{st3} ({info3['time']:.2f}s)",
    }


def _prim_root(p: int) -> int:
    phi = p - 1
    facs = []
    n = phi
    d = 2
    while d * d <= n:
        if n % d == 0:
            facs.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        facs.append(n)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in facs):
            return g
    raise RuntimeError(p)


def build_power_residue(p: int, r: int, g: int | None = None) -> list[int]:
    if g is None:
        g = _prim_root(p)
    chi = [0] * p
    cur = 1
    for e in range(p - 1):
        chi[cur] = e % r
        cur = (cur * g) % p
    return chi


def test_spliced_unroll(pal: list[int], r: int, k: int) -> dict:
    """Given strict cyclic k-AP-free palette `pal` of period m, test if modifying ONLY {0, m, ..., (k-1)m}
    yields a k-AP-free r-coloring on length N = (k - 1)*m + 1!
    """
    m = len(pal)
    N = (k - 1) * m + 1
    base = [pal[i % m] for i in range(N)]
    v = lambda j, c: j * r + c + 1
    clauses: list[list[int]] = []
    for j in range(k):
        clauses.append([v(j, c) for c in range(r)])
        for c1 in range(r):
            for c2 in range(c1 + 1, r):
                clauses.append([-v(j, c1), -v(j, c2)])
    # Cannot make multiples-of-m progression monochromatic
    for c in range(r):
        clauses.append([-v(j, c) for j in range(k)])
    # All non-multiple steps d (m \nmid d) that hit at least one multiple {0, m, ..., (k-1)m}
    mults = {j * m: j for j in range(k)}
    for d in range(1, (N - 1) // (k - 1) + 1):
        if d % m == 0:
            continue
        for a in range(N - (k - 1) * d):
            pts = [a + i * d for i in range(k)]
            hit_js = [mults[p] for p in pts if p in mults]
            if not hit_js:
                continue
            fixed_cols = {base[p] for p in pts if p not in mults}
            if len(fixed_cols) >= 2:
                continue
            if len(fixed_cols) == 1:
                c0 = next(iter(fixed_cols))
                clauses.append([-v(j, c0) for j in hit_js])
            else:
                for c in range(r):
                    clauses.append([-v(j, c) for j in hit_js])

    st, mod, info = solve_single(clauses, "cadical195", time_limit=5.0)
    if st == "SAT" and mod is not None:
        pos = {x for x in mod if x > 0}
        z = [next(c for c in range(r) if v(j, c) in pos) for j in range(k)]
        col = list(base)
        for j in range(k):
            col[j * m] = z[j]
        assert verify_linear_coloring(col, r, k) == 0
        return {"spliceable": True, "N": N, "m": m, "z": z, "time": round(info["time"], 4), "coloring": "".join(ALPHABET[c] for c in col)}
    return {"spliceable": False, "N": N, "m": m, "status": st, "time": round(info["time"], 4)}


def compute_exact_alpha_cyclic(k: int, m: int, injective_only: bool, time_limit: float = 10.0) -> dict:
    """Dual-certified exact cyclic k-AP-free independence number alpha_k(Z_m)."""
    ap_clauses: list[list[int]] = []
    seen: set[tuple[int, ...]] = set()
    for d in range(1, m):
        for b in range(m):
            pts_raw = [(b + j * d) % m for j in range(k)]
            if injective_only and len(set(pts_raw)) < k:
                continue
            pts = tuple(sorted(set(pts_raw)))
            if pts in seen:
                continue
            seen.add(pts)
            ap_clauses.append([-(p + 1) for p in pts])

    # Binary/step upward search
    lo = 1
    best_set: list[int] = [0]
    for size in range(1, m + 1):
        cnf = CardEnc.atleast(lits=list(range(1, m + 1)), bound=size, top_id=m, encoding=EncType.totalizer)
        cls = ap_clauses + cnf.clauses
        st, mod, dt_info = solve_single(cls, "cadical195", time_limit=time_limit)
        if st == "SAT" and mod is not None:
            pos = {x for x in mod if x > 0 and x <= m}
            best_set = [i for i in range(m) if (i + 1) in pos][:size]
            lo = size
        elif st == "UNSAT":
            cnf2 = CardEnc.atleast(lits=list(range(1, m + 1)), bound=size, top_id=m, encoding=EncType.seqcounter)
            st2, _, _ = solve_single(ap_clauses + cnf2.clauses, "glucose42", time_limit=time_limit)
            return {
                "m": m,
                "k": k,
                "injective_only": injective_only,
                "status": "EXACT_DUAL" if st2 == "UNSAT" else "SINGLE_UNSAT",
                "alpha": lo,
                "density": round(lo / m, 5),
                "witness": best_set,
            }
        else:
            return {"m": m, "k": k, "injective_only": injective_only, "status": "LB_ONLY", "alpha_ge": lo, "witness": best_set}
    return {"m": m, "k": k, "injective_only": injective_only, "status": "EXACT_FULL", "alpha": m, "density": 1.0, "witness": list(range(m))}


def find_cyclic_cover_for_blowup(
    m: int, k: int, s: int, r: int, time_limit: float = 5.0
) -> list[list[int]] | None:
    """Search cyclic k-AP-free support covering on Z_m with fiber size s and r colors."""
    # Necessary condition proved in ClassicBehavior.lean: k * s <= (k - 1) * r
    if k * s > (k - 1) * r:
        return None
    v = lambda j, c: j * r + c + 1
    top = m * r
    clauses: list[list[int]] = []
    for c in range(r):
        clauses.append([v(0, c)] if c < s else [-v(0, c)])
    for j in range(1, m):
        cnf = CardEnc.atleast(lits=[v(j, c) for c in range(r)], bound=s, top_id=top, encoding=EncType.totalizer)
        clauses.extend(cnf.clauses)
        top = max(top, cnf.nv)
    seen: set[tuple[int, ...]] = set()
    for d in range(1, m):
        for b in range(m):
            pts = tuple(sorted(set((b + j * d) % m for j in range(k))))
            if len(pts) < k:
                # Strict blowup requires non-injective orbits forbidden too!
                pass
            if pts in seen:
                continue
            seen.add(pts)
            for c in range(r):
                clauses.append([-v(p, c) for p in pts])
    st, mod, _ = solve_single(clauses, "cadical195", time_limit=time_limit)
    if st == "SAT" and mod is not None:
        pos = {x for x in mod if x > 0}
        pals = [[c for c in range(r) if v(j, c) in pos][:s] for j in range(m)]
        assert all(len(P) == s for P in pals)
        for c in range(r):
            in_c = [c in pals[j] for j in range(m)]
            for d in range(1, m):
                for b in range(m):
                    if all(in_c[(b + j * d) % m] for j in range(k)):
                        raise AssertionError("Bad cyclic support cover!")
        return pals
    return None


def main() -> None:
    # === 1. Exact Cyclic Van der Waerden Spectra & W_c(k, r) ===
    print("=== 1. Exact Burkert-Johnson Cyclic Spectra W_c(k, r) ===", flush=True)
    # 1a. (r=2, k=3), M = 1..10 (unbroken chi(0)=0)
    spec_23 = []
    for M in range(1, 11):
        res = triple_solve_cyclic(2, 3, M, injective_only=True, rgs_mode="none", time_limit=10.0)
        spec_23.append(res)
    valid_23 = [x["M"] for x in spec_23 if x["status"] == "SAT"]
    print(f"  (2,3) injective valid moduli in 1..10: {valid_23} => W_c(3,2) = {max(valid_23)+1}", flush=True)

    # 1b. (r=3, k=3), M = 1..27 (chi(0)=0, chi(1) in {0,1} minimal RGS)
    spec_33 = []
    for M in range(1, 28):
        res = triple_solve_cyclic(3, 3, M, injective_only=True, rgs_mode="minimal", time_limit=15.0)
        spec_33.append(res)
    valid_33 = [x["M"] for x in spec_33 if x["status"] == "SAT"]
    holes_33 = [x["M"] for x in spec_33 if x["status"] != "SAT" and x["M"] < max(valid_33)]
    print(f"  (3,3) injective max={max(valid_33)}, holes below={holes_33}, M=27: {spec_33[-1]['status']}", flush=True)

    # 1c. (r=2, k=4), M = 1..35 (unbroken chi(0)=0)
    spec_24 = []
    for M in range(1, 36):
        res = triple_solve_cyclic(2, 4, M, injective_only=True, rgs_mode="none", time_limit=15.0)
        spec_24.append(res)
    valid_24 = [x["M"] for x in spec_24 if x["status"] == "SAT"]
    holes_24 = [x["M"] for x in spec_24 if x["status"] != "SAT" and x["M"] < max(valid_24)]
    print(f"  (2,4) injective max={max(valid_24)}, holes below={holes_24}, M=34: {spec_24[33]['status']}, M=35: {spec_24[34]['status']}", flush=True)

    # 1d. Frontier Cyclic W_c Tests: (4,3) M=74,75; (2,5) M=176,177; (3,4) M=291(via p=97 unroll), 292
    print("\n=== 2. Frontier Cyclic W_c Tests ===", flush=True)
    frontier_wc = {}
    res_74 = triple_solve_cyclic(4, 3, 74, injective_only=True, rgs_mode="linear", time_limit=10.0)
    res_75 = triple_solve_cyclic(4, 3, 75, injective_only=True, rgs_mode="linear", time_limit=15.0)
    print(f"  Wc(3,4) M=74: {res_74['status']}, M=75: {res_75['status']}", flush=True)
    frontier_wc["Wc(3,4)"] = [res_74, res_75]

    res_176 = triple_solve_cyclic(2, 5, 176, injective_only=True, rgs_mode="none", time_limit=10.0)
    cls177, _ = encode_cyclic_cnf(2, 5, 177, injective_only=True, rgs_mode="none")
    st177_cad, _, inf_c = solve_single(cls177, "cadical195", time_limit=20.0)
    st177_glu, _, inf_g = solve_single(cls177, "glucose42", time_limit=20.0)
    st177_gc4, _, inf_gc4 = solve_single(cls177, "gluecard4", time_limit=20.0)
    st177_c153, _, inf_153 = solve_single(cls177, "cadical153", time_limit=20.0)
    res_177 = {
        "M": 177,
        "status": "QUAD_PY_UNSAT" if {st177_cad, st177_glu, st177_gc4, st177_c153} == {"UNSAT"} else "PARTIAL",
        "cadical195": f"{st177_cad} ({inf_c['time']:.3f}s)",
        "glucose42": f"{st177_glu} ({inf_g['time']:.3f}s)",
        "gluecard4": f"{st177_gc4} ({inf_gc4['time']:.3f}s)",
        "cadical153": f"{st177_c153} ({inf_153['time']:.3f}s)",
    }
    print(f"  Wc(5,2) M=176: {res_176['status']}, M=177: {res_177['status']} ({res_177})", flush=True)
    frontier_wc["Wc(5,2)"] = [res_176, res_177]

    pal97 = [int(c) for c in json.loads((CERTS_DIR / "ksum43_period97.json").read_text())["palette"]]
    w291 = [pal97[i % 97] for i in range(291)]
    assert verify_cyclic_coloring(w291, 3, 4, injective_only=True) == 0
    res_291 = {
        "M": 291,
        "status": "SAT",
        "solver": "unrolled_ksum43_p97",
        "time": 0.01,
        "witness": "".join(ALPHABET[c] for c in w291),
    }
    res_292 = triple_solve_cyclic(3, 4, 292, injective_only=True, rgs_mode="linear", time_limit=10.0)
    print(f"  Wc(4,3) M=291: SAT (unrolled p=97), M=292: {res_292['status']}", flush=True)
    frontier_wc["Wc(4,3)"] = [res_291, res_292]

    # Save exact cyclic witness certificates (injective_only=True) & ksum33_K11_period12
    for fname, r_c, k_c, m_str in [
        ("cyclic_Wc_3_3_M24.json", 3, 3, spec_33[23]["witness"]),
        ("cyclic_Wc_4_2_M33.json", 2, 4, spec_24[32]["witness"]),
        ("cyclic_Wc_5_2_M176.json", 2, 5, res_176["witness"]),
    ]:
        (CERTS_DIR / fname).write_text(json.dumps({
            "kind": "cyclic-van-der-Waerden-coloring",
            "r": r_c,
            "k": k_c,
            "M": len(m_str),
            "lower_bound": f"W_c({k_c},{r_c}) > {len(m_str)}",
            "coloring": m_str,
            "sha256_coloring": hashlib.sha256(m_str.encode()).hexdigest(),
            "injective_cyclic_aps": 0,
        }, indent=2) + "\n")

    # === 2. Strict vs Injective & Spliced-Multiples (k-1)m+1 Verification ===
    print("\n=== 3. Spliced-Multiples (k-1)m+1 Mechanism on Strict Cyclic Periods ===", flush=True)
    # Note: (3,3) has NO strict periodic palette for m=13 (nor any m in 13..85 for K=12!);
    # its true max strict periodic palette is m=12 (K=11: kappa_sum(3,3)=11, W_c(3,3)=25)!
    cls12, _ = encode_cyclic_cnf(3, 3, 12, injective_only=False, rgs_mode="linear")
    st12, mod12, _ = solve_single(cls12, "cadical195", time_limit=5.0)
    assert st12 == "SAT" and mod12 is not None
    pal12 = extract_coloring(mod12, 3, 12)
    pal12_str = "".join(str(c) for c in pal12)
    (CERTS_DIR / "ksum33_K11_period12.json").write_text(json.dumps({
        "kind": "restricted-gap-periodic-palette",
        "t": 3,
        "r": 3,
        "K": 11,
        "period": 12,
        "palette": pal12_str,
        "sha256_palette": hashlib.sha256(pal12_str.encode()).hexdigest(),
        "bad_3ap_gap_le_11": 0,
        "exact_forcing_linear_gap12_N": 27,
    }, indent=2) + "\n")
    cls11, _ = encode_cyclic_cnf(2, 4, 11, injective_only=False, rgs_mode="none")
    st11, mod11, _ = solve_single(cls11, "cadical195", time_limit=5.0)
    assert st11 == "SAT" and mod11 is not None
    pal11 = extract_coloring(mod11, 2, 11)
    pals = {
        "(2,3)_m4": (2, 3, [0, 0, 1, 1]),
        "(3,3)_m12": (3, 3, pal12),
        "(4,3)_m37": (4, 3, [int(c) for c in json.loads((CERTS_DIR / "ksum34_period37.json").read_text())["palette"]]),
        "(2,4)_m11": (2, 4, pal11),
        "(3,4)_m97": (3, 4, [int(c) for c in json.loads((CERTS_DIR / "ksum43_period97.json").read_text())["palette"]]),
        "(2,5)_m44": (2, 5, [int(c) for c in json.loads((CERTS_DIR / "ksum52_K43_period44.json").read_text())["palette"]]),
        "(2,6)_m226": (2, 6, [int(c) for c in json.loads((CERTS_DIR / "ksum62_K225_period226.json").read_text())["palette"]]),
    }

    splice_results = {}
    for name, (r, k, pal) in pals.items():
        # Double-check pal is strict cyclic (injective_only=False)
        assert verify_cyclic_coloring(pal, r, k, injective_only=False) == 0, f"{name} not strict cyclic!"
        sp = test_spliced_unroll(pal, r, k)
        splice_results[name] = sp
        print(f"  {name}: m={len(pal)}, N=(k-1)m+1={sp['N']} => spliceable={sp['spliceable']}", flush=True)

    # Also test whether ANY strict periodic m=44 palette splices at {0, 44, 88, 132, 176}
    # For composite m=44 and m=226, check joint SAT for (pal on Z_m, z on multiples)!
    joint_splice = {}
    for label, r, k, m in [("(2,5)_joint_m44", 2, 5, 44), ("(2,6)_joint_m226", 2, 6, 226)]:
        N = (k - 1) * m + 1
        # Vars: pal[0..m-1] in 1..m (2-color: true=1,false=0), z[0..k-1] in m+1..m+k
        cls = [[-1]]  # pal[0] = 0
        # Strict cyclic on pal
        seen = set()
        for d in range(1, m):
            for b in range(m):
                pts = tuple(sorted(set(((b + j * d) % m) + 1 for j in range(k))))
                if pts in seen:
                    continue
                seen.add(pts)
                cls.append(list(pts))
                cls.append([-p for p in pts])
        # Linear N with multiples mapped to z[j] = m + 1 + j
        def lvar(pos: int) -> int:
            return (m + 1 + pos // m) if pos % m == 0 else ((pos % m) + 1)

        seen_lin = set()
        for d in range(1, (N - 1) // (k - 1) + 1):
            for a in range(N - (k - 1) * d):
                pts = tuple(sorted(set(lvar(a + j * d) for j in range(k))))
                if pts in seen_lin:
                    continue
                seen_lin.add(pts)
                cls.append(list(pts))
                cls.append([-p for p in pts])
        st, mod, info = solve_single(cls, "cadical195", time_limit=15.0)
        joint_splice[label] = {"status": st, "time": round(info["time"], 4)}
        print(f"  Joint strict+spliced {label}: {st} ({info['time']:.3f}s)", flush=True)

    # === 3. Exact Cyclic Fractional Independence alpha_k^{strict}(Z_m) ===
    print("\n=== 4. Exact Cyclic Independence alpha_k(Z_m) Spectrum ===", flush=True)
    alpha_table = {}
    for k, m_hi in [(3, 25), (4, 29), (5, 22)]:
        rows = []
        for m in range(k, m_hi + 1):
            res = compute_exact_alpha_cyclic(k, m, injective_only=False, time_limit=8.0)
            rows.append(res)
        alpha_table[f"k={k}_strict"] = rows
        best_dense = max(rows, key=lambda x: x.get("density", 0.0))
        gt_half = [x["m"] for x in rows if x.get("alpha", 0) * 2 >= x["m"]]
        print(f"  k={k}: alpha/m >= 1/2 at m={gt_half}; max density m={best_dense['m']} alpha={best_dense.get('alpha')} ({best_dense.get('density')})", flush=True)

    # === 4. Multi-Color W(12, 4) & W(r, 5) Search via Reverse Xu & Fractional Blow-Up ===
    print("\n=== 5. Probing Multi-Color W(12, 4) & W(r, 5) ===", flush=True)
    # 5a. Check if Rabung p=3259, g=3 (r=6) is strict cyclic 4-AP-free on Z_3259!
    chi_3259_base = build_power_residue(3259, 6, 3)
    bad_3259_z0 = []
    # Check cyclic 4-APs quickly using bitmasks on 3259? 3259*3259 ~ 10M, let's do exact bitmask check!
    cyc_ok_3259 = None
    for z0 in range(6):
        chi = list(chi_3259_base)
        chi[0] = z0
        # Double chi to length 2*3259 and check all d in 1..3258 starting at b in 0..3258?
        # Even faster: doubled masks on 6518 bits! Wait: (b + j*d) % m maps to doubled[b], doubled[b+d], doubled[b+2d], doubled[b+3d] on length 4*m!
        doubled = chi * 4
        N4 = 4 * 3259
        masks = [0] * 6
        for i, c in enumerate(doubled):
            masks[c] |= 1 << i
        bmask = (1 << 3259) - 1
        found_bad = False
        for c in range(6):
            mc = masks[c]
            for d in range(1, 3259):
                hit = (mc & (mc >> d) & (mc >> (2 * d)) & (mc >> (3 * d))) & bmask
                if hit:
                    found_bad = True
                    break
            if found_bad:
                break
        if not found_bad:
            cyc_ok_3259 = (z0, chi)
            break
    print(f"  Rabung p=3259, g=3, r=6 strict cyclic 4-AP-free: {'YES z0=' + str(cyc_ok_3259[0]) if cyc_ok_3259 else 'NO'}", flush=True)

    w12_4_candidates = []
    if cyc_ok_3259 is not None:
        z0_3259, chi3259 = cyc_ok_3259
        # Reverse Xu with W(2, 4) > 34 (s=2, r=12) -> 3259 * 34 = 110,806!
        # Also test fractional covers for W(12, 4) over W(4,4)>1048 (s=4, r=12) or W(5,4)>2254 or W(6,4)>9778!
        w12_4_candidates.append({
            "recipe": "Reverse Xu Z_3259 (r0=6, cyclic) x W(2,4)>34 (s=2)",
            "m": 3259,
            "s": 2,
            "r": 12,
            "base_L": 34,
            "product_N": 3259 * 34,
        })
        # Wait: build explicit coloring for W(12, 4) > 110,806!
        # First get canonical length-34 W(2,4) coloring
        c24 = None
        cls24, _, _ = encode_coloring_cnf([(0, 1, 2, 3)], 2, 34, sym_mode="none")
        st24, mod24, _ = solve_single(cls24, "cadical195", time_limit=5.0)
        assert st24 == "SAT" and mod24 is not None
        c24 = extract_coloring(mod24, 2, 34)
        col_12_4 = [chi3259[x % 3259] + 6 * c24[x // 3259] for x in range(3259 * 34)]
        assert verify_linear_coloring(col_12_4, 12, 4) == 0
        # Greedy extension at boundaries (just 50 extra positions check)
        from diagonal_constructive import extend_endpoints_greedy
        col_12_4 = extend_endpoints_greedy(col_12_4, 12, 4, max_extra=100)
        assert verify_linear_coloring(col_12_4, 12, 4) == 0
        w12_4_candidates[-1]["final_N"] = len(col_12_4)
        print(f"  -> Built & verified W(12, 4) > {len(col_12_4)}!", flush=True)
        # Save as certificate!
        text12 = "".join(ALPHABET[c] for c in col_12_4)
        sha12 = hashlib.sha256(text12.encode()).hexdigest()
        (CERTS_DIR / f"W_12_4_N{len(col_12_4)}.json").write_text(json.dumps({
            "kind": "van-der-Waerden-coloring",
            "r": 12,
            "k": 4,
            "N": len(col_12_4),
            "lower_bound": f"W(12,4) > {len(col_12_4)}",
            "method": "Reverse Xu Z_3259 (Rabung p=3259,g=3 cyclic) x W(2,4)>34 + greedy ext",
            "alphabet": "0-9A-Z",
            "coloring": text12,
            "sha256_coloring": sha12,
            "monochromatic_progressions": 0,
        }, indent=2) + "\n")

    # Also test Fractional Blow-Up for W(12, 4) over W(6,4)>9778 (need s=6, r=12 -> m in 12..25 where alpha_4(Z_m) >= m/2!)
    for m_test in [12, 13, 14, 15, 16, 17, 22, 23]:
        pals_12_6 = find_cyclic_cover_for_blowup(m_test, 4, 6, 12, time_limit=4.0)
        if pals_12_6 is not None:
            print(f"  Found (12, 6) k=4 cyclic cover on Z_{m_test} -> {m_test}*9778 = {m_test*9778}", flush=True)
            w12_4_candidates.append({
                "recipe": f"Fractional Z_{m_test} (12, 6) x W(6,4)>9778",
                "m": m_test, "s": 6, "r": 12, "base_L": 9778, "product_N": m_test * 9778,
            })

    # Also test W(12, 4) over W(5,4)>2254 (need s=5, r=12 -> alpha/m >= 5/12 = 0.4167; wait at m=29, can 12*alpha >= 5*29=145 -> alpha >= 13?)
    # Or over W(4,4)>1048 (s=4, r=12 -> s/r = 1/3 -> maybe m >= 100? Check fast cyclic 4-coloring!)

    # 5b. Constructive k=5 Scaling: Check cyclic Z_543 (W(3,5)>2173) or Z_{2*2213}?
    # Let's check what small cyclic k=5 covers exist for r=6..10 over W(2,5)>177 and W(3,5)>2173 and W(4,5)>17705!
    print("\n  Testing k=5 Fractional Cyclic Covers (s=2..5, r=6..10):", flush=True)
    k5_covers = []
    # For k=5: ceiling k*s <= 4*r
    # r=6, s<=4 -> s=4 (24<=24 max!); s=3 (BCT q=5? No 5*3=15<=24 -> check m=7,8,9,10,11!)
    # r=7, s=2 -> max m for (7, 2)? s=5 (25<=28): BCT q=5 over W(5,5)? Or fractional m=6..8?
    # Check specific key (s, r) pairs:
    for (s, r, base_name, base_L, m_lo, m_hi) in [
        (2, 6, "W(2,5)>177", 177, 15, 35),
        (3, 6, "W(3,5)>2173", 2173, 6, 16),
        (4, 6, "W(4,5)>17705", 17705, 5, 11),
        (4, 7, "W(4,5)>17705", 17705, 6, 14),
        (5, 7, "W(5,5)>98741", 98741, 5, 9),
        (5, 8, "W(5,5)>98741", 98741, 6, 12),
        (4, 8, "W(4,5)>17705", 17705, 10, 22),
        (5, 9, "W(5,5)>98741", 98741, 7, 16),
        (5, 10, "W(5,5)>98741", 98741, 10, 26),
    ]:
        best_m = 0
        for m in range(m_lo, m_hi + 1):
            pals_k5 = find_cyclic_cover_for_blowup(m, 5, s, r, time_limit=2.5)
            if pals_k5 is not None:
                best_m = m
        if best_m > 0:
            rec = {
                "r": r, "s": s, "base": base_name, "base_L": base_L,
                "max_m_found": best_m, "implied_bound": best_m * base_L,
                "bct_q5_comparison": 5 * base_L if r - (r + 4) // 5 >= s else None,
            }
            k5_covers.append(rec)
            print(f"  k=5 cover (r={r}, s={s}): max m={best_m} x {base_L} => W({r},5) > {best_m * base_L}", flush=True)

    payload = {
        "cyclic_spectra": {
            "(2,3)_1_to_10": spec_23,
            "(3,3)_1_to_27": spec_33,
            "(2,4)_1_to_35": spec_24,
            "frontier_Wc": frontier_wc,
        },
        "spliced_multiples_test": splice_results,
        "joint_splice_composite_test": joint_splice,
        "alpha_cyclic_strict": alpha_table,
        "w12_4_analysis": w12_4_candidates,
        "k5_fractional_covers": k5_covers,
    }
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"\nSaved cyclic & blow-up results to {RESULTS_PATH}", flush=True)


if __name__ == "__main__":
    main()
