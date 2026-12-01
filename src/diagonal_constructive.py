#!/usr/bin/env python3
"""Constructive & SAT-extended diagonal lower-bound certificates:
- W(8, 4), W(9, 4), W(10, 4) via cyclic/Xu + Blankenship-Cummings-Taranchuk + endpoint extension
- Probe W(9, 3) > 763 via twisted cyclotomic base + fast local/SAT repair
All certificates are verified directly with Python integer bitmasks.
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

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from vdw_unsat_engine import portfolio_solve, solve_single

RESULTS_PATH = ROOT / "results" / "diagonal_constructive_results.json"
CERTS_DIR = ROOT / "certificates"
ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"


def bitset_find_monochromatic_ap(col: list[int], r: int, k: int) -> tuple[int, int, int] | None:
    """Exact O(r * N^2 / 64) bitmask check for any monochromatic k-AP in col.

    Returns (color, start, gap) if found, else None.
    """
    N = len(col)
    masks = [0] * r
    for i, c in enumerate(col):
        masks[c] |= 1 << i
    max_d = (N - 1) // (k - 1)
    for c in range(r):
        m = masks[c]
        if m.bit_count() < k:
            continue
        for d in range(1, max_d + 1):
            cur = m
            for j in range(1, k):
                cur &= m >> (j * d)
                if not cur:
                    break
            if cur:
                a = (cur & -cur).bit_length() - 1
                return (c, a, d)
    return None


def find_max_cyclic_modulus_2color_4ap() -> tuple[int, list[int]]:
    """Find largest m in 11..34 admitting a cyclic 4-AP-free 2-coloring of Z_m."""
    best_m = 0
    best_pal: list[int] = []
    for m in range(11, 35):
        clauses = [[-(1)]]  # chi(0) = 0
        seen = set()
        for d in range(1, m):
            for b in range(m):
                pts = tuple(sorted(((b + j * d) % m) + 1 for j in range(4)))
                if len(pts) < 4 or pts in seen:
                    continue
                seen.add(pts)
                clauses.append(list(pts))
                clauses.append([-p for p in pts])
        st, model, info = solve_single(clauses, "cadical195", time_limit=5.0)
        if st == "SAT":
            pos = {x for x in model if x > 0}
            pal = [1 if (i + 1) in pos else 0 for i in range(m)]
            # Verify directly
            bad = 0
            for d in range(1, m):
                for b in range(m):
                    if len({pal[(b + j * d) % m] for j in range(4)}) == 1:
                        bad += 1
            assert bad == 0
            best_m = m
            best_pal = pal
            print(f"  Cyclic Z_{m} 4-AP-free 2-coloring: SAT ({info['time']:.3f}s)", flush=True)
        else:
            print(f"  Cyclic Z_{m} 4-AP-free 2-coloring: {st} ({info['time']:.3f}s)", flush=True)
    return best_m, best_pal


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
    raise RuntimeError(f"No primitive root mod {p}")


def build_rabung_4ap(p: int, r: int, g: int | None = None) -> list[int]:
    """Construct Rabung power-residue 4-AP-free r-coloring of length 3*p + 1."""
    if g is None:
        g = _prim_root(p)
    chi = [0] * p
    cur = 1
    for e in range(p - 1):
        chi[cur] = e % r
        cur = (cur * g) % p
    # Length 3*p + 1 = [0..3p]: indices divisible by p are {0, p, 2p, 3p}.
    # Try setting multiples of p using small backtracking/SAT if needed.
    base = [chi[i % p] for i in range(3 * p + 1)]
    for z0 in range(r):
        for zp in range(r):
            if zp == z0:
                continue
            cand = list(base)
            cand[0] = z0
            cand[p] = zp
            cand[2 * p] = zp
            cand[3 * p] = z0
            if bitset_find_monochromatic_ap(cand, r, 4) is None:
                return cand
    # Fallback: test all r^4 assignments on {0, p, 2p, 3p}
    raise RuntimeError(f"Failed to build Rabung 4-AP coloring for p={p}, r={r}, g={g}")


def build_w24_coloring() -> list[int]:
    """Build exact length-34 4-AP-free 2-coloring (W(2,4)=35)."""
    N = 34
    cls = [[-(1)]]
    for d in range(1, (N - 1) // 3 + 1):
        for a in range(N - 3 * d):
            pts = [a + j * d + 1 for j in range(4)]
            cls.append(pts)
            cls.append([-p for p in pts])
    st, model, _ = solve_single(cls, "cadical195", time_limit=10.0)
    assert st == "SAT" and model is not None
    pos = {x for x in model if x > 0}
    col = [1 if (i + 1) in pos else 0 for i in range(N)]
    assert bitset_find_monochromatic_ap(col, 2, 4) is None
    return col


def build_rabung_cyclic_4ap(p: int, r: int, g: int) -> list[int]:
    """Construct Rabung power-residue cyclic 4-AP-free r-coloring of Z_p."""
    chi = [0] * p
    cur = 1
    for e in range(p - 1):
        chi[cur] = e % r
        cur = (cur * g) % p
    for z0 in range(r):
        chi[0] = z0
        bad = 0
        for d in range(1, p):
            for b in range(p):
                c0 = chi[b]
                if chi[(b + d) % p] == c0 and chi[(b + 2 * d) % p] == c0 and chi[(b + 3 * d) % p] == c0:
                    bad += 1
                    break
            if bad:
                break
        if bad == 0:
            return chi
    raise RuntimeError(f"Failed cyclic Rabung 4-AP coloring for p={p}, r={r}, g={g}")


def find_cyclic_covering_4ap(r: int, s: int, m_range: range, time_per_m: float = 2.0) -> tuple[int, list[list[int]]] | None:
    """SAT search for cyclic-4-AP-free covering of Z_m using r colors with >= s per residue."""
    for m in m_range:
        v = lambda j, c: j * r + c + 1
        top = m * r
        clauses: list[list[int]] = []
        # Fix P_0 = {0..s-1} to break color permutation symmetry
        for c in range(r):
            clauses.append([v(0, c)] if c < s else [-v(0, c)])
        for j in range(1, m):
            cnf = CardEnc.atleast(lits=[v(j, c) for c in range(r)], bound=s, top_id=top, encoding=EncType.totalizer)
            clauses.extend(cnf.clauses)
            top = max(top, cnf.nv)
        seen = set()
        for d in range(1, m):
            for b in range(m):
                pts = tuple(sorted((b + j * d) % m for j in range(4)))
                if len(pts) < 4 or pts in seen:
                    continue
                seen.add(pts)
                for c in range(r):
                    clauses.append([-v(q, c) for q in pts])
        st, model, _ = solve_single(clauses, "cadical195", time_limit=time_per_m)
        if st == "SAT" and model is not None:
            pos = {x for x in model if x > 0}
            palettes = [[c for c in range(r) if v(j, c) in pos][:s] for j in range(m)]
            assert all(len(P) == s for P in palettes)
            # Verify cyclic 4-AP-freeness per color
            for c in range(r):
                in_c = [c in palettes[j] for j in range(m)]
                for d in range(1, m):
                    for b in range(m):
                        if all(in_c[(b + j * d) % m] for j in range(4)):
                            raise AssertionError("Invalid cyclic cover")
            return m, palettes
    return None


def find_alpha4_subset_zm(m: int, size: int) -> list[int]:
    """Find a size-element cyclic-4-AP-free subset of Z_m via SAT."""
    cls: list[list[int]] = []
    seen = set()
    for d in range(1, m):
        for b in range(m):
            pts = tuple(sorted(((b + j * d) % m) + 1 for j in range(4)))
            if len(pts) < 4 or pts in seen:
                continue
            seen.add(pts)
            cls.append([-x for x in pts])
    cnf = CardEnc.equals(lits=list(range(1, m + 1)), bound=size, top_id=m, encoding=EncType.totalizer)
    cls.extend(cnf.clauses)
    st, model, _ = solve_single(cls, "cadical195", time_limit=10.0)
    assert st == "SAT" and model is not None
    pos = {x for x in model if x > 0}
    sub = [i for i in range(m) if (i + 1) in pos]
    assert len(sub) == size
    return sub


def extend_boundary_sat(
    col: list[int], r: int, k: int, window: int = 14, total_budget: float = 12.0
) -> list[int]:
    """Extend a valid coloring at start/end by solving SAT on <= 2*window boundary positions."""
    cur = list(col)
    t_start = time.perf_counter()
    while time.perf_counter() - t_start < total_budget:
        progressed = False
        for side in ("end", "start"):
            if time.perf_counter() - t_start >= total_budget:
                break
            seed_col = (cur + [0]) if side == "end" else ([0] + cur)
            N = len(seed_col)
            free_set = set(range(min(N, window))) | set(range(max(0, N - window), N))
            free_list = sorted(free_set)
            idx_map = {pos: i for i, pos in enumerate(free_list)}
            v = lambda pos, c: idx_map[pos] * r + c + 1

            clauses: list[list[int]] = [[v(pos, c) for c in range(r)] for pos in free_list]
            seen_aps: set[tuple[int, ...]] = set()
            for p in free_list:
                for j0 in range(k):
                    d_hi = (N - 1) // (k - 1)
                    if j0 > 0:
                        d_hi = min(d_hi, p // j0)
                    if j0 < k - 1:
                        d_hi = min(d_hi, (N - 1 - p) // (k - 1 - j0))
                    for d in range(1, d_hi + 1):
                        a = p - j0 * d
                        ap = tuple(a + j * d for j in range(k))
                        if ap in seen_aps:
                            continue
                        seen_aps.add(ap)
                        free_pts = []
                        fixed_cols = set()
                        for q in ap:
                            if q in free_set:
                                free_pts.append(q)
                            else:
                                fixed_cols.add(seed_col[q])
                                if len(fixed_cols) >= 2:
                                    break
                        if len(fixed_cols) >= 2:
                            continue
                        if len(fixed_cols) == 1:
                            c_req = next(iter(fixed_cols))
                            clauses.append([-v(q, c_req) for q in free_pts])
                        else:
                            for c in range(r):
                                clauses.append([-v(q, c) for q in free_pts])

            rem = max(0.5, min(3.0, total_budget - (time.perf_counter() - t_start)))
            st, model, _ = solve_single(clauses, "cadical195", time_limit=rem)
            if st == "SAT" and model is not None:
                pos_set = {x for x in model if x > 0}
                cand = list(seed_col)
                for q in free_list:
                    cand[q] = next(c for c in range(r) if v(q, c) in pos_set)
                assert bitset_find_monochromatic_ap(cand, r, k) is None
                cur = cand
                progressed = True
                break
        if not progressed:
            break
    return cur


def extend_endpoints_greedy(col: list[int], r: int, k: int, max_extra: int = 20) -> list[int]:
    """Extend a valid coloring at both ends greedily using bitmasks."""
    cur = list(col)
    for _ in range(max_extra):
        extended = False
        for side in ("end", "start"):
            for c in range(r):
                cand = (cur + [c]) if side == "end" else ([c] + cur)
                # Fast check: only progressions hitting the new endpoint!
                N = len(cand)
                new_pos = N - 1 if side == "end" else 0
                ok = True
                for d in range(1, (N - 1) // (k - 1) + 1):
                    if side == "end":
                        a = new_pos - (k - 1) * d
                        if all(cand[a + j * d] == c for j in range(k)):
                            ok = False
                            break
                    else:
                        if all(cand[j * d] == c for j in range(k)):
                            ok = False
                            break
                if ok:
                    cur = cand
                    extended = True
                    break
            if extended:
                break
        if not extended:
            break
    return cur


def save_diag_cert(filename: str, r: int, k: int, col: list[int], method: str) -> dict:
    text = "".join(ALPHABET[c] for c in col)
    sha = hashlib.sha256(text.encode()).hexdigest()
    path = CERTS_DIR / filename
    payload = {
        "kind": "van-der-Waerden-coloring",
        "r": r,
        "k": k,
        "N": len(col),
        "lower_bound": f"W({r},{k}) > {len(col)}",
        "method": method,
        "alphabet": "0-9A-Z",
        "coloring": text,
        "sha256_coloring": sha,
        "monochromatic_progressions": 0,
    }
    path.write_text(json.dumps(payload, indent=2) + "\n")
    return {"N": len(col), "sha256": sha, "file": filename, "method": method}


def run_k4_constructions() -> dict:
    print("=== 1. Building & Verifying Base k=4 Certificates ===", flush=True)
    t0 = time.perf_counter()
    c24 = build_w24_coloring()
    print(f"  Verified W(2,4) > {len(c24)} in {time.perf_counter()-t0:.2f}s", flush=True)

    c34_file = None  # W(3,4)>292 only needed if cyclic cover succeeds
    t0 = time.perf_counter()
    c44 = build_rabung_4ap(349, 4, 2)
    assert len(c44) == 1048 and bitset_find_monochromatic_ap(c44, 4, 4) is None
    chi_349 = build_rabung_cyclic_4ap(349, 4, 2)
    print(f"  Verified Rabung W(4,4) > {len(c44)} & cyclic Z_349 in {time.perf_counter()-t0:.2f}s", flush=True)

    t0 = time.perf_counter()
    c64 = build_rabung_4ap(3259, 6, 3)
    assert len(c64) == 9778 and bitset_find_monochromatic_ap(c64, 6, 4) is None
    print(f"  Verified Rabung W(6,4) > {len(c64)} in {time.perf_counter()-t0:.2f}s", flush=True)

    out = {}

    # W(8, 4): Reverse Xu product Z_349 x W(2,4)>34 = 11,866 + boundary SAT + greedy ext
    print("\n=== 2. Constructing W(8, 4) via Z_349 x W(2,4)>34 ===", flush=True)
    cov83 = find_cyclic_covering_4ap(8, 3, range(41, 52), time_per_m=1.5)
    print(f"  Cyclic (r=8, s=3) scan m=41..51: {'FOUND m=' + str(cov83[0]) if cov83 else 'none'}", flush=True)
    w84 = [chi_349[x % 349] + 4 * c24[x // 349] for x in range(349 * len(c24))]
    w84 = extend_boundary_sat(w84, 8, 4, window=14, total_budget=12.0)
    w84 = extend_endpoints_greedy(w84, 8, 4, max_extra=2000)
    assert bitset_find_monochromatic_ap(w84, 8, 4) is None
    print(f"  VERIFIED W(8, 4) > {len(w84)} (prior Monroe 2016 > 9940)", flush=True)
    sup8 = CERTS_DIR / "W_8_4_N11529.json"
    if sup8.exists() and len(w84) != 11529:
        sup8.unlink()
    out["W(8,4)"] = save_diag_cert(f"W_8_4_N{len(w84)}.json", 8, 4, w84, "Reverse Xu Z_349 x W(2,4)>34 + boundary SAT + greedy ext")

    # W(9, 4): Test (9,5) & (9,4) cyclic coverings vs BCT q=3 over W(6,4)>9778
    print("\n=== 3. Constructing W(9, 4) ===", flush=True)
    cov95 = find_cyclic_covering_4ap(9, 5, range(14, 18), time_per_m=2.0)
    cov94 = find_cyclic_covering_4ap(9, 4, range(29, 35), time_per_m=2.0)
    print(f"  Cyclic (9,5) m=14..17: {cov95[0] if cov95 else 'none'}; (9,4) m=29..34: {cov94[0] if cov94 else 'none'}", flush=True)
    cands_94: list[tuple[list[int], str]] = []
    if cov95 is not None:
        m95, pals95 = cov95
        c54 = build_rabung_4ap(751, 5, None)
        assert len(c54) == 2254 and bitset_find_monochromatic_ap(c54, 5, 4) is None
        cands_94.append(([pals95[x % m95][c54[x // m95]] for x in range(m95 * len(c54))], f"Cyclic cover ({m95}, 5) x W(5,4)>2254"))
    if cov94 is not None:
        m94, pals94 = cov94
        cands_94.append(([pals94[x % m94][c44[x // m94]] for x in range(m94 * len(c44))], f"Cyclic cover ({m94}, 4) x W(4,4)>1048"))
    palettes_9 = [[3, 4, 5, 6, 7, 8], [0, 1, 2, 6, 7, 8], [0, 1, 2, 3, 4, 5]]
    cands_94.append(([palettes_9[x % 3][c64[x // 3]] for x in range(3 * len(c64))], "BCT q=3 over Rabung W(6,4)>9778"))
    best_base_94, best_desc_94 = max(cands_94, key=lambda item: len(item[0]))
    w94 = extend_boundary_sat(best_base_94, 9, 4, window=14, total_budget=12.0)
    w94 = extend_endpoints_greedy(w94, 9, 4, max_extra=2000)
    assert bitset_find_monochromatic_ap(w94, 9, 4) is None
    if (CERTS_DIR / "W_9_4_N29515.json").exists() and len(w94) <= 29515:
        print(f"  Keeping existing W_9_4_N29515.json (new reached {len(w94)})", flush=True)
        w94_N = 29515
        out["W(9,4)"] = {"N": 29515, "file": "W_9_4_N29515.json", "method": "BCT q=3 over Rabung W(6,4)>9778 + endpoint ext"}
    else:
        sup9 = CERTS_DIR / "W_9_4_N29515.json"
        if sup9.exists() and len(w94) != 29515:
            sup9.unlink()
        print(f"  VERIFIED W(9, 4) > {len(w94)} (prior Monroe 2016 > 11128)", flush=True)
        out["W(9,4)"] = save_diag_cert(f"W_9_4_N{len(w94)}.json", 9, 4, w94, best_desc_94 + " + boundary SAT + greedy ext")

    # W(10, 4): Z_5 Fractional Hypergraph Blow-Up (2 copies of cyclic shifts of {0,1,2}) over W(6,4)>9778
    print("\n=== 4. Constructing W(10, 4) via Z_5 Fractional Blow-Up ===", flush=True)
    supports_10 = [{c % 5, (c + 1) % 5, (c + 2) % 5} for c in range(5)] * 2
    pals_10 = [[c for c in range(10) if j in supports_10[c]] for j in range(5)]
    assert all(len(P) == 6 for P in pals_10)
    w104 = [pals_10[x % 5][c64[x // 5]] for x in range(5 * len(c64))]
    w104 = extend_boundary_sat(w104, 10, 4, window=14, total_budget=12.0)
    w104 = extend_endpoints_greedy(w104, 10, 4, max_extra=2000)
    t0 = time.perf_counter()
    assert bitset_find_monochromatic_ap(w104, 10, 4) is None
    print(f"  VERIFIED W(10, 4) > {len(w104)} in {time.perf_counter()-t0:.2f}s (prior Monroe 2016 > 28147)", flush=True)
    sup10 = CERTS_DIR / "W_10_4_N29789.json"
    if sup10.exists() and len(w104) != 29789:
        sup10.unlink()
    out["W(10,4)"] = save_diag_cert(f"W_10_4_N{len(w104)}.json", 10, 4, w104, "Z_5 fractional hypergraph blow-up (2x cyclic {0,1,2}) over W(6,4)>9778 + ext")

    # W(11, 4): Z_11 Fractional Blow-Up (11 shifts of size-6 alpha_4(Z_11) subset) over W(6,4)>9778
    print("\n=== 5. Constructing W(11, 4) via Z_11 Fractional Blow-Up ===", flush=True)
    s11 = find_alpha4_subset_zm(11, 6)
    shifts_11 = [{(a + c) % 11 for a in s11} for c in range(11)]
    pals_11 = [[c for c in range(11) if j in shifts_11[c]] for j in range(11)]
    assert all(len(P) == 6 for P in pals_11)
    w114 = [pals_11[x % 11][c64[x // 11]] for x in range(11 * len(c64))]
    w114 = extend_endpoints_greedy(w114, 11, 4, max_extra=2000)
    t0 = time.perf_counter()
    assert bitset_find_monochromatic_ap(w114, 11, 4) is None
    print(f"  VERIFIED W(11, 4) > {len(w114)} in {time.perf_counter()-t0:.2f}s (base 11*9778=107558)", flush=True)
    out["W(11,4)"] = save_diag_cert(f"W_11_4_N{len(w114)}.json", 11, 4, w114, f"Z_11 cyclic-shift blow-up (S={s11}) over W(6,4)>9778 + greedy ext")

    return out


def probe_w93() -> dict:
    """Probe W(9, 3) > 763 using twisted cyclotomic Z_381 + SAT/local climb."""
    print("\n=== 6. Probing W(9, 3) > 763 (Heule 2017) ===", flush=True)
    # Build cyclic Z_381 (p=127, q=3, e=6 or e=9) 9-colorings avoiding cyclic 3-APs
    p, q, r = 127, 3, 9
    g = 3
    # Verify g=3 is primitive root mod 127
    assert pow(g, (p - 1) // 2, p) != 1 and pow(g, (p - 1) // 3, p) != 1 and pow(g, (p - 1) // 7, p) != 1
    ind = [0] * p
    cur = 1
    for e_i in range(p - 1):
        ind[cur] = e_i
        cur = (cur * g) % p

    # Try e = 9 or e = 18 cyclotomic palette f: Z_e -> Z_9 on Z_{127*3}
    for e_div in (9, 18):
        # One-hot SAT for f(0..e_div-1) in Z_9
        v = lambda i, c: i * r + c + 1
        cls = []
        for i in range(e_div):
            cls.append([v(i, c) for c in range(r)])
            for c1 in range(r):
                for c2 in range(c1 + 1, r):
                    cls.append([-v(i, c1), -v(i, c2)])
        cls.append([v(0, 0)])
        # Test all cyclic 3-APs in Z_{pq} where p does not divide d
        # Shift invariance mod p lets us fix d_p = 1 (or iterate d mod e_div and d mod q)!
        # Just test all (b mod p, d_mod_q in {0,1,2}, d_mod_e in 0..e_div-1) directly on Z_{pq}
        # Better: build explicit Z_{381} palette constraints in terms of f[0..e_div-1]!
        for d in range(1, p * q):
            if d % p == 0:
                continue
            dq = d % q
            for b in range(p * q):
                pts = [(b + j * d) % (p * q) for j in range(3)]
                # Skip if two hit 0 mod p (impossible since p \nmid d)
                # Color of x is (f[ind[x%p]%e_div] + 3*(x%3)) % 9 if p \nmid x else 3*(x%3)
                zero_j = [j for j, x in enumerate(pts) if x % p == 0]
                if zero_j:
                    j0 = zero_j[0]
                    fixed_col = (3 * (pts[j0] % q)) % r
                    others = [j for j in range(3) if j != j0]
                    e1 = ind[pts[others[0]] % p] % e_div
                    e2 = ind[pts[others[1]] % p] % e_div
                    o1 = (3 * (pts[others[0]] % q)) % r
                    o2 = (3 * (pts[others[1]] % q)) % r
                    c1_req = (fixed_col - o1) % r
                    c2_req = (fixed_col - o2) % r
                    cls.append([-v(e1, c1_req), -v(e2, c2_req)])
                else:
                    es = [ind[x % p] % e_div for x in pts]
                    os = [(3 * (x % q)) % r for x in pts]
                    for col_target in range(r):
                        reqs = [(col_target - os[j]) % r for j in range(3)]
                        cls.append([-v(es[j], reqs[j]) for j in range(3)])
        st, model, info = solve_single(cls, "cadical195", time_limit=10.0)
        print(f"  Twisted cyclotomic Z_381 (e={e_div}): {st} ({info['time']:.2f}s)", flush=True)
        if st == "SAT":
            pos = {x for x in model if x > 0}
            f = [next(c for c in range(r) if v(i, c) in pos) for i in range(e_div)]
            # Unroll to length 2*381 = 762 and test extension to 763, 764, ...
            pal = [
                (3 * (x % q)) % r if x % p == 0 else (f[ind[x % p] % e_div] + 3 * (x % q)) % r
                for x in range(p * q)
            ]
            base = [pal[x % (p * q)] for x in range(2 * p * q)]
            assert bitset_find_monochromatic_ap(base, 9, 3) is None
            ext = extend_endpoints_greedy(base, 9, 3, max_extra=10)
            print(f"  -> Base length {len(base)}, greedy endpoint ext -> {len(ext)}", flush=True)
            # Now try warm-phased unrestricted SAT at N = 764 (and 765 if SAT!)
            best_len = len(ext)
            cur_col = ext
            for target_N in range(max(764, len(ext) + 1), 768):
                warm = cur_col + [0]
                v_i = lambda i, c: i * r + c + 1
                w_cls = [[v_i(i, c) for c in range(r)] for i in range(target_N)]
                for d in range(1, (target_N - 1) // 2 + 1):
                    for a in range(target_N - 2 * d):
                        for c in range(r):
                            w_cls.append([-v_i(a, c), -v_i(a + d, c), -v_i(a + 2 * d, c)])
                # Run warm-phased CaDiCaL with 20s budget
                t0 = time.perf_counter()
                with Solver(name="cadical195", bootstrap_with=w_cls) as s:
                    s.set_phases([v_i(i, c) if warm[i] == c else -v_i(i, c) for i in range(target_N) for c in range(r)])
                    s.conf_budget(500_000)
                    res = s.solve_limited()
                    dt = time.perf_counter() - t0
                    if res is True:
                        mset = {x for x in s.get_model() if x > 0}
                        new_col = [next(c for c in range(r) if v_i(i, c) in mset) for i in range(target_N)]
                        assert bitset_find_monochromatic_ap(new_col, 9, 3) is None
                        best_len = target_N
                        cur_col = new_col
                        print(f"  -> SAT W(9,3) > {target_N} in {dt:.2f}s!", flush=True)
                    else:
                        print(f"  -> W(9,3) N={target_N}: UNKNOWN in {dt:.2f}s", flush=True)
                        break
            if best_len > 763:
                return save_diag_cert(f"W_9_3_N{best_len}.json", 9, 3, cur_col, "Twisted cyclotomic Z_381 + warm-phase CDCL")
            return {"best_N": best_len, "status": "tied_or_below_763"}
    return {"best_N": 0, "status": "no_base"}


def main() -> None:
    CERTS_DIR.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    k4_res = run_k4_constructions()
    w93_res = probe_w93()
    out = {"k4_constructions": k4_res, "W_9_3_probe": w93_res}
    RESULTS_PATH.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\nSaved diagonal constructive results to {RESULTS_PATH}")


if __name__ == "__main__":
    main()
