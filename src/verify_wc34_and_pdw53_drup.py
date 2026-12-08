#!/usr/bin/env python3
"""Standalone pure-Python stdlib verifier for:
  (A) Exact injective cyclic van der Waerden number W_c(3, 4) = 75
      via W_c(3, 4) > 74, exhaustive Aff(1, Z_25) orbit collapse (500 -> 1),
      explicit Aff(1, Z_25) -> Aff(1, Z_75) coset lift, and 2WL DRUP on M = 75.
  (B) Exact odd palindromic van der Waerden threshold pdw_odd(5, 3) = 67
      via pdw_odd(5, 3) > 65 (N = 65 witness) and 2WL DRUP on midpoint-isolated N = 67.
"""
from __future__ import annotations

import json
import lzma
import math
import pathlib
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"


def _to_idx(lit: int) -> int:
    return (lit << 1) if lit > 0 else ((-lit) << 1) | 1


def verify_drup_2wl(clauses: list[list[int]], drup_lines: list[str], nvars: int) -> dict[str, int]:
    """Verify a DRUP UNSAT proof from scratch using a 2-Watched-Literal BCP engine."""
    val = [0] * (2 * nvars + 2)
    trail: list[int] = []
    qhead = 0
    watches: list[list[int]] = [[] for _ in range(2 * nvars + 2)]
    clause_lits: list[list[int] | None] = []
    canon_map: dict[tuple[int, ...], list[int]] = {}
    level0_unsat = False

    def enqueue_lit_idx(k: int) -> bool:
        nonlocal level0_unsat
        cur = val[k]
        if cur == 1:
            return True
        if cur == -1:
            return False
        val[k] = 1
        val[k ^ 1] = -1
        trail.append(k)
        return True

    def propagate() -> bool:
        nonlocal qhead
        while qhead < len(trail):
            neg_k = trail[qhead] ^ 1
            qhead += 1
            wl = watches[neg_k]
            i = 0
            n = len(wl)
            while i < n:
                cid = wl[i]
                lits = clause_lits[cid]
                if lits is None:
                    wl[i] = wl[n - 1]
                    wl.pop()
                    n -= 1
                    continue
                if lits[0] == neg_k:
                    lits[0], lits[1] = lits[1], lits[0]
                first = lits[0]
                if val[first] == 1:
                    i += 1
                    continue
                found = False
                for j in range(2, len(lits)):
                    lj = lits[j]
                    if val[lj] != -1:
                        lits[1], lits[j] = lj, neg_k
                        watches[lj].append(cid)
                        wl[i] = wl[n - 1]
                        wl.pop()
                        n -= 1
                        found = True
                        break
                if found:
                    continue
                if val[first] == -1:
                    return False
                if not enqueue_lit_idx(first):
                    return False
                i += 1
        return True

    def add_permanent_clause(raw: list[int]) -> None:
        nonlocal level0_unsat
        seen_set = set(raw)
        if any((-x) in seen_set for x in seen_set):
            return
        canon = tuple(sorted(seen_set))
        idxs = [_to_idx(x) for x in canon]
        for k in idxs:
            if val[k] == 1:
                return
        unassigned = [k for k in idxs if val[k] == 0]
        if not unassigned:
            level0_unsat = True
            return
        if len(unassigned) == 1:
            if not enqueue_lit_idx(unassigned[0]) or not propagate():
                level0_unsat = True
            return
        falsified = [k for k in idxs if val[k] == -1]
        ordered = unassigned + falsified
        cid = len(clause_lits)
        clause_lits.append(ordered)
        watches[ordered[0]].append(cid)
        watches[ordered[1]].append(cid)
        canon_map.setdefault(canon, []).append(cid)

    for c in clauses:
        add_permanent_clause(c)
        if level0_unsat:
            break

    derived = 0
    deleted = 0
    empty_seen = False
    for line in drup_lines:
        s = line.strip()
        if not s:
            continue
        is_del = s.startswith("d ")
        if is_del:
            toks = s[2:].split()
        else:
            toks = s.split()
        assert toks and toks[-1] == "0", f"Malformed DRUP line: {s[:80]}"
        lits = [int(t) for t in toks[:-1]]
        if is_del:
            canon = tuple(sorted(set(lits)))
            cids = canon_map.get(canon)
            if cids:
                cid = cids.pop()
                clause_lits[cid] = None
                deleted += 1
            continue

        if level0_unsat:
            if not lits:
                empty_seen = True
                break
            derived += 1
            continue

        if not lits:
            if propagate():
                raise AssertionError("Empty clause is NOT RUP at level 0!")
            empty_seen = True
            derived += 1
            break

        seen_set = set(lits)
        if any((-x) in seen_set for x in seen_set):
            derived += 1
            continue
        canon = tuple(sorted(seen_set))
        base_mark = len(trail)
        base_qhead = qhead
        conflict = False
        already_sat = False
        for x in canon:
            k_pos = _to_idx(x)
            if val[k_pos] == 1:
                already_sat = True
                conflict = True
                break
            k_neg = k_pos ^ 1
            if val[k_neg] == 0:
                if not enqueue_lit_idx(k_neg):
                    conflict = True
                    break
        if not conflict:
            if not propagate():
                conflict = True

        while len(trail) > base_mark:
            k = trail.pop()
            val[k] = 0
            val[k ^ 1] = 0
        qhead = base_qhead

        if not conflict:
            raise AssertionError(f"Derived clause failed RUP check: {lits}")
        if not already_sat:
            add_permanent_clause(list(canon))
        derived += 1

    assert empty_seen, "DRUP proof never derived the empty clause!"
    return {"derived": derived, "deleted": deleted}


def verify_cyclic_injective_no_3ap(col: list[int]) -> int:
    M = len(col)
    seen: set[tuple[int, int, int]] = set()
    bad = 0
    for d in range(1, M):
        for b in range(M):
            raw = [b, (b + d) % M, (b + 2 * d) % M]
            if len(set(raw)) < 3:
                continue
            pts = tuple(sorted(raw))
            if pts in seen:
                continue
            seen.add(pts)
            if col[pts[0]] == col[pts[1]] == col[pts[2]]:
                bad += 1
    return bad


def verify_z25_affine_orbit_exhaustion() -> tuple[tuple[int, ...], int]:
    """Exhaustively prove Z_25 has 0 injective 3-AP-free subsets of size >= 8 and 500 of size 7 in 1 Aff-orbit."""
    M = 25
    triples_ending_at: list[list[int]] = [[] for _ in range(M)]
    for d in range(1, M):
        for b in range(M):
            pts = [b, (b + d) % M, (b + 2 * d) % M]
            if len(set(pts)) == 3:
                s = sorted(pts)
                triples_ending_at[s[2]].append((1 << s[0]) | (1 << s[1]))
    # Deduplicate pair masks per max vertex
    triples_ending_at = [list(set(ms)) for ms in triples_ending_at]

    sols7: list[int] = []
    size8_count = 0

    def dfs(pos: int, mask: int, sz: int) -> None:
        nonlocal size8_count
        if sz == 7:
            sols7.append(mask)
            # Check if any extension pos..M-1 preserves 3-AP-freeness
            for nxt in range(pos, M):
                if not any((mask & m) == m for m in triples_ending_at[nxt]):
                    size8_count += 1
            return
        if pos == M or sz + (M - pos) < 7:
            return
        if not any((mask & m) == m for m in triples_ending_at[pos]):
            dfs(pos + 1, mask | (1 << pos), sz + 1)
        dfs(pos + 1, mask, sz)

    dfs(0, 0, 0)
    assert size8_count == 0, f"Found {size8_count} size-8 3-AP-free subsets of Z_25!"
    assert len(sols7) == 500, f"Expected 500 size-7 subsets in Z_25, got {len(sols7)}"

    units25 = [u for u in range(1, M) if math.gcd(u, M) == 1]
    orbits = set()
    for mask in sols7:
        pts = [i for i in range(M) if (mask >> i) & 1]
        canon = min(tuple(sorted((u * x + t) % M for x in pts)) for u in units25 for t in range(M))
        orbits.add(canon)
    assert len(orbits) == 1, f"Expected 1 Aff(1, Z_25) orbit, got {len(orbits)}"
    rep = next(iter(orbits))
    assert rep == (0, 1, 3, 4, 9, 10, 12), f"Unexpected canonical orbit {rep}"

    # Verify every (u, t) in Aff(1, Z_25) lifts explicitly to (U, 3*t) in Aff(1, Z_75) on coset 3*Z_25
    for u in units25:
        lifts = [u + 25 * k for k in range(3) if math.gcd(u + 25 * k, 75) == 1]
        assert lifts, f"No coprime lift to Z_75 for u={u}"
        U = lifts[0]
        for t in range(M):
            for j in range(M):
                assert (U * (3 * j) + 3 * t) % 75 == 3 * ((u * j + t) % 25)
    return rep, len(sols7)


def build_wc34_m75_pure3s0_cnf() -> tuple[list[list[int]], int]:
    M, r, k = 75, 4, 3
    S0 = {0, 1, 3, 4, 9, 10, 12}
    v = lambda pos, c: pos * r + c + 1
    cls: list[list[int]] = []
    for pos in range(M):
        cls.append([v(pos, c) for c in range(r)])
        for c1 in range(r):
            for c2 in range(c1 + 1, r):
                cls.append([-v(pos, c1), -v(pos, c2)])
    seen: set[tuple[int, ...]] = set()
    for d in range(1, M):
        for b in range(M):
            raw = [(b + j * d) % M for j in range(k)]
            if len(set(raw)) == k:
                pts = tuple(sorted(raw))
                if pts not in seen:
                    seen.add(pts)
                    for c in range(r):
                        cls.append([-v(x, c) for x in pts])
    for j in range(25):
        cls.append([v(3 * j, 0)] if j in S0 else [-v(3 * j, 0)])
    rem0 = [3 * j for j in range(25) if j not in S0]
    cls.append([v(rem0[0], 1)])
    return cls, M * r


def build_pdw_5_3_odd_n67_cnf() -> tuple[list[list[int]], int]:
    r, N = 5, 67
    M, rc = N // 2, r - 1
    vv = lambda q, c: q * rc + c + 1
    cls: list[list[int]] = []
    for q in range(M):
        cls.append([vv(q, c) for c in range(rc)])
        for c1 in range(rc):
            for c2 in range(c1 + 1, rc):
                cls.append([-vv(q, c1), -vv(q, c2)])
    rep = lambda p: min(p, N - 1 - p)
    seen: set[tuple[int, ...]] = set()
    for d in range(1, (N - 1) // 2 + 1):
        for a in range(N - 2 * d):
            pts = [a, a + d, a + 2 * d]
            if M in pts:
                continue
            qs = tuple(sorted({rep(p) for p in pts}))
            if qs not in seen:
                seen.add(qs)
                for c in range(rc):
                    cls.append([-vv(q, c) for q in qs])
    cls.append([vv(M - 1, 0)])
    return cls, M * rc


def main() -> int:
    t0 = time.perf_counter()

    # (A) W_c(3, 4) = 75
    ksum_data = json.loads((ROOT / "certificates/ksum34_period37.json").read_text("utf-8"))
    pal37 = [int(ch) for ch in ksum_data["palette"]]
    col74 = pal37 * 2
    assert len(col74) == 74 and verify_cyclic_injective_no_3ap(col74) == 0
    rep, n_sols = verify_z25_affine_orbit_exhaustion()
    cls_wc, nv_wc = build_wc34_m75_pure3s0_cnf()
    assert nv_wc == 300 and len(cls_wc) == 11451
    drup_wc = lzma.decompress((ROOT / "drup/Wc_3_4_M75_pure3S0.drup.xz").read_bytes()).decode("ascii").splitlines()
    st_wc = verify_drup_2wl(cls_wc, drup_wc, nv_wc)
    print(f"[OK] Exact W_c(3, 4) = 75 verified: M=74 SAT (2xZ_37), Z_25 {n_sols}->1 orbit {rep}, 2WL DRUP ({st_wc['derived']} derived, {st_wc['deleted']} deleted)")

    # (B) pdw_odd(5, 3) = 67
    pdw65_data = json.loads((ROOT / "certificates/pdw_5_3_odd_N65.json").read_text("utf-8"))
    col65 = [ALPHABET.index(ch) for ch in pdw65_data["coloring"]]
    assert len(col65) == 65 and col65 == col65[::-1]
    for d in range(1, 33):
        for a in range(65 - 2 * d):
            assert not (col65[a] == col65[a + d] == col65[a + 2 * d])
    cls_pdw, nv_pdw = build_pdw_5_3_odd_n67_cnf()
    drup_pdw = lzma.decompress((ROOT / "drup/pdw_5_3_odd_N67.drup.xz").read_bytes()).decode("ascii").splitlines()
    st_pdw = verify_drup_2wl(cls_pdw, drup_pdw, nv_pdw)
    print(f"[OK] Exact pdw_odd(5, 3) = 67 verified: N=65 pal witness valid, N=67 midpoint-isolated 2WL DRUP ({st_pdw['derived']} derived, {st_pdw['deleted']} deleted)")
    print(f"ALL DRUP PROOFS & EXACT THRESHOLDS VERIFIED in {time.perf_counter()-t0:.2f}s.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
