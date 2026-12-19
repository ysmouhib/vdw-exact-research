#!/usr/bin/env python3
"""Pure-stdlib zero-float verifier for Section 6: bounded-difference collapse, base-t symmetry collapse, and R2 Rado witnesses."""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"


def verify_rup_lines(orig_clauses: list[list[int]], proof_lines: list[str]) -> tuple[bool, int]:
    """Standalone direct-indexed 2-Watched-Literal (2WL) RUP/DRUP verifier with root-level BCP."""
    parsed_proof: list[tuple[bool, list[int]]] = []
    max_v = 0
    for cl in orig_clauses:
        for l in cl:
            av = l if l > 0 else -l
            if av > max_v:
                max_v = av
    for line in proof_lines:
        s = line.strip()
        if not s or s.startswith("c"):
            continue
        toks = s.split()
        is_del = toks[0] == "d"
        lits = [int(x) for x in (toks[1:] if is_del else toks) if x != "0"]
        for l in lits:
            av = l if l > 0 else -l
            if av > max_v:
                max_v = av
        parsed_proof.append((is_del, lits))

    off = max_v + 1
    arr_len = 2 * max_v + 3
    val = [0] * arr_len
    watches: list[list[int]] = [[] for _ in range(arr_len)]
    clauses_db: list[list[int] | None] = []
    key_to_cids: dict[tuple[int, ...], list[int]] = {}
    root_unsat = False

    def root_propagate(start_lit: int) -> None:
        nonlocal root_unsat
        if root_unsat:
            return
        cur_s = val[off + start_lit]
        if cur_s == -1:
            root_unsat = True
            return
        if cur_s == 1:
            return
        val[off + start_lit] = 1
        val[off - start_lit] = -1
        rqueue = [start_lit]
        rhead = 0
        while rhead < len(rqueue):
            p = rqueue[rhead]
            rhead += 1
            ws = watches[off - p]
            if not ws:
                continue
            w_keep = 0
            idx = 0
            n_ws = len(ws)
            while idx < n_ws:
                cid = ws[idx]
                idx += 1
                c = clauses_db[cid]
                if c is None:
                    continue
                if c[0] == -p:
                    c[0], c[1] = c[1], c[0]
                first = c[0]
                fv = val[off + first]
                if fv == 1:
                    ws[w_keep] = cid
                    w_keep += 1
                    continue
                moved = False
                for k in range(2, len(c)):
                    lk = c[k]
                    if val[off + lk] != -1:
                        c[1], c[k] = lk, c[1]
                        watches[off + lk].append(cid)
                        moved = True
                        break
                if moved:
                    continue
                ws[w_keep] = cid
                w_keep += 1
                if fv == -1:
                    while idx < n_ws:
                        ws[w_keep] = ws[idx]
                        w_keep += 1
                        idx += 1
                    del ws[w_keep:]
                    root_unsat = True
                    return
                val[off + first] = 1
                val[off - first] = -1
                rqueue.append(first)
            del ws[w_keep:]

    def add_clause(lits_seq: list[int]) -> None:
        nonlocal root_unsat
        s = set(lits_seq)
        for l in s:
            if -l in s:
                return
        key = tuple(sorted(s))
        cid = len(clauses_db)
        key_to_cids.setdefault(key, []).append(cid)
        if root_unsat:
            clauses_db.append(list(key))
            return
        for l in key:
            if val[off + l] == 1:
                clauses_db.append(list(key))
                return
        unass = [l for l in key if val[off + l] == 0]
        if len(unass) == 0:
            clauses_db.append(list(key))
            root_unsat = True
            return
        if len(unass) == 1:
            clauses_db.append(unass)
            root_propagate(unass[0])
            return
        false_lits = [l for l in key if val[off + l] == -1]
        c = unass + false_lits
        clauses_db.append(c)
        watches[off + c[0]].append(cid)
        watches[off + c[1]].append(cid)

    def del_clause(lits_seq: list[int]) -> None:
        s = set(lits_seq)
        for l in s:
            if -l in s:
                return
        key = tuple(sorted(s))
        cids = key_to_cids.get(key)
        if not cids:
            return
        cid = cids.pop()
        if not cids:
            del key_to_cids[key]
        clauses_db[cid] = None

    for cl in orig_clauses:
        add_clause(cl)

    def check_rup(lits: list[int]) -> bool:
        if root_unsat:
            return True
        n_l = len(lits)
        for i in range(n_l):
            li = lits[i]
            for j in range(i + 1, n_l):
                if li == -lits[j]:
                    return True
        trail: list[int] = []
        for l in lits:
            cur = val[off - l]
            if cur == -1:
                for ql in trail:
                    val[off + ql] = 0
                    val[off - ql] = 0
                return True
            if cur == 0:
                val[off - l] = 1
                val[off + l] = -1
                trail.append(-l)

        q_head = 0
        while q_head < len(trail):
            p = trail[q_head]
            q_head += 1
            neg_p = -p
            ws = watches[off + neg_p]
            if not ws:
                continue
            w_keep = 0
            idx = 0
            n_ws = len(ws)
            while idx < n_ws:
                cid = ws[idx]
                idx += 1
                c = clauses_db[cid]
                if c is None:
                    continue
                if c[0] == neg_p:
                    c[0], c[1] = c[1], c[0]
                first = c[0]
                fv = val[off + first]
                if fv == 1:
                    ws[w_keep] = cid
                    w_keep += 1
                    continue
                moved = False
                for k in range(2, len(c)):
                    lk = c[k]
                    if val[off + lk] != -1:
                        c[1], c[k] = lk, c[1]
                        watches[off + lk].append(cid)
                        moved = True
                        break
                if moved:
                    continue
                ws[w_keep] = cid
                w_keep += 1
                if fv == -1:
                    while idx < n_ws:
                        ws[w_keep] = ws[idx]
                        w_keep += 1
                        idx += 1
                    del ws[w_keep:]
                    for ql in trail:
                        val[off + ql] = 0
                        val[off - ql] = 0
                    return True
                val[off + first] = 1
                val[off - first] = -1
                trail.append(first)
            del ws[w_keep:]
        for ql in trail:
            val[off + ql] = 0
            val[off - ql] = 0
        return False

    n_add = 0
    derived_empty = False
    for is_del, lits in parsed_proof:
        if is_del:
            del_clause(lits)
        else:
            if not check_rup(lits):
                return False, n_add
            add_clause(lits)
            n_add += 1
            if len(lits) == 0:
                derived_empty = True
                break
    return derived_empty, n_add


def check_periodic_ap_free(pal: str, k: int, K: int) -> None:
    m = len(pal)
    assert m > K
    for d in range(1, K + 1):
        for a in range(m):
            cols = {pal[(a + j * d) % m] for j in range(k)}
            assert len(cols) > 1, f"Monochromatic cyclic {k}-AP at a={a}, d={d} mod {m}"


def check_g2_0134_bracket_break() -> None:
    c = json.loads((CERT_DIR / "CERT_G2_0134_BRACKET_BREAK.json").read_text(encoding="utf-8"))
    S = tuple(c["pattern"])
    assert S == (0, 1, 3, 4)

    # 1. Verify period-8 witness avoids K <= 7
    p8 = c["periodic_K7_period8"]
    assert len(p8) == 8
    for d in range(1, 8):
        for a in range(8):
            assert len({p8[(a + s * d) % 8] for s in S}) > 1

    # 2. Verify N=40 unrestricted witness and N=52 K=8 witness
    def check_w(w: str, K: int | None) -> None:
        N = len(w)
        maxd = (N - 1) // 4 if K is None else min(K, (N - 1) // 4)
        for d in range(1, maxd + 1):
            for a in range(N - 4 * d):
                assert len({w[a + s * d] for s in S}) > 1

    check_w(c["witness_unrestricted_N40"], None)
    check_w(c["witness_bracket_K8_N52"], 8)

    # 3. Verify 2WL DRUP proofs at N=41 (unrestricted) and N=53 (K=8)
    for N, K, key in [(41, None, "drup_unrestricted_N41"), (53, 8, "drup_bracket_K8_N53")]:
        maxd = (N - 1) // 4 if K is None else min(K, (N - 1) // 4)
        cls = []
        for d in range(1, maxd + 1):
            for a in range(1, N - 4 * d + 1):
                pts = [a + s * d for s in S]
                cls.append(pts)
                cls.append([-p for p in pts])
        cls.append([1])
        ok, steps = verify_rup_lines(cls, c[key])
        assert ok, f"DRUP failed for {key}"
    print("  [PASS] G_2({0,1,3,4})=41 < G_2^{[8]}({0,1,3,4})=53 (period-8, N=40/52 witnesses + 2WL DRUPs at 41 & 53)")


def check_base_t_theorems() -> None:
    def digits_base_t(x: int, t: int) -> list[int]:
        if x == 0:
            return [0]
        ds = []
        while x:
            ds.append(x % t)
            x //= t
        return ds

    # Theorem 7: W_{base-t-sum}(t; r) = t(t-1)+1 for t = 2..7
    for t in range(2, 8):
        M = t * (t - 1)
        # Upper bound: {j*(t-1) : 1 <= j <= t} all have digit sum t-1 (for t >= 3; {1,2} for t=2)
        ap = [1, 2] if t == 2 else [j * (t - 1) for j in range(1, t + 1)]
        sums = {sum(digits_base_t(x, t)) for x in ap}
        assert len(sums) == 1 and ap[-1] == M
        # Lower bound: 2-coloring [0..M-1] by s_t(x) >= t-1 avoids all t-APs
        col = [0 if sum(digits_base_t(x, t)) <= t - 2 else 1 for x in range(M)]
        for d in range(1, M):
            for a in range(M - (t - 1) * d):
                assert len({col[a + j * d] for j in range(t)}) > 1

    # Theorem 8: Pandigital t-AP a_j = a_0 + j*d for t = 2..8
    for t in range(2, 9):
        a0 = sum((m + 1) * (t ** m) for m in range(t - 1))
        d = (t ** (t - 1) - 1) // (t - 1)
        for j in range(t):
            aj = a0 + j * d
            ds = digits_base_t(aj, t)
            while len(ds) < t:
                ds.append(0)
            assert sorted(ds) == list(range(t)), f"Not pandigital at t={t}, j={j}: {ds}"
        assert a0 + (t - 1) * d + 1 < 2 * (t ** (t - 1))

    # Special t=4 tighter universal ceiling {6,36,66,96}
    ms4 = [sorted((digits_base_t(x, 4) + [0, 0, 0, 0])[:4]) for x in (6, 36, 66, 96)]
    assert len(set(map(tuple, ms4))) == 1
    # Exact t=3, r=2 lower witness on [0..6]
    w7 = "1010011"
    for d in range(1, 4):
        for a in range(7 - 2 * d):
            assert len({w7[a + j * d] for j in range(3)}) > 1
    print("  [PASS] Base-t sum-type (t=2..7) and pandigital symmetric collapse (t=2..8) verified exactly")


def check_ksum_and_rado_witnesses() -> None:
    cd = CERT_DIR
    for fname, k, K in [
        ("ksum33_K11_period12.json", 3, 11),
        ("ksum34_period37.json", 3, 36),
        ("ksum43_period97.json", 4, 96),
        ("ksum52_K43_period44.json", 5, 43),
        ("ksum62_K225_period226.json", 6, 225),
    ]:
        d = json.loads((cd / fname).read_text(encoding="utf-8"))
        check_periodic_ap_free(d["palette"], k, K)
    # Check R2(z + k*x = (k+1)*y) lower witnesses
    checked_r2 = 0
    for f in sorted(cd.glob("rado_R2_k*.json")):
        d = json.loads(f.read_text(encoding="utf-8"))
        col = d["coloring"]
        N = len(col)
        assert N == d["N"]
        for sh in d["shapes"]:
            p1, p2 = sh[1], sh[2]
            for step in range(1, N):
                if p2 * step >= N:
                    break
                for a in range(N - p2 * step):
                    assert not (col[a] == col[a + p1 * step] == col[a + p2 * step]), f"Mono in {f.name}"
        checked_r2 += 1
    assert checked_r2 == 8
    # Exhaustively verify HJ_sym(3,2) = 4 on T_4^(3) (15 vertices, 2^15 = 32,768 colourings -> 0 corner-free)
    pts4 = [(i, j) for i in range(5) for j in range(5 - i)]
    idx4 = {p: m for m, p in enumerate(pts4)}
    c4 = [
        (idx4[(i, j)], idx4[(i + s, j)], idx4[(i, j + s)])
        for s in range(1, 5)
        for i in range(5 - s)
        for j in range(5 - s - i)
    ]
    for mask in range(1 << 15):
        hit = False
        for u0, u1, u2 in c4:
            b0, b1, b2 = (mask >> u0) & 1, (mask >> u1) & 1, (mask >> u2) & 1
            if b0 == b1 == b2:
                hit = True
                break
        assert hit, f"Unexpected corner-free 2-colouring of T_4^(3): {mask}"
    # Verify closed-form R2 distinct Rado lower witnesses for k = 1..20 + inline 2WL-DRUP proofs at k=4,8,12
    for k in range(1, 21):
        if k % 2 == 1:
            col = [x % 2 if x < 2 * k + 2 else 1 - (x % 2) for x in range(4 * k + 4)]
        elif k % 4 == 2:
            col = [1 if (x % 4 in (0, 3)) else 0 for x in range(4 * k + 4)]
        else:
            col = [1 - (i % 2) for i in range(k)] + [i % 2 for i in range(k)] + [1, 0] + [i % 2 for i in range(k)] + [1 - (i % 2) for i in range(k)]
        Nk = len(col)
        for sh in ((0, 1, k + 1), (0, k, k + 1)):
            for d in range(1, (Nk - 1) // (k + 1) + 1):
                for a in range(Nk - (k + 1) * d):
                    assert not (col[a] == col[a + sh[1] * d] == col[a + sh[2] * d]), (k, sh, a, d)
    r4k3 = json.loads((cd / "CERT_R2_RADO_4K3.json").read_text(encoding="utf-8"))
    for k_str, rec in r4k3["cases"].items():
        k, N = int(rec["k"]), int(rec["N"])
        cls = [[1]]
        seen = set()
        for sh in ((0, 1, k + 1), (0, k, k + 1)):
            for d in range(1, (N - 1) // (k + 1) + 1):
                for a in range(1, N - (k + 1) * d + 1):
                    tri = (a + sh[0] * d, a + sh[1] * d, a + sh[2] * d)
                    if tri not in seen:
                        seen.add(tri)
                        cls.append(list(tri))
                        cls.append([-x for x in tri])
        ok, _ = verify_rup_lines(cls, rec["drup"])
        assert ok, f"R2 Rado DRUP failed at k={k}"
    print(f"  [PASS] 5 ksum witnesses, T_4^(3) exhaustion, closed-form R2 Rado (k=1..20), 8 JSON witnesses, & 3 4k+3 2WL-DRUPs verified")


def main() -> None:
    check_g2_0134_bracket_break()
    check_base_t_theorems()
    check_ksum_and_rado_witnesses()
    print("COLLAPSE & BASE-T VERIFIER PASSED (0 FLOATS)")


if __name__ == "__main__":
    main()
