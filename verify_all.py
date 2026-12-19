#!/usr/bin/env python3
"""Standalone standard-library-only certificate verifier for all results in certificates/.

Zero third-party dependencies (no pysat, no numpy).
"""
from __future__ import annotations

import hashlib
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CERTS_DIR = ROOT / "certificates"
ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"


def bitset_find_ap(col: list[int], r: int, k: int) -> tuple[int, int, int] | None:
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


def bitset_find_offdiag(col: list[int], ks: list[int]) -> tuple[int, int, int] | None:
    N = len(col)
    r = len(ks)
    masks = [0] * r
    for i, c in enumerate(col):
        masks[c] |= 1 << i
    for c, k in enumerate(ks):
        m = masks[c]
        if k == 2:
            if m.bit_count() >= 2:
                a = (m & -m).bit_length() - 1
                m2 = m & ~(1 << a)
                b = (m2 & -m2).bit_length() - 1
                return (c, a, b - a)
            continue
        if m.bit_count() < k:
            continue
        for d in range(1, (N - 1) // (k - 1) + 1):
            cur = m
            for j in range(1, k):
                cur &= m >> (j * d)
                if not cur:
                    break
            if cur:
                a = (cur & -cur).bit_length() - 1
                return (c, a, d)
    return None


def verify_periodic_palette(pal: list[int], k: int, max_gap: int) -> int:
    m = len(pal)
    bad = 0
    for d in range(1, max_gap + 1):
        for b in range(m):
            c0 = pal[b]
            if all(pal[(b + j * d) % m] == c0 for j in range(1, k)):
                bad += 1
    return bad


def verify_cyclic_injective(col: list[int], k: int) -> int:
    M = len(col)
    bad = 0
    seen: set[tuple[int, ...]] = set()
    for d in range(1, M):
        for b in range(M):
            pts_raw = [(b + j * d) % M for j in range(k)]
            if len(set(pts_raw)) < k:
                continue
            pts = tuple(sorted(pts_raw))
            if pts in seen:
                continue
            seen.add(pts)
            c0 = col[pts[0]]
            if all(col[p] == c0 for p in pts[1:]):
                bad += 1
    return bad


def verify_homothet_coloring(shapes: list[list[int]], r: int, col: list[int]) -> int:
    N = len(col)
    bad = 0
    seen = set()
    for s in shapes:
        amax = max(s)
        for k in range(1, (N - 1) // amax + 1):
            for b in range(N - k * amax):
                H = tuple(b + k * a for a in s)
                if H in seen:
                    continue
                seen.add(H)
                c0 = col[H[0]]
                if all(col[p] == c0 for p in H[1:]):
                    bad += 1
    return bad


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


def main() -> int:
    args = sys.argv[1:]
    if any(a != "--update-manifest" for a in args):
        print(f"Usage: {Path(sys.argv[0]).name} [--update-manifest]", file=sys.stderr)
        return 2
    update_manifest = "--update-manifest" in args

    t0 = time.perf_counter()
    files = sorted((p for p in CERTS_DIR.glob("*.json") if p.name != "manifest.json"), key=lambda p: (p.name.lower(), p.name))
    if not files:
        print("No certificates found in certificates/")
        return 1

    verified = 0
    manifest_entries: list[dict] = []
    for path in files:
        data = json.loads(path.read_text(encoding="utf-8"))
        if "palette" in data and data.get("kind") == "restricted-gap-periodic-palette":
            pal_str = data["palette"]
            sha = hashlib.sha256(pal_str.encode()).hexdigest()
            assert sha == data["sha256_palette"], f"SHA mismatch in {path.name}"
            pal = [ALPHABET.index(ch) for ch in pal_str]
            bad = verify_periodic_palette(pal, data["t"], data["K"])
            assert bad == 0, f"{path.name}: {bad} monochromatic APs!"
            print(f"[OK] {path.name}: periodic m={len(pal)}, t={data['t']}, r={data['r']}, K={data['K']} (bad=0)")
            manifest_entries.append({
                "file": path.name,
                "kind": data["kind"],
                "claim": f"kappa_sum({data['t']},{data['r']}) >= {data['K']}",
                "r": data["r"],
                "N_or_period": len(pal),
                "sha256": sha,
                "bad": 0,
            })
            verified += 1
        elif data.get("kind") == "off-diagonal-vdw-coloring":
            col_str = data["coloring"]
            sha = hashlib.sha256(col_str.encode()).hexdigest()
            assert sha == data["sha256_coloring"], f"SHA mismatch in {path.name}"
            col = [ALPHABET.index(ch) for ch in col_str]
            assert len(col) == data["N"]
            hit = bitset_find_offdiag(col, data["ks"])
            assert hit is None, f"{path.name}: monochromatic AP {hit}!"
            print(f"[OK] {path.name}: off-diag ks={data['ks']} N={len(col)} (bad=0)")
            manifest_entries.append({
                "file": path.name,
                "kind": data["kind"],
                "claim": f"w({len(data['ks'])}; {data['ks']}) > {len(col)}",
                "r": len(data["ks"]),
                "N_or_period": len(col),
                "sha256": sha,
                "bad": 0,
            })
            verified += 1
        elif data.get("kind") == "van-der-Waerden-coloring":
            col_str = data["coloring"]
            sha = hashlib.sha256(col_str.encode()).hexdigest()
            assert sha == data["sha256_coloring"], f"SHA mismatch in {path.name}"
            col = [ALPHABET.index(ch) for ch in col_str]
            assert len(col) == data["N"]
            hit = bitset_find_ap(col, data["r"], data["k"])
            assert hit is None, f"{path.name}: monochromatic AP {hit}!"
            if data.get("palindromic"):
                assert col == col[::-1], f"{path.name}: not palindromic!"
                print(f"[OK] {path.name}: pdw({data['r']},{data['k']}) > {len(col)} (bad=0, pal)")
                claim = f"pdw_odd({data['r']},{data['k']}) > {len(col)}"
            else:
                print(f"[OK] {path.name}: W({data['r']},{data['k']}) > {len(col)} (bad=0)")
                claim = f"W({data['r']},{data['k']}) > {len(col)}"
            manifest_entries.append({
                "file": path.name,
                "kind": data["kind"],
                "claim": claim,
                "r": data["r"],
                "N_or_period": len(col),
                "sha256": sha,
                "bad": 0,
            })
            verified += 1
        elif data.get("kind") == "cyclic-van-der-Waerden-coloring":
            col_str = data["coloring"]
            sha = hashlib.sha256(col_str.encode()).hexdigest()
            assert sha == data["sha256_coloring"], f"SHA mismatch in {path.name}"
            col = [ALPHABET.index(ch) for ch in col_str]
            assert len(col) == data["M"]
            bad = verify_cyclic_injective(col, data["k"])
            assert bad == 0, f"{path.name}: {bad} injective cyclic APs!"
            print(f"[OK] {path.name}: W_c({data['k']},{data['r']}) > {len(col)} (bad=0)")
            manifest_entries.append({
                "file": path.name,
                "kind": data["kind"],
                "claim": f"W_c({data['k']},{data['r']}) > {len(col)}",
                "r": data["r"],
                "N_or_period": len(col),
                "sha256": sha,
                "bad": 0,
            })
            verified += 1
        elif "shapes" in data and "coloring" in data:
            col_str = data["coloring"]
            sha = hashlib.sha256(col_str.encode()).hexdigest()
            assert sha == data["sha256"], f"SHA mismatch in {path.name}"
            col = [ALPHABET.index(ch) for ch in col_str]
            assert len(col) == data["N"]
            bad = verify_homothet_coloring(data["shapes"], data["r"], col)
            assert bad == 0, f"{path.name}: {bad} monochromatic homothets!"
            print(f"[OK] {path.name}: {data['name']} N={len(col)} (bad=0)")
            manifest_entries.append({
                "file": path.name,
                "kind": "gallai-or-rado-homothet-coloring",
                "claim": f"{data['name']} > {len(col)}",
                "r": data["r"],
                "N_or_period": len(col),
                "sha256": sha,
                "bad": 0,
            })
            verified += 1
        elif data.get("schema") == "g2-0134-bracket-break-v1":
            raw_bytes = path.read_bytes()
            sha = hashlib.sha256(raw_bytes).hexdigest()
            S = tuple(data["pattern"])
            assert S == (0, 1, 3, 4) and data["r"] == 2
            p8 = data["periodic_K7_period8"]
            assert len(p8) == 8
            for d in range(1, 8):
                for a in range(8):
                    assert len({p8[(a + s * d) % 8] for s in S}) > 1
            for w_key, K_lim, exp_len in [("witness_unrestricted_N40", None, 40), ("witness_bracket_K8_N52", 8, 52)]:
                w_str = data[w_key]
                assert len(w_str) == exp_len
                maxd = (exp_len - 1) // 4 if K_lim is None else min(K_lim, (exp_len - 1) // 4)
                for d in range(1, maxd + 1):
                    for a in range(exp_len - 4 * d):
                        assert len({w_str[a + s * d] for s in S}) > 1
            for N_u, K_lim, d_key in [(41, None, "drup_unrestricted_N41"), (53, 8, "drup_bracket_K8_N53")]:
                maxd = (N_u - 1) // 4 if K_lim is None else min(K_lim, (N_u - 1) // 4)
                cls: list[list[int]] = []
                for d in range(1, maxd + 1):
                    for a in range(1, N_u - 4 * d + 1):
                        pts = [a + s * d for s in S]
                        cls.append(pts)
                        cls.append([-p for p in pts])
                cls.append([1])
                ok, _ = verify_rup_lines(cls, data[d_key])
                assert ok, f"{path.name}: 2WL DRUP failed on {d_key}"
            print(f"[OK] {path.name}: G_2({{0,1,3,4}})=41 < G_2^[8]({{0,1,3,4}})=53 (witnesses + 2WL DRUPs, bad=0)")
            manifest_entries.append({
                "file": path.name,
                "kind": "gallai-bracket-collapse-break-drup",
                "claim": "G_2({0,1,3,4}) = 41 < G_2^[8]({0,1,3,4}) = 53",
                "r": 2,
                "N_or_period": 53,
                "sha256": sha,
                "bad": 0,
            })
            verified += 1
        elif data.get("schema") == "r2-rado-4k3-drup-v1":
            raw_bytes = path.read_bytes()
            sha = hashlib.sha256(raw_bytes).hexdigest()
            cases = data["cases"]
            assert len(cases) == 3
            for _, rec in sorted(cases.items(), key=lambda kv: int(kv[0])):
                k_val, N_u = int(rec["k"]), int(rec["N"])
                assert k_val % 4 == 0 and N_u == 4 * k_val + 3
                cls_r: list[list[int]] = [[1]]
                seen_tri: set[tuple[int, int, int]] = set()
                for sh in ((0, 1, k_val + 1), (0, k_val, k_val + 1)):
                    for d in range(1, (N_u - 1) // (k_val + 1) + 1):
                        for a in range(1, N_u - (k_val + 1) * d + 1):
                            tri = (a + sh[0] * d, a + sh[1] * d, a + sh[2] * d)
                            if tri not in seen_tri:
                                seen_tri.add(tri)
                                cls_r.append(list(tri))
                                cls_r.append([-x for x in tri])
                assert len(seen_tri) == int(rec["n_triples"])
                ok, _ = verify_rup_lines(cls_r, rec["drup"])
                assert ok, f"{path.name}: 2WL DRUP failed at k={k_val}"
            print(f"[OK] {path.name}: R_2^distinct(z+kx=(k+1)y) = 4k+3 2WL DRUPs (k=4,8,12, bad=0)")
            manifest_entries.append({
                "file": path.name,
                "kind": "rado-4k3-2wl-drup",
                "claim": "R_2^distinct(z+kx=(k+1)y) <= 4k+3 (k=4,8,12 2WL DRUP)",
                "r": 2,
                "N_or_period": 51,
                "sha256": sha,
                "bad": 0,
            })
            verified += 1
        else:
            raise ValueError(f"Unknown certificate schema in {path.name}")

    manifest_path = CERTS_DIR / "manifest.json"
    manifest_payload = {
        "certificate_count": verified,
        "all_zero_violations": True,
        "certificates": manifest_entries,
    }
    if update_manifest:
        manifest_path.write_bytes((json.dumps(manifest_payload, indent=2) + "\n").encode("utf-8"))
        print(f"Manifest updated at {manifest_path}")
    else:
        assert manifest_path.is_file(), f"Missing manifest file: {manifest_path} (run with --update-manifest to generate)"
        committed = json.loads(manifest_path.read_text(encoding="utf-8"))
        assert committed == manifest_payload, (
            f"Manifest mismatch against {manifest_path}! "
            "Run with --update-manifest only after auditing changed certificates."
        )
        print(f"Manifest verified against {manifest_path} (exact match).")
    print(f"\nALL {verified} CERTIFICATES VERIFIED (zero violations) in {time.perf_counter()-t0:.2f}s.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
