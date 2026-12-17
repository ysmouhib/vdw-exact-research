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
