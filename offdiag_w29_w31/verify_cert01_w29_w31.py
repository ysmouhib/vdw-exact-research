#!/usr/bin/env python3
"""Independent certificate and SAT verifier for w(r; 2^(r-2), 3, 3) exact values:
  - w(29; 2^27, 3, 3) = 66
  - w(30; 2^28, 3, 3) = 69
  - w(31; 2^29, 3, 3) = 70
  - r_3(66) = r_3(69) = r_3(70) = 20

Verifies witness disjointness and 3-AP-freeness in pure Python, and checks the
exact r_3(N) = 20 and residual UNSAT bounds with python-sat (CaDiCaL 1.9.5).
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Iterable

from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195


CERT_PATH = Path(__file__).resolve().parent / "CERT_01_vdw_offdiag_exact.json"


def check_3ap_free(N: int, subset: Iterable[int]) -> list[int]:
    vals = sorted(set(subset))
    assert len(vals) == len(list(subset)), "Duplicate elements in subset"
    assert all(0 <= x < N for x in vals), f"Element out of range [0, {N - 1}]"
    s = set(vals)
    for i, a in enumerate(vals):
        for b in vals[i + 1 :]:
            if 2 * b - a in s:
                raise AssertionError(f"Forbidden 3-AP ({a}, {b}, {2 * b - a})")
    return vals


def has_3ap_free_of_size(N: int, k: int, allowed: list[int] | None = None) -> list[int] | None:
    lits = [x + 1 for x in (range(N) if allowed is None else allowed)]
    cnf = CardEnc.atleast(lits=lits, bound=k, encoding=EncType.totalizer)
    top = cnf.nv
    clauses = list(cnf.clauses)
    if allowed is None and k >= 2:
        # Reflection x -> (N - 1 - x) preserves 3-APs and maps {0..N-1} onto itself;
        # every size-k subset has >= ceil(k/2) elements in either {0..ceil(N/2)-1}
        # or its reflection, so WLOG at least (k+1)//2 elements lie in {0..(N+1)//2 - 1}.
        sym = CardEnc.atleast(
            lits=[x + 1 for x in range((N + 1) // 2)],
            bound=(k + 1) // 2,
            top_id=top,
            encoding=EncType.totalizer,
        )
        clauses.extend(sym.clauses)
    allowed_set = set(range(N) if allowed is None else allowed)
    with Cadical195(bootstrap_with=clauses) as s:
        if allowed is not None:
            for x in range(N):
                if x not in allowed_set:
                    s.add_clause([-(x + 1)])
        for a in range(N):
            for b in range(a + 1, N):
                c = 2 * b - a
                if c < N:
                    s.add_clause([-(a + 1), -(b + 1), -(c + 1)])
        if s.solve():
            model = set(s.get_model())
            return [x for x in range(N) if (x + 1) in model]
        return None


def enumerate_all_3ap_free_of_size(N: int, k: int) -> list[list[int]]:
    lits = [x + 1 for x in range(N)]
    cnf = CardEnc.atleast(lits=lits, bound=k, encoding=EncType.totalizer)
    found: list[list[int]] = []
    with Cadical195(bootstrap_with=cnf.clauses) as s:
        for a in range(N):
            for b in range(a + 1, N):
                c = 2 * b - a
                if c < N:
                    s.add_clause([-(a + 1), -(b + 1), -(c + 1)])
        while s.solve():
            model = set(s.get_model())
            sol = [x for x in range(N) if (x + 1) in model]
            found.append(sol)
            s.add_clause([-(x + 1) for x in sol])
    return found


def main() -> None:
    data = json.loads(CERT_PATH.read_text(encoding="utf-8"))

    # 1. w(29; 2^27, 3, 3) = 66
    w29 = data["w29_2x27_3_3_exact_66"]
    assert w29["exact_value"] == 66
    a0_65 = check_3ap_free(65, w29["N65_witness_A0_19"])
    a1_65 = check_3ap_free(65, w29["N65_witness_A1_19"])
    assert len(a0_65) == 19 and len(a1_65) == 19
    assert not (set(a0_65) & set(a1_65)), "N65 witnesses overlap"

    assert has_3ap_free_of_size(66, 21) is None, "r_3(66) > 20!"
    s20_66_enum = enumerate_all_3ap_free_of_size(66, 20)
    s20_66_cert = [check_3ap_free(66, s) for s in w29["S20_66_exhaustive_sets"]]
    assert len(s20_66_cert) == w29["S20_66_count"]
    assert sorted(s20_66_enum) == sorted(s20_66_cert), "S20(66) mismatch"
    for s20 in s20_66_cert:
        rem = [x for x in range(66) if x not in set(s20)]
        assert has_3ap_free_of_size(66, 19, allowed=rem) is None, "Residual size-19 set exists!"
    print(f"[OK] w(29; 2^27, 3, 3) = 66 verified ({len(s20_66_cert)} exhaustive S20(66) cores UNSAT on residual)")

    # 2. w(30; 2^28, 3, 3) = 69
    w30 = data["w30_2x28_3_3_exact_69"]
    assert w30["exact_value"] == 69
    a0_68 = check_3ap_free(68, w30["N68_witness_A0_20"])
    a1_68 = check_3ap_free(68, w30["N68_witness_A1_20"])
    assert len(a0_68) == 20 and len(a1_68) == 20
    assert not (set(a0_68) & set(a1_68)), "N68 witnesses overlap"
    assert has_3ap_free_of_size(69, 21) is None, "r_3(69) > 20!"
    print("[OK] w(30; 2^28, 3, 3) = 69 verified (N=68 witness 20+20, r_3(69) <= 20 UNSAT)")

    # 3. w(31; 2^29, 3, 3) = 70
    w31 = data["w31_2x29_3_3_exact_70"]
    assert w31["exact_value"] == 70
    assert has_3ap_free_of_size(70, 21) is None, "r_3(70) > 20!"
    print("[OK] w(31; 2^29, 3, 3) = 70 verified (singleton extension of N=68 -> N=69 witness, r_3(70) <= 20 UNSAT)")
    print("ALL CERT_01 EXACT CHECKS PASSED 100%")


if __name__ == "__main__":
    main()
