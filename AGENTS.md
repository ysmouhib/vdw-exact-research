# Agent & Developer Guide (`vdw-exact-research`)

## Canonical Architecture & Trust Model

- `verify_all.py`: Standalone Python stdlib-only verifier checking all 40 JSON certificates under `certificates/` and refreshing `certificates/manifest.json`.
- `offdiag_w29_w31/`: Exact `CERT_01_vdw_offdiag_exact.json`, SAT/UNSAT auditor (`verify_cert01_w29_w31.py`), and pure-kernel Lean 4 formalization (`UpperBoundsFormal.lean`) for `w(29..31; 2^(r-2), 3, 3) = 66, 69, 70`.
- `lean/VdwCerts/`: Zero-`sorry` Lean 4.35.0 formal library (`Basic.lean` pure kernel; `Certificates.lean`, `ClassicBehavior.lean`, and `AdvancedFrontiers.lean` also use `native_decide` for large finite witnesses).

## Non-Negotiable Invariants

1. **Zero `sorry`, `admit`, `@[extern]`, `@[csimp]`, `unsafe`, or custom `axiom` declarations** anywhere under `lean/` or `offdiag_w29_w31/`.
2. **`verify_all.py` must stay pure Python stdlib** (no `numpy` or `pysat` imports) and write LF-normalized UTF-8.
3. **Zero personal paths or credentials:** Never commit machine-specific home-directory paths, `.lake/`, `__pycache__/`, or `.env` files.

## Verification Commands

```bash
python verify_all.py
python offdiag_w29_w31/verify_cert01_w29_w31.py
cd lean && lake build VdwCerts && cd ..
lean offdiag_w29_w31/UpperBoundsFormal.lean
```
