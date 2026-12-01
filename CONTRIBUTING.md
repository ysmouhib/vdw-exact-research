# Contributing to `vdw-exact-research`

Contributions, independent certificate audits, and additional Lean 4 formalizations are welcome.

## Standards Before Opening a Pull Request

1. **Stdlib Verifier Purity:** `python verify_all.py` must pass with zero third-party dependencies and keep `certificates/manifest.json` up to date.
2. **Off-Diagonal Exact Checks:** `python offdiag_w29_w31/verify_cert01_w29_w31.py` must pass end-to-end.
3. **Lean 4 Clean Build:** `cd lean && lake build VdwCerts` and `lean offdiag_w29_w31/UpperBoundsFormal.lean` must succeed with zero `sorry`, `admit`, `@[extern]`, `@[csimp]`, `unsafe`, or custom axioms.
4. **Hygiene:** Maintain LF line endings via `.gitattributes` and never commit user home paths, `.lake/`, or `__pycache__/`.
