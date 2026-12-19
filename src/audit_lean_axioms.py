#!/usr/bin/env python3
"""Static and kernel-level Lean 4.35.0 axiom auditor for vdw-exact-research.

Checks:
  1. Static source lint (after stripping Lean comments and string literals):
     - Pure-kernel files (`lean/VdwCerts/Basic.lean` and
       `offdiag_w29_w31/UpperBoundsFormal.lean`): zero `sorry`, `admit`,
       `native_decide`, `@[extern]`, `@[csimp]`, `unsafe`, or custom `axiom`.
     - Remaining `VdwCerts` modules (`Certificates`, `ClassicBehavior`,
       `AdvancedFrontiers`, `ExactSmallVdw`, `ClassicDiagonal`): zero `sorry`,
       `admit`, `@[extern]`, `@[csimp]`, `unsafe`, or custom `axiom`
       (`native_decide` is permitted and tracked explicitly).
  2. Kernel `Lean.collectAxioms` audit via `lake env lean --stdin` and
     `lean --stdin`:
     - Zero `sorryAx` or custom axioms across every module in `VdwCerts` and
       `UpperBoundsFormal`.
     - Every declaration in `VdwCerts.Basic` and `UpperBoundsFormal` depends
       strictly on `[propext, Classical.choice, Quot.sound]` (zero
       `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`).
     - Counts exact pure-kernel vs `native_decide`-backed theorems in
       the remaining `VdwCerts` modules.
"""
from __future__ import annotations

import argparse
import re
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
UPPER_FORMAL = ROOT / "offdiag_w29_w31" / "UpperBoundsFormal.lean"

PURE_FORBIDDEN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("@[extern]", re.compile(r"@\[[^\]]*\bextern\b")),
    ("@[csimp]", re.compile(r"@\[[^\]]*\bcsimp\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("axiom", re.compile(r"(?m)^[ \t]*(?:private[ \t]+|protected[ \t]+)?axiom\b")),
]
ND_ALLOWED_FORBIDDEN = [p for p in PURE_FORBIDDEN if p[0] != "native_decide"]


def strip_lean_comments_and_strings(text: str) -> str:
    """Replace Lean comments (`--`, nested `/- ... -/`) and string literals with spaces."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_line = False
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.extend((" ", "\n" if nxt == "\n" else " "))
                i += 2
                continue
            if ch == '"':
                in_str = False
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line = True
            out.extend((" ", " "))
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.extend((" ", " "))
            i += 2
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def audit_static() -> dict[str, int]:
    pure_files = {LEAN_DIR / "VdwCerts" / "Basic.lean", UPPER_FORMAL}
    all_files = sorted((LEAN_DIR / "VdwCerts").glob("*.lean")) + [UPPER_FORMAL]
    total_nd = 0
    for p in all_files:
        cleaned = strip_lean_comments_and_strings(p.read_text(encoding="utf-8"))
        rules = PURE_FORBIDDEN if p in pure_files else ND_ALLOWED_FORBIDDEN
        for label, pat in rules:
            m = pat.search(cleaned)
            if m:
                ln = cleaned[: m.start()].count("\n") + 1
                raise AssertionError(f"Forbidden token {label!r} in {p.relative_to(ROOT)}:{ln}")
        total_nd += len(re.findall(r"\bnative_decide\b", cleaned))
    return {"files_checked": len(all_files), "native_decide_sites": total_nd}


def audit_vdw_certs_axioms(skip_build: bool) -> dict[str, int]:
    if not skip_build:
        subprocess.run(["lake", "build", "VdwCerts"], cwd=LEAN_DIR, check=True)
    metaprog = """import Lean
import VdwCerts

open Lean in
def isNativeDecideAxiom (ax : Name) : Bool :=
  let s := ax.toString
  ax == `Lean.ofReduceBool || ax == `Lean.trustCompiler ||
    (s.splitOn "._native.native_decide.").length > 1

open Lean in
#eval show Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let pureAllowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut basicTotal : Nat := 0
  let mut otherPureTotal : Nat := 0
  let mut nativeDecideThms : Nat := 0
  let mut bad : List String := []
  let modNames := env.header.moduleNames
  for (name, cinfo) in env.constants.toList do
    let s := name.toString
    if (s.startsWith "VdwCerts." || s.startsWith "_private.VdwCerts.") && !cinfo.isUnsafe then
      match cinfo with
      | .thmInfo _ =>
        if !(name.isInternal && !s.startsWith "_private.VdwCerts.") then
          let modName := match env.getModuleIdxFor? name with
            | some idx => modNames[idx.toNat]?.getD Name.anonymous
            | none => Name.anonymous
          let isBasic := (modName == `VdwCerts.Basic)
          let axs ← collectAxioms name
          if isBasic then
            basicTotal := basicTotal + 1
            for ax in axs do
              if !pureAllowed.contains ax then
                bad := s!"BASIC {name}: [{String.intercalate ", " (axs.toList.map toString)}]" :: bad
          else
            let usesNative := axs.any isNativeDecideAxiom
            if usesNative then
              nativeDecideThms := nativeDecideThms + 1
            else
              otherPureTotal := otherPureTotal + 1
            for ax in axs do
              if !pureAllowed.contains ax && !isNativeDecideAxiom ax then
                bad := s!"VDWCERTS {name}: [{String.intercalate ", " (axs.toList.map toString)}]" :: bad
      | _ => pure ()
  IO.println s!"VDWCERTS_AXIOMS basic={basicTotal} other_pure={otherPureTotal} native_decide_thms={nativeDecideThms} bad={bad.length}"
  if !bad.isEmpty then
    for msg in bad do
      IO.eprintln s!"FORBIDDEN_AXIOM {msg}"
    throwError "Forbidden axioms found in VdwCerts"
"""
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=metaprog,
        text=True,
        capture_output=True,
        cwd=LEAN_DIR,
    )
    out = proc.stdout + "\n" + proc.stderr
    if proc.returncode != 0:
        raise RuntimeError(f"VdwCerts axiom check failed (exit {proc.returncode}):\n{out}")
    m = re.search(
        r"VDWCERTS_AXIOMS basic=(\d+) other_pure=(\d+) native_decide_thms=(\d+) bad=(\d+)",
        out,
    )
    if not m:
        raise RuntimeError(f"Missing VDWCERTS_AXIOMS output:\n{out}")
    res = {
        "basic_thms": int(m.group(1)),
        "other_pure_thms": int(m.group(2)),
        "native_decide_thms": int(m.group(3)),
        "bad": int(m.group(4)),
    }
    assert res["bad"] == 0 and res["basic_thms"] > 0
    return res


def audit_upper_bounds_formal() -> dict[str, int]:
    src = UPPER_FORMAL.read_text(encoding="utf-8")
    metaprog = (
        "import Lean\n"
        + src
        + """
open Lean in
#eval show Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let pureAllowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut bad : List String := []
  for (name, cinfo) in env.constants.toList do
    let s := name.toString
    if (s.startsWith "UpperBoundsFormal." || (env.getModuleIdxFor? name).isNone) && !cinfo.isUnsafe then
      match cinfo with
      | .thmInfo _ =>
        if !(name.isInternal && (env.getModuleIdxFor? name).isSome) then
          total := total + 1
          let axs ← collectAxioms name
          for ax in axs do
            if !pureAllowed.contains ax then
              bad := s!"UPPER {name}: [{String.intercalate ", " (axs.toList.map toString)}]" :: bad
      | _ => pure ()
  IO.println s!"UPPER_AXIOMS total={total} bad={bad.length}"
  if !bad.isEmpty then
    for msg in bad do
      IO.eprintln s!"FORBIDDEN_AXIOM {msg}"
    throwError "Forbidden axioms found in UpperBoundsFormal"
"""
    )
    proc = subprocess.run(
        ["lean", "--stdin"],
        input=metaprog,
        text=True,
        capture_output=True,
        cwd=ROOT,
    )
    out = proc.stdout + "\n" + proc.stderr
    if proc.returncode != 0:
        raise RuntimeError(f"UpperBoundsFormal axiom check failed (exit {proc.returncode}):\n{out}")
    m = re.search(r"UPPER_AXIOMS total=(\d+) bad=(\d+)", out)
    if not m:
        raise RuntimeError(f"Missing UPPER_AXIOMS output:\n{out}")
    res = {"upper_thms": int(m.group(1)), "bad": int(m.group(2))}
    assert res["bad"] == 0 and res["upper_thms"] > 0
    return res


def main() -> None:
    parser = argparse.ArgumentParser(description="Axiom audit for vdw-exact-research Lean 4 modules.")
    parser.add_argument("--skip-build", action="store_true", help="Skip `lake build VdwCerts`.")
    parser.add_argument("--static-only", action="store_true", help="Run static source lint only.")
    args = parser.parse_args()

    st = audit_static()
    print(
        f"[OK] Static Lean lint: {st['files_checked']} files clean "
        f"(Basic.lean & UpperBoundsFormal.lean have 0 native_decide; "
        f"{st['native_decide_sites']} native_decide sites isolated in certificate modules).",
        flush=True,
    )
    if args.static_only:
        return
    if shutil.which("lake") is None or shutil.which("lean") is None:
        raise RuntimeError("`lake` / `lean` executables not found on PATH.")

    v_res = audit_vdw_certs_axioms(skip_build=args.skip_build)
    u_res = audit_upper_bounds_formal()
    print(
        f"[OK] Kernel Lean.collectAxioms audit: VdwCerts.Basic ({v_res['basic_thms']} pure-kernel `.thmInfo`), "
        f"UpperBoundsFormal ({u_res['upper_thms']} pure-kernel `.thmInfo`), "
        f"remaining VdwCerts ({v_res['other_pure_thms']} pure-kernel + {v_res['native_decide_thms']} native_decide `.thmInfo`), "
        "0 sorryAx, 0 custom axioms.",
        flush=True,
    )


if __name__ == "__main__":
    main()
