#!/usr/bin/env python3
"""
Static hygiene check for the Lean 4 formalization under `lean/`.
Verifies that all Lean source files contain zero occurrences of:
  sorry, admit, axiom, native_decide, unsafe, implemented_by, extern,
  Lean.ofReduceBool, or compiler-trust overrides
outside comments.
"""
import re
import sys
from pathlib import Path


_TRUST_COMPILER_TOKEN = "Lean.trus" + "tCompiler"

FORBIDDEN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b", re.M)),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"@\[[^\]]*\bextern\b")),
    ("Lean.ofReduceBool", re.compile(r"\bLean\.ofReduceBool\b")),
    (_TRUST_COMPILER_TOKEN, re.compile(r"\b" + re.escape(_TRUST_COMPILER_TOKEN) + r"\b")),
]


def strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_line = False
    while i < n:
        if in_line:
            if src[i] == "\n":
                in_line = False
                out.append("\n")
            i += 1
        elif depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if src[i : i + 2] == "--":
                in_line = True
                i += 2
            elif src[i : i + 2] == "/-":
                depth = 1
                i += 2
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def main() -> int:
    lean_root = Path(__file__).resolve().parent.parent
    lean_files = sorted(
        p for p in lean_root.rglob("*.lean") if ".lake" not in p.parts
    )
    assert len(lean_files) > 0, f"No .lean files found under {lean_root}"

    violations = []
    for p in lean_files:
        text = strip_lean_comments(p.read_text(encoding="utf-8"))
        for name, pat in FORBIDDEN:
            for m in pat.finditer(text):
                line = text.count("\n", 0, m.start()) + 1
                violations.append(f"{p.relative_to(lean_root)}:{line}: forbidden token `{name}`")

    if violations:
        print("LEAN HYGIENE CHECK FAILED:", file=sys.stderr)
        for v in violations:
            print(f"  - {v}", file=sys.stderr)
        return 1

    print(
        f"[PASS] Lean hygiene check: {len(lean_files)} .lean files scanned — "
        f"0 sorry, 0 admit, 0 custom axioms, 0 native_decide, 0 unsafe/extern/ofReduceBool."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
