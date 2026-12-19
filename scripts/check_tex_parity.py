#!/usr/bin/env python3
r"""
check_tex_parity.py
Parses the actual cells of Table 1 in paper/main.tex and verifies verbatim
parity against lean/AuditAxioms.lean and lean/GoyalLRS.lean, plus checks:
  - single \documentclass
  - zero em/en/double dashes in prose
  - exact author spelling ("Lluis Eriksson", no tilde)
  - zero "axiom-free" overclaim

Author: Lluis Eriksson
"""

import re

TEX = "paper/main.tex"
AUDIT = "lean/AuditAxioms.lean"
LEAN = "lean/GoyalLRS.lean"


def main():
    with open(TEX, "r", encoding="utf-8") as f:
        tex = f.read()
    with open(AUDIT, "r", encoding="utf-8") as f:
        audit = f.read()
    with open(LEAN, "r", encoding="utf-8") as f:
        lean = f.read()

    assert tex.count(r"\documentclass") == 1, "Expected exactly 1 \\documentclass"
    assert "Lluis Eriksson" in tex, "Author name missing"
    assert "Llu\u00eds" not in tex, "Found accented author name"
    assert "axiom-free" not in tex.lower(), "Found forbidden phrase 'axiom-free'"
    assert "--" not in tex and "\u2013" not in tex and "\u2014" not in tex, "Found forbidden dash"
    assert "sorry" not in lean and "axiom " not in lean and "admit" not in lean, "Lean contains sorry/axiom/admit"

    lean_thms = re.findall(r"^theorem\s+([A-Za-z0-9_]+)", lean, re.M)
    audit_thms = re.findall(r"^#print axioms GoyalLRS\.([A-Za-z0-9_]+)", audit, re.M)

    m = re.search(r"\\label\{tab:lean-audit\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert m, "Table 1 not found"
    body = m.group(1)
    tex_thms = []
    for line in body.splitlines():
        line = line.strip()
        if not line:
            continue
        cm = re.match(r"\\texttt\{([^}]+)\}\s*&", line)
        assert cm, f"Unparseable table row: {line}"
        tex_thms.append(cm.group(1).replace(r"\_", "_"))

    assert lean_thms == audit_thms, f"Lean vs Audit mismatch: {set(lean_thms) ^ set(audit_thms)}"
    assert lean_thms == tex_thms, f"Lean vs Table 1 mismatch: {set(lean_thms) ^ set(tex_thms)}"
    print(f"[PASS] check_tex_parity: {len(tex_thms)} declarations match verbatim across GoyalLRS.lean, AuditAxioms.lean, and Table 1")


if __name__ == "__main__":
    main()
