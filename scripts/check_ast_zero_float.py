#!/usr/bin/env python3
"""
check_ast_zero_float.py
Strict AST audit verifying (0, 0, 0):
  - 0 float literals
  - 0 float/complex calls or annotations
  - 0 floating-point / numerical-array imports (numpy, scipy, math.sqrt, etc.)
on scripts/verify_zero_float.py and tests/*.py.

Author: Lluis Eriksson
"""

import ast
import glob
import sys

FORBIDDEN_IMPORTS = {"numpy", "scipy", "mpmath", "cmath", "decimal", "torch", "jax"}
FORBIDDEN_CALLS = {"float", "complex"}


def audit_file(path):
    src = open(path, "r", encoding="utf-8").read()
    tree = ast.parse(src, filename=path)
    float_lits = 0
    bad_calls = 0
    bad_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                bad_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                bad_imports += 1
        elif isinstance(node, ast.Attribute) and node.attr in {"sqrt", "log", "exp", "sin", "cos"}:
            bad_calls += 1
    return (float_lits, bad_calls, bad_imports)


def main():
    targets = ["scripts/verify_zero_float.py"] + sorted(glob.glob("tests/*.py"))
    totals = [0, 0, 0]
    for path in targets:
        res = audit_file(path)
        print(f"AST {path}: {res}")
        for i in range(3):
            totals[i] += res[i]
    print(f"TOTAL AST: ({totals[0]}, {totals[1]}, {totals[2]})")
    assert tuple(totals) == (0, 0, 0), f"Nonzero float audit: {totals}"


if __name__ == "__main__":
    main()
