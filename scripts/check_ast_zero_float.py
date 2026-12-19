#!/usr/bin/env python3
"""
check_ast_zero_float.py
Strict syntactic AST audit verifying (0, 0, 0) on scripts/verify_zero_float.py
and tests/*.py:
  1) float/complex literals
  2) float/complex/transcendental calls, true-division (/), and negative literal Pow (**)
  3) imports from floating-point / numerical packages

Author: Lluis Eriksson
"""

import ast
import glob

FORBIDDEN_IMPORTS = {"numpy", "scipy", "mpmath", "cmath", "decimal", "torch", "jax"}
FORBIDDEN_CALLS = {"float", "complex"}
FORBIDDEN_ATTRS = {"sqrt", "log", "exp", "sin", "cos"}


def is_neg_const(node):
    if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) and node.value < 0:
        return True
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        if isinstance(node.operand, ast.Constant) and isinstance(node.operand.value, (int, float)):
            return True
    return False


def audit_file(path):
    with open(path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=path)
    float_lits = 0
    bad_ops = 0
    bad_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            bad_ops += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow) and is_neg_const(node.right):
            bad_ops += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                bad_ops += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                bad_imports += 1
        elif isinstance(node, ast.Attribute) and node.attr in FORBIDDEN_ATTRS:
            bad_ops += 1
    return (float_lits, bad_ops, bad_imports)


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
