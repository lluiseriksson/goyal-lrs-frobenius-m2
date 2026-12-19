# Exact Bases, Hilbert Series, and Ring Structure for Parabolic Invariants Modulo $q^2$-Frobenius Powers

Author: Lluis Eriksson (MIT License)

This repository resolves unconditionally, for all integers $n \ge 1$, all prime powers $q = p^e$, and all compositions $\alpha = (\alpha_1,\dots,\alpha_\ell)$ of $n$:

1. The $m = 2$ additive basis conjecture of Pallav Goyal (*Comm. Algebra* 46(10), 2018, 4511-4529, `arXiv:1701.06329`).
2. The $m = 2$ parabolic Hilbert series conjecture of Lewis, Reiner, and Stanton (*Proc. Roy. Soc. Edinburgh Sect. A* 147(4), 2017, 831-873, `arXiv:1403.6521`).
3. The complete multiplication table and Gorenstein characterization of $Q_2(n)^{\mathrm{GL}_n(\mathbb{F}_q)}$ (Gorenstein if and only if $n = 1$).

## Verification Layers

- **Paper (`paper/main.tex`, `paper/main.pdf`):** Complete, self-contained analytical proofs of Theorems 1.1, 1.2, 1.3 and Corollary 1.4.
- **Exact Zero-Float Python (`scripts/verify_zero_float.py`, `tests/test_invariants.py`):** Exact finite-field verification over $\mathbb{F}_q$ (including non-prime $\mathbb{F}_4, \mathbb{F}_8, \mathbb{F}_9$), AST zero-float guard `(0, 0, 0)`, and `pytest -W error` (7 tests).
- **High-Precision Check (`scripts/hp_check.py`):** 60-digit `mpmath` evaluation of the $(q,t)$-multinomial rational function against exact `Fraction` sums (775 evaluations, max error $6.223 \times 10^{-61}$).
- **Pure-`Init` Lean 4.36.0 (`lean/GoyalLRS.lean`, `lean/AuditAxioms.lean`):** 42 audited supporting lemmas (zero Mathlib imports, `warningAsError = true`, `leanchecker` fresh check, axioms subset of `{propext, Classical.choice, Quot.sound}`).
- **Parity & Checksums (`scripts/check_tex_parity.py`, `SHA256SUMS`):** Verbatim table parity against Lean and LF SHA-256 manifest.

## Reproducing

```bash
python3 scripts/check_ast_zero_float.py
python3 scripts/verify_zero_float.py
python3 scripts/hp_check.py
python3 scripts/check_tex_parity.py
pytest -W error -v tests/
cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh GoyalLRS
cd ../paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex && pdflatex -interaction=nonstopmode -halt-on-error main.tex
cd .. && sha256sum -c SHA256SUMS
```
