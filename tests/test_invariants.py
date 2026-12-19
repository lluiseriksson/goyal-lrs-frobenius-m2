"""
test_invariants.py
Pytest suite (run with -W error) testing exact zero-float verification of
Theorems 1.1-1.3 and Corollary 1.4.

Author: Lluis Eriksson
"""

import sys
import os

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "scripts"))

import verify_zero_float as vz


def test_finite_field_axioms():
    for q in (2, 3, 4, 5, 7, 8, 9):
        F = vz.GF(q)
        F.check_field_axioms()


def test_theorem_11_two_variable_identity():
    count = vz.verify_thm11_two_var()
    assert count == sum(q + 1 for q in (2, 3, 4, 5, 7, 8, 9))


def test_theorem_12_borel_bases():
    for q, n_max in ((2, 3), (3, 3), (4, 2), (5, 2)):
        for n in range(1, n_max + 1):
            alpha = (1,) * n
            hs = vz.verify_parabolic_basis_exact(q, alpha)
            expected_dim = 1 + (n * (n + 1) // 2) * (q + 1)
            assert sum(hs.values()) == expected_dim


def test_theorem_13_parabolic_bases_and_lrs():
    for q, n_max in ((2, 3), (3, 3), (4, 2), (5, 2)):
        for n in range(1, n_max + 1):
            for alpha in vz.all_compositions(n):
                hs = vz.verify_parabolic_basis_exact(q, alpha)
                lrs = vz.lrs_hilb_m2(q, alpha)
                assert hs == lrs


def test_non_prime_q4_invariance_over_full_field():
    F = vz.GF(4)
    for alpha in ((2,), (1, 1)):
        basis = vz.make_parabolic_basis(4, alpha)
        for _, poly in basis:
            for lam in range(4):
                assert vz.apply_transvection(F, poly, 1, 0, lam) == poly


def test_corollary_14_gl_multiplication():
    count = vz.verify_gl_multiplication_table()
    assert count > 0


def test_lrs_multinomial_identity_n_up_to_6():
    for q in (2, 3, 4, 5, 7):
        for n in range(1, 7):
            for alpha in vz.all_compositions(n):
                assert vz.make_parabolic_basis_degs(q, alpha) == vz.lrs_hilb_m2(q, alpha)
                assert len(vz.make_parabolic_basis(q, alpha)) == sum(
                    vz.make_parabolic_basis_degs(q, alpha).values()
                )
