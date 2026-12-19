#!/usr/bin/env python3
"""
hp_check.py
50-digit mpmath verification of the Lewis-Reiner-Stanton (q,t)-multinomial
Hilbert series against the exact basis degree sums from Theorem 1.3.

Author: Lluis Eriksson
"""

from fractions import Fraction
import mpmath as mp
from verify_zero_float import all_compositions, lrs_hilb_m2, make_parabolic_basis_degs

mp.mp.dps = 60


def eval_poly_frac(poly, t):
    acc = Fraction(0, 1)
    for deg, coeff in poly.items():
        acc += coeff * (t ** deg)
    return acc


def eval_lrs_rational_mp(q, alpha, t_mp):
    """Evaluate LRS (q,t)-multinomial sum directly as a rational function at t_mp."""
    from itertools import product as iprod
    total = mp.mpf(0)
    num_base = (1 - t_mp ** (q * q - 1)) * (1 - t_mp ** (q * q - q))
    for beta in iprod(*[range(a + 1) for a in alpha]):
        if sum(beta) > 2:
            continue
        B = 0
        e = 0
        for a, b in zip(alpha, beta):
            B += b
            e += (a - b) * (q * q - q ** B)
        parts = list(beta) + [2 - B]
        den = mp.mpf(1)
        A = 0
        for part in parts:
            A_new = A + part
            for j in range(1, part + 1):
                exp = q ** A_new - q ** (A_new - j)
                den *= (1 - t_mp ** exp)
            A = A_new
        total += (t_mp ** e) * (num_base / den)
    return total


def main():
    points = [Fraction(1, 2), Fraction(1, 3), Fraction(2, 3), Fraction(3, 5), Fraction(5, 7)]
    max_err = mp.mpf(0)
    checked = 0
    for q in (2, 3, 4, 5, 7):
        for n in range(1, 6):
            for alpha in all_compositions(n):
                degs = make_parabolic_basis_degs(q, alpha)
                lrs_poly = lrs_hilb_m2(q, alpha)
                assert degs == lrs_poly
                for tf in points:
                    t_mp = mp.mpf(tf.numerator) / mp.mpf(tf.denominator)
                    exact_val = eval_poly_frac(degs, tf)
                    exact_mp = mp.mpf(exact_val.numerator) / mp.mpf(exact_val.denominator)
                    rat_mp = eval_lrs_rational_mp(q, alpha, t_mp)
                    err = abs(rat_mp - exact_mp)
                    if err > max_err:
                        max_err = err
                    assert err < mp.mpf("1e-48"), f"Error {err} at q={q}, alpha={alpha}, t={tf}"
                    checked += 1
    # Check exact t=1 dimension formula across q in {2,3,4,5,7,8,9,11}, n<=6
    dim_checked = 0
    for q in (2, 3, 4, 5, 7, 8, 9, 11):
        for n in range(1, 7):
            for alpha in all_compositions(n):
                degs = make_parabolic_basis_degs(q, alpha)
                expected = 1 + (len(alpha) * (len(alpha) + 1) // 2) * (q + 1) + sum(
                    1 for a in alpha if a >= 2
                )
                assert sum(degs.values()) == expected
                dim_checked += 1
    print(f"[PASS] hp_check: {checked} 60-dps evaluations, max_err = {mp.nstr(max_err, 5)}")
    print(f"[PASS] dim formula t=1: {dim_checked} (q, alpha) cases")


if __name__ == "__main__":
    main()
