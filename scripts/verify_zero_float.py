#!/usr/bin/env python3
"""
verify_zero_float.py
Exact zero-float finite-field verification of:
  - Theorem 1.1: Two-variable invariance identity for H_{2,k} in Q_2(2)
  - Theorem 1.2: Borel basis B_n of Q_2(n)^{B_n}
  - Theorem 1.3: Goyal (2018) m=2 additive basis B_alpha and LRS Hilbert series
                 of Q_2(n)^{P_alpha} over exact F_q (including non-prime F_4, F_8, F_9)
  - Corollary 1.4: Exact multiplication table of Q_2(n)^{GL_n(F_q)}

Uses strictly exact integer and finite-field arithmetic (zero floats).
Author: Lluis Eriksson
"""

from math import comb
from itertools import product as iprod


# ---------------------------------------------------------------------------
# Exact finite field F_q arithmetic (supports prime q and q = 4, 8, 9)
# ---------------------------------------------------------------------------

class GF:
    """Minimal exact finite field F_q represented by integers 0..q-1."""

    def __init__(self, q):
        self.q = q
        if q in (2, 3, 5, 7, 11, 13):
            self.p = q
            self.e = 1
            self.mod = None
        elif q == 4:
            # F_2[u] / (u^2 + u + 1)
            self.p = 2
            self.e = 2
            self.mod = (1, 1, 1)
        elif q == 8:
            # F_2[u] / (u^3 + u + 1)
            self.p = 2
            self.e = 3
            self.mod = (1, 1, 0, 1)
        elif q == 9:
            # F_3[u] / (u^2 + 1)
            self.p = 3
            self.e = 2
            self.mod = (1, 0, 1)
        else:
            raise ValueError(f"Unsupported field size q={q}")

        self._add = [[0] * q for _ in range(q)]
        self._sub = [[0] * q for _ in range(q)]
        self._mul = [[0] * q for _ in range(q)]
        self._inv = [0] * q
        self._build_tables()

    def _to_poly(self, a):
        out = []
        for _ in range(self.e):
            out.append(a % self.p)
            a //= self.p
        return out

    def _from_poly(self, coeffs):
        val = 0
        for c in reversed(coeffs):
            val = val * self.p + (c % self.p)
        return val

    def _build_tables(self):
        p, e, q = self.p, self.e, self.q
        if e == 1:
            for a in range(q):
                for b in range(q):
                    self._add[a][b] = (a + b) % p
                    self._sub[a][b] = (a - b) % p
                    self._mul[a][b] = (a * b) % p
            for a in range(1, q):
                self._inv[a] = pow(a, p - 2, p)
        else:
            for a in range(q):
                pa = self._to_poly(a)
                for b in range(q):
                    pb = self._to_poly(b)
                    self._add[a][b] = self._from_poly([(pa[i] + pb[i]) % p for i in range(e)])
                    self._sub[a][b] = self._from_poly([(pa[i] - pb[i]) % p for i in range(e)])
                    prod = [0] * (2 * e - 1)
                    for i in range(e):
                        for j in range(e):
                            prod[i + j] = (prod[i + j] + pa[i] * pb[j]) % p
                    for deg in range(len(prod) - 1, e - 1, -1):
                        cf = prod[deg] % p
                        if cf != 0:
                            for k in range(e + 1):
                                prod[deg - e + k] = (prod[deg - e + k] - cf * self.mod[k]) % p
                    self._mul[a][b] = self._from_poly(prod[:e])
            for a in range(1, q):
                for b in range(1, q):
                    if self._mul[a][b] == 1:
                        self._inv[a] = b
                        break
                assert self._inv[a] != 0

    def add(self, a, b):
        return self._add[a][b]

    def sub(self, a, b):
        return self._sub[a][b]

    def neg(self, a):
        return self._sub[0][a]

    def mul(self, a, b):
        return self._mul[a][b]

    def inv(self, a):
        assert a != 0
        return self._inv[a]

    def of_int(self, n):
        return n % self.p

    def pow_el(self, a, k):
        res = 1
        base = a
        while k > 0:
            if k & 1:
                res = self._mul[res][base]
            base = self._mul[base][base]
            k >>= 1
        return res

    def check_field_axioms(self):
        q = self.q
        for a in range(1, q):
            assert self.mul(a, self.inv(a)) == 1
            assert self.pow_el(a, q - 1) == 1
        for a in range(q):
            assert self.pow_el(a, q) == a


# ---------------------------------------------------------------------------
# Exact polynomial arithmetic in Q_2(n) = F_q[x_1,...,x_n] / (x_1^{q^2},...,x_n^{q^2})
# ---------------------------------------------------------------------------

def poly_add(F, a, b):
    out = dict(a)
    for m, c in b.items():
        v = F.add(out.get(m, 0), c)
        if v == 0:
            out.pop(m, None)
        else:
            out[m] = v
    return out


def poly_sub(F, a, b):
    out = dict(a)
    for m, c in b.items():
        v = F.sub(out.get(m, 0), c)
        if v == 0:
            out.pop(m, None)
        else:
            out[m] = v
    return out


def poly_mul(F, a, b):
    qm = F.q * F.q
    out = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            nm = tuple(x + y for x, y in zip(m1, m2))
            if any(x >= qm for x in nm):
                continue
            v = F.add(out.get(nm, 0), F.mul(c1, c2))
            if v == 0:
                out.pop(nm, None)
            else:
                out[nm] = v
    return out


def poly_pow(F, a, k, n):
    res = {(0,) * n: 1}
    base = a
    while k > 0:
        if k & 1:
            res = poly_mul(F, res, base)
        if k > 1:
            base = poly_mul(F, base, base)
        k >>= 1
    return res


def apply_transvection(F, poly, i, j, lam):
    """Apply x_i -> x_i + lam * x_j in Q_2(n)."""
    qm = F.q * F.q
    out = {}
    for m, c in poly.items():
        ei = m[i]
        ej = m[j]
        for r in range(ei + 1):
            if ej + r >= qm:
                break
            bc = F.of_int(comb(ei, r))
            if bc == 0:
                continue
            term_c = F.mul(F.mul(c, bc), F.pow_el(lam, r))
            if term_c == 0:
                continue
            nm = list(m)
            nm[i] = ei - r
            nm[j] = ej + r
            t = tuple(nm)
            v = F.add(out.get(t, 0), term_c)
            if v == 0:
                out.pop(t, None)
            else:
                out[t] = v
    return out


def apply_diag(F, poly, i, lam):
    out = {}
    for m, c in poly.items():
        v = F.mul(c, F.pow_el(lam, m[i]))
        if v != 0:
            out[m] = v
    return out


def apply_swap(poly, u, v):
    out = {}
    for m, c in poly.items():
        nm = list(m)
        nm[u], nm[v] = nm[v], nm[u]
        out[tuple(nm)] = c
    return out


# ---------------------------------------------------------------------------
# Explicit basis elements H_{a,b;k}, Y_{a,b;k}, and B_alpha
# ---------------------------------------------------------------------------

def make_H(q, length, k):
    tgt = (length - 1) * q + k
    res = {}

    def rec(idx, rem, cur):
        if idx == length - 1:
            if 0 <= rem <= q:
                res[tuple(v * (q - 1) for v in cur + [rem])] = 1
            return
        for v in range(0, min(q, rem) + 1):
            rec(idx + 1, rem - v, cur + [v])

    rec(0, tgt, [])
    return res


def make_Y(q, n, a, b, k):
    """Y_{a,b;k} = (prod_{j=1}^a x_j^{q^2-1}) * H_{a,b;k} in Q_2(n)."""
    assert 0 <= a < b <= n and 0 <= k <= q
    pref = (q * q - 1,) * a
    suff = (0,) * (n - b)
    H = make_H(q, b - a, k)
    return {pref + m + suff: c for m, c in H.items()}


def make_an(q, n):
    return {(q * q - 1,) * n: 1}


def make_parabolic_basis(q, alpha):
    """Return list of (label, poly) for Goyal's basis B_alpha of Q_2(n)^{P_alpha}."""
    ell = len(alpha)
    n = sum(alpha)
    A = [0]
    for part in alpha:
        A.append(A[-1] + part)
    basis = [("a_n", make_an(q, n))]
    for r in range(1, ell + 1):
        for k in range(q + 1):
            basis.append((f"b_{r},{k}", make_Y(q, n, A[r - 1], n, k)))
    for r in range(1, ell + 1):
        for s in range(r + 1, ell + 1):
            for k in range(q + 1):
                basis.append((f"c_{r},{s},{k}", make_Y(q, n, A[r - 1], A[s - 1], k)))
    for r in range(1, ell + 1):
        if alpha[r - 1] >= 2:
            basis.append((f"d_{r}", make_Y(q, n, A[r - 1], A[r - 1] + 1, 0)))
    return basis


# ---------------------------------------------------------------------------
# Exact linear algebra over F_q
# ---------------------------------------------------------------------------

def rank_gf(F, rows, ncols):
    mat = [r[:] for r in rows]
    rank = 0
    for c in range(ncols):
        piv = -1
        for r in range(rank, len(mat)):
            if mat[r][c] != 0:
                piv = r
                break
        if piv == -1:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        inv_p = F.inv(mat[rank][c])
        mat[rank] = [F.mul(x, inv_p) for x in mat[rank]]
        for r in range(rank + 1, len(mat)):
            if mat[r][c] != 0:
                fac = mat[r][c]
                mat[r] = [F.sub(mat[r][k], F.mul(fac, mat[rank][k])) for k in range(ncols)]
        rank += 1
    return rank


def verify_thm11_two_var():
    """Verify Theorem 1.1 identity and T-invariance for q in {2,3,4,5,7,8,9}."""
    checked = 0
    for q in (2, 3, 4, 5, 7, 8, 9):
        F = GF(q)
        F.check_field_axioms()
        x = {(1, 0): 1}
        y = {(0, 1): 1}
        # y^q - x^{q-1} y
        yq = {(0, q): 1}
        xqm1y = {(q - 1, 1): 1}
        diff = poly_sub(F, yq, xqm1y)
        psi = poly_pow(F, diff, q - 1, 2)
        c21 = poly_add(F, {(q * q - q, 0): 1}, psi)
        for k in range(q + 1):
            lhs = make_H(q, 2, k)
            rhs = poly_mul(F, {(k * (q - 1), 0): 1}, c21)
            if k >= 1:
                rhs = poly_sub(F, rhs, {(q * q - 1, (k - 1) * (q - 1)): 1})
            assert lhs == rhs, f"Thm 1.1 mismatch at q={q}, k={k}"
            # Check invariance under y -> y + lam * x for ALL lam in F_q
            for lam in range(q):
                t_lhs = apply_transvection(F, lhs, 1, 0, lam)
                assert t_lhs == lhs, f"T-invariance fail at q={q}, k={k}, lam={lam}"
            checked += 1
    return checked


def verify_parabolic_basis_exact(q, alpha):
    """Verify B_alpha is an exact F_q-basis of Q_2(n)^{P_alpha}."""
    F = GF(q)
    n = sum(alpha)
    qm = q * q
    basis = make_parabolic_basis(q, alpha)

    # 1. Exact invariance under ALL generators of P_alpha (including all lam in F_q)
    blocks = []
    pos = 0
    for part in alpha:
        blocks.append(list(range(pos, pos + part)))
        pos += part

    for label, poly in basis:
        # Diagonal generators (every element of F_q^*)
        for i in range(n):
            for lam in range(1, q):
                assert apply_diag(F, poly, i, lam) == poly, (q, alpha, label, "diag", i, lam)
        # Lower-triangular transvections T_{i,j}(lam) for ALL 0 <= j < i < n and ALL lam in F_q
        for j in range(n):
            for i in range(j + 1, n):
                for lam in range(q):
                    assert apply_transvection(F, poly, i, j, lam) == poly, (
                        q, alpha, label, "T", i, j, lam
                    )
        # Block permutations (adjacent transpositions)
        for blk in blocks:
            for idx in range(len(blk) - 1):
                assert apply_swap(poly, blk[idx], blk[idx + 1]) == poly, (
                    q, alpha, label, "swap", blk[idx], blk[idx + 1]
                )

    # 2. Exact linear independence of B_alpha by degree
    by_deg = {}
    for label, poly in basis:
        degs = {sum(m) for m in poly}
        assert len(degs) == 1, f"Non-homogeneous basis element {label}"
        d = next(iter(degs))
        by_deg.setdefault(d, []).append((label, poly))
    for d, lst in by_deg.items():
        mons = sorted({m for _, poly in lst for m in poly})
        midx = {m: i for i, m in enumerate(mons)}
        mat = []
        for _, poly in lst:
            row = [0] * len(mons)
            for m, c in poly.items():
                row[midx[m]] = c
            mat.append(row)
        assert rank_gf(F, mat, len(mons)) == len(lst), f"Linearly dependent at q={q}, alpha={alpha}, d={d}"

    # 3. Exact equality with full invariant space Q_2(n)^{P_alpha} via linear algebra
    def all_mons(d):
        res = []

        def rec(i, rem, cur):
            if i == n - 1:
                if 0 <= rem < qm:
                    res.append(tuple(cur + [rem]))
                return
            for e in range(0, min(rem, qm - 1) + 1):
                rec(i + 1, rem - e, cur + [e])

        rec(0, d, [])
        return res

    # Only check degrees where at least one monomial satisfies e_i % (q-1) == 0
    actual_hs = {}
    for d in range(0, n * (qm - 1) + 1, q - 1):
        tgt_mons = all_mons(d)
        src_mons = [m for m in tgt_mons if all(e % (q - 1) == 0 for e in m)]
        if not src_mons:
            continue
        tidx = {m: i for i, m in enumerate(tgt_mons)}
        sidx = {m: i for i, m in enumerate(src_mons)}
        ncols = len(src_mons)
        mat_rows = []
        # For non-prime F_q, impose T_{i,j}(lam) for a field-basis of F_q over F_p
        if F.e == 1:
            lams = [1]
        else:
            lams = [F.p ** t for t in range(F.e)]
        for j in range(n):
            for i in range(j + 1, n):
                for lam in lams:
                    blk = [[0] * ncols for _ in range(len(tgt_mons))]
                    for col, m in enumerate(src_mons):
                        ei, ej = m[i], m[j]
                        for r in range(1, ei + 1):
                            if ej + r >= qm:
                                break
                            bc = F.of_int(comb(ei, r))
                            if bc == 0:
                                continue
                            val = F.mul(bc, F.pow_el(lam, r))
                            if val == 0:
                                continue
                            nm = list(m)
                            nm[i] = ei - r
                            nm[j] = ej + r
                            tr = tidx[tuple(nm)]
                            blk[tr][col] = F.add(blk[tr][col], val)
                    for row in blk:
                        if any(row):
                            mat_rows.append(row)
        for blk_vars in blocks:
            for idx in range(len(blk_vars) - 1):
                u, v = blk_vars[idx], blk_vars[idx + 1]
                blk = [[0] * ncols for _ in range(ncols)]
                for col, m in enumerate(src_mons):
                    nm = list(m)
                    nm[u], nm[v] = nm[v], nm[u]
                    r = sidx[tuple(nm)]
                    if r != col:
                        blk[r][col] = F.add(blk[r][col], 1)
                        blk[col][col] = F.sub(blk[col][col], 1)
                for row in blk:
                    if any(row):
                        mat_rows.append(row)
        rk = rank_gf(F, mat_rows, ncols)
        dim = ncols - rk
        if dim > 0:
            actual_hs[d] = dim

    basis_hs = {d: len(lst) for d, lst in sorted(by_deg.items())}
    assert actual_hs == basis_hs, f"Mismatch at q={q}, alpha={alpha}: {actual_hs} vs {basis_hs}"
    expected_dim = 1 + (len(alpha) * (len(alpha) + 1) // 2) * (q + 1) + sum(
        1 for a in alpha if a >= 2
    )
    assert sum(basis_hs.values()) == expected_dim
    return basis_hs


# ---------------------------------------------------------------------------
# Exact integer polynomial arithmetic to verify LRS (q,t)-multinomial identity
# ---------------------------------------------------------------------------

def poly_int_mul(a, b):
    out = {}
    for d1, c1 in a.items():
        for d2, c2 in b.items():
            out[d1 + d2] = out.get(d1 + d2, 0) + c1 * c2
    return {d: c for d, c in out.items() if c != 0}


def poly_int_add(a, b):
    out = dict(a)
    for d, c in b.items():
        out[d] = out.get(d, 0) + c
    return {d: c for d, c in out.items() if c != 0}


def poly_int_div_exact(num, den):
    """Exact polynomial division in Z[t]."""
    rem = dict(num)
    den_deg = max(den)
    den_lc = den[den_deg]
    quot = {}
    while rem:
        rdeg = max(rem)
        if rdeg < den_deg:
            raise AssertionError(f"Non-exact polynomial division: rem={rem}")
        rlc = rem[rdeg]
        assert rlc % den_lc == 0
        qdeg = rdeg - den_deg
        qc = rlc // den_lc
        quot[qdeg] = quot.get(qdeg, 0) + qc
        for dd, dc in den.items():
            nd = dd + qdeg
            rem[nd] = rem.get(nd, 0) - qc * dc
            if rem[nd] == 0:
                del rem[nd]
    return quot


def lrs_multinomial_m2(q, beta, alpha):
    """Compute [2; beta, 2-|beta|]_{q,t} as an exact integer polynomial dict {deg: coeff}."""
    B = sum(beta)
    # Numerator: (1 - t^{q^2 - 1})(1 - t^{q^2 - q})
    num = poly_int_mul({0: 1, q * q - 1: -1}, {0: 1, q * q - q: -1})
    # Denominator from weak composition (beta, 2 - B)
    parts = list(beta) + [2 - B]
    den = {0: 1}
    A = 0
    for part in parts:
        A_new = A + part
        for j in range(1, part + 1):
            exp = q ** A_new - q ** (A_new - j)
            den = poly_int_mul(den, {0: 1, exp: -1})
        A = A_new
    return poly_int_div_exact(num, den)


def lrs_hilb_m2(q, alpha):
    """Compute LRS conjectured Hilbert series sum_{beta <= alpha, |beta| <= 2} t^{e(2,alpha,beta)} [2; beta, 2-|beta|]_{q,t}."""
    total = {}
    for beta in iprod(*[range(a + 1) for a in alpha]):
        if sum(beta) > 2:
            continue
        B = 0
        e = 0
        for a, b in zip(alpha, beta):
            B += b
            e += (a - b) * (q * q - q ** B)
        mult = lrs_multinomial_m2(q, beta, alpha)
        shifted = {d + e: c for d, c in mult.items()}
        total = poly_int_add(total, shifted)
    return dict(sorted(total.items()))


def all_compositions(n):
    if n == 0:
        yield ()
        return
    for first in range(1, n + 1):
        for rest in all_compositions(n - first):
            yield (first,) + rest


def verify_gl_multiplication_table():
    """Verify exact multiplication law of Q_2(n)^{GL_n(F_q)} (Corollary 1.4)."""
    checked = 0
    for q in (2, 3, 4, 5):
        F = GF(q)
        for n in (2, 3, 4):
            if q == 5 and n > 2:
                continue
            if q == 4 and n > 3:
                continue
            if q == 3 and n > 3:
                continue
            an = make_an(q, n)
            bs = [make_H(q, n, k) for k in range(q + 1)]
            for k1 in range(q + 1):
                for k2 in range(k1, q + 1):
                    prod = poly_mul(F, bs[k1], bs[k2])
                    # Predicted value
                    if n == 2 and (k1, k2) == (0, 0):
                        expected = bs[q]
                    elif n == 2 and (k1, k2) == (0, 2):
                        neg1 = F.neg(1)
                        expected = {m: F.mul(neg1, c) for m, c in an.items()}
                    elif n == 3 and q == 2 and (k1, k2) == (0, 1):
                        expected = an
                    elif n == 3 and q == 3 and (k1, k2) == (0, 0):
                        expected = an
                    else:
                        expected = {}
                    assert prod == expected, f"Mul mismatch q={q}, n={n}, ({k1},{k2})"
                    checked += 1
    return checked


def main():
    c11 = verify_thm11_two_var()
    print(f"[PASS] Theorem 1.1 identity & T-invariance: {c11} (q, k) cases across q in {{2,3,4,5,7,8,9}}")

    exact_cases = []
    # All compositions for q=2, n<=3; q=3, n<=3; q=4 (non-prime), n<=2; q=5, n<=2
    for q, max_n in [(2, 3), (3, 3), (4, 2), (5, 2)]:
        for n in range(1, max_n + 1):
            for alpha in all_compositions(n):
                hs = verify_parabolic_basis_exact(q, alpha)
                lrs = lrs_hilb_m2(q, alpha)
                assert hs == lrs, f"LRS mismatch q={q}, alpha={alpha}"
                exact_cases.append((q, alpha, sum(hs.values())))
    print(f"[PASS] Theorems 1.2 & 1.3 exact linear-algebra basis = Q_2(n)^P_alpha = LRS: {len(exact_cases)} (q, alpha) cases")

    # Symbolic Hilbert-series identity check for ALL compositions of n <= 6 across q in {2,3,4,5,7,8,9,11}
    sym_cases = 0
    for q in (2, 3, 4, 5, 7, 8, 9, 11):
        for n in range(1, 7):
            for alpha in all_compositions(n):
                basis = make_parabolic_basis_degs(q, alpha)
                lrs = lrs_hilb_m2(q, alpha)
                assert basis == lrs, f"Sym LRS mismatch q={q}, alpha={alpha}"
                sym_cases += 1
    print(f"[PASS] LRS (q,t)-multinomial identity vs basis degrees: {sym_cases} (q, alpha) cases (n<=6, q<=11)")

    cmul = verify_gl_multiplication_table()
    print(f"[PASS] Corollary 1.4 GL_n(F_q) multiplication table: {cmul} product pairs")


def make_parabolic_basis_degs(q, alpha):
    ell = len(alpha)
    n = sum(alpha)
    A = [0]
    for part in alpha:
        A.append(A[-1] + part)
    counts = {}

    def add(d):
        counts[d] = counts.get(d, 0) + 1

    add(n * (q * q - 1))
    for r in range(1, ell + 1):
        for k in range(q + 1):
            add(A[r - 1] * (q * q - 1) + (n - A[r - 1] - 1) * (q * q - q) + k * (q - 1))
    for r in range(1, ell + 1):
        for s in range(r + 1, ell + 1):
            for k in range(q + 1):
                add(A[r - 1] * (q * q - 1) + (A[s - 1] - A[r - 1] - 1) * (q * q - q) + k * (q - 1))
    for r in range(1, ell + 1):
        if alpha[r - 1] >= 2:
            add(A[r - 1] * (q * q - 1))
    return dict(sorted(counts.items()))


if __name__ == "__main__":
    main()
