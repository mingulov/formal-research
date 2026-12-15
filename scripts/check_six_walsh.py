#!/usr/bin/env python3
"""Independent order-six dual-word and scalar-relaxation controls.

NumPy for matrix examples. SciPy only for --vertices. The search uses
floating point, is neither exhaustive in the parameters nor a proof,
and does not test representability by quantum inputs.
"""
import argparse
from fractions import Fraction
from itertools import product

import numpy as np


def canon(word):
    return min(word[i:] + word[:i] for i in range(len(word)))


WORDS = sorted({canon("".join(w)) for w in product("ab", repeat=6)
                if w.count("b") % 2 == 0})
assert WORDS == "aaaaaa aaaabb aaabab aabaab aabbbb ababbb abbabb bbbbbb".split()


def fourier(word):
    """Expand products of A ± B independently of the Lean coefficients."""
    out = np.zeros(8, dtype=int)
    signs = [(-1) ** word[:i].count("b") for i in range(6)]
    for w in product("ab", repeat=6):
        if w.count("b") % 2 == 0:
            s = 1
            for i, a in enumerate(w):
                if a == "b":
                    s *= signs[i]
            out[WORDS.index(canon("".join(w)))] += s
    return out


D = np.array([fourier(w) for w in WORDS])
W = D[0]
WEIGHT = np.diag(W)
assert np.array_equal(D @ D, 32 * np.eye(8))
assert np.array_equal(D.T @ WEIGHT @ D, 32 * WEIGHT)
H, U, V, L, X, Y, Z, Q = np.eye(8, dtype=int)


def cost(t):
    return 1 + 15*t + 15*t*t + t**3


def evaluate(a, b):
    out = []
    for w in WORDS:
        m = np.eye(len(a))
        for letter in w:
            m = m @ (a if letter == "a" else b)
        z = np.trace(m)
        assert abs(z.imag) < 3e-10
        out.append(z.real)
    return np.array(out)


def cuts(t):
    # The last two tests are squared Frobenius norms of cubic combinations.
    def square(terms):
        out = np.zeros(8, dtype=object)
        for i, a in terms.items():
            for j, b in terms.items():
                out[WORDS.index(canon(i[::-1] + j))] += a*b
        return out
    return np.stack([X - 2*Y + Z, V+L-Y-Z, X-Z, U-4*V+3*L,
                     square({"aaa": -3*t, "abb": 1, "bba": 1, "bab": 1}),
                     square({"bbb": -1, "aab": t, "baa": t, "aba": -t})])


def one_sided():
    t = Fraction(1, 4)
    bad = np.array([Fraction(i, 448) for i in (448, 164, 54, 32, 54, 32, 54, 25)])
    assert W @ bad == cost(t) and cost(t)**2 > 32
    assert min(cuts(t) @ bad) >= 0
    assert (X - 2*Y + Z) @ D @ bad == Fraction(-1, 16)
    gap = bad @ WEIGHT @ bad - cost(t*t)
    assert gap > 0
    print("one-sided relaxation fails, exact price excess:", gap)


def matrices():
    rng = np.random.default_rng(2026121508)

    def side(n, k):
        def factor(j):
            w = rng.normal(size=(n, j)) + 1j*rng.normal(size=(n, j))
            return w @ w.conj().T
        u, v = factor(k), factor(n)
        a = (u@u + v@v)/2
        norm = np.trace(np.linalg.matrix_power(a, 6)).real ** (1/12)
        u, v = u/norm, v/norm
        a, b = (u@u + v@v)/2, (u@u - v@v)/2
        zero = np.zeros_like(u)
        c = np.block([[u@u, zero], [zero, v@v]])
        d = np.block([[zero, u@v], [v@u, zero]])
        r = evaluate(a, b)
        np.testing.assert_allclose(evaluate(c, d), 2*D @ r, rtol=2e-10, atol=2e-10)
        return a, b, r

    for j in range(240):
        n = 2+j%3
        a, b, r = side(n, 1+j//3 % n)
        e, f, s = side(2, 1+j%2)
        u, v = np.kron(a, e), np.kron(b, f)
        price = np.trace(np.linalg.matrix_power(u+v, 6) +
                         np.linalg.matrix_power(u-v, 6)).real / 2
        assert abs(r @ WEIGHT @ s - price) < 3e-10
    print("480 raw block profiles and 240 independent complex XOR prices: OK")


def vertices():
    from scipy.optimize import brentq, linprog
    from scipy.spatial import HalfspaceIntersection

    def dual(t):
        return brentq(lambda y: cost(y)*cost(t)-32, 0., 1., xtol=2e-15)

    def points(t):
        # Eliminate h = 1 and q = price - (h+6u+6v+3w+6x+6y+3z).
        m = np.vstack([cuts(t), cuts(dual(t)) @ D]).astype(float)
        basis = np.eye(8)[:, 1:7] - np.outer(Q, W[1:7])
        base = H+(cost(t)-1)*Q
        a, b = m @ basis, m @ base
        norms = np.linalg.norm(a, axis=1)
        center = linprog([0]*6+[-1], A_ub=np.c_[-a, norms], b_ub=b,
                         bounds=(None, None), method="highs")
        assert center.success and center.x[-1] > 1e-10
        poly = HalfspaceIntersection(np.c_[-a, -b], center.x[:6])
        ans = poly.intersections @ basis.T + base
        assert np.min(ans @ m.T) > -2e-9
        return ans

    grid = [.0001, .001, .005, .01, .02, .05, .1, .15, .2, .24, .25, .35,
            .45, .6, .7, .85, .95, .99, .999]
    left = [points(t) for t in grid]
    right = [points(dual(t)) for t in grid]
    count = pairs = 0
    maxgap = 0.
    for i, t in enumerate(grid):
        for j in range(i+1):
            s = dual(grid[j])
            assert cost(t)*cost(s) > 32-1e-10
            prod = left[i] @ WEIGHT @ right[j].T
            maxgap = max(maxgap, abs(prod.max() - cost(t*s)))
            pairs += prod.size
            count += 1
    assert maxgap < 1e-10
    print(f"floating outer polytope: {count} price pairs, {pairs} vertex pairs, "
          f"worst absolute deviation of maximum from BSC price: {maxgap:.3g}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vertices", action="store_true")
    args = parser.parse_args()
    one_sided()
    matrices()
    if args.vertices:
        vertices()
