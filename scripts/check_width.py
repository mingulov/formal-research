"""Exact row-vector envelope stress tests; not an enumeration of all pin LPs."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import exp, log, log1p


def parameters(n):
    q = F(n * (n - 1), n * (n - 1) + 1)
    u = n - 1 + F(1, n)
    d = 2
    while True:
        a = q**d
        slack = min(1, F(d, n**3))
        if 1 + (n - 1) * a**2 < (1 + slack) * (1 - a):
            return q, u, d
        d += 1


def stress(n):
    q, u, first = parameters(n)
    q2 = F(n * (n - 2), n * (n - 2) + 1)
    degrees = sorted({2, 3, 5, first, first + 3, 2 * first})
    bounds = {j: min(u, 1 + (n - 1) * q**j) for d in degrees for j in [d, 2*d]}
    count = rigid = 0
    for row in combinations_with_replacement(range(n + 1), n):
        p = F(sum(row), n*n)
        if p == 0 or p == 1:
            continue
        low = [F(b, n) / p for b in row if F(b, n) < p]
        a = 1 - F(len(low), n)
        regular = row == (n - 1,) * (n - 1) + (n,)
        assert (p == u/n and a == F(1, n)) == regular
        assert p <= a * u and all(r <= q for r in low)
        if a < F(2, n) and not regular:
            assert p <= F(n - 1, n) and all(r <= q2 for r in low)
        for d in degrees:
            # H_d lies between the prescribed-earlier OR guarantee
            # and the full mixed-pin cover, regardless of row overlaps.
            top = min(1, (a + sum(r**d for r in low) / n) / p)
            bottom = min(1, a/p)
            if a < p:
                z = (p-a) / (p * (1-a))
                floor = min(1, (a + min(1-a, p) * z**d) / p)
                floor2 = min(1, (a + min(1-a, p) * z**(2*d)) / p)
            else:
                floor = floor2 = 1
            assert bottom <= floor2 <= floor <= top <= bottom * bounds[d]
            if regular:
                assert floor == top == bounds[d] / u and floor2 == bounds[2*d] / u
            count += 1
            if d >= first:
                ratio = bounds[d] / bounds[2*d]
                assert top <= floor2 * ratio and (top == floor2 * ratio) == regular
                rigid += 1
    return count, rigid, first


def numerical():
    for t in range(-2, 3):
        last = 1
        for n in (10**3, 10**4, 10**6, 10**8):
            d = round(n*n * (log(n) + t))
            a = exp(d * log1p(-1 / (n * (n-1) + 1)))
            ratio = (1 + (n - 1) * a) / (1 + (n - 1) * a*a)
            error = abs(ratio / (1 + exp(-t)) - 1)
            assert error < last
            last = error
        assert last < 1e-6


if __name__ == "__main__":
    results = [stress(n) for n in range(2, 8)]
    numerical()
    print("width:", sum(a for a, _, _ in results), "exact envelopes,",
          sum(b for _, b, _ in results), "rigidity bounds; first room degrees",
          [c for _, _, c in results], "; 20 numerical window tests")
