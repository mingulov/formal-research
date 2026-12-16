#!/usr/bin/env python3
"""Exact finite stress tests for two- and three-letter bounds.

All computations are rational. Rectangles are only one class of samplers;
they give upper bounds, not the optimum over arbitrary joint laws.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod

LABELS = (0, 1)
SETS = ((0,), (1,), LABELS)


def allowed(table, x, y):
    return bool(table & (1 << (2*x+y)))


def mass(q, support):
    return sum(q[x] for x in support)


def rectangles(a, b, d, table, r, q):
    # Site order: common site, two sets of other earlier sites, copies, hub.
    n = a+b+d
    priors = [r]*(a+b-1)+[q]*(d+1)
    price = [1]*(a+b-1)+[a]*d+[b]
    P = sum(r[x]*q[y] for x, y in product(LABELS, repeat=2) if allowed(table, x, y))
    if not P:
        return None
    best = None
    for y, h in product(SETS, repeat=2):
        def neighbors(columns):
            return tuple(x for x in LABELS if all(allowed(table, x, v) for v in columns))

        x, w, s = neighbors(y), neighbors(h), neighbors(y+h)
        filters = [s]+[x]*(a-1)+[w]*(b-1)+[y]*d+[h]
        assert len(filters) == n
        weights = [mass(p, f) for p, f in zip(priors, filters)]
        if not all(weights):
            continue
        price_factor = prod(max(1, P**e/v) for e, v in zip(price, weights))
        if best is None or price_factor < best[0]:
            best = price_factor, filters, weights
    assert best is not None
    factor, filters, weights = best
    score = b*(1-2*P)*P**(a-1)
    assert factor <= 256*max(64, 16*score)**d
    return P, factor, filters, weights, priors, price


def cylinders(a, b, d, table, result):
    P, factor, filters, weights, priors, price = result
    n = a+b+d
    # Enumerate the conditioned law directly, then accumulate the mass of
    # every partially specified word without using the product bound.
    law = {}
    for z in product(*filters):
        w = prod(p[x]/m for x, p, m in zip(z, priors, weights))
        if not w:
            continue
        assert all(allowed(table, z[i], y) for i in range(a) for y in z[a+b-1:-1])
        assert all(allowed(table, z[i], z[-1]) for i in (0, *range(a, a+b-1)))
        law[z] = w
    assert sum(law.values()) == 1
    largest = 0
    for scope in product((None, 0, 1), repeat=n):
        pins = [(i, x) for i, x in enumerate(scope) if x is not None]
        ref = prod(priors[i][x] for i, x in pins)
        val = sum(w for z, w in law.items() if all(z[i] == x for i, x in pins))
        scaled = P**sum(price[i] for i, _ in pins)*val
        assert scaled <= factor*ref
        if ref:
            largest = max(largest, scaled/ref)
    assert largest == factor
    return 3**n


def binary_tables():
    cases = checked = 0
    for table, x, y in product(range(16), range(9), range(9)):
        r = (Q(x, 8), Q(8-x, 8))
        q = (Q(y, 8), Q(8-y, 8))
        for a, b, d in ((1, 1, 2), (1, 7, 3), (2, 3, 2), (3, 8, 3), (4, 16, 2)):
            result = rectangles(a, b, d, table, r, q)
            if result:
                cases += 1
                if (a, b, d) == (2, 3, 2) and (x, y) in ((1, 5), (6, 3), (0, 4)):
                    checked += cylinders(a, b, d, table, result)
    print(cases, "positive-density tables with widths; all 16 masks and 9x9 prior pairs")
    print(checked, "direct cylinder comparisons")


def binary_cover():
    # Matching: the two possible words are the two constant assignments.
    # A cheap cover pins one chosen copy high or the entire b-row low.
    cases = 0
    for a, b, P in product(range(1, 5), range(4, 14), (Q(1, 3), Q(2, 7), Q(1, 2))):
        C = 2
        beta = P**a/(8*C)
        L = (P-beta)/(1-2*beta)
        assert 0 <= L <= P and beta+(1-2*beta)*L == P
        assert L/P <= 1-beta*(1-2*P)/P
        assert C*beta/P**a == Q(1, 8)
        for d in (1, 2, 4, 8):
            def budget(r, q):
                return (min(1, r/P)**(a+b-1) * min(1, q/P**a)**d *
                        min(1, q/P**b))

            assert budget(L, 1-beta)+budget(1-L, beta) <= (L/P)**b + beta/P**a
            cases += 1
    print(cases, "two-word budget comparisons")


def separating_widths():
    # Check the hypotheses of the three-letter obstruction without writing
    # down the exponentially long row or the full law of its assignments.
    C = 10
    delta = Q(1, 16*C)
    for a, order, P in ((32768, 0, Q(1, 2)+delta/16), (10**7, 1, Q(1, 2))):
        assert 2*P-1 <= delta*P/2 and C*delta <= Q(1, 8)
        assert 0 < delta <= Q(1, 16) and 0 < P < 1
        pressure = a**order*(2*P)**a
        assert pressure > 4*C/(delta*P/2*(delta/2))
        print(f"three letters rule out C={C} at a={a}, b=a^{order}*2^a, P={P}")


if __name__ == "__main__":
    binary_tables()
    binary_cover()
    separating_widths()
