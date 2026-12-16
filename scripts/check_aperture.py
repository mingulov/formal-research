#!/usr/bin/env python3
"""Exact finite controls for the cap-density transition. No proof by sampling."""
from fractions import Fraction as Q
from itertools import product


def tables(m):
    """Enumerate every m x m table and test both rectangle formulations."""
    full = (1 << m) - 1
    sets = range(1 << m)
    areas = {}
    for mask in range(1 << (m*m)):
        rows = [mask >> (m*i) & full for i in range(m)]
        viable = {y: sum(1 << i for i, r in enumerate(rows) if r & y == y)
                  for y in sets}
        area = max(x.bit_count()*y.bit_count() for x, y in product(sets, repeat=2)
                   if all(rows[i] & y == y for i in range(m) if x >> i & 1))
        assert area == max(y.bit_count()*x.bit_count() for y, x in viable.items())
        areas[mask] = area
        yield mask, viable, area
    tests = 0
    for rho in (Q(1, 4), Q(2, 3), Q(9, 10)):
        probability = {t: rho**t.bit_count()*(1-rho)**(m*m-t.bit_count())
                       for t in areas}
        assert sum(probability.values()) == 1
        assert sum(mass*t.bit_count() for t, mass in probability.items()) == rho*m*m
        for r in range(1, m+2):
            bad = sum(probability[t] for t in areas if areas[t] >= r*m)
            # Sum the individual rectangle probabilities, not just their count.
            bound = sum(rho**(x.bit_count()*y.bit_count())
                        for x, y in product(sets, repeat=2)
                        if x.bit_count()*y.bit_count() >= r*m)
            assert bad <= bound <= (4*rho**r)**m
            tests += 1
    print(len(areas), "tables of width", m, "and", tests, "union tests")


def sectors(m):
    """Exhaust later subset pairs after collapsing identical low columns."""
    top = (1 << m) - 1
    sets = range(1, (top+1)*2)
    accepted = pairs = force = 0
    beta = Q(1, 4)
    for mask, v, area in tables(m):
        r = area//m + 1
        for P, h in [(Q(1, 3), Q(5, 6)), (Q(1, 2), Q(2, 3)), (Q(3, 4), Q(11, 12))]:
            D = h*Q(mask.bit_count(), m*m)
            L = (P-beta*D)/(1-beta)
            if not (0 <= L < P < D and L+h > 1):
                continue
            priors = (L+h-1, 1-h, 1-L)
            left = [q/m for q in priors for _ in range(m)]
            right = [beta/m]*m + [1-beta]
            # Layers 0,2 see the matrix; layers 0,1 see the low column.
            edges = [(mask >> (m*i) & top if t != 1 else 0) |
                     (top+1 if t != 2 else 0)
                     for t in range(3) for i in range(m)]
            assert sum(left) == sum(right) == 1
            assert sum(x*y for u, x in enumerate(left) for j, y in enumerate(right)
                       if edges[u] >> j & 1) == P
            earlier = {y: sum(x for e, x in zip(edges, left) if e & y == y)
                       for y in sets}
            late = {y: sum(x for j, x in enumerate(right) if y >> j & 1)
                    for y in sets}
            accepted += 1
            for a, b, d in ((1, 2, 3), (6, 96, 2), (144, 144, 1)):
                for y, z in product(sets, repeat=2):
                    X, Z, G = earlier[y], earlier[z], earlier[y | z]
                    if not G:
                        continue
                    C = (max(1, P/X)**(a-1)*max(1, P/Z)**(b-1)*max(1, P/G) *
                         max(1, P**a/late[y])**d*max(1, P**b/late[z]))
                    assert P <= C*G and P**a <= C*late[y] and P**b <= C*late[z]
                    assert P**a <= C*X**a and P**b <= C*Z**b
                    if y <= top:
                        assert G <= Q(v[y].bit_count(), m)
                        assert m*P**a <= C*C*beta*r/P
                    elif z <= top:
                        assert G <= L+h-1
                    w = b if P <= Q(1, 2) else a
                    if C*(L/P)**w <= Q(1, 4) and (P > Q(1, 2) or C*(L+h-1) < P):
                        assert y <= top
                        force += 1
                    pairs += 1
    assert force
    print(accepted, "two-sector targets;", pairs, "paid pairs;", force, "forced-high")


def drift():
    """Approaching 1/2 from above defeats a pointwise short-width rule."""
    for i in range(3, 13):
        a = 2**i
        b, N = a*a, 2**a//a
        P = Q(1, 2)+Q(1, 10*a)
        assert 1 < a*N*P**a < Q(5, 4)
        assert b*N*P**a > a and P > Q(1, 2)
        for target in [Q(1, 3), Q(1, 2), Q(2, 3)]:
            w = b if target <= Q(1, 2) else a
            cap = 1//(w*target**a)
            assert w*cap*target**a <= 1 < w*(cap+1)*target**a
    print("10 drift checks and 30 exact cutoff floors")


if __name__ == "__main__":
    sectors(2)
    sectors(3)
    drift()
