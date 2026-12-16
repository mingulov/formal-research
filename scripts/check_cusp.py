#!/usr/bin/env python3
"""Rational controls for the critical weighted alphabet, no float/log calls."""
from fractions import Fraction as Q
from itertools import product


def barrier(left, right, masks):
    """Check cheap-edge existence directly, not the counting argument."""
    n = len(left)
    assert n == len(right) <= 5
    l, r = sum(left), sum(right)
    widths = {m: sum(t for i, t in enumerate(right) if m >> i & 1)
              for m in masks}
    cases = hits = 0
    for row in product(masks, repeat=n):
        if 2*sum(x*widths[m] for x, m in zip(left, row)) != l*r:
            continue
        cases += 1
        col = [sum(x for x, m in zip(left, row) if m >> i & 1)
               for i in range(n)]
        # a=2, M=5; tau=1/s, eta=tau/8000, rho=tau^2/8000.
        for s in (4, 17, 129):
            assert any(
                m >> i & 1 and 4*widths[m] >= r and 8000*s*s*y >= r
                and ((20*x >= l and 2*s*col[i] >= (s-2)*l)
                     or (8000*s*x >= l and 2*col[i] >= l))
                for x, m in zip(left, row) for i, y in enumerate(right))
            hits += 1
    assert cases
    return cases, hits


def edges():
    profiles = [
        ([3, 4, 5, 4], [1, 3, 5, 7]),
        ([0, 1, 1, 2], [1, 1, 2, 0]),
        ([8, 5, 1, 1, 1], [1, 2, 2, 2, 2]),
        ([10**9-3, 10**9, 1, 1, 1], [1, 1, 10**9-2, 10**9, 0]),
        ([20, 14, 2, 2, 2], [1, 3, 4, 6, 6]),
    ]
    cases = checks = 0
    for p, q in profiles:
        masks = (list(range(16)) if len(p) == 4 else
                 [0, 31] + [1 << i for i in range(5)] +
                 [31 ^ (1 << i) for i in range(5)])
        a, b = barrier(p, q, masks)
        cases += a
        checks += b
    print(cases, "exact half relations;", checks, "cheap-edge checks")


def witness(a, L):
    """All common-support pairs. Earlier row zero sees every low label."""
    m = 2**a-1
    n = m+2
    den = 4*m*m*L
    z = 2*m-1
    p = [den//2-2*m, den//2-(2*m*m-3*m)] + [z]*m
    q = [1] + [2]*(m+1)
    row = [(1 << n)-3, 2] + [2 | (1 << i) for i in range(2, n)]
    assert min(p) > 0 and sum(p) == den
    col = [sum(x for x, r in zip(p, row) if r >> i & 1) for i in range(n)]
    assert 2*sum(y*v for y, v in zip(q, col)) == den*sum(q)
    assert col[0] < den//2 < col[1] and set(col[2:]) == {den//2-1}

    # j >= log L. Long and short terms are both at most L^(-a).
    j = (L-1).bit_length()
    b = 2*m*m*a*L*j
    d = (2*m+3)*a*j
    r = m+1
    low = Q(den-2, den)**b
    pin = Q(2*r, sum(q))**d
    light = Q(2*z, den)**a
    assert max(low, pin, light)*L**a <= 1
    cover = r*(low+pin) + m*light
    assert L**a*cover <= 3*m+2

    # A union of the d short supports can only decrease their price.
    # All later masks have enough probability to pay the single hub.
    assert 2**b >= sum(q)
    common = {}
    for s in range(1, 1 << n):
        mass = sum(x for x, t in zip(p, row) if t & s == s)
        if mass:
            common[s] = mass
    earlier = {v: max(Q(1), Q(den, 2*v)) for v in set(common.values())}
    short, hub = {}, {}
    for s, v in common.items():
        mass = sum(y for i, y in enumerate(q) if s >> i & 1)
        short[s] = earlier[v]**(a-1)*max(Q(1), Q(sum(q), r*mass))**d
        hub[v] = None
    hub = {v: earlier[v]**(b-1) for v in hub}
    # Group equal rational terms before multiplying large powers.
    pairs = 0
    groups = set()
    for s, t in product(common, repeat=2):
        v = common.get(s | t)
        if v:
            groups.add((short[s]*earlier[v], common[t]))
            pairs += 1
    price = min(s*hub[t] for s, t in groups)
    assert 1 <= price*cover
    # The light row and its two neighbors give a feasible upper cost.
    assert price*light <= 1
    return pairs


if __name__ == "__main__":
    edges()
    cases = [(2, 2), (2, 7), (2, 32), (2, 127), (3, 2), (3, 7), (3, 16)]
    print(len(cases), "positive witnesses;", sum(witness(*x) for x in cases),
          "compatible support pairs")
