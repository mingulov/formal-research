#!/usr/bin/env python3
"""Rational checks for the ternary transition, with no log/float calls."""
from fractions import Fraction as Q
from itertools import product


def bill(row, left, right, a, b, d):
    """Minimize over all nonempty short and hub supports.

    No symmetry assumption: replacing all d short supports by their
    union preserves the intersection of their neighborhoods and can
    only reduce the pointwise budget.
    """
    assert sum(left) == sum(right) == 1
    q = [sum(y for i, y in enumerate(right) if mask >> i & 1)
         for mask in range(8)]
    assert sum(x*q[r] for x, r in zip(left, row)) == Q(1, 2)
    p = [sum(x for x, r in zip(left, row) if r & mask == mask)
         for mask in range(8)]
    cost = lambda v, k: max(1, Q(1, 2**k)/v)
    shared = {m: cost(p[m], 1) for m in range(1, 8) if p[m]}
    short = {m: v**(a-1)*cost(q[m], a)**d for m, v in shared.items() if q[m]}
    hub = {m: v**(b-1)*cost(q[m], b) for m, v in shared.items() if q[m]}
    prices = [u*v*shared[y | z] for y, u in short.items() for z, v in hub.items()
              if y | z in shared]
    return min(prices), len(prices)


def check(cost, a, b, d):
    # m/2 <= log(t) <= m+1. Compare after raising to d+1.
    t = max(Q(1), Q(b, 2**a))
    m = (int(t)).bit_length()-1
    lower, upper = t/(m+2), t/(1+Q(m, 2))
    assert upper**d <= (16*cost)**(d+1)
    # A tighter numerical screen than the deliberately loose Lean envelope.
    assert cost**(d+1) <= 64**(d+1)*lower**d


def exhaustive():
    total = pairs = 0
    shapes = [(2, 2, 1), (2, 53, 2), (2, 171, 15), (3, 53, 6), (5, 127, 1)]
    for left, right in [([1, 1, 2], [1, 2, 1]), ([0, 1, 3], [2, 2, 0]),
                        ([3, 4, 5], [4, 5, 3]), ([5, 5, 6], [7, 1, 8]),
                        ([9, 9, 2], [4, 4, 12])]:
        for row in product(range(8), repeat=3):
            e = sum(x*y for x, mask in zip(left, row)
                    for i, y in enumerate(right) if mask >> i & 1)
            if e*2 != sum(left)*sum(right):
                continue
            p = [Q(x, sum(left)) for x in left]
            q = [Q(y, sum(right)) for y in right]
            for a, b, d in shapes:
                cost, n = bill(row, p, q, a, b, d)
                check(cost, a, b, d)
                total += 1
                pairs += n
    print(total, "exact-density cases;", pairs, "compatible support pairs")


def bridge():
    total = pairs = 0
    for a, d, s in product([2, 3, 4], [1, 2, 3], [1, 2, 3]):
        C = s**d
        b = 4*C*s*(1+C.bit_length())*(2**a)
        beta, eps = Q(1, 2*s*2**a), Q(1, 4*C)
        delta = beta*eps/(1-2*beta)
        p = [eps, Q(1, 2)-delta-eps, Q(1, 2)+delta]
        # Split low mass over two clones: full support on both sides.
        q = [beta, (1-beta)/3, 2*(1-beta)/3]
        cost, n = bill([7, 6, 1], p, q, a, b, d)
        check(cost, a, b, d)
        cover = (beta*2**a)**d + (1-2*delta)**b + 2*eps
        assert Q(C, 2) <= 1/cover <= cost <= 16*C
        total += 1
        pairs += n
    print(total, "full-support covers;", pairs, "support pairs")


if __name__ == "__main__":
    exhaustive()
    bridge()
