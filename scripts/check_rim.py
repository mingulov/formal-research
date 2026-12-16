#!/usr/bin/env python3
"""Check the two ways to save all but one short-site charge.

All masses in an instance are normalized separately by their integer
totals.  The inequalities below are cross-multiplied; no rounded values.
"""
from itertools import product


def routes(p, q, row, r, inv_tau):
    """u=1/r, alpha=1/(128*M*r^2), tau=1/inv_tau."""
    M, P, Q = len(p), sum(p), sum(q)
    assert M == len(q) == len(row) and inv_tau >= 32
    A = 128*M*r*r
    S = A*inv_tau
    col = [sum(x for x, g in zip(p, row) if g >> i & 1) for i in range(M)]
    assert 2*sum(w*y for w, y in zip(q, col)) == P*Q
    degree = [sum(t for i, t in enumerate(q) if g >> i & 1) for g in row]
    ordinary = [i for i, t in enumerate(q) if S*t >= Q]
    macro = any(A*x >= P and r*d >= Q
                and any(g >> i & 1 and 2*inv_tau*col[i] >= (inv_tau-2)*P
                        for i in ordinary)
                for x, g, d in zip(p, row, degree))
    cross = any(
        r*w >= Q and 4*col[j] >= P
        and any(2*col[i] >= P and
                S*sum(x for x, g in zip(p, row)
                      if g >> i & 1 and g >> j & 1) >= P
                for i in ordinary)
        for j, w in enumerate(q))
    return macro, cross


def exhaustive():
    cases = hits = 0
    for p, q in [([1, 1, 1, 1], [1, 1, 1, 1]),
                 ([3, 4, 5, 4], [1, 3, 5, 7]),
                 ([0, 1, 1, 2], [1, 1, 2, 0]),
                 ([65536, 65533, 2, 1], [1, 3, 4, 8]),
                 ([7, 1, 3, 5], [2**23, 2**23-2, 1, 1])]:
        width = [sum(t for i, t in enumerate(q) if m >> i & 1)
                 for m in range(16)]
        for row in product(range(16), repeat=4):
            if 2*sum(x*width[m] for x, m in zip(p, row)) != sum(p)*sum(q):
                continue
            cases += 1
            for inv in (32, 257, 2**20):
                assert any(routes(p, q, row, 4, inv))
                hits += 1
    print(cases, "exact-half four-letter instances;", hits, "dichotomy checks")


def tight(r):
    # M=r. Two nonempty column types; split the low one. The light
    # bridge is below alpha. Only the crossing side of the dichotomy works.
    A = 128*r**3
    eps = 2*r-2
    P = 2*A*eps
    # High mass 1/(2r), surplus 1+eps, low deficit 1 (units 1/P).
    p = [P//2+1, eps] + [1]*(r-3) + [P//2-1-eps-(r-3)]
    q = [1] + [2]*(r-2) + [3]
    row = [1, 2**r-1] + [2**r-2]*(r-2)
    assert sum(p) == P and sum(q) == 2*r
    assert routes(p, q, row, r, 2*P) == (False, True)

    # M=r+1. The same two cheap routes can now fail simultaneously.
    m = r-1
    A = 128*(r+1)*r*r
    P = 4*m*m*A
    z = 2*m-1
    p = [P//2-2*m, P//2-(2*m*m-3*m)] + [z]*m
    q = [1] + [2]*r
    row = [2**(r+1)-3, 2] + [2 | (1 << i) for i in range(2, r+1)]
    assert min(p) > 0 and sum(p) == P and A*z < P
    assert routes(p, q, row, r, 2*P) == (False, False)


if __name__ == "__main__":
    exhaustive()
    for a in range(2, 8):
        tight(2**a)
    print("Crossing-only at 2^a; neither route at 2^a+1 for a=2,...,7.")
