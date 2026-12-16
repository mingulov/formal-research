#!/usr/bin/env python3
"""Exact checks of mixed pins and the need for two-label supports."""
from fractions import Fraction as F
from itertools import combinations, product


def profiles(row, p, q):
    assert len(p) == len(q) == len(row)
    assert min(p) > 0 and min(q) > 0 and sum(p) == sum(q) == 1
    prob = [sum(w for i, w in enumerate(q) if s >> i & 1)
            for s in range(1 << len(q))]
    assert sum(w*prob[s] for w, s in zip(p, row)) == F(1, 2)
    mass = [sum(w for w, g in zip(p, row) if g & s == s)
            for s in range(1 << len(q))]
    return prob, mass


def pair_only():
    """The upper test needs a crossing, not just a singleton crossing."""
    examples = 0
    for a in range(2, 7):
        r = 2**a
        u = F(1, r)
        # Every single label lies below Q. The high one is below P.
        h = 3*u/5
        t = (1-h)/r
        gap = 1-(2*h+(r-1)*t)
        P, Q = h+gap/8, t+gap/(4*(r-1))
        assert h < P < t < Q <= u and 2*P+(r-1)*Q < 1
        eps = min(P, Q-P, 1-(2*P+(r-1)*Q))
        alpha = eps*u/(128*(r+1))
        A = alpha/2
        z = A*(1-2*h)/(1-h)
        tau = (A-z)/2
        assert 0 < tau <= F(1, 32) and alpha*tau < z < alpha
        q = [h] + [t]*r
        p = [F(1, 2)-A, F(1, 2)+A-(r-1)*z] + [z]*(r-1)
        # Row 0 sees every low column, row 1 only H.  The first
        # light bridge serves TWO low columns, every other one serves one.
        row = [(1 << (r+1))-2, 1, 7] + [1 | 1 << i for i in range(3, r+1)]
        assert min(p) > 0 and sum(p) == sum(q) == 1
        deg = [sum(t for i, t in enumerate(q) if s >> i & 1) for s in row]
        assert sum(x*d for x, d in zip(p, deg)) == F(1, 2)
        assert max(q) < Q
        def mass(s):
            return sum(w for w, g in zip(p, row) if g & s == s)
        for x, d, g in zip(p, deg, row):
            for i, weight in enumerate(q):
                if x < alpha or weight < alpha*tau or not g >> i & 1:
                    continue
                e = mass(1 << i)
                assert not (d >= u and e >= F(1, 2)-tau)
                assert not (d >= P and e >= F(1, 2))
        ways = [(i, j) for i, j in combinations(range(r+1), 2)
                if q[i]+q[j] >= Q and mass(1 << i | 1 << j) >= F(1, 4)
                and mass(1 | 1 << i | 1 << j) >= alpha*tau]
        assert ways == [(1, 2)]
        examples += 1
    print(examples, "upper examples requiring a pair, not a singleton")


def witness(L, d):
    a, m = 2, 3
    u, P, Q = F(1, 4), F(3, 16), F(7, 32)
    assert 2*P+m*Q > 1
    D = a*(1-2*P)/(2*P+m*Q-1)
    assert 2*(a+(m+1)*D) <= L
    z = D/(2*L)
    delta = F(a, 2*L)
    x = F(1, 2)-delta-z
    p = [x, 1-x-m*z] + [z]*m
    q = [1-P-m*Q, P] + [Q]*m
    row = [29, 2, 6, 10, 18]
    prob, mass = profiles(row, p, q)
    b = L*(L-1).bit_length()  # b >= L log L
    low = (m+1)*(1-2*delta)**b
    mixed = low + (P/u)**d + m*2*z*(Q/u)**d + m*(2*z)**a
    old = low + (m+1)*(Q/u)**d + m*(2*z)**a
    floor = min((u/P)**d, L*(u/Q)**d, L**a)
    assert floor*mixed <= m+2+m*D+m*D**a
    # As in the earlier tests, taking the union of the d repeated
    # supports cannot raise the pointwise independent cost.
    early = {s: max(F(1), F(1, 2)/mass[s]) for s in range(1, 32) if mass[s]}
    assert min(q)*2**b >= 1
    short = {s: v**(a-1)*max(1, u/prob[s])**d for s, v in early.items()}
    long = {v: v**(b-1) for v in set(early.values())}
    ways = [(s, t) for s, t in product(early, repeat=2) if s | t in early]
    groups = {(short[s]*early[s | t], early[t]) for s, t in ways}
    price = min(x*long[y] for x, y in groups)
    assert 1 <= mixed*price
    assert mixed < old
    return len(ways), old//mixed


if __name__ == "__main__":
    pair_only()
    data = [witness(L, d) for L, d in product((512, 2048), (8, 16, 32, 48, 64))]
    print(len(data), "calibrated lower tests;", sum(n for n, _ in data),
          "compatible pairs; best certified tightening at least",
          max(k for _, k in data), "times")
