#!/usr/bin/env python3
"""Independent finite checks for the fixed-density copy-count transition."""
from fractions import Fraction as Q
from itertools import product


def square():
    """Compare the full support search to the single-edge certificate."""
    uniform = [Q(1, 3)]*3
    laws = [(uniform, uniform),
            ([Q(1, 2), Q(1, 3), Q(1, 6)], [Q(3, 4), Q(1, 8), Q(1, 8)]),
            ([Q(3, 5), 0, Q(2, 5)], [0, Q(7, 10), Q(3, 10)])]
    cases = supports = missing = unit = 0
    for left, right in laws:
        mass = lambda p, y: sum(p[i] for i in range(3) if y >> i & 1)
        sets = [y for y in range(1, 8) if mass(right, y)]
        for mask in range(1, 512):
            row = [mask >> (3*i) & 7 for i in range(3)]
            D = [mass(right, r) for r in row]
            E = [sum(x for x, r in zip(left, row) if r >> j & 1) for j in range(3)]
            P = sum(x*v for x, v in zip(left, D))
            assert P == sum(y*u for y, u in zip(right, E))
            if not P:
                continue
            common = {y: sum(x for x, r in zip(left, row) if r & y == y) for y in sets}
            edges = [(i, j) for i in range(3) for j in range(3)
                     if left[i] and right[j] and row[i] >> j & 1]
            fee = lambda m, k=1: max(1, P**k/m)
            for a, b, d in [(1, 4, 3), (2, 7, 4), (3, 6, 2), (6, 9, 9)]:
                free = any(D[i] >= P**a and E[j] >= P for i, j in edges)
                if P**(a+1) <= 2*P-1:
                    assert free
                X = {y: fee(t) for y, t in common.items() if t}
                Y = {y: fee(mass(right, y), a) for y in sets}
                H = {z: fee(mass(right, z), b) for z in sets}
                bills = [X[y]**(a-1)*X[z]**(b-1)*X[y | z]*Y[y]**d*H[z]
                         for y, z in product(sets, repeat=2) if y | z in X]
                cost = min(bills)
                edge = min(fee(left[i])*fee(E[j])**(b-1)*fee(D[i], a)**d*fee(right[j], b)
                           for i, j in edges)
                assert edge <= 9*cost and cost <= edge**a
                if not free:
                    k = min(max(fee(D[i], a), fee(E[j])) for i, j in edges)
                    assert k > 1 and k**min(b-1, d) <= 9*cost
                    missing += 1
                if left == right == uniform and 3*P**a <= 1:
                    assert cost == 1
                    unit += 1
                cases += 1
                supports += len(bills)
    print(cases, "target-width cases;", supports, "support pairs;", missing,
          "without a free edge;", unit, "large-width unit cases")


def balanced(P, a):
    """Build the translated incidence table, using exact nonuniform weights."""
    u = P**a
    v = (max(0, (2*P-1)/P)+u)/2
    k, m = v.numerator, v.denominator
    beta = min((u-v)/2, (1-P)/2)
    D = beta + (1-beta)*v
    h = (1-beta-P)/(1-beta-D)
    L = 1-h+h*v
    assert 0 < v < u and 2*P-1 < P*v
    assert P < h < 1 and 0 < beta < 1
    assert D < u and L < P and h*beta + (1-beta)*L == P
    if m > 256:
        return 0
    # Collapse the m identical earlier good labels and m high columns.
    # Every remaining positive atom is represented explicitly.
    left = [h/m]*m + [1-h]
    right = [(1-beta)/m]*m + [beta]
    def hit(i, j):
        if j == m:
            return i < m
        return i == m or (i+j) % m < k
    row = [sum(y for j, y in enumerate(right) if hit(i, j)) for i in range(m+1)]
    col = [sum(x for i, x in enumerate(left) if hit(i, j)) for j in range(m+1)]
    assert row == [D]*m + [1-beta] and col == [L]*m + [h]
    assert sum(x*r for x, r in zip(left, row)) == P
    assert not any(hit(i, j) and row[i] >= u and col[j] >= P
                   for i, j in product(range(m+1), repeat=2))
    return (m+1)**2


def thresholds():
    cases = cells = 0
    for P in [Q(1, 3), Q(1, 2), Q(11, 20), Q(3, 5), Q(8, 13), Q(13, 21)]:
        for a in range(1, 12):
            if a == 2:
                assert (P**3 <= 2*P-1) == (P*P+P >= 1)
            if P**(a+1) > 2*P-1:
                cells += balanced(P, a)
                cases += 1
    print(cases, "exact subcritical witnesses;", cells, "explicit matrix cells")


if __name__ == "__main__":
    square()
    thresholds()
