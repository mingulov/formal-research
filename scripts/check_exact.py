#!/usr/bin/env python3
"""Independent exact controls for the finite star theorem.

Enumerate the whole supported joint law and every cylinder, without
using any of the product or convexity inequalities in the Lean proof.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod


def test(alpha, beta, allowed, d):
    degrees = [sum(beta[v] for v in row) for row in allowed]
    p = sum(a * b for a, b in zip(alpha, degrees))
    if not 0 < p < 1:
        return
    rows = range(len(alpha))
    mass = defaultdict(Q)
    claims = {Q(1)}
    stats["instances"] += 1

    def plain(row, weight):
        for x in product(allowed[row], repeat=d):
            mass[row, x] += weight * prod(beta[v] / degrees[row] for v in x)

    # Reconstruct the coupling of rows independently from their signed masses.
    above = {i: alpha[i] * (degrees[i] - p) for i in rows if degrees[i] > p}
    below = {i: alpha[i] * (p - degrees[i]) for i in rows if degrees[i] < p}
    assert sum(above.values()) == sum(below.values())
    for i in rows:
        if degrees[i] == p:
            plain(i, alpha[i])
    for h, excess in above.items():
        for l, short in below.items():
            b, c = degrees[l], degrees[h]
            g = excess * short / sum(above.values())
            weight = g / (p - b) + g / (c - p)
            a = (p - b) / (c - b)
            q = b / p
            a0 = (p - b) / (1 - b)
            claims.add(a0 / p + min(1, (1 - a0) / p) * q**d)
            if a >= p:
                plain(h, weight)
                continue
            t = min(1, d * (c - p) / b)
            high = a / p
            low = min(1 - high, q**d * min((1 - a) / p, 1 - high + t * high))
            assert high + low == min(1, high + q**d * min(1, (1 - a) / p))
            stats["partial redraw"] += int(0 < t < 1)
            high_only = allowed[h] - allowed[l]
            stats["nonnested"] += int(bool(allowed[l] - allowed[h]))
            extra = sum(beta[v] for v in high_only)
            nu = {v: beta[v] / extra if v in high_only else 0 for v in allowed[h]}
            gamma = {v: (beta[v] - (c - p) * nu[v]) / p for v in allowed[h]}
            assert min(gamma.values()) >= 0 and sum(gamma.values()) == 1
            plain(l, weight * low)
            for x in product(allowed[h], repeat=d):
                z = (1 - t) * prod(gamma[v] for v in x)
                for i in range(d):
                    z += Q(t, d) * prod((nu if i == j else gamma)[v] for j, v in enumerate(x))
                mass[h, x] += weight * high * z

    # Compare every pin, including a fixed row by itself and leaves without a row.
    total = sum(mass.values())
    assert 0 < min(claims) <= total <= 1
    if len(alpha) == 2 and allowed == [{1}, {0, 1}]:
        assert total == min(claims)
        if total < 1:
            stats["later active" if 1 - alpha[1] > p else "mixed active"] += 1
    pins = defaultdict(Q)
    for (row, x), z in mass.items():
        assert z >= 0 and set(x) <= allowed[row]
        for mask in product((False, True), repeat=d + 1):
            pins[tuple(v if pin else None for v, pin in zip((row,) + x, mask))] += z
    for (row, *x), z in pins.items():
        prior = (1 if row is None else alpha[row]) * prod(beta[v] for v in x if v is not None)
        assert p ** (int(row is not None) + sum(v is not None for v in x)) * z <= prior
    stats["pins"] += len(pins)


stats = Counter()
for d in (2, 3):
    for bits in range(512):
        graph = [{v for v in range(3) if (bits >> (3*i + v)) & 1} for i in range(3)]
        test([Q(1, 7), Q(2, 7), Q(4, 7)], [Q(1, 6), Q(1, 3), Q(1, 2)], graph, d)
for d in (2, 3, 4):
    for i, j in product(range(1, 12), repeat=2):
        test([1 - Q(i, 12), Q(i, 12)], [1 - Q(j, 12), Q(j, 12)], [{1}, {0, 1}], d)
assert min(stats.values()) > 0 and len(stats) == 6
print(dict(stats))
