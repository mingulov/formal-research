#!/usr/bin/env python3
"""Independent finite controls for the one-sided pointwise theorem."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod

BITS = (0, 1)


def clipped(s, d, px, py, rel):
    """Enumerate K_{s,d} and every projection, without using moment identities."""
    p = sum(px[i] * py[j] for i, j in rel)
    if not p:
        return 0
    table = {}
    total = avg = 0
    for x in product(BITS, repeat=s):
        prior = prod(px[i] for i in x)
        ok = [j for j in BITS if all((i, j) in rel for i in x)]
        q = sum(py[j] for j in ok)
        v = q / p**s
        weight = min(v, v**d)
        total += prior * weight
        avg += prior * v
        if prior and q:
            for y in product(ok, repeat=d):
                w = prior * weight * prod(py[j] / q for j in y)
                if w:
                    table[x + y] = w
    assert sum(table.values()) == total and avg >= 1
    assert total >= avg - Q(1, 4) if d == 2 else total > 0
    count = 0
    biases = [px] * s + [py] * d
    costs = [1] * s + [s] * d
    for mask in product(BITS, repeat=s + d):
        scope = tuple(i for i, b in enumerate(mask) if b)
        values = defaultdict(int)
        for z, w in table.items():
            values[tuple(z[i] for i in scope)] += w
        scale = p ** sum(costs[i] for i in scope)
        for key, w in values.items():
            base = prod(biases[i][b] for i, b in zip(scope, key))
            assert w * scale <= avg * base
            if d == 2:
                assert 3 * w * scale <= 4 * total * base
            count += 1
    return count


def incidence(m, s):
    """Draw forbidden sets without replacement, off-diagonal vs collision."""
    alphabet = range(2 * m)
    banned = list(map(set, combinations(alphabet, m)))
    reference = Q(comb(2 * m - s, m), len(banned))
    expected = Q(1, 2)**s * (1 - Q(1, 2 * m))
    collisions = 0
    # Enumerate distinct letter sets, since order cannot affect membership.
    for values in combinations(alphabet, s):
        observed = Q(sum(y.isdisjoint(values) for y in banned), len(banned))
        assert observed == reference <= expected
    for x in product(alphabet, repeat=s):
        collisions += int(len(set(x)) < s)
    assert Q(collisions, (2 * m)**s) <= Q(s * s, 2 * m)


def spread(k):
    """One hub, then each child has k-1 additional earlier neighbors."""
    x = Q(3, 4)
    y = Q(1, 4)**k / 2
    p = x * y + (1 - x) * (1 - y)
    r = 1 / (1 + Q(1, 4)**k)
    assert y / p**k <= Q(1, 2) <= r < 1 and (1 - x) / p == r
    for d in (1, 2, 4, 8, 16, 32):
        for parents in (k, 1 + d * (k - 1)):
            assert (y / p**k)**d + ((1 - x) / p)**parents <= 2 * r**min(d, parents)


def main():
    edges = list(product(BITS, repeat=2))
    laws = [(Q(1, 2), Q(1, 2)), (Q(1, 5), Q(14, 15)), (Q(0), Q(1, 7))]
    cases = pins = targets = 0
    for s, d in ((1, 2), (2, 2), (3, 2), (4, 2), (2, 3), (3, 3)):
        for mask in range(1, 16):
            rel = {v for i, v in enumerate(edges) if mask >> i & 1}
            for x, y in laws:
                count = clipped(s, d, (1 - x, x), (1 - y, y), rel)
                cases += int(count > 0)
                pins += count
    for m in range(2, 7):
        for s in range(2, min(m, 4) + 1):
            incidence(m, s)
            targets += 1
    for k in range(1, 10):
        spread(k)
    print(f"{cases} positive rectangles, {pins} nonzero pins, {targets} incidence targets")
    print("Hub inequalities checked for k = 1 through 9")


if __name__ == "__main__":
    main()
