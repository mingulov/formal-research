#!/usr/bin/env python3
"""Independent all-cylinder controls, standard library and exact arithmetic."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod


def star(d, x, y, relation):
    """Enumerate all assignments, then project by every mask."""
    px, py = (1 - x, x), (1 - y, y)
    q = [sum(py[j] for j in range(2) if (i, j) in relation) for i in range(2)]
    p = sum(px[i] * q[i] for i in range(2))
    if not p:
        return 0
    g = [min(v / p, (v / p) ** d) for v in q]
    z = sum(px[i] * g[i] for i in range(2))
    assert 0 < z <= 1
    if d == 2:
        assert z >= Q(3, 4)
    law = {}
    base = {}
    for point in product(range(2), repeat=d + 1):
        a, *leaves = point
        base[point] = px[a] * prod(py[b] for b in leaves)
        if q[a] and all((a, b) in relation for b in leaves):
            law[point] = base[point] * g[a] / z / q[a] ** d
    assert sum(law.values()) == sum(base.values()) == 1
    count = 0
    for keep in product(range(2), repeat=d + 1):
        prior, sample = defaultdict(int), defaultdict(int)
        for point, mass in base.items():
            label = tuple(a for a, yes in zip(point, keep) if yes)
            prior[label] += mass
            sample[label] += law.get(point, 0)
        for label in prior:
            assert sample[label] * p ** len(label) * z <= prior[label]
            count += 1
    return count


def ring(t):
    """Specify the ordinary cycle first, independently of the Lean indexing."""
    n = 4 * t
    edges = [(i, (i + 1) % n) for i in range(n)]
    x, y = Q(15, 31), Q(1, 32)
    p = x + (1 - x) * y
    assert p == Q(1, 2)
    tests, cost = [], 0
    for mask in product(range(2), repeat=t):
        sites = set()
        for j, b in enumerate(mask):
            sites.update([4 * j + 2] if b else [4 * j + 1, 4 * j + 3])
        tests.append(sites)
        cost += prod(x / p if k % 2 == 0 else y / p**2 for k in sites)
    assert cost == Q(1951, 1984) ** t < 1
    count = 0
    for point in product(range(2), repeat=n):
        if all(point[i] or point[j] for i, j in edges):
            assert any(all(point[k] for k in test) for test in tests)
            count += 1
    return count


def main():
    laws = (Q(0), Q(1, 29), Q(1, 2), Q(1))
    edges = list(product(range(2), repeat=2))
    cases = cylinders = 0
    for mask in range(16):
        relation = {e for i, e in enumerate(edges) if mask >> i & 1}
        for d, x, y in product((2, 3, 4), laws, laws):
            checked = star(d, x, y, relation)
            cases += int(checked > 0)
            cylinders += checked
    print(f"{cases} positive instances; {cylinders} cylinders")
    print("Covered assignments for cycles of lengths 4, 8, 12, 16:",
          [ring(t) for t in range(1, 5)])


if __name__ == "__main__":
    main()
