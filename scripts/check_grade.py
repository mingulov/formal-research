"""Checks for low-degree and unrestricted ternary nine-point obstructions."""

from itertools import combinations, product
from math import prod
from random import Random

from check_odd import arithmetic


def plane_controls():
    add, mul, power, roots = arithmetic(4)
    points = range(81)
    neg = lambda x: mul(roots[40], x)
    directions = [(0, v, neg(v)) for v in roots if v < neg(v)]
    planes = {frozenset(add(a, b) for a in u for b in v)
              for u, v in combinations(directions, 2)}
    affine = {frozenset(add(x, c) for x in plane)
              for plane in planes for c in points}
    lines = {frozenset(add(x, c) for x in u) for c in points for u in directions}
    assert (len(affine), len(lines)) == (1170, 1080)
    incidences = {line: [plane for plane in affine if line <= plane] for line in lines}
    assert all(len(v) == 13 for v in incidences.values())
    for plane in affine:
        for j in range(8):
            a = 0
            for x in plane:
                a = add(a, power(x, j))
            assert not a
    # Two quartic checks attain the threshold for every translated plane.
    K = {mul(roots[1], x) for x in points if power(x, 9) == x}
    for plane in affine:
        s = 0
        for x in plane:
            s = add(s, power(x, 8))
        assert s not in K

    # One degree-five check fails even with a prescribed affine line.
    digits = [tuple(x//(3**i) % 3 for i in range(4)) for x in points]
    powers = [d for d in product(range(3), repeat=4) if sum(d) <= 5]
    basis = [[prod(u**j for u, j in zip(x, d)) % 3 for d in powers] for x in digits]
    R = Random(91234)
    total = 0
    for _ in range(32):
        coeff = [R.randrange(3) for _ in powers]
        table = [sum(a*b for a, b in zip(row, coeff)) % 3 for row in basis]
        good = {plane for plane in affine if sum(table[x] for x in plane) % 3 == 0}
        for family in incidences.values():
            assert any(p in good for p in family)
            total += 1
    print(len(affine), "planes;", len(lines), "lines;", total, "prescribed-line checks")

    # If the degree cap is dropped, a point mass hits every plane through
    # the origin. It still misses a plane parallel to every direction.
    for u in directions:
        assert all(0 in p for p in incidences[frozenset(u)])
        assert any(not ({add(x, a) for x in u} & {0}) and
                   any(0 not in p for p in incidences[frozenset(add(x, a) for x in u)])
                   for a in points)


def line_controls():
    vec = list(product(range(3), repeat=2))
    index = {x: i for i, x in enumerate(vec)}

    def op(i, j, s=1):
        return index[tuple((x+s*y) % 3 for x, y in zip(vec[i], vec[j]))]

    lines = {(a, b, c) for a, b, c in combinations(range(9), 3) if not op(op(a,b),c)}
    assert len(lines) == 12
    count = 0
    for g in product(range(3), repeat=9):
        sums = [(g[a]+g[b]+g[c]) % 3 for a, b, c in lines]
        assert (sum(s*s for s in sums) - sum(g)**2) % 3 == 0
        if 0 in sums:
            continue
        count += 1
        assert not sum(g) % 3
        q = [(g[0]+g[i]+g[op(0,i,-1)]) % 3 for i in range(9)]
        assert all(q[1:]) and all(
            not (q[op(a,b)]+q[op(a,b,-1)]+q[a]+q[b]) % 3
            for a, b in product(range(9), repeat=2))
    assert count > 0  # order nine itself is too small for the line theorem
    print(3**9, "colorings;", count, "without any balanced line")


if __name__ == "__main__":
    plane_controls()
    line_controls()
