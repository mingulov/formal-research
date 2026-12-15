#!/usr/bin/env python3
"""Exact fork prices straddling 1, but locally indistinguishable in both directions.

No LP or proof assistant dependencies. Check the marginal inequalities of
a primal witness and the weight and support of a strict cylinder cover.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import lcm


def check(r):
    assert r >= 4 and r % 2 == 0
    p = Q(1, 3)
    tags = [x for x in range(2**r) if x.bit_count() % 2 == 0]
    blocks = list(product(range(r), tags))
    atoms = list(range(6)) + blocks
    marker = Q(1, 24 * (r + 1))
    eps = Q(1, 1000 * (r + 2) * len(tags))
    beta = dict(enumerate([Q(1, 48), Q(7, 48) - marker, p - marker,
                           Q(1, 2) + (3 - r) * marker, Q(0), Q(0)]))
    beta.update({(j, y): marker / (len(tags) * (1 + (j < 2))) for j, y in blocks})
    assert sum(beta.values()) == 1 and min(beta.values()) >= 0
    common = {0, 1} | {(j, y) for j, y in blocks if j < 2}
    mass = lambda S: sum((beta[y] for y in S), Q(0))
    assert mass(common) == p / 2
    quiet = {(i, x) for i, x in blocks if x < 4}
    loud = set(blocks) - quiet
    direct = {4, 5} | quiet
    exempt = {0} | loud

    def table(delta):
        masks = {0: set(atoms), 1: common, 2: {0}, 3: {0, 1},
                 4: common - {(0, y) for y in tags},
                 5: common - {(1, y) for y in tags}}
        for i, x in blocks:
            allow = {2}
            for j, y in blocks:
                bit = (x >> j) & 1
                if j < 2:
                    bit ^= ((y >> i) & 1) ^ (delta * (i == j == 0)) ^ 1
                if bit:
                    allow.add((j, y))
            masks[i, x] = allow
        return masks

    no, yes = table(0), table(1)
    escape = {x: (mass(no[x])**2 - mass(no[x] & common)**2) / p**2
              for x in atoms}
    assert all(0 <= escape[x] <= 1 for x in direct)
    alpha = {x: eps for x in direct | loud}
    alpha[0] = Q(1, 4) - eps * (len(loud) + sum(escape[x] for x in quiet))
    alpha[1] = p - eps
    reserve = 1 - sum(alpha.values())
    spare = p - sum(alpha[x] * mass(no[x]) for x in alpha)
    alpha[3] = (spare - reserve * beta[0]) / beta[1]
    alpha[2] = reserve - alpha[3]
    assert sum(alpha.values()) == 1 and min(alpha.values()) > 0
    for masks in no, yes:
        assert sum(alpha[x] * mass(masks[x]) for x in atoms) == p
    denom = lcm(*(w.denominator for w in [*alpha.values(), *beta.values()]))

    # Each block contributes an integral multiple of 1/mesh on
    # every row, despite its own atoms having a finer mesh.
    mesh = 96 * (r + 1)
    width = mesh**2 * (14 * r + 10) * 1000 * (r + 2) * len(tags)
    for masks in no, yes:
        for x in atoms:
            for S in (masks[x], masks[x] & common):
                assert (mesh * mass(S)).denominator == 1
    assert width % denom == 0
    k = r - 2
    assert 2**k <= denom <= width <= 3_000_000_000 * (k + 6)**4 * 2**k
    assert (width**2 * p).denominator == 1

    def label(x):
        return 0 if isinstance(x, int) else x[0]

    for t in range(1, r):
        def flip(x):
            if isinstance(x, tuple) and x[0] == 0:
                return 0, x[1] ^ 1 ^ (1 << t)
            return x
        for x in atoms:
            assert flip(flip(x)) == x
            assert alpha[flip(x)] == alpha[x] and beta[flip(x)] == beta[x]
            for y in atoms:
                if label(x) != t:
                    assert (y in no[x]) == (flip(y) in yes[x])
                if label(y) != t:
                    assert (y in no[x]) == (y in yes[flip(x)])

    # Pay exempt centers, all other accepted words leaving common,
    # then all common words except one; pay that word with the core row.
    y0, y1 = (0, 0), (1, 2**r - 1)
    assert {x for x in atoms if x not in exempt and {y0, y1} <= no[x]} == {1}
    cap = beta[y0] * beta[y1] / p**2
    cost = sum(alpha[x] * (1 if x in exempt else escape[x]) for x in atoms) / p
    cost += (mass(common) / p)**2 - cap + cap * alpha[1] / p
    assert 0 < 1 - cost == eps * cap / p

    # Accumulate all nonzero cylinders. Every omitted one costs zero.
    pins = defaultdict(Q)
    rows = 0

    def add(x, y, z, value):
        nonlocal rows
        assert {y, z} <= yes[x] and value > 0
        rows += 1
        for u, v, w in product((x, None), (y, None), (z, None)):
            pins[u, v, w] += value

    outside = {x for x in atoms if beta[x]} - common
    for y in outside:
        for z in common | outside:
            m = mass(common) if z in common else 1 - mass(common)
            t = alpha[0] / p * beta[y] / (1 - mass(common)) * beta[z] / m / 4
            add(0, y, z, t)
            add(0, z, y, t)
    for x in loud:
        Z = yes[x] - common
        m = mass(Z)
        assert m >= p
        for y, z in product(Z, repeat=2):
            add(x, y, z, eps / p * beta[y] * beta[z] / m**2)
    for x in direct:
        assert mass(yes[x]) <= p
        for y, z in product(yes[x], repeat=2):
            if not {y, z} <= common:
                add(x, y, z, eps / p * beta[y] * beta[z] / p**2)
    for y, z in product(common, repeat=2):
        price = beta[y] * beta[z] / p**3
        add(1, y, z, alpha[1] * price)
        owner = next(x for x in direct if {y, z} <= yes[x])
        add(owner, y, z, eps * price)
    assert pins[None, None, None] == 1
    for (x, y, z), value in pins.items():
        limit = ((1 if x is None else alpha[x] / p) *
                 (1 if y is None else beta[y] / p) *
                 (1 if z is None else beta[z] / p))
        assert value <= limit
    print(f"r={r} k={r-2} n={denom} width={width} gap>={1-cost} "
          f"summands={rows} cylinders={len(pins)}")
    return len(pins)


if __name__ == "__main__":
    print("nonzero cylinders", sum(check(r) for r in (4, 6)))
