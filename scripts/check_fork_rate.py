#!/usr/bin/env python3
"""Exhaustive small binary checks of the branching criterion and sampler.

The control enumerates full assignments and their projections; the Lean
proof does not call it. Standard library only, probabilities are rational.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod

BITS = (0, 1)


def law(t):
    return (1 - t, t)


def normalized(p, keep):
    apply = {x: w for x, w in p.items() if w and keep(x)}
    z = sum(apply.values())
    assert z > 0
    return {x: w / z for x, w in apply.items()}


def projected(sample, biases, costs, edge, factor):
    """Check all pins, reducing zeros by restricting to sample support."""
    n = len(biases)
    assert sum(sample.values()) == 1
    count = 0
    for mask in product(BITS, repeat=n):
        scope = tuple(i for i, b in enumerate(mask) if b)
        values = defaultdict(int)
        for z, mass in sample.items():
            values[tuple(z[i] for i in scope)] += mass
        scale = edge ** sum(costs[i] for i in scope)
        for key, mass in values.items():
            prior = prod(biases[i][b] for i, b in zip(scope, key))
            assert scale * mass <= factor * prior
            count += 1
    return count


def layers(rows, px, py, rel, p, k, m):
    """An explicit core sampler, searched independently over the two anchors."""
    n = len(rows)
    dep = k * k
    height = 1 - Q(1, 2 * (k + 1))
    eps = Q(1, 32 * (dep + 1) * (k + 1)**2)
    threshold = Q(1, 4 * (dep + 1))
    active = set().union(*rows)
    used = sum(bool(r) for r in rows)

    def common(xs):
        return sum(py[y] for y in BITS if all((x, y) in rel for x in xs))

    def risk(q, d):
        return sum(prod(q[x] for x in xs) for xs in product(BITS, repeat=d)
                   if common(xs) < eps * p**d)

    for y in BITS:
        z = sum(px[x] for x in BITS if (x, y) in rel)
        if z < height * p:
            continue
        q = tuple(px[x] / z if (x, y) in rel else 0 for x in BITS)
        if all(risk(q, d) <= threshold for d in range(1, k + 1)):
            break
    else:
        raise AssertionError("no anchor")

    first = {xs: prod((q if i in active else px)[x] for i, x in enumerate(xs))
             for xs in product(BITS, repeat=m)}

    def safe(xs):
        return all(common(tuple(xs[i] for i in r)) >= eps * p**len(r) for r in rows)

    assert sum(w for xs, w in first.items() if safe(xs)) >= Q(1, 2)**used
    first = normalized(first, safe)
    rest = {ys: prod(py[y] for y in ys) for ys in product(BITS, repeat=n)}
    result = {}
    for xs, w in first.items():
        def accepted(ys):
            return all((xs[i], ys[j]) in rel for j, r in enumerate(rows) for i in r)
        for ys, v in normalized(rest, accepted).items():
            result[xs + ys] = w * v
    return result


def test(rows, m, px, py, rel):
    p = sum(px[i] * py[j] for i, j in rel)
    if not p:
        return None
    n = len(rows)
    children = [{j for j, r in enumerate(rows) if i in r} for i in range(m)]
    forks = {i for i in range(m) if len(children[i]) > 1}
    core = set().union(*(children[i] for i in forks))
    k = max(map(len, rows + children))
    assert len(core) <= k * len(forks)
    costs = [int(bool(r)) for r in children] + list(map(len, rows))
    biases = [px] * m + [py] * n
    base = {z: prod(biases[i][x] for i, x in enumerate(z))
            for z in product(BITS, repeat=n + m)}
    fringe = normalized(base, lambda z: all(
        (z[i], z[m + j]) in rel for j in range(n) if j not in core for i in rows[j]))
    if forks:
        inside = [r if j in core else set() for j, r in enumerate(rows)]
        first = layers(inside, px, py, rel, p, k, m)
        use = set().union(*inside) | {m + j for j in core}
        sample = defaultdict(int)
        for a, va in first.items():
            for b, vb in fringe.items():
                sample[tuple(a[i] if i in use else b[i] for i in range(m + n))] += va * vb
    else:
        sample = fringe
    assert all(all((z[i], z[m + j]) in rel for j, r in enumerate(rows) for i in r)
               for z in sample)
    factor = (128 * (k * k + 1) * (k + 1)**2)**len(core)
    return bool(forks), projected(sample, biases, costs, p, factor)


def charge(rows, m):
    """Build the binary certificate, not the constructed primal sampler."""
    k = max(map(len, rows))
    if not k:
        return
    p = 1 - Q(1, 2 * (k + 1))
    b = (1 - p) / 8
    a = (p - b) / (1 - b)
    assert a + (1 - a) * b == p
    price = a / p + (b / p**k)**2
    assert price <= 1 - (1 - p)**2 / 16 < 1
    chosen, occupied, forks = [], set(), 0
    for i in range(m):
        tips = [j for j, r in enumerate(rows) if i in r][:2]
        if len(tips) == 2:
            forks += 1
            if occupied.isdisjoint(tips):
                chosen.append((i, tips))
                occupied.update(tips)
    assert forks <= 2 * k * len(chosen)
    for z in product(BITS, repeat=len(rows) + m):
        if all(z[i] or z[m + j] for j, r in enumerate(rows) for i in r):
            assert all(z[i] or all(z[m + j] for j in tips) for i, tips in chosen)


def main():
    unit = forked = pins = 0
    pairs = list(product(BITS, repeat=2))
    choices = [(Q(1, 2), Q(1, 2)), (Q(1, 31), Q(12, 13)), (Q(0), Q(1))]
    for m, n in [(2, 2), (3, 3)]:
        for mask in range(1 << (m * n)):
            rows = [{i for i in range(m) if mask >> (j * m + i) & 1} for j in range(n)]
            charge(rows, m)
            if m == 3 and mask % 17:
                continue
            for r in range(1, 16):
                rel = {v for i, v in enumerate(pairs) if r >> i & 1}
                for x, y in (choices if m == 2 else choices[1:2]):
                    result = test(rows, m, law(x), law(y), rel)
                    if result:
                        fork, count = result
                        unit += not fork
                        forked += fork
                        pins += count
    print(f"528 patterns; {unit} unit and {forked} forked laws; {pins} nonzero pins")


if __name__ == "__main__":
    main()
