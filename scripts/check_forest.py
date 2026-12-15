#!/usr/bin/env python3
"""Independent cylinder and covering tests for disjoint stars of unequal size."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod


def branch(d, p, q):
    """Explicit binary OR offers and a choice of cover; no optimizer."""
    beta = p * q
    a = (p - beta) / (1 - beta)
    if d == 0:
        return {(0,): 1 - a, (1,): a}, [(None,)], [a], [0]
    high = a / p
    low = min(1 - high, q**d, (1 - a) * q**d / p)
    t = min(1, d * (1 - p) / beta)
    law = {(0,) + (1,) * d: low}
    for x in product((0, 1), repeat=d):
        h = sum(x)
        plain = q**h * (1 - q)**(d - h)
        redo = Q(d - h, d) * plain / (1 - q)
        law[1, *x] = high * ((1 - t) * plain + t * redo)
    if high + low == 1:
        cover = [(None,) * (d + 1)]
        stats["unit"] += 1
    else:
        row_pin = 0 if 1 - a < p else None
        stats["later" if row_pin is None else "mixed"] += 1
        cover = [(1,) + (None,) * d, (row_pin,) + (1,) * d]
    return law, cover, [a] + [beta] * d, [1] * (d + 1)


def flatten(xs):
    return sum(xs, ())


def check(ds, p, q):
    parts = [branch(d, p, q) for d in ds]
    priors = sum((x[2] for x in parts), [])
    prices = sum((x[3] for x in parts), [])
    covers = [flatten(xs) for xs in product(*(a[1] for a in parts))]
    masks = list(product((False, True), repeat=len(priors)))
    pins = defaultdict(Q)
    total = 0
    for words in product(*(a[0] for a in parts)):
        x = flatten(words)
        z = prod(a[0][word] for word, a in zip(words, parts))
        assert z >= 0
        # The dual cover must include even the zero-mass satisfying words.
        assert any(all(j is None or j == k for j, k in zip(pin, x)) for pin in covers)
        if z == 0:
            continue
        total += z
        for mask in masks:
            pins[tuple(i if keep else None for i, keep in zip(x, mask))] += z

    def allowance(pin):
        num = prod(v if bit else 1 - v for bit, v in zip(pin, priors) if bit is not None)
        return num / p**sum(c for bit, c in zip(pin, prices) if bit is not None)

    assert total == sum(map(allowance, covers))
    for pin, mass in pins.items():
        assert mass <= allowance(pin)
    stats["cylinders"] += len(pins)
    stats["covers"] += len(covers)


stats = Counter()
for p in (Q(1, 7), Q(3, 5), Q(5, 6), Q(8, 9)):
    for q in (Q(1, 8), Q(1, 2), Q(5, 6)):
        check((2, 3), p, q)
for p, q in ((Q(1, 7), Q(1, 8)), (Q(3, 5), Q(1, 2)), (Q(5, 6), Q(5, 6))):
    check((0, 2, 3), p, q)
    check((1, 2, 3), p, q)
assert min(stats.values()) > 0 and len(stats) == 5
print(dict(stats))

# A rational separation of common-q and independently optimized losses.
# For d>=64 and q<=9/10, the large factor is at least 1/10.
# For q>=9/10 the quadratic is increasing and already exceeds 9/10.
# Thus each pair saves >6/5 on the product of individual guarantees.
assert Q(1, 16) + Q(15, 16)**64 < Q(1, 10) / Q(6, 5)
assert 1 - Q(9, 10) + Q(9, 10)**2 > Q(3, 4) * Q(6, 5)
print("Quadratic plus degree >=64: independent/common price ratio > 6/5")
