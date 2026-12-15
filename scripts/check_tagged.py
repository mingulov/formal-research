"""Independent finite pin covers for tagged rectangle targets.

Ordinary letters are numbered 0,...,N-1, and each left entry carries
an independent flag. A right entry is a bit mask on the letters.
Standard library only. Nothing here is an assumption of the proofs.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product
from math import perm, prod


def check(s, d, n, p, v):
    b = p * v
    w = (p - b) / (1 - b)
    left = {(i, j): (w if j else 1-w) / n for i in range(n) for j in (0, 1)}
    right = {z: b**z.bit_count() * (1-b)**(n-z.bit_count()) for z in range(1 << n)}

    def allowed(x, y):
        return x[1] or y >> x[0] & 1

    assert sum(left.values()) == sum(right.values()) == 1
    edge = sum(px * py for x, px in left.items() for y, py in right.items() if allowed(x, y))
    assert edge == p

    cover, repeat = set(), F(0)
    cost = F(0)
    assignments = 0
    law = {}
    for xs in product(left, repeat=s):
        ids = [x[0] for x in xs]
        tagged = [i for i, x in enumerate(xs) if x[1]]
        distinct = len(set(ids)) == s
        prior = prod(left[x] for x in xs)
        if not distinct:
            repeat += prior
        ok = [y for y in right if all(allowed(x, y) for x in xs)]
        q = sum(right[y] for y in ok)
        assert q == b ** len({x[0] for x in xs if not x[1]})
        if not tagged and distinct:
            assert q == b**s
        weight = prior * min(q / p**s, (q / p**s)**d)
        for ys in product(ok, repeat=d):
            assignments += 1
            r = prod(right[y] for y in ys)
            law[xs + ys] = weight * r / q**d
            # Explicit pin cover of every satisfying assignment.
            if tagged:
                key = (tagged[0], xs[tagged[0]])
                price = left[key[1]] / p
            elif not distinct:
                key = ("all-left", xs)
                price = prior / p**s
            else:
                key = ("full", xs, ys)
                price = prior * r / p**(s + s*d)
            if key not in cover:
                cover.add(key)
                cost += price
    assert repeat == 1 - F(perm(n, s), n**s)
    bound = s*w/p + (repeat + v**(s*d))/p**s
    assert cost <= bound <= s*w/p + (F(s*s, n) + v**(s*d))/p**s

    # Check every nonzero cylinder of the earlier clipping construction.
    pins = 0
    norm = sum(law.values())
    largest = F(0)
    for mask in range(1 << (s+d)):
        chosen = [i for i in range(s+d) if mask >> i & 1]
        price = sum(1 if i < s else s for i in chosen)
        masses = {}
        for z, prob in law.items():
            key = tuple(z[i] for i in chosen)
            masses[key] = masses.get(key, 0) + prob
        for key, prob in masses.items():
            prior = prod((left if i < s else right)[a] for i, a in zip(chosen, key))
            largest = max(largest, prob * p**price / (prior * norm))
        pins += len(masses)
    assert cost * largest >= 1
    if d == 2:
        assert largest <= F(4, 3)
    elif d == 3:
        # largest * (1 - 2/(3 sqrt(3))) <= 1
        assert 27 * (largest - 1)**2 <= 4 * largest**2
    return assignments, pins


def scalable():
    # Huge alphabets need no enumeration for the finite inequality.
    # Choose the permission deficit by a rational grid. All costs and
    # comparisons below are exact; decimals only select grid points.
    best = []
    for s, d in ((1, 128), (2, 256), (3, 512), (4, 1024), (8, 2048)):
        p, n = F(1, 4), 2 * 10**14
        with localcontext() as ctx:
            ctx.prec = 40
            x = ((D(d).ln() + s*D(4).ln()) / (-s*d)).exp()
        v = F(round(x * 10**7), 10**7)
        w = p*(1-v)/(1-p*v)
        extra = (F(s*s, n) + v**(s*d)) / p**s
        payment = s*w/p + extra
        assert payment < 1
        if s >= 4:
            assert s*w/p**s + extra >= 1
        best.append((s, d, payment.denominator // payment.numerator))
    print("integer lower bounds from finite tagged targets:", best)


if __name__ == "__main__":
    cases = [(s, d, n) for s in (1, 2, 3) for d in (2, 3) for n in (2, 4)
             if n == 2 or (s <= 2 and d == 2)]
    valid, pins = 0, 0
    for s, d, n in cases:
        for p, v in ((F(1, 2), F(2, 3)), (F(1, 5), F(4, 5))):
            a, b = check(s, d, n, p, v)
            valid += a
            pins += b
    print(len(cases)*2, "instances;", valid, "satisfying assignments;", pins, "nonzero pins")
    scalable()
