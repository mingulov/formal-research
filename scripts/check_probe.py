#!/usr/bin/env python3
"""Independent exact controls for the binary and complementary probes.

Direct table counts, unnormalized rectangle packings, cylinder caps,
matching event covers and decoding without a degree bound or factoring.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod
from random import Random


def margins(split):
    # The switches use rows 75..83 and 87..95 (zero-based).
    def accepts(i, j):
        b = 8 if split and (75 <= i < 84 or 87 <= i) else 0
        return (b <= j < b + 8) == (i < 84)
    t = [[accepts(i, j) for j in range(96)] for i in range(96)]
    rows, cols = list(map(sum, t)), list(map(sum, zip(*t)))
    assert rows == [8] * 84 + [88] * 12
    assert cols == [84] * 8 + [12] * 88
    assert Q(sum(rows), 96**2) == Q(3, 16)
    return t


def packing(d, small, split=False):
    if small:
        alpha, beta = [Q(1, 2)] * 2, [Q(1, 2)] * 2
        ok = lambda i, j: bool(i or j)
    else:
        alpha = [Q(a, 96) for a in (75, 9, 3, 9)]
        beta = [Q(b, 96) for b in (8, 8, 40, 40)]
        ok = lambda i, j: (j == int(split and i % 2 == 1)) == (i < 2)
    p = sum(a * b for i, a in enumerate(alpha) for j, b in enumerate(beta) if ok(i, j))
    q = beta[0] / p
    law = defaultdict(Q)
    if small:
        law[0, (1,) * d] = alpha[0] / p * q**d
        for forced in range(d):
            for word in product(range(2), repeat=d):
                if not word[forced]:
                    prob = prod(q if y else 1 - q for j, y in enumerate(word) if j != forced)
                    law[1, word] += alpha[1] / (p * d) * prob
        # Both center events; the low event additionally pins the entire word.
        cover = alpha[1] / p + alpha[0] * beta[1]**d / p**(d + 1)
    else:
        law[0, (0,) * d] = q**d
        if split:
            law[1, (1,) * d] = alpha[1] / p * q**d
        for i in (2, 3):
            for word in product((2, 3), repeat=d):
                law[i, word] = alpha[i] / (p * 2**d)
        # High centers; all-U; mixed split low with the all-V word.
        cover = (alpha[2] + alpha[3]) / p + beta[0]**d / p**d
        if split:
            cover += alpha[1] * beta[1]**d / p**(d + 1)
    assert sum(law.values()) == cover <= 1
    assert all(all(ok(i, j) for j in w) for i, w in law)
    # Check every success hits the stated event cover, including unused successes.
    for i in range(len(alpha)):
        accepted = [y for y in range(len(beta)) if ok(i, y)]
        for w in product(accepted, repeat=d):
            if small:
                assert i == 1 or i == 0 and min(w) == 1
            else:
                assert i >= 2 or max(w) == 0 or i == split == 1 and set(w) == {1}
    count = 0
    for flags in product((False, True), repeat=d + 1):
        chosen = [k for k, f in enumerate(flags) if f]
        tallies = defaultdict(Q)
        for (i, w), prob in law.items():
            tallies[tuple(((i,) + w)[k] for k in chosen)] += prob
        for vals, mass in tallies.items():
            prior = prod((beta if k else alpha)[y] for k, y in zip(chosen, vals))
            assert mass * p**len(chosen) <= prior
        count += len(tallies)
    return 1 / cover, count


def factors(d, contrast):
    if contrast:
        return 3 * (3**(2*d-2) + 2**(2*d-2)), 3**(2*d-1) + 2**(2*d-1)
    return 3**(d+1), 2 * (3**d + 2**d)


def read(hist, contrast):
    return prod((Q(*factors(d, contrast))**k for d, k in hist.items()), start=Q(1))


def decode(value, contrast):
    # A new prime rules out every spurious larger degree. Whole denominators
    # survive reduction: 3 is absent, and odd/even indices are coprime.
    b = value.denominator
    hist = Counter()
    for d in range(b.bit_length(), 1, -1):
        if b == 1:
            break
        _, token = factors(d, contrast)
        while b % token == 0:
            b //= token
            hist[d] += 1
    assert b == 1 and read(hist, contrast) == value
    return hist


def main():
    before, after = margins(False), margins(True)
    assert sum(x != y for r, s in zip(before, after) for x, y in zip(r, s)) == 288
    n = 0
    for d in range(2, 7):
        a, t = packing(d, True)
        b, u = packing(d, False)
        c, v = packing(d, False, True)
        n += t + u + v
        assert a == Q(*factors(d, False))
        assert b / c == Q(*factors(d, True))
    rng = Random(23051992)
    histograms = [Counter(), Counter({2: 100, 19: 4, 257: 1})]
    for _ in range(1000):
        histograms.append(Counter(rng.choices(range(2, 49), k=rng.randrange(1, 10))))
    for hist in histograms:
        size = sum((d + 1) * k for d, k in hist.items())
        for contrast in (False, True):
            value = read(hist, contrast)
            assert gcd(value.numerator, value.denominator) == 1
            assert value.denominator == prod(factors(d, contrast)[1]**k for d, k in hist.items())
            assert value.numerator <= 9**size
            if not contrast:
                assert value.numerator == 3**size
            assert decode(value, contrast) == hist
    for d in range(2, 202):
        x, y = Counter([d, d+2]), Counter([d+1, d+1])
        assert 1/read(x, False) - 1/read(y, False) == Q(4, 81) * Q(2, 3)**d
        assert 0 < abs(read(x, True) - read(y, True)) <= 3 * Q(4, 9)**d
    print(f"probe pins={n}, exact decodes={2*len(histograms)}, equal-size comparisons=200")


if __name__ == "__main__":
    main()
