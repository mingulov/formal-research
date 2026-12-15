#!/usr/bin/env python3
"""Check prescribed-center payouts by direct enumeration of finite cylinders."""
from fractions import Fraction as Q
from itertools import product
from math import prod

V = range(3)
ZERO = Q(0)


def weights(*w):
    return [Q(t, sum(w)) for t in w]


def price_floor(p, a, d):
    if a >= p:
        return Q(1)
    q = (p - a) / (p * (1 - a))
    return min(1, a / p + min(1, (1 - a) / p) * q**d)


def check(alpha, beta, G, d):
    b = [sum((beta[y] for y in row), ZERO) for row in G]
    p = sum(a * c for a, c in zip(alpha, b))
    if not 0 < p < 1:
        return 0
    high = [i for i in V if b[i] >= p]
    low = [i for i in V if b[i] < p]
    a = sum(alpha[i] for i in high)
    table = []

    def add(i, mass, law, redraw=None, chance=ZERO):
        assert mass >= 0 and 0 <= chance <= 1
        assert sum(law) == 1 and min(law) >= 0
        if chance:
            assert sum(redraw) == 1 and min(redraw) >= 0
        for word in product(V, repeat=d):
            prob = (1 - chance) * prod(law[y] for y in word)
            if chance:
                for k, y in enumerate(word):
                    prob += chance / d * redraw[y] * prod(
                        law[t] for j, t in enumerate(word) if j != k)
            if prob * mass:
                assert all(y in G[i] for y in word)
                table.append(((i,) + word, prob * mass))

    restricted = [[beta[y] if y in row else ZERO for y in V] for row in G]
    if a >= p:
        for i in high:
            add(i, alpha[i] / a, [t / b[i] for t in restricted[i]])
    else:
        rates = {i: (b[i] / p - 1) * min(d, p / (1 - p)) for i in high}
        z = sum(alpha[i] * rates[i] for i in high)
        moment = sum(alpha[i] * (b[i] / p)**d for i in low)
        r = min(1, (p - a + z) / (1 - a))
        if moment:
            r = min(r, (p - a) / moment)
        for i in low:
            if b[i]:
                add(i, r * alpha[i] * (b[i] / p)**d / p,
                    [t / b[i] for t in restricted[i]])
            share = alpha[i] * (1 - (b[i] / p)**d) / (1 - a - moment)
            for j in high:
                if not rates[j]:
                    add(j, share * alpha[j] / p, [t / b[j] for t in restricted[j]])
                    continue
                out = G[j] - G[i]
                size = sum(beta[y] for y in out)
                reroll = [beta[y] / size if y in out else ZERO for y in V]
                law = [(t - (b[j] - p) * v) / p for t, v in zip(restricted[j], reroll)]
                add(j, share * alpha[j] / p, law, reroll, rates[j])
    assert price_floor(p, a, d) <= sum(u for _, u in table) <= 1

    # Collapse full, unnormalized assignments, never using a pin formula.
    # Symmetry of every term lets us take a prefix of each length.
    count = 0
    for k in range(d + 1):
        for v in product(V, repeat=k):
            row = [ZERO] * 3
            for z, mass in table:
                if z[1:1+k] == v:
                    row[z[0]] += mass
            base = prod(beta[y] for y in v)
            assert p**k * sum(row) <= base
            assert all(p**(k+1) * row[i] <= alpha[i] * base for i in V)
            count += 4
    return count


def main():
    pairs = [(weights(2, 1, 1), weights(1, 2, 2)),
             (weights(1, 3, 5), weights(3, 4, 6)),
             (weights(1, 0, 3), weights(0, 2, 5))]
    count = 0
    for key in range(512):
        G = [{j for j in V if key >> (3*i + j) & 1} for i in V]
        for alpha, beta in pairs:
            count += check(alpha, beta, G, 2)
            if key % 11 == 0:
                count += check(alpha, beta, G, 3)
    # Bisection threshold over nontrivial triples, also with zero entries.
    tests = 0
    for u, v, w in product(range(11), repeat=3):
        if not u+v+w:
            continue
        alpha = weights(u, v, w)
        masses = [sum((a for i, a in enumerate(alpha) if key >> i & 1), ZERO)
                  for key in range(8)]
        score = min(price_floor(Q(3, 5), a, 2) for a in masses)
        assert score >= Q(25, 27)
        assert (score == Q(25, 27)) == (Q(1, 2) in masses)
        tests += 1
    print(count, "prescribed-prior cylinders;", tests, "bisection tests")


if __name__ == "__main__":
    main()
