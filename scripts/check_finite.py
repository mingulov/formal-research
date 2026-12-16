#!/usr/bin/env python3
"""Exact checks of the finite-alphabet arguments; no simulation or solver."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod

from check_cluster import cylinders


def diagonal(a, b, d, X, Y, mask):
    """Construct the joint law (including the large row) and test every pin."""
    labels = range(len(X))

    def hit(x, y):
        return mask >> (len(X)*x+y) & 1

    D = [sum(X[i] for i in labels if hit(i, j)) for j in labels]
    P = sum(v*w for v, w in zip(Y, D))
    if not P:
        return 0
    cutoff = P*(1-Q(1, 8*b))
    large = [j for j in labels if D[j] >= cutoff and Y[j]]
    join = [sum(Y[j] for j in large if hit(i, j)) for i in labels]
    zone = [i for i in labels if join[i] >= P**b/64]
    E = [sum(X[i] for i in zone if hit(i, j)) for j in labels]
    rich = [j for j in labels if E[j] >= cutoff and Y[j]]
    mass = sum(Y[j] for j in rich)
    if sum(X[i] for i in zone)+P <= Q(9, 8):
        assert mass >= P/(16*b)
    if not mass:
        return 0
    S = sum(Y[j]**d for j in rich)
    assert mass**d <= len(Y)**(d-1)*S
    rows = {}
    for j in rich:
        accepted = [i for i in zone if hit(i, j) and X[i]]
        for x in product(accepted, repeat=a):
            base = Y[j]**d * prod(X[i]/E[j] for i in x)
            for v in large:
                if not hit(x[0], v):
                    continue
                leaves = [i for i in labels if hit(i, v) and X[i]]
                for rest in product(leaves, repeat=b-1):
                    z = x+rest+(j,)*d+(v,)
                    assert z not in rows
                    rows[z] = base*Y[v]/join[x[0]] * prod(X[i]/D[v] for i in rest)
    assert sum(rows.values()) == S
    prices = [(X, 1)]*(a+b-1)+[(Y, a)]*d+[(Y, b)]
    limits = [{i: P**e/w for i, w in enumerate(L) if w} for L, e in prices]
    peak, count = cylinders(rows, limits)
    # Unnormalised joint weights. Divide both sides by S for the final law.
    assert peak <= 256*max(S, P**(a*d))
    return count


def occupancy(m, n):
    # Numbers of length-n words with a prescribed number of distinct letters.
    counts = Counter({0: 1})
    for _ in range(n):
        nxt = Counter()
        for l, r in counts.items():
            nxt[l] += l*r
            if l < m:
                nxt[l+1] += (m-l)*r
        counts = +nxt
    assert sum(counts.values()) == m**n
    return {i: Q(r, m**n) for i, r in counts.items()}


def grid(m, d, a, alpha):
    """Two independent evaluations of the all-high conditional probability."""
    X, Y = occupancy(m, a), occupancy(m, d)
    exact = sum(rx*ry*alpha**(k*l) for k, rx in X.items() for l, ry in Y.items())
    gamma = alpha+Q(a, m)/alpha**(d-1)
    assert exact <= (gamma**a+Q(d, m))**d
    if m > 3:
        return 0
    hist = Counter(frozenset(y) for y in product(range(m), repeat=d))
    assert all(sum(v for s, v in hist.items() if len(s) == j) == r*m**d
               for j, r in Y.items())
    direct = 0
    mean = 0
    for f in product((0, 1), repeat=m*m):
        weight = alpha**sum(f)*(1-alpha)**(m*m-sum(f))
        mean += weight*Q(sum(f), m*m)
        for s, w in hist.items():
            degree = sum(all(f[i*m+j] for j in s) for i in range(m))
            direct += weight*w*Q(degree, m)**a/m**d
    assert mean == alpha and direct == exact
    return 2**(m*m)


def obstruction():
    # A finite consequence via the same weighted averaging argument.
    # Check only the rational inequalities, not a table with 2**3072 entries.
    a, b, d = 3*512, 7**512+1, 3
    m = 2**a
    P, delta, eps = Q(120, 359), Q(1, 120), Q(1, 3000)
    u, q = Q(13, 10000), Q(53, 100)
    beta, h = u*q**a, 2*P
    alpha, gamma = (1+2*eps)/2, (1+3*eps)/2
    assert 0 < alpha < gamma < 1 and P+h-1 == delta*P
    assert 0 < 2*beta <= 2*u <= delta*P < 1
    assert Q(a, m) <= (gamma-alpha)*alpha**(d-1)
    assert q**d*h*gamma**d <= P**(d+1)
    # For a good table D>=P*(1+eps), let L=P-beta*(D-P)/(1-beta).
    # Then (L/P)^b <= 1/(1+b*beta*eps) and (L+h-1)/P <= delta.
    # The all-high price H obeys the expectation bound below.
    low = 1/(1+b*beta*eps)
    high = u**d*(1+Q(d, m)/gamma**a)**d
    assert h*alpha-P*(1+eps) == P*eps
    # If every table had a sampler with factor C, good tables would give
    # 1-C*(low+delta) <= C*H. Multiply the left side by D-P*(1+eps)
    # (at most one); this now holds also for every bad table. Average.
    C = 100
    assert C*(low+delta+high/(P*eps)) < 1
    # Independent rate check for the explicit sequence.
    assert 7 < Q(193, 100)**3 < (1+Q(5, 4))**3/Q(5, 4)**2
    assert Q(27, 4) < 7


def main():
    laws = [(Q(1, 6), Q(1, 3), Q(1, 2)), (Q(7, 8), Q(1, 8), Q(0))]
    counts = [diagonal(2, 2, 2, x, y, mask)
              for x, y in (laws, laws[::-1]) for mask in range(1, 512)]
    counts += [diagonal(2, 3, 3, laws[0], laws[0], mask)
               for mask in range(1, 512, 17)]
    assert sum(bool(n) for n in counts) > 900
    print(sum(bool(n) for n in counts), "nonempty diagonal laws;", sum(counts),
          "positive cylinders")
    sizes = list(product((2, 3, 5, 16, 64), (2, 3, 5), (1, 2, 4), (Q(1, 2), Q(2, 3))))
    total = sum(grid(*args) for args in sizes)
    print(len(sizes), "occupancy laws;", total, "direct weighted table evaluations")
    obstruction()
    print("s=512: a 3*2^1536-letter bound already rules out C=100 at P=120/359")


if __name__ == "__main__":
    main()
