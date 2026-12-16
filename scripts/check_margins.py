#!/usr/bin/env python3
"""No LP dependency: two exact primal certificates and explicit matching covers.
Also exercise the general equal-margin perturbation with fractional weights."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod


def compare(alpha, beta, G, H):
    assert min(alpha+beta) > 0 and sum(alpha) == sum(beta) == 1

    def margins(M):
        return ([sum(beta[i] for i in row) for row in M],
                [sum(alpha[j] for j, row in enumerate(M) if i in row)
                 for i in range(len(beta))])

    assert margins(G) == margins(H)
    return sum(a*x for a, x in zip(alpha, margins(G)[0]))


def pins(d, p, alpha, beta, G, weights):
    assert min(weights.values()) >= 0
    assert all(all(i in G[z[0]] for i in z[1:]) for z in weights)
    assert 0 < sum(weights.values()) <= 1
    total = 0
    laws = [alpha]+[beta]*d
    for keep in product((False, True), repeat=d+1):
        active = [j for j, t in enumerate(keep) if t]
        m = defaultdict(Q)
        for z, w in weights.items():
            m[tuple(z[j] for j in active)] += w
        for obs in product(*[range(len(laws[j])) for j in active]):
            assert p**len(active)*m[obs] <= prod(laws[j][i] for j, i in zip(active, obs))
            total += 1
    return total


def exact(n, k, d, expected):
    # k universal rows, n-k-2 common rows, then two swappable rows.
    alpha = beta = [Q(1, n)]*n
    A, B = (0, 1), (2, 3)
    base = [tuple(range(n))]*k + [A]*(n-k-2)
    G, H = base+[A, B], base+[(0, 2), (1, 3)]
    p = compare(alpha, beta, G, H)
    cap = 1/(n*p)
    common = (2*cap)**d
    # Cover all G-words: high center or A^d leaf word or last row with full pins.
    bound = k*cap + common + cap*common
    assert bound == expected < 1
    total = 0
    for M, goal in [(G, bound), (H, Q(1))]:
        weights = {}
        for i in range(k):
            for z in product(range(2, n), repeat=d):
                weights[(i,)+z] = cap/(n-2)**d
        for i in range(k, n-2):
            for z in product(A, repeat=d):
                weights[(i,)+z] = common/((n-k-2)*2**d)
        if M == G:
            for z in product(B, repeat=d):
                weights[(n-1,)+z] = cap**(d+1)
        else:
            for i in (n-2, n-1):
                for z in product(H[i], repeat=d):
                    if any(y not in A for y in z):
                        weights[(i,)+z] = (1-k*cap-common)/(2*(2**d-1))
        assert sum(weights.values()) == goal
        total += pins(d, p, alpha, beta, M, weights)
    print(f"{n}x{n}, d={d}, p={p}, exact prices={1/bound} and 1; {total} pins")


def perturb(d, p, q, t, u):
    b = p*q
    a = (p-b)/(1-b)
    v = (1-a-p-2*t)/2
    alpha = [a, p, t, t, v, v]
    beta = [b-2*u, u, u, u, u, 1-b-2*u]
    A, D, B, C = (0, 1, 2), (0, 3, 4), (0, 3, 2), (0, 1, 4)
    G = [range(6), A, D, A, A, A]
    H = [range(6), A, B, C, A, A]
    assert p == compare(alpha, beta, G, H)
    assert 2*t*d <= p-(a+p*q**d) and p <= d*(1-p)
    bound = a/p + q**d + t/p*(q**d-((b-2*u)/p)**d)
    weights = {}
    for z in product(range(6), repeat=d):
        k = sum(y not in A for y in z)
        if k:
            weights[(0,)+z] = (a/p*Q(k, d)*prod(beta[y] for y in z)/(1-b)
                               *((1-q)/(1-b))**(k-1)*(q/b)**(d-k))
    for z in product(A, repeat=d):
        weights[(1,)+z] = prod(beta[y]/p for y in z)
    for i in (2, 3):
        for z in product(H[i], repeat=d):
            if any(y not in A for y in z):
                weights[(i,)+z] = t/p*prod(beta[y]/p for y in z)
    assert sum(weights.values()) == a/p + q**d + 2*t/p*(q**d-((b-u)/p)**d) > bound
    return pins(d, p, alpha, beta, H, weights)


if __name__ == "__main__":
    exact(6, 1, 3, Q(489, 512))
    exact(8, 2, 2, Q(340, 343))
    total = sum(perturb(d, *args) for d in (2, 3, 4) for args in [
        (Q(2, 5), Q(1, 4), Q(1, 180), Q(1, 25)),
        (Q(1, 2), Q(1, 4), Q(1, 200), Q(1, 24)),
        (Q(3, 5), Q(3, 5), Q(1, 1000), Q(1, 8))])
    print(total, "equal-margin perturbation pins; nine strict gaps")
