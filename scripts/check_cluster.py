#!/usr/bin/env python3
"""Exact finite diagnostics for the shared-site hierarchy.

This enumerates joint laws and marginalizes them independently of the
Lean pin calculation. The final large finite obstruction uses exact
bounds, not a construction of the exponentially large table in memory.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod


def cylinders(rows, limits):
    """Every positive cylinder once; omitted cylinders have zero numerator."""
    if not limits:
        assert set(rows) == {()}
        return rows[()], 1  # ratio before normalizing the tilted law
    groups = {}
    free = {}
    for z, w in rows.items():
        u = z[1:]
        groups.setdefault(z[0], {})[u] = w
        free[u] = free.get(u, 0) + w
    rates = [cylinders(free, limits[1:])]
    for letter, group in groups.items():
        v, n = cylinders(group, limits[1:])
        rates.append((v * limits[0][letter], n))
    return max(r for r, _ in rates), sum(n for _, n in rates)


def check(d, a, b, mask, p, q):
    X, Y = (1-p, p), (1-q, q)
    values = range(2)

    def hit(x, y):
        return (mask >> (2*x+y)) & 1

    def degree(y, zone):
        return sum(X[x] for x in zone if hit(x, y))

    D = [degree(y, values) for y in values]
    P = sum(r*s for r, s in zip(Y, D))
    if not P:
        return None
    cutoff = P*(1-Q(1, 8*b))
    G = {y for y in values if D[y] >= cutoff}
    W = [sum(Y[y] for y in G if hit(x, y)) for x in values]
    Z = {x for x in values if W[x] >= P**b/64}
    h = sum(X[x] for x in Z)
    E = [degree(y, Z) for y in values]
    good = {y for y in values if E[y] >= cutoff}
    beta = sum(Y[y] for y in good)
    assert sum(Y[y]*(D[y]-E[y]) for y in G) <= P**b/64
    eta = Q(1, 8)
    r = Q(65, 64)
    K = max(1, b/r**a)
    assert (r*(1+eta))**d * Q(1, d) * (1-Q(1, d))**(d-1) <= 1
    large = h+P >= 1+eta
    if large:
        H = 8/eta**2
        M = sum(v*t**a for v, t in zip(Y, D))/P**a
        cap = H**d*M
    else:
        assert P <= Q(3, 4) and beta >= P/(16*b)
        assert P**a <= 2*h**a
        H = h**a
        cap = max(2, (32*K*r**d)**d)
        for l in range(1, d+1):
            assert (h**a*2/beta)**(l-1)*P**a*2/beta <= cap
    rows = {}
    expected = 0
    for x in product(values, repeat=a):
        px = prod(X[i] for i in x)
        if not px or x[0] not in Z:
            continue
        f = {}
        for y in values:
            if not Y[y] or any(not hit(i, y) for i in x):
                continue
            if large:
                f[y] = Y[y]/P**a
            elif y in good and all(i in Z for i in x):
                f[y] = Y[y]/(beta*E[y]**a)
        L = sum(f.values())
        if not L:
            continue
        weight = px*min(H*L, (H*L)**d)/H
        expected += weight
        for small in product(f, repeat=d):
            w = weight*prod(f[y] for y in small)/L**d
            for y in G:
                if not hit(x[0], y) or not Y[y]:
                    continue
                source = [i for i in values if hit(i, y) and X[i]]
                for leaves in product(source, repeat=b-1):
                    z = x+leaves+small+(y,)
                    assert z not in rows
                    rows[z] = w*Y[y]/W[x[0]]*prod(X[i]/D[y] for i in leaves)
    total = sum(rows.values())
    assert total == expected and total > 0
    if large:
        assert H*total >= M >= 1
    else:
        # On Z^a use the elementary clip(t) >= 2^(1-d)*(t-1/2).
        assert total >= Q(1, 2**d)
    limits = []
    for law, exponent in [(X, 1)]*(a+b-1) + [(Y, a)]*d + [(Y, b)]:
        limits.append({i: P**exponent/t for i, t in enumerate(law) if t})
    peak, count = cylinders(rows, limits)
    assert peak <= 128*cap
    return large, count


def lower(d, a, N):
    """N distinguishable high labels. Sum over permission subsets directly."""
    P, delta, eps = Q(1, d), Q(1, 100), Q(1, 2000)
    u = {2: Q(501, 1000), 3: Q(53, 100)}[d]
    h = 1-P+delta*P
    beta = delta*u**a
    D, L = P*(1+(1-beta)*eps), P*(1-beta*eps)
    assert P*(1-P)**(d-1) < u**d < (u*(1+eps))**d <= P*h**(d-1)
    assert 0 < D <= h <= 1 and 1-h <= L <= 1
    assert (1-beta)*L + beta*D == P
    p = D/h
    perms = [(s, p**sum(s)*(1-p)**(N-sum(s))) for s in product(range(2), repeat=N)]
    assert sum(w for _, w in perms) == 1
    terms = []
    for labels in product(range(N), repeat=d):
        mass = h*sum(w for s, w in perms if all(s[t] for t in labels))
        assert mass == h*p**len(set(labels))
        terms.append(mass**a)
    actual = (beta/N)**d * sum(terms)
    assert actual <= Q(d*d, N)+(h*p**d)**a*beta**d
    assert (h*p**d)**a*beta**d <= delta**d*P**(a*d+a)


def finite_example():
    # d=3, s=512 in the four-row theorem. The coarse collision bound
    # uses N distinguishable high labels before division by P^(4a).
    a, b = 3*512, 7**512+1
    P, delta, eps, u = Q(1, 3), Q(1, 100), Q(1, 2000), Q(53, 100)
    beta = delta*u**a
    h, L, D = 1-P+delta*P, P*(1-beta*eps), P*(1+(1-beta)*eps)
    N = 10**6*3**(4*a)
    assert 0 < beta < 1 and 1-h <= L <= P < D < h < 1
    assert (1-beta)*L+beta*D == P
    assert (u*(1+eps))**3 <= P*h**2
    reciprocal = 1/(1+b*beta*eps)
    common = (L+h-1)/P
    collision = Q(9, N)/P**(4*a)
    bound = reciprocal+common+delta**3+collision
    assert 95*bound < 1
    assert 27 < 4*7 and 7 < Q(39, 20)**3 < 8


def main():
    shapes = [(2, 2, 2), (2, 2, 3), (2, 3, 3), (3, 3, 3)]
    vals = [Q(0), Q(1, 20), Q(1, 2), Q(7, 8), Q(1)]
    large = small = count = 0
    for shape, mask, p, q in product(shapes, range(1, 16), vals, vals):
        result = check(*shape, mask, p, q)
        if result is not None:
            high, n = result
            large += int(high)
            small += int(not high)
            count += n
    print(len(shapes), "shapes;", large, "large,", small, "small;", count, "positive cylinders")
    trials = list(product((2, 3), range(1, 7), (2, 4)))
    for trial in trials:
        lower(*trial)
    finite_example()
    print(len(trials), "permission controls; the finite four-row example rules out C=95")


if __name__ == "__main__":
    main()
