#!/usr/bin/env python3
"""Direct exact checks of the two-row samplers and the ternary obstruction."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def check(a, b, t, edges, p, q):
    X, Y = (1-p, p), (1-q, q)
    D = [sum(X[x] for x in range(2) if (x, y) in edges) for y in range(2)]
    P = sum(d*u for d, u in zip(D, Y))
    if not P:
        return None
    x = Q(1, 2)
    delta = x**t
    Q0 = 1/(2-x)
    K = max(1, Q(b, t)*Q0**(a-t))
    theta = delta/4
    alpha = theta/(2*K)
    G = {j: {v for v in range(2) if D[v] >= P*(1-theta/j)} for j in (a, b)}
    M = {j: sum(Y[y] for y in G[j]) for j in G}
    n = a+b-t
    marginal = (X,)*n + (Y, Y)
    prior = lambda z: prod(r[u] for u, r in zip(z, marginal))
    cost = (1,)*n+(a, b)
    high = P >= Q0
    cells = {}
    norm = 0
    for z in product(range(2), repeat=n+2):
        mass = prior(z)
        if not mass:
            continue
        y, v = z[-2:]
        if y not in G[a] or v not in G[b]:
            continue
        if any((u, y) not in edges for u in z[:a]) or any(
                (u, v) not in edges for u in z[:t]+z[a:n]):
            continue
        mass /= D[y]**(a-t)*D[v]**(b-t)
        if high:
            both = sum(X[u] for u in range(2) if (u, y) in edges and (u, v) in edges)
            mass /= M[a]*M[b]*both**t
        else:
            if y not in G[b]:
                continue
            F = sum(Y[c] for c in G[b] if all((w, c) in edges for w in z[:t]))
            if F < alpha * P**a:
                continue
            # One shared F tilt and two factors of 1/F for the column draws.
            mass /= F
        norm += mass
        for sub in range(1 << (n+2)):
            key = (sub, tuple(v for i, v in enumerate(z) if sub >> i & 1))
            if key not in cells:
                idx = [i for i in range(n+2) if sub >> i & 1]
                cells[key] = [0, P**sum(cost[i] for i in idx),
                              prod(marginal[i][z[i]] for i in idx)]
            cells[key][0] += mass
    if high:
        assert norm == 1
        cap = 8/(delta*theta**2)
    else:
        assert norm*2 >= sum(Y[y]*D[y]**t for y in G[b]) >= 2*alpha*P**a
        cap = 16/alpha**2
    assert all(u*w <= cap*norm*v for u, w, v in cells.values())
    return high, len(cells)


def witness(t, a, b, x):
    m = x**t
    assert 0 < m <= Q(1, 16)
    P = 1/(2-x)
    beta = m*P**a
    L = P-beta*m/t
    H = L+m/t
    p = (L+H-1, 1-H, 1-L)
    q = (beta, 1-beta)
    assert min(p) >= 0 and sum(p) == 1
    good = lambda i, j: i != 1 if j == 0 else i != 2
    assert sum(pi*qj for i, pi in enumerate(p) for j, qj in enumerate(q)
               if good(i, j)) == P
    shared = sum(p[i] for i in range(3) if good(i, 0) and good(i, 1))
    assert (shared/P)**t <= 3*m
    assert beta/P**a == m
    assert L/P == 1-m*m*P**(a-1)/t
    # Even dividing the critical base by a large power can fail.
    return 1/(4*m+1/(1+b*m*m*P**(a-1)/t))


def main():
    scopes = high = low = 0
    vals = [Q(0), Q(1, 20), Q(1, 2), Q(7, 8), Q(1)]
    triples = [(a, b, t) for b in range(1, 5) for a in range(1, b+1)
               for t in range(1, a+1) if a+b-t <= 4]
    for shape, mask, p, q in product(triples, range(1, 16), vals, vals):
        edges = {(u, v) for u, v in product(range(2), repeat=2)
                 if mask >> (2*u+v) & 1}
        g = check(*shape, edges, p, q)
        if g is not None:
            high += int(g[0])
            low += int(not g[0])
            scopes += g[1]
    print(len(triples), "shapes;", high, "high,", low, "low;", scopes, "positive cylinders")
    count = 0
    for t in range(1, 20):
        for a, b in ((t, t), (t, 50*t), (2*t, 2**(2*t)), (4*t, 3**(3*t))):
            for x in (Q(1, 16), Q(1, 3), Q(2, 3)):
                if x**t <= Q(1, 16):
                    assert witness(t, a, b, x) > 0
                    count += 1
    # A finite exact separation, using the weakened reciprocal lower bound.
    n = 4096
    cap = witness(1, n+1, 2**n // n**4 + 1, Q(1, 32))
    assert cap > 7
    print(count, "ternary controls; one-incidence critical example rules out C=7")


if __name__ == "__main__":
    main()
