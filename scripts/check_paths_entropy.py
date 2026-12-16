"""Direct small-model control for the variational path-weight proof.

Standard library only. Tuples run earliest to latest here (the Lean
recurrence prepends the latest part). Compare *all* KL marginals, and
enumerate satisfying assignments independently of the sampler.
"""
from collections import Counter
from itertools import product, combinations
from math import log
from random import Random


def subsets(s):
    s = tuple(s)
    for k in range(len(s) + 1):
        yield from combinations(s, k)


def masses(p, x):
    m = 1.
    for u, y in x.items():
        m *= p[u[0]][y]
    return m


def weights(E):
    w = {}
    for i in range(len(next(iter(E)))):
        for v in set(e[i] for e in E):
            ns = {(j, e[j]) for e in E if e[i] == v for j in range(i)}
            w[i, v] = sum(w[u] for u in ns) if ns else 1
    return w


def law(E, p, R, tilted=True):
    if not p:
        return 1., {(): 1.}
    i, mu = len(p) - 1, p[-1]
    vs = sorted(set(e[i] for e in E))
    Q, W = {}, Counter()
    for z, m in enumerate(mu):
        link = {e[:-1] for e in R if e[-1] == z}
        if link and m:
            q, nu = law({e[:-1] for e in E}, p[:-1], link, tilted)
            Q[z] = m*q
            for y, t in nu.items():
                W[y] += m*t*(q if tilted else 1)
    P = sum(Q.values())
    if not P:
        return 0., {}
    L = Counter()
    for y, t in W.items():
        if not t:
            continue
        x = dict(y)
        ok = {v: {z: m for z, m in enumerate(mu) if m and
                  all(tuple(x[j, a] for j, a in enumerate(e[:-1])) + (z,) in R
                      for e in E if e[i] == v)} for v in vs}
        for zs in product(*(ok[v] for v in vs)):
            m = t
            for v, z in zip(vs, zs):
                m *= mu[z]/sum(ok[v].values())
            L[y + tuple(((i, v), z) for v, z in zip(vs, zs))] += m
    s = sum(L.values())
    return P, {a: b/s for a, b in L.items() if b}


def check(E, p, R, tilted=True):
    w = weights(E)
    P, nu = law(E, p, R, tilted)
    expected = sum(masses(p, {(i, 0): z for i, z in enumerate(e)}) for e in R)
    assert abs(P - expected) < 1e-12
    if not P:
        return 0
    assert abs(sum(nu.values()) - 1) < 1e-11

    def valid(x):
        return all(tuple(x[i, v] for i, v in enumerate(e)) in R for e in E)

    assert all(valid(dict(y)) for y in nu)
    total = 0.
    for ys in product(*(range(len(p[i])) for i, _ in w)):
        x = dict(zip(w, ys))
        if valid(x):
            total += masses(p, x)
    assert total + 1e-12 >= P**sum(w.values())
    count = 0
    for S in subsets(w):
        marginal = Counter()
        for y, t in nu.items():
            marginal[tuple((u, z) for u, z in y if u in S)] += t
        kl = sum(t*log(t/masses(p, dict(y))) for y, t in marginal.items())
        if kl > -log(P)*sum(w[u] for u in S) + 1e-9:
            raise ValueError((S, kl, -log(P)*sum(w[u] for u in S)))
        count += 1
    return count


def main():
    rng = Random(6903)
    total, n = 0, 0
    pairs = list(product(range(2), repeat=2))
    for E in list(subsets(pairs))[1:]:
        for R in list(subsets(pairs))[1:]:
            for p in ([(.5, .5)]*2, [(.999, .001), (.25, .75)]):
                total += check(E, p, R)
                n += 1
    for i in range(500):
        r = 3 + i % 2
        all_edges = list(product(range(2), repeat=r))
        E = rng.choices(all_edges, k=r+i % 6)
        p = [rng.choice([(.5, .5), (1., 0.), (.25, .75), (.999, .001)])
             for _ in range(r)]
        R = rng.sample(all_edges, k=r+i % 5)
        total += check(E, p, R)
        n += 1
    print(n, "instances;", total, "marginals checked at positive density")
    try:
        check([(0, 0)], [(.999, .001), (.5, .5)], [(0, 0), (1, 1)], False)
    except ValueError as exc:
        print("Rejected unweighted anchor (subset, KL, budget):", exc)
    else:
        raise AssertionError("unweighted anchor unexpectedly passed")


if __name__ == "__main__":
    main()
