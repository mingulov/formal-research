#!/usr/bin/env python3
"""Check triangular probes, every cylinder, and signed cancellations."""

import argparse
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod
from check_margins import compare, pins


def probe(d, p, q):
    b = p*q
    top = p*(1-q**d)
    u = min(b, 1-b, p-top-p*b)/4
    slack = min(p-top*(1-Q(k, d))-p*q**(d-k) for k in range(1, d))
    tau = min(slack, top, p-top-p*b-u, top+(1-top)*b-p, p-top,
              p*q**(d-1)*(1-q), top/(d+1), p*q**d*(1-q))/4
    assert u > 0 and tau > 0
    a = top-2*tau*(q**d-((b-u)/p)**d)
    assert a >= p*(1-q**(d-1))
    w = (a+(1-a)*b-p)/(b-u)
    alpha = [a, p, tau, tau, 1-a-p-2*tau-w, w]
    beta = [b-2*u, u, u, u, u, 1-b-2*u]
    A = (0, 1, 2)
    G = [range(6), A, (0, 3, 4), A, A, (1,)]
    H = [range(6), A, (0, 2, 3), (0, 1, 4), A, (1,)]
    assert p == compare(alpha, beta, G, H)
    return alpha, beta, G, H


def retention(d, p, q, j, alpha, beta, M):
    # Check explicit optimal certificates, not just signs of the gaps.
    A = M[1]
    b = p*q
    premium = alpha[0]/p if j >= d else 1-q**j
    bound = alpha[0]/p + q**j + sum(
        alpha[i]/p*(q**j-(sum(beta[y] for y in M[i] if y in A)/p)**j)
        for i in [2, 3])
    weights = defaultdict(Q)
    for k in range(j):
        for z in product(range(6), repeat=j):
            if z[k] in A:
                continue
            mass = premium*beta[z[k]]/((1-b)*j)
            mass *= prod(beta[y]*(q/b if y in A else (1-q)/(1-b))
                         for r, y in enumerate(z) if r != k)
            weights[(0,)+z] += mass
    for i in [1, 2, 3]:
        for z in product(M[i], repeat=j):
            if i == 1 or (j >= d and any(y not in A for y in z)):
                weights[(i,)+z] = alpha[i]/p*prod(beta[y]/p for y in z)
    mass = sum(weights.values())
    assert mass == min(1, bound)
    return mass, pins(j, p, alpha, beta, M, weights)


def lp(d, p, alpha, beta, M):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix

    words = [(i,)+w for i, row in enumerate(M) for w in product(row, repeat=d)]
    laws = [alpha]+[beta]*d
    rows, cols, bounds = [], [], []
    for mask in product((False, True), repeat=d+1):
        active = [j for j, keep in enumerate(mask) if keep]
        groups = defaultdict(list)
        for k, word in enumerate(words):
            groups[tuple(word[j] for j in active)].append(k)
        for obs, indices in groups.items():
            rows.extend([len(bounds)]*len(indices))
            cols.extend(indices)
            bounds.append(float(prod(laws[j][i]/p for j, i in zip(active, obs))))
    mat = coo_matrix((np.ones(len(rows)), (rows, cols)),
                     shape=(len(bounds), len(words))).tocsr()
    sol = linprog(-np.ones(len(words)), A_ub=mat, b_ub=bounds, method="highs",
                  options={"primal_feasibility_tolerance": 1e-10,
                           "dual_feasibility_tolerance": 1e-10})
    assert sol.success, sol.message
    return -sol.fun


def stable_selection():
    # An unrelated exact measurement family: all sign rows. Here the
    # supremum of |<v,r>| over admissible rows equals ||v||_1.
    from random import Random
    rng = Random(107)
    checks = count = 0

    def dot(u, v):
        return sum(x*y for x, y in zip(u, v))

    def solve(rows, rhs):
        n = len(rows)
        A = [list(map(Q, r[:n]))+[Q(x)] for r, x in zip(rows, rhs)]
        for j in range(n):
            assert A[j][j]
            A[j] = [x/A[j][j] for x in A[j]]
            for i in range(n):
                if i != j:
                    A[i] = [x-A[i][j]*y for x, y in zip(A[i], A[j])]
        return [r[-1] for r in A]

    for n in range(1, 10):
        for _ in range(5):
            rows = []
            K = 1
            for i in range(n):
                prev = solve(rows, [r[i] for r in rows])
                w = [-x for x in prev]+[Q(1)]+[Q(0)]*(n-i-1)
                assert all(dot(w, r) == 0 for r in rows)
                f = [1 if x > 0 else -1 if x < 0 else rng.choice((-1, 1)) for x in w]
                assert dot(w, f) == sum(map(abs, w))
                rows.append(f)
                K = 2*K + 1
                count += 1
            for _ in range(20):
                v = [rng.randrange(-500, 501) for _ in range(n)]
                y = [dot(v, r) for r in rows]
                assert solve(rows, y) == v
                assert sum(map(abs, v)) <= K*sum(map(abs, y))
                z = [a + Q(rng.randrange(-3, 4), 8*n*K) for a in y]
                assert [round(x) for x in solve(rows, z)] == v
                checks += 1
    print(count, "exact pivots;", checks, "noisy integer recoveries")


def main(run_lp):
    cases = [(Q(1, 3), [Q(3, 4), Q(4, 5), Q(4, 5)]),
             (Q(1, 2), [Q(2, 3), Q(3, 4), Q(5, 6)])]
    checks = tests = solves = 0
    for p, qs in cases:
        gaps = []
        for d, q in enumerate(qs, 2):
            a, b, G, H = probe(d, p, q)
            row = []
            for j in range(2, 5):
                x, l = retention(d, p, q, j, a, b, G)
                y, r = retention(d, p, q, j, a, b, H)
                checks += l+r
                assert (j < d) == (x == y == 1)
                if j == d:
                    assert y == 1 and x < y
                if j > d:
                    assert x < y < 1
                row.append(y/x)
                if run_lp:
                    assert abs(lp(j, p, a, b, G)-float(x)) < 2e-8
                    assert abs(lp(j, p, a, b, H)-float(y)) < 2e-8
                    solves += 2
            gaps.append(row)
        for v in product(range(-7, 8), repeat=3):
            values = [prod(r**w for r, w in zip(row, v)) for row in gaps]
            assert all(x == 1 for x in values) == (not any(v))
            tests += 1
    print(checks, "exact cylinders;", tests, "signed profiles;", solves, "LPs")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--lp", action="store_true", help="also check numerical SciPy LPs")
    stable_selection()
    main(ap.parse_args().lp)
