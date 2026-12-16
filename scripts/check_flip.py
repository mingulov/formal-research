#!/usr/bin/env python3
"""Independent unit-cap certificates and optional numerical switch paths."""

import argparse
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod
from check_margins import compare, pins


def live_pair(d, p):
    # Find the first rational grid point just to the right of p^(1/(d-1)).
    for bits in range(2, 32):
        m = 1 << bits
        lo, hi = 0, m
        while hi-lo > 1:
            mid = (lo+hi)//2
            if Q(mid, m)**(d-1) <= p:
                lo = mid
            else:
                hi = mid
        q = Q(hi, m)
        if q < 1 and q**(d-1)*(1-p*q) < 1-p:
            break
    assert 0 < p < q**(d-1) and q**(d-1)*(1-p*q) < 1-p
    b = p*q
    top = p*(1-q**d)
    u = min(b, 1-b, p-top-p*b)/4
    slack = min(p-top*(1-Q(k, d))-p*q**(d-k) for k in range(1, d))
    t = min(slack, top, p-top-p*b-u, top+(1-top)*b-p, p-top)/4
    a = top-2*t*(q**d-((b-u)/p)**d)
    w = (a+(1-a)*b-p)/(b-u)
    alpha = [a, p, t, t, 1-a-p-2*t-w, w]
    beta = [b-2*u, u, u, u, u, 1-b-2*u]
    A = (0, 1, 2)
    G = [range(6), A, (0, 3, 4), A, A, (1,)]
    H = [range(6), A, (0, 2, 3), (0, 1, 4), A, (1,)]
    assert p == compare(alpha, beta, G, H)
    assert sum(len(set(x)^set(y)) for x, y in zip(G, H)) == 4
    # Cover all G-support by the high row, A^d and mixed escape cells.
    bound = a/p + q**d + t/p*(q**d-((b-2*u)/p)**d)
    assert 0 < bound < 1
    weights = {}
    # Use an independently sampled mandatory slot outside A.
    for j in range(d):
        for z in product(range(6), repeat=d):
            if z[j] in A:
                continue
            mass = a/(p*d)*beta[z[j]]/(1-b)
            mass *= prod(beta[y]*(q/b if y in A else (1-q)/(1-b))
                         for k, y in enumerate(z) if k != j)
            weights[(0,)+z] = weights.get((0,)+z, Q(0)) + mass
    for i in [1, 2, 3]:
        for z in product(H[i], repeat=d):
            if i == 1 or any(y not in A for y in z):
                weights[(i,)+z] = alpha[i]/p*prod(beta[y]/p for y in z)
    assert sum(weights.values()) == 1
    return pins(d, p, alpha, beta, H, weights)


def lp(d, matrix):
    """Allow every satisfying word and impose all cylinders individually."""
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix

    n = len(matrix)
    p = sum(map(len, matrix))/n**2
    words = [(i,)+w for i, row in enumerate(matrix) for w in product(row, repeat=d)]
    rows, cols, bounds = [], [], []
    for mask in product((False, True), repeat=d+1):
        active = [j for j, keep in enumerate(mask) if keep]
        groups = defaultdict(list)
        for k, word in enumerate(words):
            groups[tuple(word[j] for j in active)].append(k)
        for indices in groups.values():
            rows.extend([len(bounds)]*len(indices))
            cols.extend(indices)
            bounds.append((n*p)**(-len(active)))
    mat = coo_matrix((np.ones(len(rows)), (rows, cols)),
                     shape=(len(bounds), len(words))).tocsr()
    sol = linprog(-np.ones(len(words)), A_ub=mat, b_ub=bounds, method="highs")
    assert sol.success, sol.message
    return -sol.fun


def path(n, high, d, start, k):
    base = [range(n)]*high + [(0, 1)]*(n-high-1) + [(2, 3)]
    p = Q(sum(map(len, base)), n*n)
    M = [{k*y+j for y in row for j in range(k)} for row in base for _ in range(k)]
    alpha = [Q(1, n*k)]*(n*k)
    vals = [lp(d, M)]
    assert abs(vals[0]-float(start)) < 1e-7
    for i, j in product(range(k), repeat=2):
        N = [row.copy() for row in M]
        a, b = k*(n-2)+i, k*(n-1)+i
        y, z = k+j, 2*k+j
        N[a].remove(y)
        N[a].add(z)
        N[b].remove(z)
        N[b].add(y)
        assert p == compare(alpha, alpha, M, N)
        assert sum(len(x^y) for x, y in zip(M, N)) == 4
        M = N
        vals.append(lp(d, M))
    assert abs(vals[-1]-1) < 1e-7
    assert any(a < 1-1e-7 and abs(b-1) < 1e-7 for a, b in zip(vals, vals[1:]))
    print(n*k, "letters, d =", d, "retentions:", [round(x, 8) for x in vals])


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--lp", action="store_true", help="also check numerical SciPy LPs")
    cases = [(d, p) for d in [2, 3, 4] for p in (Q(1, 8), Q(1, 2), Q(3, 5))]
    cases += [(2, Q(61803, 100000)), (3, Q(7, 10)), (4, Q(3, 4))]
    print(sum(live_pair(*case) for case in cases), "pins;", len(cases), "exact unit pairs")
    if ap.parse_args().lp:
        for k in (1, 2):
            path(6, 1, 3, Q(489, 512), k)
        for k in (1, 2, 3):
            path(8, 2, 2, Q(340, 343), k)
