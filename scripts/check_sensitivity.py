#!/usr/bin/env python3
"""Check all short signed switch walks, exact integer frames and optional LPs.

The LP uses unrelated brute-force feasible-word generation. No values
from this script are imported into the proofs.
"""

import argparse
from fractions import Fraction as Q
from itertools import accumulate, combinations, product
from math import log
from random import Random


def grouped():
    checks = 0
    for m in range(1, 13):
        for steps in product((-1, 1), repeat=m):
            gap = sum(steps)
            if gap <= 0:
                continue
            local = 0
            values = list(accumulate(steps, initial=0))
            for k in range(1, m+1):
                local = max(local, max(b-a for a, b in zip(values, values[k:])))
                assert 2*m*local >= gap*k
                checks += 1
    print(checks, "grouped signed-walk bounds")


def padding():
    cases = 0
    for N in range(2, 13):
        for h in range(1, N*N):
            p = Q(h, N*N)
            for n in range(N+1, 8*N):
                m = N*(n//N)
                if n == m or (p*n*n).denominator != 1 or n*p < 1:
                    continue
                q = int(p*(n*n-m*m))
                M = {(i, i) for i in range(m, n)}
                for i, j in product(range(n), repeat=2):
                    if len(M) == q:
                        break
                    if max(i, j) >= m:
                        M.add((i, j))
                assert len(M) == q and q+p*m*m == p*n*n
                assert all((i, i) in M for i in range(m, n))
                # Coupling on n*m equiprobable letters.
                old = [0]*m
                new = [0]*n
                for i, j in product(range(n), range(m)):
                    old[i if i < m else j] += 1
                    new[i] += 1
                assert old == [n]*m and new == [m]*n
                assert Q(n*n-m*m, n*n) <= Q(2*(n-m), n)
                cases += 1
    print(cases, "exact nondivisible-size padding and coupling checks")


def sensitivity():
    from check_flip import lp
    rng = Random(749353)
    total = strict = 0
    for n, d in [(5, 2), (5, 3), (6, 2), (6, 3)]:
        for h in range(4, n*n-3):
            # Two removed and two inserted cells, preserving both margins.
            cells = [(i, j) for i in range(n) for j in range(n) if max(i, j) >= 2]
            M = [set() for _ in range(n)]
            for i, j in rng.sample(cells, h-2):
                M[i].add(j)
            N = [row.copy() for row in M]
            M[0].add(0)
            M[1].add(1)
            N[0].add(1)
            N[1].add(0)
            a, b = lp(d, M), lp(d, N)
            p = h/n**2
            bound = 2*d/(n*p)**2
            assert abs(a-b) <= bound + 1e-7
            u = d**(-1/(d-1))
            assert abs(log(a/b)) <= bound/(1-u+u**d) + 1e-7
            if (n*n-h) < h and (1/p)*(1-((1-p)/p)**2)**(d-1) >= 1:
                assert abs(a-b) < 1e-7
            strict += abs(a-b) > 1e-7
            total += 1
    print(2*total, "random uniform star LPs;", strict, "strict differences")
    # Random sparse changes may miss the instability. Also test a fixed,
    # nontrivial matched-margin path from the previous control.
    for n, high, d in [(6, 1, 3), (8, 2, 2)]:
        base = [range(n)]*high + [(0, 1)]*(n-high-2)
        M = base + [(0, 1), (2, 3)]
        N = base + [(0, 2), (1, 3)]
        p = sum(map(len, M))/n**2
        a, b = lp(d, M), lp(d, N)
        assert 1e-7 < b-a <= 2*d/(n*p)**2 + 1e-7
        u = d**(-1/(d-1))
        assert log(b/a) <= 2*d/(n*p)**2/(1-u+u**d) + 1e-7
    print("4 structured star LPs; 2 strict differences")


def arbitrary_arity():
    import numpy as np
    from scipy.optimize import linprog

    def retention(pattern, relation, w):
        n = len(w)
        words = [x for x in product((0, 1), repeat=n)
                 if all(tuple(x[i] for i in edge) in relation for edge in pattern)]
        p = len(relation)/8
        rows, rhs = [], []
        for mask in product((False, True), repeat=n):
            active = [i for i in range(n) if mask[i]]
            price = sum(w[i] for i in active)
            for choice in product((0, 1), repeat=len(active)):
                row = [int(tuple(x[i] for i in active) == choice) for x in words]
                if any(row):
                    rows.append(row)
                    rhs.append(2**(-len(active))/p**price)
        v = linprog(-np.ones(len(words)), A_ub=rows, b_ub=rhs, method="highs")
        assert v.success
        return -v.fun

    # Endpoints indexed from earliest to latest. The final path weight
    # sums the costs of distinct earlier neighbors over BOTH earlier parts.
    examples = [
        ([(0, 1, 2), (0, 1, 3)], [1, 1, 2, 2]),
        ([(0, 2, 3), (1, 2, 4)], [1, 1, 2, 3, 3]),
        ([(0, 2, 4), (0, 3, 4), (1, 3, 4)], [1, 1, 1, 2, 5]),
    ]
    tested = solves = 0
    for pattern, w in examples:
        for h in (4, 7):
            p = h/8
            charge = sum(p**(-sum(w[i] for i in edge)) for edge in pattern)
            values = [(set(R), retention(pattern, set(R), w))
                      for R in combinations(product((0, 1), repeat=3), h)]
            solves += len(values)
            for (R, a), (S, b) in combinations(values, 2):
                assert abs(a-b) <= charge*len(R-S)/8 + 1e-7
                tested += 1
    print(solves, "ternary-constraint LPs;", tested, "equal-density comparisons")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--lp", action="store_true", help="also check numerical SciPy LPs")
    grouped()
    padding()
    if ap.parse_args().lp:
        sensitivity()
        arbitrary_arity()
