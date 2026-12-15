"""Adjacent- and arbitrary-gap star response controls. Not Lean premises.

Default: exact rational bounds for all unordered degree lists at small widths,
then floating diagnostics across scales. With --lp: independent pin LPs, using
a histogram only after symmetrizing the leaf positions. No structural formula
for the price is used to set up those LPs.
"""
import argparse
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
from math import exp, expm1, log, log1p, prod


def threshold(n):
    Q = F(n * (n - 1), n * (n - 1) + 1)
    d = 2
    while not (Q**d < F(1, 2) and 1 + 3*n*Q**d < F(d, n*n)):
        d += 1
    return Q, d


def rows(n):
    Q, d = threshold(n)
    p0 = F(1, n)
    checks = strict = 0
    for counts in combinations_with_replacement(range(n+1), n):
        p = F(sum(counts), n*n)
        if p in (0, 1):
            continue
        low = [F(x, n)/p for x in counts if F(x, n) < p]
        a = 1 - F(len(low), n)
        reg = counts == (n-1,)*(n-1) + (n,)
        assert a >= p0
        if reg:
            assert low == [Q]*(n-1)
        for t in (d, d+1, 2*d):
            gain = (n-1)*Q**t*(1-Q) / (1 + (n-1)*Q**(t+1))
            checks += 1
            if a >= p or reg:
                continue
            B = 1 if p <= 1-p0 else 2
            assert B <= n*a
            for q in set(low):
                e = (1-q)/(1-Q)-1
                assert e > 0 or B == 2
                assert n*(1-p) <= B-1 + 2*n*e
                assert (1-a)*q**t*(1-q) < gain*(a+(p-a)*q**(t+1))
                strict += 1
            floor = a + (p-a)*sum(q**(t+1) for q in low)/len(low)
            delta = sum(q**t*(1-q) for q in low)/n
            assert delta < gain * floor
    return checks, strict


def profile():
    count = 0
    for n, x in product((10**2, 10**4, 10**6, 10**8), range(-2, 3)):
        d = round(n*n * (log(n)+x))
        rate = log1p(-1 / (n*(n-1)+1))
        A = (n-1)*exp(d*rate)
        for k in (1, 2, n, n*n//2, n*n, 5*n*n, d, d*d):
            # Neither subtract two near-equal prices nor form 1-exp(-y).
            gap = -expm1(k*rate)/(1/A+exp(k*rate))
            base = -expm1(-k/(n*n))/(exp(x)+exp(-k/(n*n)))
            ratio = gap/base
            assert min(1, A*exp(x))-1e-12 <= ratio
            assert ratio <= (1+2/n)*(1+abs(A*exp(x)-1)+A*2/n) + 1e-12
            if n == 10**8:
                assert abs(ratio-1) < 1e-6
            count += 1
    return count


def compositions(d, n):
    if n == 1:
        yield (d,)
        return
    for i in range(d+1):
        for v in compositions(d-i, n-1):
            yield (i,) + v


def representative(m, n):
    # Sort rows, varying column order. Keep the two sides distinguished.
    return min(tuple(sorted(sum(((r >> j) & 1) << i for i, j in enumerate(perm))
                            for r in m)) for perm in permutations(range(n)))


def lp(m, d):
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    import numpy as np

    n = len(m)
    p = sum(r.bit_count() for r in m)/(n*n)
    # z[i,c] = p times retained mass on row i and histogram c. A pin of s
    # specific letters with multiplicities h has hypergeometric probability
    # prod((c_j)_{h_j})/(d)_s. Include all partial pins; s=0 is essential.
    outcomes = [(i, c) for i in range(n) for c in compositions(d, n)
                if all(not cj or m[i] & (1 << j) for j, cj in enumerate(c))]
    falling = [[prod(range(i-h+1, i+1)) if i >= h else 0
                for h in range(d+1)] for i in range(d+1)]
    costs, coords, rhs = [], [], []
    for s in range(d+1):
        factor = (n*p)**s / falling[d][s]
        for h in compositions(s, n):
            row = len(rhs)
            rhs.extend([p] + [1/n]*n)
            for x, (i, c) in enumerate(outcomes):
                coeff = factor*prod(falling[cj][hj] for cj, hj in zip(c, h))
                if coeff:
                    coords.extend([(row, x), (row+i+1, x)])
                    costs.extend([coeff, coeff])
    A = coo_matrix((costs, tuple(zip(*coords))), shape=(len(rhs), len(outcomes))).tocsr()
    res = linprog(-np.ones(len(outcomes)), A_ub=A, b_ub=rhs, method="highs")
    assert res.success, (m, d, res.message)
    assert np.max(A@res.x - rhs) < 1e-7
    return -res.fun  # p H_d


def matrices(n):
    Q, t = threshold(n)
    Q = float(Q)
    seen = checks = 0
    for m in combinations_with_replacement(range(1 << n), n):
        p = sum(r.bit_count() for r in m)/(n*n)
        if p in (0, 1) or m != representative(m, n):
            continue
        seen += 1
        counts = tuple(sorted(r.bit_count() for r in m))
        low = [c/(n*p) for c in counts if c/n < p]
        a = 1 - len(low)/n
        reg = counts == (n-1,)*(n-1) + (n,)
        X = {d: lp(m, d) for d in sorted({2, 3, 4, 5, t, t+1})}
        checks += len(X)
        for d, h in X.items():
            moment = sum(q**d for q in low)/n
            if a < p:
                assert h + 1e-7 >= a + (p-a)*moment/(1-a)
            else:
                assert abs(h-p) < 1e-7
            for k, g in X.items():
                if d >= k:
                    continue
                assert -1e-7 <= h-g <= moment - sum(q**k for q in low)/n + 1e-7
        top = (1 + (n-1)*Q**t)/(1 + (n-1)*Q**(t+1))
        assert X[t]/X[t+1] <= top + 1e-7
        assert (abs(X[t]/X[t+1]-top) < 1e-7) == reg
    return seen, checks


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lp", action="store_true")
    args = parser.parse_args()
    values = [rows(n) for n in range(2, 8)]
    print(sum(x for x, _ in values), "exact profiles;",
          sum(y for _, y in values), "strict scalar tests;",
          profile(), "relative diagnostics", flush=True)
    if args.lp:
        for n in (2, 3):
            m, c = matrices(n)
            print(n, "by", n, ":", m, "matrix orbits;", c, "pin LPs", flush=True)
