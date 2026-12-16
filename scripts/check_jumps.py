"""Controls for star jumps, separate from the formal proof.

No huge matrix is stored. The exact controls check the sizes of all blocks
and the pin and cover arithmetic with fractions. With --lp use an independent
uncompressed linear program on small integer-weighted instances.
"""
import argparse
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, exp, log, prod
from random import Random


def loss(j):
    u = j ** (-1/(j-1))
    return 1/(1-u+u**j)


def square(n, N, H, S, C, T, j):
    assert H+S == C and 0 < T <= S < C and (N+1)*C*C <= n
    # (multiplicity, row clones, column clones); first block is universal.
    group = [(1, H, n-S-N*T), (1, n-H-N*C, S), (N, C, T)]
    assert sum(m*a for m, a, _ in group) == n
    assert sum(m*b for m, _, b in group) == n
    cells = H*n + sum(m*a*b for m, a, b in group[1:])
    L = F(cells, n)
    assert L == C - F(H*S+N*C*(S-T), n)
    assert max(H, S, T, 1) <= L <= C
    assert min(n-S-N*T, n-H-N*C) >= C
    totals = []
    for m, a, b in group:
        # A diagonal word on this block can pay every nonempty leaf pin.
        # With s>0 a pin selects at most one block label.
        w = min(1, a/L)*min(1, b/L)**j
        for s in range(j+1):
            assert L**s*w <= b**s
            assert L**(s+1)*w <= a*b**s
        totals.append(m*w)
    # Cover by the full row and each singleton's constant leaf word.
    cover = H/L + (S/L)**j + N*(T/L)**j
    assert sum(totals) == cover
    return min(F(1), cover)


def rational():
    bills = finite = 0
    for C in range(2, 10):
        for S in range(1, C):
            for T in range(1, S+1):
                for d in (2, 3, 5, 9):
                    u, q = F(S, C), F(T, C)
                    N = ceil(q**-d)
                    for n in ((N+2)*C*C, 100*(N+1)*C*C):
                        first = square(n, N, C-S, S, C, T, d)
                        assert first == 1
                        bills += 1
                        for k in (d+1, 2*d, 3*d):
                            final = square(n, N, C-S, S, C, T, k)
                            test = 1-u+u**k+q**(k-d)+q**k
                            assert final*(1-k*(q**-d+2)*C/n) <= test
                            bills += 1
                            finite += 1
    data = (500000, 420, 10, 13, 23, 1)
    assert square(*data, 2) == 1
    cap = 1/square(*data, 3)
    assert cap == F(4509882252567, 2980807300000) > F(3, 2)
    assert F(2)*F(5, 3) < F(3, 2)**3
    return bills+2, finite, cap


def weighted_lp(alpha, beta, table, d):
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    import numpy as np

    n = len(alpha)
    p = sum(alpha[i]*beta[j] for i, row in enumerate(table) for j in row)
    outcomes = [(i, *v) for i, row in enumerate(table) for v in product(row, repeat=d)]
    costs, coords, rhs = [], [], []
    for size in range(d+2):
        for scope in combinations(range(d+1), size):
            # One constraint for each distinct nonempty cylinder in this scope.
            ids = {}
            for col, word in enumerate(outcomes):
                values = tuple(word[i] for i in scope)
                if values not in ids:
                    ids[values] = len(rhs)
                    rhs.append(prod((beta if i else alpha)[word[i]]/p for i in scope))
                coords.append((ids[values], col))
                costs.append(1)
    mat = coo_matrix((costs, tuple(zip(*coords))), shape=(len(rhs), len(outcomes))).tocsr()
    res = linprog(-np.ones(len(outcomes)), A_ub=mat, b_ub=rhs, method="highs")
    assert res.success and np.max(mat@res.x - rhs) < 1e-7
    return -res.fun, len(rhs)


def lp():
    rng = Random(20261215)
    solved = pins = pairs = dedicated = 0

    def law(n):
        a = [rng.randrange(1, 15) for _ in range(n)]
        return [v/sum(a) for v in a]

    for n in (2, 3, 4):
        for j in range(48):
            alpha, beta = law(n), law(n)
            if j < 12:
                # Universal row, other labels own their dedicated columns.
                alpha[0], beta[0] = 0.1, 0.8
                for a in (alpha, beta):
                    a[1:] = [(1-a[0])*v/sum(a[1:]) for v in a[1:]]
                table = [range(n)]+[(i,) for i in range(1, n)]
            else:
                table = [tuple(i for i in range(n) if rng.getrandbits(1)) for _ in range(n)]
            b = [sum(beta[v] for v in row) for row in table]
            p = sum(x*y for x, y in zip(alpha, b))
            if not 1e-7 < p < 1-1e-7:
                continue
            weight = [min(1, x/p) for x in alpha]
            M = sum(weight)
            assert M <= min(n, 1/p)+1e-8
            f = {}
            for d in (2, 3, 4):
                W, rows = weighted_lp(alpha, beta, table, d)
                assert 1/loss(d)-1e-7 <= W <= 1+1e-7
                f[d] = W
                D = min(1, sum(x*min(1, y/p)**d for x, y in zip(weight, b)))
                assert W <= D+1e-7
                if all(i in row and beta[i]+1e-9 >= min(p, b[i]) for i, row in enumerate(table)):
                    assert abs(W-D) < 1e-7
                    dedicated += 1
                solved += 1
                pins += rows
                for k, w in f.items():
                    if k < d:
                        assert (w/M)**d <= (W/M)**k+1e-7
                        assert 1-1e-7 <= w/W <= loss(d)+1e-7
                        if n == 2 and k == 2 and d == 3:
                            assert w/W < 1.5
                        pairs += 1
    return solved, pins, pairs, dedicated


def asymptotic():
    checks = 0
    for s, h in product((0.05, 0.25, 0.5, 1.0), (1, 2, 4)):
        for d in (1000, 10000, 100000):
            # Use scaled logarithms: exp(s*d) itself need not fit a float.
            k = d+h
            q = exp(-s + 5*log(d)/d)
            u = 1-3*log(d)/d
            lower = (1-3*k/d**3)/(1-u+u**k+q**h+q**k)
            upper = exp(h*(s*d+log(loss(k)))/k)
            assert lower < upper+1e-10
            if d == 100000:
                assert abs(lower/exp(h*s)-1) < 0.025
            checks += 1
    return checks


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lp", action="store_true")
    args = parser.parse_args()
    bills, trials, price = rational()
    print(bills, "rational prices;", trials, "finite jumps; 2-to-3 example", price,
          ";", asymptotic(), "limit diagnostics", flush=True)
    if args.lp:
        a, b, c, d = lp()
        print(a, "pin LPs;", b, "constraints;", c, "pairs;", d, "dedicated equalities")
