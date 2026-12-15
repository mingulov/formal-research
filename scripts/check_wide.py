"""Checks for the sharp all-prior, all-degree star comparison.

Rational checks use a two-scale block matrix represented by multiplicities.
The scalar optimization control scans test points independently.  With
--lp, uncompressed assignment-by-pin LPs test the arbitrary-law reduction.
"""
import argparse
from fractions import Fraction as F
from itertools import product
from math import exp, log, sqrt
from random import Random

from check_jumps import square, weighted_lp
from check_ramp import retained


def model(m, d, k):
    c = retained(k)
    q = min(exp(-log(m)/d), exp(log(d*c/((k-d)*m))/k))
    return q, m*q**d/(c+m*q**k)


def rational():
    pairs = 0
    for N, C in product((0, 1, 2, 5, 16), (2, 3, 5, 8)):
        for S in range(1, C):
            for T in range(1, S+1):
                u, q = F(S, C), F(T, C)
                size = (N+1)*C*C
                a = [F(C-S, size), 1-F(C-S+N*C, size)]+N*[F(C, size)]
                b = [1-F(S+N*T, size), F(S, size)]+N*[F(T, size)]
                P = a[0]+sum(x*y for x, y in zip(a[1:], b[1:]))
                assert P == C/F(size)-(S*(C-S)+N*C*(S-T))/F(size)**2
                assert sum(a) == sum(b) == 1 and min(a+b) > 0
                A = a[0]/P
                for d, k in ((2, 3), (2, 8), (3, 6), (4, 5), (7, 23)):
                    def price(j):
                        w = square(size, N, C-S, S, C, T, j)
                        direct = A+sum((x/P)**j for x in b[1:])
                        assert w == min(F(1), direct)
                        return w
                    w, z = price(d), price(k)
                    m = N+1
                    # Eliminate the d-th root and clear all denominators.
                    assert ((z-A)/(1-A)/m)**d >= ((w-A)/m)**k
                    assert min(1, m*q**d) <= min(1, 1-u+u**d+N*q**d)
                    pairs += 1
    # The asymptotic model is not a finite identity. At m=1, d=2, k=8,
    # c_8>1/4, since 8*(3/4)^7>1. Then 2(1/4+x^4)-x >= 1/8
    # by the tangent to x^4 at x=1/2, so the scalar maximum is <2.
    assert 8*F(3, 4)**7 > 1
    a = square(16, 0, 1, 3, 4, 3, 2)
    b = square(16, 0, 1, 3, 4, 3, 8)
    assert a/b == F(10561676744005, 4903947862837) > 2
    print(pairs, "rational degree pairs; finite nonidentity", a/b, flush=True)


def scalar():
    tests = trials = 0
    for k in (3, 4, 7, 8, 24, 127, 1000, 10000):
        for d in sorted({2, max(2, k//4), max(2, k//2), k-1}):
            for m in (1, 2, 3, 10, 1000, 10**12, 10**80):
                q, Y = model(m, d, k)
                c = retained(k)
                u = max(exp(-log(k)/(k-1)), q)
                a = min(1., 1-u+u**d+(m-1)*q**d)
                b = min(1., 1-u+u**k+(m-1)*q**k)
                assert a/b >= Y*(1-1e-10)
                # Compare with a dense scan in both q and -k log q.
                for j in range(1001):
                    for z in (j/1000, exp(-j/(5*k))):
                        assert min(1., m*z**d)/(c+m*z**k) <= Y*(1+1e-10)
                        tests += 1
                if k == 2*d:
                    expected = sqrt(m/c)/2 if m*c <= 1 else m/(1+m*c)
                    assert abs(Y/expected-1) < 1e-10
                trials += 1
    print(trials, "scalar profiles;", tests, "independent trial comparisons", flush=True)


def lp():
    rng = Random(64732671)
    solved = pins = pairs = ids = 0
    for n in (2, 3, 4):
        for j in range(42):
            def law():
                v = [rng.randrange(1, 25) for _ in range(n)]
                return [F(x, sum(v)) for x in v]
            a, b = law(), law()
            if j < 8:
                table = [range(n)]+[(i,) for i in range(1, n)]
                a = [F(1, 10)]+[F(9, 10*(n-1))]*(n-1)
                b = [F(4, 5)]+[F(1, 5*(n-1))]*(n-1)
            else:
                table = [tuple(i for i in range(n) if rng.getrandbits(1)) for _ in range(n)]
            rows = [sum(b[v] for v in row) for row in table]
            P = sum(x*y for x, y in zip(a, rows))
            if not 0 < P < 1:
                continue
            A = min(1., float(sum(x for x, y in zip(a, rows) if y >= P)/P))
            values = {}
            for k in range(2, {2: 8, 3: 6, 4: 5}[n]):
                w, size = weighted_lp(list(map(float, a)), list(map(float, b)), table, k)
                if j < 8:
                    expected = min(1, a[0]/P+sum(min(1, x/P)**k for x in b[1:]))
                    assert abs(w-float(expected)) < 1e-7
                    ids += 1
                solved += 1
                pins += size
                for d, u in values.items():
                    q = (max(0., u-A)/(n-1))**(1/d)
                    assert A+(1-A)*(n-1)*q**k <= w+1e-7
                    # Unrepaired extension, optimized over the original
                    # probability of all low rows (not assumed to be u-A).
                    r = min(u, (n-1)*(d/k)**(d/(k-d)))
                    assert u-r+(n-1)*(r/(n-1))**(k/d) <= w+1e-7
                    pairs += 1
                values[k] = w
    print(solved, "labelled LPs;", pins, "pins;", pairs, "degree pairs;",
          ids, "diagonal checks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lp", action="store_true")
    args = parser.parse_args()
    rational()
    scalar()
    if args.lp:
        lp()
