"""Independent arithmetic and LP controls for the fixed-gap profile.

Small-table LPs use all labelled satisfying assignments and all pins.
Large tests use exact integer block counts or stable scaled logarithms;
a log diagnostic is not a finite certificate.
"""
import argparse
from fractions import Fraction as F
from itertools import product
from math import ceil, exp, expm1, floor, log
from random import Random

from check_jumps import square, weighted_lp


def retained(k):
    z = -log(k)/(k-1)
    return -expm1(z)+exp(z*k)


def first_false(lo, hi, predicate):
    # The answer is the least integer at which a monotone test fails.
    while lo < hi:
        mid = (lo+hi)//2
        if predicate(mid):
            lo = mid+1
        else:
            hi = mid
    return lo


def exact():
    seen = near = smaller = 0
    for d, h in product((3, 5, 8, 12, 17, 24), (1, 2, 4, 9)):
        k = d+h
        S = first_false(0, k, lambda s: k*s**(k-1) <= k**(k-1))-1
        assert k*S**(k-1) <= k**(k-1) < k*(S+1)**(k-1)
        for n in (2, k, k**2, k**3+1, 2**d*k**3, 3**d*k**3+1, k**(d+3), k**(2*d)):
            T = first_false(1, k*k+1, lambda t: t**d*n <= k**(d+3))
            assert (T-1)**d*n <= k**(d+3) < T**d*n
            if T > S:
                assert S**d*n <= k**(d+3)
                near += 1
                continue
            q, u = F(T, k), F(S, k)
            N = ceil(q**-d)
            assert (N+1)*k*k <= n
            assert k*(q**-d+2)*k/n <= F(3, k)
            assert square(n, N, k-S, S, k, T, d) == 1
            W = square(n, N, k-S, S, k, T, k)
            assert W*(1-F(3, k)) <= 1-u+u**k+q**h+q**k
            smaller += W < 1
            seen += 1
    assert min(near, smaller) > 0
    print(seen, "integer block pairs;", near, "one-column fallbacks;",
          smaller, "strict increases", flush=True)


def profile():
    seen = near = 0
    for d, h in product((100, 1000, 10000, 1000000), (1, 2, 4, 10)):
        k = d+h
        c = retained(k)
        u = floor(exp(-log(k)/(k-1))*k)/k
        for log_n in (log(2), log(d), log(d)*5, .2*d, 1.5*d, 10*d,
                      *(d*(s-log(c))/h for s in (-2, -1, 0, 1, 2))):
            if log_n < log(2):
                continue
            r = exp(-log(k)/d)
            b = exp(-log_n/d)
            scale = c+b**h
            q = (floor(k*b/r**3)+1)/k
            if q > u:
                near += 1
                value = scale
            else:
                test = 1-u+u**k+q**h+q**k
                assert test <= scale*((1/r)**(3*h)+(h+2)/(k*c)) + 1e-12
                value = scale*max(1, (1-3/k)/test)
            window = h*log_n/d+log(c)
            assert abs(scale/c/(1+exp(-window))-1) < 1e-12
            if d == 1000000:
                assert .91 < value < 1.001, (d, h, log_n, value)
            seen += 1
    assert near
    print(seen, "scaled profile diagnostics;", near, "one-column cases", flush=True)


def lp():
    rng = Random(299792458)
    solved = pins = pairs = cuts = restored = 0
    for n, _ in product((2, 3, 4), range(48)):
        def law():
            a = [rng.randrange(1, 30) for _ in range(n)]
            return [F(x, sum(a)) for x in a]

        alpha, beta = law(), law()
        table = [tuple(j for j in range(n) if rng.getrandbits(1)) for _ in range(n)]
        rows = [sum(beta[v] for v in row) for row in table]
        P = sum(x*y for x, y in zip(alpha, rows))
        if not 0 < P < 1:
            continue
        A = min(1., float(sum(x for x, y in zip(alpha, rows) if y >= P)/P))
        M = float(sum(min(1, x/P) for x in alpha))
        assert 1 <= M <= n
        mass = {}
        for k in (2, 3, 4):
            W, size = weighted_lp(list(map(float, alpha)), list(map(float, beta)), table, k)
            assert A+(1-A)**k <= W+1e-7
            solved += 1
            pins += size
            for d, U in mass.items():
                h = k-d
                b = M**(-1/d)
                x = U/W
                for j in range(21):
                    t = j/20
                    free = A+((1-A)*t)**h*(U-A)-h*M*t**d
                    assert free <= W+1e-7
                    restored += free > t**h*(U-M*t**d)+1e-8
                    assert U*(A+(1-A)**(h+1)*t**h) <= W+h*M*t**d+1e-7
                    cuts += 1
                for theta in (.05, .25, .6, .95, 1.):
                    c = retained(k)
                    r = k**(-1/d)
                    D = (1-theta)*r**h
                    G = exp(h*(-log(c)/k))
                    assert x*(c+log(theta)/k+D*b**h) <= 1+(h+1)*b**h+h/(k*c)+1e-7
                    cap = max((h+1)/theta*c+G, 1+(h-log(theta))/(k*c)+(theta+1-D)*G)
                    assert x*(c+b**h) <= cap+1e-7
                pairs += 1
            mass[k] = W
    assert restored
    print(solved, "uncompressed LPs;", pins, "pins;", pairs, "degree pairs;",
          cuts, "refill bounds;", restored, "improved over threshold alone")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lp", action="store_true")
    args = parser.parse_args()
    exact()
    profile()
    if args.lp:
        lp()
