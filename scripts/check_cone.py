"""Independent arithmetic and labelled LP controls for degree cones."""
import argparse
from fractions import Fraction as F
from itertools import combinations
from random import Random


def model_power(m, d, k):
    return F(d**d * ((k-d)*m)**(k-d), k**k)


def hole(Q, U, m, D):
    return min(U, 1 + m*Q**D)


def controls():
    count = rounded = probes = 0
    for n in range(2, 15):
        m, Q, U = n-1, F(n*(n-1), n*(n-1)+1), n-1+F(1, n)
        assert m*(1-Q*Q) < 1
        for d in (2, 3, 5, 8, 13, 30):
            for k in sorted({d+1, d+2, d+3, 2*d, 3*d, 5*d}):
                count += 1
                w = model_power(m, d, k)
                if k == 2*d:
                    assert w == F(m, 4)**d
                for a in (F(1, 2), 1, 2, 3, 5, 20, 72):
                    assert a**d * m**(k-d) <= (1+a)**k * w
                    probes += 1
                if w > 1:
                    # u^k and (Q^j)^k are rational even when u is not.
                    y = F(d, (k-d)*m)
                    assert 0 < y < 1
                    target = y**d
                    lo, hi = 0, 1
                    while Q**(k*hi) >= target:
                        lo, hi = hi, 2*hi
                    while hi-lo > 1:
                        mid = (lo+hi)//2
                        if Q**(k*mid) >= target:
                            lo = mid
                        else:
                            hi = mid
                    assert Q**(k*hi) < target <= Q**(k*lo)
                    D = hi + 1
                    K = k*D//d
                    assert 2 <= D < K and d*K <= k*D
                    assert Q**K <= y and Q**(k*(D-2)) >= target
                    ratio = hole(Q, U, m, D)/hole(Q, U, m, K)
                    assert ratio**k > w and ratio**k <= n**(k-d)
                    assert (ratio-1)**k <= w
                    rounded += 1
    # Finite equality with the lower model is false even with a cap of two.
    x = hole(F(2, 3), F(3, 2), 1, 2)/hole(F(2, 3), F(3, 2), 1, 4)
    assert x == F(117, 97) > 1 and model_power(1, 2, 4) < 1
    # Merely having two letters is not a bound on the positive center atoms.
    # This equality-table example breaks both uniform n=2 bounds.
    q, x = F(19, 20), F(47, 50)
    p = (q-x)/(2*q*(1-x))
    a, b = p*(1-x), 1-p*q
    assert a*b + (1-a)*(1-b) == p
    price = (1-x+q**20)/(1-x+q**40)
    assert 0 < a < p < 1/2 and b > p and price > 2
    print(count, "budgets;", rounded, "rounded gains;", probes, "power probes; two exclusions")


def lp():
    from check_jumps import weighted_lp

    rng = Random(213487)
    solved = pins = pairs = 0
    for n in (2, 3, 4):
        for j in range(32):
            rows = ([range(n)] + [range(n-1)]*(n-1) if j == 0 else
                    [[c for c in range(n) if rng.getrandbits(1)] for _ in range(n)])
            if sum(map(len, rows)) in {0, n*n}:
                continue
            alpha = [1/n]*n
            beta = [1/n]*n if j % 2 == 0 else [rng.randrange(1, 40) for _ in alpha]
            beta = [v/sum(beta) for v in beta]
            degree = [sum(beta[c] for c in row) for row in rows]
            density = sum(degree)/n
            m = n/sum(v >= density-1e-10 for v in degree) - 1
            g = {}
            for D in (2, 3, 4, 5):
                g[D], p = weighted_lp(alpha, beta, rows, D)
                solved += 1
                pins += p
                if j == 0:
                    Q, U = F(n*(n-1), n*(n-1)+1), n-1+F(1, n)
                    assert abs(g[D] - hole(Q, U, n-1, D)/U) < 1e-7
            for D, K in combinations(g, 2):
                for d, k in ((D, K), (2, 4), (7, 11), (2, 7)):
                    if d*K > k*D:
                        continue
                    ratio = g[D]/g[K]
                    assert ratio >= 1-1e-7
                    if m > 0:
                        model = (d**d * ((k-d)*m)**(k-d) / k**k)**(1/k)
                        assert ratio <= 1+model+1e-7
                    assert ratio <= (1+m)**(1-d/k) + 1e-7
                    pairs += 1
    print(solved, "labelled LPs;", pins, "pins;", pairs, "admissible comparisons")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lp", action="store_true")
    controls()
    if parser.parse_args().lp:
        lp()
