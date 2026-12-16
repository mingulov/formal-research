#!/usr/bin/env python3
"""Exact scalar stress tests for FanMesa; no floating-point logarithms.

Use L=d*x^d, not necessarily the index of an integer width. For W>1,
k=floor(log_2 W) gives 1+k/2 <= 1+log W <= 2+k. For the lower test
replace the logarithmic excess by its lower bound and round the root
of z downward until 2*y^d >= z. This costs an extra factor <= 2 in
the numerator estimate, independently of d.
"""
from collections import Counter
from fractions import Fraction as F


def excess_bounds(w):
    if w <= 1:
        return F(1), F(1)
    k = w.numerator.bit_length() - w.denominator.bit_length()
    if w < 2**k:
        k -= 1
    assert 2**k <= w < 2**(k+1)
    return 1+F(k, 2), F(k+2)


def root(z, d):
    assert z > 1
    lo, hi = F(1), F(2)
    while hi**d < z:
        hi *= 2
    while lo == 1 or 2*lo**d < z:
        mid = (lo+hi)/2
        if mid**d <= z:
            lo = mid
        else:
            hi = mid
    assert 1 < lo and z/2 <= lo**d <= z
    return lo


def check(a, d, x):
    m, u = 2**a-1, F(1, 2**a)
    B = x**d
    L = d*B
    S = (u*(2+m*x))**d
    low, high = excess_bounds(S/B**a)
    cap = lambda H: min(L**a, 2**d, S, (B*H)**a)
    cheap, expensive = cap(low), cap(high)
    assert cheap <= expensive <= 2**a*cheap

    def cost(P, Q):
        assert 0 < P < Q <= u
        g = 2*P+m*Q-1
        assert 0 < g <= u
        Y = min((u/P)**d, (g*L)*(u/Q)**d, (g*L)**a)
        assert Y <= min(2**d, S, L**a, (8*B*low)**a)
        assert Y <= 8**a * cheap
        return Y

    # Independent grid of priors: include vanishingly small positive gaps.
    tests = 0
    for j in (0, 1, 4, 8, 15):
        Q = u*(1-F(j, 16*(m+2)))
        threshold = (1-m*Q)/2
        for t in (2, 3, 8, 32, 127, 2**30):
            P = threshold+(Q-threshold)/t
            cost(P, Q)
            tests += 1

    c = u/4
    z = c*min(L, B*low)
    g = z/L
    D = (1+g/u)**d
    K = 3*(4*a)**a
    assert c*B <= z and g <= c and 0 < g
    assert (c/2)**a * expensive <= z**a
    assert D*expensive <= K*min(S, 2**d)
    if z <= 1:
        price, label = F(1), "unit"
    else:
        y = root(z, d)
        P = (1+g)/(2+m*y)
        Q = y*P
        assert (u*(2+m*y))**d >= c*S/2
        if Q > u:
            P, Q, label = (u+g)/2, u, "capped"
        else:
            label = "balanced"
        assert 2*P+m*Q == 1+g
        price = cost(P, Q)
        tests += 1
        assert price >= min(z**a, (u*(2+m*y)/(1+g))**d, 2**d/D)
    assert expensive <= max((2/c)**a, 2*K/c)*price
    return label, tests


def main():
    labels, tests = Counter(), 0
    for a in (2, 3, 4, 6, 8, 11):
        for d in (1, 2, 4, 8, 13, 24, 48, 96, 192):
            for x in (F(1, 2), 1-F(1, d+1), F(1), 1+F(1, d),
                      1+F(1, (a-1)*2**a), F(9, 8), F(6, 5),
                      F(3, 2), F(19, 10), F(2), F(21, 10), F(3)):
                label, count = check(a, d, x)
                labels[label] += 1
                tests += count
    assert set(labels) == {"unit", "balanced", "capped"}
    print(sum(labels.values()), "profiles;", tests, "admissible tests;", dict(labels))


if __name__ == "__main__":
    main()
