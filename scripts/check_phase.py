#!/usr/bin/env python3
"""Independent arithmetic for the fixed-density, variable-cap tests."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import floor

from check_finite import occupancy


def parameters(C):
    P = Q(1, 3)
    delta = Q(1, 8*C)
    h = 1-P+delta*P
    t = (1-P+delta*P/2)/P
    eps = Q(1, 250*C)
    alpha, gamma = (1+2*eps)*P/h, (1+3*eps)*P/h
    assert P+h-1 == delta*P and C*delta <= Q(1, 8)
    assert 1 < t and 1-P < t*P < h <= 1
    assert 0 < alpha < gamma < 1 and gamma*t <= 1 and h*gamma**2*t <= P
    return P, delta, h, t, eps, alpha, gamma


def width(t, m):
    # Smallest number of earlier sites needed for this capped matrix.
    k = 0
    while t**k < m:
        k += 1
    return k


def split_moment(m, d, k, alpha, ratio):
    # All later indices are high. Condition out their common tag mass.
    X, Y = occupancy(m, k), occupancy(m, d)
    diagonal = Y[1]
    mixed = ratio**k * sum(rx*ry*alpha**(i*j)
                           for i, rx in X.items() for j, ry in Y.items() if j >= 2)
    return diagonal, mixed


def tiny(m, d, k):
    P, _, h, _, _, alpha, _ = parameters(2)
    hist = Counter(frozenset(y) for y in product(range(m), repeat=d))
    assert sum(hist.values()) == m**d
    one = many = 0
    for f in product((0, 1), repeat=m*m):
        weight = alpha**sum(f)*(1-alpha)**(m*m-sum(f))
        for cols, count in hist.items():
            mass = weight*count/m**d
            if len(cols) == 1:
                one += mass  # no earlier pins on the diagonal
            else:
                ok = sum(all(f[x*m+y] for y in cols) for x in range(m))
                many += mass*(h*ok/(P*m))**k
    assert (one, many) == split_moment(m, d, k, alpha, h/P)
    return 2**(m*m)


def variable_caps():
    P, _, h, t, _, alpha, gamma = parameters(2)
    count = rounded = 0
    for d, a in product((2, 3, 4), (8, 16, 32, 48)):
        for N in (3, 4, 5, 3*a+2, a*a, a**4+2, 2**a, 3*floor(t**a), 7**a):
            m = min(N//3, floor(t**a))
            k = width(t, m)
            assert k <= a and m <= t**k
            raw = min(N, t**a)
            assert m <= raw <= 5*m
            rounded += int(N % 3 != 0)
            if Q(k, m) > (gamma-alpha)*alpha**(d-1):
                continue  # the proof switches to the three-letter test here
            one, many = split_moment(m, d, k, alpha, h/P)
            assert one == Q(1, m**(d-1))
            assert many <= (1+d)**d * one
            count += 1
    assert rounded > 0 and count > 0
    return count, rounded


def trim_control():
    P, _, h, t, _, alpha, gamma = parameters(2)
    m, d = 2**17, 3
    a = 8*m
    k = width(t, m)
    assert k == 17 and Q(k, m) <= (gamma-alpha)*alpha**(d-1)
    one, many = split_moment(m, d, k, alpha, h/P)
    assert many <= 64*one and 64*one == Q(1, 2**28)
    # With ALL earlier sites pinned, take the particular ordered tuple
    # (0,1,0) of high indices and matrices whose first two columns are
    # completely full. Their contribution alone is
    # (h/P)^a * alpha^(2*m) / m^d > 2^(a-4*m-17*d).
    assert h/P > 2 and alpha > Q(1, 4) and a-4*m-17*d == 524237


def polynomial_obstruction():
    # Three repeated a-rows, b=3^a and cap 3*a^2, all at fixed P=1/3.
    # The small matrix alternative applies with m=a^2, so b*P^a cancels.
    d, C, a = 3, 10, 10**6
    m = a*a
    P, delta, _, t, eps, alpha, gamma = parameters(C)
    k = width(t, m)
    assert k == 40 and k <= a and Q(k, m) <= (gamma-alpha)*alpha**(d-1)
    assert 8*C/(delta*P*eps) <= 3**20 and a >= 20
    cap = 4*C*(4*C*(1+d))**d/(P*eps**(d+1))
    assert m**(d-1) > cap


if __name__ == "__main__":
    cases = list(product((2, 3), (2, 3), (1, 3)))
    print(sum(tiny(*args) for args in cases), "direct weighted table evaluations")
    count, rounded = variable_caps()
    print(count, "trimmed moments;", rounded, "nonmultiple-of-three caps")
    trim_control()
    print("mixed charge: <= 2^-28 trimmed, > 2^524237 untrimmed")
    polynomial_obstruction()
    print("a=10^6, b=3^a, P=1/3: cap 3*a^2 rules out C=10 using 40 earlier pins")
