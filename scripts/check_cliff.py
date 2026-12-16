"""Independent rational checks for the logarithmic transition (LI).

The test variable x is exp(1/c), so the normalized exponential scale
x^exponent can be tested without logarithms. This is not a simulation
of the unknown finite infimum. Run with python3 -B scripts/check_cliff.py.
"""

from fractions import Fraction as F


def base(a, x):
    return (2 + (2**a - 1) * x) / (2**a)


def gap(a, x):
    return x**a - base(a, x)


def root_bracket(a, n):
    l, r = F(1), F(2)
    assert gap(a, l) < 0 < gap(a, r)
    for _ in range(n):
        x = (l + r) / 2
        if gap(a, x) <= 0:
            l = x
        else:
            r = x
    assert gap(a, l) <= 0 < gap(a, r) and r - l == F(1, 2**n)
    return l, r


def threshold(a, x):
    """Find the price where the two exponential rates coincide."""
    m = 2**a - 1
    u = F(1, m + 1)
    # Independent elimination from 2P+mQ=1 and Q/P=x.
    p, q = 1 / (2 + m * x), x / (2 + m * x)
    assert 2 * p + m * q == 1
    assert u / p == x * u / q == base(a, x)
    assert (q <= u) == (x <= 2)
    v = min(x**a, max(x, u / p))
    assert (v == x) == (x >= 2)
    assert (v == x**a) == (gap(a, x) <= 0)
    if v > x:
        # Below the limit but above the baseline: both prices furnish
        # a simultaneous lower bound by the mixed-cylinder obstruction.
        w = (v + x) / 2
        P, Q = u / w, u * x / w
        assert 0 < P < Q <= u and 2 * P + m * Q > 1
        assert min(x**a, u / P, x * u / Q) == w < v
    if v < x**a:
        # Above the limit and below saturation: the same elimination
        # with the other sign gives an independent-sampler upper bound.
        w = (v + x**a) / 2
        P, Q = u / w, u * x / w
        assert 0 < P < Q <= u and 2 * P + m * Q < 1
        assert max(u / P, x * u / Q) == w > v
    return 0 if v == x else 2 if v == x**a else 1


def main():
    assert base(2, F(3, 2)) == F(13, 8)
    assert F(3, 2) < F(13, 8) < F(3, 2) ** 2
    counts = [0, 0, 0]
    for a in range(2, 25):
        l, r = root_bracket(a, 128)
        assert 1 < l < r < F(3, 2)
        for x in [l, r, (1 + l) / 2, (r + 2) / 2]:
            counts[threshold(a, x)] += 1
        for k in range(1, 513):
            x = 1 + F(k, 256)
            counts[threshold(a, x)] += 1
    print("23 root brackets of width 2^-128;", sum(counts), "rational price checks")
    print("baseline, intermediate, saturated:", counts)


if __name__ == "__main__":
    main()
