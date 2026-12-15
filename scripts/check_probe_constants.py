"""Independent rational enclosure of the two-probe examples.

This checks the numerical illustration only. The Lean results use the
symbolic constants and do not import these calculations.
"""
from fractions import Fraction as F


def series(t, n, derivative=False):
    """Bound h or its derivative by a partial sum plus a geometric tail."""
    if not 0 < t < 1:
        raise ValueError("the series control needs an interior probe")

    def term(j):
        if derivative:
            return t ** (2*j - 1) / (2*j - 1)
        return t ** (2*j) / ((2*j) * (2*j - 1))

    value = sum(term(j) for j in range(1, n + 1))
    # Coefficients in both positive series decrease.
    return value, value + term(n + 1) / (1 - t*t)


def retention(lo, hi):
    a, a_hi = series(lo, 20)
    b, b_hi = series(hi, 20)
    c, c_hi = series(lo, 20, derivative=True)
    d, d_hi = series(hi, 20, derivative=True)
    # Twice the two constants. The common factor of two cancels.
    lower = b * lo**2 - a_hi * hi**2
    lower_hi = b_hi * lo**2 - a * hi**2
    upper = a * d * hi - b_hi * c_hi * lo
    upper_hi = a_hi * d_hi * hi - b * c * lo
    assert 0 < lower <= lower_hi and 0 < upper <= upper_hi
    return (lower / upper_hi)**2, (lower_hi / upper)**2


if __name__ == "__main__":
    for t, u, floor in ((F(1, 8), F(1, 4), 93785), (F(1, 4), F(1, 2), 75554)):
        left, right = retention(t, u)
        assert F(floor, 100000) < left <= right < F(floor + 1, 100000)
        print(f"{t}, {u}: {floor}/100000 < (lower/upper)^2 < {floor + 1}/100000")
