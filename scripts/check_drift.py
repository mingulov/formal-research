#!/usr/bin/env python3
"""Numerical diagnostics for both log-log shifts and signed rounding errors.

Use exact integer indices b=2^(2^k) via log b, not the integers themselves.
Check the finite profiles of LV against the raw log-log formulas of LVI.
The two constants in the final comparison are not claimed sharp. The Lean
theorems, not this finite-precision check, establish the limiting orders.
"""
from decimal import Decimal as D, getcontext
from collections import Counter

from check_hinge import root, L2, TWO

getcontext().prec = 84
TOL = D("1e-28")


def check(a, k, onset, y, nu, offset):
    t = 2**k * L2
    l = t.ln()
    r = 2**a
    beta = (r-1)*y/(2+(r-1)*y)
    gamma = a-beta
    d = D(int((t+nu*l)/y.ln()) + offset)
    K = D(4)
    C = K+2+abs(y.ln().ln())
    assert abs(d*y.ln()-(t+nu*l)) <= K
    logL = t-(1+t).ln()
    logB = logL-d.ln()
    q = d*y.ln()-logB
    if q*q > d:
        return None
    assert abs(logL-(t-l)) <= C
    assert abs(logB-(t-2*l)) <= C
    assert abs(q-(nu+2)*l) <= C
    if onset:
        finite = max(logL, logB+q/r)
        raw = t-l+max(D(0), (nu+2)/r-1)*l
        assert abs(finite-raw) <= 2*C+TOL
        return "below onset" if nu < r-2 else ("onset" if nu == r-2 else "above onset")
    finite = a*logB+(gamma*q if q <= 0 else a*(1+q).ln())
    delta = nu+2
    raw = a*(t-2*l)+(gamma*delta*l if delta <= 0 else a*l.ln())
    penalty = abs(delta.ln())+abs((1+delta).ln()) if delta > 0 else 0
    assert abs(finite-raw) <= a*(2*C+penalty)+TOL
    return "left" if nu < -2 else ("center" if nu == -2 else "right")


def main():
    counts = Counter()
    for a in (2, 3, 5, 8, 12):
        for onset, y in ((True, TWO), (False, root(a))):
            shifts = (-2, 0, 2**a-3, 2**a-2, 2**a-1, 2**(a+1)) if onset else (
                -5, -3, "-2.01", -2, "-1.99", -1, 0, 3)
            for nu in map(D, shifts):
                for offset in (-3, 0, 1, 3):
                    for k in (16, 24, 32, 48, 64, 88, 112, 128):
                        label = check(a, k, onset, y, nu, offset)
                        if label is not None:
                            counts[label] += 1
                        elif k >= 64:
                            raise AssertionError("missing asymptotic test")
    print(sum(counts.values()), "rounded in-window profiles;", dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
