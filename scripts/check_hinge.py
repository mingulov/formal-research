#!/usr/bin/env python3
"""Independent high-precision diagnostics for both logarithmic transitions.

All widths here are the exact integers b=2^n. Only logs of the costs
of LIV and LV are evaluated; we do not compute a finite-law infimum.
The root is bracketed with exact integers, then converted to Decimal.
The diagnostics, unlike the Lean proofs, are not certified bounds.
"""
from decimal import Decimal as D, getcontext
from collections import Counter

getcontext().prec = 84
TWO = D(2)
L2 = TWO.ln()
TOL = D("1e-54")


def root(a):
    r = 2**a
    scale = 2**292
    left, right = scale, scale*2

    def diff(y):
        return r*y**a - (2*scale+(r-1)*y)*scale**(a-1)

    while right-left > 1:
        mid = (left+right)//2
        if diff(mid) > 0:
            right = mid
        else:
            left = mid
    assert diff(left) <= 0 < diff(right)
    return D(left)/scale


def evaluate(a, n, d, y, onset):
    r = 2**a
    logb = n*L2
    logd = d.ln()
    logL = logb - (1+logb).ln()
    logB = logL-logd
    logt = max(D(0), logb-a*L2)
    logF = (logt-(1+logt).ln())*d/(d+1)
    x = (logB/d).exp()
    logS = d*((2+(r-1)*x)/r).ln()
    logH = (1+max(D(0), logS-a*logB)).ln()
    logU = max(logF, min(a*logL, d*L2, logS, a*(logB+logH)))
    q = d*y.ln()-logB
    if q*q > d:
        return None
    beta = (r-1)*y/(2+(r-1)*y)
    linear = d*((2+(r-1)*y)/r).ln()-beta*q
    assert -TOL <= logS-linear <= q*q/d+TOL
    if onset:
        approx = max(logL, logB+q/r)
        assert -1-TOL <= approx-logU <= L2+2+a*L2+TOL
        label = "ternary" if q <= r*logd else "rising"
    else:
        approx = a*logB+((a-beta)*q if q <= 0 else a*(1+q).ln())
        delta = L2-a*y.ln()
        theta = y.ln()/(2*a+1)
        assert approx-logU <= a*L2+1/(4*delta)+TOL
        assert logU-approx <= max(1, D(a)*D(a).ln(), 2*a/(4*theta)-theta.ln())+TOL
        label = "exponential" if q <= 0 else "polynomial"
    return label, abs(logU-approx)


def main():
    hits = Counter()
    worst = D(0)
    for a in (2, 3, 4, 5, 6, 8, 10, 12):
        for onset, y in ((True, TWO), (False, root(a))):
            for n in (16, 64, 256, 1024, 2**16, 2**24, 2**40, 2**60):
                t = n*L2
                shifts = (-2, 0, 2**a-2, 2**a) if onset else (-4, -2, -1, 0, 2)
                candidates = {(t+s*t.ln())/y.ln() for s in shifts}
                # Border of the square-root window plus rounding to either side.
                d0 = t/y.ln()
                candidates.update(d0+s*d0.sqrt()/y.ln() for s in (D("-.97"), D(".97")))
                for d in sorted({D(int(v)+j) for v in candidates for j in (0, 1) if v >= 1}):
                    result = evaluate(a, n, d, y, onset)
                    if result is None:
                        continue
                    label, error = result
                    hits[label] += 1
                    worst = max(error, worst)
    assert len(hits) == 4
    print(sum(hits.values()), "in-window profiles;", dict(sorted(hits.items())))
    print("max |log U - log shape|:", round(worst, 9))


if __name__ == "__main__":
    main()
