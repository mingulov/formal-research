"""Check one-hole staircase estimates; only the Lean results certify limits."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F

from check_slice import clipped


def seven():
    q = F(42, 43)
    cut = F(1243, 1225)
    ends = [(1+6*q**(h*55))/(1+6*q**(h*56)) for h in (1, 2)]
    assert 2*q**55 <= 1
    tail = 1 + 3*6*q**165*(1-q)
    test = clipped(7, 5, 55)/clipped(7, 5, 56)
    assert max(*ends, tail) < cut < test
    print("7 x 7 bounds for gaps 1, 2, >=3; threshold; witness:",
          [round(float(x), 9) for x in (*ends, tail, cut, test)])


def exact():
    checked = tail = clips = 0
    for n in range(2, 10):
        m = n-1
        q = F(n*m, n*m+1)
        top = m + F(1, n)

        def bill(d):
            return 1+m*q**d

        for d, delta in ((2, 5), (7, 3), (13, 2), (39, 1), (157, 2)):
            e = (d+delta-1)//delta
            for h in range(1, 8):
                first = max(2, (d*h+delta-1)//delta)
                assert d*h <= first*delta and (e-1)*h < first
                bound = bill(first)/bill(first+h)
                for a in (first, first+1, first+4, h*e+2):
                    ratio = min(top, bill(a))/min(top, bill(a+h))
                    raw = bill(a)/bill(a+h)
                    assert 1 <= ratio <= raw <= bound <= 1/q**h
                    clips += ratio != raw
                    checked += 1
                    if 2*q**(e-1) <= 1:
                        for j in range(1, h+1):
                            assert ratio-1 <= j*m*q**((e-1)*j)*(1-q)
                            tail += 1
    assert clips and tail
    print(checked, "exact comparisons;", clips, "active clips;", tail, "tail bounds")


def diagnostic():
    checked = 0
    with localcontext() as ctx:
        ctx.prec = 500
        # d=e, k=e+1. The first allowed start for gap h is exactly eh.
        for a in (20, 100, 300):
            n = D(int(D(a).exp()))
            logn = n.ln()
            q = n*(n-1)/(n*(n-1)+1)
            logq = q.ln()
            samples = [(int(n*n*logn*D(x)), D(j))
                       for x, j in (("0.65", 1), ("0.4", 2), ("0.28", 3))]
            for j in (2, 3, 4):
                for y in map(D, (-2, 0, 2)):
                    samples.append((int((logn+y)*n*n/j), max(j-1, j/(1+y.exp()))))
            for e, target in samples:
                assert 2*(e*logq).exp() <= 1
                # No clipping for D >= e in these diagnostics.
                assert 1+(n-1)*(e*logq).exp() < n-1+1/n
                scores = []
                for h in range(1, 9):
                    load = (n-1)*(e*h*logq).exp()
                    scores.append(n*n*((1+load)/(1+load*q**h)-1))
                beyond = n*n*9*(n-1)*(e*9*logq).exp()*(1-q)
                assert beyond < max(scores)
                if a == 300:
                    assert abs(max(scores)-target) < D("1e-8")
                checked += 1
    print(checked, "staircase and clipped-logistic diagnostics")


if __name__ == "__main__":
    seven()
    exact()
    diagnostic()
