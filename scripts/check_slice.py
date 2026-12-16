"""Exact and labelled controls for the small-excess threshold tests."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations
from decimal import Decimal as D, localcontext
from random import Random


def clipped(n, b, d):
    return min(F(1), F(n, n*b+1) + F(n*b, n*b+1)**d)


def narrow():
    tested = budgets = 0
    for n in range(2, 11):
        m = n-1
        q = F(n*m, n*m+1)
        top = m + F(1, n)
        e = 2
        while not (2*q**e < 1 and 1+3*n*q**e < F(e, n*n)
                   and 2*q**(e-1)*(1+m*q**e) < 1):
            e += 1

        def width(d):
            return min(top, 1+m*q**d)

        for delta in (1, 2, 5, 13):
            for d in sorted({(e-1)*delta+1, e*delta}):
                k = d+delta
                budgets += 1
                assert (d-1)//delta+1 == e
                target = width(e)/width(e+1)
                assert target > 1
                for j in range(1, 10):
                    first = (j*d+delta-1)//delta
                    for D in (first, first+1, first+7):
                        K = D+j
                        assert d*K <= k*D and D >= e+(e-1)*(j-1)
                        test = width(D)/width(K)
                        assert test <= target
                        assert (test == target) == (j == 1 and D == e)
                        tested += 1
    print(budgets, "narrow budgets;", tested, "exact degree comparisons")


def scale():
    tests = 0
    # At log n=300 the test includes differences smaller than 10^-120.
    # Extra precision keeps both the integer rounding and those differences.
    with localcontext() as ctx:
        ctx.prec = 500
        for logn in (10, 25, 100, 300):
            n = D(int(D(logn).exp()))
            log_n = n.ln()
            q = n*(n-1)/(n*(n-1)+1)
            for x in map(D, (-2, 0, 2)):
                e = int(n*n*(log_n+x))
                load = (n-1)*(e*q.ln()).exp()
                gain = (1-q)*n*n*load/(1+load*q)
                assert abs(gain-1/(1+x.exp())) < 40*(1+log_n)/n
                tests += 1
            for j, k in ((30, 45), (55, 70), (65, 80), (80, 90)):
                x, b = D(j)/100, D(k)/100
                e = int(n*n*log_n*x)
                m = int(n*b)
                q = n*m/(n*m+1)
                power = (e*q.ln()).exp()
                coeff = n*n*(1-q)/(q+n/(n*m+1)/power)
                assert 0 < coeff < 1/b
                if logn == 300:
                    assert abs(coeff-1/b) < D("1e-8")
                tests += 1
    print(tests, "critical and adjustable-column diagnostics")



def lp():
    from check_jumps import weighted_lp

    rng = Random(558002)
    solved = pins = equal = unequal = slices = 0
    for n in (2, 3, 4):
        for b, c in combinations(range(n+1), 2):
            for j in range(10):
                alpha = [rng.randrange(1, 25) for _ in range(n)]
                alpha = [F(t, sum(alpha)) for t in alpha]
                beta = [F(1, n)]*n
                if j == 0:
                    alpha = beta
                top = 1 if j == 0 else rng.randrange(1, n)
                high = sum(alpha[:top])
                p = (high*c+(1-high)*b)/n
                aligned = j < 5
                rows = [tuple(sorted(rng.sample(range(n), c))) for _ in range(top)]
                rows += [tuple(range(b)) if aligned else tuple(sorted(rng.sample(range(n), b)))
                         for _ in range(n-top)]
                for d in (2, 3, 4):
                    value, count = weighted_lp([float(t) for t in alpha],
                                               [float(t) for t in beta], rows, d)
                    pins += count
                    solved += 1
                    q = F(b, n)/p
                    lo = min(1, high/p + min(1, (1-high)/p)*q**d)
                    hi = min(1, high/p + ((1-high)/p)*q**d)
                    assert float(lo)-1e-7 <= value <= float(hi)+1e-7
                    if aligned or 1-high <= p:
                        assert abs(value-float(lo)) < 1e-7
                        equal += 1
                    if value > float(lo)+1e-7:
                        unequal += 1
                    if j == 0 and 1 <= b <= n-2 and c == b+1:
                        assert lo == clipped(n, b, d)
                        slices += 1
    assert unequal > 0
    print(solved, "labelled LPs;", pins, "pins;", equal, "required equalities;",
          unequal, "strict improvements over aligned lows;", slices, "slice tests")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--lp", action="store_true")
    narrow()
    scale()
    if parser.parse_args().lp:
        lp()
