"""Independent exact checks and high-precision budget witnesses."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F


def grid():
    tested = explicit = block = 0
    for n in range(2, 10):
        m = n-1
        q = F(n*m, n*m+1)
        top = m + F(1, n)
        for d, k in ((2, 7), (3, 6), (8, 11), (11, 12), (36, 38), (81, 83)):
            e = (d-1)//(k-d)+1
            assert (k-d)*(e-1) < d <= (k-d)*e
            for h in range(1, 10):
                start = e*h
                if start < 2:
                    continue
                assert d*(start+h) <= k*start
                load = m*q**start
                a, b = min(top, 1+load), min(top, 1+load*q**h)
                assert b <= a and (a/b)**e <= n
                tested += 1
                if q**start < F(1, 2):
                    assert (1-b/a)*(1+1/load) == 1-q**h
                    explicit += 1
                else:
                    block += 1
    assert explicit and block
    print(tested, "exact power bounds;", explicit, "untruncated identities")


def relative():
    with localcontext() as c:
        c.prec = 500
        total = late = 0
        for scale in (20, 100, 300):
            n = D(int(D(scale).exp()))
            m = n-1
            logn = n.ln()
            q = n*m/(n*m+1)
            logq = q.ln()

            def model(e):
                # d=e, k=e+1
                theta = 1/(e+1)
                g = ((1-theta)*(1-theta).ln()+theta*(theta.ln()+m.ln())).exp()
                a = m*(e*logq).exp()
                return g*max(1/n**2, 1-(-logn/e).exp())*a/(1+a)

            for a in (D("1.25"), D("2.5"), D("3.5")):
                e = D(int(n*n*logn/a))
                b = D(int(n*(1/a + D("0.03"))))
                r = n*b/(n*b+1)
                t = (e*r.ln()).exp()
                test = (1-r)*t/(n/(n*b+1)+r*t)
                if scale == 300:
                    assert D("0.85") < test/model(e) < D("1.001")
                total += 1
            for factor in (D("0.5"), D(1), D(5), logn.sqrt()):
                e = D(int(logn*factor))
                h = D(int(D("0.96")*n*n*logn/e))
                t = m*(e*h*logq).exp()
                r = (h*logq).exp()
                # The rate may be O(1) here. Allow a fixed 4% loss
                # in the chosen starting degree, not in the price.
                if scale == 300:
                    assert D("0.85") < (1-r)*t/(1+r*t)/model(e) < D("1.03")
                total += 1
            for e in (n*n*logn, n*n*(logn+2), 2*n*n*logn, 8*n*n*logn):
                e = D(int(e))
                load = m*(e*logq).exp()
                assert 2*load < m and 1+3*n*load/m < e/n**2
                assert 2*load/(m*q)*(1+load) < 1
                exact = load*(1-q)/(1+load*q)
                if scale == 300:
                    assert abs(exact/model(e)-1) < D("1e-8")
                total += 1
            for x in (D("0.25"), D(1), D(4)):
                e = D(int(x*n**3))
                # Stabilize by cancelling the large common exponent.
                log_ratio = e*(logq+1/n**2)
                ratio = (m/n)*(n**2*(1-q))*log_ratio.exp()
                # Omit the denominator 1+load*q only after checking
                # that the term is below the diagnostic precision.
                assert m.ln()+(e+1)*logq < -1000
                if scale == 300:
                    assert abs(ratio-(-x).exp()) < D("1e-8")
                late += 1
        print(total, "moving-scale diagnostics;", late, "cubic drift tests")


if __name__ == "__main__":
    grid()
    relative()
