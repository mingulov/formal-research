"""Two-noise endpoint calibration, with negative control near one."""
from decimal import Decimal as D, getcontext

getcontext().prec = 130


def h(t):
    return ((1+t)*(1+t).ln() + (1-t)*(1-t).ln()) / 2


def dh(t):
    return ((1+t).ln() - (1-t).ln()) / 2


def main():
    checks = failed = 0
    probes = [D(t) for t in (".25", ".71", ".88", ".99", ".999",
                            ".9999", ".99999", ".999999", ".99999999")]
    points = ([D(i)/100 for i in range(1, 100)] +
              [D(10)**-i for i in (4, 12, 24)] +
              [1-D(10)**-i for i in (4, 12, 24)])
    for i, t in enumerate(probes):
        for u in probes[i+1:]:
            ht, hu = h(t), h(u)
            a = (hu*t*t-ht*u*u)/2
            b = (ht*u*dh(u)-hu*t*dh(t))/2
            assert 0 < a < b
            for x in points:
                r = (hu*h(t*x)-ht*h(u*x))/(x*x*(1-x*x))
                assert a < r < b, (t, u, x, a, r, b)
                checks += 1
            if hu*t**4 > ht*u**4:
                failed += 1
    assert failed and h(D(".99999"))*D(".9999")**4 > h(D(".9999"))*D(".99999")**4
    print(checks, "strict brackets;", failed, "pairs violate the old coefficient ordering")


if __name__ == "__main__":
    main()
