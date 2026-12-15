"""Independent check of the one-extra-reading inequality and its sharp constants.
Python >= 3.11 for Decimal.ln. No external files or packages. Not a proof.
"""
from decimal import Decimal as D, getcontext
from random import Random
getcontext().prec = 110
L = D(2).ln()


def h(x):
    def f(t):
        return t*t.ln() if t else D(0)
    return (f(1+x)+f(1-x))/2


def g(t,x):
    return L*h(t*x)-h(t)*h(x)


def d(t):
    return L*t*t-h(t)


def cap(t,u):
    return max(d(t)*h(u),h(t)*d(u))


def test():
    rng = Random(77423)
    values = [D(v)/100 for v in (1, 10, 25, 50, 75, 90, 99)]
    near = [D(1)/10**k for k in (3, 10, 18)]
    points = [D(0),D(1)] + values + near + [1-x for x in near]
    checked = 0
    for t in values:
        for u in values:
            c = cap(t,u)
            for x in points:
                for y in points:
                    assert g(t,x)*g(u,y) <= c*g(x,y)+D('1e-100')
                    checked += 1
    for _ in range(500):
        t,u,x,y = [D(rng.randrange(1,10**18))/10**18 for _ in range(4)]
        assert g(t,x)*g(u,y) < cap(t,u)*g(x,y)
        checked += 1
    print(checked, 'independent scalar checks')
    for t,u in [(D('.5'),D('.5')), (D('.25'),D('.75')), (D('.99'),D('.1'))]:
        # A corner with one weak and one nearly deterministic experiment.
        small,large = (t,u) if d(t)*h(u) >= h(t)*d(u) else (u,t)
        x = D('1e-7')
        for k in (4, 16, 48, 70):
            y = 1-D(10)**(-k)
            ratio = g(small,x)*g(large,y)/(cap(t,u)*g(x,y))
            print('t,u =',t,u,'k =',k,'fraction of predicted sharp cap',float(ratio))
            assert 0 < ratio < 1
        assert ratio > D('.96')


if __name__ == '__main__':
    test()
