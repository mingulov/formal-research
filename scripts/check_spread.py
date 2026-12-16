#!/usr/bin/env python3
"""Exact product-restriction checks for arbitrary copy counts."""
from fractions import Fraction as Q
from itertools import product

LABELS = range(3)
SETS = range(1, 8)


def inside(mask):
    return [i for i in LABELS if mask & (1 << i)]


def law(weights):
    return [Q(x, sum(weights)) for x in weights]


def price(P, mass):
    return max(1, P/mass)


def rectangles(table, earlier, later, a, b):
    """Search all repeated/support and hub/support letter subsets.

    Only allow choices where adding another identical row does not
    increase the product price. Then the same bound holds for all d.
    """
    rows = [table >> (3*i) & 7 for i in LABELS]
    q = {s: sum(later[i] for i in inside(s)) for s in SETS}
    r = {s: sum(earlier[i] for i in LABELS if rows[i] & s == s) for s in SETS}
    P = sum(later[i]*r[1 << i] for i in LABELS)
    if not P:
        return None
    choices = []
    for Y in SETS:
        if q[Y] < P**a:
            continue
        for H in SETS:
            if not q[H] or not r[Y|H]:
                continue
            # The common earlier site is paid only once.
            C = (price(P, r[Y|H]) * price(P, r[Y])**(a-1) *
                 price(P, r[H])**(b-1) * price(P**b, q[H]))
            assert price(P**a, q[Y]) == 1
            choices.append((C, Y, H))
    assert choices
    # Independent one-site check: solve just by picking a row whose
    # degree reaches P^a, repeating that letter at every earlier slot.
    good = [i for i in LABELS if rows[i] and q[rows[i]] >= P**a]
    assert sum(earlier[i] for i in good) >= P/2
    v = max(earlier[i] for i in good)
    assert min(choices)[0] <= price(P, v)**(a+b-1)
    return min(choices)


def ternary():
    cases = nonunit = 0
    maximum = 0
    for early, late in (((1, 1, 1), (1, 1, 1)),
                        ((5, 2, 1), (1, 4, 3)),
                        ((0, 3, 5), (1, 0, 7)),
                        ((41, 2, 1), (2, 31, 1))):
        for table in range(512):
            for a, b in ((2, 5), (4, 11)):
                best = rectangles(table, law(early), law(late), a, b)
                if best is None:
                    continue
                cases += 1
                nonunit += best[0] > 1
                maximum = max(maximum, best[0])
    print(cases, "positive ternary cases with an all-multiplicities rectangle")
    print(nonunit, "cost above one in that restricted search; maximum", maximum)


def singleton():
    C = 10
    count = 0
    for s in range(1, 41):
        t = 2**s
        P = 1-Q(1, t)
        q = 1-(1-P)/(4*C)
        u = (P-P*q)/(1-P*q)
        assert u+(1-u)*P*q == P
        d = 8*C*C*t+1
        # Inverse Bernoulli bound instead of constructing huge powers.
        assert C*(u/P+1/(1+d*(1-q))) < 1
        assert d*(1-P) > 8*C*C
        # Back on the bounded side force the high letter everywhere.
        # With t copies and b=1 the paid mass is q^(t+1).
        assert 1-(t+1)*(1-q) >= Q(1, 2)
        count += 1
    print(count, "exact OR degree checks on each side of the unit-width scale")


def different_prices():
    # One earlier bit and two later bits. Uniform marginals and OR.
    p = Q(3, 4)
    coupled = {(0, 1, 1): Q(4, 13), (1, 0, 0): Q(3, 13),
               (1, 0, 1): Q(3, 13), (1, 1, 0): Q(3, 13)}
    assert sum(coupled.values()) == 1
    assert all((x or y) and (x or z) for x, y, z in coupled)
    prices = []
    for scope in product((0, 1, None), repeat=3):
        pins = [(i, x) for i, x in enumerate(scope) if x is not None]
        mass = sum(v for z, v in coupled.items() if all(z[i] == x for i, x in pins))
        prices.append(mass*(2*p)**len(pins))
    # Any supported law is covered by x=1 and the word (0,1,1).
    assert max(prices) == 1/(Q(1, 2)/p + Q(1, 8)/p**3) == Q(27, 26)
    # A supported product forces x=1 or both later bits to be 1.
    assert min(2*p, (2*p)**2) == Q(3, 2)
    print(len(prices), "OR cylinders; correlated 27/26 vs independent 3/2")


if __name__ == "__main__":
    ternary()
    singleton()
    different_prices()
