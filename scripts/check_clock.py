"""Independent finite-field check for the two-phase lower construction.

Works directly on physical cyclic windows. Rows contain all independent
phase and mask variables, not the reduced equations from the proof.
"""
from itertools import permutations
from random import Random
from math import comb, exp, pi, sqrt, cos, sin


def check(order, length, omit=None):
    r = len(order)
    n = r * length
    rows = []
    for start in range(n):
        pos = {order[i % r]: i % n for i in range(start, start + r)}
        tr = ('B', pos[0], pos[1], pos[2])
        for h in (0, 1):
            row = {('P', h, v): 1 for v in pos.values()}
            p = 2 if h == 0 else 1
            row[('U', 0, p, pos[0], pos[p])] = 2
            if omit != '12':
                row[('U', 1, 2, pos[1], pos[2])] = 2
            for role in range(3, r):
                row[('A', h, role, pos[0], pos[role])] = 2
            row[tr] = 2 if h == 0 else 1
            rows.append(row)
    triggers = {x for row in rows for x in row if x[0] == 'B'}
    assert len(triggers) == 3 * length
    # Eliminate every uniform variable while carrying the Bernoulli RHS.
    pivots = {}
    constraints = []
    for row in rows:
        while True:
            col = min((x for x in row if x[0] != 'B'), default=None)
            if col is None:
                constraints.append(row)
                break
            c = row[col]
            if col not in pivots:
                pivots[col] = {x: (v*c) % 3 for x,v in row.items()}
                break
            for x,v in pivots[col].items():
                val = (row.get(x, 0) - c*v) % 3
                if val:
                    row[x] = val
                else:
                    row.pop(x, None)
    if omit:
        return len(constraints)
    assert len(pivots) == 2*n - 1, (order, length, len(pivots), constraints)
    assert len(constraints) == 1
    rhs = constraints[0]
    assert set(rhs) == triggers
    assert set(rhs.values()) in ({1}, {2})


def controls():
    checked = 0
    rng = Random(37821)
    for r in range(3, 7):
        for order in permutations(range(r)):
            for length in (2, 3, 5):
                check(order, length)
                checked += 1
    for r in (7, 9, 17, 26):
        for _ in range(10):
            check(rng.sample(range(r), r), rng.randrange(2, 10))
            checked += 1
    assert check((0, 1, 2), 2, '12') == 2
    assert 3 * sum(comb(6,k)*3**(6-k) for k in (0,3,6)) == 3810
    print(checked, 'full rank and trigger tests passed')
    print('q=1 relative factor, l=2 and theta=1/4: 3810/4096')
    for length in (2, 3, 10, 100, 1000):
        m = 3*length
        phi = 2*pi/(3*m)
        theta = 2*sin(phi)/(sqrt(3)*cos(phi)+3*sin(phi))
        u = 1 - theta + theta * complex(-0.5,sqrt(3)/2)
        f = 1+2*(u**m).real
        assert f <= 1-exp(-2*pi/sqrt(3))+1e-12
        print('length',length,'theta',theta,'f',f)


if __name__ == '__main__':
    controls()
