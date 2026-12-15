#!/usr/bin/env python3
"""Independent exact checks of the scale classification; no numerical solver."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import prod


def band(v):
    return max((sum(a <= b < 2*a for b in v) for a in v), default=0)


def envelope(x):
    if 4*x <= 1:
        return 1 + 2*x
    if 2*x <= 1:
        return Q(4, 3)*(1 + 2*x*x)
    return 4*x


def tank(p, s):
    return 4 if s == 1 else envelope(p**s)


def controls():
    # Independent enumeration of all ordered incidence patterns through 3 by 3.
    graphs = parallel = 0
    for n in range(1, 4):
        for m in range(1, 4):
            for rows in product(range(2**n), repeat=m):
                graphs += 1
                components = {a for a in rows if a}
                if any(a != b and a & b for a in rows for b in rows):
                    continue
                parallel += 1
                deg = [sum((a >> i) & 1 for a in rows) for i in range(n)]
                charged = [a for a in components if rows.count(a) >= 2]
                exceptional = [a for a in rows if any(
                    (a >> i) & 1 and deg[i] >= 2 for i in range(n))]
                assert len(exceptional) == sum(rows.count(a) for a in charged)
                assert max(deg) == max((rows.count(a) for a in components), default=0)
                assert all(bool(a & b) == (a == b) for a in charged for b in components)
    colours = 0
    for size in range(7):
        for widths in combinations_with_replacement(range(1, 11), size):
            # Place widths in increasing order in the first available class.
            chains = []
            for w in widths:
                for chain in chains:
                    if 2*chain[-1] <= w:
                        chain.append(w)
                        break
                else:
                    chains.append([w])
            assert len(chains) == band(widths)
            colours += 1
    assert band([1, 2, 4, 8]) == 1 and band([2, 3, 4, 5]) == 3
    assert band([2, 2, 4]) == 2
    prices = 0
    for s in range(1, 35):
        for num in range(1, 64):
            p = Q(num, 64)
            x = p**s
            # Three distinct certified sampler bounds: clip, dense, thin.
            bounds = [Q(4, 3), 1/x]
            if s >= 2:
                shape = Q(s-2, s-1)**(s-2)
                bounds.append(1/(1-shape*x))
            assert min(bounds)*tank(p, 2*s) <= tank(p, s) <= 4
            prices += 1
    # Directly evaluate all four OR cylinders of a nonparallel four-row
    # example. Two packets share one earlier site and neither is a component.
    rows = [0b0001011, 0b0010011, 0b0100110, 0b1000110]
    L = [0b0000011, 0b0000110]
    H = [0b0011, 0b1100]
    assert len(set(rows)) == 4 and L[0] & L[1]
    covers = [(L[0] | L[1], 0), (L[0], H[1]), (L[1], H[0]), (0, H[0] | H[1])]
    good = 0
    for a in range(128):
        for b in range(16):
            if all((b >> j) & 1 or a & x == x for j, x in enumerate(rows)):
                assert any(a & u == u and b & v == v for u, v in covers)
                good += 1
    W, D = 2, 2
    p = 1-Q(1, 8*W)
    y = Q(1, 64*D)
    x = (p-y)/(1-y)
    fee = sum((x/p)**u.bit_count()*prod(y/p**t.bit_count() for j, t in enumerate(rows)
              if (v >> j) & 1) for u, v in covers)
    assert fee <= (1-2*y*y)**2 < 1
    # Check the collapse of one packet using the binary law, with actual
    # width w anywhere in the closed band; no logarithmic approximation.
    packets = 0
    for W in range(1, 21):
        for D in range(1, 9):
            p = 1-Q(1, 8*W)
            y = Q(1, 64*D)
            x = (p-y)/(1-y)
            assert x+(1-x)*y == p
            assert (x/p)**W <= (1-4*y*y)**D
            for w in range(W, 2*W+1):
                assert (y/p**w)**2 <= 2*y*y
                packets += 1
    print(f"{graphs} graphs ({parallel} parallel); {colours} width multisets; "
          f"{prices} pair bounds; {packets} packet bounds; "
          f"{good} satisfying assignments in the overlapping test")


if __name__ == "__main__":
    controls()
