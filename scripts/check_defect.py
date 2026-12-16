"""Cubic defect counts by independent incidence-matrix elimination.
Run at repository root: python3 -B scripts/check_defect.py.
"""
from collections import Counter
from itertools import product
from math import prod

from check_odd import arithmetic
from check_six import direct
from check_trace import rank


def digits(x):
    return tuple(x//3**i % 3 for i in range(4))


def span(rows):
    cols = []
    for row in rows:
        if rank(cols + [row]) > len(cols):
            cols.append(row)
    for choice in product(range(3), repeat=len(cols)):
        yield tuple(sum(a*b for a, b in zip(choice, t)) % 3 for t in zip(*cols))


def mask(x):
    return sum(1 << i for i, v in enumerate(x) if not v)


def check():
    add, mul, power, roots = arithmetic(4)

    def neg(x):
        return mul(roots[40], x)

    # First enumerate six-subsets by matching triples in the original prefix.
    # Recover centers without using the affine parametrization.
    sets = direct(81, add, neg, power)
    index = {}
    for block, a in sets.items():
        s = 0
        for x in block:
            s = add(s, power(x, 8))
        v = power(neg(mul(s, power(a, 79))), 27)
        assert (a, v) not in index
        index[a, v] = block
    slopes = sorted(set(sets.values()))
    assert len(slopes) == 16 and len(index) == 16*81

    # Read the 31 reduced monomials of degree at most three. Each aggregate
    # as a function of the center is checked affine on the entire field.
    rows, constants, shifts, quadratic = [], [], [], []
    for e in product(range(3), repeat=4):
        if sum(e) > 3:
            continue
        f = [prod(t**i for i, t in zip(e, digits(x))) % 3 for x in range(81)]

        def H(a, v):
            return sum(f[x] for x in index[a, v]) % 3

        c, b = [], []
        for a in slopes:
            h = H(a, 0)
            line = tuple((H(a, 3**i)-h) % 3 for i in range(4))
            assert all(H(a, v) == (h+sum(x*y for x, y in zip(digits(v), line))) % 3
                       for v in range(81))
            c.append(h)
            b.extend(line)
        if sum(e) <= 2:
            assert not any(b)
            quadratic.append(c)
        rows.append(c+b)
        constants.append(c)
        shifts.append(b)

    # Equality of ranks proves the two projections can be varied independently.
    assert len(rows) == 31 and rank(quadratic) == 2
    assert (rank(rows), rank(constants), rank(shifts)) == (14, 6, 8)
    quads = Counter(81*mask(x).bit_count() for x in span(quadratic))
    assert quads == {324: 8, 1296: 1}
    print('distinct quadratic aggregate vectors by misses:', dict(quads))

    # Record constant-zero slopes in one mask, slopes with zero linear
    # part in another. Each other slope has exactly 27 zero centers.
    zero = Counter(mask(x) for x in span(constants))
    assert all(m.bit_count() % 3 == 1 for m in zero)
    fixed = Counter(mask([int(any(b[i:i+4])) for i in range(0, 64, 4)])
                    for b in span(shifts))
    counts = Counter()
    for m, c in zero.items():
        for n, d in fixed.items():
            missed = 81*(m & n).bit_count() + 27*(16-n.bit_count())
            assert missed >= 324 or (missed == 81 and n == 65535)
            counts[missed] += c*d
    assert sum(counts.values()) == 3**14
    assert min(counts) == 81 and counts[81] == 32 and sorted(counts)[1] == 324
    print('distinct cubic aggregate vectors by misses:', dict(sorted(counts.items())))
    print('scalar functions per aggregate vector:', 3**(31-14))


if __name__ == '__main__':
    check()
