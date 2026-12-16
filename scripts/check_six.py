"""Independent checks of the six-return parametrization and slope sets.
Run at the repository root: python3 -B scripts/check_six.py.
"""
from collections import Counter, defaultdict
from itertools import combinations
from math import factorial, gcd

from check_odd import arithmetic


def direct(q, add, neg, power):
    # Exhaust all six-subsets, not only affine images of a proposed seed.
    code = [tuple(power(x, j) for j in (1, 2, 4)) for x in range(q)]
    triples = defaultdict(list)
    slopes = {}
    for a, b, c in combinations(range(q), 3):
        v = tuple(add(add(x, y), z) for x, y, z in zip(code[a], code[b], code[c]))
        for left in triples[tuple(neg(x) for x in v)]:
            if left[-1] < a:
                s = left+(a, b, c)
                u = 0
                for x in s:
                    u = add(u, power(x, 5))
                assert u and s not in slopes
                slopes[s] = u
        triples[v].append((a, b, c))
    return slopes


def check(k):
    q = 3**k
    add, mul, power, roots = arithmetic(k)
    log = {x: i for i, x in enumerate(roots)}

    def neg(x):
        return mul(roots[(q-1)//2], x)

    def sub(x, y):
        return add(x, neg(y))

    def moment(xs, j):
        value = 0
        for x in xs:
            value = add(value, power(x, j))
        return value

    if k <= 4:
        seen = direct(q, add, neg, power)
        predicted = 2*q*(q-1)*(q-9) if k % 2 == 0 else 0
        assert len(seen)*factorial(6) == predicted
        print('q, distinct unordered sets, ordered returns:',
              q, len(seen), predicted)
    if k % 2:
        return

    units = [x for x in roots if power(x, 2) == neg(1)]
    assert len(units) == 2
    d = gcd(5, q-1)
    classes = Counter()
    centered = set()
    for t in range(q):
        a, b = power(t, 4), power(t, 3)
        c = add(t, b)
        for i in units:
            u = mul(i, sub(t, b))
            xs = (1, a, add(add(1, a), c), sub(add(1, a), c), u, neg(u))
            assert all(moment(xs, j) == 0 for j in range(5))
            slope = moment(xs, 5)
            assert slope == neg(power(sub(power(t, 9), t), 2))
            assert (len(set(xs)) == 6) == bool(slope)
            if not slope:
                continue
            classes[log[slope] % d] += 1
            if k <= 4:
                # Enumerate every ordered return with first coordinate zero.
                ys = [sub(x, 1) for x in xs]
                for z in roots:
                    point = tuple(mul(z, y) for y in ys)
                    assert point not in centered
                    centered.add(point)
                    assert seen[tuple(sorted(point))] == mul(power(z, 5), slope)
    if k <= 4:
        assert q*len(centered) == predicted
        assert {s for s in seen if 0 in s} == {tuple(sorted(x)) for x in centered}
    assert sum(classes.values()) == 2*(q-9)
    images = {x for x in roots if log[x] % d in classes}
    if k == 2:
        assert not images
    elif k == 4:
        assert images == {x for x in roots if power(x, 16) == 1} == set(seen.values())
    else:
        assert images == set(roots)
    print('q, slope image size, seed counts by power class:',
          q, len(images), [classes[j] for j in range(d)])


if __name__ == '__main__':
    for k in (1, 2, 3, 4, 6, 8):
        check(k)
