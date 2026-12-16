"""Direct field and monomial tests of the quadratic scale bounds.
Run from the repository root: python3 -B scripts/check_strip.py.
"""
from collections import Counter
from itertools import product

from check_odd import arithmetic
from check_trace import rank, signatures


def digits(x, k):
    return tuple(x//3**i % 3 for i in range(k))


def independent(rows):
    basis = []
    for row in rows:
        if rank(basis+[row]) > len(basis):
            basis.append(row)
    return basis


def profiles(k, seed, add, mul, power):
    q = 3**k
    assert len(seed) == len(set(seed)) and len(seed) % 3 == 0
    for j in range(len(seed)-1):
        y = 0
        for x in seed:
            y = add(y, power(x, j))
        assert y == 0
    rows = [tuple(signatures([digits(mul(z, x), k) for x in seed], k, 2))
            for z in range(q)]
    # Only coordinates of the *actual aggregate*, not proposed norm values.
    return independent(list(zip(*rows)))


def count_checks(k, s, t, histogram):
    q, r, m = 3**k, 3**s, 3**t
    assert sum(histogram.values()) == q
    d = rank(histogram)
    if t <= s:
        assert len(histogram) == 3**d
    assert all((r+1)*q <= m*(r*n+q) for n in histogram.values())
    if t == d:
        energy = sum(n*n for n in histogram.values())
        assert m*r*r*energy <= (r*r+m-1)*q*q
        assert m*r*r <= len(histogram)*(r*r+m-1)
        if t == s+1:
            assert m-len(histogram) <= 8


def norm_checks(s):
    r, k = 3**s, 2*s
    add, mul, power, roots = arithmetic(k)
    seed = [0]+[x for x in roots if power(x, (r+1)//2) == 1]
    assert 2*(len(seed)-1) == r+1
    vectors = profiles(k, seed, add, mul, power)
    raw = Counter(zip(*vectors))
    assert len(vectors) == s and len(raw) == r
    labels = list(product(range(3), repeat=s))
    values = {row: tuple(sum(a*b for a, b in zip(row, y)) % 3 for y in raw)
              for row in labels}
    for t in range(s+1):
        checked = onto = 0
        for matrix in product(labels, repeat=t):
            vals = zip(*(values[row] for row in matrix)) if t else [()]*r
            hist = Counter()
            for z, n in zip(vals, raw.values()):
                hist[z] += n
            count_checks(k, s, t, hist)
            d = rank(matrix)
            full = d == t
            for b, n in hist.items():
                assert n+r*(not any(b)) == (r+1)*3**(s-d)
            misses = hist[(0,)*t]-1
            assert (misses == (r+1)*(3**(s-t)-1)) == full
            onto += full
            checked += 1
        print('s, width, projected profiles, optimizers:', s, t, checked, onto)


def extension_checks():
    k, q = 8, 3**8
    add, mul, power, roots = arithmetic(k)
    neg = lambda x: mul(x, 2)
    # Subfield of order 81, with complementary space ker(P).
    P = [neg(add(z, power(z, 81))) for z in range(q)]
    W = [add(z, neg(P[z])) for z in range(q)]
    assert len(set(P)) == len(set(W)) == 81
    assert all(P[P[z]] == P[z] and not P[W[z]] for z in range(q))
    seed = [0]+[x for x in roots if power(x, 5) == 1]
    assert len(seed) == 6 and all(P[x] == x for x in seed)
    eta = 0
    for x in seed:
        eta = add(eta, power(x, 10))
    w = next(x for x in W if x)
    j = next(i for i, a in enumerate(digits(mul(w, eta), k)) if a)
    norms = [digits(power(v, 10), k) for v in P]
    tail = independent(list(zip(*norms)))
    assert len(tail) == 2
    f = [(digits(mul(power(P[z], 9), W[z]), k)[j], tail[0][z], tail[1][z])
         for z in range(q)]
    hist = Counter(tuple(sum(a) % 3 for a in zip(*(f[mul(z, x)] for x in seed)))
                   for z in range(q))
    count_checks(k, 2, 3, hist)
    holes = set(product(range(3), repeat=3))-set(hist)
    assert holes == {(1, 0, 0), (2, 0, 0)}
    assert hist[(0, 0, 0)] == 81 and sorted(hist.values())[1:] == [270]*24
    print('order, width, distinct outputs, holes:', q, 3, len(hist), sorted(holes))


def non_norm_checks():
    k, q = 6, 3**6
    add, mul, power, roots = arithmetic(k)
    sub = lambda x, y: add(x, mul(2, y))
    i = next(x for x in roots if power(x, 2) == 2)
    t = next(x for x in roots if power(x, 9) != x)
    a, b = power(t, 4), power(t, 3)
    c, u = add(t, b), mul(i, sub(t, b))
    seed = [1, a, add(add(1, a), c), sub(add(1, a), c), u, mul(2, u)]
    vectors = profiles(k, seed, add, mul, power)
    # All scalar monomial combinations for one seed in a field with no fifth roots.
    rows = [bytes(q)]
    for v in vectors:
        new = [bytes((x+r*y) % 3 for x, y in zip(z, v)) for z in rows for r in (1, 2)]
        rows.extend(new)
    hist = Counter(v.count(0) for v in rows)
    assert 7*q <= 27*min(hist)
    for v in rows:
        count_checks(k, 2, 1, Counter((a,) for a in v))
    print('order, rank, scalar profiles by zero-fiber size:', q, len(vectors),
          dict(sorted(hist.items())))


if __name__ == '__main__':
    norm_checks(2)
    norm_checks(3)
    non_norm_checks()
    extension_checks()
