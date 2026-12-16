"""Exhaustive linear-span checks and a failure outside the norm classification.
Run at repository root: python3 -B scripts/check_norm.py.
"""
from itertools import combinations, combinations_with_replacement, product
from math import prod

from check_odd import arithmetic
from check_trace import rank


def check(s):
    q, k = 3**s, 2*s
    ell = (3**(s-1)+1)//2
    b = 3*ell-1
    assert 2*b == q+1
    _, _, power, roots = arithmetic(k)

    def digits(x):
        return [x//(3**i) % 3 for i in range(k)]

    def rows(x):
        r = digits(x)
        low = [1]+[a for j in range(1, b) if j % 3 for a in digits(power(x, j))]
        norm = digits(power(x, q+1))
        quad = [1]+r+[a*c % 3 for a, c in combinations_with_replacement(r, 2)]
        return low, norm, quad

    P, N, Q = zip(*(rows(x) for x in range(q*q)))

    def cols(rows):
        return list(zip(*rows))

    p, n, f = map(cols, (P, N, Q))
    ranks = [rank(m) for m in (p, f, p+n, p+f, p+n+f)]
    assert ranks[1] == 1+k+k*(k+1)//2
    assert ranks[2:] == [ranks[0]+s]*3
    print('s, length, field size; span ranks (prefix+1, quadratics, '
          'prefix+1 with norms, quadratics, both):', s, ell, q*q, ranks)

    # Distinct b-th root lists and all scales. Each nonzero fixed-field
    # value occurs exactly q+1 times as an aggregate.
    orbit = [x for x in roots if power(x, b) == 1]
    assert len(orbit) == b
    step = (q*q-1)//b
    norm_hist = {}
    rows_by_norm = {}
    for i in range(q*q-1):
        xs = [0]+[roots[(i+j*step) % (q*q-1)] for j in range(b)]
        assert len(set(xs)) == 3*ell
        assert not any(sum(v[x] for x in xs) % 3 for v in p)
        a = tuple(sum(v[x] for x in xs) % 3 for v in n)
        y = tuple(sum(v[x] for x in xs) % 3 for v in f)
        assert any(a) and any(y)
        assert y == rows_by_norm.setdefault(a, y)
        norm_hist[a] = norm_hist.get(a, 0)+1
    assert len(norm_hist) == q-1 and set(norm_hist.values()) == {q+1}
    assert rank(rows_by_norm.values()) == s
    print('nonzero aggregate classes, multiplicity per class:',
          len(norm_hist), q+1)


def count_maps(s):
    for t in (s-1, s):
        count = 0
        for values in product(range(3), repeat=s*t):
            matrix = [values[i*s:(i+1)*s] for i in range(t)]
            count += rank(matrix) == s
        assert count == prod(3**t-3**i for i in range(s))
        print('width, input dimension, injective maps, total:', t, s, count, 3**(s*t))


def small_failure():
    # At s=1, ell=1 the prefix is X. Over F3^2, two different anisotropic
    # forms are both safe on triples but not equivalent on six-tuples.
    S = list(product(range(3), repeat=2))

    def returns(xs, c):
        return (not any(sum(v) % 3 for v in zip(*xs)) and
                sum(x*x+c*x*y+(1+c)*y*y for x, y in xs) % 3 == 0)

    tests = list(combinations(S, 3))
    assert all(not returns(X, c) for X in tests for c in (0, 1))
    bad = [X for X in combinations_with_replacement(S, 6)
           if returns(X, 0) != returns(X, 1)]
    assert bad
    print('s=1 distinct triples, six-multiset disagreements, first:',
          len(tests), len(bad), bad[0])


if __name__ == '__main__':
    for j in (2, 3):
        check(j)
        count_maps(j)
    small_failure()
