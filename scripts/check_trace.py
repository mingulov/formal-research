"""Check the orbit lower bound and the sharp Frobenius family.
All arithmetic is in small prime-field coordinate models.
Run from the repository root: python3 -B scripts/check_trace.py.
"""
from itertools import combinations_with_replacement

from check_odd import arithmetic


def rank(rows):
    pivots = {}
    for row in rows:
        row = [x % 3 for x in row]
        while True:
            j = next((j for j, x in enumerate(row) if x), None)
            if j is None:
                break
            if j not in pivots:
                pivots[j] = [x*row[j] % 3 for x in row]
                break
            row = [(x-row[j]*y) % 3 for x, y in zip(row, pivots[j])]
    return len(pivots)


def signatures(xs, k, d):
    # All monomials through degree d, including the constant.
    for i in range(d+1):
        for c in combinations_with_replacement(range(k), i):
            total = 0
            for x in xs:
                value = 1
                for j in c:
                    value *= x[j]
                total += value
            yield total % 3


def check_block(ell, mod):
    # Conjugacy model over F3[T]/(T^k-mod(T)), with T of prime order b.
    # T^b=1 and ord_b(3)=k force the monic degree-k modulus to be irreducible:
    # T != 1 in the quotient, and every nontrivial b-th root has degree k.
    k, b = len(mod), 3*ell-1
    one = (1,)+(0,)*(k-1)
    zero = (0,)*k

    def step(x):
        return tuple((u+v*x[-1]) % 3 for u, v in zip((0,)+x[:-1], mod))

    roots = [one]
    for _ in range(b-1):
        roots.append(step(roots[-1]))
    assert step(roots[-1]) == one and len(set(roots)) == b
    assert b in (11, 23) and pow(3, k, b) == 1
    assert all(pow(3, i, b) != 1 for i in range(1, k))
    assert all(pow(3, i, b) != b-1 for i in range(k))
    q = list(signatures([zero]+roots, k, 2))
    assert not any(q)
    c = list(signatures([zero]+roots, k, 3))
    assert any(c)

    # For every scale, each linear or quadratic symbol is determined
    # by its values at basis vectors and sums of two basis vectors.
    basis = [one[i:]+one[:i] for i in range(k)]
    scales = basis + [tuple((a+b) % 3 for a, b in zip(x, y))
                      for i, x in enumerate(basis) for y in basis[:i]]
    for z in scales:
        xs = [zero]
        for _ in range(b):
            xs.append(z)
            z = step(z)
        assert not any(signatures(xs, k, 2))
    print('ell, dimension, spanning scales, zero monomial readings, '
          'nonzero cubic readings on basic orbit:', ell, k, len(scales), len(q),
          sum(x != 0 for x in c))


def check_sharp(j):
    k, q = 2*j, 3**(2*j)
    b, ell = (3**j+1)//2, (3**(j-1)+1)//2
    assert 3*ell-1 == b and (q-1) % b == 0
    add, mul, power, roots = arithmetic(k)
    orbit = [x for x in roots if power(x, b) == 1]
    assert len(orbit) == b

    def digits(x):
        return tuple(x//3**i % 3 for i in range(k))

    def total(xs, m):
        ans = 0
        for x in xs:
            ans = add(ans, power(x, m))
        return ans

    # All scales; keep one row per coset for the rank test.
    rows = {}
    norms = set()
    for z in roots:
        xs = [0]+[mul(z, x) for x in orbit]
        assert len(set(xs)) == 3*ell
        assert not any(total(xs, m) for m in range(b))
        last = total(xs, 2*b)
        assert last and power(last, 3**j) == last
        norms.add(last)
        key = tuple(sorted(xs))
        if key not in rows:
            rows[key] = list(signatures([digits(x) for x in xs], k, 3 if b % 2 == 0 else 2))
    assert len(norms) == 3**j-1 and rank(rows.values()) == j
    print('ell, dimension, scales, distinct sets, degree, ternary rank:',
          ell, k, q-1, len(rows), 3 if b % 2 == 0 else 2, j)


def periods():
    checks = old_misses = 0
    for j in range(2, 34):
        b = (3**j+1)//2
        for m in range(1, 25):
            s = j*m
            assert pow(3, 2*s, b) == 1
            assert (pow(3, s, b) == b-1) == (m % 2 == 1)
            checks += 1
            old_misses += (m % 2 == 0 and b % 2 == 0)
    print('family cases, odd-length cases missed by old exact divisibility test:',
          checks, old_misses)


if __name__ == '__main__':
    check_block(4, (1,1,-1,1,0))
    check_block(8, (1,1,1,-1,-1,0,1,0,1,0,0))
    check_sharp(2)
    check_sharp(3)
    periods()
