"""Direct tests of the order-729 six-return theorem.
Run from the repository root: python3 -B scripts/check_peak.py.
No external packages. No precomputed field tables or proof certificates.
"""
from collections import Counter
from itertools import combinations, product

from check_odd import arithmetic
from check_trace import rank, signatures


def check():
    add, mul, power, roots = arithmetic(6)
    q = 729
    neg = lambda x: mul(2, x)
    sub = lambda x, y: add(x, neg(y))

    def total(xs):
        y = 0
        for x in xs:
            y = add(y, x)
        return y

    def moment(xs, j):
        return total(power(x, j) for x in xs)

    def digs(x):
        return tuple(x//3**j % 3 for j in range(6))

    def basis(u, v, a):
        return total([u, mul(v, t), mul(a, power(t, 2))])

    H = [x for x in range(q) if power(x, 27) == x]
    T = [total(power(x, 3**j) for j in range(6)) for x in range(q)]
    I = [i for i in roots if power(i, 2) == 2]
    assert len(H) == 27 and set(T) == {0, 1, 2} and len(I) == 2
    i = I[0]
    t = next(x for x in H if power(x, 3) == add(x, 1))
    factor = total([t, power(t, 2), mul(i, t)])
    Q = [T[sub(power(x, 10), power(x, 28))] for x in range(q)]
    coords = set()
    for u, v, a, b, r, d in product(range(3), repeat=6):
        x = add(basis(u, v, a), mul(i, basis(b, r, d)))
        assert x not in coords
        coords.add(x)
        C = a+r+d
        X = u+v+a-r+C
        Y = u+a+b+r-d-C
        assert Q[x] == (a*a+r*r-b*d) % 3
        assert Q[mul(x, factor)] == (X*X+Y*Y+C*(C+b)) % 3
    assert len(coords) == q
    assert Q.count(0) == 189
    assert sum(Q[x] == Q[mul(x, factor)] == 0 for x in range(q)) == 33

    # All 1,440 seeds. Check moments and the change of scale directly.
    signs = Counter()
    all_seeds = []
    for i, v in product(I, range(q)):
        u = sub(power(v, 9), v)
        if not u:
            continue
        a, b = power(v, 4), power(v, 3)
        c = add(v, b)
        w = mul(i, sub(v, b))
        seed = (1, a, add(add(1, a), c), sub(add(1, a), c), w, neg(w))
        assert len(set(seed)) == 6 and not any(moment(seed, j) for j in range(5))
        e = power(u, 364)
        z = power(u, 146)
        if e == 2:
            z = mul(z, i)
        assert e in (1, 2) and z
        assert moment(seed, 10) == neg(mul(e, power(z, 10)))
        assert moment(seed, 28) == mul(e, power(z, 28))
        assert moment(seed, 82) == neg(mul(e, power(z, 82)))
        signs[e] += 1
        all_seeds.append(seed)
    assert signs == {1: 720, 2: 720}

    # Independent of the chosen power basis for the proof: use all quadratic
    # monomials in the native primitive-polynomial coordinates.
    mat = []
    for seed in (all_seeds[0], all_seeds[-1]):
        for z in range(q):
            xs = [mul(z, x) for x in seed]
            mat.append(tuple(signatures([digs(x) for x in xs], 6, 2)))
        assert rank(mat) == 9
    print('seeds, signs, monomial rank:', len(all_seeds), dict(signs), rank(mat))

    # Directly evaluate every scalar form and classify the optimum.
    X = [[T[mul(a, power(z, 10))] for z in range(q)] for a in range(q)]
    Y = {b: [T[mul(b, power(z, 28))] for z in range(q)] for b in H}
    counts, masks, profiles = Counter(), set(), set()
    optimum = set()
    for a, b in product(range(q), H):
        values = bytes((u+v) % 3 for u, v in zip(X[a], Y[b]))
        n = values.count(0)
        counts[n] += 1
        profiles.add(values)
        assert (n == 189) == (b != 0 and power(a, 28) == power(b, 10))
        if n == 189:
            optimum.add((a, b))
            masks.add(sum((1 << j) for j, y in enumerate(values) if not y))
    assert len(profiles) == 19683
    assert counts == {189: 728, 225: 4758, 243: 6552, 261: 7644, 729: 1}
    assert optimum == {(mul(e, power(c, 10)), neg(mul(e, power(c, 28))))
                       for e in (1, 2) for c in roots}
    print('scalar zero counts:', dict(sorted(counts.items())))

    # Recheck every pair of distinct projective optimal scalar directions.
    # The theorem uses the cap argument, not this enumeration.
    assert len(masks) == 364
    pairs = Counter((x & y).bit_count() for x, y in combinations(masks, 2))
    assert min(pairs) == 33 and pairs[33] == 1092
    print('joint zero counts for 66,066 pairs:', dict(sorted(pairs.items())))

    # Return to actual side functions on the original input symbols; use
    # translated seeds and all scales instead of the transformed forms.
    f = [T[neg(add(power(x, 10), power(x, 28)))] for x in range(q)]
    g = [f[mul(x, factor)] for x in range(q)]
    for seed in all_seeds[::97]:
        one = two = 0
        for z in roots:
            xs = [add(t, mul(z, y)) for y in seed]
            one_zero = sum(f[x] for x in xs) % 3 == 0
            two_zero = sum(g[x] for x in xs) % 3 == 0
            one += one_zero
            two += one_zero and two_zero
            assert moment(xs, 28)
        assert (one, two) == (188, 32)
    print('translated seed checks, minimum nonzero-scale misses:',
          len(all_seeds[::97]), [728, 188, 32, 0])


if __name__ == '__main__':
    check()
