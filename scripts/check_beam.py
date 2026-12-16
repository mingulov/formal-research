"""Direct finite checks of the affine six-return packet theorem.

Run: python3 -B scripts/check_beam.py. No imported proof certificates.
Normalize every ordered seed in the three smallest admissible fields.
For each orbit test all coefficients of every dual slot identity, using
the actual field arithmetic (not the power-sum support or carry tests).
For q=81 and 729 also evaluate one arbitrary ternary coloring over every
scale and translation, and check its entire dual syndrome directly.
"""
from collections import Counter
from itertools import combinations, permutations
from math import comb

from check_odd import arithmetic


def start(a):
    if a == 0:
        return -9
    if a == 1:
        return 0
    if a == 2:
        return -1
    return 3 if a in (8, 13, 14, 19, 20, 24, 25, 26) else 1


TESTS = [(a, b) for a in range(29)
         for b in range(start(a), start(a)+29//(a+1))]


def check(k):
    q = 3**k
    add, mul, power, roots = arithmetic(k)
    neg = lambda x: mul(2, x)
    sub = lambda x, y: add(x, neg(y))

    def total(xs):
        s = 0
        for x in xs:
            s = add(s, x)
        return s

    def norm(S, x, y):
        z = power(sub(y, x), -1)
        return tuple(sorted(mul(z, sub(v, x)) for v in S))

    # A normalized seed is an unordered six-set through zero and one.
    # Each occurs 4! times after fixing its first two slots.
    normalized = Counter()
    for t in range(q):
        a, b = power(t, 4), power(t, 3)
        if power(t, 9) == t:
            continue
        c = add(t, b)
        for i in (roots[(q-1)//4], roots[3*(q-1)//4]):
            u = mul(i, sub(t, b))
            S = (1, a, add(add(1, a), c), sub(add(1, a), c), u, neg(u))
            assert len(set(S)) == 6
            normalized[norm(S, 1, a)] += 1
    assert set(normalized.values()) == {24} and len(normalized)*12 == q-9
    seen = set()
    orbits = Counter()
    misses = []
    for T in normalized:
        if T in seen:
            continue
        H = Counter(norm(T, x, y) for x, y in permutations(T, 2))
        assert set(H) <= set(normalized) and set(H).isdisjoint(seen)
        stabilizer = H[T]
        assert set(H.values()) == {stabilizer} and stabilizer in (1, 5)
        seen.update(H)
        orbits[stabilizer] += 1
        # Translate by the cube root of the third elementary symmetric sum.
        w = power(total(mul(x, mul(y, z)) for x, y, z in combinations(T, 3)), q//3)
        S = [add(t, w) for t in T]
        assert not any(total(power(s, j) for s in S) for j in range(5))
        B = total(power(s, 5) for s in S)
        assert B and len({add(power(s, 6), mul(B, s)) for s in S}) == 1
        # The pair (0,1) gives one parameter for each ordered slot.
        marks = [(sub(t, s), neg(s)) for s, t in permutations(S, 2)]
        assert len(set(marks)) == len(marks) == 30
        for a, b in TESTS:
            for i in range(a+1):
                if comb(a, i) % 3:
                    val = total(mul(power(d, b+i), power(v, a-i)) for d, v in marks)
                    assert not val, (q, S, a, b, i, val)

        if q > 729:
            continue
        # Check all actual affine copies. No polynomial degree assumption.
        # Addition table used only at these two small orders.
        if not misses:
            A = [[add(x, y) for y in range(q)] for x in range(q)]
            V = [[power(v, a) for v in range(q)] for a in range(29)]
            f = [((x*x+5*x+11) % 101) % 3 for x in range(q)]
        D = [[0]*q for _ in range(29)]
        count = 0
        for u in roots:
            inv = power(u, -1)
            colors = [f[mul(inv, v)] for v in range(q)]
            missed = [v for v in range(q) if sum(colors[A[v][s]] for s in S) % 3 == 0]
            count += len(missed)
            for a in range(29):
                r = 0
                for v in missed:
                    r = A[r][V[a][v]]
                D[a][u] = r
        assert count >= 30 and count % stabilizer == 0
        for a, b in TESTS:
            assert not total(mul(D[a][u], power(u, b)) for u in roots)
        misses.append(count)
    assert seen == set(normalized)
    print('q, ordered seeds, affine classes by stabilizer, misses:',
          q, sum(normalized.values()), dict(sorted(orbits.items())), misses)
    return orbits


if __name__ == '__main__':
    for a in range(29):
        assert (a+1)*(1+29//(a+1)) >= 30
    print('dual tests, polynomial coefficients:', len(TESTS), sum(a+1 for a, _ in TESTS))
    assert check(4) == {5: 1}
    assert check(6) == {1: 2}
    assert check(8) == {5: 1, 1: 18}
