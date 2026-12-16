"""Finite checks for the half-coordinate projection on odd cycle lengths."""
from collections import Counter
from itertools import combinations_with_replacement
from math import factorial, prod


def arithmetic(k):
    """Construct the field by searching for a primitive polynomial."""
    q = 3**k
    place = [3**i for i in range(k)]
    digits = [tuple((x//i)%3 for i in place) for x in range(q)]
    def add(x, y):
        return sum(p*((u+v)%3) for p, u, v in zip(place, digits[x], digits[y]))

    for rem in range(1, q):
        if rem % 3 == 0:
            continue
        x, roots, log = 1, [], {}
        while x and x not in log:
            roots.append(x)
            log[x] = len(roots)-1
            top = digits[x][-1]
            x = (3*x) % q
            for _ in range(top):
                x = add(x, rem)
        if x == 1 and len(roots) == q-1:
            break
    else:
        raise ArithmeticError(k)
    def mul(x, y):
        return roots[(log[x]+log[y])%(q-1)] if x and y else 0

    def power(x, j):
        return roots[(log[x]*j)%(q-1)] if x else int(j == 0)

    return add, mul, power, roots


def test(k, lengths):
    q, small = 3**k, 3**(k//2)
    add, mul, power, roots = arithmetic(k)
    base = {x for x in range(q) if power(x, small) == x}
    kernel = {mul(roots[1], x) for x in base}
    squares = {mul(x, x) for x in range(q)}
    assert len(base) == len(kernel) == small and base <= squares
    assert kernel & squares == {0}
    assert all(add(x, y) in kernel for x in kernel for y in kernel)

    def moment(xs, j):
        y = 0
        for x in xs:
            y = add(y, power(x, j))
        return y

    for ell in lengths:
        # Old test fails; so does keeping the last power modulo the untwisted subfield.
        n = 3*ell
        xs = [0] + [x for x in roots if power(x, n-1) == 1]
        assert len(xs) == n and all(moment(xs, j) == 0 for j in range(n-1))
        slope = moment(xs, n-1)
        assert slope in base and slope not in kernel
        print("old and untwisted failures:", q, ell, slope)

    if k == 2:
        # Every possible list up to permutation, weighted by the number of permutations.
        count = unr = good = bad = 0
        for xs in combinations_with_replacement(range(q), 9):
            count += 1
            if any(moment(xs, j) for j in (1, 2, 4, 5, 7)):
                continue
            mult = Counter(xs)
            weight = factorial(9)//prod(factorial(v) for v in mult.values())
            unr += weight
            if moment(xs, 8) in kernel:
                assert all(v%3 == 0 for v in mult.values())
                good += weight
            else:
                bad += weight
        assert unr == good+bad and bad == factorial(9)
        print(count, "multisets;", good, "returning lists;", bad, "rejected permutations")

    if k == 4:
        # Enumerate every 9-set through 0 satisfying the old moments:
        # T^9+aT^6+bT^3+cT splits into distinct roots. For each (a,b)
        # compute all c giving eight nonzero roots.
        count, slopes = 0, set()
        neg = roots[(q-1)//2]
        powers = [(power(x, 8), power(x, 5), power(x, 2)) for x in roots]
        for a in range(q):
            for b in range(q):
                cs = Counter(mul(neg, add(u, add(mul(a, v), mul(b, w))))
                             for u, v, w in powers)
                for c, n in cs.items():
                    if n == 8:
                        assert c and c in squares and c not in kernel
                        count += 1
                        slopes.add(c)
        assert slopes == squares-{0}
        print(count, "distinct nine-sets through zero;", len(slopes), "nonzero square slopes")


if __name__ == "__main__":
    test(2, (3,))
    test(4, (7,))
    test(6, (5, 9))
