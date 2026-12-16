"""Certify the scalar obstruction by coefficient pivots, without enumerating
3**81 functions.  Run: python3 -B scripts/check_pivot.py.
"""
from math import comb
from check_odd import arithmetic

# For S={0} union the fifth roots in F81, sum_{s in S} (v+s)^m = -P_m(v).
# P_m(v) has exactly the binomials with second exponent positive multiple
# of 5.  Positive powers of v reduce to 1..80, never to the constant term.
def red(n):
    return 1 + (n-1) % 80 if n else 0

def poly(m):
    return {m-a: comb(m, a) % 3 for a in range(5, m+1, 5)}

def coefficient(m, n, h):
    return sum(a*b for i, a in poly(m).items() for j, b in poly(n).items()
               if red(i+j) == h) % 3

def orbit(m):
    return {red(m * 3**j) for j in range(4)}

# If the scalar reading f is safe, all translated scaled S (z!=0)
# give H(v,z)^2=1. Here H(v,z)=-sum_m c_m z^m P_m(v) and f takes values
# in F3, so the nonzero support of its coefficients is closed under
# multiplying exponents by 3 modulo 80.
pivots = [(80,80,70), (78,26,49), (75,75,75), (79,79,48),
          (69,69,78), (76,68,14), (67,67,74), (70,70,25),
          (60,60,60), (58,58,6), (40,40,40)]
alive = set(range(1,81))
for m, n, h in pivots:
    y = red(m+n)
    assert h and m in alive and n in orbit(m)
    # Only c_m*c_n and its transpose contribute to [z^y v^h].
    entries = {(i,j): coefficient(i,j,h) for i in alive for j in alive
               if red(i+j) == y and coefficient(i,j,h)}
    assert set(entries) == {(m,n),(n,m)} and sum(entries.values()) % 3
    alive -= orbit(m)
    print('removed orbit', sorted(orbit(m)), 'using', (y, h), entries)

# H(0,z)^2 must equal one for all nonzero z, but has no trivial character.
constant = [(m,n) for m in alive for n in alive
            if red(m+n) == 80 and coefficient(m,n,0)]
assert not constant
print('constant terms remaining:', constant)


def check_trace():
    add, mul, power, roots = arithmetic(4)

    def total(values):
        z = 0
        for t in values:
            z = add(z, t)
        return z

    seed = [0]+[x for x in roots if power(x, 5) == 1]
    assert len(seed) == 6
    bad = {}
    for v in range(81):
        for z in roots[:16]:
            X = tuple(sorted(add(v, mul(z, x)) for x in seed))
            assert X not in bad and len(set(X)) == 6
            assert all(total(power(x, j) for x in X) == 0 for j in range(5))
            bad[X] = total(power(x, 5) for x in X)
    assert len(bad) == 1296
    slopes = {x for x in roots if power(x, 16) == 1}
    assert set(bad.values()) == slopes
    for a in slopes:
        def selector(x):
            t = mul(power(x, 5), power(a, 15))
            y = add(t, power(t, 2))
            return total(power(y, j) for j in (1, 3, 9, 27))

        f = list(map(selector, range(81)))
        assert set(f) <= {0, 1, 2}
        missed = [s for X, s in bad.items() if total(f[x] for x in X) == 0]
        assert len(missed) == 81 and set(missed) == {a}
    print(len(slopes), "selectors, each missing precisely one slope and 81 sets")


check_trace()
