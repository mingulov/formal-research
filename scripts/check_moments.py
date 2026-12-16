#!/usr/bin/env python3
"""Independent finite-field diagnostics: distinct supports, not random laws."""
from collections import defaultdict
from itertools import combinations
from math import comb


def field(k):
    n = 3**k
    powers = [3**i for i in range(k)]
    digits = [tuple(x//j % 3 for j in powers) for x in range(n)]
    # Find a monic degree-k modulus by checking that every nonzero
    # scalar permutes the field.  Polynomial quotient arithmetic.
    for rem in range(1, n):
        if rem % 3 == 0:
            continue
        def mul(x, y):
            a = [0]*(2*k)
            for i, u in enumerate(digits[x]):
                for j, v in enumerate(digits[y]):
                    a[i+j] += u*v
            for i in reversed(range(k, 2*k-1)):
                for j, v in enumerate(digits[rem]):
                    a[i-k+j] += a[i]*v
            return sum(j*(u % 3) for j, u in zip(powers, a))
        if all(len({mul(x, y) for y in range(n)}) == n for x in range(1, n)):
            break
    else:
        raise AssertionError('no field')
    def power(x, j):
        r = 1
        for _ in range(j):
            r = mul(r, x)
        return r
    return digits, power


def six(k):
    ds, power = field(k)
    n = len(ds)
    code = [sum((ds[power(x,j)] for j in (1, 2, 4)), ()) for x in range(n)]
    triples = defaultdict(list)
    bad = 0
    for a,b,c in combinations(range(n), 3):
        v = tuple((x+y+z)%3 for x,y,z in zip(code[a], code[b], code[c]))
        for z in triples[tuple((-x)%3 for x in v)]:
            # First three smallest and last three largest: count once.
            if z < a:
                bad += 1
        triples[v].append(c)
    assert (bad == 0) == (k <= 3)
    print(n, 'distinct six-sets:', comb(n,6), 'nontrivial:', bad)


for k in (1,2,3,4):
    six(k)

# Both parity restrictions matter to the argument.  The roots of
# unity plus zero give all-distinct tuples even when all powers
# through m-2 vanish.  k=5 is odd but m=12 is divisible by four.
for k,m in ((4,6),(5,12)):
    ds, power = field(k)
    xs = [0]+[x for x in range(1,len(ds)) if power(x,m-1)==1]
    assert len(set(xs)) == m
    for j in range(1,m-1):
        for coord in zip(*(ds[power(x,j)] for x in xs)):
            assert sum(coord)%3 == 0
    print('negative control:', k,m,xs)
