"""Small independent count controls, not premises of the Lean proof.

Each tuple uses the same fixed coordinate order, including for windows
which wrap around. Rotating that order is incorrect for general relations.
"""
from itertools import product
from random import Random
from math import prod


def matmul(a, b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)]
            for row in a]


def scan(r, edges):
    identity = [[int(x == y) for y in edges] for x in edges]
    m = identity
    for i in range(r):
        k = [[int(x[:i]+x[i+1:] == y[:i]+y[i+1:]) for y in edges]
             for x in edges]
        m = matmul(m, k)
    return m


def cut(r, edges):
    return [[int(all(y[:k]+x[k:] in edges for k in range(r+1)))
             for y in edges] for x in edges]


def direct(r, length, edges, weights=None):
    # Enumerate physical labels, not paths in the transfer matrix.
    def valid(word):
        for start in range(len(word)):
            window = [None]*r
            for j in range(start, start+r):
                window[j % r] = word[j % len(word)]
            if tuple(window) not in edges:
                return False
        return True
    words = product(range(2),repeat=r*length)
    if weights is None:
        return sum(valid(x) for x in words)
    return sum(prod(weights[i % r][v] for i,v in enumerate(x))
               for x in words if valid(x))


def screened(edges, w):
    # The closing test from current x to hub z ignores the first
    # coordinate of x and the last of z. Both endpoint cuts exist.
    seen = {}
    for x,row in zip(edges,w):
        for z,allowed in zip(edges,row):
            key = (x[1:],z[:-1])
            assert seen.setdefault(key,allowed) == allowed


def controls():
    seed = Random(46317)
    cases = direct_cases = nontrivial = 0
    for r in (2,3,4):
        alphabet = list(product(range(2),repeat=r))
        masks = range(1 << (2**r)) if r < 4 else seed.sample(range(1 << 16), 64)
        for mask in masks:
            edges = sorted(v for j,v in enumerate(alphabet) if mask >> j & 1)
            w = scan(r, edges)
            assert w == cut(r, edges)
            screened(edges, w)
            weights = [(c,7-c) for c in (seed.randrange(8) for _ in range(r))]
            mass = [prod(weights[i][v] for i,v in enumerate(y)) for y in edges]
            weighted = [[a*b for a,b in zip(row,mass)] for row in w]
            v = weighted
            z = w
            for length in range(2, 8):
                z = matmul(z,w)
                count = sum(row[i] for i,row in enumerate(z))
                v = matmul(v,weighted)
                scaled = sum(row[i] for i,row in enumerate(v))
                if length <= 3:
                    assert count == direct(r,length,set(edges))
                    assert scaled == direct(r,length,set(edges),weights)
                    direct_cases += 1
                e = r*length
                exponent = e + (r+3)*2**(r-2) - 2*r
                assert scaled * (7**r)**exponent >= sum(mass)**exponent * 7**e
                assert count * (2**r)**exponent >= len(edges)**exponent * 2**e
                nontrivial += count != len(edges)**length
                cases += 1
    # Dropping the mixed windows already breaks a two-column example.
    w = scan(2, [(0,0),(1,1)])
    assert w == [[1,0],[0,1]]
    print(cases,'uniform + weighted inequalities;',direct_cases,'pairs of physical-label counts;',
          nontrivial,'disagree with independent columns')


if __name__ == '__main__':
    controls()
