"""Small independent count controls, not premises of the Lean proof.

Each tuple uses the same fixed coordinate order, including for windows
which wrap around. Rotating that order is incorrect for general relations.
"""
from itertools import product
from random import Random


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


def direct(r, length, edges):
    # Enumerate physical labels, not paths in the transfer matrix.
    def valid(word):
        for start in range(len(word)):
            window = [None]*r
            for j in range(start, start+r):
                window[j % r] = word[j % len(word)]
            if tuple(window) not in edges:
                return False
        return True
    return sum(valid(x) for x in product(range(2),repeat=r*length))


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
            z = w
            for length in range(2, 8):
                z = matmul(z,w)
                count = sum(row[i] for i,row in enumerate(z))
                if length <= 3:
                    assert count == direct(r,length,set(edges))
                    direct_cases += 1
                e = r*length
                exponent = e + (r+1)*2**r - 4*r
                assert count * (2**r)**exponent >= len(edges)**exponent * 2**e
                nontrivial += count != len(edges)**length
                cases += 1
    # Dropping the mixed windows already breaks a two-column example.
    w = scan(2, [(0,0),(1,1)])
    assert w == [[1,0],[0,1]]
    print(cases,'exact inequalities;',direct_cases,'physical-label counts;',
          nontrivial,'disagree with independent columns')


if __name__ == '__main__':
    controls()
