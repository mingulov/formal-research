#!/usr/bin/env python3
"""Independent exact controls for the iid critical-window transfer."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod


@lru_cache(None)
def exp_bounds(x):
    if x < 0:
        l,u = exp_bounds(-x)
        return 1/u,1/l
    assert x < 64
    term = total = Q(1)
    for j in range(1,121):
        term *= Q(x,j)
        total += term
    # All ratios in the tail are at most x/121.
    return total, total+term*x/(121-x)


def weights(ws):
    return [Q(w,sum(ws)) for w in ws]


def arbitrary():
    # An unstructured target, not generated from independent masks.
    a,b = weights([2,5,1]), weights([3,5])
    count = tuples = 0
    for bits in product((0,1), repeat=6):
        accepts = lambda i,j: bits[2*i+j]
        deg = [sum(w*accepts(i,j) for j,w in enumerate(b)) for i in range(3)]
        p = sum(u*r for u,r in zip(a,deg))
        if p in (0,1):
            continue
        for s,d in [(1,2),(2,3),(3,4),(4,7)]:
            L = s*d*(1-p)
            Z = M = high = 0
            for y in product(range(3),repeat=s):
                S = d*sum(1-deg[i] for i in y)
                wt = prod(a[i] for i in y)
                vol = sum(w for j,w in enumerate(b) if all(accepts(i,j) for i in y))
                q = vol/p**s
                phi = min(1,exp_bounds(L-S)[1])
                assert 1-S/d <= vol
                assert phi-(L+1)*S/d <= min(q,q**d)
                Z += wt*min(q,q**d)
                M += wt*q
                high += wt*phi
                tuples += 1
            assert 1 <= M <= 1/p**s
            assert high-L*(L+2)/d <= Z/M
            count += 1
    print('Arbitrary targets:',count,'cases,',tuples,'tuples')


def masks():
    count = clipped = tuples = distinct = 0
    for wt,f in [([1,1],[0,Q(1,4)]),([1,2,1],[0,Q(1,8),Q(1,2)]),
                 ([7,1],[0,Q(6)]),([5,2,1],[Q(1,4),Q(1,2),Q(9,2)])]:
        w = weights(wt)
        mu = sum(u*r for u,r in zip(w,f))
        # Two auxiliary labels per type; calculate the volume by
        # enumerating the entire later-letter table distribution.
        for d in (2,4,8):
            p = 1-mu/d
            raw = [max(0,1-Q(r,d)) for r in f]
            q0 = sum(u*r for u,r in zip(w,raw))
            q = [p*r/q0 for r in raw]
            assert sum(u*r for u,r in zip(w,q)) == p
            assert (q0 > p) == (max(f)>d)
            states = list(product(range(len(w)),range(2)))
            tables = {}
            for mask in product((0,1),repeat=len(states)):
                table = frozenset(a for a,k in zip(states,mask) if k)
                tables[table] = prod(q[i] if (i,j) in table else 1-q[i] for i,j in states)
            assert sum(tables.values()) == 1
            cache = {}
            for s in (1,2,3):
                L = s*mu
                cap = trial = reused = 0
                for xs in product(states,repeat=s):
                    keys = frozenset(xs)
                    if keys not in cache:
                        cache[keys] = sum(v for t,v in tables.items() if keys <= t)
                    vol = cache[keys]
                    mass = prod(w[i]/2 for i,j in xs)
                    S = sum(f[i] for i,j in xs)
                    phi = min(1,exp_bounds(L-S)[0])
                    pay = min(p**(s*d),vol**d)*exp_bounds(L)[1]
                    cap += pay*mass
                    trial += phi*mass
                    tuples += 1
                    if len(keys) == s:
                        assert vol == prod(q[i] for i,j in xs)
                        assert pay <= phi
                        distinct += 1
                    else:
                        reused += mass
                assert cap <= trial+reused
                assert 1-L*(1-p) <= p**(s*d)*exp_bounds(L)[0]
                assert p**(s*d)*exp_bounds(L)[1] <= 1
                count += 1
                clipped += max(f)>d
    assert clipped
    print('Independent masks:',count,'cases,',clipped,'requiring rescaling,',
          tuples,'tuples,',distinct,'with distinct keys')


if __name__ == '__main__':
    arbitrary()
    masks()
