#!/usr/bin/env python3
"""Independent rational checks of finite-law variations and the regime change."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod
from check_critical import exp_bounds


@lru_cache(None)
def relief_bounds(L, x):
    if x <= L:
        return Q(0), Q(0)
    # Round outwards to keep the arithmetic compact.
    l, u = exp_bounds(L-x)
    d = 10**15
    return 1-Q(1+(u*d)//1,d),1-Q((l*d)//1,d)


def interval(L, f, w, s, offset=0):
    lo = hi = 0
    for z in product(range(len(w)),repeat=s):
        p = prod(w[i] for i in z)
        l,u = relief_bounds(L,offset+sum(f[i] for i in z))
        lo += p*l
        hi += p*u
    return lo,hi


def perturb(L, s, v):
    # Three support points: 0, a small positive, and 4/5.
    # Preserve the mean and transfer all small-atom mass.
    f = [Q(0),v,Q(4,5)]
    a = Q(1,1000*s)
    b = (L/s-v*a)/f[2]
    w = [1-a-b,a,b]
    assert sum(w)==1 and min(w)>0
    assert s*sum(p*x for x,p in zip(f,w))==L
    G,H = interval(L,f,w,s)
    assert 2*G>L
    r = [interval(L,f,w,s-1,t) for t in f]
    assert (r[1][1]-r[0][0])*f[2] < (r[2][0]-r[0][1])*v
    # Compare derivative with an independent finite difference
    # over the full product measure (not only the tilted atom).
    delta = v/f[2]
    change = [1-delta,-1,delta]
    slope_lo = s*sum(c*r[i][int(c<0)] for i,c in enumerate(change))
    slope_hi = s*sum(c*r[i][int(c>0)] for i,c in enumerate(change))
    assert slope_lo > 0
    for h in (a/10000,a):
        q = [p+h*c for p,c in zip(w,change)]
        assert min(q)>=0 and sum(q)==1 and s*sum(p*x for x,p in zip(f,q))==L
        l,u = interval(L,f,q,s)
        assert l>H
        if h < a:
            assert slope_lo-Q(1,1000)<(l-H)/h<=(u-G)/h<slope_hi+Q(1,1000)


def control():
    cases = 0
    for L,v,s in product([Q(1,100),Q(1,10),Q(1,5),Q(1,4)],
                         [Q(1,10),Q(1,2),Q(1)],range(1,6)):
        perturb(L,s,L*v)
        cases += 1
    print('Strict improvements at fixed mean:',cases,
          'derivatives and',2*cases,'finite moves')
    for s in range(2,101):
        L = 24*s
        p = Q(L,L+4)
        l,u = relief_bounds(Q(L),Q(L+4))
        assert p**s*l>Q(25,32)
        assert (1-Q(1,s))**s>=Q(1,4)
    print('Multiple-hit separation: 99 widths')


if __name__ == '__main__':
    control()
