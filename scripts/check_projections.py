#!/usr/bin/env python3
"""Independent exact controls for the leave-one-out clipping argument."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def prob(xs):
    return [Q(x, sum(xs)) for x in xs]


def instances():
    for a, b in [([1, 1], [1, 3, 4]), ([1, 2, 0], [1, 3]),
                 ([1, 2, 3], [3, 5])]:
        a, b = prob(a), prob(b)
        for mask in product([0, 1], repeat=len(a)*len(b)):
            ok = lambda i, j: mask[i*len(b)+j]
            deg = [sum(w*ok(i,j) for i,w in enumerate(a))
                   for j in range(len(b))]
            p = sum(u*v for u,v in zip(b,deg))
            if 0 < p < 1:
                yield a,b,ok,deg,p


def trial(a,b,ok,deg,p,s,d):
    inds = range(s)
    wt = {x: prod(a[j] for j in x)
          for x in product(range(len(a)),repeat=s)}
    q = {x: sum(y for j,y in enumerate(b) if all(ok(i,j) for i in x)) / p**s
         for x in wt}
    g = {x: min(y,y**d) for x,y in q.items()}
    avg = lambda values: sum(w*values[x] for x,w in wt.items())
    z = avg(g)
    M = avg(q)
    assert M == sum(y*(D/p)**s for y,D in zip(b,deg))
    assert sum(y*(D/p-1)**2 for y,D in zip(b,deg)) <= M-1 <= z
    eta = Q(1,16)
    faces = [{x:sum(w*g[x[:i]+(j,)+x[i+1:]] for j,w in enumerate(a))
              for x in wt} for i in inds]
    for v in faces:
        assert avg(v) == z
        for x in wt:
            assert eta*p*(1-eta)*q[x] <= eta*(v[x]+1)+(M-1)/p**s
    # Rational test functions dominated by the geometric face product.
    aux = {x:min(v[x] for v in faces) for x in wt}
    f = {x:min(y,y*y) for x,y in aux.items()}
    assert all(f[x]**(s-1) <= prod(v[x] for v in faces) for x in wt)
    assert avg(f)**(s-1) <= prod(avg(v) for v in faces)
    return len(wt),sum(wt[x]>0 and p*q[x]>1+4*eta for x in wt)


def tiny_mass():
    # Earlier letters uniform on [m], columns uniform m/2-subsets.
    # Three letters have one, two or three distinct values. Huge d,
    # so enclose the distinct term without constructing a huge power.
    k = 72
    m,d = 2**k,k*2**k
    p,eta = Q(1,2),Q(1,64)
    w = [Q(1,m*m),Q(3*(m-1),m*m),Q((m-1)*(m-2),m*m)]
    q = [Q(4),Q(2*(m-2),m-1),Q(m-4,m-1)]
    assert sum(w)==sum(u*v for u,v in zip(w,q))==1
    assert q[0]*p > 1+4*eta > q[1]*p
    assert q[0]>q[1]>1>q[2]>0
    zlo = w[0]*q[0]+w[1]*q[1]
    # Bernoulli: (1/q[2])**m >= 1+m*(1/q[2]-1) > 2.
    assert 1+m*(1/q[2]-1)>2
    zhi = zlo+w[2]*Q(1,2**k)
    assert zhi <= (eta**2*p)**3
    assert w[0]*q[0] <= eta*zlo
    # At the exceptional constant tuple each projected load is 2.
    assert (q[0]+(m-1)*q[1])/m==2>=eta*p*q[0]
    # R_d <= (1+log d)/(d-1), log d < 79 since d < 2**79.
    assert d<2**79 and Q(2*80,d-1) <= eta*(eta**3)**3
    print('Tiny-mass example: m=2^72, p=1/2, s=3, d=72m; overflow mass', w[0]*q[0])


def negative():
    # A common copy of a Bernoulli indicator on every face meets
    # pointwise domination but not the missing-coordinate hypothesis.
    s = 4
    a = Q(1,3)
    assert all(x**(s-1)<=x**s for x in (0,1))
    assert a**(s-1)>a**s


cases = tuples = excess = 0
for args in instances():
    for s,d in [(2,3),(3,4),(4,7)]:
        n,h = trial(*args,s,d)
        cases += 1
        tuples += n
        excess += h
print(cases,'cases;',tuples,'tuples;',excess,'nonzero overflow tuples')
tiny_mass()
negative()
