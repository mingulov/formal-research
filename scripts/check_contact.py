#!/usr/bin/env python3
"""Exact independent profile and witness tests; no numerical root finder."""
from fractions import Fraction as Q
from itertools import product


def star(d,u,p):
    z = p*u
    w = (p-z)/(1-z)
    assert 0<w<1 and 0<z<p and w+(1-w)*z==p
    delta = (d-1)*(1-p)*u**d
    yes,no = w/p,(1-w)*u**d
    floor = 1-delta
    assert 0<floor<1 and yes+no==floor
    later = w/p+u**d
    mixed = w/p+no/p
    ceiling = floor+delta/(d-1)
    assert min(later,mixed)<=ceiling
    assert (1-p)*later+p*mixed==ceiling
    # Primal law of mass floor: high center gives iid tips, low
    # center gives constant true tips. Check every Boolean pin orbit.
    count = 0
    for k in range(d+1):
        for j in range(k+1):
            b = z**j*(1-z)**(k-j)
            for x,a in [(1,w),(0,1-w),(None,1)]:
                mass = (yes*b if x!=0 else 0)+(no if j==k and x!=1 else 0)
                assert p**(k+int(x is not None))*mass <= a*b
                count += 1
    return count, later>ceiling, mixed>ceiling


def dense(s,d,t):
    eta = Q(1,t)
    w,z = 1-eta/s,1-eta/d
    p = 1-eta**2/(s*d)
    assert w+(1-w)*z == p
    comp = s*(d-1)*(1-p)
    lo = p**(s*(d-1))
    hi = (w**s+(1-w**s)*(z/p**s)**d)/p**s
    assert 1-comp <= lo <= hi <= 1-(1-6*eta)*comp
    assert 1-6*eta <= (1/hi-1)/comp <= (1/lo-1)/comp <= 1+2*eta


cases=pins=bad_later=bad_mixed=0
for d,k in product(range(2,15),range(1,65)):
    u=Q(k,65)
    p=(d*u**(d-1)-1)/((d-1)*u**d)
    if 0<p<1:
        n,l,m = star(d,u,p)
        cases+=1
        pins+=n
        bad_later+=l
        bad_mixed+=m
assert bad_later and bad_mixed
print(cases,'exact contacts;',pins,'pin orbits;',
      bad_later,'later-only and',bad_mixed,'mixed-only misses')
runs=0
for s,d,t in product([1,2,3,7,17,29],[2,3,6,9,23],[8,11,101,1009]):
    dense(s,d,t)
    runs+=1
print(runs,'two-scale examples checked')
