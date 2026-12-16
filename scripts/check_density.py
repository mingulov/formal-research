#!/usr/bin/env python3
"""All pin orbits under the separate row/column permutations.

Use exact rational arithmetic, taking s divisible by d so every
weight is rational. Check the claimed intercept by powering.
"""
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from collections import defaultdict
from math import prod, factorial


def tuples(n,k):
    return combinations_with_replacement(range(n),k)


def mult(x):
    return factorial(len(x))//prod(factorial(x.count(y)) for y in set(x))


def test(alpha,beta,F,s,d):
    assert s%d == 0
    S,T = len(alpha),len(beta)
    D = [sum(a for x,a in enumerate(alpha) if F[x*T+y]) for y in range(T)]
    p = sum(a*b for a,b in zip(D,beta))
    if p == 0 or p == 1:
        return 0
    A=(s-1)*(d-1)
    intercept = p**s*Q(A-1,A)**(A-1)/(d-1)
    V=[min(Q(1), (1+s*(t/p-1))/(t/p)**s) if t>p else Q(1) for t in D]
    H=[max(p,t)**(-s//d) for t in D]
    M=sum(b*v*(t/p)**s for t,b,v in zip(D,beta,V))
    assert M>=1
    norm=Q(0)
    joint=defaultdict(Q)
    for X in tuples(S,s):
        B=[b if all(F[x*T+y] for x in X) else Q(0) for y,b in enumerate(beta)]
        L=sum(b*v for b,v in zip(B,V))/p**s
        R=sum(b*h for b,h in zip(B,H))/p**s
        G=min(L,R**d)
        assert (L-G)**(d-1)<=intercept
        if G==0: continue
        norm+=mult(X)*prod(alpha[x] for x in X)*G
        for Y in tuples(T,d):
            prob=prod(alpha[x] for x in X)*G*prod(B[y]*H[y]/(R*p**s) for y in Y)
            joint[X,Y]+=prob
    assert (M-norm)**(d-1)<=intercept and norm>0
    assert sum(mult(x)*mult(y)*q for (x,y),q in joint.items())==norm
    pins=0
    for i,j in product(range(s+1),range(d+1)):
        for X,Y in product(tuples(S,i),tuples(T,j)):
            xfree, yfree = list(tuples(S,s-i)),list(tuples(T,d-j))
            val=sum(joint[tuple(sorted(X+u)),tuple(sorted(Y+v))]*mult(u)*mult(v)
                    for u,v in product(xfree,yfree))
            prior=prod(alpha[x] for x in X)*prod(beta[y] for y in Y)
            charged=p**(i+s*j)*val
            assert charged<=(prior if j else M*prior)
            if charged>prior*norm:
                assert (charged-prior*norm)**(d-1)<=intercept*charged**(d-1)
            pins+=1
    return pins


cases=total=0
for U,W in [([1,1],[1,1]),([2,5],[1,4]),([1,2,1],[3,1]),
            ([1,2],[4,2,1]),([1,2,0],[1,4])]:
    alpha=[Q(a,sum(U)) for a in U]
    beta=[Q(b,sum(W)) for b in W]
    for F in product([False,True],repeat=len(U)*len(W)):
        for s,d in [(2,2),(4,2),(3,3)]:
            k=test(alpha,beta,F,s,d)
            total+=k
            cases+=bool(k)
print(cases,'exact instances,', total, 'partial pin orbits')
