#!/usr/bin/env python3
"""Independent rational checks of missing-density resampling and scale."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def shifts():
    a, b = [Q(1, 6), Q(2, 6), Q(3, 6)], [Q(3, 8), Q(5, 8)]
    eta = Q(1, 8)
    cases = tuples = spikes = 0
    for marks in product([0,1], repeat=6):
        accepts = lambda i, j: marks[2*i+j]
        p = sum(u*v*accepts(i,j) for i,u in enumerate(a)
                for j,v in enumerate(b))
        if p in (0,1):
            continue
        for s,d in [(1,4), (2,3), (3,7), (4,8)]:
            xlist = list(product(range(3), repeat=s))
            wt = {x:prod(a[i] for i in x) for x in xlist}
            step = (1-p)/p**s
            q = {x:sum(v for j,v in enumerate(b) if
                       all(accepts(i,j) for i in x))/p**s for x in xlist}
            g = {x:min(v,v**d) for x,v in q.items()}
            Z = sum(wt[x]*g[x] for x in xlist)
            high = [x for x in xlist if q[x]-1 > (1+eta)*step]
            tail = sum(wt[x] for x in high)
            cases += 1
            tuples += len(xlist)
            spikes += len(high)
            for x in xlist:
                assert q[x]-1 <= s*step*g[x]
                for i in range(s):
                    ys = [x[:i]+(j,)+x[i+1:] for j in range(3)]
                    r,t = (sum(w*f[y] for w,y in zip(a,ys)) for f in (q,g))
                    assert q[x] <= r+step
                    assert q[x]-1 <= step*(1+s*t)
                    if x in high:
                        assert t > eta/s
            if s > 1:
                assert tail**(s-1) <= (s*Z/eta)**s
            else:
                assert not high
    print('Missing-density refresh:', cases, 'laws,', tuples,
          'tuples,', spikes, 'spikes')


def changing_scale():
    # log 2 = 2 atanh(1/3); bound the uncomputed tail geometrically.
    L = 2*sum(Q(1,(2*i+1)*3**(2*i+1)) for i in range(12))
    U = L + Q(2,25*3**25)*Q(9,8)
    assert Q(693147,10**6) < L < U < Q(693148,10**6)
    count = 0
    for k in (32,64,128,256):
        X, d = 2**k, 2**(k*k+k)
        p = 1-Q(X,d)
        for s in (1,2,4):
            m = X*X
            v = 1-k*U/(s*d)
            w = (p-p*v)/(1-p*v)
            assert w+(1-w)*p*v == p and 0 < w < 1 and 0 < v < 1
            # The fully ordinary term has v**(sd) <= exp(-k U) <= 1/X.
            # Bound a repeat by a union over all ordered pairs.
            cap = s*w/p+s*s/(m*p*p)+1/(p**s*X)
            assert cap*X <= k*U+2
            lower = k*L/(cap*X)
            for j in (1,2,3,4,6):
                eta = Q(1,2**j)
                if 4*k*U > X*(eta/s)**(2*s):
                    continue
                assert eta*X > 1
                upper = (1+3*eta)*(1+k*U/X)/(p**s*(1-Q(j,k)))
                assert Q(9,10) < lower < 1 < upper
                # Using log(d) instead of log(X) overstates the
                # normalized answer by a factor k+1, unbounded here.
                assert lower*(k+1) > upper
                count += 1
    print('Sparse complement:', count, 'rational scale brackets')


if __name__ == '__main__':
    shifts()
    changing_scale()
