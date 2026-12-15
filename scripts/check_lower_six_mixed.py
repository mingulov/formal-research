"""Independent spectral controls for the order-six mixed-input result.

NumPy only. These tests are not Lean dependencies. Construct the
full joint state before taking its spectral conditional entropy.
"""
from math import log, sqrt

import numpy as np

from check_renyi_four import mulpower, rng, source, xor
from check_renyi_six import k, words

L = log(2)


def entropy(s):
    return -log(k(s))/5


def binary(t):
    return -log(t**6+(1-t)**6)/5


def inverse(H):
    a,b = 0.,.5
    for _ in range(60):
        m = (a+b)/2
        if binary(m) < H:
            a = m
        else:
            b = m
    return (a+b)/2


def bsc(t):
    return np.diag([1-t,t])*.5, np.diag([t,1-t])*.5


def pure(t):
    u = t**6
    v = (1-t)**6
    a = sqrt(u/(u+v))
    b = sqrt(v/(u+v))
    return np.outer([a,b],[a,b])*.5, np.outer([a,-b],[a,-b])*.5


def slacks(s,t):
    H,G,Z = [entropy(x) for x in (s,t,xor(s,t))]
    assert min(H,G,Z) >= -1e-10 and max(H,G,Z) <= L+1e-10
    x,y = inverse(H),inverse(G)
    a,b = inverse(L-H),inverse(L-G)
    direct = binary(x*(1-y)+(1-x)*y)
    other = H+G-L+binary(a*(1-b)+(1-a)*b)
    low = H+G <= L
    best,wrong = (direct,other) if low else (other,direct)
    assert best <= wrong+2e-10 and Z >= best-2e-9, (H,G,Z,best)
    return low, Z-direct, Z-best


def commutes(n, singular, prior):
    z = rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    V,_ = np.linalg.qr(z)
    a,b = rng.uniform(.005,1,size=(2,n))
    if singular:
        a[0],b[1] = 0,0
        if n>2:
            a[2],b[2] = 0,0
    p,q = [(V*(w/w.sum()))@V.conj().T for w in [a,b]]
    assert np.linalg.norm(p@q-q@p) < 1e-12
    return prior*p,(1-prior)*q


def point(s):
    p,q = s
    A = mulpower(p+q,1/6)
    W = mulpower(p+q,-5/12)
    B = W@(p-q)@W
    u,v,w,x,y,z,r = words(A,B)
    m,n = (2*u+2*v+w)/5,(2*x+2*y+z)/5
    price = 32*k(s)
    t = (1-2*inverse(entropy(s)))**2
    assert abs(price-1-15*m-15*n-r)<1e-8
    assert m <= t+1e-9 and t**3 <= r+1e-9
    a,b = 8*u-2*v-6*w,8*x-2*y-6*z
    assert min(a,b)>-1e-9
    M = A@B@B+B@A@B+B@B@A-3*t*A@A@A
    N = t*(A@A@B+A@B@A+B@A@A)-3*B@B@B
    assert abs(45*(n-2*t*m+t*t)-5*np.linalg.norm(M)**2-3*t*a-b)<1e-8
    assert abs(45*(r-2*t*n+t*t*m)-5*np.linalg.norm(N)**2-3*t*b-t*t*a)<1e-8


def main():
    rows = []
    for i in range(600):
        s = commutes(4+i%2, i%3==0, [.5,.2,.9][i%3])
        t = source(3+i%3, i%4==0, [.5,.99,.75,.2][i%4])
        if i%5==1:
            a,b=s
            c,d=t
            s,t=(.65*a+.35*b,.35*a+.65*b),(.65*c+.35*d,.35*c+.65*d)
        assert np.linalg.norm(t[0]@t[1]-t[1]@t[0])>1e-10
        rows.append(slacks(s,t) if i%2 else slacks(t,s))
        point(s)
        point(t)
    assert min(r[1] for r in rows)>0
    n = sum(r[0] for r in rows)
    assert 0 < n < len(rows)
    print("mixed strict: low/high",n,len(rows)-n,"min direct slack",min(r[1] for r in rows))
    tight = [slacks(bsc(i/40),bsc(j/40)) for i in range(21) for j in range(21)]
    tight += [slacks(bsc(t),source(3)) for t in (0.,.5) for _ in range(25)]
    err = max(abs(r[1]) for r in tight)
    assert err<1e-9
    print("direct equalities",len(tight),"max abs error",err)
    # Dropping commutation is invalid for the all-square direct bound;
    # this does NOT contradict the two-branch conjecture.
    s,t = pure(.15),pure(.19)
    for a,b in (s,t):
        assert np.linalg.norm(a@b-b@a)>1e-6
    low,gap,other = slacks(s,t)
    assert not low and gap < -1e-5 and abs(other)<1e-8
    print("two noncommuting pure inputs, direct slack",gap,"PSC slack",other)


if __name__ == "__main__":
    main()
