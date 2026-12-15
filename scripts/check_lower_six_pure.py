"""Independent spectral controls for the order-six reflected-input result.

NumPy only. These tests are not Lean dependencies. Full joint states
are used for entropy. The block identities below are checked separately.
"""
from math import log

import numpy as np

from check_renyi_four import mulpower, source, xor
from check_lower_six_mixed import L, binary, bsc, entropy as cutoff_entropy, inverse, pure


def entropy(s):
    # For exact diagonal marginals do not discard tiny positive eigenvalues:
    # in the witness grid the smallest nonzero one is below 1e-19.
    p,q = s
    d = np.diag(p+q).real
    if np.count_nonzero(p+q-np.diag(d)):
        return cutoff_entropy(s)
    w = np.zeros_like(d)
    w[d>0] = d[d>0]**(-5/12)
    z = np.zeros_like(p)
    T = np.block([[p,z],[z,q]])
    W = np.diag(np.tile(w,2))
    return -log(float((np.linalg.eigvalsh(W@T@W)**6).sum()))/5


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
    return low, Z-other, Z-best


def coords(s):
    p,q = s
    W = mulpower(p+q,-5/12)
    return mulpower(p+q,1/6), W@(p-q)@W


def dual(pair):
    A,B = pair
    X,Y = A+B,A-B
    U,V = mulpower(X,.5),mulpower(Y,.5)
    Z = np.zeros_like(X)
    return np.block([[X,Z],[Z,Y]]),np.block([[Z,U@V],[V@U,Z]])


def tensor(s,t):
    return tuple(np.kron(x,y) for x,y in zip(s,t))


def signature(s,m):
    A,B = s
    return np.array([sum(np.linalg.eigvalsh(A+d*B)**m) for d in (-1,1)])


def check(s,t):
    xs,xt = coords(s),coords(t)
    ys,yt = dual(xs),dual(xt)
    C,D = ys
    assert np.linalg.norm(C@D-D@C)<1e-10
    a = (np.trace(C@C).real)**-1*np.trace(D@D).real
    assert np.linalg.norm(D@D-a*C@C)<1e-10
    for m in (1,2,3,4,5,6,7,9,13):
        for (A,B),pair in [(xs,ys),(xt,yt)]:
            x = signature(pair,m)/2**m
            assert np.max(abs(x-sum(np.linalg.eigvalsh(A)**m)))<1e-9
        y = signature(tensor(ys,yt),m)/2**m
        assert np.max(abs(y-signature(tensor(xs,xt),m).sum()))<1e-8


def main():
    rows = []
    for i in range(600):
        s = source(3+i%3,True)
        t = source(3+i%2, i%4==0, [.95,.5,.75,.2][i%4])
        if i%5==1:
            s = pure(.14+.01*(i%9))
            a,b = t
            t = (.6*a+.4*b,.4*a+.6*b)
        if i<100:
            check(s,t)
        rows.append(slacks(s,t) if i%2 else slacks(t,s))
    assert min(r[1] for r in rows)>-1e-9
    n = sum(r[0] for r in rows)
    assert 0 < n < len(rows)
    print("pure vs quantum: low/high",n,len(rows)-n,
          "PSC slack >1e-9",sum(r[1]>1e-9 for r in rows))
    print("block trace checks: 100 pairs, 9 positive integer orders")
    tight = [slacks(pure(i/40),pure(j/40)) for i in range(21) for j in range(21)]
    tight += [slacks(pure(t),source(3)) for t in (0.,.5) for _ in range(25)]
    tight += [slacks(source(i,True),source(j,True))
              for i in range(2,7) for j in range(2,7) for _ in range(10)]
    err = max(abs(r[1]) for r in tight)
    assert err<1e-9
    print("PSC equalities",len(tight),"max abs error",err)
    # Reproduce the misleading gap from dropping a true positive mode.
    joint = xor(pure(.05),pure(.15))
    positive = np.diag(sum(joint))
    assert 0 < min(positive) < 2e-12
    gap = cutoff_entropy(joint)-entropy(joint)
    assert gap > .01
    print("wrong rank negative control, entropy error",gap)
    # Dropping dual commutation is invalid for the all-square PSC bound;
    # this does NOT contradict the two-branch conjecture.
    s,t = bsc(.15),bsc(.19)
    for x in (s,t):
        C,D = dual(coords(x))
        assert np.linalg.norm(C@D-D@C)>1e-6
    low,gap,other = slacks(s,t)
    assert low and gap < -1e-5 and abs(other)<1e-8
    print("two symmetric inputs, PSC slack",gap,"BSC slack",other)


if __name__ == "__main__":
    main()
