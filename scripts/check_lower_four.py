"""Independent checks for HGT V.5 at order four. NumPy only.

Use complete CQ blocks and spectral entropy, not the proof's
normalized polynomial formula for the output. Test the two equality
families, noncommuting states, and a wrong-branch negative control.
"""
from math import exp, log, sqrt

import numpy as np

from check_renyi_four import k, moments, source, xor


L = log(2)


def entropy(s, dense=False):
    if not dense:
        return -log(k(s))/3
    # Pure equality witnesses have strictly positive diagonal
    # marginals. Do not truncate their tiny tensor eigenvalues.
    p,q = s
    m = p+q
    a = m.diagonal()
    assert np.all(a>0) and np.allclose(m,np.diag(a),atol=1e-14)
    W = np.diag(a**(-3/8))
    return -log(sum(float((np.linalg.eigvalsh(W@x@W)**4).sum()) for x in s))/3


def binary(t):
    return -log(t**4+(1-t)**4)/3


def inverse(H):
    # Independent monotone inversion rather than the closed formula.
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
    # Pick the pure-state family with entropy L-binary(t).
    u = t**4
    v = (1-t)**4
    a = sqrt(u/(u+v))
    b = sqrt(v/(u+v))
    return np.outer([a,b],[a,b])*.5, np.outer([a,-b],[a,-b])*.5


def check(s,t,dense=False):
    H,G,Z = [entropy(x,dense) for x in (s,t,xor(s,t))]
    assert min(H,G,Z) >= -1e-10 and max(H,G,Z) <= L+1e-10
    x,y = inverse(H),inverse(G)
    a,b = inverse(L-H),inverse(L-G)
    bsc_bound = binary(x*(1-y)+(1-x)*y)
    psc_bound = H+G-L+binary(a*(1-b)+(1-a)*b)
    low = H+G <= L
    best,wrong = (bsc_bound,psc_bound) if low else (psc_bound,bsc_bound)
    assert Z >= best-1e-9, (H,G,Z,best)
    return low, Z-best, Z-wrong


def point(s):
    u,v,w = moments(s)
    p = 8*k(s)
    d,e = u-v,v-w
    assert abs(p-1-4*u-2*v-w)<1e-9
    for q,r,t in [(p,d,e),(8/p,2*e/p,4*d/p)]:
        a = (q-1+3*r+t)/7
        b = a-r-t
        assert 2*a*a+a*r <= 2*b+1e-9
        x = sqrt(8+q)-3
        assert t+(8+19*x)/(12+4*x)*r <= x*(1-x)+1e-9
    return p,d,e


def corner():
    # Basic u^2 <= w in each of the two pictures does not suffice.
    p = sqrt(8)
    d,e = .088,.124
    def weaker(q,r,t):
        u=(q-1+3*r+t)/7
        v=u-r
        w=v-t
        return u,v,w
    for q,r,t in [(p,d,e),(8/p,2*e/p,4*d/p)]:
        u,v,w = weaker(q,r,t)
        assert 1>=u>=v>=w>=u*u
        assert 2*u*u+u*r > 2*w
    E = (sqrt(8+p)-3)*(4-sqrt(8+p))
    assert 12*d*d+8*d*e+6*e*e > 6*E*E
    print("weaker scalar relaxation admits a spurious violating point")


def main():
    rows = []
    for i in range(400):
        s = source(3+i%3, i%3==0, [.5,.2,.9][i%3])
        t = source(3+i%2, i%4==0, [.5,.99,.75,.2][i%4])
        if i%5==1:
            # Reduce distinguishability while retaining noncommutation.
            a,b=s
            c,d=t
            s,t=(.65*a+.35*b,.35*a+.65*b),(.65*c+.35*d,.35*c+.65*d)
        rows.append(check(s,t))
        point(s)
        point(t)
    assert min(r[1] for r in rows)>0
    n = sum(r[0] for r in rows)
    assert 0 < n < len(rows)
    print("strict pairs BSC/PSC",n,len(rows)-n,"min entropy slack",min(r[1] for r in rows))
    for channel in [bsc,pure]:
        cases=[]
        for i in range(1,21):
            for j in range(1,21):
                p,q = i/40,j/40
                if binary(p)+binary(q) > L+1e-12:
                    continue
                s,t=channel(p),channel(q)
                expected=binary(p) if channel is bsc else L-binary(p)
                assert abs(entropy(s,True)-expected)<1e-9
                cases.append(check(s,t,True))
        assert max(abs(r[1]) for r in cases)<1e-9
        assert min(r[2] for r in cases)<-1e-4
        print(channel.__name__,len(cases),"max equality error",max(abs(r[1]) for r in cases),
              "wrong-branch minimum",min(r[2] for r in cases))
    corner()
    p = xor(pure(1/40),pure(1/40))
    err = abs(entropy(p)-entropy(p,True))
    assert err>1e-4
    print('rejected cutoff on tiny positive eigenvalue; entropy error',err)


if __name__ == "__main__":
    main()
