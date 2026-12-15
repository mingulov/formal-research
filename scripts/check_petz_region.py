"""Direct matrix controls for the attainable-region construction.

Given a target entropy triple, numerically invert the path using
a sign-changing bracket. Only the scalar inversion uses the path
formula. Verify on the actual 3-by-2 side registers in both pictures.
Finite NumPy controls (optional mpmath for near-parallel cases); the Lean proofs do not use this script.
"""
from math import exp, log, sqrt

import numpy as np

from check_petz import bec, binary, cnot, cq, down, inverse, untilt
from check_petz_sharp import L, up
from check_renyi_four import mulpower, source, tr, xor


def z(t,m):
    return t**m+(1-t)**m


def switched(r,s):
    return r*(1-s)+(1-r)*s


def qubit(t,m,phase,petz):
    # Compute the two pictures independently, without a rank cutoff.
    x,y = t,1-t
    if phase != petz:
        x,y = x**m/z(t,m),y**m/z(t,m)
    if not phase:
        return np.diag([y,x])/2,np.diag([x,y])/2
    return tuple(np.outer(v,v)/2 for v in ([sqrt(y),sqrt(x)],[sqrt(y),-sqrt(x)]))


def flag(pair,w):
    out = []
    for p in pair:
        M = np.zeros((3,3))
        M[:2,:2] = w*p
        M[2,2] = (1-w)/2
        out.append(M)
    return tuple(out)


def diagonal_down(pair,m):
    # The constructed marginals are diagonal. Preserve every positive
    # eigenvalue even when a powered probability is exceptionally small.
    p,q = pair
    d = (p+q).diagonal()
    assert np.allclose(p+q,np.diag(d),atol=2e-15,rtol=0) and min(d)>=0
    W = np.zeros_like(d)
    W[d>0] = d[d>0]**((1-m)/(2*m))
    A = np.diag(W)
    return log(sum(tr(np.linalg.matrix_power(A@p@A,m)) for p in pair))/(1-m)


def endpoints(H,G,m,phase):
    x,y = [inverse(L-t if phase else t,m) for t in (H,G)]
    low = H+G-bec(H,G,m)
    high = (L if phase else H+G)-binary(switched(x,y),m)
    assert low<=high+2e-13
    return x,y,low,high


def recover(H,G,J,m,phase):
    x,s,low,upper = endpoints(H,G,m,phase)
    assert low-2e-10<=J<=upper+2e-10,(m,H,G,J,low,upper)
    A,B,D = exp((m-1)*H),exp((m-1)*G),2**(m-1)
    def step(t):
        # t=0 is perfect information; t=1 is the target arc endpoint.
        r = (1-t)/2+t*x if phase else t*x
        U = D*z(r,m) if phase else 1/z(r,m)
        V = z(switched(r,s),m)*(D if phase else U*B)
        w = 1. if t==1 or H>=L-1e-14 else (D-A)/(D-U)
        assert -1e-10<=w<=1+1e-10
        w = max(0.,min(1.,w))
        return log(w*V+(1-w)*B)/(m-1),r,w,U
    if J>=upper-1e-13 or H>=L-1e-14:
        t = 1.
    elif J<=low+1e-13:
        t = 0.
    else:
        a,b = 0.,1.
        assert step(a)[0]<=J and J<=step(b)[0]
        for _ in range(56):
            t = (a+b)/2
            if step(t)[0]<J:
                a = t
            else:
                b = t
    _,r,w,U = step(t)
    v = max(0.,min(1.,w*U/A))
    p = flag(qubit(r,m,phase,True),w)
    q = qubit(s,m,phase,True)
    f = flag(qubit(r,m,phase,False),v)
    g = qubit(s,m,phase,False)
    errors = [abs(tr(T)-.5) for T in (*p,*q,*f,*g)]
    errors += [abs(up(cq(*p),m)-H),abs(up(cq(*q),m)-G),abs(up(cnot(p,q),m)-J),
               abs(diagonal_down(f,m)-H),abs(diagonal_down(g,m)-G),
               abs(diagonal_down(xor(f,g),m)-(H+G-J))]
    assert max(errors)<2e-8,(m,phase,H,G,J,t,w,r,s,errors)
    return max(errors)


def cubic(a,b):
    return np.linalg.norm(a@a@b-a@b@b)


def doubled(p,q):
    # Independent square-root block test on the down normalization.
    W = mulpower(p+q,-5/12)
    a,b = 2*W@p@W,2*W@q@W
    X = mulpower(a,.5)@mulpower(b,.5)
    return np.linalg.norm(a@X-X@b)


def sectors(x,y,swap=False):
    # Distinct weights on two nonorthogonal pairs of pure rays.
    a,b = np.diag([1.,0.]),np.diag([1.,0.])
    c,d = [np.outer([np.cos(t),np.sin(t)],[np.cos(t),np.sin(t)]) for t in [x,y]]
    return cq(.13*a,.37*b),cq(.37*c,.13*d) if swap else cq(.13*c,.37*d)


def unstable():
    # Keep two original near-parallel cases separate. A floating
    # eigencut can remove a genuine mode; whitening can also create
    # small negative eigenvalues on a known PSD matrix.
    p,q = untilt(sectors(.21,.98),6)
    d = np.linalg.eigvalsh(p+q)[0]
    assert 0<d<2e-12
    a,b = untilt(sectors(.45,.82),6)
    W = mulpower(a+b,-5/12)
    print("near-parallel: smallest positive mode",d,
          "second pair minimum computed branch eigenvalue",np.linalg.eigvalsh(2*W@b@W)[0])


def high_precision():
    # Independent 75-digit verification on the first 2D sector of
    # each ill-conditioned pair. The factor common to both matrices
    # cancels from the zero/nonzero commutator test.
    import mpmath as mp
    mp.mp.dps = 75
    def pd_power(X,e):
        d,V = mp.eigsy((X+X.T)/2)
        assert d[0]>0
        return V*mp.diag([x**e for x in d])*V.T
    pos,neg = [],[]
    for x in (mp.mpf(".21"),mp.mpf(".45")):
        for switched_weight in (False,True):
            v = mp.matrix([1,0])
            w = mp.matrix([mp.cos(x),mp.sin(x)])
            X = mp.root(mp.mpf(".13"),6)*v*v.T
            Y = mp.root(mp.mpf(".37" if switched_weight else ".13"),6)*w*w.T
            T = pd_power(X+Y,mp.mpf("2.5"))
            P,Q = T*X*T,T*Y*T
            W = pd_power(P+Q,-mp.mpf(5)/12)
            U,V = W*P*W,W*Q*W
            # Rank-one square roots are normalized by their trace.
            R = U*V/mp.sqrt((U[0,0]+U[1,1])*(V[0,0]+V[1,1]))
            residual = mp.norm(U*R-R*V)
            assert max(mp.norm(U-X),mp.norm(V-Y))<mp.mpf("1e-60")
            (neg if switched_weight else pos).append(residual)
    assert max(pos)<mp.mpf("1e-60") and min(neg)>mp.mpf("0.001")
    print("75-digit aligned residual",float(max(pos)),"swapped-weight minimum",float(min(neg)))


def main():
    for m in (2,3,4,5,6,7,9,12):
        rows = []
        for phase in (False,True):
            for H in (0.,.20*L,.53*L,.79*L,L):
                for G in (0.,.21*L,.47*L,.80*L,L):
                    _,_,a,b = endpoints(H,G,m,phase)
                    for w in (0.,.1,.4,.7,1.):
                        rows.append(recover(H,G,a+w*(b-a),m,phase))
        print(m,"both arcs",len(rows),"max six-entropy and fairness error",max(rows))
    for m in (4,5):
        rows = []
        for j in range(100):
            s = source(3+j%2,False,(.5,.18,.82)[j%3])
            t = source(2+j%3,False,(.74,.26)[j%2])
            H,G = [up(cq(*x),m) for x in (s,t)]
            rows.append(recover(H,G,up(cnot(s,t),m),m,H+G>L))
            H,G = [down(x,m) for x in (s,t)]
            rows.append(recover(H,G,H+G-down(xor(s,t),m),m,H+G>L))
        print(m,"arbitrary complex pairs compressed",len(rows),"max error",max(rows))
    rows = []
    for j in range(50):
        s = source(3,False,.21+.01*j)
        for t,phase in ((sectors(.81+.01*j,1.30-.01*j),True),
                        ((np.diag([.26,.14]),np.diag([.11,.49])),False)):
            H,G = [up(cq(*x),6) for x in (s,t)]
            J = up(cnot(s,t),6)
            rows.append(recover(H,G,J,6,phase))
            a,b = t
            assert np.linalg.norm(a@b-b@a)>1e-4 if phase else np.linalg.norm(a@b-b@a)<1e-14
            assert (cubic(a,b)<1e-12)==phase
            assert (doubled(*untilt(t,6))<1e-8)==phase
        bad = sectors(.81+.01*j,1.30-.01*j,True)
        assert cubic(*bad)>1e-4 and doubled(*untilt(bad,6))>1e-4
    print(6,"one restricted side compressed",len(rows),"max error",max(rows))
    print("50 distinct-scale noncommuting cubic pairs; 50 swapped-weight controls rejected")


if __name__ == "__main__":
    import sys
    main()
    unstable()
    if '--high-precision' in sys.argv:
        high_precision()
