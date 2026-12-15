"""Direct CNOT block checks for reciprocal-order Petz entropy.

Uses NumPy only. Finite tests, not a Lean dependency. Evaluate the
full matrix power before tracing out the bit under examination.
"""
from fractions import Fraction
from math import exp, log

import numpy as np

from check_renyi_four import erasure, mulpower, source, tr, xor


def cq(p,q):
    z = np.zeros_like(p)
    return np.block([[p,z],[z,q]])


def cnot(s,t):
    p,q = s
    r,u = t
    return cq(cq(np.kron(p,r), np.kron(q,r)),
              cq(np.kron(q,u), np.kron(p,u)))


def up(T,m):
    assert abs(tr(T)-1)<1e-10
    R = mulpower(T,1/m)
    n = len(T)//2
    W = R[:n,:n]+R[n:,n:]
    return log(tr(np.linalg.matrix_power(W,m)))/(m-1)


def down(s,m):
    p,q = s
    W = mulpower(p+q,(1-m)/(2*m))
    A = cq(W,W)@cq(p,q)@cq(W,W)
    return log(tr(np.linalg.matrix_power(A,m)))/(1-m)


def untilt(s,m):
    p,q = [mulpower(x,1/m) for x in s]
    W = mulpower(p+q,(m-1)/2)
    a,b = W@p@W,W@q@W
    c = tr(a+b)
    return a/c,b/c


def tilt(s,m):
    p,q = s
    W = mulpower(p+q,(1-m)/(2*m))
    a,b = [np.linalg.matrix_power(W@x@W,m) for x in [p,q]]
    c = tr(a+b)
    return a/c,b/c


def bec(H,G,m):
    a,b = exp((1-m)*H),exp((1-m)*G)
    d = 2**(1-m)
    return log((a-d)*(b-d)/(1-d)+d)/(1-m)


def binary(t,m):
    return log(t**m+(1-t)**m)/(1-m)


def inverse(H,m):
    a,b = 0.,.5
    for _ in range(60):
        x = (a+b)/2
        if binary(x,m)<H:
            a = x
        else:
            b = x
    return (a+b)/2


def upper_gap(s,t,m):
    L = log(2)
    H,G,J = [up(cq(*x),m) for x in [s,t]]+[up(cnot(s,t),m)]
    low = H+G<=L
    a,b = [inverse(x if low else L-x,m) for x in [H,G]]
    target = (H+G if low else L)-binary(a*(1-b)+(1-a)*b,m)
    return low,target-J


def check(s,t,m):
    H,G,Z = [up(cq(*x),m) for x in [s,t]]+[up(cnot(s,t),m)]
    u,v = untilt(s,m),untilt(t,m)
    err = max(np.linalg.norm(x-y) for a,b in [(u,s),(v,t)]
              for x,y in zip(tilt(a,m),b))
    e = max(err,abs(H-down(u,m)),abs(G-down(v,m)),
            abs(H+G-Z-down(xor(u,v),m)))
    slack = Z-H-G+bec(H,G,m)
    assert e < 1e-8 and slack >= -1e-8, (e,slack)
    return e,slack


def pure(overlap):
    # A fair noncommuting pair with controlled overlap and diagonal sum.
    a,b = np.sqrt((1+overlap)/2),1j*np.sqrt((1-overlap)/2)
    return tuple(.5*np.outer(v,np.conjugate(v)) for v in ([a,b],[a,-b]))


def main():
    # The paper's (V.8) changes the two traces in this example.
    a,b = Fraction(1,2),Fraction(1,4)
    for m in (4,5,6,7):
        x,y = np.diag([.5,0]),np.diag([.25,.25])
        v = tr(tilt((x,y),m)[0])
        t0,t1 = a**m*(a+b)**(1-m), b**m*(a+b)**(1-m)+b
        exact = t0/(t0+t1)
        assert abs(v-float(exact))<1e-12
        assert abs(v-.5)>1e-2
        if m==4:
            assert exact == Fraction(4,11)
        cases = [(source(2+i%3,False,[.5,.87,.13][i%3]),
                  source(2+i%2,False,[.25,.5][i%2])) for i in range(90)]
        cases += [(pure(.05+.03*i),pure(.07+.04*j)) for i in range(10) for j in range(6)]
        rows = [check(s,t,m) for s,t in cases]
        tight = [check(erasure(i/20),t,m) for i in range(21) for _,t in cases[:3]]
        print(m,"direct pairs",len(rows),"erasure controls",len(tight),
              "max chain/roundtrip error",max(x for x,_ in rows+tight),
              "min BEC slack",min(y for _,y in rows),
              "max erasure abs error",max(abs(y) for _,y in tight),
              "new first prior",exact)
        assert max(abs(y) for _,y in tight)<1e-8
        if m in (4,5):
            bounds = [upper_gap(s,t,m) for s,t in cases]
            assert min(z for _,z in bounds)>-1e-8
            print("  upper: low/high",sum(i for i,_ in bounds),
                  sum(not i for i,_ in bounds),"min slack",min(z for _,z in bounds))


if __name__ == "__main__":
    main()
