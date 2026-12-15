"""Independent direct-state minimum, maximum and iff checks for Petz CNOT.

NumPy only. These tests are not Lean dependencies. Matrix tests use
the original two roots, not the inverse-channel construction.
"""
from math import exp, log, sqrt

import numpy as np

from check_renyi_four import erasure, mulpower, source
from check_petz import bec, binary, cnot, cq, inverse, up as cutoff_up

L = log(2)


def up(T,m):
    # Preserve all positive eigenvalues for genuinely diagonal inputs.
    d = T.diagonal().real
    if np.count_nonzero(T-np.diag(d)):
        return cutoff_up(T,m)
    n = len(d)//2
    return log(float(sum((d[:n]**(1/m)+d[n:]**(1/m))**m)))/(m-1)


def eso(H,m):
    common = (exp((m-1)*H)-1)/(2**m-2)
    return erasure(max(0.,1-2*common))


def direct(H,m):
    r = inverse(H,m)
    t = r**m/(r**m+(1-r)**m)
    return np.diag([1-t,t])*.5, np.diag([t,1-t])*.5


def dual(H,m):
    r = inverse(L-H,m)
    a,b = sqrt(1-r),sqrt(r)
    return np.outer([a,b],[a,b])*.5, np.outer([a,-b],[a,-b])*.5


def balanced(A,B,t):
    return max(np.linalg.norm(A@B-B@A),np.linalg.norm(B@B-t*A@A))<1e-8


def shapes(s,m):
    p,q = (mulpower(x,1/m) for x in s)
    k = np.linalg.matrix_power(p+q,m).trace().real
    x,y = p*k**(-1/m),q*k**(-1/m)
    # Invert the price in the proved interval; at six this is cubic.
    def pick(z):
        return (1-2*inverse(L-log(z)/(m-1),m))**2
    U,V = mulpower(2*x,.5),mulpower(2*y,.5)
    z = np.zeros_like(U)
    off = np.block([[z,U@V],[V@U,z]])
    return (balanced(x+y,x-y,pick(2**(m-1)/k)),
            balanced(cq(2*x,2*y),off,pick(k)))


def lower(s,t,m):
    H,G,J = up(cq(*s),m),up(cq(*t),m),up(cnot(s,t),m)
    return J-H-G+bec(H,G,m)


def upper(s,t,m):
    H,G = up(cq(*s),m),up(cq(*t),m)
    a,b = shapes(s,m)
    c,d = shapes(t,m)
    edge = min(H,G,L-H,L-G)<1e-9
    tight = edge or (H+G<=L+1e-9 and a and c) or (H+G>=L-1e-9 and b and d)
    low = H+G<=L
    p,q = [inverse(x if low else L-x,m) for x in [H,G]]
    target = (H+G if low else L)-binary(p*(1-q)+(1-p)*q,m)
    gap = target-up(cnot(s,t),m)
    assert gap >= -1e-9 and tight==(abs(gap)<1e-9), (m,H,G,tight,gap,a,b,c,d)
    return tight,gap


def main():
    grid = np.linspace(0,L,13)
    for m in (4,5,6,7):
        states = [eso(H,m) for H in grid]
        assert max(abs(up(cq(*s),m)-H) for s,H in zip(states,grid))<1e-10
        minima = [lower(s,t,m) for s in states for t in states]
        minima += [lower(s,source(3),m) for s in states]
        small = [lower(s,direct(G,m),m) for s in states for G in grid]
        assert max(abs(e) for e in small)<1e-9
        print(m,"qutrit x qubit",len(small),"max abs error",max(abs(e) for e in small))
        err = max(abs(e) for e in minima)
        assert err<1e-9
        print(m,"erasure equalities",len(minima),"max abs error",err)
        if m not in (4,5,6):
            continue
        qubits = [f(H,m) for f in (direct,dual) for H in grid]
        assert max(abs(up(cq(*s),m)-H)
                   for s,H in zip(qubits,list(grid)*2))<1e-9
        assert max(abs(p.trace()-.5) for s in qubits for p in s)<1e-10
        # Reproduce the false fifth-order gap from dropping a true mode.
        if m==5:
            joint = cnot(qubits[1],qubits[1])
            tiny = min(joint.diagonal().real)
            delta = up(joint,m)-cutoff_up(joint,m)
            assert 0<tiny<2e-12 and delta>1e-3
            print("  cutoff negative control, true eigenvalue",tiny,"entropy error",delta)
        all_inputs = qubits+states+[source(3),source(3,False,.23)]
        if m==6:
            # Biased one-dimensional equality witnesses and rotated
            # complex noncommuting qubits outside the real chart.
            unitary = np.array([[1.,1j],[1j,1.]])/sqrt(2)
            for H in grid[3:-3]:
                p,q = direct(H,m)
                biased = 2*p[:1,:1],2*q[:1,:1]
                assert abs(up(cq(*biased),m)-H)<1e-10
                assert abs(biased[0].trace()-.5)>.01
                phase = tuple(unitary@p@unitary.conj().T for p in dual(H,m))
                assert shapes(biased,m)==(True,False)
                assert shapes(phase,m)==(False,True)
                all_inputs.extend((biased,phase))
        rows = [upper(s,t,m) for s in all_inputs for t in all_inputs]
        maxima = [abs(e) for ok,e in rows if ok]
        strict = [e for ok,e in rows if not ok]
        assert len(strict)>0 and len(maxima)>0
        print("  matrix iff: equal",len(maxima),"max abs error",max(maxima),
              "strict",len(strict),"min slack",min(strict))


if __name__ == "__main__":
    main()
