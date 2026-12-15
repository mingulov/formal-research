"""Direct complex-matrix controls for HGT V.6 at order five.

Not a Lean dependency. NumPy only. Input blocks need not commute.
The XOR blocks are constructed directly before whitening the joint
state; no multiplicativity is assumed by the entropy evaluator.
"""
from math import exp, log
import numpy as np

from check_renyi_four import erasure, mulpower, source, tr, xor


def k(s):
    p,q = s
    z = np.zeros_like(p)
    T = np.block([[p,z],[z,q]])
    assert abs(tr(T)-1) < 1e-12
    W = np.kron(np.eye(2), mulpower(p+q,-2/5))
    # Eigenvalues of the full sandwiched block, not a trace-word formula.
    return float((np.linalg.eigvalsh(W@T@W)**5).sum())


def moments(s):
    p,q = s
    A = mulpower(p+q,1/5)
    W = mulpower(p+q,-2/5)
    B = W@(p-q)@W
    u,v,w = tr(A@A@A@B@B),tr(A@A@B@A@B),tr(A@B@B@B@B)
    assert min(u-v,v-w,w) > -2e-10
    X = A@B-B@A
    assert abs(tr(X.conj().T@A@X) - (u-v)) < 2e-10
    R,S = B@B-B@A, B@B+B@A
    gram = tr(R.conj().T@(A+B)@R) + tr(S.conj().T@(A-B)@S)
    assert abs(gram - 2*(v-w)) < 2e-10
    return u,v,w


def check(s,t):
    a,b,c = k(s),k(t),k(xor(s,t))
    h1,h2,h12 = (-log(x)/4 for x in (a,b,c))
    factor = .0625+(.0625-exp(-4*h1))*(.0625-exp(-4*h2))/.9375
    u,v,w = moments(s)
    U,V,W = moments(t)
    gap = 5*((u-v)*(U-V) + (u-w)*(U-W) + (v-w)*(V-W))/48
    assert abs(c-factor-gap) < 1e-9
    assert h12 <= -log(factor)/4+1e-9
    return c-factor, abs(c-factor-gap)


def main():
    rows = []
    nulls = []
    for i in range(300):
        s = source(3+i % 3, i%3==0, [.5,.2,.9][i%3])
        t = source(3+i % 2, i%4==0, [.5,.5,.75,.2][i%4])
        rows.append(check(s,t))
        nulls.append(check(erasure((i%11)/10),t))
    assert min(d for d,_ in rows) > 0
    assert max(abs(d) for d,_ in nulls) < 1e-9
    print(len(rows), "nonerasure pairs; min K slack", min(d for d,_ in rows))
    print(len(nulls), "erasure pairs; max |K slack|", max(abs(d) for d,_ in nulls))
    print("worst remainder error", max(e for _,e in rows+nulls))
    # Replacing the cyclic word AABAB by AAABB is not valid.
    s = source(4)
    u,v,w = moments(s)
    wrong = abs((1+10*u+5*w)/16-k(s))
    assert wrong > 1e-6
    print("rejected commuting expansion; error", wrong)


if __name__ == "__main__":
    main()
