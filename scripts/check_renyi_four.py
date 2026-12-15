"""Direct complex-matrix controls for HGT V.6 at order four.

Not a Lean dependency. NumPy only. Input blocks need not commute.
The XOR blocks are constructed directly before whitening the joint
state; no multiplicativity is assumed by the entropy evaluator.
"""
from math import exp, log
import numpy as np

rng = np.random.default_rng(4117603)


def raw(n, rank):
    a = rng.normal(size=(n,rank)) + 1j*rng.normal(size=(n,rank))
    g = a@a.conj().T
    return g/g.trace().real


def source(n, singular=False, prior=.5):
    r = 1 if singular else n
    return prior*raw(n,r), (1-prior)*raw(n,r)


def erasure(t):
    return np.diag([t/2, 0, (1-t)/2, 0]), np.diag([0, t/2, (1-t)/2, 0])


def mulpower(m, t):
    e,U = np.linalg.eigh(m)
    assert e[0] >= -2e-12
    z = np.zeros_like(e)
    good = e > 2e-12
    z[good] = e[good]**t
    return (U*z)@U.conj().T


def tr(z):
    t = np.trace(z)
    assert abs(t.imag) < 1e-10
    return t.real


def xor(s, t):
    a,b = s
    c,d = t
    return np.kron(a,c)+np.kron(b,d), np.kron(a,d)+np.kron(b,c)


def k(s):
    p,q = s
    z = np.zeros_like(p)
    T = np.block([[p,z],[z,q]])
    assert abs(tr(T)-1) < 1e-12
    W = np.kron(np.eye(2), mulpower(p+q,-3/8))
    # Eigenvalues of the full sandwiched block, not a trace-word formula.
    return float((np.linalg.eigvalsh(W@T@W)**4).sum())


def moments(s):
    p,q = s
    A = mulpower(p+q,1/4)
    W = mulpower(p+q,-3/8)
    B = W@(p-q)@W
    u,v,w = tr(A@A@B@B),tr(A@B@A@B),tr(B@B@B@B)
    assert min(u-v,v-w,w) > -2e-10
    assert abs(np.linalg.norm(A@B-B@A)**2-2*(u-v)) < 2e-10
    return u,v,w


def check(s,t):
    a,b,c = k(s),k(t),k(xor(s,t))
    h1,h2,h12 = (-log(x)/3 for x in (a,b,c))
    factor = .125+(.125-exp(-3*h1))*(.125-exp(-3*h2))/.875
    u,v,w = moments(s)
    U,V,W = moments(t)
    gap = (8*(u-v)*(U-V) + 4*(u-w)*(U-W) + 2*(v-w)*(V-W))/56
    assert abs(c-factor-gap) < 1e-9
    assert h12 <= -log(factor)/3+1e-9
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
    # Replacing the cyclic word ABAB by AABB is not valid.
    s = source(4)
    u,v,w = moments(s)
    wrong = abs((1+6*u+w)/8-k(s))
    assert wrong > 1e-6
    print("rejected commuting expansion; error", wrong)


if __name__ == "__main__":
    main()
