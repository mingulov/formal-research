"""Direct complex-matrix controls for HGT V.6 at order six.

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
    W = np.kron(np.eye(2), mulpower(p+q,-5/12))
    # Eigenvalues of the full sandwiched block, not a trace-word formula.
    return float((np.linalg.eigvalsh(W@T@W)**6).sum())


# Rows of the positive certificate in SixthCovariance.
C = np.array([[1368,873,477,486,456,1098],
              [873,978,372,546,291,903],
              [477,372,1878,1254,159,2247],
              [486,546,1254,2022,162,2346],
              [456,291,159,162,927,366],
              [1098,903,2247,2346,366,4203]])
D = np.array([[0,0,0,0,0,1,-1],
              [1,0,0,-2,0,0,1],
              [1,-2,1,0,0,0,0],
              [0,0,0,1,-2,1,0],
              [0,1,1,0,-1,-1,0],
              [0,1,-1,0,1,-1,0]])
W = np.array([6,6,3,6,6,3,1])
h = np.array([1,0,0,0,0,0,-1])


def certificate():
    # Small signed integers throughout. No floating point here.
    assert C.min() > 0
    assert np.array_equal(D.T@C@D + 150*np.outer(h,h),
                          25*(31*np.diag(W)-np.outer(W,W)))
    assert np.array_equal(np.array([6,1,4,2,2,6])@D, 5*h)


def words(a,b):
    return np.array([tr(a@a@a@a@b@b), tr(a@a@a@b@a@b), tr(a@a@b@a@a@b),
                     tr(a@a@b@b@b@b), tr(a@b@a@b@b@b), tr(a@b@b@a@b@b),
                     tr(b@b@b@b@b@b)])


def obstruction():
    # A and A±B are PSD by 2x2 principal minors; the raw traces
    # scale by a common factor when normalizing Tr A^6 = 1.
    def sample(a,b):
        for m in [a,a+b,a-b]:
            assert m[0,0] >= 0 and m[1,1] >= 0
            assert m[0,0]*m[1,1] >= m[0,1]**2
        u,v,w,x,y,z,q = words(a,b)
        return w-x,y-z

    a = np.diag([2,4])
    b = np.array([[0,2],[2,0]])
    r = sample(a,b)
    # Ratio 7/5 (off-diagonal B entry vs smaller A entry),
    # greater than the crossing and less than sqrt(2).
    t = sample(np.diag([5,10]),np.array([[0,7],[7,0]]))
    p = sample(np.diag([4,6]),np.array([[2,1],[1,2]]))
    assert r[0] > 0 and t[0] < 0 and r[1] < 0 and p[1] > 0
    print("order reversals (W-X,Y-Z)",[tuple(map(int,m)) for m in (r,t,p)])


def moments(s):
    p,q = s
    A = mulpower(p+q,1/6)
    Z = mulpower(p+q,-5/12)
    B = Z@(p-q)@Z
    f = words(A,B)
    assert min(D@f) > -2e-10
    assert abs(k(s) - (1+W@f)/32) < 2e-10
    return f


def check(s,t):
    a,b,c = k(s),k(t),k(xor(s,t))
    h1,h2,h12 = (-log(x)/5 for x in (a,b,c))
    factor = 1/32+(1/32-exp(-5*h1))*(1/32-exp(-5*h2))/(31/32)
    u,v = moments(s),moments(t)
    gap = (150*(h@u)*(h@v) + (D@u)@C@(D@v))/24800
    assert abs(c-factor-gap) < 1e-9
    assert h12 <= -log(factor)/5+1e-9
    return c-factor, abs(c-factor-gap)


def main():
    certificate()
    obstruction()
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


if __name__ == "__main__":
    main()
