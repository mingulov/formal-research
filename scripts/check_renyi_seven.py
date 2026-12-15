"""Direct complex-matrix controls for HGT V.6 at order seven.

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
    W = np.kron(np.eye(2), mulpower(p+q,-3/7))
    # Eigenvalues of the full sandwiched block, not a trace-word formula.
    return float((np.linalg.eigvalsh(W@T@W)**7).sum())


C = np.array([[112,144,16,160,96,48,0],
              [144,288,0,0,0,0,0],
              [16,0,38,38,30,24,2],
              [160,0,38,902,462,312,146],
              [96,0,30,462,270,144,66],
              [48,0,24,312,144,216,96],
              [0,0,2,146,66,96,94]])
D = np.array([[1,-2,1,0,0,0,0,0],
              [0,1,-1,0,0,0,0,0],
              [0,0,0,1,-2,0,1,0],
              [0,0,0,1,0,-1,0,0],
              [0,1,0,-2,0,1,0,0],
              [0,0,0,0,0,1,-1,0],
              [0,0,0,0,0,0,1,-1]])
weights = np.array([1,1,1,1,2,1,1,1])
h = np.array([0,1,0,0,-2,0,0,1])
t = np.array([1,0,0,0,0,0,1])


def certificate():
    # Entrywise nonnegative real block; opposite phases handle Im.
    assert C.min() >= 0
    lhs = D.T@(C+16*np.outer(t,t))@D + 18*np.outer(h,h)
    rhs = 16*(9*np.diag(weights) - np.outer(weights,weights))
    assert np.array_equal(lhs,rhs)


def words(a,b):
    e = np.trace(a@a@b@a@b@b@b)
    f = np.trace(a@a@b@b@b@a@b)
    assert abs(e.conjugate()-f) < 1e-10
    v = [tr(a@a@a@a@a@b@b), tr(a@a@a@a@b@a@b), tr(a@a@a@b@a@a@b),
         tr(a@a@a@b@b@b@b), e.real, tr(a@a@b@b@a@b@b),
         tr(a@b@a@b@a@b@b), tr(a@b@b@b@b@b@b)]
    return np.array(v),e.imag


def obstruction():
    a = np.diag([4,5,6])
    b = np.array([[1,1,1j],[1,0,1],[-1j,1,0]])
    # Strict diagonal dominance of A±B. These Gaussian-integer
    # products are small enough to be exact even in binary64.
    for m in [a+b,a-b]:
        assert np.all(2*m.diagonal().real > abs(m).sum(axis=1))
    v,i = words(a,b)
    assert (v[4],i) == (2990,2)
    product,_ = words(np.kron(a,a),np.kron(b,b))
    assert product[4] == 2990**2-4
    print("chiral word",complex(v[4],i),"imaginary omission error",int(v[4]**2-product[4]))


def moments(s):
    p,q = s
    A = mulpower(p+q,1/7)
    Z = mulpower(p+q,-3/7)
    B = Z@(p-q)@Z
    f,i = words(A,B)
    assert min(D@f) > -2e-10 and h@f >= 4*abs(i)-2e-10
    assert abs(k(s) - (1+7*weights@f)/64) < 2e-10
    U = B@B@B-A@B@A
    V = B@A@A-A@B@A
    for sign in (1,-1):
        X = U + sign*1j*V
        assert abs(tr(X.conj().T@A@X) - h@f - sign*4*i) < 2e-10
    return D@f,h@f+4*i,h@f-4*i


def check(s,y):
    a,b,c = k(s),k(y),k(xor(s,y))
    h1,h2,h12 = (-log(x)/6 for x in (a,b,c))
    factor = 1/64+(1/64-exp(-6*h1))*(1/64-exp(-6*h2))/(63/64)
    u,p,q = moments(s)
    v,r,z = moments(y)
    gap = 7*(16*(t@u)*(t@v)+u@C@v+9*(p*z+q*r))/9216
    assert abs(c-factor-gap) < 1e-9
    assert h12 <= -log(factor)/6+1e-9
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
