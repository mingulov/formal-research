"""Independent equality and near-miss controls for HGT V.5, order four.

The same shape can occur in more than a single two-dimensional
model. Construct rotated direct sums, then test the two matrix
criteria and actual entropy, including both sides of the seam.
"""
from itertools import product
from math import sqrt

import numpy as np

from check_lower_four import L, binary, bsc, check, entropy, inverse, pure
from check_renyi_four import erasure, k, mulpower, source


rng = np.random.default_rng(726417)


def direct(s, t, weight=.37):
    def block(a,b):
        z = np.zeros((a.shape[0],b.shape[0]))
        return np.block([[weight*a,z],[z.T,(1-weight)*b]])
    return tuple(block(a,b) for a,b in zip(s,t))


def rotate(s):
    n = len(s[0])
    x = rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    u,_ = np.linalg.qr(x)
    return tuple(u@a@u.conj().T for a in s)


def balanced(a,b,x):
    return max(np.linalg.norm(a@b-b@a),np.linalg.norm(b@b-x*(a@a))) < 1e-8


def shapes(s):
    p,q = s
    v = 8*k(s)
    m = p+q
    h = mulpower(m,-3/8)
    a = h@m@h
    b = h@(p-q)@h
    z = np.zeros_like(m)
    x,y = mulpower(a+b,.5),mulpower(a-b,.5)
    total = np.block([[a+b,z],[z,a-b]])
    bias = np.block([[z,x@y],[y@x,z]])
    return balanced(m,p-q,sqrt(8+v)-3),balanced(total,bias,sqrt(8+8/v)-3)


def main():
    cases = []
    for r in (.11,.19,.27,.39):
        for ch,expected in [(bsc,(True,False)),(pure,(False,True))]:
            s = ch(r)
            noisy = rotate(direct(s,rotate(s)))
            assert shapes(s)==expected
            assert shapes(noisy)==expected
            assert abs(entropy(noisy)-entropy(s))<1e-10
            cases.extend([s,noisy])
            broken = rotate(direct(s,ch(r+.03)))
            assert shapes(broken)==(False,False)
            cases.append(broken)

    cases.extend([erasure(.2),erasure(.8),source(3),source(3,True,.15)])
    # Nonuniform priors: constant absolute posterior bias.
    for r in (.18,.29):
        coin = (np.array([[1.-r]]),np.array([[r]]))
        assert shapes(coin)==(True,False)
        cases.append(coin)

    # Same input entropy admits both extremal families. Crossed
    # families at the threshold need not attain either bound.
    seam = []
    for r in (.13,.21,.33):
        a,b = bsc(r),pure(r)
        t = inverse(L-binary(r))
        c,d = bsc(t),pure(t)
        for x,y in [(a,c),(b,d)]:
            assert abs(entropy(x)+entropy(y)-L) < 1e-10
            assert abs(check(x,y)[1]) < 1e-10
        assert abs(entropy(a)+entropy(b)-L)<1e-10
        seam.append(check(a,b)[1])
    assert min(seam)>1e-5

    endpoints = [rotate(erasure(0)),rotate(erasure(1))]
    cases.extend(endpoints)
    specs = [(s,entropy(s),*shapes(s)) for s in cases]
    tight,strict=[],[]
    for (s,h,b,p),(t,g,c,q) in product(specs,repeat=2):
        edge = min(h,L-h,g,L-g)<1e-9
        pred = edge or (b and c and h+g<=L+1e-10) or (p and q and h+g>=L-1e-10)
        slack=check(s,t)[1]
        (tight if pred else strict).append(slack)
    assert max(map(abs,tight))<1e-9
    assert min(strict)>1e-9
    print(len(tight),"equality pairs; max error",max(map(abs,tight)))
    print(len(strict),"non-equality pairs; minimum strict slack",min(strict))
    print("mixed-family seam minimum",min(seam))


if __name__ == "__main__":
    main()
