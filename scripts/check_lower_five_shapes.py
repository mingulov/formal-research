"""Independent equality and near-miss controls for HGT V.5, order five.

The same shape can occur in more than a single two-dimensional
model. Construct rotated direct sums, then test the two matrix
criteria and actual entropy, including both sides of the seam.
"""
from itertools import product
from math import log, sqrt

import numpy as np

from check_lower_five import L, binary, bsc, check, entropy, inverse, pure
from check_renyi_four import erasure, mulpower, source, xor
from check_renyi_five import k


rng = np.random.default_rng(726417)
rotations = []


def direct(s, t, weight=.37):
    def block(a,b):
        z = np.zeros((a.shape[0],b.shape[0]))
        return np.block([[weight*a,z],[z.T,(1-weight)*b]])
    return tuple(block(a,b) for a,b in zip(s,t))


def rotate(s):
    n = len(s[0])
    x = rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    u,_ = np.linalg.qr(x)
    rotations.append(u)
    return tuple(u@a@u.conj().T for a in s)


def balanced(a,b,x):
    return max(np.linalg.norm(a@b-b@a),np.linalg.norm(b@b-x*(a@a))) < 1e-8


def shapes(s):
    p,q = s
    v = 16*k(s)
    m = p+q
    h = mulpower(m,-2/5)
    a = h@m@h
    b = h@(p-q)@h
    z = np.zeros_like(m)
    x,y = mulpower(a+b,.5),mulpower(a-b,.5)
    total = np.block([[a+b,z],[z,a-b]])
    bias = np.block([[z,x@y],[y@x,z]])
    return balanced(m,p-q,sqrt((4+v)/5)-1),balanced(total,bias,sqrt((4+16/v)/5)-1)


def slack_factored(s,t):
    # For nearly rank-deficient marginals the tensor eigenproblem
    # can amplify roundoff. Factor the normalizer, not the output.
    W=np.kron(mulpower(sum(s),-2/5),mulpower(sum(t),-2/5))
    v=sum(float((np.linalg.eigvalsh(W@x@W)**5).sum()) for x in xor(s,t))
    H,G=entropy(s),entropy(t)
    h,g=(H,G) if H+G<=L else (L-H,L-G)
    a,b=inverse(h),inverse(g)
    target=max(0,H+G-L)+binary(a*(1-b)+(1-a)*b)
    return -log(v)/4-target


def high_precision():
    # Optional independent fallback, direct diagonalization of the
    # full joint marginal. No tensor simplification of the power.
    from mpmath import mp
    with mp.workdps(55):
        # Reconstruct the intended case rather than treating
        # floating-point nearly-Hermitian matrices as exact states.
        U=mp.qr(mp.matrix(rotations[3].tolist()))[0]
        V=mp.qr(mp.matrix(rotations[4].tolist()))[0]
        r=mp.mpf('.11')
        a,b=r**5,(1-r)**5
        a,b=mp.sqrt(a/(a+b)),mp.sqrt(b/(a+b))
        blocks=[]
        for sign in [1,-1]:
            psi=mp.matrix([a,sign*b])
            p=psi*psi.H/2
            q=mp.matrix(4)
            q[:2,:2]=mp.mpf('.37')*p
            q[2:,2:]=mp.mpf('.63')*U*p*U.H
            blocks.append(V*q*V.H)
        def H(blocks):
            a,b=blocks
            d,u=mp.eighe(a+b)
            assert min(d)>0
            W=u*mp.diag([x**(-mp.mpf(2)/5) for x in d])*u.H
            M=(W*a*W)**5+(W*b*W)**5
            return -mp.log(mp.re(sum(M[i,i] for i in range(M.rows))))/4
        def kron(a,b):
            n=a.rows
            M=mp.matrix(n*n)
            for i,j in product(range(n*n),repeat=2):
                M[i,j]=a[i//n,j//n]*b[i%n,j%n]
            return M
        a,b=blocks
        joint=H([kron(a,a)+kron(b,b),kron(a,b)+kron(b,a)])
        T=mp.log(2)-H(blocks)
        l,r=mp.mpf(0),mp.mpf('.5')
        h=lambda x: -mp.log(x**5+(1-x)**5)/4
        for _ in range(170):
            m=(l+r)/2
            if h(m)<T:
                l=m
            else:
                r=m
        return float(joint-(2*H(blocks)-mp.log(2)+h(2*m*(1-m))))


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
        slack=slack_factored(s,t)
        (tight if pred else strict).append(slack)
    assert max(map(abs,tight))<1e-9
    assert min(strict)>1e-9
    print(len(tight),"equality pairs; max error",max(map(abs,tight)))
    print(len(strict),"non-equality pairs; minimum strict slack",min(strict))
    print("mixed-family seam minimum",min(seam))
    # Negative numerical control: a direct eigensolve of the
    # 16-dimensional joint marginal lost ~1.5e-9 nats on one
    # LAPACK build. Report this, don't require failure elsewhere.
    s=cases[4]
    joint=entropy(xor(s,s))
    target=2*entropy(s)-L+binary(2*.11*(1-.11))
    print("conditioned joint eigensolve discrepancy",joint-target)
    print("factorized normalizer discrepancy",slack_factored(s,s))
    import sys
    if "--high-precision" in sys.argv:
        value=high_precision()
        print("55-digit direct discrepancy",value)
        assert abs(value)<1e-40


if __name__ == "__main__":
    main()
