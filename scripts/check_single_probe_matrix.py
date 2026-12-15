"""Direct complex-matrix controls for the one-extra-reading bound; requires NumPy.

Numerical diagnostics only. No spectral law, lifted states or Lean code
are used. All entropies are computed by diagonalizing literal CQ blocks.
"""
import numpy as np

L = np.log(2.0)


def entropy(x):
    ev = np.linalg.eigvalsh(x)
    assert np.min(ev) >= -1e-12
    e = ev[ev > 0]
    return -e @ np.log(e)


def deficit(a, b):
    z = np.zeros_like(a)
    return L - entropy(np.block([[a, z], [z, b]])) + entropy(a+b)


def flip(t, a, b):
    return ((1+t)*a+(1-t)*b)/2, ((1+t)*b+(1-t)*a)/2


def h(t):
    return ((1+t)*np.log1p(t)+(1-t)*np.log1p(-t))/2


def reading(t, source):
    return L*deficit(*flip(t, *source))-h(t)*deficit(*source)


def check(left, right, t, u):
    a, b = left
    c, d = right
    e, f = np.kron(a, c)+np.kron(b, d), np.kron(a, d)+np.kron(b, c)
    slack = L*deficit(e, f)-deficit(a, b)*deficit(c, d)
    bound = max((L*t*t-h(t))*h(u),h(t)*(L*u*u-h(u)))
    r, s = reading(t,left), reading(u,right)
    assert min(r, s, slack-r*s/bound) >= -1e-11
    return slack, r*s/bound


def main():
    rng = np.random.default_rng(998174)

    def source(d, singular):
        m = d-1 if singular else d
        x = rng.normal(size=(2,m,m))+1j*rng.normal(size=(2,m,m))
        z = x @ x.conj().transpose(0,2,1)
        p = rng.uniform(.03, .97)
        return tuple(np.pad(a*q/np.trace(a),((0,d-m),(0,d-m)))
                     for a,q in zip(z, (p,1-p)))

    ordinary, erased = [], []
    for i in range(120):
        left = source(3, i%3 == 0)
        right = source(2+i%3, i%5 == 0)
        t,u = rng.uniform(.03,.995,size=2)
        ordinary.append(check(left, right, t, u))
        erasure = np.diag([.30,0,.15]), np.diag([0,.40,.15])
        erased.append(check(erasure, right, t, u))
    print(len(ordinary), "matrix comparisons; minimum slack margin",
          min(s-b for s,b in ordinary))
    print(len(erased), "erasure comparisons; maximum absolute discrepancy",
          max(abs(v) for row in erased for v in row))
    assert np.max(np.abs(erased)) < 1e-11


if __name__ == "__main__":
    main()
