"""Independent same-half order-six checks (SymPy, NumPy).

Rebuild the central certificate from signed cyclic words. The only
numbers imported from Lean are the multiplier polynomials, read by
a restricted integer-coefficient parser, never by evaluation. The
proof is the Lean one; this script checks design and transcription.
"""
import re
from math import log
from pathlib import Path

import numpy as np
import sympy as sp

from check_petz import down
from check_petz_region import L, diagonal_down, doubled, endpoints, qubit, recover
from check_renyi_four import xor
from check_six_walsh import D, WEIGHT, WORDS, canon, cost


def multipliers(z, lo, hi):
    path = Path(__file__).resolve().parents[1] / "FormalResearch" / "Quantum"
    raw = "\n".join((path / ("SixCenter" + name + ".lean")).read_text()
                    for name in ("Early", "Middle", "Late"))
    rows = re.findall(r"^def mid(Scale|L\d+) \(z : ℝ\) :=\n  ([^\n]+)", raw, re.M)
    assert [name for name, _ in rows] == ["Scale"] + [f"L{i}" for i in range(26)]
    for name, row in rows:
        div = 1
        if name == "L12":
            assert row.startswith("(") and row.endswith(")/1000000")
            row, div = row[1:-9], 1000000
        terms = re.fullmatch(r"(-?\d+)([+-]\d+)\*z" +
                             "".join(r"([+-]\d+)\*z\^" + str(i) for i in range(2, 6)),
                             row)
        assert terms, name
        v = [sp.Rational(int(x), div) for x in terms.groups()]
        assert sum(x * (lo if x > 0 else hi)**i for i, x in enumerate(v)) > 0
        yield sum(x * z**i for i, x in enumerate(v))


def square(p, q, r, swap=False):
    a, b = ("b", "a") if swap else ("a", "b")
    cubics = {a+a+a: p, a+b+b: q, b+b+a: q, b+a+b: r}
    out = sp.zeros(1, 8)
    for i, x in cubics.items():
        for j, y in cubics.items():
            out[WORDS.index(canon(i[::-1]+j))] += x*y
    return out


def certificate():
    z, R = sp.Symbol("z"), sp.Rational
    lo, hi = R(24795762, 10**8), R(24795763, 10**8)
    assert cost(lo)**2 < 32 < cost(hi)**2
    scale, *multiples = multipliers(z, lo, hi)
    # Coordinates W,a,b,c,d,e,f. Invert the offset map, then restore
    # the BSC base point with W fixed to z*(1-z).
    h, u, v, w, x, y, d, q = (sp.eye(8).row(i) for i in range(8))
    M = sp.Matrix.vstack(h, sp.Matrix(D).row(0), -(2*u+2*v+w)/5,
                          q, u-w, u-4*v+3*w, x-d, x-4*y+3*d)
    J = M.inv()[:, 2:]
    base = sp.Matrix([1, z, z, z, z*z, z*z, z*z, z**3])
    width = z*(1-z)
    raw = sp.Matrix(D) * base
    rot = sp.Matrix(D) * J

    def support(f, m):
        return sp.Matrix.hstack(sp.Matrix([[sp.cancel(m*(f*raw)[0]/width)]]), m*f*rot)

    W, a, b, c, e, f, g = (sp.eye(7).row(i) for i in range(7))
    gap = 120*W - 240*a + 8*b - 45*c - 3*e + 45*f + 3*g
    side = c-e+f-g
    bend = 144*a - 6*b - 45*z*c - 3*z*e - 15*f - g
    even0 = support(square(-2*z, 1, 0), R(15, 2)*width)
    even2 = support(square(-4*z, 1, 2), R(15, 2)*width)
    odd = support(square(-1, z, -z, True), 15*z)
    mix = support(u-2*v+w + R(2, 25)*square(-4*z, 1, 2), 375*width)
    pairs = [(W, side), (a, even0), (a, even2), (a, mix),
             (b, f), (b, even2), (b, odd), (b, mix),
             (c, f), (c, even0), (c, even2), (c, odd),
             (e, gap), (e, side), (e, even0), (e, odd),
             (f, side), (f, mix), (g, side), (g, even2), (g, mix),
             (gap, side), (gap, bend), (side, even2), (side, odd), (bend, mix)]
    target = W.T*(30*a+2*z*b) - e.T*gap/1000000
    target[1:, 1:] -= J.T*sp.Matrix(WEIGHT)*J
    residual = scale*target
    for m, (i, j) in zip(multiples, pairs, strict=True):
        residual -= m*i.T*j
    modulus = cost(z)**2 - 32
    for i in range(7):
        for j in range(i, 7):
            assert sp.rem((residual[i, j]+residual[j, i]).expand(), modulus, z) == 0
    print("26 products, exact positive scale and multipliers, zero residue mod h(z)^2-32")


def central():
    t = endpoints(L/2, L/2, 6, False)[0]
    A, B = (qubit(t, 6, phase, False) for phase in (False, True))
    bound = L-endpoints(L/2, L/2, 6, False)[3]
    assert max(abs(diagonal_down(p, 6)-L/2) for p in (A, B)) < 2e-14
    gaps = [diagonal_down(xor(u, v), 6)-bound for u, v in ((A,A), (B,B), (A,B))]
    assert max(map(abs, gaps[:2])) < 2e-14 and gaps[2] > 1e-4
    # A branch about to stop being a minimum cannot be continued through
    # the midpoint unchanged. Compare neighboring pure and classical curves.
    d = L/2+1e-4
    assert endpoints(d, d, 6, True)[3] > endpoints(d, d, 6, False)[3]
    print("central classical/classical, pure/pure, mixed shape gaps:", *gaps)


def targets():
    rng = np.random.default_rng(2026121510)
    old = log(256/99)/5
    for phase in (False, True):
        sample = []
        def draw():
            while True:
                p, q = rng.uniform(.06, .94, 2)
                u = rng.uniform(.01, 1.56)
                c, s = np.cos(u), np.sin(u)*np.exp(1j*rng.uniform(0., 6.28))
                U = np.array([[c, -s.conjugate()], [s, c]])
                A = np.diag([p, 1-p])/2
                B = U@np.diag([q, 1-q])@U.conj().T/2
                H = down((A, B), 6)
                if old < (L-H if phase else H) < L/2:
                    assert min(np.linalg.norm(A@B-B@A), doubled(A, B)) > 1e-7
                    return (A, B), H
        for _ in range(100):
            a, H = draw()
            b, G = draw()
            J = H+G-down(xor(a, b), 6)
            _, _, lo, hi = endpoints(H, G, 6, phase)
            assert lo < J < hi
            sample.append((hi-J, recover(H, G, J, 6, phase)))
        print("high" if phase else "low", len(sample), "new-domain pairs; min slack",
              min(x for x, _ in sample), "max recovery error", max(y for _, y in sample))


if __name__ == "__main__":
    certificate()
    central()
    targets()
