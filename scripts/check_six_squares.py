"""Direct sixth-order outer-square controls plus a rational coefficient replay.

Run after check_six_walsh.py. NumPy only. These finite samples do not
prove the entropy inequalities. Lean checks the inequalities symbolically.
"""
from fractions import Fraction as F
from math import log

import numpy as np

from check_petz import down
from check_petz_region import L, doubled, endpoints, recover
from check_renyi_four import xor


def certificate():
    # Coordinates W,a,b,c,d,e,f. Coefficients include both off-diagonal entries.
    rows = np.array([
        [0, 120, -2, -30, -6, 0, 6],
        [0, 360, -6, -45, -3, -15, -1],
        [0, -75, 64, 15, 33, -75, -21],
        [120, -240, 8, -45, -3, 45, 3],
        [0, 0, 0, 1, -1, 1, -1],
        [30, -180, 68, -15, -9, -75, 3],
        [120, 120, -128, 15, -15, -255, -33],
    ], dtype=object)
    multipliers = np.array([
        [7092, 186, 1438, 8738, 0, 0, 206],
        [1144, 0, 0, 0, 0, 0, 0],
        [341, 0, 0, 0, 0, 3354, 278],
        [0, 13291, 0, 1222, 0, 0, 0],
        [35251, 0, 0, 66399, 16135, 1813, 18893],
        [0, 0, 0, 1188, 0, 0, 0],
        [0, 1388, 819, 338, 491, 54, 0],
    ], dtype=object)
    x = np.zeros((7, 7), dtype=object)
    x[0, 1], x[0, 2] = 30, 1
    x[1, 1], x[1, 2], x[2, 2] = -30-F(1,125), 2, -F(16,15)-F(1,125)
    for i in [3, 5]:
        x[i, i], x[i, i+1], x[i+1, i+1] = -F(21,8), -F(3,4), -F(9,40)
    v = 100000*x - multipliers.T @ rows
    return [v[i, j]+(v[j, i] if i != j else 0)
            for i in range(7) for j in range(i, 7) if i+j]


def full_rank(rng, phase):
    # Fair, mixed, noncommuting, non-reflected; no min-eigenvalue trick.
    if phase:
        p = rng.uniform(.26, .42)
        q = p+rng.uniform(.012, .04)
    else:
        p = rng.uniform(.012, .068)
        q = 1-rng.uniform(.02, .08)
    u = rng.uniform(.075, .32)
    a, b = np.cos(u), np.sin(u)*np.exp(1j*rng.uniform(0, 6))
    v = np.array([[a, -b.conjugate()], [b, a]])
    A = np.diag([p, 1-p])/2
    B = v@np.diag([q, 1-q])@v.conj().T/2
    assert np.linalg.norm(A@B-B@A)>1e-6 and doubled(A, B)>1e-6
    assert min(np.linalg.eigvalsh(A).min(), np.linalg.eigvalsh(B).min())>1e-4
    return A, B


def main():
    c = certificate()
    assert len(c) == 27 and min(c)>0
    print("27 rational remainder coefficients, minimum:", min(c), "/ 100000")
    rng = np.random.default_rng(2026121509)
    limit = log(256/99)/5
    for phase in [False, True]:
        rows = []
        for j in range(200):
            s, t = full_rank(rng, phase), full_rank(rng, phase)
            H, G, Z = [down(v, 6) for v in (s, t, xor(s, t))]
            assert (min(H, G) >= L-limit if phase else max(H, G) <= limit)
            J = H+G-Z
            _, _, lo, hi = endpoints(H, G, 6, phase)
            assert hi > J > lo
            rows.append((hi-J, recover(H, G, J, 6, phase)))
        print("high" if phase else "low", len(rows), "genuinely quantum pairs;",
              "min strict entropy slack", min(x for x, _ in rows),
              "max compression error", max(y for _, y in rows))
    for phase in [False, True]:
        grid = [limit*t for t in (0., .1, .5, 1.)]
        if phase:
            grid = [L-x for x in grid]
        errors = []
        for H in grid:
            for G in grid:
                _, _, lo, hi = endpoints(H, G, 6, phase)
                for J in [lo, (lo+hi)/2, hi]:
                    errors.append(recover(H, G, J, 6, phase))
        print("high" if phase else "low", len(errors), "boundary/interior targets;",
              "max error", max(errors))


if __name__ == "__main__":
    main()
