#!/usr/bin/env python3
"""Independent exact-arithmetic candidate certificate for Six.Triangle.

Requires SymPy. No optimization, floating-point arithmetic, grid or
quantum-state sampling. This is supplementary, not a Lean theorem.
"""

from collections import defaultdict
import json
from math import comb, lcm
from pathlib import Path
from sympy import Matrix, Rational as R, QQ, diag, eye, zeros
from sympy.polys.fields import field


def require(cond, label):
    if not cond:
        raise ArithmeticError(label)


def bernstein(c, z):
    n = len(c) - 1
    return sum(a * comb(n, i) * z**i * (1-z)**(n-i) for i, a in enumerate(c))


def univariate(data, eps=R(1, 32000)):
    """Prove the coordinate boxes on the whole interval 6/25 <= t < 1."""
    _, z = field('z', QQ)
    t = 1 - z*R(19, 25)
    d = 1-t
    h = 1 + 15*t + 15*t*t + t**3

    # A rational approximation to (v/d - 1/10)/d. The proof uses
    # only monotonicity and the exact complementary price equation.
    a = [10250000002, 6532587345, 3972625170, 2306621955, 1271099514]
    b = [100000000000, 46305080084, 21135638858, 9415273542, 4076917778]
    j = bernstein(a, z) / bernstein(b, z)
    guard = R(1, 200000000)
    gl = R(1, 10) + d*(j-guard)
    gu = R(1, 10) + d*(j+guard)

    def equation(g):
        return h*g*(15+15*d*g+d*d*g*g) - (31+16*t+t*t)

    photos = [bernstein(row, z) for row in data['Q']]
    checks = []

    def certify(name, f, strict=False):
        # The denominator must be strictly positive throughout.
        if f.denom.get((0,), 0) < 0:
            num, den = -f.numer, -f.denom
        else:
            num, den = f.numer, f.denom
        for pol, positive in [(num, strict), (den, True)]:
            if not pol:
                require(not positive, name)
                continue
            n = pol.degree()
            for extra in range(400):
                N = n + extra
                c = [sum(v*comb(N-i, k-i) for (i,), v in pol.items() if i <= k)
                     for k in range(N+1)]
                if min(c) >= 0 and (not positive or (c[0] > 0 and c[-1] > 0)):
                    break
            else:
                raise ArithmeticError(name)
            checks.append((name, n, N))

    certify('price lower', -equation(gl))
    certify('price upper', equation(gu))
    certify('g lower', gl, True)
    certify('denominator', photos[0], True)

    def point(g):
        v = d*g
        A = (5*h*g - t*t - 10*t - 5)/(5*t)
        B = d*d*(1-h*g**3)/t
        r = 2*A-B/15+R(14, 5)+2*t/5
        return v, A, B, r

    vl, al, bu, rl = point(gl)
    vu, au, bl, ru = point(gu)
    certify('A lower', al)
    certify('ratio lower', rl, True)

    def lift(v, other_v, A, B, other_r):
        c0 = ((60*v+30)*A-2*B-240*other_v-48*other_v*t+24*d)/100
        c1 = ((180*v+90)*A-6*B-360*other_v-24*other_v*t-8*d)/100
        return [t, v, A, B, c0, c1, 1/other_r, t/other_r]

    bottom = lift(vl, vu, al, bu, ru)
    top = lift(vu, vl, au, bl, rl)
    for i, (low, high) in enumerate(zip(bottom, top), 1):
        certify(f'lower {i}', (low+eps*z)*photos[0] - photos[i])
        certify(f'upper {i}', photos[i] - (high-eps*z)*photos[0])
    for row in data['Q']:
        for x, y in zip(row, data['Q'][0]):
            require(abs(x) <= (2-eps)*y, 'lift size')
    print('univariate checks:', len(checks), 'max Bernstein degree:', max(n for _, _, n in checks))


# Column vectors throughout. spin and score as in SixSpin and SixOffset.
SPIN = Matrix([
    [210, 6, -105, -15, -15, -9],
    [450, -90, -225, -135, 225, 135],
    [-1200, 40, -225, -15, 225, 15],
    [600, -640, 75, -75, -1275, -165],
    [0, 0, 75, -75, 75, -75],
    [-1800, 680, -225, -15, -825, 105]]) / 75
BLOCK = Matrix([[105, 15], [15, 9]])/40
SCORE = diag(Matrix([[450, -15], [-15, 16]])/15, BLOCK, BLOCK)
C = eye(6)[:, 2]
ROWS = 'a b c d e f g6 c0 c1 c-1'.split()


def rows(o, t):
    """Homogenized Tangent rows. Last four divided by 2,100,100,100."""
    return (eye(6)*o).col_join(Matrix([
        [0, 0, 50*o, -50*o, 50*o, -50*o],
        [60*t+30*o, -2*o, -30*t, -6*t, 0, 3*o],
        [180*t+90*o, -6*o, -45*t, -3*t, -15*o, -o],
        [60*t+30*o, -2*o, -75*t, -21*t, 15*o, 33*o]])/100)


def unpack(z):
    o, t, v, a, b, g0, g1 = z[:7]
    tag = Matrix([a, b, 8*o, 8*t, 0, 8*(o-t), 0, g0, g1])
    return rows(o, t), rows(o, v)[:9, :], tag, Matrix([15*o, t, 0, 0, 0, 0])


def matrices(data, bi):
    M, N = zeros(9, 9), zeros(10, 10)
    for (flag, row, col), nums in data['terms']:
        require(flag in ('U', 'V') and len(nums) == 6, 'term')
        A = M if flag == 'V' else N
        i, j = ROWS.index(row), ROWS.index(col)
        require(0 <= i < A.rows and 0 <= j < A.cols, 'row')
        a = R(nums[bi], data['D'])
        require(a >= 0, 'nonnegative multipliers')
        A[i, j] += a
    return M, N


def remainder(x, y, M, N):
    """Bilinear in the two lifts x and y; 36 U and 11 V residuals."""
    o, t, v, _, _, _, _, gamma, tgamma = x
    j, k, _, A, B, _, _ = y
    Ht, Lv, E, a = unpack(x)
    Hk, Ls, F, b = unpack(y)
    r = 2*A-B/15+14*j/5+2*k/5
    rs = 31*A+26*k/5+46*j-16*r
    lam = R(15, 62)*((16*gamma+tgamma)*r + (gamma+2*tgamma)*rs
                     - (16*o+v)*j - (o+2*v)*k)
    # Pin the row and column indexed by c; E = Lv*cap(t,v), likewise F.
    u = j*a - Ls.T*M.T*E
    w = o*b - lam*SPIN.T*C/4 - Lv.T*M*F
    z = (a.T*F[:6, :] - E.T*M*F)[0]
    change = (C*u.T + w*C.T)/8 - z*C*C.T/64
    V = Lv.T*M*Ls + change
    U = -(o*j*SCORE + lam*C*C.T + SPIN.T*V)*SPIN/32
    return list(U-Ht.T*N*Hk) + [change[i, j] for i in range(6) for j in range(6)
                                if i == 2 or j == 2]


def coefficients(data):
    require(SPIN*SPIN == 32*eye(6), 'involution')
    require(SPIN.T*SCORE*SPIN == 32*SCORE, 'isometry')
    mats = []
    for bi in range(6):
        M, N = matrices(data, bi)
        vals = [remainder(eye(9)[:, i], eye(7)[:, j], M, N)
                for i in range(9) for j in range(7)]
        mats.append([Matrix(9, 7, col) for col in zip(*vals)])
    require(all(len(row) == 47 for row in mats), 'remainder count')
    norm = max(sum(abs(x) for x in A) for row in mats for A in row)
    print('max matrix entrywise 1-norm:', norm)
    require(norm <= 19, 'norm')
    require(2*19*760 < 32000, 'error budget')
    return mats


def tri(n):
    for j in range(n+1):
        for k in range(n-j+1):
            yield n-j-k, j, k


def multinomial(a, b, c):
    return comb(a+b+c, a)*comb(b+c, b)


def homogeneous(data, mats, degree=4, charge=760):
    # z_t=p, 1-z_t=q+w; z_k=p+q, 1-z_k=w. Clear one common integer.
    den = lcm(2*charge, *(int(x.q) for row in mats for A in row for x in A))
    scaled = [[[int(den*x) for x in A] for A in row] for row in mats]
    out = [defaultdict(int) for _ in range(47)]
    Q = data['Q']
    for bi, (a, b, c) in enumerate(tri(2)):
        for i, j, l in tri(degree):
            for m, n, h in tri(degree):
                exponent = (a+i+m, b+j+n, c+l+h)
                factor = multinomial(a, b, c)*multinomial(i, j, l)*multinomial(m, n, h)
                lift = [r[i]*s[m+n] for r in Q for s in Q[:7]]
                # (2p+q)(p+q+w)/charge has controls (2a+b)/(2*charge).
                cost = (den//(2*charge))*(2*a+b)*lift[0]
                for poly, A in zip(out, scaled[bi]):
                    poly[exponent] += factor*(sum(x*y for x, y in zip(lift, A))-cost)
    for j, poly in enumerate(out):
        require(set(poly) == set(tri(2*degree+2)), 'coverage')
        require(min(poly.values()) >= 0, ('sign', j, min(poly.items(), key=lambda p:p[1])))
        require(poly[(2*degree+2, 0, 0)] > 0, ('strict', j))
    print(f'degree-{2*degree+2} coefficients:', sum(map(len, out)),
          'zero:', sum(x == 0 for p in out for x in p.values()),
          f'strict p^{2*degree+2}:', len(out))


def main():
    data = json.loads(Path(__file__).with_name('six_triangle.json').read_text())
    require(len(data['Q']) == 9 and all(len(row) == 5 for row in data['Q']), 'dimensions')
    require(all(type(x) is int for row in data['Q'] for x in row) and
            type(data['D']) is int and data['D'] > 0 and
            all(type(x) is int for _, values in data['terms'] for x in values), 'integer data')
    univariate(data)
    homogeneous(data, coefficients(data))
    # A bad certificate must fail: the prescribed margins alone are not the proof.
    broken = dict(data, terms=[term for term in data['terms'] if term[0][0] == 'U'])
    try:
        homogeneous(broken, coefficients(broken))
    except ArithmeticError as err:
        require(err.args[0][:2] == ('sign', 1), 'unexpected control failure')
        print('negative control (drop V products): rejected at residual 1')
    else:
        raise ArithmeticError('accepted broken certificate')


if __name__ == '__main__':
    main()
