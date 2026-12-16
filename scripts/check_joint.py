"""Controls for the exact binary curve and two/three-test dichotomy.

Rational checks include structural-zero priors and a closed-interval
separation test. Optional LP solves use all fitting labelled words and
all nonempty active cylinders (including the unpinned one); no exponential
curve is assumed in the solver.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product

from check_jumps import weighted_lp
from check_duo import coins


def table(mask):
    return [tuple(j for j in range(2) if mask >> (2*i+j) & 1) for i in range(2)]


def read(alpha, beta, relation):
    degree = [sum((beta[j] for j in row), F(0)) for row in relation]
    p = sum(a*b for a, b in zip(alpha, degree))
    if not 0 < p < 1:
        return None
    earlier = [min(1, a/p) for a in alpha]
    later = [min(1, b/p) for b in degree]

    def retained(j):
        return min(F(1), sum(a*b**j for a, b in zip(earlier, later)))

    return retained, p, degree


def identify(x, y, z):
    q = (y-z)/(x-y)
    b = (x-y)/(q*q*(1-q))
    return x-b*q*q, b, q


def curve_tests():
    checked = nonflat = decodes = 0
    priors = [(F(i, 16), 1-F(i, 16)) for i in range(17)]
    for mask, a, b in product(range(16), priors, priors):
        rows = table(mask)
        value = read(a, b, rows)
        if value is None:
            continue
        H, p, deg = value
        profile = [H(j) for j in range(2, 15)]
        checked += 1
        if profile[-1] == 1:
            assert all(x == 1 for x in profile)
            continue
        nonflat += 1
        q = min(deg)/p
        i = deg.index(min(deg))
        x = a[1-i]/p
        y = min(1, a[i]/p)
        assert 0 < q < 1 and 0 < x < 1 and 0 < y <= 1
        assert 1-x < q and 1-x <= y*q
        full = any(len(row) == 2 for row in rows)
        if y < 1:
            assert full and x+y > 1 and (1-x)*(x+y) == y*q
        if full and y == 1:
            assert q <= 1-x*x
        if not full:
            assert y == 1
        assert profile == [min(1, x+y*q**j) for j in range(2, 15)]
        for j in range(2, 13):
            if H(j) < 1:
                u, v, w = identify(H(j), H(j+1), H(j+2))
                assert (u, v/w**(j-2), w) == (x, y, q)
                decodes += 1
    return checked, nonflat, decodes


def pairs():
    checks = 0
    # Scale < 1: a full row plus a singleton, both center masses < p.
    for i, j in product(range(1, 8), repeat=2):
        a, b = F(i, 8), F(j, 8)
        out = read((a, 1-a), (b, 1-b), [(0, 1), (0,)])
        H, p, deg = out
        if 1-a >= p:
            continue
        q = min(deg)/p
        for d, k in ((2, 3), (2, 6), (3, 5), (4, 9), (8, 15)):
            if H(k) == 1:
                continue
            delta = H(d)-H(k)
            assert 0 < delta <= q**d-q**k
            lo, hi = F(0), q
            for _ in range(58):
                t = (lo+hi)/2
                if t**d-t**k < delta:
                    lo = t
                else:
                    hi = t
            assert lo**d-lo**k < delta <= hi**d-hi**k
            # A rational approximation to the exact equality substitute.
            x = 1-H(d)+hi**d
            alpha, beta, _ = coins(x, hi)
            test = read(alpha, beta, [(0,), (1,)])[0]
            assert test(d) == H(d) and abs(test(k)-H(k)) < F(1, 10**14)
            checks += 1
    return checks


def robust():
    # An explicit (nonoptimal) modulus for tests 2,3,4, independent of
    # the nonconstructive compactness argument for arbitrary triples.
    eps = F(1, 20000)
    for x, y, q in ((F(2, 3), F(2, 3), F(2, 3)), (F(5, 7), F(1), F(1, 2))):
        c, d, e = (x+y*q**j for j in (2, 3, 4))
        assert c+eps < 1
        h, k = c-d, d-e
        assert min(h, k) > 2*eps
        lo, hi = (k-2*eps)/(h+2*eps), (k+2*eps)/(h-2*eps)
        assert 0 < lo < hi < 1
        low = (h-2*eps)/(hi**2*(1-lo))
        top = min(1, (h+2*eps)/(lo**2*(1-hi)))
        left, right = c-eps-top*hi**2, c+eps-low*lo**2
        assert 0 < left < right < 1
        if y < 1:
            assert top < 1  # impossible for a table without a full row
        else:
            assert lo > 1-left**2
            assert low*lo > (1-left)*(right+top)  # impossible with a full row
    return eps


def lp():
    count = pins = lifts = 0
    priors = [(F(i, 4), 1-F(i, 4)) for i in range(5)]
    for mask, a, b in product(range(16), priors, priors):
        rows = table(mask)
        value = read(a, b, rows)
        if value is None:
            continue
        for d in (2, 3, 4):
            val, length = weighted_lp(a, b, rows, d)
            assert abs(val-value[0](d)) < 1e-7
            pins += length
            count += 1
            if mask in (9, 7):
                # Equality: use the two diagonal labels. OR: use full
                # row 0 and diagonal 1; column 1 is the active OR tip.
                aa, bb = ((0, *a), (0, *b)) if mask == 9 else (
                    (*a, 0), (b[1], b[0], 0))
                alt, length = weighted_lp(aa, bb, [(0, 1, 2), (1,), (2,)], d)
                assert abs(alt-val) < 1e-7
                pins += length
                lifts += 1
    return count, lifts, pins


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--lp", action="store_true", help="requires scipy and numpy")
    args = parser.parse_args()
    print("rational tables, observed nonflat, triple recoveries:", *curve_tests())
    print("bracketed two-price replacements:", pairs())
    print("certified numerical separation on 2,3,4:", robust())
    if args.lp:
        print("binary LPs, ternary LPs, total pins:", *lp())
