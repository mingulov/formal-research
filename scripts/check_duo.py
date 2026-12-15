"""Independent binary controls. Fraction arithmetic except for --lp.

LPs use every nonempty active cylinder (including the entire assignment
space), with independent variables per fitting word. Joint LPs for a
heterogeneous dilated forest do not factor the sampling distribution.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product
from math import prod

from check_jumps import weighted_lp


def f(d, q):
    return 1-q+q**d


def score(d, k, q):
    return d-(d-1)*q-k*q**(k-d)+(k-1)*q**(k-d+1)-(k-d)*q**k


def bracket(d, k):
    lo, hi = F(0), F(1)
    for _ in range(40):
        mid = (lo+hi)/2
        if score(d, k, mid) > 0:
            lo = mid
        else:
            hi = mid
    assert score(d, k, lo) > 0 >= score(d, k, hi)
    # Bounds need only separate the powers and the linear terms.
    num = 1-lo+hi**d
    den = 1-hi+lo**k
    assert den > 0
    return lo, num/den


def coins(x, q):
    assert 0 < x < q < 1
    p = (q-x)/(2*q*(1-x))
    a, b = p*(1-x), 1-p*q
    assert 0 < p < F(1, 2)
    assert a*b+(1-a)*(1-b) == p
    assert a < p < 1-a and 1-b < p < b
    return (a, 1-a), (b, 1-b), p


def exact():
    probes = calibrated = joint = 0
    for d in range(2, 13):
        for k in (d+1, 2*d, 3*d, 5*d):
            root, upper = bracket(d, k)
            lower = f(d, root)/f(k, root)
            assert lower < upper < lower+F(1, 10**8)
            for i in range(1, 47):
                q = F(i, 47)
                # Cross-check the polynomial as a cleared derivative.
                diff = (d*q**(d-1)-1)*f(k, q)-(k*q**(k-1)-1)*f(d, q)
                assert diff == q**(d-1)*score(d, k, q)
                assert f(d, q) <= upper*f(k, q)
                probes += 1
                for x in (q**d, (q+q**d)/2):
                    a, b, p = coins(x, q)
                    for j in (2, d, k, k+1):
                        bill = sum(min(1, u/p)*min(1, v/p)**j for u, v in zip(a, b))
                        assert min(1, bill) == min(1, 1-x+q**j)
                        calibrated += 1
                # One common q, not separate optimizers per star.
                profile = [2, 3, 5]
                assert prod(1-q**d+q**(d*r) for r in profile) == prod(
                    f(r, q**d) for r in profile)
                joint += 1
    # Degree 2->3 can never reach 5/4 on any two-letter input.
    assert bracket(2, 3)[1] < F(5, 4)
    # Equality coins calibrated to q=2/3: exact free jump 27/23.
    q = F(2, 3)
    assert coins(q*q, q)[2] == F(3, 10)
    assert 1/(1-q*q+q**3) == F(27, 23)
    return probes, calibrated, joint


def joint_lp(alpha, beta, degrees):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix

    prior = []
    for d in degrees:
        prior += [alpha]+[beta]*d
    p = sum(x*y for x, y in zip(alpha, beta))
    words = [sum(((c,)*(d+1) for c, d in zip(z, degrees)), ())
             for z in product(range(2), repeat=len(degrees))]
    rows, cols, costs = [], [], []
    for mask in range(1 << len(prior)):
        scope = [i for i in range(len(prior)) if mask >> i & 1]
        ids = {}
        for j, word in enumerate(words):
            key = tuple(word[i] for i in scope)
            if key not in ids:
                ids[key] = len(costs)
                costs.append(float(prod(prior[i][word[i]]/p for i in scope)))
            rows.append(ids[key])
            cols.append(j)
    A = coo_matrix((np.ones(len(rows)), (rows, cols)),
                   shape=(len(costs), len(words))).tocsr()
    res = linprog(-np.ones(len(words)), A_ub=A, b_ub=costs, method="highs")
    assert res.success and np.max(A@res.x-costs) < 1e-7
    return -res.fun, len(costs)


def lp():
    count = pins = pairs = crosses = forests = 0
    priors = [(F(i, 5), F(5-i, 5)) for i in range(1, 5)]
    for mask, a, b in product(range(1, 15), priors, priors):
        table = [[j for j in range(2) if mask >> (2*i+j) & 1] for i in range(2)]
        deg = [sum(b[j] for j in row) for row in table]
        p = sum(x*y for x, y in zip(a, deg))
        assert 0 < p < 1
        q = min(deg)/p
        if not 0 < q < 1:
            q = F(1, 2)
        H = {}
        for d in (2, 3, 4):
            W, rows = weighted_lp(a, b, table, d)
            assert float(f(d, q)) < W+1e-8
            for j, old in H.items():
                assert old-W <= float(q**j-q**d)+1e-8
                assert old/W < float(f(j, q)/f(d, q))+1e-8
                pairs += 1
            H[d] = W
            count += 1
            pins += rows
        x = 1-H[3]+float(q**3)
        assert 0 < x < float(q)
        aa, bb, _ = coins(F(x), q)
        for d in (2, 3, 4):
            new, rows = weighted_lp(aa, bb, [[0], [1]], d)
            assert abs(new-min(1, 1-x+float(q**d))) < 1e-7
            assert d > 3 or H[d] <= new+1e-7
            assert d < 3 or new <= H[d]+1e-7
            pins += rows
            count += 1
            crosses += 1
    for q in (F(1, 2), F(2, 3), F(3, 4), F(5, 6)):
        a, b, _ = coins(q*q, q)
        for degrees in ((2, 3), (3, 4), (4, 6)):
            val, rows = joint_lp(a, b, degrees)
            assert abs(val-float(prod(1-q*q+q**j for j in degrees))) < 1e-7
            forests += 1
            pins += rows
    return count, pins, pairs, crosses, forests


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--lp", action="store_true", help="requires scipy and numpy")
    opt = parser.parse_args()
    print("rational probes, calibrations, joint products:", *exact())
    if opt.lp:
        print("single LPs, total pins, contrasts, crossings, forest LPs:", *lp())
