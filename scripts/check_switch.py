#!/usr/bin/env python3
"""Check the exact switch arithmetically and optionally by independent LPs."""
import argparse
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod


def dense(p, d):
    v = (1-p)/p
    return v < 1 and (1+v)*(1-v*v)**(d-1) >= 1


def arithmetic():
    good = bad = 0
    for d in range(2, 20):
        for j in range(1, 100):
            p = Q(j, 100)
            v = (1-p)/p
            exact = dense(p, d)
            if d == 2:
                assert exact == (1-p <= p*p)
            if exact:
                # The two scalar inequalities on either side of the join.
                for k in range(101):
                    t = Q(k, 100)
                    q = 1-v*t
                    if t <= v:
                        assert (1+t)*q**(d-1) >= 1
                    else:
                        assert q**d >= 1-t
                    good += 1
            else:
                start = max(Q(0), 1-v*v)
                # Search for a strict binary obstruction in rational arithmetic.
                for h in range(1, 100):
                    q = start + (1-start)/2**h
                    a = p*(1-q)/(1-p*q)
                    later = a/p + q**d
                    mixed = a/p + (1-a)/p*q**d
                    if later < min(1, mixed):
                        break
                else:
                    raise AssertionError((p, d))
                bad += 1
    print(good, "endpoint interpolations;", bad, "strict binary obstructions")


def lp_checks():
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix

    def retention(alpha, beta, G, d, p):
        # One variable per supported word. Generate all pins, including
        # asymmetric intermediate pins; no assumed exchangeability.
        words = [(i,) + z for i, row in enumerate(G) for z in product(row, repeat=d)]
        rows, cols, bounds = [], [], []
        for mask in product((False, True), repeat=d+1):
            slots = [j for j, take in enumerate(mask) if take]
            groups = defaultdict(list)
            for column, z in enumerate(words):
                groups[tuple(z[j] for j in slots)].append(column)
            for assignment, members in groups.items():
                rows.extend([len(bounds)]*len(members))
                cols.extend(members)
                bounds.append(float(prod((beta if i else alpha)[y]
                                         for i, y in zip(slots, assignment))/p**len(slots)))
        mat = coo_matrix((np.ones(len(rows)), (rows, cols)),
                         shape=(len(bounds), len(words))).tocsr()
        result = linprog(-np.ones(len(words)), A_ub=mat, b_ub=bounds,
                         method="highs", options={"primal_feasibility_tolerance": 1e-9,
                                                   "dual_feasibility_tolerance": 1e-9})
        assert result.success, result.message
        return -result.fun

    tests = active = strict = extremal = 0
    for alpha, beta in [([Q(1, 3)]*3, [Q(1, 3)]*3),
                        ([Q(1, 2), Q(1, 4), Q(1, 4)], [Q(3, 5), Q(1, 5), Q(1, 5)])]:
        for bits in range(1, 511):
            G = [[j for j in range(3) if (bits >> (3*i+j)) & 1] for i in range(3)]
            b = [sum((beta[j] for j in row), Q(0)) for row in G]
            p = sum(a*x for a, x in zip(alpha, b))
            for d in (2, 3):
                if d == 3 and bits % 3:
                    continue
                cap = min(Q(1), sum(a*min(1, (x/p)**d) for a, x in zip(alpha, b))/p)
                value = retention(alpha, beta, G, d, p)
                assert value <= float(cap)+1e-7
                tests += 1
                if dense(p, d):
                    assert abs(value - float(cap)) < 1e-7
                    active += 1
                elif value < float(cap)-1e-7:
                    strict += 1
                if p == Q(3, 5) and d == 2:
                    shape = all(x in (Q(1), Q(1, 5)) for x in b)
                    assert (abs(value - 25/27) < 1e-7) == shape
                    extremal += shape
    assert min(strict, active, extremal) > 0
    print(tests, "numerical LPs;", active, "in exact regime;", strict,
          "strict gaps below;", extremal, "fork equality cases")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lp", action="store_true", help="also run numerical SciPy LPs")
    arithmetic()
    if parser.parse_args().lp:
        lp_checks()
