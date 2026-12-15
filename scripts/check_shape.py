#!/usr/bin/env python3
"""Independent cylinder and optional full tensor LP checks. No Lean inputs."""

import argparse
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod


def matched(d, p):
    def margins(q):
        a = (p - p*q)/(1 - p*q)
        return min(p - a - p*q**d, (p-a)/2, (1-a-p)/2), a, q

    spare, a, q = max(margins(Q(i, 100)) for i in range(1, 100))
    assert spare > 0 and p <= d*(1-p)
    b = p*q
    alpha = [a, p/2, (1-a)/2, (1-a-p)/2]
    beta = [b*b, b*(1-b), b*(1-b), (1-b)**2]
    letters, A, B = range(4), {0, 1}, {0, 2}
    assert min(alpha+beta) > 0 and sum(alpha) == sum(beta) == 1
    aligned = [letters, A, A, A]
    crossed = [letters, A, B, A]

    def rows(relation):
        return [sum(beta[i] for i in allowed) for allowed in relation]

    assert rows(aligned) == rows(crossed)
    assert sum(x*y for x, y in zip(alpha, rows(crossed))) == p
    weights = defaultdict(Q)
    for row, F in [(1, A), (2, B)]:
        for word in product(F, repeat=d):
            weights[(row,) + word] = q**d/2*prod(beta[i]/b for i in word)
        for word in product(letters, repeat=d):
            # One mandatory letter outside F. Count all possible locations.
            k = sum(i not in F for i in word)
            if k:
                prior = prod(beta[i] for i in word)
                weights[(0,) + word] += (a/(2*p)*Q(k, d)*prior/(1-b)
                                          *((1-q)/(1-b))**(k-1)*(q/b)**(d-k))
    weights[(3,) + (1,)*d] = spare*beta[1]**d/p
    retained = sum(weights.values())
    # The aligned relation is covered by the center 0 or by the later A^d.
    assert 1 >= retained > a/p + q**d
    assert min(weights.values()) > 0
    assert all(all(i in crossed[z[0]] for i in z[1:]) for z in weights)
    total = 0
    laws = [alpha]+[beta]*d
    for keep in product((False, True), repeat=d+1):
        active = [j for j, t in enumerate(keep) if t]
        masses = defaultdict(Q)
        for z, m in weights.items():
            masses[tuple(z[j] for j in active)] += m
        for obs in product(letters, repeat=len(active)):
            assert p**len(active)*masses[obs] <= prod(laws[j][i] for j, i in zip(active, obs))
            total += 1
    return total


def tensor_checks():
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix

    def retention(alpha, beta, G, p, degrees):
        # No product restriction on the unknown law. Keep every pin, even
        # asymmetric ones correlating the two disjoint stars.
        components = [[(i,)+z for i, row in enumerate(G) for z in product(row, repeat=d)]
                      for d in degrees]
        words = [sum(w, ()) for w in product(*components)]
        laws = [t for d in degrees for t in [alpha] + [beta]*d]
        rows, cols, bounds = [], [], []
        for mask in product((False, True), repeat=len(laws)):
            slots = [j for j, take in enumerate(mask) if take]
            groups = defaultdict(list)
            for column, z in enumerate(words):
                groups[tuple(z[j] for j in slots)].append(column)
            for assignment, members in groups.items():
                rows.extend([len(bounds)]*len(members))
                cols.extend(members)
                bounds.append(float(prod(laws[j][i] for j, i in zip(slots, assignment))
                                    / p**len(slots)))
        mat = coo_matrix((np.ones(len(rows)), (rows, cols)),
                         shape=(len(bounds), len(words))).tocsr()
        g = linprog(-np.ones(len(words)), A_ub=mat, b_ub=bounds, method="highs")
        assert g.success, g.message
        return -g.fun

    tests = strict = 0
    for a, b in [(Q(1, 4), Q(1, 5)), (Q(1, 3), Q(2, 5)), (Q(1, 2), Q(1, 2))]:
        alpha, beta = [a, 1-a], [b, 1-b]
        for bits in range(1, 15):
            G = [[i for i in range(2) if (bits >> (2*j+i)) & 1] for j in range(2)]
            p = sum(alpha[j]*beta[i] for j in range(2) for i in G[j])
            separate = prod(retention(alpha, beta, G, p, [d]) for d in [2, 3])
            joint = retention(alpha, beta, G, p, [2, 3])
            assert abs(joint - separate) < 1e-7
            strict += joint < 1-1e-7
            tests += 1
    assert strict
    print(3*tests, "numerical LPs;", tests, "factorizations;", strict, "nonunit")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lp", action="store_true", help="also check numerical SciPy LPs")
    total = sum(matched(d, p) for d in range(2, 6) for p in (Q(2, 5), Q(3, 5)))
    print(total, "exact matched-row pins, eight strict gaps")
    if parser.parse_args().lp:
        tensor_checks()
