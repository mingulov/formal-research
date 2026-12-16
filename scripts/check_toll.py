#!/usr/bin/env python3
"""Exact diagnostics for fixed versus uniform finite weighted targets."""
from fractions import Fraction as Q
from itertools import product


def weights(n, total):
    if n == 1:
        yield (total,)
    else:
        for x in range(total+1):
            for tail in weights(n-1, total-x):
                yield (x,)+tail


def small():
    """Integer arithmetic only. Keep zero atoms in the actual tables."""
    tests = holes = half = zero = 0
    for n, den, widths in [(2, 8, 4), (3, 4, 3), (4, 4, 3)]:
        # Order four tests every matrix, with one uniform and one
        # asymmetric prior on each side, not every pair of priors.
        priors = (list(weights(n, den)) if n < 4 else
                  [(1, 1, 1, 1), (0, 1, 1, 2)])
        for mask in range(1, 1 << (n*n)):
            edges = [(i, j) for i, j in product(range(n), repeat=2)
                     if (mask >> (i*n+j)) & 1]
            for p, q in product(priors, repeat=2):
                row, col = [0]*n, [0]*n
                for i, j in edges:
                    row[i] += q[j]
                    col[j] += p[i]
                e = sum(p[i]*r for i, r in enumerate(row))
                if not e:
                    continue
                for a in range(1, widths+1):
                    tests += 1
                    zero += int(0 in p+q)
                    half += int(2*e == den**2)
                    u, t = e**a, den**(2*a)
                    bad = {i for i, r in enumerate(row) if r*t < den*u}
                    if any(i not in bad and col[j]*den >= e
                           and p[i]*q[j] for i, j in edges):
                        continue
                    holes += 1
                    if 2*e >= den**2 and 2*u <= t:
                        assert all(p[i]*den <= e for i in bad)
                        assert len(bad)*u > t and len(bad) < n
                    if 2*e == den**2:
                        assert n >= 2**a+2
    print(tests, "positive-density cases,", zero, "with zero atoms,",
          half, "at half,", holes, "without a free edge")


def check(p, q, cells, P, a):
    assert min(p+q) > 0 and sum(p) == sum(q) == 1
    row, col = [Q(0)]*len(p), [Q(0)]*len(q)
    for i, j in cells:
        row[i] += q[j]
        col[j] += p[i]
    assert sum(x*r for x, r in zip(p, row)) == P
    # K is a valid base for the lower certificate at every d,b.
    K = min(max(P**a/row[i], P/col[j]) for i, j in cells)
    assert K > 1
    return K


def obstructions():
    examples = occupied = 0
    for a in range(1, 11):
        for P in (Q(1, 2), Q(1, 2) + Q(1, 2**(2*a+4))):
            if 2*P**a > 1:
                continue
            m = 1//(P**a)+1
            assert m*P**a > 1 >= (m-1)*P**a and 2*P-1 < P/m
            if P == Q(1, 2):
                assert m == 2**a+1
            beta = (P**a-Q(1, m))/2
            h = (1-beta-P)/(1-2*beta-(1-beta)/m)
            p = [h/m]*m+[1-h]
            q = [(1-beta)/m]*m+[beta]
            cells = [(i, i) for i in range(m)]
            cells += [(i, m) for i in range(m)]+[(m, i) for i in range(m)]
            K = check(p, q, cells, P, a)
            if P == Q(1, 2):
                x = 2**a
                assert K == 1+Q(1, 2*(x+1)*(x*x-1))
            if a == 2 and P == Q(1, 2):
                print("six letters at half:", p, q, "K =", K)
            examples += 1
            occupied += len(cells)
        for P in (Q(1, 100), Q(1, 3), Q(499, 1000)):
            beta = P**a/2
            L = (P-beta)/(1-2*beta)
            check([1-L, L], [beta, 1-beta], [(0, 0), (1, 1)], P, a)
            examples += 1
            occupied += 2
    print(examples, "full-support witnesses,", occupied, "occupied entries")


def uniform_spectrum():
    """Compare to the original two rectangular cuts, not the new roots."""
    tests = margins = 0
    for a in range(1, 8):
        r = 2**a
        first = {1: 12, 2: 78, 3: 402, 4: 1826}.get(a, 8*r*r-15*r+2)
        top = (8*r-14)*r
        holes = {1: [], 2: [], 3: [408], 4: [1838, 1840]}.get(
            a, list(range(top-20, top+1, 2)))
        checks = (list(range(2, first+6*r, 2)) if a <= 5 else
                  list(range(first-2*r, first+6*r, 2)))
        checks += [2**(2*a+4), 2**(2*a+6)]
        for n in checks:
            m, s = n//2, (n-1)//r
            area = n*m
            success = False
            # With k=m+x, the row cut requires x<=s, even
            # ignoring the cost of high columns.
            for x in range(1, min(m, s)+1):
                k = m+x
                t = (n+x)//(x+1)
                margins += 1
                assert t*k+(n-t)*(m-1) >= area
                assert (t-1)*k+(n-t+1)*(m-1) < area
                if k*s+(n-k)*(n-t) >= area:
                    success = True
                    break
            assert success == (n >= first and n not in holes), (a, n)
            tests += 1
        print("a =", a, "first order =", first, "returning safe orders =", holes)
    print(tests, "uniform half-area checks;", margins, "cut margins")


if __name__ == "__main__":
    small()
    obstructions()
    uniform_spectrum()
