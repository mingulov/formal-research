#!/usr/bin/env python3
"""Exact controls for the independent-price and support-cover theorems."""
from fractions import Fraction as Q
from itertools import product


def ternary():
    """Two distinct late copies first, then the two-subset reduction.

    Widths a=b=2, multiplicity d=2. Both priors have full support.
    Raw search enumerates each later support separately and chooses
    earlier supports by enumerating admissible subsets of the alphabet.
    """
    sets = range(1, 8)
    left = (Q(1, 5), Q(3, 10), Q(1, 2))
    right = (Q(2, 3), Q(1, 4), Q(1, 12))
    mass = lambda p, s: sum(p[i] for i in range(3) if s >> i & 1)
    l = {s: mass(left, s) for s in sets}
    r = {s: mass(right, s) for s in sets}
    count = raw = nonunit = 0
    for mask in range(1, 512):
        rows = [mask >> (3*i) & 7 for i in range(3)]
        P = sum(left[i]*mass(right, rows[i]) for i in range(3))
        pay = {s: max(1, P**2 / r[s]) for s in sets}
        feasible = {
            y: [x for x in sets if all(rows[i] & y == y
                                       for i in range(3) if x >> i & 1)]
            for y in sets
        }
        cost = {y: min(max(1, P/l[x]) for x in xs)
                for y, xs in feasible.items() if xs}
        best = compact = None
        for u, v, h in product(sets, repeat=3):
            if u | v | h not in cost:
                continue
            raw += 1
            c = cost[u | v]*cost[h]*cost[u | v | h]*pay[u]*pay[v]*pay[h]
            if best is None or c < best:
                best = c
            if u == v and (compact is None or c < compact):
                compact = c
        assert best == compact and best is not None
        count += 1
        nonunit += best > 1
    print(count, "ternary instances;", raw, "feasible ordered support triples;",
          nonunit, "nonunit optima")


def tuned(a):
    """Compute every fee to power a-1: P^(a-1)=1/2 makes these rational."""
    m, d, n = 2*a, 2*a, a-1
    first = {k: max(1, Q(1, 2)*Q(m, m-k)**n) for k in range(1, m)}
    later = {k: max(1, Q(m-1, 2*k)**n) for k in range(1, m)}
    # q=P/(1-1/m) is a valid real-label mass. Each neighborhood
    # contains at least m-a letters, hence has mass >= P^a=P/2.
    assert Q(m-1, m)**n >= Q(1, 2)
    assert Q(m-a, m-1) >= Q(1, 2)
    predicted = ((2**n*Q(1, 2))**a *
                 (Q(1, 2)*Q(a, a-1)**n)**n * Q(m-1, 4)**n)
    assert predicted >= (Q(2**a*(2*a-1), 16))**n
    scores = {}
    for k, h in product(range(1, m), repeat=2):
        subtotal = first[k]**n * first[h]**n * later[k]**d * later[h]
        # For fixed sizes, nesting gives the smallest union.
        score = subtotal*first[max(k, h)]
        assert score >= predicted
        if score == predicted:
            assert (k, h) == (a, 2)
        if a <= 4:
            for union in range(max(k, h), min(m-1, k+h)+1):
                scores[k, h, union] = subtotal*first[union]
    assert first[a]**a * first[2]**n * later[2] == predicted
    if not scores:
        return 0
    examined = 0
    for y, h in product(range(1, 1 << m), repeat=2):
        c = scores.get((y.bit_count(), h.bit_count(), (y | h).bit_count()))
        if c is None:
            continue
        examined += 1
        assert c >= predicted
        assert (c == predicted) == (y.bit_count() == a and h.bit_count() == 2 and h & y == h)
    return examined


def queries():
    n = 0
    for m in range(1, 13):
        for a in range(1, 10):
            # P^a=1/2. Test every nonempty support of the later query.
            # For k queried positions the entire row has prior mass (k/m)*2^-k.
            implied = []
            for mask in range(1, 1 << m):
                k = mask.bit_count()
                implied.append(Q(m * 2**k, 4*k))
                n += 1
            assert min(implied) == Q(m, 2)
    print(n, "Boolean query supports with widths")


if __name__ == "__main__":
    ternary()
    counts = [tuned(a) for a in range(3, 25)]
    print(len(counts), "exact powered optima;", sum(counts),
          "explicit admissible subset pairs at a=3,4")
    queries()
