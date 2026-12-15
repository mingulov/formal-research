"""Independent finite checks for the color and order arguments.

Only the zero-sum geometry and phase readout are assumed in the first
two tests. The response is a table, not a homomorphism-count oracle.
Decimal work at the end is a diagnostic only, never a proof input.
"""
from collections import defaultdict
from decimal import Decimal as D, localcontext
from itertools import combinations, permutations, product
from math import factorial
from random import Random


def balanced(r, q):
    # Enumerate ordered tuples without solving the zero-sum equation.
    tuples = [x for x in product(range(q), repeat=r) if sum(x) % q == 0]
    assert len(tuples) == q ** (r-1)
    for i, j in combinations(range(r), 2):
        assert sum(x[i] == x[j] for x in tuples) == q ** (r-2)
    good = sum(len(set(x)) == r for x in tuples)
    assert q**(r-1) - r*r*q**(r-2) <= good
    return good


def simple(q, ids, length, seed):
    # One phase pair, three colors on each edge. Roles determined by
    # sorting colors. Generate actual unordered edges and every ordering.
    rng = Random(seed)
    table = {i: (rng.randrange(3), rng.randrange(3))
             for i in product(range(ids), repeat=3)}
    labels = [(c, i, a, b) for c in range(q) for i in range(ids)
              for a, b in product(range(3), repeat=2)]
    links = defaultdict(list)
    edges = 0
    for triple in combinations(labels, 3):
        colors, key, a, b = zip(*triple)
        if len(set(colors)) < 3 or sum(colors) % q:
            continue
        if (sum(a) % 3, sum(b) % 3) != table[key]:
            continue
        edges += 1
        for u, v, w in permutations(triple):
            links[(u, v)].append(w)
    valid = balanced(3, q)
    assert factorial(3) * edges == valid * ids**3 * 9**2
    assert all(len(options) == ids for options in links.values())
    # Count closed walks one physical window at a time. Independently
    # count solutions by testing all free initial phases and selected IDs.
    walks = 0
    for start in links:
        layer = {start: 1}
        for _ in range(3*length):
            nxt = defaultdict(int)
            for pair, count in layer.items():
                for w in links[pair]:
                    nxt[(pair[-1], w)] += count
            layer = nxt
        walks += layer.get(start, 0)
    expected = 0
    for order in permutations(range(3)):
        for letters in product(range(ids), repeat=3*length):
            rhs = []
            for t in range(3*length):
                positions = sorted(range(t, t+3), key=lambda j: order[j % 3])
                rhs.append(table[tuple(letters[j % len(letters)] for j in positions)])
            # Differences telescope in each residue. This test also
            # includes repeated IDs, with at most 9^2 free initial phases.
            good = all(sum(rhs[t][j] - rhs[t-1][j]
                           for t in range(i, len(rhs), 3)) % 3 == 0
                       for j in (0, 1) for i in range(3))
            expected += good * 9**2
    assert walks == expected * (valid // 6)
    return edges, walks


def schedule(r, length, fraction):
    # Check scale and loss accounting without generating giant hosts.
    # This uses a supplied decimal value of pi, NOT a proof of the gap.
    pi = D("3.14159265358979323846264338327950288419716939937510")
    f = 1 - (-2*pi/D(3).sqrt()).exp()
    d = (r-1)//2
    s = -fraction*d*f.ln()/D(9).ln()
    speed = 1/(f**d * D(9)**s)
    colors = D(2*r**3 * length)
    exponent = 2+r+2*(int(s)+1)
    copies = int(exponent * colors.ln() / speed.ln()) + 1
    k = 1+int(D(9)**(r-1)/f**d)
    ids = D(r*length**2)*D(k)**copies
    assert (copies-1)*speed.ln() <= exponent*colors.ln() < copies*speed.ln()
    assert ids*(f**d)**copies >= r*length**2 * D(9)**((r-1)*copies)
    # Compare logs after cancelling the common (colors*9^copies)^(-n).
    left = D(2).ln() + r*colors.ln() + d*copies*f.ln()
    right = (r*length+s)*(1-D(r*r)/colors).ln() - s*(colors.ln()+copies*D(9).ln())
    assert left < right


if __name__ == "__main__":
    color_cases = 0
    for r in range(3, 7):
        for q in range(2, 10):
            balanced(r, q)
            color_cases += 1
    toy = [simple(q, i, length, seed)
           for seed, (q, i, length) in enumerate([(5, 1, 2), (7, 1, 3), (6, 2, 2), (7, 2, 3)])]
    checks = 0
    with localcontext() as ctx:
        ctx.prec = 70
        ctx.Emax, ctx.Emin = 999999999, -999999999
        for r in (3, 4, 5, 8, 15, 32):
            for length in (2, 3, 11, 1000, 10**12):
                for f in (D(0), D("0.5"), D("0.95")):
                    schedule(r, length, f)
                    checks += 1
    print(color_cases, "zero-sum counts;", checks, "parameter schedules")
    print("Physical edge/walk counts:", toy)
