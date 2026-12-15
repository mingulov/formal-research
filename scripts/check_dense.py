"""Physical-window controls for dense witnesses. Standard library only.

No Lean-generated fixtures. The finite chart enumeration is at q = 0;
it tests the counting identities, not the strict excess theorem.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial, perm
from random import Random


def labels(n, seq=(0,), top=0):
    """One word for each equality relation on n positions."""
    if len(seq) == n:
        yield seq
        return
    for v in range(top + 2):
        yield from labels(n, seq + (v,), max(top, v))


def nearby(r, length):
    n = r * length
    return [(u, v) for u, v in permutations(range(n), 2)
            if u % r != v % r and (u // r - v // r) % length in (0, 1, length - 1)]


def faces(r, length):
    n = r * length
    all_faces, stamps = set(), []
    for i in range(n):
        positions = tuple((i + t) % n for t in range(r))
        for j in range(r):
            face = positions[:j] + positions[j+1:]
            all_faces.add(frozenset(face))
            if j:
                stamps.append((i // r, face))
    assert len(stamps) == len(all_faces) == n * (r - 1)
    assert {frozenset(s) for _, s in stamps} == all_faces
    return stamps


def inspect(r, length, arcs, stamps, x):
    groups = defaultdict(list)
    for u, v in arcs:
        groups[x[u], x[v]].append((u, v))
    bad = [g for g in groups.values() if len(g) > 1]
    b = sum(map(len, bad))
    # Greedy maximal packing, not maximum. A spoiled arc must not
    # charge nonadjacent blocks in the chart count.
    touch, k = set(), 0
    for g in bad:
        for e, f in combinations(g, 2):
            if touch.isdisjoint(e) and touch.isdisjoint(f):
                touch.update(e + f)
                k += 1
    assert b <= 8 * (6 * r) * k
    skip = {i for g in bad for u, _ in g
            for i in (u // r, (u // r - 1) % length)}
    keys = [frozenset(x[i] for i in s) for block, s in stamps if block not in skip]
    assert all(len(key) == r - 1 for key in keys)
    assert len(set(keys)) == len(keys) >= len(stamps) - 2 * r * r * b
    return b, sum(len(g) * (len(g) - 1) for g in bad)


def relations(r, length):
    n = r * length
    arcs, stamps = nearby(r, length), faces(r, length)
    tally = Counter()
    for x in labels(n):
        b, repeats = inspect(r, length, arcs, stamps, x)
        tally[max(x) + 1, b, repeats] += 1
    # Exact first moment vs exponential tail with the full chart price.
    c, degree = factorial(r) ** (2*r*r), 6*r
    m = 4 * (r * degree) * (2 * degree + r * degree) * c ** (8 * degree)
    size = m * length
    weights = {d: perm(size, d) for d in range(1, n+1)}
    total, moment, weighted = 0, 0, 0
    for (d, b, repeats), freq in tally.items():
        w = freq * weights[d]
        total += w
        moment += w * repeats
        if b:
            weighted += w * c**b
    assert total == size**n
    assert weighted <= 2 * c ** (8*degree) * moment <= total // 2
    print("r, blocks:", r, length, "equality relations:", sum(tally.values()))


def atlas():
    # r=3, four IDs: the three charts of a triangle must prescribe
    # one injective map from the IDs into three roles.
    ids = range(4)
    pairs = tuple(combinations(ids, 2))
    options = tuple(permutations(range(3), 2))
    poss = tuple(combinations(ids, 3))
    wants = {edge: [tuple((pairs.index(pair), tuple(dict(zip(edge, order))[j] for j in pair))
                          for pair in combinations(edge, 2)) for order in permutations(range(3))]
             for edge in poss}
    histogram = Counter()
    for bank in product(options, repeat=6):
        graph = frozenset(edge for edge in poss
                          if any(all(bank[p] == val for p, val in req) for req in wants[edge]))
        histogram[graph] += 1
    count = sum(histogram.values())
    assert count == 6**6
    edges = sum(6 * len(g) * freq for g, freq in histogram.items())
    assert F(edges, count * 4**3) == F(perm(4, 3), 4**3 * 6**2)
    for n in (6, 9):
        # Direct homomorphism counting compared to independent, global
        # chart demands derived from the physical cycle positions.
        direct, by_demand, legal, clashing = 0, 0, 0, 0
        for word in product(ids, repeat=n):
            w = word + word[:2]
            faces = frozenset(tuple(sorted(w[i:i+3])) for i in range(n))
            if any(len(set(t)) < 3 for t in faces):
                continue
            legal += 1
            hits = sum(freq for graph, freq in histogram.items() if faces <= graph)
            direct += hits
            req = defaultdict(set)
            for i in range(n):
                for a, b in combinations(range(i, i+3), 2):
                    j, k = (a, b) if w[a] < w[b] else (b, a)
                    req[w[j], w[k]].add((j % 3, k % 3))
            if any(len(v) > 1 for v in req.values()):
                clashing += 1
                assert not hits
            else:
                expected = 6 * 6 ** (6 - len(req))
                assert hits == expected
                by_demand += expected
        assert direct == by_demand > 0
        assert (legal, clashing, direct) == {6: (96, 0, 33696), 9: (528, 288, 38880)}[n]
        print("atlases:", count, "n:", n, "legal words:", legal,
              "inconsistent:", clashing, "walks:", direct)


def stress():
    rng = Random(8295)
    reps = 0
    for r in range(3, 10):
        for length in (2, 3, 4, 6, 9, 15):
            arcs, stamps = nearby(r, length), faces(r, length)
            n = r * length
            for alphabet in (r, n, n*n):
                for _ in range(6):
                    inspect(r, length, arcs, stamps, [rng.randrange(alphabet) for _ in range(n)])
                    reps += 1
            if length >= 6:
                x = list(range(n))
                x[3*r] = x[0]  # Singleton reuse need not spoil any local pair.
                assert inspect(r, length, arcs, stamps, x) == (0, 0)
                x[3*r+1] = x[1]
                assert inspect(r, length, arcs, stamps, x)[0] > 0
    print("additional layouts:", reps, "remote-singleton/pair controls passed")


if __name__ == "__main__":
    for params in ((3, 2), (3, 3), (4, 2)):
        relations(*params)
    atlas()
    stress()
