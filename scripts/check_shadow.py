"""Exact integer checks on small simple hosts; no script output is a proof input.

Use the directed graph on ordered (r-1)-vertex windows, not the
coordinate sweep on allowed r-tuples used for the Lean proof.
"""
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial


def systems(n, r):
    # One representative per nonempty host up to relabelling.
    edges = list(combinations(range(n), r))
    unseen = set(range(1, 1 << len(edges)))
    while unseen:
        mask = min(unseen)
        graph = [e for i, e in enumerate(edges) if (mask >> i) & 1]
        yield graph
        for perm in permutations(range(n)):
            image = [tuple(sorted(perm[v] for v in e)) for e in graph]
            unseen.discard(sum(1 << edges.index(e) for e in image))


def checks(n, r, graph):
    p = Fraction(factorial(r) * len(graph), n**r)
    arcs = [(w[:-1], w[1:]) for e in graph for w in permutations(e)]
    states = sorted({v for v, _ in arcs})
    step = [(states.index(v), states.index(w)) for v, w in arcs]
    sizes = {2, 3, 5, 11, 23, 47, 97}
    traces = dict.fromkeys(sizes, 0)
    for i in range(len(states)):
        ways = [int(j == i) for j in range(len(states))]
        for t in range(1, r*max(sizes)+1):
            nxt = [0]*len(states)
            for v, w in step:
                nxt[w] += ways[v]
            ways = nxt
            if t % r == 0 and t // r in sizes:
                traces[t // r] += ways[i]
    for length, count in traces.items():
        density = Fraction(count, n**(r*length))
        ratio = density / p**(r*length)
        # Even the stronger unrounded shadow factor (n/(n-1))^mr.
        gain = Fraction(n, n-1)**(r*(length-2))
        assert gain <= ratio * n**(r*(r+1)) * p**(3*r-1)
        assert gain <= ratio * p**(4*r - (r+1)*2**r)
    return len(sizes)


if __name__ == "__main__":
    cases = tests = 0
    for rank in [3, 4]:
        for order in range(rank, 6):
            for host in systems(order, rank):
                cases += 1
                tests += checks(order, rank, host)
    print(cases, "simple hosts up to isomorphism;", tests, "pairs of bounds")
