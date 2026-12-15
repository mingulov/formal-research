#!/usr/bin/env python3
"""Direct enumeration of singleton-bridge samplers, pins and negative controls."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def clears(z, s):
    # R_s = 1 - (s-1)/s * s^(-1/(s-1)); exact comparison to a rational.
    return z >= 1 or s*(s*(1-z))**(s-1) <= (s-1)**(s-1)


def audit(s, rows, p, q, sampler="joint"):
    # Early X, s-1 other early sites, later singleton A, later big row B.
    px, py = (1-p, p), (1-q, q)
    r = [sum(py[j] for j in (0, 1) if (x, j) in rows) for x in (0, 1)]
    d = [sum(px[j] for j in (0, 1) if (j, y) in rows) for y in (0, 1)]
    P = sum(x*y for x, y in zip(px, r))
    if not P:
        return None
    direct = clears(P**(s-1), s) if sampler == "joint" else sampler == "direct"
    prior = (px,)*s + (py, py)
    weights = (1,)*(s+1) + (s,)
    choices = [tuple(i for i in range(s+2) if mask >> i & 1) for mask in range(2**(s+2))]
    rates = [P**sum(weights[i] for i in subset) for subset in choices]
    freq = {}
    for z in product((0, 1), repeat=s+2):
        x, a, b = z[0], z[s], z[s+1]
        if (x, a) not in rows or not all((t, b) in rows for t in z[:s]):
            continue
        atoms = [u[v] for u, v in zip(prior, z)]
        mass = prod(atoms)
        if not mass:
            continue
        if not direct:
            floor = 0 if sampler == "unclipped" else P**s
            mass /= P*max(P, d[b])**(s-1)*max(floor, r[x])
        for j, subset in enumerate(choices):
            key = j, tuple(z[i] for i in subset)
            if key not in freq:
                freq[key] = [Q(0), prod(atoms[i] for i in subset)]
            freq[key][0] += mass
    norm = freq[0, ()][0]
    best = min(norm*u/(rates[j]*v) for (j, _), (v, u) in freq.items())
    return clears(best, s), direct, len(freq), best


def controls():
    laws = [Q(0), Q(1, 64), Q(1, 3), Q(1, 2), Q(7, 8), Q(63, 64), Q(1)]
    direct = tilted = scopes = 0
    for s in range(2, 5):
        for mask, p, q in product(range(1, 16), laws, laws):
            rows = {(x, y) for x in (0, 1) for y in (0, 1) if mask >> (2*x+y) & 1}
            test = audit(s, rows, p, q)
            if test is None:
                continue
            good, dense, n, _ = test
            assert good, (s, mask, p, q, test)
            scopes += n
            direct += int(dense)
            tilted += int(not dense)
    # Pure conditioning fails on equality. Removing the earlier clipping
    # threshold is a different failure, witnessed by a single missing pair.
    for mode, rows in (("direct", {(0, 0), (1, 1)}),
                       ("unclipped", {(0, 0), (0, 1), (1, 1)})):
        bad = []
        for s, p, q in product((2, 3, 4), laws[1:-1], laws[1:-1]):
            ans = audit(s, rows, p, q, mode)
            if not ans[0]:
                bad.append((s, p, q, ans[-1]))
        print(mode, "misses", len(bad), "example", bad[:1])
        assert bad
    print(f"{direct} dense, {tilted} tilted; {scopes} positive sampler cylinders")


if __name__ == "__main__":
    controls()
