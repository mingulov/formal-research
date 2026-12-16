"""Independent enumeration on the four-dimensional ternary field."""
from collections import Counter
from itertools import combinations

from check_odd import arithmetic


def planes():
    add, mul, power, roots = arithmetic(4)
    q = len(roots)+1
    neg = lambda x: mul(roots[40], x)
    signs = {mul(i, i) for i in roots}
    subfield = {x for x in range(q) if power(x, 9) == x}
    assert len(subfield) == 9
    poles = [x for x in roots if x < neg(x)]
    lines = {frozenset((0, x, neg(x))) for x in poles}
    spans = {frozenset(add(a, b) for a in u for b in v)
             for u, v in combinations(lines, 2)}
    hyper = {frozenset(add(a, b) for a in u for b in v)
             for u in lines for v in spans if not u <= v}
    assert list(map(len, (lines, spans, hyper))) == [40, 130, 40]
    assert all(len(v) == 27 for v in hyper)
    count = Counter()
    seen = {}
    for u in roots:
        for v in roots:
            w = add(mul(u, power(v, 3)), neg(mul(power(u, 3), v)))
            if not w:
                continue
            count[w] += 1
            pts = frozenset((0, u, neg(u), v, neg(v), add(u, v),
                             neg(add(u, v)), add(u, neg(v)), add(neg(u), v)))
            assert len(pts) == 9
            assert seen.setdefault(pts, mul(w, w)) == mul(w, w)
    assert set(count) == set(roots) and set(seen) == spans
    for pts, slope in seen.items():
        for j in range(9):
            a = 0
            for x in pts:
                a = add(a, power(x, j))
            assert a == (slope if j == 8 else 0)
    assert set(seen.values()) == signs
    print(sum(count.values()), "ordered independent pairs;", len(count),
          "nonzero determinants;", len(signs), "square slopes")
    sizes = []
    for family in (lines, spans, hyper):
        safe = {u for u in family if not signs.intersection(u)}
        sizes.append(len(safe))
        assert all((u in safe) == (not any(z in u for z in seen.values()))
                   for u in family)
    twisted = {frozenset(mul(a, b) for b in subfield) for a in set(roots)-signs}
    assert len(twisted) == 5 and all(u in spans and not u & signs for u in twisted)
    assert sizes[0] == 20 and sizes[1] == 5 and sizes[2] == 0
    print("safe kernels in dimensions 1, 2, 3:", sizes)


if __name__ == "__main__":
    planes()
