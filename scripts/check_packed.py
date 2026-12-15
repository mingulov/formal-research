"""Independent physical-window rank and residual checks for packed clocks."""
from itertools import combinations, permutations
from random import Random

from check_star import eliminate


def test(order, length, *, alias=False, omit=False, flip=False):
    r = len(order)
    s = r - 1
    n = r * length
    pairs = list(combinations(range(s), 2))
    ids = list(range(n))
    if alias:
        assert length >= 6
        ids[3*r] = ids[0]  # Distant singleton repeat, but separate phase variables.
    rows = []
    for start in range(n):
        pos = {order[j % r]: j % n for j in range(start, start + r)}
        key = {a: ids[i] for a, i in pos.items()}
        for i in range(s):
            row = {("phase", i, v): 1 for v in pos.values()}
            row["hub", i, key[i], key[s]] = 2
            for a, b in pairs:
                if i not in (a, b):
                    continue
                if not omit or (a, b) != (0, 1):
                    row["mask", a, b, key[a], key[b]] = 2
                row["trigger", a, b, key[a], key[b], key[s]] = 1 if i == a or flip else 2
            rows.append(row)
    triggers = {x for row in rows for x in row if x[0] == "trigger"}
    groups = {pair: [x for x in triggers if x[1:3] == pair] for pair in pairs}
    assert all(len(group) == 3 * length for group in groups.values())
    rank, constraints = eliminate(rows, lambda key: key[0] != "trigger")
    d = len(pairs)
    if omit:
        assert len(constraints) == d + 1
        return
    assert rank == n*s - d and len(constraints) == d
    uniform = all(len({row.get(key, 0) for key in group}) == 1
                  for group in groups.values() for row in constraints)
    if flip:
        assert not uniform
        return
    assert uniform
    compressed = [{ij: row[group[0]] for ij, group in groups.items() if group[0] in row}
                  for row in constraints]
    assert eliminate(compressed, lambda _: True)[0] == d


def main():
    rng = Random(213654)
    count = 0
    for r in range(3, 6):
        for order in permutations(range(r)):
            for length in (2, 3, 6):
                test(order, length, alias=(length == 6))
                count += 1
    for r in (6, 7, 8, 10, 12, 16):
        for _ in range(10):
            length = rng.randrange(2, 9)
            test(rng.sample(range(r), r), length, alias=(length >= 6))
            count += 1
    for r in range(3, 10):
        order = rng.sample(range(r), r)
        test(order, 3, omit=True)
        test(order, 3, flip=True)
    print(count, "full-rank and trigger-space checks; 14 negative controls")


if __name__ == "__main__":
    main()
