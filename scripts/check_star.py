"""Round-trip mod-3 elimination on every window of a multi-clock host.

Input: one shared role, 2d leaf roles and possibly one extra.
No use of the reduced equations in the Lean proof. Standard library only.
"""
from itertools import permutations
from random import Random


def eliminate(rows, active):
    basis = {}
    constraints = []
    for row in rows:
        while True:
            col = min((x for x in row if active(x)), default=None)
            if col is None:
                constraints.append(row)
                break
            c = row[col]
            if col not in basis:
                basis[col] = {x: (v*c) % 3 for x,v in row.items()}
                break
            for x,v in basis[col].items():
                val = (row.get(x, 0) - c*v) % 3
                if val:
                    row[x] = val
                else:
                    row.pop(x, None)
    return len(basis), constraints


def test(order, length, omit=None):
    r = len(order)
    n = r * length
    d = (r - 1) // 2
    hub = 2*d
    rows = []
    for start in range(n):
        pos = {order[i % r]: i % n for i in range(start, start + r)}
        for h in (0, 1):
            row = {('P', h, v): 1 for v in pos.values()}
            for i in range(d):
                a, b, c = pos[2*i],pos[2*i+1],pos[hub]
                row[('B',i,a,b,c)] = 2 if h == 0 else 1
                row[('U',i,0,a,c) if h == 0 else ('U',i,1,a,b)] = 2
                if i != omit:
                    row[('U',i,2,b,c)] = 2
            if r % 2 == 0:
                row[('A',h,pos[r-1],pos[hub])] = 2
            rows.append(row)
    triggers = {x for row in rows for x in row if x[0] == 'B'}
    blocks = [[x for x in triggers if x[1] == i] for i in range(d)]
    assert all(len(b) == 3*length for b in blocks)
    rank, constraints = eliminate(rows, lambda x: x[0] != 'B')
    if omit is not None:
        return len(constraints)
    assert rank == 2*n - d, (order, length, rank, d)
    assert len(constraints) == d
    reduced = []
    for rhs in constraints:
        # Each row must be constant on every block separately.
        assert all(len({rhs.get(t,0) for t in b}) == 1 for b in blocks), rhs
        reduced.append({i:rhs[b[0]] for i,b in enumerate(blocks) if b[0] in rhs})
    # Converse: the row space must contain each block indicator.
    assert eliminate(reduced,lambda x: True)[0] == d


def main():
    count = 0
    rng = Random(96681)
    for r in range(3, 7):
        for order in permutations(range(r)):
            for length in (2, 3, 5):
                test(order, length)
                count += 1
    for r in (7, 8, 9, 10, 15, 16, 25, 26, 51, 52):
        for _ in range(12):
            test(rng.sample(range(r), r), rng.randrange(2, 10))
            count += 1
    for i in range(3):
        assert test((4,1,6,0,3,7,5,2), 3, i) == 4
    print(count, "full-rank and trigger-space checks passed")
    print("negative controls: deleting one pair mask leaves 4 constraints, expected 3")


if __name__ == '__main__':
    main()
