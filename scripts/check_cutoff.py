#!/usr/bin/env python3
"""Exact half-density controls: direct incidence tables and integer cut screens."""


def obstruct(n, a, rows):
    e = sum(map(len, rows))
    cols = [sum(y in row for row in rows) for y in range(n)]
    assert e == sum(cols)
    return not any(len(row)*n**(2*a-1) >= e**a and n*cols[y] >= e
                   for row in rows for y in row)


def witness(n):
    m = n // 2
    assert n == 2*m
    hub = m
    return [({hub, x, m+x} if x < m else {hub} if x == hub
             else set(range(n)) - {hub}) for x in range(n)]


def first_candidate(a):
    # At P<1 the subcritical interval ends at the first root above 1/2.
    # Only a necessary cut bound is used, never a guessed realization.
    tested = 0
    for n in range(1, 3*2**a+1):
        q = n*n
        for e in range(q//2+1, q+1):
            if e**(a+1) <= (2*e-q)*q**a:
                break
            tested += 1
            l, s = (e-1)//n, (e**a-1)//n**(2*a-1)
            assert n*s < e
            if e > (l+1)*s + (n-l-1)*(n-1):
                continue
            for k in range(l+1, n+1):
                t = (e-n*l+k-l-1)//(k-l)
                if 1 <= t <= n and e <= k*s+(n-k)*(n-t):
                    return tested, (n,e,l,s,k,t)
    raise AssertionError(a)


def scan(n, e, a):
    l, s = (e-1)//n, (e**a-1)//n**(2*a-1)
    for k in range(max(l+1, n-l), n+1):
        t = 1 + (e-1-n*l)//(k-l)
        if t <= n and e <= k*s+(n-k)*(n-t):
            return k, t, l, s
    return None


def fill(n, e, hit):
    k, t, l, s = hit
    m = n-t
    cells = [(i, m+j) for i in range(k) for j in range(min(t, s))]
    cells += [(i, j) for i in range(k, n) for j in range(m)]
    r = max(0, s-t)
    for z in range(min(k*r, m*(l-(n-k)))):
        cells.append((z//r, z%m))
    assert len(cells) == len(set(cells)) >= e
    rows = [set() for _ in range(n)]
    for i, j in cells[:e]:
        rows[i].add(j)
    return rows


def flow(n, k, t, l, s):
    # Independent unweighted unit-augmenting-path oracle. No cut formula.
    start, finish = 2*n, 2*n+1
    residual = [[0]*(2*n+2) for _ in range(2*n+2)]
    for i in range(n):
        residual[start][i] = s if i < k else n
        residual[n+i][finish] = n if i < t else l
        for j in range(n):
            residual[i][n+j] = int(i < k or j >= t)
    area = 0
    while True:
        stack, parent = [start], {start: start}
        while stack and finish not in parent:
            i = stack.pop()
            for j, cap in enumerate(residual[i]):
                if cap and j not in parent:
                    stack.append(j)
                    parent[j] = i
        if finish not in parent:
            return area
        j = finish
        while j != start:
            i = parent[j]
            residual[i][j] -= 1
            residual[j][i] += 1
            j = i
        area += 1


def controls():
    # Each partition can be put in prefix order. The flow ranges over
    # *all* partitions, without assuming k+l>=n or using a chosen t.
    memo = {}
    targets = hits = 0
    for n in range(1, 10):
        for e in range(1, n*n+1):
            for a in range(1, 7):
                l, s = (e-1)//n, (e**a-1)//n**(2*a-1)
                if (n,l,s) not in memo:
                    memo[n,l,s] = max(flow(n, k, t, l, s)
                                      for k in range(n+1) for t in range(n+1))
                hit = scan(n,e,a)
                assert (memo[n,l,s] >= e) == bool(hit)
                targets += 1
                if hit:
                    hits += 1
                    assert obstruct(n, a, fill(n,e,hit))
    print(f"{sum((n+1)**2 for n,_,_ in memo)} independent flows, "
          f"{targets} target areas/widths, {hits} positive reconstructions")
    points = blocks = expanded = 0
    # Compare the scan, with no analytical shortcut, to the closed
    # critical bands. Include the two ends of every interval and gaps.
    for a, c in [(6,3), (7,7), (8,11), (9,15), (10,23)]:
        assert 2*a*(c+1) <= 2**a
        n = c*2**a
        for r in [*range(c//4+3), n//2-1]:
            w = max(0,c-4*r)**2//8
            blocks += int(w>0)
            for t in sorted(set([1, max(w-1,1), max(w,1), w+1, n//2, n])):
                e = n*(n//2+r)+t
                hit = scan(n,e,a)
                assert bool(hit) == (t <= w)
                points += 1
                if hit and n <= 256:
                    assert obstruct(n, a, fill(n,e,hit))
                    expanded += 1
    print(f"{points} window/gap samples, {blocks} nonempty windows, "
          f"{expanded} explicit critical reconstructions")
    assert [e for e in range(1,145) if scan(12,e,2)] == [
        42,49,50,51,52,61,62,63,64,73]


def main():
    controls()
    tables = cases = cells = tested = 0
    for n in range(1, 5):
        for mask in range(1 << (n*n)):
            if 2*mask.bit_count() <= n*n:
                continue
            rows = [{y for y in range(n) if mask >> (x*n+y) & 1} for x in range(n)]
            tables += 1
            for a in range(2, 5):
                cases += 1
                assert not obstruct(n, a, rows)
    print(f"{tables} exhaustive half-dense tables, {cases} table-width cases")
    for a in range(2, 10):
        n = 3*2**a
        count, point = first_candidate(a)
        tested += count
        assert point == (n, n*n//2+1, n//2, 3, n//2+1, 1), point
        for side in [n, n+2]:
            mat = witness(side)
            assert sum(map(len, mat)) == side*side//2+1
            assert obstruct(side, a, mat)
            cells += side*side
        print(f"a={a}: first cut candidate n={n}, e={point[1]}")
    print(f"{tested} exact subcritical cut screens, {cells} explicit witness cells")


if __name__ == "__main__":
    main()
