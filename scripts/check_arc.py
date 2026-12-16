"""Independent arithmetic checks for the unrestricted order-729 obstruction.

Use the field routines of check_odd, ordinary Pascal rows, and direct
coefficient extraction. The checker does not need the Kummer pruning in Lean.
It checks the pivots, not all colorings; the proof handles the quantifiers.
"""
from collections import Counter

from check_odd import arithmetic


# (m,n,h,d,w) means: extract the scale character h+d and translation
# exponent h; only (m,n) and its transpose survive, each with weight w.
ROWS = [
    (728, 728, 723, 5, 1),
    (701, 485, 728, 458, 1),
    (674, 242, 458, 458, 1),
    (484, 404, 727, 161, 2),
    (458, 458, 728, 188, 2),
    (476, 476, 728, 224, 1),
    (593, 593, 593, 593, 1),
    (721, 483, 726, 478, 1),
    (431, 431, 674, 188, 2),
    (403, 377, 727, 53, 2),
    (557, 215, 719, 53, 1),
    (467, 467, 710, 224, 1),
    (401, 401, 728, 74, 1),
    (395, 395, 719, 71, 2),
    (455, 455, 728, 182, 2),
    (602, 602, 656, 548, 2),
    (480, 480, 477, 483, 1),
    (720, 240, 723, 237, 1),
    (564, 188, 699, 53, 1),
    (478, 402, 726, 154, 1),
    (440, 440, 710, 170, 1),
    (422, 422, 674, 170, 1),
    (430, 430, 673, 187, 1),
    (376, 376, 727, 25, 1),
    (590, 214, 700, 104, 2),
    (560, 224, 716, 68, 1),
    (554, 206, 710, 50, 1),
    (640, 152, 724, 68, 2),
    (452, 452, 722, 182, 2),
    (374, 374, 728, 20, 2),
    (392, 392, 728, 56, 2),
    (575, 575, 575, 575, 2),
    (521, 521, 494, 548, 2),
    (703, 477, 703, 477, 2),
    (413, 413, 656, 170, 1),
    (605, 605, 713, 497, 1),
    (471, 471, 723, 219, 2),
    (561, 561, 561, 561, 1),
    (399, 399, 723, 75, 1),
    (551, 317, 551, 317, 2),
    (465, 465, 708, 222, 1),
    (663, 429, 672, 420, 2),
    (397, 397, 721, 73, 2),
    (639, 213, 723, 129, 2),
    (443, 443, 722, 164, 2),
    (437, 293, 683, 47, 2),
    (425, 425, 668, 182, 2),
    (393, 393, 726, 60, 2),
    (389, 389, 722, 56, 2),
    (383, 383, 710, 56, 2),
    (371, 371, 722, 20, 2),
    (373, 373, 726, 20, 2),
    (702, 234, 459, 477, 1),
    (596, 596, 677, 515, 2),
    (578, 578, 659, 497, 1),
    (468, 468, 711, 225, 1),
    (510, 510, 510, 510, 1),
    (524, 524, 551, 497, 1),
    (462, 462, 705, 219, 2),
    (558, 186, 588, 156, 2),
    (460, 396, 711, 145, 2),
    (434, 434, 704, 164, 2),
    (416, 416, 668, 164, 2),
    (410, 410, 656, 164, 2),
    (380, 380, 704, 56, 2),
    (606, 606, 720, 492, 2),
    (444, 444, 720, 168, 2),
    (600, 304, 628, 276, 2),
    (390, 390, 720, 60, 2),
    (588, 588, 672, 504, 2),
    (438, 438, 708, 168, 2),
    (550, 194, 706, 38, 1),
    (388, 372, 720, 40, 1),
    (546, 182, 658, 70, 1),
    (384, 384, 708, 60, 2),
    (420, 420, 672, 168, 2),
    (370, 370, 720, 20, 2),
    (364, 364, 708, 20, 2),
]


def main():
    add, mul, power, roots = arithmetic(6)
    t = next(x for x in roots if power(x, 3) == add(x, 1))
    i = next(x for x in roots if power(x, 2) == 2)
    u = power(t, 4)
    seed = [1, u, power(u, 3), power(u, 9), mul(2, i), i]
    assert len(set(seed)) == 6 and 0 not in seed

    def total(xs):
        y = 0
        for x in xs:
            y = add(y, x)
        return y

    def weight(n):
        return sum((n // (3**j)) % 3 for j in range(6))

    def orbit(n):
        return {(n * 3**j - 1) % 728 + 1 for j in range(6)}

    moments = [total(power(x, a) for x in seed) for a in range(729)]
    assert moments[:6] == [0, 0, 0, 0, 0, 2]
    for a, p in enumerate(moments):
        triple = 412197 // 3**(a % 13) % 3
        pair = 11 // 3**(a % 4) % 3
        assert p == (1 + triple + pair) % 3

    top = [total(power(add(v, x), 728) for x in seed) for v in range(729)]
    assert Counter(top) == {0: 723, 2: 6}
    assert all(mul(x, x) == mul(2, x) for x in top)
    # Polynomial coefficients indexed by the actual translation exponent.
    rows = []
    choose = [1]
    for n in range(729):
        rows.append({n-a: (b * moments[a]) % 3
                     for a, b in enumerate(choose) if b * moments[a] % 3})
        choose = [1] + [(a+b) % 3 for a, b in zip(choose, choose[1:])] + [1]

    def coefficient(m, n, h):
        # A positive exponent h can also be obtained by reducing h+728.
        return sum(w * (rows[n].get(h-k, 0) + rows[n].get(h+728-k, 0))
                   for k, w in rows[m].items()) % 3

    gone = set()
    checks = 0
    for m, n, h, d, w in ROWS:
        assert 1 <= h <= 728 and 1 <= d <= 728 and 728 <= h+d < 1456
        assert n in orbit(m) and m not in gone and w in (1, 2)
        for a in range(1, 729):
            b = (h+d-a-1) % 728 + 1
            if a in gone or b in gone:
                continue
            checks += 1
            assert coefficient(a, b, h) == (w * ((a, b) == (m, n)) +
                                              w * ((a, b) == (n, m))) % 3
        gone |= orbit(m)
    assert gone == {x for x in range(1, 729) if weight(x) >= 6}
    assert all(a in gone or (728-a or 728) in gone for a in range(1, 729))
    print("seed:", seed, "top values:", dict(Counter(top)))
    print("pivots, active ordered pairs, removed exponents:", len(ROWS), checks, len(gone))
    print("by ternary weight:", dict(sorted(Counter(map(weight, gone)).items())))


if __name__ == "__main__":
    main()
