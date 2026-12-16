"""Critical cap: force the exceptional peak / double crossing route.

Every comparison is rational. The natural log of any positive integer
is at most its bit length; the inequalities below therefore certify
the required strict inequalities without numerical evaluation.
Run with python3 -B scripts/check_slate.py.
"""

from fractions import Fraction as F
from itertools import combinations


def check(a, d):
    r = 2**a
    M = r + 1
    K = M * (M - 1)
    u = F(1, r)
    s0 = 4 * K
    t = s0 ** (2 * (d + 1))
    b = t * r
    # s^(d+1) = t/(1+log t), so s0 <= s <= s0^2.
    assert s0 ** (d + 1) * (1 + t.bit_length()) <= t

    peak = u / (2 * s0**2)
    q = [peak] + [(1 - peak) / r] * r
    assert max(q) < u and peak < u / s0**2
    assert sum(q) == 1 and min(q) > 0

    xi = F(1, 8 * M)
    deficit = peak * xi / (1 - peak)
    bridge = xi - deficit
    # Rows 0 and 1 are the two bulk rows, 2...r the bridges.
    p = [F(1, 2) + xi - (r - 1) * bridge, F(1, 2) - xi] + [bridge] * (r - 1)
    macro = F(1, 4 * M)
    assert sum(p) == 1 and min(p) > 0 and p[0] >= macro > bridge

    # Exactly one bridge must serve two low columns.
    col = [set(range(M)) - {1}] + [{1, min(i + 2, r)} for i in range(r)]

    def mass(rows):
        return sum(p[x] for x in rows)

    E = list(map(mass, col))
    assert E == [F(1, 2) + xi] + [F(1, 2) - deficit] * r
    assert sum(q[y] * E[y] for y in range(M)) == F(1, 2)
    D = [sum(q[y] for y in range(M) if x in col[y]) for x in range(M)]
    assert all(p[x] < macro or D[x] < u for x in col[0])
    assert all(M * q[y] >= 1 and M * mass(col[y] & col[0]) >= xi / 2
               for y in range(1, M))
    # The near-column payment fails since C=s^d <= t.
    assert 24 * b * deficit > 1 + t.bit_length()
    pairs = 0
    shared = []
    for i, j in combinations(range(1, M), 2):
        assert q[i] + q[j] >= u
        assert mass(col[i] & col[j]) >= F(1, 4)
        if mass(col[i] & col[j] & col[0]) >= xi / (2 * M):
            shared.append((i, j))
        pairs += 1
    assert shared == [(r - 1, r)]
    return pairs


if __name__ == "__main__":
    checks = [check(a, d) for a in range(2, 8) for d in (1, 2, 4, 8)]
    print(len(checks), "full-support examples;", sum(checks), "low pairs;",
          "exactly one significant shared crossing each")
