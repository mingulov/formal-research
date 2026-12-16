"""Independent rational checks for the gap-sensitive price comparison.

The examples test the finite wall lemma for its abstract scalar L, not
a claim that these rational L equal b/(1+log b) for integer b. All
probabilities, candidate crossings and tariffs below are exact.
Run with python3 -B scripts/check_saddle.py.
"""

from fractions import Fraction as F
from itertools import combinations


def check(a, scale):
    r = 2**a
    m = r - 1
    M = r + 1
    u = F(1, r)
    eps = u**2 / (32 * a)
    alpha = eps * u / (128 * M)

    # Prices at a strictly positive overshoot.
    gap = eps / scale
    P = 3 * u / 4
    Q = (1 + gap - 2 * P) / m
    assert 0 < eps <= P and P + eps <= Q <= u
    assert 1 < 2 * P + m * Q <= 1 + eps / 16

    # Make all singleton prices strictly too low for the direct routes.
    H = P - gap / (2 * M)
    A = Q - gap / (2 * M)
    g = 2 * H + m * A - 1
    assert 0 < H < P < A < Q and g == gap / 2
    q = [H, 1 - H - m * A] + [A] * m
    D = a * (1 - 2 * H) / g
    L = 2 * M * D / alpha
    tau = 1 / (32 * L)
    delta = a / (2 * L)
    bridge = D / (2 * L)
    xi = delta + bridge
    assert 0 < tau <= F(1, 32) and 2 * (a + (m + 1) * D) <= L
    assert 2 * bridge * (g * L) == a * (1 - 2 * H)

    p = [F(1, 2) + xi - m * bridge, F(1, 2) - xi] + [bridge] * m
    assert min(q) >= alpha * tau and min(p) > 0
    assert sum(q) == sum(p) == 1
    col = [set(range(M)) - {1}, {1}] + [{1, i} for i in range(2, M)]

    def mass(rows):
        return sum(p[x] for x in rows)

    E = list(map(mass, col))
    assert E == [F(1, 2) + xi, F(1, 2) - xi] + [F(1, 2) - delta] * m
    assert sum(q[j] * E[j] for j in range(M)) == F(1, 2)
    for x in range(M):
        row = [j for j in range(M) if x in col[j]]
        w = sum(q[j] for j in row)
        if p[x] >= alpha:
            assert all(w < u or E[j] < F(1, 2) - tau for j in row)
            assert all(w < P or E[j] < F(1, 2) for j in row)

    # Checking pairs suffices here. Any Q-heavy support contains two
    # labels and both common masses can only decrease upon enlargement.
    assert max(q) < Q
    pairs = 0
    for i, j in combinations(range(M), 2):
        common = col[i] & col[j]
        assert mass(common) < F(1, 4) or mass(common & col[0]) < alpha * tau
        pairs += 1

    missing = [i for i in range(1, M)
               if all(p[x] < alpha * tau for x in col[0] & col[i])]
    assert missing == [1]
    assert (H - q[1]) * xi >= eps * tau / 2
    assert max(q[2:]) == A
    g2 = 2 * P + m * A - 1
    charge = 128 * M / eps * (g2 * L)
    assert g2 > 0 and charge >= 1
    for i in range(2, M):
        assert E[i] >= F(1, 4)
        assert charge * mass(col[i] & col[0]) >= F(1, 2)
        assert charge * p[i] >= F(1, 2) and H + A >= u
    return pairs


if __name__ == "__main__":
    counts = [check(a, s) for a in range(2, 9) for s in (16, 32, 1024, 2**30)]
    print(len(counts), "positive walls with no direct route;", sum(counts),
          "support-pair checks; unique residual and both payments verified")
