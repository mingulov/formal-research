"""Independent arithmetic and incidence checks for variable lengths."""
from check_odd import arithmetic


def small_field():
    add, mul, power, roots = arithmetic(4)
    q = len(roots)+1
    H = {power(x, 8) for x in roots}
    F = {x for x in range(q) if power(x, 9) == x}
    assert len(F) == 9 and len(H) == 10
    assert not (F-{0}) <= H  # the subfield argument is unavailable
    twist = {mul(roots[1], x) for x in F}
    assert not twist & H
    for A in (F, twist, {1, 3, 7, 14, 31}, {0}, set(range(q))):
        h, m = len(H), len(A)
        G = [q*int(x in A)-m for x in range(q)]
        assert sum(G) == 0 and sum(w*w for w in G) == q*m*(q-m)
        energy = 0
        for u in range(q):
            shifts = [mul(x, u) for x in H]
            for z in range(q):
                v = sum(G[add(z, y)] for y in shifts)
                energy += v*v
                if A == twist and u in H and z in A:
                    assert v == -h*m
        assert energy == h*q*q*m*(q-m)
    print("F81: 5 exact affine energy identities; subfield containment rejected")


def fifteen():
    add, mul, power, roots = arithmetic(6)
    Q = 27
    q = len(roots)+1
    assert q == Q**2
    H = {power(x, 14) for x in roots}
    F = {x for x in range(q) if power(x, Q) == x}
    twist = {mul(roots[1], x) for x in F}
    assert len(F) == Q and len(H) == 52 and F-{0} <= H
    assert not H & twist and not twist & {mul(x, x) for x in roots}
    base = [0] + [x for x in roots if power(x, 14) == 1]
    assert len(base) == 15
    slopes = set()
    for z in roots:
        entries = [mul(z, x) for x in base]
        assert len(set(entries)) == 15
        for j in range(15):
            w = 0
            for x in entries:
                w = add(w, power(x, j))
            if j < 14:
                assert w == 0
            else:
                assert add(w, power(z, 14)) == 0
                slopes.add(w)
    assert slopes == H
    print("F729: 728 scaled fifteen-point lists; 52 slopes; all 26 subfield units covered")


def progression():
    for a in range(1, 25):
        length = (9**a+1)//2
        assert length % 2 == 1
        b = 3*length-1
        for j in range(24):
            s = (2*a+1)*(2*j+1)
            assert (pow(3, s, b)+1) % b == 0
        assert (pow(3, 2*(2*a+1), b)+1) % b != 0
    print("576 compatible odd multiples; 24 failed even-multiple controls")


if __name__ == "__main__":
    small_field()
    fifteen()
    progression()
