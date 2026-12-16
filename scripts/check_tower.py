"""Independent field checks for the lifted prefix/degree obstruction.
Run from the repository root: python3 -B scripts/check_tower.py.
No arithmetic in these tests assumes the formal theorem.
"""
from itertools import product

from check_odd import arithmetic
from check_trace import signatures


def explicit_six():
    # K = F3[T]/Phi_17, degree 16 since 3 has order 16 modulo 17.
    k, b, q = 16, 17, 3**16
    assert pow(3, 8, b) == b-1 and pow(3, 16, b) == 1
    assert all(pow(3, j, b) != 1 for j in range(1,k))
    zero, one, T = (0,)*k, (1,)+(0,)*15, (0,1)+(0,)*14

    def add(*xs):
        return tuple(sum(col)%3 for col in zip(*xs))

    def neg(x):
        return tuple(-v%3 for v in x)

    def mul(x,y):
        t = [0]*17
        for i,a in enumerate(x):
            for j,c in enumerate(y):
                t[(i+j)%17] += a*c
        # T^16 = -sum_{i<16} T^i.
        return tuple((v-t[16])%3 for v in t[:16])

    def power(x,n):
        y = one
        while n:
            if n%2:
                y = mul(y,x)
            n //= 2
            x = mul(x,x)
        return y

    def moments(X):
        # All prefix tests, the first missing test, and the doubled test.
        M = [add(*(power(x,j) for x in X)) for j in range(2*b+1)]
        assert all(t==zero for t in M[:b])
        assert M[b]!=zero and M[2*b]==neg(mul(M[b],M[b]))

    basic = [zero]+[power(T,i) for i in range(b)]
    assert len(set(basic))==18
    moments(basic)
    assert any(signatures(basic,k,2))  # Contrast with the lifted list.

    # Any nonidentity quintic root lies in the 81-element subfield.
    for coeff in product(range(3), repeat=4):
        v = power(coeff+(0,)*12, (q-1)//5)
        if v not in (zero,one):
            break
    else:
        raise AssertionError('quintic root')
    assert power(v,5)==one and power(v,81)==v
    S = [zero]+[power(v,i) for i in range(5)]
    z = add(power(T,81),neg(T))
    assert z!=zero
    xs = []
    for y in S:
        # (T*y)^81-T*y=z*y, so the sum below is a cubic preimage.
        u = add(*(power(mul(T,y),3**j) for j in range(4)))
        for t in (zero,one,neg(one)):
            x = add(u,t)
            assert add(power(x,3),neg(x))==mul(z,y)
            xs.append(x)
    assert len(set(xs))==18
    moments(xs)
    low = list(signatures(xs,k,3))
    high = list(signatures(xs,k,4))
    assert not any(low) and any(high)
    print('ell=6, k=16, points, zero monomial tests through degree 3, '
          'nonzero degree-4 tests:',len(xs),len(low),sum(bool(x) for x in high))


def three_tower():
    # A different construction: embedded prime-field flats of successive
    # dimensions. Their coordinate moments and degree are checked directly.
    k = 5
    add,_,power,_ = arithmetic(k)
    for m in (1,2,3,4):
        n = 3**m
        S = list(range(n))
        def moment(j):
            value = 0
            for x in S:
                value = add(value,power(x,j))
            return value
        assert all(moment(j)==0 for j in range(n-1))
        assert moment(n-1)!=0
        rows = [tuple(x//3**i%3 for i in range(k)) for x in S]
        low = list(signatures(rows,k,2*m-1))
        high = list(signatures(rows,k,2*m))
        assert not any(low) and any(high)
        print('flat size, zero monomial tests, nonzero first-degree tests:',
              n,len(low),sum(bool(x) for x in high))


def digits():
    # Ternary digit sums bound the additive degree of monomials.
    def w(n):
        return sum(digits_base3(n))
    count = 0
    for a in range(11):
        for ell in range(1,129):
            b = 3*ell-1
            B = 3**(a+1)*ell-1
            assert w(B)==2*a+w(b) and w(2*B)==2*a+w(2*b)
            count += 1
    print('digit recurrences, both powers:',count)


def digits_base3(n):
    while n:
        yield n%3
        n //= 3


if __name__ == '__main__':
    explicit_six()
    three_tower()
    digits()
