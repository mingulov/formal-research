"""Independent arithmetic checks for the missing moment and two explicit failures
of the old half-field projection. No floating-point or external algebra package.
Run from the repository root: python3 -B scripts/check_twice.py.
"""
from collections import Counter
from itertools import product

from check_odd import arithmetic


def small_lists():
    add, mul, power, _ = arithmetic(2)
    table = [[power(x, j) for j in range(47)] for x in range(9)]
    times = [[mul(a, x) for x in range(9)] for a in range(3)]
    plus = [[add(x, y) for y in range(9)] for x in range(9)]
    tested = cases = 0
    interesting = Counter()
    # Multiplicities reduce modulo three. A pattern can be padded by triples.
    for r in product(range(3), repeat=9):
        count = sum(r)
        if count % 3:
            continue

        def moment(j):
            ans = 0
            for x, a in enumerate(r):
                ans = plus[ans][times[a][table[x][j]]]
            return ans

        for ell in range(max(1, count//3), 9):
            tested += 1
            b = 3*ell-1
            if any(moment(j) for j in range(b)):
                continue
            cases += 1
            assert plus[moment(2*b)][power(moment(b), 2)] == 0
            assert (moment(2*b) == 0) == (count == 0)
            if count:
                interesting[ell] += 1
    print('F9 feasible residue/length pairs, passing old prefix, nontrivial by length:',
          tested, cases, sorted(interesting.items()))


def newton(a):
    # a[0]=1, a[k] is coefficient of X^(n-k) of a monic polynomial.
    n = len(a)-1
    p = [n % 3]
    for k in range(1, 2*n-1):
        r = (k*a[k] if k <= n else 0)
        r += sum(a[j]*p[k-j] for j in range(1, min(n,k-1)+1))
        p.append(-r % 3)
    return p


def generic_roots():
    count = 0
    # Over a splitting field, all these polynomials have distinct roots:
    # their formal derivatives are nonzero constants.
    for ell in range(2, 9):
        n = 3*ell
        b = n-1
        for v in product(range(3), repeat=ell):
            for c in (1,2):
                a = [0]*(n+1)
                a[0] = 1
                a[b] = c
                a[3::3] = v
                p = newton(a)
                assert not any(p[:b])
                assert p[b] == c and p[2*b] == -c*c % 3
                assert not any(p[j] for j in range(1,2*b,3))
                count += 1
    print('Newton-sum splitting-field examples:', count)


def old_failure(ell, mod):
    # F_R = F_3[T]/(T^s-mod(T)); T has prime order b here.
    # Its order implies irreducibility since ord_b(3)=s=deg modulus.
    b, s = 3*ell-1, len(mod)
    R = 3**s
    assert b in (11,23) and (R-1)%b == 0
    assert all((3**i-1)%b for i in range(1,s))
    assert R%4 == 3
    zero = (0,)*s
    one = (1,)+(0,)*(s-1)
    root = (0,1)+(0,)*(s-2)

    def plus(x,y):
        return tuple((a+c)%3 for a,c in zip(x,y))

    def neg(x):
        return tuple((-a)%3 for a in x)

    def times(x,y):
        w = [0]*(2*s-1)
        for i,a in enumerate(x):
            if a:
                for j,c in enumerate(y):
                    w[i+j] += a*c
        for i in range(2*s-2,s-1,-1):
            for j,a in enumerate(mod):
                w[i-s+j] += (w[i]%3)*a
        return tuple(a%3 for a in w[:s])

    # F_(R^2) with i^2=-1.
    O, I, T = (zero,zero), (one,zero), (root,zero)

    def add(x,y):
        return plus(x[0],y[0]), plus(x[1],y[1])

    def mul(x,y):
        a,c = x
        d,e = y
        return plus(times(a,d),neg(times(c,e))), plus(times(a,e),times(c,d))

    def power(x,n):
        w = I
        while n:
            if n%2:
                w = mul(w,x)
            x = mul(x,x)
            n //= 2
        return w

    z = (one,one)
    tau = power(z,b)
    assert power(T,b)==I and T != I
    assert power(tau,(R*R-1)//2)==(neg(one),zero)
    # Projection to one F_R coordinate with kernel tau F_R.
    def detected(x):
        return times(x[0],tau[1]) != times(x[1],tau[0])

    xs = [O]+[mul(z,power(T,j)) for j in range(b)]
    assert len(set(xs)) == 3*ell

    def moment(j):
        w = O
        for x in xs:
            w = add(w,power(x,j))
        return w

    assert all(moment(j)==O for j in range(b))
    slope = moment(b)
    assert slope != O and add(slope,tau)==O and not detected(slope)
    assert add(moment(2*b),power(slope,2)) == O
    assert detected(moment(2*b))
    print('old kernel fails, doubled succeeds: ell, input field size, entries:',
          ell, R*R, len(xs))


if __name__ == '__main__':
    small_lists()
    generic_roots()
    old_failure(4, (1,1,-1,1,0))
    old_failure(8, (1,1,1,-1,-1,0,1,0,1,0,0))
