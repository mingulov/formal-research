#!/usr/bin/env python3
"""Independent exact-arithmetic controls for Seven.Triangle.

Requires SymPy. No optimization, floating-point arithmetic, grid or
quantum-state sampling. This script is supplementary. The Lean proof does not read the data file.
"""

from collections import defaultdict
import json
from math import comb, lcm
from pathlib import Path
from sympy import Matrix, Rational as R, diag, eye, zeros
from sympy import ZZ
from sympy.polys.rings import ring


def require(cond, label):
    if not cond:
        raise ArithmeticError(label)



def univariate(data, guard=10**10, eps=10**8, verbose=False):
    """Prove the coordinate boxes on the whole interval 0 <= t < 1."""
    _, x = ring('x', ZZ)
    y = 1+x
    d = 4+x

    def bern(a):
        return sum(coeff*comb(len(a)-1,i)*x**i for i,coeff in enumerate(a))

    def price(u,v):
        return v**3+21*u*v**2+35*u**2*v+7*u**3

    def factor(u,v):
        return (3*v**2+5*u*v+u**2)*(3*v+u)**2

    levels = []

    def certify(name, pol, strict=False):
        if not pol:
            require(not strict, name)
            return
        n = pol.degree()
        for i in range(500):
            if min(pol.values()) >= 0 and (not strict or pol.get((0,), 0)>0):
                break
            pol *= y
        else:
            raise ArithmeticError(name)
        levels.append((n,i))
        if verbose:
            print(name, n, i, max(z.bit_length() for z in pol.values()))

    den, top = map(bern, data['root'])
    Y = guard*y*y*den
    lo = (guard*y*y*top - den*x)
    hi = (guard*y*y*top + den*x)
    h = price(x,d)
    certify('root denominator', den, True)
    certify('root lower', lo)
    certify('price lower', 64*d**3*Y**3 - price(lo,Y)*h)
    certify('price upper', price(hi,Y)*h - 64*d**3*Y**3)
    certify('upper at most one', Y-hi)

    # ratio increasing in 1/fac(v), so use opposite bracket endpoints.
    r = 64*factor(x,d)*Y**4
    rl, ru = d*h*factor(hi,Y), d*h*factor(lo,Y)
    certify('ratio numerator', r, True)
    certify('ratio lower denominator', rl, True)
    certify('ratio upper denominator', ru, True)

    def lift(v,q):
        a = r*(6*Y+v)*d - (8*x+24*d)*Y*q
        b = r*(3*Y+8*v)*d + (8*x-24*d)*Y*q
        u = 9*Y*q*d
        return [(x,d), (v,Y), (a,u), (b,u), (x*v,d*Y), (v*a,Y*u)]

    A, B = lift(lo,rl), lift(hi,ru)
    # A true cap first coordinate is nonnegative, so v*A is bounded
    # by the products even if the lower approximation crosses zero.
    A += [(ru,r), (x*ru,d*r)]
    B += [(rl,r), (x*rl,d*r)]
    photos = [bern(row) for row in data['Q']]
    f = photos[0]
    certify('denominator', f, True)
    for i, ((a,b),(c,e)) in enumerate(zip(A,B),1):
        m = photos[i]
        certify(f'lower {i}', (a*f-b*m)*eps*y*y+x*b*f)
        certify(f'upper {i}', (e*m-c*f)*eps*y*y+x*e*f)

    print('univariate checks:', len(levels), 'max degree + elevation:',
          max(n+i for n,i in levels), 'max elevation:', max(i for n,i in levels))

SPIN = Matrix([
    [168,24,-70,-30,-24,-12,-48],
    [216,-72,-90,-90,72,36,144],
    [-1152,144,-195,-45,-144,468,252],
    [432,-864,45,-45,144,-828,-612],
    [-396,252,-60,0,288,-36,-144],
    [0,0,45,-45,0,180,-180],
    [-396,252,-15,-45,-72,-216,36]])/45
SCORE = diag(Matrix([[4032,-504],[-504,1008]]),
             Matrix([[245,105],[105,105]]),
             Matrix([[252,-84,84],[-84,588,252],[84,252,588]]))/120
C = eye(7)[:,2]
CHI = eye(7)[:,5] + eye(7)[:,6]
PAY = CHI*CHI.T*R(7,32)
ROWS = 'a b c d e f g g44-1 g22-1 p1 u1 u2 u3'.split()


def rows(o,t):
    """The seven coordinate rows and six homogeneous Gram tests."""
    return (eye(7)*o).col_join(Matrix([
        [0,0,375*o,-375*o,-3000*o,0,1500*o],
        [0,0,1500*o,0,0,-1500*o,0],
        [324*o+1080*t,-108*o,-270*t,-90*t,48*o,-96*o,-24*o],
        [36*o+120*t,-12*o,10*t,30*t,-48*o,96*o,24*o],
        [576*o+1920*t,-192*o,15*o-80*t,-15*o+240*t,132*o,-384*o,-516*o],
        [144*o+480*t,-48*o,-80*t,0,-12*o,24*o,-24*o]])/3000)


def unpack(z):
    o,t,v,a,b,tv,av = z[:7]
    tag = Matrix([a,b,16*o,16*t,4*(o-t),0,4*(o-t)])
    dtag = Matrix([av,0,16*v,16*tv,4*(v-tv),0,4*(v-tv)])
    er = rows(1,0)*tag + rows(0,1)*dtag
    return rows(o,t),rows(o,v),er,Matrix([21*o,7*t,0,0,0,0,0])


def matrices(data, bi):
    M,N = zeros(13,13),zeros(13,13)
    for (flag,row,col), nums in data['terms']:
        require(flag in ('U','V') and len(nums)==6, 'term')
        A = M if flag=='V' else N
        i,j = ROWS.index(row), ROWS.index(col)
        a = R(nums[bi],data['D'])
        require(a>=0, 'nonnegative multipliers')
        A[i,j] += a
    return M,N


def remainder(x,y,M,N):
    """Bilinear in the two lifts. Charge both forms for chirality."""
    o,t,v,_,_,_,_,gamma,tgamma = x
    j,k,_,A,B,_,_ = y
    Ht,Hv,E,a = unpack(x)
    Hk,Hs,F,b = unpack(y)
    r = (24*A-3*B+24*k+56*j)/15
    rs = 9*A+8*k+24*j-6*r
    lam = R(7,12)*((6*gamma+tgamma)*r + (gamma+R(8,3)*tgamma)*rs
                    - (6*o+v)*j - (o+R(8,3)*v)*k)
    # Pin row and column c; E = H(v) cap(t,v), likewise F.
    u = j*a - Hs.T*M.T*E - j*PAY*E[:7,:]
    w = o*b - lam*SPIN.T*C/4 - Hv.T*M*F - o*PAY*F[:7,:]
    z = (a.T*F[:7,:] - E.T*M*F - E[:7,:].T*PAY*F[:7,:])[0]
    change = (C*u.T + w*C.T)/16 - z*C*C.T/256
    V = Hv.T*M*Hs + o*j*PAY + change
    U = -(o*j*SCORE + lam*C*C.T + SPIN.T*V)*SPIN/64
    return list(U-Ht.T*N*Hk-o*j*PAY) + [change[i,j] for i in range(7) for j in range(7)
                                         if i==2 or j==2]


def coefficients(data):
    require(SPIN*SPIN==64*eye(7), 'involution')
    require(SPIN.T*SCORE*SPIN==64*SCORE, 'isometry')
    mats = []
    left,right = eye(9),eye(7)
    for bi in range(6):
        M,N = matrices(data,bi)
        vals = [remainder(left[:,i],right[:,j],M,N) for i in range(9) for j in range(7)]
        mats.append([Matrix(9,7,col) for col in zip(*vals)])
    require(all(len(row)==62 for row in mats),'remainder count')
    norm = max(sum(abs(x) for x in A) for row in mats for A in row)
    print('max matrix entrywise 1-norm:',norm)
    require(norm <= 50, 'norm')
    # Both the true and model lifts are bounded by 13. For U use
    # z_t >= 6/11 (it suffices that t >= 3/13).
    # Then z(1-z)+w(1-w) <= 1/2 < 7(2z+w-1). For V use
    # z(1-z)+w(1-w) <= 2-z-w, where w=z_k and z=z_t.
    require(13*50*7*10000 < 10**8, 'error budget')
    for row in data['Q']:
        for x,y in zip(row,data['Q'][0]):
            require(abs(x)<=R(129,10)*y, 'lift size')
    return mats

def tri(n):
    for j in range(n+1):
        for k in range(n-j+1):
            yield n-j-k, j, k


def multinomial(a, b, c):
    return comb(a+b+c, a)*comb(b+c, b)


def homogeneous(data,mats):
    den = lcm(20000, *(int(x.q) for row in mats for A in row for x in A))
    scaled = [[[int(den*x) for x in A] for A in row] for row in mats]
    out = [defaultdict(int) for _ in range(62)]
    Q = data['Q']
    degree = data['d']
    # Coordinates (p,q,w)=(1-z_t,z_t-z_k,z_k), p+q+w=1.
    table = defaultdict(lambda: [0]*63)
    for i,j,l in tri(degree):
        for m,n,h in tri(degree):
            exponent = (i+m,j+n,l+h)
            factor = multinomial(i,j,l)*multinomial(m,n,h)
            lift = [r[j+l]*s[h] for r in Q for s in Q[:7]]
            for k,val in enumerate(lift):
                table[exponent][k] += factor*val
    for bi,(a,b,c) in enumerate(tri(2)):
        for (i,j,l), lift in table.items():
            exponent = (a+i,b+j,c+l)
            factor = multinomial(a,b,c)
            # Charge U by (q+2w-p)/10000 and V by (2p+q)/10000.
            for k,(poly,A) in enumerate(zip(out,scaled[bi])):
                cost = (den//20000)*(b+2*c-a if k<49 else 2*a+b)*lift[0]
                poly[exponent] += factor*(sum(x*y for x,y in zip(lift,A))-cost)
    for j,poly in enumerate(out):
        require(set(poly)==set(tri(2*degree+2)),'coverage')
        require(min(poly.values())>=0,('sign',j,min(poly.items(), key=lambda p:p[1])))
    print(f'degree-{2*degree+2} coefficients:',sum(map(len,out)),
          'zero:',sum(x==0 for p in out for x in p.values()))


def main():
    data = json.loads(Path(__file__).with_name('seven_triangle.json').read_text())
    require(data['d']==12 and len(data['Q'])==9 and all(len(row)==13 for row in data['Q']),
            'dimensions')
    require(len(data['root'])==2 and all(len(row)==11 for row in data['root']), 'bracket')
    require(all(type(x) is int for row in data['Q']+data['root'] for x in row) and
            type(data['D']) is int and data['D']>0 and
            all(type(x) is int for _,values in data['terms'] for x in values), 'integer data')
    univariate(data)
    # Tighter coordinate tolerance in the kernel; elevation 16 suffices.
    univariate(data, 50000000000, 500000000)
    mats = coefficients(data)
    homogeneous(data,mats)
    # Deliberately erase the quadratic controls: the margins alone are not sufficient.
    M,N = zeros(13,13),zeros(13,13)
    vals = [remainder(eye(9)[:,i],eye(7)[:,j],M,N) for i in range(9) for j in range(7)]
    broken = [[Matrix(9,7,col) for col in zip(*vals)]]*6
    try:
        homogeneous(data,broken)
    except ArithmeticError as err:
        require(err.args[0][0]=='sign','unexpected control failure')
        print('negative control (drop products): rejected at residual',err.args[0][1])
    else:
        raise ArithmeticError('accepted broken certificate')


if __name__ == '__main__':
    main()
