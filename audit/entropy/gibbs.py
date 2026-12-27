"""Fresh scalar checks for both entropy estimates of Shao–Zhou §8."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb, isqrt
from rigor import ceil, floor, high, log, root
from report import ALPHA, LAM, WK, GAMMA

ZERO, HALF, ONE = F(0), F(1,2), F(1)
BREAK = F('.94')
DIRECTION = F('.8')
UNIT = 10**30


def elementary():
    assert 3*log(F(4,3))[0] > F('.62')*log(4)[1]
    a = F(150,119)
    b = a*(a-1)/2
    l,r = F('1.197'),F('1.199')
    assert l**119 < 2**31 < r**119
    assert 2*(l-1-b) > (b+2*(r-1-b))**2
    assert F('.651')**50 * 2**31 > 1
    assert log(F(27,20))[0]>F('.3')
    assert BREAK*(1-BREAK) < F('.24')**2
    # For z in [0,.24], check the enhanced intercept polynomial by
    # Bernstein coefficients after trisection.
    coeffs = [F('.12'),-2,F('10.5'),-6,-48]
    for j in range(3):
        L,H = F(2*j,25), F(2,25)
        t = [sum(coeffs[k]*comb(k,i)*L**(k-i)*H**i for k in range(i,5))
             for i in range(5)]
        for v in range(5):
            assert sum(t[i]*F(comb(v,i),comb(4,i)) for i in range(v+1))>0
    # Product comparison. P(t)=2.7(1-t)+50(1-t)(t-.94)_+^2.
    assert 50*F('.02')*F('.04')**2 == F('.0016')
    assert F('2.7') - 100*F('.06')**2/6 == F('2.64')
    assert -3*F('2.64')+12-BREAK*F('2.64')**2/(F('.06')*F('2.88')) < 0
    assert BREAK > F('.9695')**2 and BREAK-F('.57')>=F('.37')
    assert F('1.35')-F('.0016')/F('.37')**2 > F('1.3')
    assert F('.349')**2>F('.46')**2*F('.57')
    assert F('.46')-F('.46')**2/(4*F('1.3'))>F('.4')
    for x,j in [(F('.57'),F('.4')),(F('.90'),F('.422')),(ONE,F('.422'))]:
        assert root((1-x)**3/x)[1]+F('.8255')*x < F('.349')/j
    assert F('1.35')*F('.035')**2 > F('.0016')
    assert F('.9695')*F('.9345') > F('.90')
    assert F('2.64')*(F('.9695')+F('.9345')) > 5
    assert F('2.7')*(2-BREAK-F('.9345')**2)+F('.0032')+DIRECTION*F('.08') < F('.59')
    assert F('.022')*F('.08')>F('.0016')
    assert 2*F('.7')*F('.018')*DIRECTION < F('.022')
    assert 10*F('.7')-4*F('.59')*F('.7')**2>5 and 5*F('.018')**2>F('.0016')
    # q in [.4,.72] in the angle estimate.
    assert F('.7')**2 < HALF < F('.71')**2
    cap = F('.63')
    for v,denom in [(F('.4'),F('3.1')),(F('.7'),F('2.51'))]:
        assert root(F('2.7')-F('1.9')*v*v)[1]+root(F('2.7')*(1-v*v))[1]<denom
    for q in (F('.4'),F('.71')):
        assert DIRECTION*q*(10-9*q)>F('3.1')*cap
    u = F('.72')
    assert DIRECTION*F('.7')**3/F('2.51') > cap*u*u/(10-9*u)


def kernel_sq(r):
    return r*r*(1-r*r)*(F('2.7')+50*max(0,r*r-BREAK)**2)


def derivative_test(q, a, r):
    # Sign of f'(r) + 3(q-r)/(2ar(1-r)) when r >= .7072 and r < q.
    t = r*r
    x = max(0,t-BREAK)
    b = F('2.7')+50*x*x
    p, dp = (1-t)*b, 100*(1-t)*x-b
    assert p+t*dp < 0 and r<q
    return p*(3*(q-r))**2-(2*a*r*(1-r)*(p+t*dp))**2


@lru_cache(None)
def optimum(q,a):
    """Bracket the optimizer by rational bisection with exact derivative signs."""
    l,h = F('.7072'), q
    assert derivative_test(q,a,l)>0
    for _ in range(40):
        mid = (l+h)/2
        if derivative_test(q,a,mid) >= 0:
            l = mid
        else:
            h = mid
    assert l<h<q and derivative_test(q,a,h)<0
    div_lo = q*log(q/h)[0]+(1-q)*log((1-q)/(1-h))[0]
    top = root(kernel_sq(l))[1]
    return l,top,top-3*div_lo/(2*a)


def angle(a,k):
    pending = [(F('.72'),ONE)]
    count = 0
    while pending:
        l,h = pending.pop()
        v, up, bound = optimum(l,a)
        m = bound + k*h*h/(10-9*h)
        gap = m-root(kernel_sq(h))[0]
        assert gap>=0
        if (all(m*m <= s*s*(F('2.7')-F('1.9')*s*s) for s in (l,h))
                and DIRECTION*l**4*(4*v/h-3) >= 2*up*gap):
            count += 1
        else:
            assert h-l > F(1,2**35)
            mid = (l+h)/2
            pending.extend(((l,mid),(mid,h)))
    return count


@lru_cache(100000)
def exp_cap(x):
    assert isinstance(x,F) and 0<=x<=2
    y,s = ONE,ONE
    for i in range(1,24):
        y = y*x/i
        s += y
    return high(s + y*x/24*F(25,23),UNIT)


def three_halves(x):
    assert isinstance(x,F) and x>=0
    v = x**3 * UNIT**2
    b = isqrt(floor(v))
    return F(b+(b*b<v),UNIT)


def u(x):
    return min(x,1-x)


def j(x):
    return u(x)/x if x else ONE


def proxy(a,b,l,h,m,n):
    low, mixed = b<3, a<3 and b==3
    c = F('.061')
    def cost(which, left, far):
        reward = LAM*max(0,2*far-1)
        if which<2:
            return ZERO, max(ZERO,reward-WK*max(0,left-HALF))
        return reward,ZERO
    first = list(cost(a,l,n))
    second = list(cost(b,m,h))
    if mixed:
        first[1] += c*j(l)

    def w(x,y):
        if low:
            return F('1.23')*u(x)*u(y)
        return F('1.23')*c*u(x) if mixed else ZERO

    centre = w((l+h)/2,(m+n)/2)/2 if l*m else ZERO
    for x,y in product((l,h),(m,n)):
        base = ZERO
        for i,r in ((0,0),(0,1),(1,0)):
            mass = (x if i else 1-x)*(y if r else 1-y)
            base += mass*exp_cap((first[i]+second[r])/3)
        extra = j(x)*j(y) if low else ZERO
        total = three_halves(base) + three_halves(x*y)*exp_cap((first[1]+second[1]+extra)/2)
        if exp_cap(centre)*total > 1+centre-w(x,y)/2:
            return False
    return True


def split():
    modes = [(ZERO,HALF),(HALF,F(2,3)),(HALF,F(7,8)),(F(7,8),ONE)]
    count = 0
    for a,b in combinations_with_replacement(range(4),2):
        pending = [(*modes[a], *modes[b])]
        while pending:
            l,h,m,n = pending.pop()
            if proxy(a,b,l,h,m,n):
                count += 1
                continue
            assert max(h-l,n-m) > F(1,10**15)
            if 5*(h-l)>4*(n-m):
                r = (l+h)/2
                pending.extend(((l,r,m,n),(r,h,m,n)))
            else:
                r = (m+n)/2
                pending.extend(((l,h,m,r),(l,h,r,n)))
    for x,y in product((ZERO,HALF,F(7,8)),(F('.8'),ONE)):
        c = F('.4')
        total = three_halves(1-x+x*(1-y)*exp_cap(c*j(x)/3))
        total += three_halves(x*y)*exp_cap(c*j(x)/2)
        assert total + F('.615')*c*u(x) <= 1
    assert 2*F('.06799') <= F('2.23')*F('.061')
    assert 2*F('.44') <= F('2.23')*F('.4')
    return count


def main():
    elementary()
    print('PASS, direction and product constants')
    for a,k in (('.21','.63'),('.23','.62')):
        print('angle',a,k,'closed intervals',angle(F(a),F(k)))
    print('split Gibbs cells',split())
    print('PASS, both entropy kernels')


if __name__ == '__main__':
    main()
