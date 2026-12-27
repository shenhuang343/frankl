"""Independent tail moment audit. Only the proposed band parameters are imported."""
from bisect import bisect_right
from functools import lru_cache
from math import sqrt
from multiprocessing import get_context
from pathlib import Path
import json
import sys

from catalog import B,P,S,check_data
from gibbs import kernel_sq, HALF, ZERO, ONE
from report import SLOPES,BASIC,cost,ALPHA,GAMMA,ETA
from rigor import F, log, entropy, root, low, high, fmt, partition

CAP = F('.12')
RHO = F('.000344')
N = B+F('.75')
C = 2*N*S-B-1+GAMMA*(2*S-2*ETA-1)-RHO
LN, LU = log(2)
MAX_COST = 2*GAMMA*F('.43905')/(2*LN)
SMALL = F(1,10**6)
K = 10**29
WMAX, SQUARES = F('.06799'), F('2.23')
DLO = (log(HALF)[0]+3*log(F(3,2))[0])/4
DHI = (log(HALF)[1]+3*log(F(3,2))[1])/4
ROOT_LO,ROOT_HI = root(DLO)[0],root(DHI)[1]
assert 2*ROOT_LO > F('.723') and C>0


def outside(z0):
    assert F('1.415')**2>2
    ub = F('1.415')*F('.81')*z0/S
    temp = F('1.415')*z0
    rate = C-2*GAMMA*cost(BASIC,ub/F('.723'))/(2*LN)
    assert rate*SMALL > N*ub**2 and rate>24*N*temp
    assert F('1.5')*F('.81')*N-B-1+GAMMA*(2*S-2*ETA-1)-RHO > MAX_COST
    assert 2*LU < F('1.4') < F('1.19')**2
    assert F('1.19')<F('.1')*12
    x = F('.9999')
    assert entropy(x)[0]>F('.001') and x-log(1-x)[1]>10
    assert 1-(F('.01')+F('.4')*F('.001'))**2 > F('.9998')
    v = F('.9998')
    assert kernel_sq(v) > F('2.39')**2*(1-v)
    assert F('2.39')**2 > F('2.019')**2*F('1.4')
    assert F('2.39')*F('.4')-3*F('.4')**2/v > F('.47')
    a = 1-S-F('.005')
    assert S/a < 2 and all(m+1/S-m*(1-S*S)/(S*a)>0 for m in (S,F('.81')))
    d = 1-S*S-2*a*F('.47')*(S-F('.001'))
    assert d>0 and F('2.019')*a*temp<=d*F('.001')
    assert (F('2.019')*a)**2 > N*d


def suggested(q, a):
    """A floating approximation is harmless here. Any in-range r gives a bound."""
    l,h = 0.,1.
    x,w = float(q),float(a)
    for _ in range(51):
        v = (l+h)/2
        t = v*v
        b = max(0.,t-.94)
        p = (1-t)*(2.7+50*b*b)
        dp = 100*(1-t)*b-2.7-50*b*b
        if w*(p+t*dp)*v*(1-v) + 1.5*(x-v)*sqrt(p) > 0:
            l = v
        else:
            h = v
    return F(round((l+h)*2**54),2**55)


def lower(q,a,split):
    if q==0:
        assert not split
        return ZERO
    r = suggested(q,a)
    assert 0<r<1 and (not split or r>=F('.8'))
    # Use exact cross-entropy, with the divergence rounded up.
    divergence = -q*log(r)[0]-(1-q)*log(1-r)[0]-entropy(q)[0]
    lower_f = root(kernel_sq(r),10**32)[0]
    return low(a*lower_f-F('1.5')*divergence,K)


@lru_cache(100000)
def heights(q):
    assert 0<q<1
    return entropy(q)[0]


def build(knots, a, w, alpha, bounds, cap, normal):
    assert 0<a<=F('.23')
    if normal:
        assert w==0
        y = [lower(x,a,False) for x in knots]
        h = ONE
        k = F('.63') if a<=F('.21') else F('.62')
        d = F('.61')
        anchor = 1-F('2.2')*(sum(bounds)/2)**2
        assert F('.25')<=anchor<1
        def direction(x):
            if x==1:
                return ZERO
            return 4*k*x*anchor/(10+x/(1-x)+anchor/(1-anchor))
    else:
        assert knots[:3]==[ZERO,HALF,F(7,8)]
        h = 1-alpha
        wu = min(WMAX,w)
        wm = (w-alpha*wu)/h
        assert 0<=wu<=wm<=F('.44')
        debit = (alpha*wu*wu+h*wm*wm)/SQUARES
        y = [low(-debit,K),low(w/2-debit,K)]
        y.extend(low(h*lower(x,a,True),K) for x in knots[2:])
        y[2] = min(y[2],low(w/8-debit,K))
    assert y[0] <= 0 <= y[-1]
    slopes = [(b-c)/(v-u) for u,v,c,b in zip(knots,knots[1:],y,y[1:])]
    knots_in = knots[1:-1]
    coeff = []
    for q, left, right in zip(knots_in, slopes, slopes[1:]):
        delta = left-right
        scale = min(CAP*(1-q)/heights(q), S*(1-q)/q, cap*max(1,(1-q)/q))
        coeff.append(low(2*P*delta-scale*max(0,delta),K))
    # Evaluate V by integrating its slopes from the left. This avoids
    # a quadratic loop over knots. Check every continuity breakpoint.
    values = [ZERO]
    slope = sum((1-q)*c for q,c in zip(knots_in,coeff))
    for i,(l,r) in enumerate(zip(knots,knots[1:])):
        val = values[-1]+(r-l)*slope
        if r<1:
            slope -= coeff[i]
            assert 2*P*(y[i+1]-(1-r)*y[0]-r*y[-1])-val <= F('.2')*heights(r)
        values.append(val)
    assert values[-1]==0
    bias = P*P*y[0]+2*S*P*y[-1]-(1-S*S)*h*a*a
    if normal:
        bias -= a*d*d*direction(anchor)

    def evaluate(x,use_kernel):
        if x==0 or x==1:
            return ZERO
        i = bisect_right(knots,x)-1
        q = (x-knots[i])/(knots[i+1]-knots[i])
        v = (1-q)*values[i] + q*values[i+1]
        if normal and use_kernel:
            v += 2*a*d*direction(x)
        return v
    return bias,evaluate


@lru_cache(200000)
def ratio(x):
    """Interval for the scalar projection g(x)/x."""
    if x==0:
        return LN/(2*ROOT_HI),LU/(2*ROOT_LO)
    if x==1:
        return ZERO,ZERO
    a,b = log(1-x)
    c,d = log(1-x/2)
    l = (x*LN-(1-x)*b+(2-x)*c)/(2*x*ROOT_HI)
    h = (x*LU-(1-x)*a+(2-x)*d)/(2*x*ROOT_LO)
    return max(0,l),h


@lru_cache(200000)
def envelope(l,r):
    g0 = ratio(l)[1]
    g1 = ratio(r)[0]
    wmax = (1+r)*log(1+r)[1]
    if r<1:
        wmax += (1-r)*log(1-r)[1]
    height = (1-l)*wmax/(r*r) - g1*g1
    assert height >= 0
    h = root(height)[1]
    if F('.25')<=l and r<=F('.75'):
        # The L2 norm of phi' is <=1 on this interval.
        h = min(h, max(abs(1-HALF/x) for x in (l,r)))
    return g0,h


def band(job):
    row,u,v,bmax = job
    assert len(row) in (8,10,11)
    l,r,a,A,J,G,w,kind = row[:8]
    assert 0<l<r<=F('.3') and A<0 and J<=0 and C-J>=0 and G>0
    if len(row)==8:
        assert kind in (0,1)
        xi,an = kind,a
    else:
        an,xi = row[8:10]
        assert 0<xi<1 and kind==2
    alpha = ALPHA
    adjust = ZERO
    if len(row)==11:
        b0 = row[-1]
        assert 0<b0<=F('.43905')
        alpha = ZERO
        omega = 2*GAMMA*(F('.43905')-b0)
        adjust = -GAMMA*b0*b0
    else:
        omega = 2*GAMMA*(xi*cost(BASIC,bmax)+(1-xi)*cost(SLOPES,bmax))
    pieces = []
    knots = {ZERO,ONE,HALF,F('.25')}
    if xi:
        assert xi<1 or w==0
        pieces.append((xi,*build(NORMAL,an,0,alpha,(l,r),bmax,True)))
        knots.update(NORMAL)
    if xi < 1:
        pieces.append((1-xi,*build(SPLIT,a,w,alpha,(l,r),bmax,False)))
        knots.update(SPLIT)
    bias = sum(q*h for q,h,_ in pieces)+adjust
    gap = min(A*S+J*CAP+G*x-N*x*x+bias for x in (l,r))
    assert gap>0, (gap,l,r)

    @lru_cache(None)
    def lhs(x,inc):
        value = (C-J)*entropy(x)[0]-omega*min(x,1-x)-A*x
        return value + sum(q*eval_fn(x,inc) for q,_,eval_fn in pieces)

    xs = sorted(knots)
    pending = list(zip(xs,xs[1:]))
    count = 0
    while pending:
        b,c = pending.pop()
        x,y = envelope(b,c)
        bound = G*(u*x+v*y)
        inc = b>=F('.25')
        if all(lhs(t,inc)>=t*bound for t in (b,c)):
            count += 1
            continue
        assert c-b > F(1,2**70), (l,r,b,c)
        mid = (b+c)/2
        pending.extend(((b,mid),(mid,c)))
    lhs.cache_clear()
    return count,low(gap,K)


def main(folder):
    global NORMAL,SPLIT
    check_data(folder)
    data = json.loads((folder/'tail/moments.json').read_text(),parse_float=F,parse_int=F)
    def grid(name):
        nums = data.pop(name)
        assert all(t.denominator==1 for t in nums)
        xs = [ZERO]+[t/2**45 for t in nums]+[ONE]
        assert sorted(set(xs))==xs
        return xs
    NORMAL,SPLIT = grid('knots'),grid('high')
    rows = data.pop('groups')
    endpoints = data.pop('edges')
    assert data == dict(s=S,B=B,E=CAP,gamma=GAMMA,adjust=2*ETA,slopes=SLOPES,
                        alpha=ALPHA,old=BASIC,wmax=WMAX,K=SQUARES,cut=F(7,8),
                        reserve=RHO,neg=[F('.43905'),-HALF])
    assert endpoints[0]==0 and endpoints[-1]==1 and len(endpoints)==len(rows)+1==10
    assert all(log((1-x)/(1+x))[1]+x*x/(1-x*x)<=0 for x in (F('.25'),F('.75')))
    cases = []
    for a,b,group in zip(endpoints,endpoints[1:],rows):
        assert 0<=a<b<=1
        u,v = (a+b)/(1+a*b),(1-a*b)/(1+a*b)
        z0,z1 = group[0][0],group[-1][1]
        partition([(r[0],r[1]) for r in group],z0,z1)
        assert z1*z1 >= (u*u+v*v)*S*CAP/2
        assert N*(u*u+v*v)/2+(F('.2')+MAX_COST)/S < 2*N*P+C
        outside(z0)
        for row in group:
            bmax = min(CAP/(2*LN),2*b*row[1]/((1+b*b)*F('.723')))
            cases.append((row,u,v,bmax))
    print('PASS, sectors, coverage, high mean, very small moment and mean scaling')
    with get_context('fork').Pool(4) as pool:
        result = pool.map(band,cases,chunksize=7)
    print('Sectors',len(rows),'bands',len(result),'intervals',sum(n for n,_ in result))
    print('Minimum band-end slack',fmt(min(g for _,g in result),25))
    print('PASS, moment estimates')


if __name__=='__main__':
    main(Path(sys.argv[1]))
