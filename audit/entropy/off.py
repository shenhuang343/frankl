"""Report off. Prove all three four-variable comparisons by a fresh subdivision."""
from functools import lru_cache
from itertools import product
from multiprocessing import get_context

from catalog import S
from rigor import F, log, low, high

HALF, ETA = F(1,2), F('.03')
SCALE = 10**30
CASES = [(S,F('.4785'),F('.305'),100),
         (S,F('.4669'),F('.4256'),0),
         (F('.5957'),F('.4589'),F('.439'),-HALF)]


@lru_cache(250000)
def charge(p):
    assert 0 < p <= 1
    return high(-log(p)[0],SCALE)


@lru_cache(300000)
def tangent(k, u, t):
    """Minorant of h(k*t)/t at u, also defined at t=0."""
    if k == 0:
        return F(0)
    assert 0 < k*u <= HALF
    slope = 2/u - k - t/u**2
    return low(-k*log(k*u)[1] - slope*log(1-k*u)[int(slope>=0)], SCALE)


def beta(q,t):
    return q - t*(1-q+t)/2


def c_price(q,y,t):
    denom = 1-y*beta(q,t)
    z = (1-y)/denom if denom > 0 and y<1 else HALF
    if not 0 < z <= 1:
        z = HALF
    c = charge(z)-1
    return lambda x,v,m: z*(1-v*beta(x,m)) + c*(1-v)


def five(q,v,t,r):
    """Only a proposal. Round four rational weights and enforce the fifth."""
    if min(q,1-q)<t or min(v,1-v)<r*t:
        return None
    x,y = t*(1-v),r*t*(1-q)
    i,j = t*(v-r*t),r*t*(q-t)
    m = 1-q*v
    z = m-x-y-i-j
    if min(x,y,z,i,j) <= 0:
        return None
    # Solve for a common residual mass in the two triples. The bisection
    # itself need not be accurate. Every accepted weight is checked below.
    X,Y,Z,I,J = map(float,(x,y,z,i,j))
    lo,hi = 0.,min(X,Y,Z)
    for _ in range(38):
        w = (lo+hi)/2
        s1 = X+Y+Z-3*w
        s2 = I+J+3*w
        if (X-w)*(Y-w)*(Z-w)*s2**3 >= (I+w)*(J+w)*w*s1**3:
            lo = w
        else:
            hi = w
    h = F(int(lo*10**18),10**18)
    if not 0<=h<min(x,y,z):
        return None
    a,b = (x-h)/(m-i-j-3*h), (y-h)/(m-i-j-3*h)
    d,e = (i+h)/(i+j+3*h), (j+h)/(i+j+3*h)
    if d < a:
        a,d = (x+i)/m,(x+i)/m
        b,e = y/m,(z+j)/m
    elif e < b:
        b,e = (y+j)/m,(y+j)/m
        a,d = x/m,(z+i)/m
    a,b,d,e = (low(w,10**17) for w in (a,b,d,e))
    big1, big2 = max(a,d),max(b,e)
    if min(a,b,d,e)<=0 or big1+big2>=1:
        return None
    c = min(1-a-b, (1-big1-big2)*big1*big2/(a*b))
    assert a+b+c<=1 and 0<a*b*c<=(1-big1-big2)*big1*big2
    return list(map(charge,(a,b,c,d,e)))


def proved(box, params):
    s,ell,A,D = params
    Q,V,T,R = box
    q,v,u,r = [(a+b)/2 for a,b in box]
    first = c_price(q,v,u)
    second = c_price(v,q,r*u)
    alpha = max(v-r*u,F(1,10000))
    gamma = max(r*(q-u),F(1,10000))
    j1,j2 = charge(alpha/(alpha+gamma)), charge(gamma/(alpha+gamma))

    def coarse():
        for k,t in product(R,T):
            right = (A-s*ell)*(1+k)+2*D*k*t+ETA*(tangent(1,u,t)+tangent(k,u,t))
            for x,y in product(Q,V):
                reciprocal = (1-2*s*s+x*y)/(1-s*s)**2
                loss = k*t*(1-x)*(1-y)*reciprocal
                upper = first(x,y,t)+k*second(y,x,k*t)+j1*(y-k*t)+j2*k*(x-t)
                if upper-loss > right+ell*(y+k*x):
                    return False
        return True
    if coarse():
        return 1
    if T[0]==0:
        return 0
    costs = five(q,v,u,r)
    if costs is None:
        return 0
    for k,t in product(R,T):
        xh, yh = tangent(1,u,t), tangent(k,u,t)
        for x,y in product(Q,V):
            right = ((A-s*ell)*(1+k)+2*D*k*t+ell*(y+k*x)
                     +(1-y+ETA)*xh+(1-x+ETA)*yh)
            masses = (1-y, k*(1-x), (1-x*y)/t-1-k+2*k*t, y-k*t, k*(x-t))
            # The same rounded coefficients are used throughout the box.
            # The cross-entropy inequality is needed on the feasible set only.
            if sum(c*w for c,w in zip(costs,masses)) > right:
                return 0
    return 2


def verify(params):
    assert params[1] < 2*log(2)[0] and 2*params[0]**2<1
    unit = (F(0),F(1))
    pending = [(unit,unit,(F(0),HALF),unit)]
    counts = [0,0,0]
    while pending:
        Q,V,T,R = pending.pop()
        m = T[0]
        q = (max(m,Q[0]),min(1-m,Q[1]))
        v = (max(m*R[0],V[0]),min(1-m*R[0],V[1]))
        if q[1]<q[0] or v[1]<v[0]:
            continue
        box = [q,v,T,R]
        case = proved(box,params)
        if case:
            counts[case]+=1
            continue
        sizes = [h-l for l,h in box]
        sizes[2] *= F(7,2)/(T[0]+T[1]+F(1,16))
        sizes[3] *= F(2,3)
        axis = sizes.index(max(sizes))
        l,h = box[axis]
        assert h-l > F(1,2**48), (box,params)
        for segment in ((l,(l+h)/2),((l+h)/2,h)):
            child = box.copy()
            child[axis] = segment
            pending.append(child)
    return counts[1],counts[2]


def main():
    assert F('.439')+F('.4589')*(S-F('.5957')) <= F('.43905')
    assert F('.43905') > F('.12')/(2*log(2)[0])
    with get_context('fork').Pool(3) as pool:
        counts = pool.map(verify,CASES)
    for params, (one,two) in zip(CASES,counts):
        print('Report off',params,'boxes',one+two,'first',one,'second',two)
    print('PASS, all three conditional comparisons')


if __name__ == '__main__':
    main()
