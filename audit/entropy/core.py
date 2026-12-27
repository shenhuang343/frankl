"""Independent price, plane, coverage and rectangle checks for Dumitru v2.

Usage: python3 -ESB core.py /path/to/ucs-1/code/data /path/to/certificate.zip
The universal ten-atom tests use two separate external replays, as explained
in the audit. This checker ties the templates to those runs by digest.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
from multiprocessing import get_context
from pathlib import Path
import sys

from rigor import F, entropy, log, floor, ceil, fmt, partition
from catalog import P, S, B, T, inputs

K, D = 10**24, 10**12
RHO, GAMMA, MARKED, C = map(F, ('.000344', '.123628', '.13507492448', '.1316'))
THETA, LAMBDA, DELTA = map(F, ('.462', '.3102026', '.1073871'))
PLAIN = 1-GAMMA/MARKED
HALF = F(1,2)
OPTIONS = [(F('.30'),F('.0501')), (F('.475'),F('.0621'))]
assert entropy(S)[1] < F('.675') and P == 1-S
assert 0 < DELTA < LAMBDA and C == 2*S-2*F('.03')-1
assert F('.084745') <= PLAIN < 1


def exact(x, scale=K):
    assert isinstance(x, (F,int)) and (x*scale).denominator == 1
    return int(x*scale)


def mode(label):
    # index, fraction of delta, transfer out, transfer in, cost shift, score offset
    data = dict(M=(0,0,0,0,0,0), R1=(0,1,0,'.0225',0,0),
                R2=(1,0,'.20',0,'.01206',15), R3=(0,0,'.20',0,'.01206',15),
                R4=(1,1,0,0,'-.00884',-15), R5=(0,1,0,0,'-.00884',-15),
                R6=(1,'.5','.08',0,'-.00161',0), R7=(0,'.5','.08',0,'-.00161',0))
    index, node, xi, nu, shift, offset = data[label]
    lam = LAMBDA if label == 'M' else LAMBDA-DELTA
    f = DELTA*F(node)
    d = 5*DELTA-f if label not in ('M','R1') else F(0)
    return OPTIONS[index], lam, f, d, F(xi), F(nu), F(shift), F(offset,10**6)


def clocks():
    for a,b,c in product(('R2','R3'),('R4','R5'),('R6','R7')):
        combo = [(mode(label),prob) for label,prob in [('R1',16),(a,1),(b,1),(c,2)]]
        assert all(0 <= m[4] <= THETA and m[5] >= 0 for m,_ in combo)
        assert all(sum(p*m[j] for m,p in combo)==0 for j in (6,7))
        assert sum(p*(m[4]-m[5]) for m,p in combo)==0


def smaller(x):
    return min(x, 1-x)


def ceiling_grid(xs):
    assert 0 == xs[0] and 1 == xs[-1] and HALF in xs and sorted(set(xs)) == xs
    values = [F(0)]*len(xs)
    for i, (x,y) in enumerate(zip(xs,xs[1:])):
        mid = (x+y)/2
        for j in (i,i+1):
            v = xs[j]
            upper = -v*log(mid)[0]-(1-v)*log(1-mid)[0]
            values[j] = max(values[j], upper)
    return values


def knots(values):
    t, p0, p1, p2, p3 = (F(v,D) for v in values)
    assert HALF < t < 1 and 2*(p1-p0)*(t-HALF) >= p2-p1

    def price(x):
        if x <= HALF:
            return p0 + 2*x*(p1-p0)
        if x <= t:
            return p1 + (p2-p1)*(x-HALF)/(t-HALF)
        return p2 + (p3-p2)*(x-t)/(1-t)
    return t, price


@lru_cache(None)
def log_upper(x):
    return ceil(-K*log(x)[0]), ceil(-K*log(1-x)[0])


@lru_cache(None)
def mask_grid(vs):
    grid = [F(x,D) for x in vs]
    tops = ceiling_grid(grid)
    data = []
    for v,h in zip(grid,tops):
        upper_j = h if v <= HALF else 2*(1-v)*log(2)[1]
        uv = exact(smaller(v))
        data.append((exact(v), uv, floor(K*entropy(v)[0]), ceil(K*h),
                     ceil(K*upper_j), log_upper(v) if uv else (0,0)))
    hv = [[floor(K*entropy(y*v)[0]) for v in grid] for y in Y]
    return data,hv


def plane(yindex, zindex, weight, witness, alpha, xi, nu, mesh):
    """Lower bound k+Ds and exact slope L, using the actual mixed mean."""
    nodes,hv = mesh
    _, slope, penalty, anchor = witness
    assert slope >= 0 and 0 < anchor <= D//2 and 0 <= weight <= 1
    x, y = Y[yindex], Y[zindex]
    q = (1-weight)*x + weight*y
    u = (1-weight)*smaller(x) + weight*smaller(y)
    a = (THETA-xi)*(1-q)
    r = THETA*q + alpha*(q-u)
    assert a >= 0 and r >= 0
    al, ah = floor(K*a), ceil(K*a)
    rh, jh = ceil(K*(r+a)), ceil(K*nu*(1-q))
    c1, c2 = floor(K*(1-weight)), floor(K*weight)
    linear, charge = slope*(K//D), penalty*(K**2//D)
    maxv = anchor*(K//D)
    logs = log_upper(F(anchor,D))
    least = None
    for (v,u0,h,t,j,vlogs), first,second in zip(nodes,hv[yindex],hv[zindex]):
        left = c1*first + c2*second + al*h - linear*v
        residual = (left - rh*t - jh*j)*K
        if u0:
            # z' = min(v,anchor) is just a proposed tangent. The sign
            # in the beta term matters even for v > 1/2.
            neg_z, neg_complement = vlogs if v < maxv else logs
            residual -= ah*neg_complement*(K-v)
            residual += min(0,charge-ah*neg_z)*u0
        if least is None or residual < least:
            least = residual
    return F(least,K**3)+F(slope,D)*S, F(penalty,D)


def bands(lines):
    while True:
        header = next(lines,None)
        if header is None:
            return
        flag,*nums = header.split()
        assert flag == 'B' and len(nums)==8
        tag,*prices = next(lines).split()
        assert tag == 'P' and len(prices)==5
        name,*coupons = next(lines).split()
        assert name == 'A'
        certificates = defaultdict(list)
        for row in lines:
            if row == 'E':
                break
            i, j, *support = map(int,row.split())
            assert len(support) == 4
            certificates[i,j].append(support)
        else:
            raise ValueError("incomplete band")
        yield ([F(int(t),D) for t in nums], list(map(int,prices)),
               list(map(int,coupons)), certificates)


def price_test(head, t, price, cert, alpha, params, mesh):
    (_,ac),lam,f,d,xi,nu,shift,_ = params
    lo,hi,unused1,unused2,n0,w0,n1,w1 = head
    assert 0 <= lo < hi <= P and unused1 == unused2 == 0
    assert n0 >= n1 and w0 >= 0 and w1 >= 0 and alpha >= 0
    assert not f or hi <= F('.24') or lo >= F('.24')
    zj,aj = OPTIONS[int(hi>F('.24'))]
    mark = P/(P+(lo+hi)/2)
    atom = [plane(i,i,F(0),cert[i,i][0],alpha,xi,nu,mesh) for i in range(len(Y))]
    ends = []
    for b,n,w in ((lo,n0,w0),(hi,n1,w1)):
        r = 1+C-THETA-lam-f-alpha*(S-b)
        assert r >= 0
        cost = lam*(-P*log(mark)[0]-b*log(1-mark)[0]) + d*ac + shift
        cost += f*(-P*log(1-zj)[0]-b*log(zj)[0]-aj)
        baseline = [-r*h-cost-n*(smaller(y)-b)-w*(y-S) for y,h in zip(Y,HY)]
        delta = [x+k-e*b for x,(k,e) in zip(baseline,atom)]
        assert all(price(y)+x >= 0 for y,x in zip(Y,delta))
        ends.append((b, baseline, [floor(K*(price(t)+x)) for x in delta]))

    distances = [exact(y-t) for y in Y]
    mixed = count = 0
    # Check all crossing two-point laws, even when an aggregate slope test
    # would have sufficed. A failing rounded chord gets a fresh plane.
    below = [(i,-v) for i,v in enumerate(distances) if v<0]
    above = [(i,v) for i,v in enumerate(distances) if v>0]
    for (i,a),(j,b) in product(below,above):
        count += 1
        if all(b*delta[i]+a*delta[j]>=0 for _,_,delta in ends):
            continue
        weight = F(a,a+b)
        for anchor in cert[i,j]:
            k,e = plane(i,j,weight,anchor,alpha,xi,nu,mesh)
            if all(price(t)+k-e*bound+(1-weight)*arr[i]+weight*arr[j]>=0
                   for bound,arr,_ in ends):
                break
        else:
            raise ArithmeticError(('two-point law',lo,hi,t,i,j))
        mixed += 1
    return count, mixed


def rectangle_grid(obj):
    xs = [F(x,T) for x in obj.grid]
    segments = list(combinations_with_replacement(range(len(xs)-1), 2))
    assert len(segments) == len(obj.templates)
    faces = []
    for (left,right), row in zip(segments,obj.templates):
        a, b, c, d = row[:4]
        for i,j in product((left,left+1),(right,right+1)):
            x, y = obj.grid[i],obj.grid[j]
            # 2 L(x,y) in units of K^2.
            h = (a*x*y+b*x*(T-y)+c*(T-x)*y+d*(T-x)*(T-y))
            faces.append((i,j,2*h*(K**2//T**3)))
    assert K**2 % T**3 == 0
    return xs, faces


def rectangles(grid, bounds, coupons, denom, coeff, tax, plain=False):
    xs,faces = grid
    n = len(xs)
    multiples = [x*(K//denom) for x in coupons]
    assert K%denom == 0 and len(multiples)==1+3*n
    q = multiples[0]
    g, a, c = (multiples[j:j+n] for j in (1,n+1,2*n+1))
    assert q >= 0 and min(a+c) >= 0 and max(a) <= exact(coeff)
    l,r = map(exact,bounds)
    z = [exact(x-S) for x in xs]
    if plain:
        # g(x) >= q(x-s) in the auxiliary tables. Isolate the bilinear term.
        g = [entry-q*t//K for entry,t in zip(g,z)]
        assert all(q*t%K == 0 for t in z)
    assert min(g) >= 0
    h = [floor(K*entropy(x)[0]) for x in xs]
    cost = [ceil(K*tax(x)) for x in xs]
    gain = [exact(coeff)*y-x*K for y,x in zip(h,cost)]
    # The net coefficient of h in each variable is nonnegative. Evaluate
    # the two oriented terms separately, then take the least corner.
    orient = [[gain[j] - g[i]*z[j] - a[i]*(h[j]-l) - c[i]*(r-h[j])
               - (-(-q*z[i]*z[j]//K)) for j in range(n)] for i in range(n)]
    gap = min(v + orient[i][j] + orient[j][i] for i,j,v in faces)
    return F(gap, 2*K**2)


def plain_test(plain):
    result, corners = [], 0
    for obj,tilt,base,weights in plain:
        grid = rectangle_grid(obj)
        minimum = rectangles(grid,obj.bounds,weights,T,3*B-1+tilt,lambda x:base,True)
        assert minimum > 0
        corners += len(grid[1])
        result.append((*obj.bounds,base,tilt))
    assert corners == 106704
    print('Auxiliary unmarked strips', len(result), 'corners', corners)
    return result


def run(task):
    label = task.name.split('-')[0]
    l,r = task.bounds
    params = mode(label)
    (zc,_),_,_,d,_,_,_,offset = params
    if task.strip.marked:
        g = MARKED
        assert l >= F('.49')
        auxiliary = min(b-t*min(r,y) for x,y,b,t in floors if x<r and l<y)
    else:
        g = GAMMA
    grid = rectangle_grid(task.strip)
    assert HALF in grid[0]
    lines = iter(task.witness.read_text().splitlines())
    tag,*vs = next(lines).split()
    assert tag == 'V'
    mesh = mask_grid(tuple(map(int,vs)))
    intervals = []
    minimum = None
    total, extra = 0, 0
    for header, values, coupons, cert in bands(lines):
        intervals.append(tuple(header[:2]))
        t, price = knots(values)
        assert t in grid[0]
        n, m = price_test(header,t,price,cert,task.alpha,params,mesh)
        total += n
        extra += m

        def tax(x):
            # Combine the d h(x) adjustment into the entropy coefficient
            # everywhere. What remains is the tangent below zc and h above.
            if x < zc:
                ceiling = -x*log(zc)[1] - (1-x)*log(1-zc)[1]
            else:
                ceiling = entropy(x)[0]
            return g*(price(x)-d*ceiling)

        score = rectangles(grid,(l,r),coupons,D,3*B-1+g*(C-d),tax)
        if task.strip.marked:
            score = (1-PLAIN)*score+PLAIN*auxiliary
        if score < RHO*r+offset:
            raise ArithmeticError((task.name,header[:2],score,RHO*r+offset))
        if minimum is None or minimum > score:
            minimum = score
    partition(intervals,0,P)
    return (label, task.name, len(intervals), len(intervals)*len(grid[1]),
            total, extra, (minimum-offset)/r)


def main(argv):
    global Y, HY, floors
    clocks()
    Y, plain, jobs = inputs(Path(argv[1]),Path(argv[2]))
    HY = ceiling_grid(Y)
    floors = plain_test(plain)
    if len(argv)>3:
        assert argv[3] == '--sample'
        for i in (0,42,76,80,140,240):
            print('SAMPLE',run(jobs[i]))
        return
    with get_context('fork').Pool(4) as pool:
        results = pool.map(run,jobs,chunksize=1)
    assert len(results) == 290
    assert sum(r[2] for r in results) == 3349
    assert sum(r[3] for r in results) == 20937012
    for section in ['M',*(f'R{i}' for i in range(1,8))]:
        subset = [r for r in results if r[0]==section]
        rate, name = min((r[6],r[1]) for r in subset)
        print(section, len(subset), 'strips, minimum adjusted ppm',
              fmt(10**6*rate, 9), 'at', name)
    print('Core strips',len(results),'price bands',sum(r[2] for r in results),
          'corners',sum(r[3] for r in results))
    print('Crossing two-point laws',sum(r[4] for r in results),
          'separate planes',sum(r[5] for r in results))
    print('PASS, using the separately checked ten-atom comparisons.')


if __name__=='__main__':
    main(sys.argv)
