"""Independent rational reverse replay and verification of the case split."""
import json
import sys
from fractions import Fraction as F
from math import lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError('Assertions are required.')
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from layers.exact import minor
from multiple import exact as ref
from multiple.data import TABLE, AUX, S
from projection.data import CLAIMS, THIRD


def mesh(name,b,t,d,K,M,sharp,claim=None):
    """Recompute every mesh value directly from its definition."""
    c = CLAIMS[name] if claim is None else claim
    state = list(ref.setup(name,b,t,d,M,sharp,c.profile()))
    knots = set(F(x,state[1]) for x in state[2])
    bounds = {}
    if c.source>0:
        distance = c.source-c.section
        def rounded(v):
            return F(int(v*2**17),2**17)
        bounds[1] = rounded(c.demand*b**distance/2)
        bounds[1<<(distance-1)] = rounded(c.demand*b/2)
        assert max(bounds)<K
    knots.update(bounds.values())
    knots.add(min(t,c.limit))
    x = sorted(knots)
    assert x[0]==0 and x[-1]==t
    n = 2**(d+1)
    P = ref.profile(n)
    vals = [[minor(u,d)-2*u for u in x]]
    for m in range(2,M+1):
        if m==2 and not sharp:
            vals.append([v-max(0,2*u-F(1,2)) for u,v in zip(x,vals[0])])
            continue
        line = []
        for u in x:
            j = int(u*n)
            v = (j+1-u*n)*P[m-1][j]+(u*n-j)*P[m-1][j+1]
            line.append(v-2*u)
        vals.append(line)
    assert state[4]==[min(row)>=0 for row in vals]
    unit = lcm(*(v.denominator for row in [x]+vals for v in row))
    state[1] = unit
    state[2] = [int(v*unit) for v in x]
    state[3] = [[int(v*unit) for v in row] for row in vals]
    # Impose each bound once. The recurrence enforces monotonicity.
    lo = [x.index(bounds.get(j,F(0))) for j in range(1,K)]
    hi = [len(x)-1]*(K-1)
    hi[0] = sum(u<=c.limit for u in x)-1
    assert lo[0]<=hi[0]
    return state,lo,hi


def table(name):
    if name not in CLAIMS:
        return ref.verify(name)
    c = CLAIMS[name]
    cfg = c.profile()
    head,parts = json.loads((HERE/'tables'/(name+'.json')).read_text())
    assert [F(x) for x in head]==[cfg[0],c.score,S]
    left = c.lower
    num = 0
    maximum = F(0)
    for b,t,d,K,M,sharp,root,items in parts:
        b,t = F(b),F(t)
        assert left==b<t<=THIRD and 2<=K<=256 and 4<=d<=7
        assert all(type(v) is int for v in [K,M,sharp,d]) and M in (2,3) and sharp in (0,1)
        state,lo,hi = mesh(name,b,t,d,K,M,sharp)
        todo = [(root,lo,hi)]
        seen = []
        nonempty = False
        while todo:
            node,a,h = todo.pop()
            if len(node)==2:
                k = node[1]
                assert node[0]==0 and type(k) is int and 0<=k<len(items)
                seen.append(k)
                val = ref.leaf(name,b,t,d,K,M,sharp,items[k],a,h,cfg,state)
                if val is not None:
                    nonempty = True
                    maximum = max(val,maximum)
            else:
                pos,point,below,above = node
                assert type(pos) is type(point) is int and 1<=pos<K and 0<=point<len(state[2])
                upper = h[:]
                upper[pos-1] = min(upper[pos-1],point)
                lower = a[:]
                lower[pos-1] = max(lower[pos-1],point)
                todo.extend([(below,a,upper),(above,lower,h)])
        assert sorted(seen)==list(range(len(items))) and nonempty
        num += len(seen)
        left = t
    assert left==c.upper
    print(name,num,'leaves, maximum',maximum,flush=True)
    return num

def totals():
    """Derive breakpoints from the statements and optimize over all profiles."""
    from itertools import product
    specs = {name:row for name,row in TABLE.items()}
    for key,c in CLAIMS.items():
        assert key not in specs and key not in AUX
        specs[key] = c.profile()

    def section(a):
        return [0,13,5,8,11,19,27,35].index(int(8*a))

    levels = [{F(0),THIRD} for _ in range(10)]
    for key,(a,cap,l,h,m,d,conditions) in specs.items():
        s = section(a)
        assert 8*a==[0,13,5,8,11,19,27,35][s]
        assert m==max(0,3-s) and d==(F(5,16) if m else 0)
        levels[s].update([l,h])
        if key in CLAIMS:
            info = CLAIMS[key]
            assert s==info.section
            if info.source:
                levels[info.source+3].add(info.demand)
            if info.limit<THIRD:
                levels[s+3].add(info.limit)

    def parts(L):
        seq = sorted(L)
        assert seq[0]==0 and seq[-1]==THIRD
        return list(zip(seq,seq[1:]))

    def optimum(b):
        choice = [[] for _ in range(8)]
        def available(s,gap,z):
            for r in range(s+gap+1,s,-1):
                if b[r][0]>=z or (r in (5,6) and b[r+3][0]>=z):
                    return True
            return False
        for name,(a,c,lo,hi,marks,d,req) in specs.items():
            s = section(a)
            if lo>b[s][0] or hi<b[s][1]:
                continue
            if not all(available(s,i,t) for i,t in req):
                continue
            if name in CLAIMS:
                p = CLAIMS[name]
                if p.limit<THIRD and b[s+3][1]>p.limit:
                    continue
                if p.source and b[p.source+3][0]<p.demand:
                    continue
            choice[s].append(c)
        for a,c,(gap,z,mark) in AUX.values():
            s = section(a)
            assert s in (2,3) and mark==F(5*(3-s),48)
            if available(s,gap,z):
                choice[s].append(c)
        for s in (6,7):
            choice[s].append((s-F(37,8))*b[s][1])
        return [F(0)]+[min(v) for v in choice[1:]]

    def integer_bound(n,b,q):
        total = n-F(5,8)
        for i in range(n-2,0,-1):
            size = 1<<(n-i)
            bounds = []
            if i<=7:
                step = F(2) if i==3 else F(1,8)
                bounds.append(step*((size*q[i])//step))
            if i>=6:
                h = b[i][1] if i<=7 else THIRD
                bounds.append((i-F(37,8))*int(size*h))
            if n==10 and i in (3,4):
                bounds.append(F(i-3,8))
            total += min(bounds)
        return total

    results = []
    for box in product(*(parts(S) for S in levels)):
        scores = optimum(box)
        tail = (8+1-F(37,8))/(3*128)
        rate = sum(v/2**i for i,v in enumerate(scores))+tail
        results.append((rate,integer_bound(10,box,scores),integer_bound(16,box,scores)))
    target,ten,sixteen = map(max,zip(*results))
    print(len(results),'boxes, threshold',target,'ten',ten,'sixteen',sixteen)
    assert len(results)==480 and target==F(33313,800000) and 24*target<1
    assert ten==41 and sixteen==F(21643,8)
    assert all(x/2**n<target for n,x in enumerate(map(F,[1,6,19,ten]),7))
    for n in range(11,17):
        excess = n-F(5,8)-F(4,3)*(n-F(37,8))
        for r in range(8,n-1):
            excess -= (r-F(37,8))*(F(1<<(n-r),3)%1)
        assert excess<0
    assert F(4,3)*(17-F(37,8))>17-F(5,8)
    for k in (2691,2676):
        cost = (2-k%2)*(13+2*F(11,16))
        assert k+cost<=sixteen<k+2+cost
    print('sixteen, odd at most 2691 and even at most 2676, including empty')
    return target


def main():
    if sys.argv[1:]:
        for name in sys.argv[1:]:
            table(name)
        return
    total = sum(table(name) for name in list(AUX)+list(TABLE)+list(CLAIMS))
    for d in (6,7):
        ref.small(d)
    target = totals()
    print('PASS,',total,'leaves, threshold',target,'< 1/24')


if __name__=='__main__':
    main()
