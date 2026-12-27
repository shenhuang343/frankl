"""Reverse interval verification with exact suffix maxima and derived cases."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
import gzip
import json
import sys

if not __debug__:
    raise RuntimeError("Assertions are required.")
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from paired.exact import group
from multiple import exact as ref
from multiple.data import TABLE, AUX, S
from projection import exact as prior
from projection.data import CLAIMS as BEFORE
from envelope.data import CLAIMS, ANALYTIC

END = F(1,3)


def quick(k,r,u):
    """Try the stronger individual-source conditions first.

    For the direct group t, the extra credit per unit of the remaining
    size is t*r[t]/(k-t). As j decreases, the allowed interval [j,k-j]
    adds only its two endpoints. For the paired case t>=j gives
    j*(2**h+1)<=k. If an inequality fails, run the full group test.
    """
    assert u>=0 and r[k]>=0
    low,den = None,None
    for j in range(k//2,0,-1):
        for t in (j,k-j):
            num = t*r[t]
            if low is None or num*den<low*(k-t):
                low,den = num,k-t
        h = (k//j).bit_length()-1
        if den*(r[j]-h*u)+low<0 or r[j]<((k//j-1).bit_length()-1)*u:
            group(k,r,u)
            return


def part(name,c,left,entry):
    b,t,d,K,M,sharp,root,items = entry
    b,t = F(b),F(t)
    assert left==b<t<=END and 2<=K<=512 and 4<=d<=7
    assert all(type(v) is int for v in (K,M,sharp,d)) and M in (2,3) and sharp in (0,1)
    cfg = c.profile()
    state,lo,hi = prior.mesh(name,b,t,d,K,M,sharp,c)
    pending = [(root,lo,hi)]
    seen = []
    highest = None
    while pending:
        node,l,h = pending.pop()
        if len(node)==2:
            j = node[1]
            assert node[0]==0 and type(j) is int and 0<=j<len(items)
            seen.append(j)
            val = ref.leaf(name,b,t,d,K,M,sharp,items[j],l,h,cfg,state,quick)
            if val is not None and (highest is None or highest<val):
                highest = val
        else:
            idx,x,under,over = node
            assert type(idx) is type(x) is int and 1<=idx<K and 0<=x<len(state[2])
            low,high = l[:],h[:]
            low[idx-1] = max(low[idx-1],x)
            high[idx-1] = min(high[idx-1],x)
            pending.extend([(over,low,h),(under,l,high)])
    assert sorted(seen)==list(range(len(items))) and highest is not None
    return t,len(seen),highest


def table(name):
    if name not in CLAIMS:
        return prior.table(name)
    c = CLAIMS[name]
    header,parts = json.loads(gzip.decompress((HERE/'tables'/(name+'.json.gz')).read_bytes()))
    assert [F(x) for x in header]==[c.profile()[0],c.score,S]
    x = c.lower
    num,top = 0,F(0)
    for entry in parts:
        x,count,bound = part(name,c,x,entry)
        num += count
        top = max(top,bound)
    assert x==c.upper and num>0 and top<c.score
    print(name,num,'leaves, maximum',top,flush=True)
    return num


def direct():
    """Compute maxima independently at the rational piece boundaries."""
    def endpoints(a,t):
        if t<=F(1,4) or t==END:
            points = [(t,2*t)]
        else:
            assert t in (F(3,10),F(27,100))
            m = 4 if t==F(27,100) else F(8,3)
            points = [(F(1,4),F(1,2)),(t,F(1,2)+m*(t-F(1,4)))]
        return max([0]+[a*z-y for z,y in points])
    for key,(s,h,b,m) in ANALYTIC.items():
        q = F(8*s-21,8)
        assert 6<=s<=8 and 0<b<=END and 0<h<=END
        assert h+endpoints(q,h)+endpoints(q-1,min(h,b))==2*m,key
    print(len(ANALYTIC),'rational endpoint identities')


def statements():
    """Translate all bounds back to tuples, indexed by section."""
    rows = [[] for _ in range(9)]
    cuts = [{F(0),END} for _ in range(12)]
    taken = set()
    def include(key,params,source=0,demand=0,cap=END):
        assert key not in taken
        taken.add(key)
        q,p,l,h,m,delta,pairs = params
        i = [0,13,5,8,11,19,27,35,43].index(8*q)
        assert i>0 and p>0 and 0<=l<h<=END
        assert m==max(3-i,0) and delta==(F(5,16) if m else 0)
        cuts[i].update([l,h])
        if source:
            assert i<source and 5<=source<=7
            cuts[source+4].add(demand)
        if cap<END:
            assert 5<=i<=7
            cuts[i+4].add(cap)
        needs = []
        for v,z in pairs:
            j = i+1+v
            assert i<j<=8
            if j!=source or demand<z:
                cuts[j].add(z)
            needs.append((range(j,i,-1),z))
        rows[i].append((p,l,h,needs,source,demand,cap))
    for name,params in TABLE.items():
        include(name,params)
    for name,(q,p,(v,z,mark)) in AUX.items():
        assert (q,mark) in ((F(5,8),F(5,48)),(1,0))
        include(name,(q,p,0,END,int(q<1),3*mark,[(v,z)]))
    for obj in (BEFORE,CLAIMS):
        for name,c in obj.items():
            params = c.profile()
            assert params[0]==F([0,13,5,8,11,19,27,35,43][c.section],8)
            include(name,params,c.source,c.demand,c.limit)
    for name,(i,h,b,p) in ANALYTIC.items():
        include(name,(F(8*i-21,8),p,0,h,0,0,()),cap=b)
    return rows,cuts


def optimum(box,rows):
    """Take the minimum over all estimates that apply throughout a box."""
    scores = [F(0)]
    def works(j,z):
        return box[j][0]>=z or (5<=j<=7 and box[j+4][0]>=z)
    for i in range(1,9):
        start,stop = box[i]
        eligible = []
        for p,l,h,needs,src,demand,cap in rows[i]:
            if l>start or h<stop:
                continue
            if src and box[src+4][0]<demand:
                continue
            if cap<END and box[i+4][1]>cap:
                continue
            if all(any(works(j,z) for j in js) for js,z in needs):
                eligible.append(p)
        if i>=6:
            eligible.append((i-F(37,8))*stop)
        scores.append(min(eligible))
    return scores


def integer_bound(n,box,scores):
    total = n-F(5,8)
    for i in range(n-2,0,-1):
        size = 1<<(n-i)
        bounds = []
        if i<=8:
            step = F(1+(n%2==0)) if i==3 else F(1,8)
            bounds.append(step*((size*scores[i])//step))
        if i>=6:
            h = box[i][1] if i<=8 else END
            bounds.append((i-F(37,8))*int(size*h))
        if n==10 and i in (3,4):
            bounds.append(F(i-3,8))
        total += min(bounds)
    return total


def pieces(points):
    x = sorted(points)
    assert x[0]==0 and x[-1]==END
    return list(zip(x,x[1:]))


def totals():
    direct()
    rows,cuts = statements()
    print('number of intervals by coordinate',*[len(c)-1 for c in cuts[1:]])
    records = []
    for box in product(*(pieces(points) for points in cuts)):
        scores = optimum(box,rows)
        tail = (10-F(37,8))/(3*256)
        rate = sum(z/2**s for s,z in enumerate(scores))+tail
        records.append((rate,*(integer_bound(n,box,scores) for n in (10,11,16))))
    target,ten,eleven,sixteen = map(max,zip(*records))
    print(len(records),'boxes, threshold',target,'ten',ten,'eleven',eleven,'sixteen',sixteen)
    assert len(records)==23328 and target==F(127947,3200000) and 25*target<1
    assert (ten,eleven,sixteen)==(F(325,8),F(647,8),F(20789,8))
    assert all(x/2**n<target for n,x in enumerate(map(F,[1,6,19,ten,eleven]),7))
    for n in range(12,17):
        excess = n-F(5,8)-F(4,3)*(n-F(37,8))
        for s in range(9,n-1):
            excess -= (s-F(37,8))*(F(1<<(n-s),3)%1)
        assert excess<0
    assert F(4,3)*(17-F(37,8))>17-F(5,8)
    for k in (2583,2568):
        cost = (2-k%2)*(13+2*F(11,16))
        assert k+cost<=sixteen<k+2+cost
    print('sixteen, odd at most 2583 and even at most 2568, including empty')
    return target


def main():
    if sys.argv[1:]==['--totals']:
        totals()
        return
    if sys.argv[1:]:
        for name in sys.argv[1:]:
            table(name)
        return
    total = sum(table(name) for name in list(CLAIMS)+list(AUX)+list(TABLE)+list(BEFORE))
    for d in (6,7):
        ref.small(d)
    target = totals()
    print('PASS,',total,'leaves, threshold',target,'< 1/25')


if __name__=='__main__':
    main()
