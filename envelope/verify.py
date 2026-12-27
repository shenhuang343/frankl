"""Forward replay. Rounding is upwards within each local optimization."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import gzip
import json
import sys

if not __debug__:
    raise RuntimeError("Run without -O.")
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from multiple import verify as local
from multiple.data import TABLE, AUX, S
from projection import verify as prev
from projection.data import THIRD, CLAIMS as PRIOR
from envelope.data import ANALYTIC, CLAIMS

check = local.check


def read(name):
    with gzip.open(HERE/'tables'/(name+'.json.gz'),'rt',encoding='ascii') as file:
        return json.load(file)


def table(name):
    if name not in CLAIMS:
        return prev.table(name)
    c = CLAIMS[name]
    header,parts = read(name)
    cfg = c.profile()
    check(tuple(map(Q,header))==(cfg[0],c.score,S))
    bottom = c.lower
    leaves = 0
    top = Q(0)
    for entry in parts:
        check(Q(entry[0])==bottom)
        def refine(*args):
            return prev.narrow(c,bottom,*args)
        value,k = local.block(name,entry,cfg,refine)
        leaves += k
        top = max(top,value)
        bottom = Q(entry[1])
    check(bottom==c.upper and leaves>0)
    print(name,len(parts),'intervals,',leaves,'leaves, upper',
          f'{local.ceildiv(top.numerator*10**10,top.denominator)}/10000000000',flush=True)
    return leaves


def direct():
    """Evaluate the endpoint estimates of lines.md with rational arithmetic."""
    def maximum(q,h):
        if h==THIRD:
            return max(0,(q-2)/3)
        v = max(0,(q-2)/4)
        if h==Q(1,4):
            return v
        if h==Q(3,10):
            return max(v,h*q-Q(19,30))
        check(h==Q(27,100))
        return max(v,h*q-Q(29,50))
    for key,(s,h,b,m) in ANALYTIC.items():
        a = s-Q(21,8)
        check(s in (6,7,8) and 0<b<=THIRD and 0<h<=THIRD)
        check(2*m==h+maximum(a,h)+maximum(a-1,min(h,b)),key)
    print(len(ANALYTIC),'analytic bounds checked')


def spans(*points):
    vals = [Q(0)]+[Q(p) for p in points]+[THIRD]
    assert vals==sorted(set(vals))
    return list(zip(vals,vals[1:]))


def cells():
    ranges = (spans('.30'),spans('.27','.30','.32'),spans('.27','.30'),
              spans('.27','.30','5/16'),spans('.27','.30'),spans('3/32','5/32'),
              spans('3/32','1/8','5/32','3/16','7/32','15/64','31/128','1/4','.3'),
              spans('1/4','.30'))
    for ix in product(*(range(len(z)) for z in ranges)):
        a,f,g,h,i,v,w,u = (z[j] for z,j in zip(ranges,ix))
        yield ix,[None,a]+[(0,THIRD)]*3+[f,g,h,i],{5:v,6:w,7:u}


def options():
    """Sort each section by increasing score. Validate the score functions."""
    rows = [[] for _ in range(9)]
    parameters = [0,13,5,8,11,19,27,35,43]
    def register(name,s,profile,r=0,t=0,b=THIRD):
        a,m,l,h,p,d,conds = profile
        check(8*a==parameters[s] and p==max(3-s,0))
        check(d==(Q(5,16) if p else 0))
        check(0<=l<h<=THIRD and m>0)
        check(all(s+v+1<=8 for v,_ in conds))
        rows[s].append((m,name,l,h,b,r,t,conds))
    for name,spec in TABLE.items():
        register(name,parameters.index(8*spec[0]),spec)
    for name,(a,m,(v,f,g)) in AUX.items():
        s = parameters.index(8*a)
        check(s in (2,3) and 48*g==5*(3-s))
        register(name,s,(a,m,0,THIRD,3-s,3*g,[(v,f)]))
    for source in (PRIOR,CLAIMS):
        for name,c in source.items():
            register(name,c.section,c.profile(),c.source,c.demand,c.limit)
    for name,(s,h,b,m) in ANALYTIC.items():
        register(name,s,(s-Q(21,8),m,0,h,0,0,()),b=b)
    keys = [v[1] for row in rows for v in row]
    check(len(keys)==len(set(keys)))
    return [sorted(row) for row in rows]


def choose(rows,bounds,first):
    price = [Q(0)]
    chosen = []
    for s in range(1,9):
        low,high = bounds[s]
        best = None if s<6 else ((8*s-37)*high/8,'-')
        # The end of a floor range may be later than its witness.
        proved = [max(bounds[j][0],first.get(j,(0,0))[0]) for j in range(s+1,9)]
        for m,name,l,h,b,r,t,conditions in rows[s]:
            if l>low or high>h or b<first.get(s,(0,THIRD))[1]:
                continue
            if r and first[r][0]<t:
                continue
            if any(max(proved[:v+1])<u for v,u in conditions):
                continue
            if best is None or m<best[0]:
                best = m,name
            break
        check(best is not None)
        price.append(best[0])
        chosen.append(best[1])
    return price,chosen


def rounded(n,bounds,price):
    """In units of one eighth, before integration over the height."""
    total = 8*n-5
    for s in range(1,n-1):
        size = 1<<(n-s)
        if s<=8:
            v = (8*size*price[s])//1
            if s==3:
                step = 16 if (n-s)%2 else 8
                v = 0 if n==10 else (v//step)*step
            if s==4 and n==10:
                v = min(v,1)
        if s>=6:
            b = bounds[s][1] if s<=8 else THIRD
            w = (8*s-37)*((size*b)//1)
            v = min(w,v) if s<=8 else w
        total += v
    return Q(total,8)


def totals():
    direct()
    rows = options()
    largest = {}
    used = set()
    records = []
    for ix,bounds,first in cells():
        price,chosen = choose(rows,bounds,first)
        used.update(chosen)
        score = Q(43,24*256)+sum(x/(1<<i) for i,x in enumerate(price))
        record = (score,*(rounded(n,bounds,price) for n in (10,11,16)))
        records.append(record)
        grouping = ix[-3]
        if grouping not in largest or largest[grouping][0]<score:
            largest[grouping] = score,ix,chosen
    for a,ix,chosen in largest.values():
        print('maximum',a,'at',*ix,'using',*chosen)
    rate,ten,eleven,sixteen = map(max,zip(*records))
    print(len(records),'boxes,',len(used), 'distinct choices including the linear bound')
    print('threshold',rate,'ten',ten,'eleven',eleven,'sixteen',sixteen)
    check(len(records)==25920 and rate==Q(127947,3200000)<Q(1,25))
    check((ten,eleven,sixteen)==(Q(325,8),Q(647,8),Q(20789,8)))
    for n,x in enumerate([1,6,19,ten,eleven],7):
        check(x<(1<<n)*rate)
    for n in range(12,17):
        loss = sum((8*s-37)*pow(2,n-s,3) for s in range(9,n-1))
        check(133-8*n-loss<0)
    check(133-8*17<0)
    for parity in (1,0):
        limit = sixteen-(2-parity)*Q(115,8)
        print('sixteen, parity',parity,'at most',2*((limit-parity)//2)+parity,'including empty')
    return rate


def main():
    from layers.cases import test_dimension
    if sys.argv[1:]==['--totals']:
        totals()
        return
    local.exits()
    if sys.argv[1:]:
        for name in sys.argv[1:]:
            table(name)
        return
    fresh = sum(table(name) for name in CLAIMS)
    old = sum(table(name) for name in list(TABLE)+list(AUX)+list(PRIOR))
    for d in (6,7):
        test_dimension(d)
    rate = totals()
    print('PASS,',fresh,'new leaves,',old,'earlier leaves, threshold',rate,'< 1/25')


if __name__=='__main__':
    main()
