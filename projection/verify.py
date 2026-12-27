"""Forward replay of projection estimates with integer upper bounds."""
from fractions import Fraction as Q
from math import lcm
from bisect import bisect_left
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError('Use Python without -O.')
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from multiple import verify as previous
from multiple.data import TABLE, AUX, S
from projection.data import THIRD, CLAIMS

check = previous.check


def narrow(c, low, unit, grid, rows, K):
    """Add rational knots for certified lower and upper endpoints."""
    fixed = []
    if c.source:
        d = c.source-c.section-1
        for j,b in ((1,low**(d+1)),(2**d,low)):
            check(1<=j<K)
            fixed.append((j,Q((b*c.demand*65536)//1,131072)))
    top = Q(grid[-1],unit)
    ceiling = min(c.limit,top)
    extra = set([ceiling]+[b for _,b in fixed])
    check(all(0<=x<=top for x in extra))
    # Interpolate the old piecewise linear functions without changing
    # their graphs. Every new ordinate enters the integer scale.
    values = {Q(x,unit):[Q(t,unit) for t in col] for x,col in zip(grid,zip(*rows))}
    for x in extra-values.keys():
        k = bisect_left(grid,x*unit)
        check(0<k<len(grid))
        w = (x*unit-grid[k-1])/(grid[k]-grid[k-1])
        values[x] = [(r[k-1]+w*(r[k]-r[k-1]))/unit for r in rows]
    new = sorted(values)
    scale = lcm(unit,*(x.denominator for x in new),
                *(y.denominator for r in values.values() for y in r))
    z = [int(x*scale) for x in new]
    lines = [[int(scale*v) for v in row] for row in zip(*(values[x] for x in new))]
    lo,hi = [0]*K,[len(z)-1]*K
    hi[1] = new.index(ceiling)
    for j,x in fixed:
        start = new.index(x)
        for i in range(j,K):
            lo[i] = max(lo[i],start)
    check(all(x<=y for x,y in zip(lo,hi)))
    return scale,z,lines,lo,hi


def table(name):
    if name not in CLAIMS:
        return previous.table(name)
    c = CLAIMS[name]
    header,parts = json.loads((HERE/'tables'/(name+'.json')).read_text())
    params = c.profile()
    check(tuple(map(Q,header))==(params[0],c.score,S))
    low = c.lower
    total = 0
    worst = Q(0)
    for entry in parts:
        check(Q(entry[0])==low)
        def refine(*args):
            return narrow(c,low,*args)
        bound,n = previous.block(name,entry,params,refine)
        worst = max(worst,bound)
        total += n
        low = Q(entry[1])
    check(low==c.upper and total>0)
    print(name,len(parts),'intervals,',total,'leaves, upper',
          f'{previous.ceildiv(worst.numerator*10**10,worst.denominator)}/10000000000',
          flush=True)
    return total

def cells():
    """Disjoint interiors, closed faces. Keep even the redundant cases."""
    from itertools import product

    def spans(*breaks):
        points = [Q(0)]+[Q(t) for t in breaks]+[THIRD]
        check(all(x<y for x,y in zip(points,points[1:])))
        return list(zip(points,points[1:]))

    boxes = [spans('.30'),spans('.27','.30','.32'),spans('.27','.30'),
             spans('.27'),spans('5/32'),spans('3/32','1/8','3/16','7/32')]
    for indices in product(*(range(len(q)) for q in boxes)):
        u,f,g,h,v,w = [q[i] for q,i in zip(boxes,indices)]
        yield indices, [None,u]+[(0,THIRD)]*3+[f,g,h], {5:v,6:w}


def choose(indices):
    i,f,g,h,v,w = indices
    p = ('H' if i else 'B' if f>=2 else 'E' if g>=2 else
         'K' if f or g else 'M' if h else 'L')
    q = ('Xa' if f==3 else 'Xb' if f==2 else 'Q64' if w==4 else
         'Xd' if f else 'Q61' if w and (g or h) else 'Xm' if g or h else 'Xl')
    y = ('U5' if v else 'U64' if w==4 and (f or g) else
         'U63' if w>=3 and (f or g or h) else 'Ya' if f==3 else
         'U62' if w>=2 else 'Yb' if f==2 else 'Yd' if f else
         'U7' if g or h else 'Z')
    b = ('B64' if w==4 else 'B62' if w>=2 else
         'Sa' if f==3 else 'R7' if f or g or h else 'R')
    a = ['T0','T2','T3','T'][f] if v else 'F'+str(f)
    if w==4:
        c = ['X60','X6',None][g]
    else:
        c = 'G'+str(g)+str(max(g+1,w+1))
    return p,q,y,b,a,c,None if h else 'X7'


def estimate(index, intervals, unique):
    names = choose(index)
    caps = []
    for s,name in enumerate(names,1):
        low,high = intervals[s]
        p = max(3-s,0)
        if name is None:
            check(s>=6)
            caps.append(Q(8*s-37,8)*high)
            continue
        if name in AUX:
            a,cap,(skip,floor,gamma) = AUX[name]
            check(s in [2,3] and p*Q(5,8)==6*gamma)
            floors = [(skip,floor)]
        else:
            if name in CLAIMS:
                c = CLAIMS[name]
                check(c.section==s)
                if c.source:
                    check(s<c.source and c.demand<=unique[c.source][0])
                if c.limit<THIRD:
                    check(unique[s][1]<=c.limit)
                row = c.profile()
            else:
                row = TABLE[name]
            a,cap,l,h,count,d,floors = row
            check(l<=low<=high<=h and count==p)
            check(d==(Q(5,16) if count else 0))
        check(8*a==[0,13,5,8,11,19,27,35][s])
        for skipped,t in floors:
            check(any(max(intervals[r][0],unique.get(r,(0,0))[0])>=t
                      for r in range(s+1,s+skipped+2)))
        caps.append(cap)
    total = Q(35,3072)+sum(v/2**s for s,v in enumerate(caps,1))

    def finite(n):
        score = 8*n-5
        for s in range(1,n-1):
            size = 2**(n-s)
            if s<=7:
                term = (8*size*caps[s-1])//1
                if s==3:
                    term = 0 if n==10 else 16*(term//16)
                if s==4 and n==10:
                    term = min(term,1)
            if s>=6:
                upper = intervals[s][1] if s<=7 else THIRD
                simple = (8*s-37)*((size*upper)//1)
                term = min(term,simple) if s<=7 else simple
            score += term
        return Q(score,8)
    return total,finite(10),finite(16)


def combine():
    values = []
    used = set()
    details = {}
    for cell, bounds, unique in cells():
        score = estimate(cell,bounds,unique)
        values.append(score)
        names = choose(cell)
        used.update(names)
        key = cell[-2:]
        if key not in details or details[key][0]<score[0]:
            details[key] = score[0],names
    check(len(values)==480 and used==set(AUX)|set(TABLE)|set(CLAIMS)|{None})
    for pair,(val,row) in sorted(details.items()):
        print('classes',*pair,':',' '.join(n or '-' for n in row),'value',val)
    threshold,ten,sixteen = map(max,zip(*values))
    print(len(values),'cells, threshold',threshold,'ten',ten,'sixteen',sixteen)
    check(threshold==Q(33313,800000)<Q(1,24))
    check(ten==41 and sixteen==Q(21643,8))
    for n,x in enumerate([1,6,19,ten],7):
        check(x<2**n*threshold)
    for n in range(11,17):
        r = sum((8*s-37)*pow(2,n-s,3) for s in range(8,n-1))
        check(133-8*n-r<0)
    check(133-8*17<0)
    for parity in (1,0):
        limit = sixteen-(2-parity)*Q(115,8)
        print('sixteen, parity',parity,'at most',2*((limit-parity)//2)+parity,'including empty')
    return threshold


def main():
    from layers.cases import test_dimension
    previous.exits()
    if sys.argv[1:]:
        for name in sys.argv[1:]:
            table(name)
        return
    count = sum(table(name) for name in CLAIMS)
    earlier = sum(table(name) for name in list(TABLE)+list(AUX))
    for d in (6,7):
        test_dimension(d)
    result = combine()
    print('PASS,',count,'additional leaves,',earlier,'earlier leaves, threshold',result,'< 1/24')


if __name__=='__main__':
    main()
