"""Certificates using the delayed exit estimate. Python 3.10+, standard library.

The first pass rounds rewards and the positive layer terms upwards, and
the subtracted terms downwards, before converting to prefix variables.
"""
from fractions import Fraction as Q
from functools import cache
from math import lcm
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'density'))
from check_sections import check, mesh, ceildiv

SPECS = {
    'P': ('3/2',0,'1/3',0,'.030'),
    'Q': ('1/2',0,'1/3',0,'.0088'),
    'U': ('3/4',0,'1/3',0,'.0115'),
    'B': ('7/4',0,'1/3',0,'.0455'),
    'F': ('11/4',0,'1/3',0,'.261')
}
SCALE = 10**13
LIMIT = 2048
EDGES = [0]
for x in range(LIMIT):
    EDGES.append(EDGES[-1]+x.bit_count())


@cache
def uncut(a):
    values = [0]+[ceildiv(SCALE*((a.numerator-2*a.denominator)*j +
               2*EDGES[j]*a.denominator),a.denominator*j*j)
               for j in range(1,LIMIT+1)]
    # The logarithmic estimate at 2^11 applies to the entire open tail.
    values.append(ceildiv(SCALE*(a.numerator+9*a.denominator),
                          LIMIT*a.denominator))
    for j in range(LIMIT,0,-1):
        values[j] = max(values[j],values[j+1])
    return values


@cache
def first_bits(free):
    """Total ones among the lowest 'free' coordinates of a binary segment."""
    vals = [0]
    mask = (1<<free)-1
    for j in range(LIMIT):
        vals.append(vals[-1]+(j&mask).bit_count())
    return vals


def coefficients(a,c,H,node,positive,late=None,free=0,tilt=False):
    check(node[0]==0 and len(node)>=4 and len(node)%3==1)
    check(all(type(v) is int and v>=0 for v in node))
    cuts = list(zip(node[1::3],node[2::3],node[3::3]))
    check(all(1<=e<=LIMIT//2 and w>0 and
              ((t==0 and positive) or (e<=t and (t<=H+1 or t==e)))
              for e,t,w in cuts))
    total = sum(w for e,t,w in cuts)
    gamma = Q(1,8) if tilt is True else Q(tilt)
    check(0<=gamma<=Q(1,2))
    mult = lcm(4,gamma.denominator)*lcm(*(v for e,t,w in cuts for v in (e,t or 1)))
    denom = total*mult
    # Both the transfer and the marked correction are integral in this unit.
    coeff = [(w*(mult//(4*e)),e,w*(mult//t) if t else 0) for e,t,w in cuts]
    last = max(H,2*max(e for e,t,w in cuts)-1)
    cap = uncut(a)[last+1]
    if late is None:
        late = c
    check(0<=c<=late<=1 and type(free) is int and 0<=free<=16)
    cd = lcm(c.denominator,late.denominator)
    low,high = int(cd*c),int(cd*late)
    bits = first_bits(free)
    rewards = [0]
    for j in range(1,last+1):
        paid = cost = 0
        for v,e,u in coeff:
            if j<2*e:
                paid += v*min(4*e,8*e-4*j,5*e-2*j+max(0,4*e-3*j))
            b = 4*v*max(0,min(j,e-j))
            cost += 8*v*min(e,j) + b + max(0,b-u*j)
            if gamma:
                check((4*v)%gamma.denominator==0)
                cost += (4*v//gamma.denominator)*gamma.numerator*max(0,e-2*j)
        # paid/denom is the average tau. cost/denom is j times all
        # the averaged linear deductions.
        an,ad = a.numerator,a.denominator
        cn = low*bits[j]+high*(EDGES[j]-bits[j])
        score = (an*cd*denom*j + 2*ad*(EDGES[j]*cd*denom-cn*paid)
                 - cost*ad*cd*j)
        value = ceildiv(score*SCALE,ad*cd*denom*j*j)
        if j<=H:
            rewards.append(value)
        else:
            cap = max(cap,value)
    rewards.append(cap)
    charges = [0]
    plus = [0]
    for j in range(1,H+1):
        eligible = sum(w for e,t,w in cuts if e<=j)
        second = sum(w for e,t,w in cuts if e<=j and (t==0 or j<t))
        den = total*j*(j+1)
        charges.append(eligible*SCALE//den)
        plus.append(ceildiv(second*SCALE,den))
    return rewards,charges,plus


def one_interval(a,b,h,d,H,tree,bonus=None):
    check(type(d) is type(H) is int and 2<=d<=12 and 1<=H<LIMIT)
    unit,x,gap,c = mesh(d,h,b)
    check(unit%4==0 and min(gap)>=0)
    params = ()
    if bonus is not None:
        free,floor,tilt = bonus
        late = mesh(d,h,max(b,floor))[-1]
        params = (late,free,tilt)
    g = [2*max(0,z-unit//4) for z in x]
    good = all(r>=s for r,s in zip(gap,g))
    leaves = 0
    maxval = None
    stack = [(tree,[0]*H,[len(x)-1]*H)]
    while stack:
        node,lo,hi = stack.pop()
        if node[0]!=0:
            j,k,left,right = node
            check(type(j) is type(k) is int and 1<=j<=H and lo[j-1]<k<hi[j-1])
            stack.append((left,lo,[min(y,k) for y in hi[:j]]+hi[j:]))
            stack.append((right,lo[:j-1]+[max(y,k) for y in lo[j-1:]],hi))
            continue
        leaves += 1
        rew,minus,plus = coefficients(a,c,H,node,good,*params)
        best = [0]*len(x)
        for j in range(1,H+1):
            gapj = rew[j]-rew[j+1]
            u,v = lo[j-1],hi[j-1]
            check(0<=u<=v<len(x))
            if j>1:
                check(lo[j-2]<=u and hi[j-2]<=v)
            nxt = [None]*u
            high = None
            for i in range(u,v+1):
                y = best[i]+gapj*x[i]-minus[j]*gap[i]+plus[j]*g[i]
                if high is None or y>high:
                    high = y
                nxt.append(high)
            nxt.extend([high]*(len(x)-v-1))
            best = nxt
        val = best[-1]+rew[-1]*x[-1]
        if maxval is None or val>maxval:
            maxval = val
    return Q(maxval,unit*SCALE),leaves


def table(name,spec,root=ROOT/'sections',bonus=None,needed=None):
    params,entries = json.loads((root/(name+'.json')).read_text(encoding='utf8'))
    check(tuple(map(Q,params))==tuple(map(Q,spec)))
    a,lo,end,inherited,cap = map(Q,spec)
    check(0<=a<=3 and 0<=lo<end<=Q(1,3) and 0<=inherited<=Q(1,3))
    leaves = 0
    worst = Q(0)
    for h,d,H,tree in entries:
        h = Q(h)
        check(lo<h<=end)
        val,n = one_interval(a,max(lo,inherited),h,d,H,tree,bonus)
        check(val<cap,f'{name} in [{lo},{h}], {val} >= {cap}')
        worst = max(worst,val)
        leaves += n
        lo = h
    check(lo==end)
    if needed is not None:
        check(worst<needed)
    print(name,len(entries),'intervals,',leaves,'leaves, upper',
          f'{ceildiv(worst.numerator*10**9,worst.denominator)}/1000000000')
    return leaves

def endgame():
    sys.path.insert(0,str(ROOT))
    from cases import test_dimension
    for d in (6,7):
        test_dimension(d)
    lam = Q(9,8)
    rho = Q(3497,67500)
    total = sum(Q(row[-1])/2**s for s,row in enumerate(SPECS.values(),1))+Q(11,384)
    check(total==Q(3497,60000)==rho*lam and rho<Q(1,19))
    check(7+1-Q(2,3)<rho*Q(7,6)*128)
    check(8+2+4<rho*Q(7,6)*256)
    def remainder(n):
        return sum((4*s-17)*pow(2,n-s,3) for s in range(6,n-1))
    check(remainder(9)==25 and Q(4,12)-128*Q(SPECS['Q'][-1])<0)
    for n in range(10,17):
        check(65-4*n-remainder(n)<0)
    check(remainder(16)==299)
    for parity,bound in [(1,3359),(0,3346)]:
        limit = (total*2**16-Q(298,12)-(2-parity)*Q(117,8))/lam
        check(2*((limit-parity)//2)+parity==bound)
        print('16 points, parity',parity,'at most',bound,'rows including the empty set')
    print('Density coefficient',rho,'< 1/19')


if __name__=='__main__':
    leaves = sum(table(k,v) for k,v in SPECS.items())
    check(leaves==1136)
    endgame()
    print('PASS,',len(SPECS),'tables,',leaves,'leaves')
