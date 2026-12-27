"""Independent unrounded check of the new tables using a backwards recurrence.

This file has no imports from either of the other checkers. The common input
consists only of the four JSON witnesses. Run with python3 -IBS.
"""
from fractions import Fraction as F
from functools import cache
from math import lcm
from pathlib import Path
import json

if not __debug__:
    raise SystemExit('The tests require assertions.')
BASE = Path(__file__).resolve().parent
P = F(1,3)
LIMIT = 1024
TABLES = dict(P=(4*P, F(275,10000)), Q=(P,F(92,10000)),
              U=(F(1),F(185,10000)), B=(F(2),F(755,10000)))


def edges(j):
    # Count occurrences of each bit separately in 0,...,j-1.
    total, bit = 0,1
    while bit<j:
        periods, rem = divmod(j,2*bit)
        total += periods*bit + max(rem-bit,0)
        bit *= 2
    return total


R = [F(0)] + [F(2*edges(j),j) for j in range(1,LIMIT+1)]


def free_tail(a):
    # For j >= 1024 use (a+log_2 j-2)/j <= (a+8)/1024.
    r = [F(0)]*(LIMIT+2)
    r[-1] = (a+8)/LIMIT
    for j in reversed(range(1,LIMIT+1)):
        r[j] = max((a+R[j]-2)/j,r[j+1])
    return r


def distance(x):
    return min(x%1,(-x)%1)


def minorant(z,d):
    y = distance((2**d)*z)
    last = min(2*y,1-y)/2**d
    return last + sum(distance(2**i*z)/2**i for i in range(d))


@cache
def grid(d,top,b,m):
    assert type(d) is int and 2<=d<=12 and m in (1,2)
    pts = [F(i,6*2**d) for i in range(6*2**d+1) if i%6 in (0,2,3,4)]
    stop = 1-b
    c = min([F(1),minorant(stop,d)/stop] +
            [minorant(x,d)/x for x in pts if 0<x<stop])
    assert 0<=c<=1
    xs = [x for x in pts if x<top] + [top]
    ys = [minorant(x,d)-2*x-sum(2*max(0,x-F(1,2**r)) for r in range(1,m+1))
          for x in xs]
    assert xs[0]==0 and min(ys)>=0
    scale = lcm(*(x.denominator for x in xs+ys))
    return c,scale,[int(x*scale) for x in xs],[int(x*scale) for x in ys]


@cache
def benefit(j,ell,q):
    paid = min(F(1),2-F(j,ell)) if j<=q else F(0)
    freed = min(F(1,q),max(0,F(1,j)-F(1,ell)))
    return paid,F(2,max(j,ell)),freed


def exact_leaf(a,c,m,h,tail,witness):
    assert witness[0]==0 and len(witness)>1 and len(witness)%3==1
    assert all(type(t) is int and t>0 for t in witness[1:])
    cuts = [witness[i:i+3] for i in range(1,len(witness),3)]
    assert all(ell<=512 and ell<=q<2*ell for ell,q,w in cuts)
    size = sum(w for _,_,w in cuts)
    end = max(h,max(q for _,q,_ in cuts))
    rewards = []
    charges = []
    for j in range(1,end+1):
        r = F(0)
        for ell,q,w in cuts:
            paid,base,free = benefit(j,ell,q)
            r += w*((a+(1-c*paid)*R[j])/j - base - m*free)
        rewards.append(r/size)
        if j<=h:
            charges.append(F(sum(w for e,_,w in cuts if e<=j),size*j*(j+1)))
    cap = max(rewards[h:]+[tail[end+1]])
    seq = rewards[:h]+[cap]
    gain = [x-y for x,y in zip(seq,seq[1:])]
    # One common denominator, with no rounding in either direction.
    factor = lcm(*(x.denominator for x in gain+charges+[cap]))
    return factor,int(cap*factor),[int(x*factor) for x in gain],[int(x*factor) for x in charges]


def maximum(xs,ys,lo,hi,cap,gain,charges):
    # Suffix optimum for z_j >= x. No propagation of the cut to any
    # other coordinate. The order constraints are in the recurrence.
    nxt = [0]*len(xs)
    for start,end,s,t in reversed(list(zip(lo,hi,gain,charges,strict=True))):
        score = None
        row = [None]*len(xs)
        for i in reversed(range(end+1)):
            if i>=start and nxt[i] is not None:
                value = nxt[i]+s*xs[i]-t*ys[i]
                if score is None or score<value:
                    score = value
            row[i] = score
        nxt = row
    if nxt[0] is None:
        return None
    return cap*xs[-1]+nxt[0]


def solve(a,low,top,d,h,m,tree,tail):
    assert type(h) is int and 1<=h<512
    c,scale,x,y = grid(d,top,low,m)
    count = 0
    worst = None
    pending = [(tree,[0]*h,[len(x)-1]*h)]
    while pending:
        node,lo,hi = pending.pop()
        if node[0]==0:
            count += 1
            unit,cap,gain,cost = exact_leaf(a,c,m,h,tail,node)
            opt = maximum(x,y,lo,hi,cap,gain,cost)
            if opt is not None:
                value = F(opt,unit*scale)
                worst = value if worst is None else max(worst,value)
            continue
        i,k,first,second = node
        assert type(i) is type(k) is int and 1<=i<=h and 0<=k<len(x)
        right = lo.copy()
        right[i-1] = max(right[i-1],k)
        left = hi.copy()
        left[i-1] = min(left[i-1],k)
        pending.extend(((first,lo,left),(second,right,hi)))
    assert worst is not None
    return worst,count


def small_lists():
    # Generate partitions of k-1, appending a distinguished singleton.
    def partitions(rem,limit):
        if rem==0:
            yield ()
        for v in range(1,min(rem,limit)+1):
            for rest in partitions(rem-v,v):
                yield rest+(v,)

    profile = [6*i-2*edges(i) for i in range(65)]
    count = 0
    for k in range(1,22):
        c = min([F(1)]+[F(profile[i],i) for i in range(1,65-k)])
        for tail in partitions(k-1,k):
            count += 1
            parts = (1,)+tail

            def valid(ell,q,m):
                value = F(0)
                z = 0
                for j in parts:
                    next_z = z+j
                    paid,_,bonus = benefit(j,ell,q)
                    value += (1-c*paid)*R[j] - m*j*bonus
                    gap = profile[next_z]-profile[z]
                    if m==2:
                        gap -= 2*(max(0,next_z-16)-max(0,z-16))
                    value -= F(gap,max(ell,j))
                    z = next_z
                # The least even integer strictly greater than -4r/3.
                return value < 2*((-2*len(parts))//3+1)
            assert any(valid(e,q,m) for e in range(1,8) for q in (e,2*e-1)
                       for m in (1,2)),parts
    assert count==2714


def main():
    total = 0
    caps = []
    for key,(a,target) in TABLES.items():
        fixed,rows = json.loads((BASE/'sections'/(key+'.json')).read_text())
        assert list(map(F,fixed))==[a,0,P,0,target]
        lo = F(0)
        worst = F(0)
        tail = free_tail(a)
        for end,d,h,m,tree in rows:
            top = F(end)
            assert lo<top<=P
            bound,count = solve(a,lo,top,d,h,m,tree,tail)
            assert bound<target,(key,end,bound)
            worst = max(worst,bound)
            total += count
            lo = top
        assert lo==P
        caps.append(target)
        print(key,'exact maximum of rational leaf bounds',worst)
    assert total==875
    small_lists()
    cost = sum(x/2**s for s,x in enumerate(caps,1))+P/8
    assert cost*F(6,7)==F(31079,560000)<F(1,18)
    assert cost*128>8 and cost*256>12+128*caps[0]+64*caps[1]
    # Compare direct finite sums, not the closed formula for R_n.
    for n in range(9,17):
        direct = sum(x*2**(n-s) for s,x in enumerate(caps,1)) + n
        direct += sum((s-4)*(2**(n-s)//3) for s in range(5,n-1))
        assert direct < cost * 2**n
    for parity,limit in [(1,3601),(0,3588)]:
        assert F(7,6)*limit+(2-parity)*F(89,6) <= direct
        assert F(7,6)*(limit+2)+(2-parity)*F(89,6) > direct
    print('PASS,',total,'leaves, 2714 small lists, density and parity bounds')


if __name__=='__main__':
    main()
