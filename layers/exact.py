"""Unrounded backwards check. Input: the JSON witnesses only.

Independently computes all coefficients from the formulas in the note.
Uses no other verifier in this repository.
"""
from fractions import Fraction as F
from functools import cache
from math import lcm
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError('Assertions must be enabled.')
HERE = Path(__file__).resolve().parent
N = 4096
SPEC = dict(P=(F(3,2),F(3,100)),Q=(F(1,2),F(11,1250)),U=(F(3,4),F(23,2000)),
            B=(F(7,4),F(91,2000)),F=(F(11,4),F(261,1000)))


def digits(j):
    return sum((j//(2*r))*r+max(0,j%(2*r)-r)
               for r in (2**i for i in range(j.bit_length())))


R = [0]+[F(2*digits(i),i) for i in range(1,N+1)]


@cache
def free(a):
    row = [F(0)]*(N+2)
    row[-1] = (a+10)/N
    for j in range(N,0,-1):
        row[j] = max(row[j+1],(a-2+R[j])/j)
    return row


def dist(z):
    return min(z%1,(-z)%1)


def minor(z,d):
    z = F(z)
    h = dist(2**d*z)
    return min(2*h,1-h)/2**d+sum(dist(2**i*z)/2**i for i in range(d))


@cache
def grid(d,low,high):
    low,high = F(low),F(high)
    assert 2<=d<=12 and 0<=low<high<=F(1,3)
    knots = [F(i,6*2**d) for i in range(6*2**d+1) if i%6 in (0,2,3,4)]
    b = 1-low
    c = min([F(1),minor(b,d)/b]+[minor(x,d)/x for x in knots if 0<x<b])
    x = [v for v in knots if v<high]+[high]
    y = [minor(v,d)-2*v for v in x]
    g = [max(0,2*v-F(1,2)) for v in x]
    assert type(c) is F and x[0]==0 and 0<=c<=1 and min(y)>=0
    unit = lcm(*(s.denominator for s in x+y+g))
    return c,unit,tuple(tuple(int(s*unit) for s in row) for row in (x,y,g))


@cache
def parts(ell,t,j):
    ratio = F(j,ell)
    # The kink in (4) of the delayed-transfer note has four linear pieces.
    if ratio<=1:
        weight = F(1)
    elif ratio<=F(4,3):
        weight = (9-5*ratio)/4
    elif ratio<=F(3,2):
        weight = F(5,4)-ratio/2
    else:
        weight = max(0,2-ratio)
    b = max(0,min(F(1,ell),F(1,j)-F(1,ell)))
    extra = b if t==0 else max(0,b-F(1,t))
    return weight,b+extra+F(2,max(ell,j))


@cache
def directional_rate(c,extra):
    if extra is None:
        return [c*x for x in R]
    v,c_upper,_ = extra
    assert c<=c_upper<=1 and v>=0
    # Full binary cycles in each v-dimensional fibre, followed by one
    # shorter fibre. Recompute its edge count by periods.
    cycle = 1<<v
    top = digits(cycle)
    rate = [0]
    for j in range(1,N+1):
        whole,rest = divmod(j,cycle)
        first = 2*F(whole*top+digits(rest),j)
        rate.append(c_upper*R[j]-(c_upper-c)*first)
    return rate


def leaf(a,c,H,tree,grid,xlo,xhi,extra=None):
    x,y,g = grid
    rate = directional_rate(c,extra)
    assert tree[0]==0 and len(tree)%3==1 and len(tree)>1
    assert all(type(t) is int and t>=0 for t in tree)
    entries = [tree[i:i+3] for i in range(1,len(tree),3)]
    pos = all(v>=w for v,w in zip(y,g))
    for e,t,w in entries:
        assert w and 1<=e and 2*e<=N
        assert (not t and pos) or t==e or e<t<=H+1
    stop = max(H,2*max(e for e,t,w in entries))
    total = sum(w for e,t,w in entries)
    fees = []
    alpha = []
    beta = []
    for j in range(1,stop+1):
        val = F(0)
        for ell,t,w in entries:
            tau,deduction = parts(ell,t,j)
            if extra and extra[2]:
                mark = F(1,8) if extra[2] is True else F(extra[2])
                assert 0<=mark<=F(1,2)
                deduction += mark*max(F(0),F(1,j)-F(2,ell))
            val += w*((a+R[j]-tau*rate[j])/j-deduction)
        fees.append(val/total)
        if j<=H:
            den = total*j*(j+1)
            alpha.append(F(sum(w for e,t,w in entries if e<=j),den))
            beta.append(F(sum(w for e,t,w in entries if e<=j and (t==0 or j<t)),den))
    last = max(fees[H:]+[free(a)[stop+1]])
    fees = fees[:H]+[last]
    gain = [v-w for v,w in zip(fees,fees[1:])]
    unit = lcm(*(v.denominator for v in gain+alpha+beta+[last]))
    suffix = [0]*len(x)
    for j in reversed(range(H)):
        d,p,q = [int(v[j]*unit) for v in (gain,alpha,beta)]
        highest = None
        new = [None]*len(x)
        for k in range(xhi[j],-1,-1):
            if k>=xlo[j] and suffix[k] is not None:
                val = suffix[k]+d*x[k]-p*y[k]+q*g[k]
                if highest is None or val>highest:
                    highest = val
            new[k] = highest
        suffix = new
    if suffix[0] is None:
        return None
    return last*x[-1]+F(suffix[0],unit)


def replay(name,a,goal,where=HERE/'sections',bottom=F(0),end=F(1,3),bonus=None,needed=None):
    data = (where/(name+'.json')).read_text()
    head,intervals = json.loads(data)
    assert tuple(map(F,head))==(a,bottom,end,0,goal)
    worst = None
    n = 0
    low = F(bottom)
    for v,d,H,tree in intervals:
        top = F(v)
        assert type(d) is type(H) is int and 1<=H<N
        c,scale,pts = grid(d,low,top)
        extra = None
        if bonus is not None:
            v,floor,tilt = bonus
            # The upper entrance constant is computed independently of
            # the grid of the score's own interval.
            c2 = grid(d,max(low,floor),F(1,3))[0] if max(low,floor)<F(1,3) else F(1)
            extra = (v,c2,tilt)
        queue = [(tree,[0]*H,[len(pts[0])-1]*H)]
        while queue:
            node,left,right = queue.pop()
            if node[0]==0:
                n += 1
                val = leaf(a,c,H,node,pts,left,right,extra)
                if val is not None:
                    val /= scale
                    worst = val if worst is None else max(val,worst)
                continue
            j,k,u,w = node
            assert type(j) is type(k) is int and 1<=j<=H and 0<=k<len(pts[0])
            l = left.copy()
            r = right.copy()
            l[j-1] = max(l[j-1],k)
            r[j-1] = min(r[j-1],k)
            queue.extend(((u,left,r),(w,l,right)))
        low = top
    assert low==end and worst<goal
    if needed is not None:
        assert worst<needed
    print(name,'maximum rational leaf bound',worst)
    return n


def small(d,strict_first=False,equal_first=False):
    n = 2**d
    p = [d*i-2*digits(i) for i in range(n+1)]
    l = lcm(*range(1,n+1))
    choices = []
    for ell in range(1,17):
        for q in {ell,2*ell-1}:
            for m in (2,1):
                old = [0]+[min(l,2*l-i*(l//ell)) if i<=q else 0 for i in range(1,n//3+1)]
                # The previous inequality uses b=min(1/q, 1/j-1/ell).
                fees = [0]+[m*min(l*i//q,max(0,l-i*(l//ell))) for i in range(1,n//3+1)]
                p1 = [v-(m-1)*max(0,2*i-n//2) for i,v in enumerate(p)]
                choices.append((ell,old,fees,p1))
    def parts(k,j):
        if k==0:
            yield ()
        for i in range(1,min(j,k)+1):
            for tail in parts(k-i,i):
                yield (i,)+tail
    count = 0
    for k in range(1,n//3+1):
        c = min([l]+[v*(l//i) for i,v in enumerate(p[:n+1-k]) if i])
        for part in parts(k-1,k):
            count += 1
            seq = part+(1,)
            rows = len(seq)
            # Least sign sum of the required parity strictly above the cap.
            if equal_first:
                goal = -F(rows,2)
                if rows==1 or seq.count(1)>=3 or (seq.count(1)==2 and sum(i%2 for i in seq)==2):
                    goal = min(goal,F(-rows-(3 if d==6 else 2)))
            elif d==6:
                goal = F(-4*rows-(2 if rows!=3 else 0),3)
                if strict_first:
                    units = seq.count(1)
                    if rows==1 or units>=3 or (units==2 and sum(i%2 for i in seq)==2):
                        goal = F(-4*rows-4,3)
            else:
                goal = min(2-F(4*rows,3),-F(rows,2))
            bad = (2*((goal-rows*d)//2+1)+rows*d)*l**3
            for ell,w,fees,p1 in choices:
                m = 0
                z = k
                for j in seq:
                    m += int(l*R[j])*(l*l-c*w[j])
                    m -= (fees[j]+(p1[z]-p1[z-j])*(l//max(ell,j)))*l*l
                    z -= j
                if m<bad:
                    break
            else:
                raise ArithmeticError(seq)
    assert count==(2714 if d==6 else 259891)
    print(d,'dimensions,',count,'reverse lists checked')


def main():
    nleaf = sum(replay(k,*v) for k,v in SPEC.items())
    assert nleaf==1136
    for d in (6,7):
        small(d)
    p = F(3497,67500)
    caps = [v for a,v in SPEC.values()]
    assert p<F(1,19)
    assert sum(v/2**i for i,v in enumerate(caps,1))+F(11,384)==p*F(9,8)
    assert p*F(7,6)*128>F(22,3) and p*F(7,6)*256>14
    # Direct finite sums. For n>=17 even the correction without modular
    # residues is strictly negative.
    for n in range(9,18):
        val = n-F(1,4)+sum(v*2**(n-i) for i,v in enumerate(caps,1) if n!=9 or i!=2)
        val += sum((i-F(17,4))*(2**(n-i)//3) for i in range(6,n-1))
        assert val<p*F(9,8)*2**n
        if n==16:
            for k in (3359,3346):
                eps = 2-k%2
                assert F(9,8)*k+eps*F(117,8)<=val<F(9,8)*(k+2)+eps*F(117,8)
    print('PASS,',nleaf,'leaves, density, small cases and parity bounds')


if __name__=='__main__':
    main()
