"""Backward verification of the paired estimate, using rational coefficients.

Independent of verify.py and of the code that produced the tables. The
other checker in layers/exact.py supplies earlier estimates and its grid.
"""
import sys
from fractions import Fraction as F
from functools import cache
from math import lcm
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Assertions are required.")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from layers.exact import replay, grid, digits, small

S = 9*10**11
RESULT = F(54539,1200000)
T = F(1,3)
low = F(27,100)
middle = F(3,10)
high = F(8,25)
# The number of ordinary early directions excluding the marked one,
# floor, cap in 1e-5, start and end of the interval.
TABLE = {
    'P0': (3,0,2359,0,middle), 'P4': (3,low,2289,0,middle),
    'P2': (3,middle,2170,0,middle), 'P1': (2,low,2068,0,middle),
    'P': (2,middle,1968,0,T), 'B': (0,0,2740,0,T),
    'Fb': (0,0,13070,0,low), 'Fc': (0,0,15040,low,middle),
    'Fd': (0,0,17518,middle,high), 'F': (0,0,18751,high,T)
}


def triangle(points):
    """One convex mixture of the two affine functions on this triangle.
    At each vertex a*u+(1-a)*v must be nonnegative, for the same a.
    """
    lo,hi = F(0),F(1)
    for u,v in points:
        if u==v:
            assert u>=0
        elif u>v:
            lo = max(lo, F(-v,u-v))
        else:
            hi = min(hi, F(v,v-u))
    assert lo<=hi


@cache
def profile(n):
    q = 2**10
    d = n.bit_length()-1
    assert n==2**d
    prev = [0]
    for i in range(n):
        prev.append(prev[-1]+q*(d-2*i.bit_count()))
    rows = json.loads((HERE/'exit.json').read_text())[str(n)]
    assert len(rows)==2
    for m,line in enumerate([prev]+rows):
        assert len(line)==n+1 and all(type(x) is int for x in line)
        assert line[0]==0 and line[n]==-m*n*q
        def value(i,j):
            a = line[j]+(i-j)*q-line[(i+j)//2]-line[(i+j+1)//2]
            return a+line[i],a+prev[i]-j*q
        for i in range(n):
            for j in range(i):
                p,r = value(i+1,j),value(i,j+1)
                triangle([p,r,value(i,j)])
                triangle([p,r,value(i+1,j+1)])
            triangle([value(i,i),value(i+1,i),value(i+1,i+1)])
        prev = line
    print(n,'intervals,',n*n,'base triangles and',len(rows)*n*n,'higher-order triangles checked')
    return tuple(F(t,n*q) for t in prev)


def group(k,r,u):
    """Fix each possible high group first and check the minimum number
    of one-step generators needed for the compensation. No assumption
    about nonnegativity of the individual drops is used.
    """
    assert r[k]>=0
    # Enumerate the direct size or the size of the lower part.
    for direct in (0,1):
        records = []
        low_drop = 0
        for t in range(1, k if direct else (k+1)//2):
            s = k-(2-direct)*t
            # Allowed one-step sizes are exactly 1..min(s,t).
            low_drop = min(r[1:min(t,s)+1])-u
            available = t*r[t] if direct else 0
            assert available+s*low_drop>=0
            records.append((s,low_drop,available))
        # Arrange t in increasing order. For each high source size j
        # the range of t is j..k-j (direct), or j..(k-j)//2.
        for j in range(1, k//(5-direct)+1):
            h = 2
            while j*((1<<h)+1-direct)<=k:
                end = k-j if direct else min((k-j)//2,k-(j<<h))
                value = r[j]-h*u
                for t in range(j,end+1):
                    s,one,cash = records[t-1]
                    if value>=one:
                        continue
                    need = -cash-s*value
                    if need<=0:
                        continue
                    # Every missing coordinate either uses another j units
                    # of the t capacity, or accounts for j one-step generators.
                    n = max(0, h-(t-j)//j)
                    if (n+1)*j<=s:
                        assert n*j*(one-value)>=need,(k,j,h,t,direct)
                h += 1


def validate(K,data,marked,safe):
    assert len(data)==7 and all(len(row)==K for row in data)
    assert all(type(x) is int and 0<=x<=S for row in data for x in row)
    end = [row[-1] for row in data[:2]]
    total = K*sum(end)
    A,B = data[:2],data[2:4]
    g,transfer,y = data[4:]
    assert total+K*transfer[-1]==S and g[-1]==y[-1]==0
    assert all(x==0 or ok for x,ok in zip(end,safe))
    for row in (y,[t-v for t,v in zip(transfer,y)]):
        assert row[-1]>=0 and row==sorted(row,reverse=True)
    diff = [[x-y for x,y in zip(row,row[1:])] for row in A]
    assert all(min(row)>=0 for row in diff)
    assert all(i*(i+1)*(a+b)<=S for i,(a,b) in enumerate(zip(*diff),1))
    units = lcm(*range(1,K+1))
    # Distribute the reserved amounts starting at the deepest levels.
    drops = [[0]*K for _ in range(K)]
    credit = []
    for j in range(K):
        assert (j+1)*transfer[j]<=S and 2*(j+1)*g[j]<=marked*S
        budget = g[j]
        taken = [0]*(K-1)
        for q in range(2):
            available = end[q]+sum(diff[q][j:])
            assert B[q][j]<=available==A[q][j]
            budget += available+B[q][j]
            left = max(0,B[q][j]-end[q])
            for p in range(K-2,j-1,-1):
                add = min(left,diff[q][p])
                taken[p] += diff[q][p]+add
                left -= add
            assert not left
        assert budget*(j+1)<=total
        credit.append(budget+A[0][j]+A[1][j]+B[1][j])
        for p in range(j,K-1):
            drops[p+1][j+1] = drops[p][j+1]+S*(units//((p+1)*(p+2)))-units*taken[p]
    assert not B[0][-1] and not B[1][-1]
    for k in range(1,K):
        v = 2*units*transfer[k-1]
        group(k,drops[k-1],v)
        if marked:
            replace = (units//k)*S-units*g[k-1]
            alt = [0]+[drops[k-1][j]+replace-units*g[j-1] for j in range(1,k+1)]
            group(k,alt,v)
    return diff,credit,transfer,y,total



@cache
def setup(name,b,t,depth,sharp):
    a = F(5,2) if name.startswith('F') else F(3,2)
    v,floor,_,_,_ = TABLE[name]
    c,unit,(z,y,g) = grid(depth,b,t)
    c2 = grid(depth,max(b,floor),T)[0]
    boost = min(c+F(1,2),c2)
    if sharp:
        size = 2**(depth+1)
        data = profile(size)
        second = []
        for x in z:
            j,r = divmod(x*size,unit)
            target = data[j]+F(r,unit)*(data[j+1]-data[j])-F(2*x,unit)
            second.append(target)
        factor = lcm(*(u.denominator for u in second))
        second = [int(u*factor*unit) for u in second]
        y = [u*factor for u in y]
        z = [u*factor for u in z]
        unit *= factor
    else:
        second = [u-w for u,w in zip(y,g)]
    lines = [y,second]
    safe = [min(row)>=0 for row in lines]
    # Count all omissions on the lowest v bits in full blocks and
    # in a final remainder. The next bit represents the marked direction.
    savings = (1-b)*(v*(c2-c)+c2-boost)
    den = lcm(a.denominator,c.denominator,c2.denominator,boost.denominator,savings.denominator)
    regular,premium,late,cap = (int(u*den) for u in (c,boost,c2,savings))
    def ones(j,m):
        q,r = divmod(j,1<<m)
        return q*((m<<m)//2)+digits(r)
    base,rates,more = [0],[0],[0]
    for j in range(1,4097):
        n = digits(j)
        penalty = (premium-regular)*ones(j,v)+(late-premium)*ones(j,v+1)
        base.append(S*(int(a*den)*j+2*den*n))
        rates.append(2*(late*n-penalty))
        more.append(2*penalty-j*cap)
    return a,unit,z,lines,safe,den,base,rates,more


def leaf(name,b,t,depth,K,sharp,vectors,lo,hi):
    a,unit,z,lines,safe,l,base,rate,more = setup(name,b,t,depth,sharp)
    d,debit,transfer,y,tail = validate(K,vectors,name.startswith('P'),safe)
    best = (a+12)*S*l/4096
    p,q = best.numerator,best.denominator
    for j in range(K,4097):
        value = base[j]-(S-tail)*rate[j]-2*l*j*tail
        if q*value>p*j*j:
            p,q = value,j*j
    rewards = [F(base[j]-j*(transfer[j-1]*rate[j]+y[j-1]*more[j]),l*j*j)-debit[j-1]
               for j in range(1,K)]
    rewards.append(F(p,q*l))
    den = lcm(*(v.denominator for v in rewards))
    vals = [int(v*den) for v in rewards]
    # Each state is a lower bound on the next cumulative coordinate.
    suffix = [0]*len(z)
    for j in range(K-2,-1,-1):
        opt = None
        prev = [None]*len(z)
        price = vals[j]-vals[j+1]
        for k in range(hi[j],-1,-1):
            if k>=lo[j] and suffix[k] is not None:
                term = price*z[k]+suffix[k]-den*(d[0][j]*lines[0][k]+d[1][j]*lines[1][k])
                if opt is None or term>opt:
                    opt = term
            prev[k] = opt
        suffix = prev
    if suffix[0] is None:
        return None
    result = F(vals[-1]*z[-1]+suffix[0],den*unit*S)
    assert result<F(TABLE[name][2],100000),(name,b,t,result)
    return result


def verify(name):
    _,_,goal,prev,stop = TABLE[name]
    head,parts = json.loads((HERE/'tables'/(name+'.json')).read_text())
    a = F(5,2) if name.startswith('F') else F(3,2)
    assert tuple(map(F,head))==(a,F(goal,100000),S)
    total = 0
    worst = F(0)
    points = []
    for b,t,d,K,sharp,tree,sol in parts:
        b,t = F(b),F(t)
        assert prev==b<t<=T and type(d) is type(K) is int and 2<=K<=256
        assert type(sharp) is int and sharp in (0,1)
        points.append(b)
        prev = t
        size = len(grid(d,b,t)[2][0])
        queue = [(tree,[0]*(K-1),[size-1]*(K-1))]
        marks = []
        while queue:
            node,ll,rr = queue.pop()
            if len(node)==2:
                assert node[0]==0
                ix = node[1]
                assert type(ix) is int
                marks.append(ix)
                val = leaf(name,b,t,d,K,sharp,sol[ix],ll,rr)
                if val is not None:
                    worst = max(worst,val)
            else:
                j,h,left,right = node
                assert type(j) is type(h) is int and 1<=j<K and 0<=h<size
                l,r = ll[:],rr[:]
                l[j-1] = max(l[j-1],h)
                r[j-1] = min(r[j-1],h)
                queue.extend(((right,l,rr),(left,ll,r)))
        assert sorted(marks)==list(range(len(sol)))
        total += len(marks)
    assert prev==stop and (name!='P' or middle in points)
    print(name,total,'leaves, maximum',worst,flush=True)
    return total



def main():
    total = sum(verify(s) for s in TABLE)
    assert total==2458
    sub = replay('Q',F(1,2),F(88,10000))
    for i,f,c in zip((1,2,3),(low,middle,high),(710,600,535)):
        sub += replay('Q'+str(i),F(1,2),F(c,10**5),HERE.parent/'joint'/'sections',
                      bonus=(2,f,False))
    for name,f,v,c in [('U1',low,1,660),('U3',high,1,483),
                       ('Q5',low,3,817),('Q6',middle,3,760)]:
        sub += replay(name,F(1,2),F(c,10**5),HERE/'auxiliary',bonus=(v,f,False))
    assert sub==1825
    # Entries in units of 1e-5. For the first four branches use the
    # lower-density P table below 0.30 and the last part of P above it.
    data = [
        ('P0',880,880,'Fb',low), ('P4',817,710,'Fb',middle),
        ('P2',760,600,'Fb',T), ('P1',710,660,'Fc',T),
        ('P',600,600,'Fd',T), ('P',535,483,'F',T)]
    sections = []
    for p,q,u,f,lim in data:
        caps = [max(TABLE[p][2],TABLE['P'][2]),q,u,TABLE['B'][2],TABLE[f][2]]
        row = tuple(F(x,10**5) for x in caps)
        sections.append((*row,F(3,2)*lim))
    # Geometric series from the seventh term computed from its first
    # coefficient and the unit difference.
    infinite = [sum(a/2**s for s,a in enumerate(row,1))+(F(5,2)+1)/192
                for row in sections]
    assert max(infinite)==RESULT and 22*RESULT<1
    small(6,equal_first=True)
    small(7,equal_first=True)
    assert F(5,128)==F(10,256)<RESULT
    for n in range(9,18):
        bounds = []
        for row in sections:
            cap = n-F(1,2)
            for s,v in enumerate(row,1):
                if n==9 and s in (2,3):
                    continue
                if s==6:
                    cap += F(3,2)*(v*2**(n-s)//F(3,2))
                else:
                    cap += F((2**(n+1-s)*v)//1,2)
            cap += sum((s-F(9,2))*(2**(n-s)//3) for s in range(7,n-1))
            bounds.append(cap)
        top = max(bounds)
        assert top<2**n*RESULT
        if n>9:
            # Drop all rounding through position six.
            assert max(infinite)*2**n+F(33-2*n,6)-sum(
                (s-F(9,2))*F(2**(n-s)%3,3) for s in range(7,n-1))<2**n*RESULT
        if n==9:
            assert top==F(45,2)
        if n==16:
            assert top==F(5907,2)
            for count in (2939,2924):
                value = count+(2-count%2)*F(29,2)
                assert value<=top<value+2
    print('PASS,',total+sub,'leaves, triangle test, six cases, density',RESULT,'< 1/22')


if __name__=='__main__':
    main()
