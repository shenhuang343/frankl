"""Rational backward verification, independent dynamic and local checks.

Reads the same statements as verify.py but computes their bounds via
triangular interpolation, reconstruction of reserves and suffix maxima.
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
from paired.exact import triangle, group
from multiple.data import TABLE, S, AUX

T = F(1,3)


@cache
def profile(n):
    q = 2**10
    d = n.bit_length()-1
    assert n==2**d
    prev = [0]
    for i in range(n):
        prev.append(prev[-1]+q*(d-2*i.bit_count()))
    rows = json.loads((HERE/'exit.json').read_text())[str(n)]
    assert len(rows)==3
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
    return tuple(tuple(F(t,n*q) for t in row) for row in rows)


def validate(K,data,count,delta,safe,compare=group):
    M = len(safe)
    assert len(data)==2*M+3 and all(len(row)==K for row in data)
    assert all(type(x) is int and 0<=x<=S for row in data for x in row)
    end = [row[-1] for row in data[:M]]
    total = K*sum(end)
    A,B = data[:M],data[M:2*M]
    g,transfer,y = data[2*M:]
    assert total+K*transfer[-1]==S and g[-1]==y[-1]==0
    assert all(x==0 or ok for x,ok in zip(end,safe))
    for row in (y,[t-v for t,v in zip(transfer,y)]):
        assert row[-1]>=0 and row==sorted(row,reverse=True)
    diff = [[x-y for x,y in zip(row,row[1:])] for row in A]
    assert all(min(row)>=0 for row in diff)
    assert all(i*(i+1)*sum(values)<=S for i,values in enumerate(zip(*diff),1))
    units = lcm(*range(1,K+1))
    # Distribute the reserved amounts starting at the deepest levels.
    drops = [[0]*K for _ in range(K)]
    credit = []
    for j in range(K):
        assert (j+1)*transfer[j]<=S and (j+1)*g[j]<=delta*S
        budget = g[j]
        taken = [0]*(K-1)
        for q in range(M):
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
        credit.append(budget+(count-1)*g[j]+sum(A[m][j]+m*B[m][j] for m in range(M)))
        for p in range(j,K-1):
            drops[p+1][j+1] = drops[p][j+1]+S*(units//((p+1)*(p+2)))-units*taken[p]
    assert all(row[-1]==0 for row in B)
    for k in range(1,K):
        v = 2*units*transfer[k-1]
        compare(k,drops[k-1],v)
        if count:
            replace = (units//k)*int(2*S*delta)-units*g[k-1]
            alt = [0]+[drops[k-1][j]+replace-units*g[j-1] for j in range(1,k+1)]
            compare(k,alt,v)
    return diff,credit,transfer,y,total



@cache
def setup(name,b,t,depth,M,sharp,claim=None):
    a,_,_,_,count,delta,floors = TABLE[name] if claim is None else claim
    c,unit,(z,y,g) = grid(depth,b,t)
    size = 2**(depth+1)
    data = profile(size)
    lines = [[F(v,unit) for v in y]]
    for m in range(2,M+1):
        if not sharp and m==2:
            lines.append([F(v-w,unit) for v,w in zip(y,g)])
        else:
            row = data[m-1]
            vals = []
            for x in z:
                j,r = divmod(x*size,unit)
                vals.append(row[j]+F(r,unit)*(row[j+1]-row[j])-F(2*x,unit))
            lines.append(vals)
    factor = lcm(*(v.denominator for row in lines for v in row))
    z = [x*factor for x in z]
    unit *= factor
    lines = [[int(v*unit) for v in row] for row in lines]
    safe = [min(row)>=0 for row in lines]
    # Count the omissions on prefixes of the cheapest directions, using
    # blocks of length 2^m and summation by parts over the rates.
    coeff = [c]*(1+max([count]+[v for v,_ in floors]))
    for v,h in floors:
        if h<=b:
            continue
        assert h<T
        rate = grid(depth,h,T)[0]
        coeff[v:] = [max(w,rate) for w in coeff[v:]]
    end = coeff[-1]
    for i in range(count):
        coeff[i] = min(end,coeff[i]+delta)
    coeff.sort()
    savings = (1-b)*sum(end-t for t in coeff)
    den = lcm(a.denominator,savings.denominator,*(t.denominator for t in coeff))
    late,cap = int(end*den),int(savings*den)
    changes = [(i,int(den*(v-u))) for i,(u,v) in enumerate(zip(coeff,coeff[1:]),1) if u<v]
    def ones(j,m):
        q,r = divmod(j,1<<m)
        return q*((m<<m)//2)+digits(r)
    base,rates,more = [0],[0],[0]
    for j in range(1,4097):
        n = digits(j)
        penalty = sum(w*ones(j,m) for m,w in changes)
        base.append(S*(int(a*den)*j+2*den*n))
        rates.append(2*(late*n-penalty))
        more.append(2*penalty-j*cap)
    return a,unit,z,lines,safe,den,base,rates,more


def leaf(name,b,t,depth,K,M,sharp,vectors,lo,hi,claim=None,state=None,compare=group):
    if claim is None:
        claim = TABLE[name]
    if state is None:
        state = setup(name,b,t,depth,M,sharp,claim)
    a,unit,z,lines,safe,l,base,rate,more = state
    d,debit,transfer,y,tail = validate(K,vectors,*claim[4:6],safe,compare)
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
                term = price*z[k]+suffix[k]-den*sum(d[m][j]*lines[m][k] for m in range(M))
                if opt is None or term>opt:
                    opt = term
            prev[k] = opt
        suffix = prev
    if suffix[0] is None:
        return None
    result = F(vals[-1]*z[-1]+suffix[0],den*unit*S)
    assert result<claim[1],(name,b,t,result)
    return result


def verify(name):
    if name in AUX:
        a,cap,extra = AUX[name]
        return replay(name,a,cap,HERE/'auxiliary',bonus=extra)
    a,goal,prev,stop,*_ = TABLE[name]
    head,parts = json.loads((HERE/'tables'/(name+'.json')).read_text())
    assert tuple(map(F,head))==(a,goal,S)
    total = 0
    worst = F(0)
    for b,t,d,K,M,sharp,tree,sol in parts:
        b,t = F(b),F(t)
        assert prev==b<t<=T and type(d) is type(K) is int and 2<=K<=256
        assert type(sharp) is type(M) is int and sharp in (0,1) and M in (2,3)
        assert 4<=d<=7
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
                val = leaf(name,b,t,d,K,M,sharp,sol[ix],ll,rr)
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
    assert prev==stop
    print(name,total,'leaves, maximum',worst,flush=True)
    return total


def totals():
    """Independently refine the four shadow ranges into 48 boxes.

    Each box uses the smallest bound among *all* statements with the
    required score that are valid throughout the box. No forward case
    partition or list of chosen statements is used.
    """
    from itertools import product
    def spans(*integers):
        vals = [F(0)]+[F(t,1000) for t in integers]+[T]
        return list(zip(vals,vals[1:]))

    def score(j,box):
        a = F([0,13,5,8,11,19,27,35][j],8)
        marks = max(0,3-j)
        lo,hi = box[j]
        result = []
        for name,(p,cap,l,h,m,d,con) in TABLE.items():
            if a!=p or m!=marks or (marks and d!=F(5,16)) or lo<l or h<hi:
                continue
            if all(z<=max(v[0] for v in box[j+1:j+i+2]) for i,z in con):
                result.append(cap)
        for p,cap,(i,z,g) in AUX.values():
            if a==p and g==marks*F(5,48) and marks<=1 and z<=max(v[0] for v in box[j+1:j+i+2]):
                result.append(cap)
        if j>=6:
            result.append((a-2)*hi)
        assert result
        return min(result)

    ranges = [spans(300),spans(270,300,320),spans(270,300),spans(270)]
    results = []
    for u,v,w,x in product(*ranges):
        box = [(0,T),u,(0,T),(0,T),(0,T),v,w,x]
        row = [F(0)]+[score(j,box) for j in range(1,8)]
        # Infinite tail from 8 onwards is (8+1-37/8)/(3*128).
        estimate = F(35,3072)+sum(q/2**j for j,q in enumerate(row))
        def size(n):
            value = F(8*n-5,8)
            for j in range(n-2,0,-1):
                width = 1<<(n-j)
                options = []
                if j<=7:
                    unit = F(2) if j==3 else F(1,8)
                    options.append(unit*((width*row[j])//unit))
                if j>=6:
                    shadow = box[j][1] if j<=7 else T
                    options.append((width*shadow//1)*(j-F(37,8)))
                if n==10 and j==3:
                    options.append(F(0))
                if n==10 and j==4:
                    options.append(F(1,8))
                value += min(options)
            return value
        results.append((estimate,size(10),size(16)))
    assert len(results)==48
    answer,ten,sixteen = map(max,zip(*results))
    assert answer==F(417029,9600000) and 23*answer<1
    assert ten==F(167,4) and sixteen==F(11291,4)
    assert all(k/2**n<answer for n,k in enumerate(map(F,[1,6,19,ten]),7))
    # For n >= 17 even replacing all the floors by their arguments
    # incurs no positive correction. Check the six intervening sizes.
    for n in range(11,17):
        excess = n-F(5,8)
        for j in range(8,n-1):
            excess -= (j-F(37,8))*(F(2**(n-j),3)%1)
        excess -= F(4,3)*(n-F(37,8))
        assert excess<0
    assert F(4,3)*(17-F(37,8))>17-F(5,8)
    for k in (2807,2794):
        loss = (2-k%2)*(13+2*F(11,16))
        assert k+loss<=sixteen<k+2+loss
    print(len(results),'boxes, threshold',answer,'ten',ten,'sixteen',sixteen)
    print('sixteen, odd at most 2807 and even at most 2794, including empty')
    return answer


def main():
    if sys.argv[1:]:
        for name in sys.argv[1:]:
            verify(name)
        return
    n = sum(verify(name) for name in list(AUX)+list(TABLE))
    for d in (6,7):
        small(d)
    answer = totals()
    print('PASS,',n,'leaves, threshold',answer,'< 1/23')


if __name__=='__main__':
    main()
