"""Unrounded backwards replay of the flexible profiles.

This program has no dependency on the forward checker or on a solver.
The entrance grid and earlier tables use the separate layers/exact.py.
"""
from fractions import Fraction as F
from math import lcm
from functools import cache
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError('Run without -O.')
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from layers.exact import replay,small,grid,digits

S = 9*10**11
RESULT = F(257029,5400000)
PARAM = {
    'P': (F(3,2),0,F(247,10000),3*S//4),
    'V': (F(3,2),F(3,10),F(2389,100000),3*S//4),
    'B': (F(7,4),0,F(41,1000),0)
}


def validate(K,m,witness,allowance,ok):
    assert len(witness)==2*m+2 and all(len(v)==K for v in witness)
    assert all(type(i) is int and 0<=i<=S for v in witness for i in v)
    end = [row[-1] for row in witness[:m]]
    tail = K*sum(end)
    g,T = witness[-2:]
    assert K*T[-1]+tail==S and g[-1]==0
    d = [[a-b for a,b in zip(row,row[1:])] for row in witness[:m]]
    assert min(min(line) for line in d)>=0
    assert all(x==0 or safe for x,safe in zip(end,ok))
    for r,col in enumerate(zip(*d),1):
        assert r*(r+1)*sum(col)<=S
    assert sorted(T,reverse=True)==T
    # D[j][k] is the residual per generator in units of 1/(S*l).
    # Compute each crossed share by filling the last layers first.
    l = lcm(*range(1,K+1))
    D = [[0]*K for _ in range(K)]
    rewards = []
    for j in range(K):
        assert (j+1)*T[j]<=S and 2*(j+1)*g[j]<=allowance
        total = g[j]
        for r in range(m):
            amount = witness[m+r][j]
            available = sum(d[r][j:])+end[r]
            assert amount<=available==witness[r][j]
            total += amount+available
        assert total*(j+1)<=tail
        if j==K-1:
            assert all(row[j]==0 for row in witness[m:2*m])
            break
        rewards.append(total+sum(witness[q][j]+q*witness[q+m][j] for q in range(m)))
        reserved = [0]*(K-1)
        for r in range(m):
            need = max(0,witness[m+r][j]-end[r])
            for q in range(K-2,j-1,-1):
                take = min(need,d[r][q])
                reserved[q] += d[r][q]+take
                need -= take
            assert need==0
        val = 0
        for q in range(j,K-1):
            val += S*(l//((q+1)*(q+2)))-l*reserved[q]
            D[j][q+1] = val
    # For each direct size t use the maximum *requirement* from
    # j<=min(t,k-t). This reverses the minimization over t.
    for k in range(1,K):
        for credit in (False,True) if allowance else (False,):
            largest = [0]
            for j in range(1,k+1):
                drop = D[j-1][k-1]
                if credit:
                    drop += (l//k)*allowance-l*(g[j-1]+g[k-1])
                assert drop>=0
                level = 1
                while (2**level+1)*j<=k:
                    assert 2*level*T[k-1]*l<=drop
                    level += 1
                if j<=k//2:
                    if 2**level*j>k:
                        level -= 1
                    assert 2**level*j<=k<2**(level+1)*j
                    largest.append(max(largest[-1],2*level*T[k-1]*l-drop))
            for t in range(1,k):
                drop = D[t-1][k-1]
                if credit:
                    drop += allowance*(l//k)-(g[t-1]+g[k-1])*l
                assert drop*t>=largest[min(t,k-t)]*(k-t)
    return d,rewards,T,tail


@cache
def setup(a,low,top,floor,depth,K,m):
    assert 1<=m<=depth and 2<=K<=1024
    c,unit,(z,y,_) = grid(depth,low,top)
    c2 = grid(depth,max(low,floor),F(1,3))[0]
    assert c<=c2<=1
    assert unit%2**m==0
    # Minimize G_i(z)+(m-i)z over i<=m.
    profile = [list(y)]
    full = [0]*len(z)
    for r in range(1,m+1):
        full = [v+max(0,2*x-unit//2**(r-1)) for v,x in zip(full,z)]
        profile.append([max(w-g,old-x) for w,g,old,x in zip(y,full,profile[-1],z)])
    profile = profile[1:]
    safe = [min(row)>=0 for row in profile]
    l = lcm(c.denominator,c2.denominator,a.denominator)
    base = []
    rates = []
    for j in range(1,4097):
        n = digits(j)
        # Lowest three coordinates. When the two rates agree this
        # term cancels for every j.
        b = 12*(j//8)+digits(j%8)
        base.append(S*(int(a*l)*j+2*l*n))
        rates.append(2*(int(l*c)*b+int(l*c2)*(n-b)))
    return unit,z,profile,safe,l,base,rates


def leaf(spec,bottom,top,depth,K,m,vectors,lo,hi):
    a,floor,cap,allowance = spec
    unit,z,profile,safe,l,base,rate = setup(a,bottom,top,floor,depth,K,m)
    d,debit,T,tail = validate(K,m,vectors,allowance,safe)
    # Maximize the tail without coefficient rounding. Beyond 4096
    # use (a+log_2 j)/j. The slope of this function is negative there.
    best = (a+12)*S*l/4096
    p,q = best.numerator,best.denominator
    for j in range(K,4097):
        b = base[j-1]-(S-tail)*rate[j-1]-2*l*j*tail
        if q*b>p*j*j:
            p,q = b,j*j
    rewards = [F(base[j-1]-j*T[j-1]*rate[j-1],l*j*j)-debit[j-1] for j in range(1,K)]
    rewards.append(F(p,q*l))
    den = lcm(*(v.denominator for v in rewards))
    vals = [int(v*den) for v in rewards]
    suf = [0]*len(z)
    for j in range(K-2,-1,-1):
        opt = None
        prev = [None]*len(z)
        gap = vals[j]-vals[j+1]
        for k in range(hi[j],-1,-1):
            if k>=lo[j] and suf[k] is not None:
                score = gap*z[k]+suf[k]-den*sum(d[r][j]*profile[r][k] for r in range(m))
                if opt is None or score>opt:
                    opt = score
            prev[k] = opt
        suf = prev
    if suf[0] is None:
        return None
    result = F(vals[-1]*z[-1]+suf[0],den*unit*S)
    assert result<cap, (bottom,top,result)
    return result


def verify(name):
    spec = PARAM[name]
    head,parts = json.loads((HERE/'tables'/(name+'.json')).read_text())
    assert tuple(map(F,head))==(spec[0],spec[2],S)
    total = 0
    prev = 0
    worst = F(0)
    for b,t,d,K,m,tree,sol in parts:
        b,t = F(b),F(t)
        assert prev==b<t<=F(1,3)
        prev = t
        size = len(grid(d,b,t)[2][0])
        queue = [(tree,[0]*(K-1),[size-1]*(K-1))]
        marks = []
        while queue:
            node,ll,rr = queue.pop()
            if len(node)==2:
                assert node[0]==0
                ix = node[1]
                marks.append(ix)
                val = leaf(spec,b,t,d,K,m,sol[ix],ll,rr)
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
    assert prev==F(1,3)
    print(name,total,'leaves, maximum',worst)
    return total


def main():
    ncases = sum(verify(k) for k in ('B','P','V'))
    assert ncases==1468
    rhs = []
    levels = [F(0),F(27,100),F(3,10),F(8,25),F(1,3)]
    for i in range(4):
        low,high = levels[i:i+2]
        q = F([880,710,600,535][i],100000)
        u = F([1150,980,840,735][i],100000)
        f = F([20251,22110,24880,26042][i],100000)
        for key,a,c,v in [('Q',F(1,2),q,2),('U',F(3,4),u,1)]:
            if i:
                ncases += replay(key+str(i),a,c,HERE.parent/'joint'/'sections',
                                 F(0),F(1,3),(v,low,False))
            else:
                ncases += replay(key,a,c)
        if i<3:
            ncases += replay('F'+str(i),F(11,4),F([204,232,250][i],1000),
                             HERE.parent/'joint'/'sections',low,high,needed=f)
        else:
            ncases += replay('F',F(11,4),F(261,1000),needed=f)
        first = PARAM['V' if i>=2 else 'P']
        assert low>=first[1]
        rhs.append((first[2],q,u,PARAM['B'][2],f))
    lim = max(sum(c/2**s for s,c in enumerate(row,1))+F(11,384) for row in rhs)
    assert lim==F(9,8)*RESULT and 21*RESULT<1
    small(6,strict_first=True)
    small(7)
    assert F(7,6)*RESULT*128>F(20,3)
    assert F(7,6)*RESULT*256>14
    for n in range(9,18):
        bounds = []
        for line in rhs:
            score = n-F(1,4)
            score += sum(c*2**(n-s) for s,c in enumerate(line,1) if s!=2 or n!=9)
            score += sum((s-F(17,4))*(2**(n-s)//3) for s in range(6,n-1))
            bounds.append(score)
        assert max(bounds)<lim*2**n
        if n==16:
            for nrows in (3083,3070):
                each = 2-nrows%2
                score = F(9,8)*nrows+each*F(117,8)
                assert score<=max(bounds)<score+F(9,4)
    print('PASS,',ncases,'leaves, four cases, all finite sums, density and parity')


if __name__=='__main__':
    main()
