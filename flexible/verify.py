"""Layer allocations, both arrow tests, grid maxima and the four sums.

Python 3.10+. For reward coefficients, round up before changing variables
from class sizes to nested level sets. All other arithmetic is exact.
"""
import json
import sys
from fractions import Fraction as Q
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from layers import verify as old
from layers.cases import test_dimension

check,ceildiv,mesh = old.check,old.ceildiv,old.mesh
S = 900_000_000_000
RHO = Q(257029,5400000)
TABLE = {
    # a, lower bound on the fifth shadow, cap, allowance per destination
    'P': ('3/2',0,'.02470','3/4'),
    'V': ('3/2','.30','.02389','3/4'),
    'B': ('7/4',0,'.041',0),
}


def arrows(K,M,A,B,g,T,delta):
    """Use k*j*S as the unit in each fixed pair. Index arrays from one."""
    check(g[K]==0 and all(b[K]==0 for b in B))
    theta = K*sum(a[K] for a in A)
    check(0<=theta<=S and K*T[K]==S-theta)
    for j in range(1,K+1):
        check(j*T[j]<=S and 2*j*g[j]<=delta)
        check(all(b[j]<=a[j] for a,b in zip(A,B)))
        check(j*(sum(a[j]+b[j] for a,b in zip(A,B))+g[j])<=theta)
        if j<K:
            check(T[j]>=T[j+1] and all(a[j]>=a[j+1] for a in A))
            check(j*(j+1)*sum(a[j]-a[j+1] for a in A)<=S)
    for k in range(1,K):
        base = [0]*(k+1)
        for j in range(1,k+1):
            used = sum(a[j]-a[k]+max(0,b[j]-a[k]) for a,b in zip(A,B))
            base[j] = (k-j)*S-j*k*used
        for marked in range(1+int(bool(delta))):
            r = base
            if marked:
                r = [0]+[base[j]+j*(delta-k*(g[j]+g[k])) for j in range(1,k+1)]
            # Include direct arrows with source size equal to the destination.
            check(min(r)>=0)
            # No direct arrow. Then (2**h+1)*j <= k.
            for j in range(1,k//3+1):
                h = (k//j-1).bit_length()-1
                check(r[j]>=2*h*j*k*T[k])
            # Direct arrow of size t. For each j take the smallest
            # r[t]/(k-t) with j<=t<=k-j, updating at the two ends.
            p,q = 0,0
            for j in range(k//2,0,-1):
                for t in (j,k-j):
                    if q==0 or r[t]*q < p*(k-t):
                        p,q = r[t],k-t
                h = (k//j).bit_length()-1
                check(r[j]*q+j*p>=2*h*j*k*T[k]*q)
    return theta


def block(name,entry):
    bottom,high,depth,K,M,tree,items = entry
    a,floor,goal,allowance = map(Q,TABLE[name])
    low,high = Q(bottom),Q(high)
    check(0<=low<high<=Q(1,3) and 3<=depth<=11 and 2<=K<=2048)
    check(1<=M<=depth and type(M) is type(K) is type(depth) is int)
    unit,z,y,c = mesh(depth,high,low)
    late = mesh(depth,high,max(floor,low))[-1]
    check(0<=c<=late<=1 and unit%(1<<M)==0)
    # At each order add min(z, 2(z-2^{-m})_+) to the loss.
    gap = []
    for m in range(1,M+1):
        y = [w-min(x,2*max(0,x-unit//2**m)) for w,x in zip(y,z)]
        gap.append(y)
    # a + R_j and the directional correction, with common denominator den*j.
    den = lcm(a.denominator,c.denominator,late.denominator)
    bits = old.first_bits(3)
    rates = [2*(int(c*den)*u+int(late*den)*(v-u)) for u,v in zip(bits,old.EDGES)]
    fees = [int(a*den)*j+2*den*v for j,v in enumerate(old.EDGES)]
    delta = int(allowance*S)
    check(delta==allowance*S)
    # The infinite tail uses a + log2 j as numerator.
    infinite = ceildiv(int((a+11)*den)*S,2048*den)
    stack = [(tree,[0]*K,[len(z)-1]*K)]
    seen = set()
    maximum = None
    while stack:
        node,lo,hi = stack.pop()
        if node[0]:
            j,p,left,right = node
            check(type(j) is type(p) is int and 1<=j<K and 0<=p<len(z))
            stack.append((left,lo,[min(v,p) if i<=j else v for i,v in enumerate(hi)]))
            stack.append((right,[max(v,p) if i>=j else v for i,v in enumerate(lo)],hi))
            continue
        check(len(node)==2 and node[0]==0)
        ix = node[1]
        check(type(ix) is int and 0<=ix<len(items) and ix not in seen)
        seen.add(ix)
        item = items[ix]
        check(len(item)==2*M+2 and all(len(row)==K for row in item))
        check(all(type(w) is int and w>=0 for row in item for w in row))
        data = [[0]+row for row in item]
        A,B,g,T = data[:M],data[M:2*M],data[-2],data[-1]
        theta = arrows(K,M,A,B,g,T,delta)
        for row,values in zip(A,gap):
            check(row[K]==0 or min(values)>=0)
        prize = [0]
        for j in range(1,K):
            debit = g[j]+sum(2*r[j]+m*b[j] for m,(r,b) in enumerate(zip(A,B),1))
            prize.append(ceildiv(S*fees[j]-j*T[j]*rates[j],den*j*j)-debit)
        value = infinite
        for j in range(K,2049):
            top = S*fees[j]-(S-theta)*rates[j]-2*theta*den*j
            value = max(value,ceildiv(top,den*j*j))
        prize.append(value)
        best = [0]*len(z)
        for j in range(1,K):
            d = [row[j]-row[j+1] for row in A]
            change = prize[j]-prize[j+1]
            cur = None
            for k,v in enumerate(z):
                if lo[j]<=k<=hi[j] and best[k] is not None:
                    val = best[k]+change*v-sum(t*row[k] for t,row in zip(d,gap))
                    if cur is None or val>cur:
                        cur = val
                best[k] = cur
        if best[-1] is not None:
            val = Q(best[-1]+value*z[-1],S*unit)
            if maximum is None or val>maximum:
                maximum = val
    check(len(seen)==len(items) and maximum is not None)
    check(maximum<goal,f'{name} on [{low},{high}] gave {float(maximum)}')
    return maximum,len(seen)


def table(name):
    header,entries = json.loads((HERE/'tables'/(name+'.json')).read_text())
    check(tuple(map(Q,header))==(Q(TABLE[name][0]),Q(TABLE[name][2]),S))
    prev = count = 0
    worst = Q(0)
    for entry in entries:
        check(Q(entry[0])==prev)
        prev = Q(entry[1])
        val,num = block(name,entry)
        worst = max(worst,val)
        count += num
    check(prev==Q(1,3))
    print(name,len(entries),'intervals,',count,'leaves, upper',
          f'{ceildiv(worst.numerator*10**10,worst.denominator)}/10000000000')
    return count


def main():
    new = sum(table(name) for name in TABLE)
    levels = list(map(Q,(0,'.27','.30','.32','1/3')))
    sums = []
    count = 0
    for i in range(4):
        lo,hi = levels[i:i+2]
        q = ['.0088','.0071','.006','.00535'][i]
        u = ['.0115','.0098','.0084','.00735'][i]
        f = ['.20251','.2211','.2488','.26042'][i]
        for letter,a,cap,free in [('Q','1/2',q,2),('U','3/4',u,1)]:
            spec = (a,0,'1/3',0,cap)
            if i:
                count += old.table(letter+str(i),spec,HERE.parent/'joint'/'sections',(free,lo,False))
            else:
                count += old.table(letter,spec)
        oldcap = ['.204','.232','.250','.261'][i]
        if i==3:
            count += old.table('F',old.SPECS['F'],needed=Q(f))
        else:
            count += old.table('F'+str(i),('11/4',lo,hi,0,oldcap),
                               HERE.parent/'joint'/'sections',needed=Q(f))
        key = 'V' if lo>=Q(TABLE['V'][1]) else 'P'
        caps = map(Q,[TABLE[key][2],q,u,TABLE['B'][2],f])
        sums.append(sum(c/2**s for s,c in enumerate(caps,1))+Q(11,384))
        print('case',lo,hi,'cost',sums[-1])
        check(Q(q)*128>Q(1,3))
    check(max(sums)*Q(8,9)==RHO<Q(1,21))
    test_dimension(6,strict_first=True)
    test_dimension(7)
    check(8-Q(4,3)<RHO*Q(7,6)*128 and 14<RHO*Q(7,6)*256)
    for n in range(9,17):
        r = sum((4*s-17)*pow(2,n-s,3) for s in range(6,n-1))
        check((n==9 and r==25) or (n>9 and 4*n+r>65))
    check(r==299)
    for parity,bound in ((1,3083),(0,3070)):
        val = (max(sums)*2**16-Q(298,12)-(2-parity)*Q(117,8))*Q(8,9)
        check(2*((val-parity)//2)+parity==bound)
        print('16 points, parity',parity,'at most',bound,'rows including the empty set')
    print('PASS,',new,'new leaves,',count,'reused leaves, threshold',RHO,'< 1/21')


if __name__=='__main__':
    main()
