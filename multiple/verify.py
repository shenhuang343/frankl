"""Forward, integer verification with upward rounding. Python 3.10+."""
import json
import sys
from fractions import Fraction as Q
from functools import cache
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from layers import verify as earlier
from paired.verify import E, check_exit, interpolate, lines
from multiple.data import TABLE, S, AUX

check, ceildiv, mesh = earlier.check, earlier.ceildiv, earlier.mesh


@cache
def exits():
    data = json.loads((HERE/'exit.json').read_text())
    out = {}
    for n in (32, 64, 128, 256):
        C = [E*((n.bit_length()-1)*i-2*earlier.EDGES[i]) for i in range(n+1)]
        print('exit comparison', n, 0, check_exit(C,C,n),'tests')
        check(len(data[str(n)])==3)
        for m, P in enumerate(data[str(n)], 1):
            check(P[0]==0 and P[n]==-m*E*n)
            num = check_exit(P, C, n)
            print('exit comparison', n, m, num, 'tests')
            C = P
        out[n] = data[str(n)]
    return out


def arrows(K, A, B, g, T, Y, delta):
    check(g[K]==Y[K]==0 and all(b[K]==0 for b in B))
    theta = K*sum(a[K] for a in A)
    check(0<=theta<=S and K*T[K]==S-theta)
    for j in range(1,K+1):
        check(0<=Y[j]<=T[j] and j*T[j]<=S and j*g[j]<=delta*S)
        check(all(b[j]<=a[j] for a,b in zip(A,B)))
        check(j*(sum(a[j]+b[j] for a,b in zip(A,B))+g[j])<=theta)
        if j<K:
            check(0<=Y[j]-Y[j+1]<=T[j]-T[j+1])
            check(all(a[j]>=a[j+1] for a in A))
            check(j*(j+1)*sum(a[j]-a[j+1] for a in A)<=S)
    L = lcm(*range(1,K+1))
    inv = [0]+[L*S//j for j in range(1,K+1)]
    for k in range(1,K):
        # Subtract the layers crossed and only the reserved part crossed.
        r = [0]
        for j in range(1,k+1):
            used = sum(a[j]-a[k]+max(0,b[j]-a[k]) for a,b in zip(A,B))
            r.append(inv[j]-inv[k]-L*used)
        lines(r,k,2*L*T[k])
        if delta:
            for j in range(1,k+1):
                r[j] += 2*int(delta*S)*(L//k)-L*(g[j]+g[k])
            lines(r,k,2*L*T[k])
    return theta


@cache
def setup(name, bottom, top, depth, K, M, sharp, claim=None):
    a,goal,_,_,count,delta,floors = TABLE[name] if claim is None else claim
    low,high = Q(bottom),Q(top)
    check(0<=low<high<=Q(1,3) and 4<=depth<=7 and 2<=K<=512)
    check(type(K) is type(depth) is type(sharp) is type(M) is int)
    check(sharp in (0,1) and M in (2,3))
    unit,z,y,c = mesh(depth,high,low)
    n = 2**(depth+1)
    factor = n*E
    gap = [[v*factor for v in y]]
    for m in range(2,M+1):
        if m==2 and not sharp:
            gap.append([(w-2*max(0,v-unit//4))*factor for v,w in zip(z,y)])
        else:
            P = exits()[n][m-1]
            vals = [interpolate(P,Q(n*x,unit))*unit for x in z]
            check(all(v.denominator==1 for v in vals))
            gap.append([int(v)-2*x*factor for v,x in zip(vals,z)])
    unit *= factor
    z = [x*factor for x in z]
    # Floor changes enter before the uplift of a marked direction.
    last = max([count]+[v for v,_ in floors])
    coeff = []
    for i in range(last+1):
        b = max([low]+[t for v,t in floors if v<=i])
        coeff.append(mesh(depth,high,b)[-1])
    late = coeff.pop()
    check(0<=c<=late<=1)
    for i in range(count):
        coeff[i] = min(late,coeff[i]+delta)
    defects = [late-t for t in sorted(coeff)]
    check(all(v>=0 for v in defects))
    weight = (1-low)*sum(defects)
    den = lcm(a.denominator,weight.denominator,late.denominator,
              *(v.denominator for v in defects))
    edges = earlier.EDGES
    expenses = [int(a*den)*j+2*den*v for j,v in enumerate(edges)]
    rate = [2*int(late*den)*v for v in edges]
    boost = [-j*int(weight*den) for j in range(len(edges))]
    for bit,dv in enumerate(defects):
        u = 0
        for j in range(1,len(edges)):
            u += ((j-1)>>bit)&1
            loss = 2*int(dv*den)*u
            rate[j] -= loss
            boost[j] += loss
    return unit,z,gap,expenses,rate,boost,den


def block(name, entry, claim=None, restrict=None):
    bottom,high,depth,K,M,sharp,tree,items = entry
    a,goal,_,_,count,delta,_ = TABLE[name] if claim is None else claim
    unit,z,gap,fees,rates,boost,den = setup(name,bottom,high,depth,K,M,sharp,claim)
    infinite = ceildiv(int((a+11)*den)*S,2048*den)
    if restrict is None:
        left, right = [0]*K, [len(z)-1]*K
    else:
        unit,z,gap,left,right = restrict(unit,z,gap,K)
    stack = [(tree,left,right)]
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
        check(len(item)==2*M+3 and all(len(row)==K for row in item))
        check(all(type(w) is int and w>=0 for row in item for w in row))
        data = [[0]+row for row in item]
        A,B,g,T,Y = data[:M],data[M:2*M],*data[2*M:]
        theta = arrows(K,A,B,g,T,Y,delta)
        for row,values in zip(A,gap):
            check(row[K]==0 or min(values)>=0)
        prize = [0]
        for j in range(1,K):
            debit = count*g[j]+sum(2*r[j]+m*b[j] for m,(r,b) in enumerate(zip(A,B),1))
            cost = j*(T[j]*rates[j]+Y[j]*boost[j])
            prize.append(ceildiv(S*fees[j]-cost,den*j*j)-debit)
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
    check(maximum<goal,f'{name} on [{bottom},{high}] gave {maximum}')
    return maximum,len(seen)


def table(name):
    if name in AUX:
        a,cap,extra = AUX[name]
        return earlier.table(name,(a,0,'1/3',0,cap),HERE/'auxiliary',extra)
    header,entries = json.loads((HERE/'tables'/(name+'.json')).read_text())
    a,target,prev,end,*_ = TABLE[name]
    check(tuple(map(Q,header))==(a,target,S))
    count = 0
    worst = Q(0)
    for entry in entries:
        check(Q(entry[0])==prev)
        prev = Q(entry[1])
        val,num = block(name,entry)
        worst = max(worst,val)
        count += num
    check(prev==end)
    print(name,len(entries),'intervals,',count,'leaves, upper',
          f'{ceildiv(worst.numerator*10**10,worst.denominator)}/10000000000',flush=True)
    return count


def cases():
    """Run through consecutive intervals of shadows 5, 6 and 7.

    Each entry in a partition gives an end point, names of local bounds
    and optionally another partition of the next shadow.
    """
    third = Q(1,3)
    seven = [('.27','L Xl Z R T0 X60 X7'), (third,'M Xm U7 R7 T0 X60')]
    six = [('.27',seven),('.30','K Xl Z R7 T0 X6'),(third,'E Xl Z R7 T0')]
    medium = [('.30','K Xd Yd R7 T2 X6'),(third,'E Xd Yd R7 T2')]
    five = [('.27',six),('.30',medium),('.32','B Xb Yb R7 T3'),
            (third,'B Xa Ya Sa T')]

    def run(partition, bounds, j):
        left = Q(0)
        for t,bundle in partition:
            right = Q(t)
            check(left<right<=third)
            branch = dict(bounds)
            branch[j] = (left,right)
            if type(bundle) is str:
                for u,v in ((0,Q(3,10)),(Q(3,10),third)):
                    names = bundle.split()
                    if u:
                        names[0] = 'H'
                    branch[1] = (u,v)
                    yield names,dict(branch)
            else:
                yield from run(bundle,branch,j+1)
            left = right
        check(left==third)
    yield from run(five,{s:(0,third) for s in range(1,8)},5)


def add_bounds(names,bounds):
    params = [0,13,5,8,11,19,27,35]
    terms = []
    for s,name in enumerate(names,1):
        lo,hi = bounds[s]
        count = max(3-s,0)
        if name in AUX:
            a,cap,(v,t,gamma) = AUX[name]
            check(count<=1 and 6*gamma==count*Q(5,8))
            floors = [(v,t)]
        else:
            a,cap,l,h,marked,delta,floors = TABLE[name]
            check(l<=lo<=hi<=h)
            check(marked==count and delta==(Q(5,16) if count else 0))
        check(8*a==params[s])
        for v,t in floors:
            check(any(bounds[r][0]>=t for r in range(s+1,s+v+2)))
        terms.append(cap)
    m = len(terms)
    check(5<=m<=7)
    value = sum(t/2**s for s,t in enumerate(terms,1))+Q(8*m-21,24*2**m)

    def finite(n):
        score = 8*n-5
        for s in range(1,n-1):
            size = 2**(n-s)
            if s<=m:
                term = (8*size*terms[s-1])//1
                if s==3:
                    term = 0 if n==10 else 16*(term//16)
                if s==4 and n==10:
                    term = min(term,1)
            if s>=6:
                h = bounds[s][1] if s<=7 else Q(1,3)
                simple = (8*s-37)*((size*h)//1)
                term = min(term,simple) if s<=m else simple
            score += term
        return Q(score,8)
    return value,finite(10),finite(16)


def combine():
    values = []
    used = set()
    for names,bounds in cases():
        cap = add_bounds(names,bounds)
        used.update(names)
        values.append(cap)
        print(' '.join(names),'sum',cap[0],'ten',cap[1],'sixteen',cap[2])
    check(used==set(AUX)|set(TABLE) and len(values)==16)
    threshold,ten,sixteen = map(max,zip(*values))
    check(threshold==Q(417029,9600000)<Q(1,23))
    # Under complete ordering, from the supplemental small-dimension proof.
    for n,x in enumerate([1,6,19],7):
        check(x<2**n*threshold)
    check(ten==Q(167,4)<2**10*threshold)
    for n in range(11,17):
        r = sum((8*s-37)*pow(2,n-s,3) for s in range(8,n-1))
        check(133-8*n-r<0)
    check(133-8*17<0 and sixteen==Q(11291,4))
    for parity,limit in ((1,2807),(0,2794)):
        v = sixteen-(2-parity)*Q(115,8)
        check(2*((v-parity)//2)+parity==limit)
        print('sixteen, parity',parity,'at most',limit,'including empty')
    return threshold


def main():
    from layers.cases import test_dimension
    exits()
    if sys.argv[1:]:
        for name in sys.argv[1:]:
            table(name)
        return
    fresh = sum(table(name) for name in TABLE)
    old = sum(table(name) for name in AUX)
    for d in (6,7):
        test_dimension(d)
    result = combine()
    print('PASS,',fresh,'profiles,',old,'auxiliary leaves, threshold',result,'< 1/23')


if __name__=='__main__':
    main()
