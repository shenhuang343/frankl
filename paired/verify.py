"""Forward verification of the paired estimate. Python 3.10+, offline.

All finite comparisons use integers or fractions. This program checks
the entire local test, including rows with no direct source. No solver
or floating-point operations are used.
"""
import json
import sys
from fractions import Fraction as Q
from functools import cache
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from layers import verify as earlier
from layers.cases import test_dimension

check, ceildiv, mesh = earlier.check, earlier.ceildiv, earlier.mesh
S = 900_000_000_000
RHO = Q(54539, 1200000)
# a, floor, index where that floor starts, cap, interval of the current shadow
TABLE = {
    'P':  ('3/2', '.30', 5, '.01968', 0, '1/3'),
    'P0': ('3/2', 0,     6, '.02359', 0, '.30'),
    'P1': ('3/2', '.27', 5, '.02068', 0, '.30'),
    'P2': ('3/2', '.30', 6, '.02170', 0, '.30'),
    'P4': ('3/2', '.27', 6, '.02289', 0, '.30'),
    'B':  ('3/2', 0,     0, '.02740', 0, '1/3'),
    'Fb': ('5/2', 0,     0, '.13070', 0, '.27'),
    'Fc': ('5/2', 0,     0, '.15040', '.27', '.30'),
    'Fd': ('5/2', 0,     0, '.17518', '.30', '.32'),
    'F':  ('5/2', 0,     0, '.18751', '.32', '1/3'),
}
E = 1024


def interpolate(line, x):
    k = int(x)
    if k == len(line)-1:
        return line[k]
    return line[k]+(x-k)*(line[k+1]-line[k])


def check_exit(P, C, n):
    """Check each vertex where the active affine expression can change.
    Coordinates a,b are measured in units of 1/n, values in 1/(n*E).
    """
    check(len(P)==n+1 and all(type(v) is int for v in P))
    count = 0

    def check_at(a, b):
        nonlocal count
        if 0<=b<=a<=n:
            check(2*interpolate(P, (a+b)/2) <=
                  interpolate(P, b)+(a-b)*E+max(interpolate(P, a), interpolate(C, a)-b*E))
            count += 1

    for i in range(n+1):
        for j in range(i+1):
            check_at(Q(i), Q(j))
        # b = C(a)-P(a), in the current scale.
        y = Q(C[i]-P[i], E)
        check_at(Q(i), y)
        if i==n:
            continue
        slope = Q(C[i+1]-P[i+1], E)-y
        # Intercepts with horizontal grid lines and with integral a+b.
        # Including odd a+b costs little and is harmless.
        for t in (0, 1):
            u = y+t*i
            v = u+slope+t
            if u==v:
                continue
            for j in range(int(min(u,v)), int(max(u,v))+1):
                a = i+(j-u)/(v-u)
                if i<=a<=i+1:
                    check_at(a, j-t*a)
    return count


@cache
def exits():
    data = json.loads((HERE/'exit.json').read_text())
    out = {}
    for n in (64, 128):
        C = [E*((n.bit_length()-1)*i-2*earlier.EDGES[i]) for i in range(n+1)]
        print('exit comparison', n, 0, check_exit(C,C,n),'tests')
        check(len(data[str(n)])==2)
        for m, P in enumerate(data[str(n)], 1):
            check(P[0]==0 and P[n]==-m*E*n)
            num = check_exit(P, C, n)
            print('exit comparison', n, m, num, 'tests')
            C = P
        check(C[5*n//16]*16==9*n*E)
        out[n] = C
    return out


def lines(r, k, tr):
    """r[j]=R(j) in a common integer unit. tr=2T in that unit."""
    check(r[k]>=0)
    prefix = [0]
    for j in range(1, k//2+1):
        v = r[j]-tr
        prefix.append(min(v, prefix[-1]) if j>1 else v)
    for direct in (True, False):
        # First try an even stronger condition that does not need the
        # additional one-step groups. A negative minimum triggers the
        # complete test below, with the forced amount retained.
        high = [0]
        for j in range(1, k//(4 if direct else 5)+1):
            h = (k//j-int(not direct)).bit_length()-1
            high.append(min(high[-1], r[j]-tr*h))
        for t in range(1, k if direct else (k-1)//2+1):
            m = 0 if direct else t
            size = k-t-m
            D = t*r[t] if direct else 0
            upper = min(t, size)
            A = prefix[upper]
            check(D+size*A>=0)
            if D>=0 and D+size*high[min(upper, len(high)-1)]>=0:
                continue
            for j in range(1, min(upper,(k-m)//4)+1):
                for h in range(2, ((k-m)//j).bit_length()):
                    part = max(0, h+1-t//j)*j
                    if part+j>size:
                        break
                    check(D+part*A+(size-part)*(r[j]-h*tr)>=0,
                          f'failed local test {k=} {direct=} {j=} {t=} {h=}')


def arrows(K, A, B, g, T, Y, marked):
    check(g[K]==Y[K]==0 and all(b[K]==0 for b in B))
    theta = K*sum(a[K] for a in A)
    check(0<=theta<=S and K*T[K]==S-theta)
    for j in range(1,K+1):
        check(0<=Y[j]<=T[j] and j*T[j]<=S and 2*j*g[j]<=marked*S)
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
        if marked:
            for j in range(1,k+1):
                r[j] += inv[k]-L*(g[j]+g[k])
            lines(r,k,2*L*T[k])
    return theta


@cache
def setup(name, bottom, top, depth, K, sharp):
    a,floor,start,goal,_,_ = map(Q,TABLE[name])
    low,high = Q(bottom),Q(top)
    check(0<=low<high<=Q(1,3) and 3<=depth<=10 and 2<=K<=256)
    check(type(K) is type(depth) is type(sharp) is int and sharp in (0,1))
    unit,z,y,c = mesh(depth,high,low)
    late = mesh(depth,high,max(floor,low))[-1]
    check(0<=c<=late<=1)
    # Both exit bounds are expressed on the same grid.
    if sharp:
        n = 2**(depth+1)
        P = exits()[n]
        factor = n*E
        gap = [[v*factor for v in y],
               [int(interpolate(P,Q(n*x,unit))*unit)-2*x*factor for x in z]]
        unit *= factor
        z = [x*factor for x in z]
    else:
        gap = [y,[w-2*max(0,v-unit//4) for v,w in zip(z,y)]]
    # The marked coordinate is 2. Its rate rises by up to one half.
    # Sort the remaining cheap directions before using the bit counts.
    coeff = []
    if start:
        coeff = [c]*(int(start)-3)+[min(late,c+Q(1,2))]
    delta = [late-t for t in coeff]
    weight = (1-low)*sum(delta)
    den = lcm(a.denominator,weight.denominator,late.denominator,
              *(v.denominator for v in delta))
    edges = earlier.EDGES
    expenses = [int(a*den)*j+2*den*v for j,v in enumerate(edges)]
    rate = [2*int(late*den)*v for v in edges]
    boost = [-j*int(weight*den) for j in range(len(edges))]
    for bit,dv in enumerate(delta):
        u = 0
        for j in range(1,len(edges)):
            u += ((j-1)>>bit)&1
            loss = 2*int(dv*den)*u
            rate[j] -= loss
            boost[j] += loss
    return unit,z,gap,expenses,rate,boost,den


def block(name, entry):
    bottom,high,depth,K,sharp,tree,items = entry
    a,_,start,goal,_,_ = map(Q,TABLE[name])
    unit,z,gap,fees,rates,boost,den = setup(name,bottom,high,depth,K,sharp)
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
        check(len(item)==7 and all(len(row)==K for row in item))
        check(all(type(w) is int and w>=0 for row in item for w in row))
        data = [[0]+row for row in item]
        A,B,g,T,Y = data[:2],data[2:4],*data[4:]
        theta = arrows(K,A,B,g,T,Y,bool(start))
        for row,values in zip(A,gap):
            check(row[K]==0 or min(values)>=0)
        prize = [0]
        for j in range(1,K):
            debit = g[j]+sum(2*r[j]+m*b[j] for m,(r,b) in enumerate(zip(A,B),1))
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
    header,entries = json.loads((HERE/'tables'/(name+'.json')).read_text())
    a,_,_,target,prev,end = map(Q,TABLE[name])
    check(tuple(map(Q,header))==(a,target,S))
    count = 0
    worst = Q(0)
    cuts = [prev]
    for entry in entries:
        check(Q(entry[0])==prev)
        prev = Q(entry[1])
        cuts.append(prev)
        val,num = block(name,entry)
        worst = max(worst,val)
        count += num
    check(prev==end and (name!='P' or Q(3,10) in cuts))
    print(name,len(entries),'intervals,',count,'leaves, upper',
          f'{ceildiv(worst.numerator*10**10,worst.denominator)}/10000000000',flush=True)
    return count



def auxiliary():
    n = earlier.table('Q',earlier.SPECS['Q'])
    for name,free,floor,cap in [
            ('Q1',2,'.27','.0071'),('Q2',2,'.30','.006'),('Q3',2,'.32','.00535'),
            ('Q5',3,'.27','.00817'),('Q6',3,'.30','.0076'),
            ('U1',1,'.27','.0066'),('U3',1,'.32','.00483')]:
        root = HERE.parent/'joint'/'sections' if name in ('Q1','Q2','Q3') else HERE/'auxiliary'
        n += earlier.table(name,('1/2',0,'1/3',0,cap),root,(free,Q(floor),False))
    return n


def main():
    exits()
    fresh = sum(table(s) for s in TABLE)
    extra = auxiliary()
    maxima = []
    nine = []
    sixteen = []
    # Columns are P, Q, U, F and the upper bound on the sixth shadow.
    for p,q,u,f,v in [
            ('P0','.00880','.00880','Fb','.27'),
            ('P4','.00817','.00710','Fb','.30'),
            ('P2','.00760','.00600','Fb','1/3'),
            ('P1','.00710','.00660','Fc','1/3'),
            ('P', '.00600','.00600','Fd','1/3'),
            ('P', '.00535','.00483','F', '1/3')]:
        terms = list(map(Q,[TABLE[p][3],q,u,TABLE['B'][3],TABLE[f][3]]))
        # Sum from the seventh position is 7/384.
        value = sum(a/2**j for j,a in enumerate(terms,1))+Q(3,128)*Q(v)+Q(7,384)
        maxima.append(value)
        print(p,q,u,f,v,'sum',value)
        for n in (9,16):
            double = 2*n-1
            for j,a in enumerate(terms,1):
                if n==9 and j in (2,3):
                    continue
                double += (a*2**(n+1-j))//1
            double += 3*((Q(v)*2**(n-6))//1)
            double += sum((2*j-9)*(2**(n-j)//3) for j in range(7,n-1))
            (nine if n==9 else sixteen).append(Q(double,2))
    check(max(maxima)==RHO<Q(1,22))
    for d in (6,7):
        test_dimension(d,equal_first=True)
    check(7+1-3<128*RHO and 8+4-2<256*RHO)
    check(max(nine)==Q(45,2)<512*RHO)
    for n in range(10,17):
        r = sum((2*s-9)*pow(2,n-s,3) for s in range(7,n-1))
        check(33-2*n-r<0)
    check(r==140 and max(sixteen)==Q(5907,2))
    print('9 and 16 points, caps',max(nine),max(sixteen))
    for parity,limit in ((1,2939),(0,2924)):
        cap = max(sixteen)-(2-parity)*Q(29,2)
        check(2*((cap-parity)//2)+parity==limit)
        print('16 points, parity',parity,'at most',limit,'including empty')
    print('PASS,',fresh,'profiles,',extra,'auxiliary leaves, threshold',RHO,'< 1/22')


if __name__=='__main__':
    main()
