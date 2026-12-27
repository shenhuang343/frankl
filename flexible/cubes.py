"""Compare every flexible profile with row counts on actual families.

No calls to the certificate verifiers. The entrance rates are computed
from each family itself. Group by the data needed for the comparison.
"""
from collections import Counter
from pathlib import Path
from math import lcm
import json

HERE = Path(__file__).resolve().parent
S = 9*10**11
D = lcm(*range(1,17))
L = lcm(*range(1,11))
if not __debug__:
    raise RuntimeError('Run without -O.')


def bits(u):
    while u:
        yield (u&-u).bit_length()-1
        u &= u-1


def down(x):
    result = 0
    y = x
    while True:
        result |= 1<<y
        if y==0:
            return result
        y = (y-1)&x


def edge(q):
    return sum(i.bit_count() for i in range(q))


def families():
    sets = [0,1]
    for d in range(1,6):
        n = 1<<d
        sets = [a|(b<<(n//2)) for a in sets for b in sets if not (b&~a)]
        for H in sets:
            if not H or 3*H.bit_count()>n:
                continue
            extra = 0
            for x in bits(H):
                extra |= down(x)^(1<<x)
            t = extra
            while True:
                rows = list(bits(H^t))
                if all((H^t)>>(x&y)&1 for x in rows for y in rows if x<y):
                    yield d,list(bits(H)),rows
                if t==0:
                    break
                t = (t-1)&extra


def signature(d,h,rows):
    groups = Counter()
    for y in h:
        x = (1<<d)-1
        for z in rows:
            if y&z==y:
                x &= z
        assert x in rows
        groups[x] += 1
    counts = tuple(sorted(groups.values()))
    sign = sum(2*x.bit_count()-d for x in rows)
    mass = min(sum(x>>i&1 for x in rows) for i in range(d))
    entrance = []
    for i in range(d):
        forced = 0
        for y in range(1<<d):
            if y>>i&1:
                continue
            forced += all(x>>i&1 or y&x!=y for x in rows)
        c = min([D]+[((d-1)*u-2*edge(u))*(D//u) for u in range(1,forced+1)])
        entrance.append(c)
    return d,counts,sign,mass,tuple(sorted(entrance))


def coefficients(key):
    d,sizes,sign,mass,entrance = key
    # S times D times L clears every denominator, with no use of
    # the empirical class-size caps in deciding whether a score passes.
    const = (sum(2*edge(j)*(L//j) for j in sizes)-sign*L)*S*D
    times = Counter(sizes)
    wt = []
    for j in range(1,11):
        ones = sum(sum(entrance[i] for i in bits(x)) for x in range(j) if times[j])
        wt.append(-2*L*times[j]*ones)
    debit = [-D*L*j*times[j] for j in range(1,11)]
    boundary = []
    for m in (1,2,3):
        values = [0]
        for j in range(1,11):
            k = sum(t for t in sizes if t<=j)
            loss = sum(min(k,max(0,2*k-2**(d+1-r))) for r in range(1,m+1))
            values.append(d*k-2*edge(k)-loss)
        # Sum by parts the whole series. At and beyond the last
        # observed size the sublevel set never changes again.
        boundary.extend(-D*L*(b-a) for a,b in zip(values,values[1:]))
    return const,S*D*L*mass,tuple((i,c) for i,c in enumerate(boundary+debit+wt) if c)


def main():
    types = Counter()
    counts = Counter()
    for d,h,rows in families():
        types[signature(d,h,rows)] += 1
        counts[d] += 1
    assert counts=={2:1,3:7,4:110,5:9062}
    print('Families by dimension',dict(counts),'distinct score inputs',len(types),flush=True)
    checks = [coefficients(key) for key in types]
    total = 0
    for table in ('P','V','B'):
        (a,target,scale),blocks = json.loads((HERE/'tables'/(table+'.json')).read_text())
        assert scale==S
        profiles = set()
        count = 0
        for low,high,depth,K,m,tree,items in blocks:
            assert K>=10 and m<=3
            for item in items:
                count += 1
                A = [v for row in item[:m] for v in row[:10]]+[0]*(10*(3-m))
                deductions = [item[-2][j]+sum(r*item[m+r-1][j] for r in range(1,m+1))
                              for j in range(10)]
                profiles.add(tuple(A+deductions+item[-1][:10]))
        for vec in profiles:
            for const,bonus,linear in checks:
                debit = 0 if table=='B' else bonus*3//4
                assert const+debit+sum(c*vec[i] for i,c in linear)>=0
        total += count*sum(counts.values())
        print(table,count,'profiles,',len(profiles),'distinct truncations',flush=True)
    print('PASS,',total,'family and profile pairs before grouping')


if __name__=='__main__':
    main()
