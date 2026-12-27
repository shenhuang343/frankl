"""Check the analytic score against actual row counts through dimension 5.

Use the true forcing probability and entrance rate separately in each
coordinate. Check all choices of the marked coordinate. This is a finite
consistency check, not a proof of the inequalities in arbitrary dimension.
"""
import json
import sys
from collections import Counter,defaultdict
from math import lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError('Assertions are required.')
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flexible.cubes import families,edge,bits

S = 9*10**11
D = lcm(*range(1,17))
L = lcm(*range(1,11))
W = 128*1024


def inputs(d,H,A):
    n = 1<<d
    counts = Counter()
    for y in H:
        z = n-1
        for x in A:
            if x&y==y:
                z &= x
        assert z in A
        counts[z] += 1
    terms = []
    for i in range(d):
        b = 1<<i
        zeros = [x for x in A if x&b==0]
        m = sum(not any(y&x==y for x in zeros) for y in range(n) if y&b==0)
        c = min([D]+[((d-1)*j-2*edge(j))*(D//j) for j in range(1,m+1)])
        terms.append((c,m*(D//(n//2)),len(A)-len(zeros)))
    common = (d,tuple(sorted(counts.values())),sum(2*x.bit_count()-d for x in A))
    for marked in range(-1,d):
        amount = 0
        loss = []
        for i,(c,u,a) in enumerate(terms):
            if i==marked:
                c = min(D,c+D//2)
                amount = a
            loss.append((D-c,u))
        yield (marked>=0),(*common,amount,tuple(sorted(loss,reverse=True)))


def coefficients(key,sharp,profiles):
    d,sizes,sign,amount,terms = key
    # Scale by W*L*D*S. Terms in a cancel exactly on the two sides.
    const = (sum(2*edge(j)*(L//j) for j in sizes)-sign*L+amount*L)*W*D*S
    cap = sum(t*u for t,u in terms)
    assert W*cap%D==0
    times = Counter(sizes)
    tcost,ycost,credit = [],[],[]
    for j in range(1,11):
        ones = sum(sum(terms[i][0] for i in bits(x)) for x in range(j) if times[j])
        tcost.append(2*times[j]*W*L*(ones-edge(j)*D))
        ycost.append(times[j]*L*(j*(W*cap//D)-2*ones*W))
        credit.append(-times[j]*j*W*L*D)
    boundary = []
    for m in (1,2):
        last = 0
        for j in range(1,11):
            size = sum(x for x in sizes if x<=j)
            val = (d*size-2*edge(size))*W
            if m==2 and sharp:
                assert sharp%2**d==0
                k = sharp*size//(2**d)
                val = profiles[str(sharp)][1][k]*(2**d)*(W//(sharp*1024))
            elif m==2:
                val -= max(0,2*size-2**(d-1))*W
            boundary.append((last-val)*L*D)
            last = val
    return const,tuple((i,t) for i,t in enumerate(boundary+credit+tcost+ycost) if t)


def main():
    profiles = json.loads((HERE/'exit.json').read_text())
    keys = [Counter(),Counter()]
    counts = Counter()
    for d,H,A in families():
        counts[d] += 1
        for marked,features in inputs(d,H,A):
            keys[marked][features] += 1
    assert counts=={2:1,3:7,4:110,5:9062}
    print('Families per dimension',dict(counts))
    seen = defaultdict(set)
    total = Counter()
    for file in sorted((HERE/'tables').glob('*.json')):
        header,data = json.loads(file.read_text())
        assert header[2]==S
        for _,_,depth,K,sharp,_,items in data:
            assert K>=10
            cat = (file.name.startswith('P'),2**(depth+1) if sharp else 0)
            for a,b,x,y,g,t,r in items:
                debit = [g[j]+x[j]+2*y[j] for j in range(10)]
                seen[cat].add(tuple(a[:10]+b[:10]+debit+t[:10]+r[:10]))
                total[cat] += 1
    assert sum(total.values())==2458
    checked = 0
    for cat,vectors in sorted(seen.items()):
        marked,n = cat
        tests = [coefficients(key,n,profiles) for key in keys[marked]]
        for v in vectors:
            for c,terms in tests:
                assert c+sum(v[j]*t for j,t in terms)>=0
        checked += total[cat]*sum(keys[marked].values())
        print('marked',marked,'exit grid',n,'profiles',total[cat],
              'distinct truncations',len(vectors),'distinct scores',len(tests))
    print('PASS,',checked,'cases before grouping')


if __name__=='__main__':
    main()
