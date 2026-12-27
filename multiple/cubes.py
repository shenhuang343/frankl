"""Check the analytic score against actual row counts through dimension 5.

Use the true forcing probability and entrance rate separately in each
coordinate. Check all pairs of marked coordinates. This is a finite
consistency check, not a proof of the inequalities in arbitrary dimension.
"""
import json
import sys
from collections import Counter,defaultdict
from itertools import combinations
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
W = 256*1024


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
    for marked in [()]+list(combinations(range(d),2)):
        amount = 0
        loss = []
        for i,(c,u,a) in enumerate(terms):
            if i in marked:
                c = min(D,c+5*D//16)
                amount += a
            loss.append((D-c,u))
        yield len(marked),(*common,amount,tuple(sorted(loss,reverse=True)))


def coefficients(key,n,M,sharp,profiles):
    d,sizes,sign,amount,terms = key
    # Scale by W*L*D*S. Terms in a cancel exactly on the two sides.
    const = (sum(2*edge(j)*(L//j) for j in sizes)-sign*L+amount*(5*L//8))*W*D*S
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
    for m in range(1,M+1):
        last = 0
        for j in range(1,11):
            size = sum(x for x in sizes if x<=j)
            val = (d*size-2*edge(size))*W
            if (m==2 and sharp) or m==3:
                assert n%2**d==0
                k = n*size//(2**d)
                val = profiles[str(n)][m-1][k]*(2**d)*(W//(n*1024))
            elif m==2:
                val -= max(0,2*size-2**(d-1))*W
            boundary.append((last-val)*L*D)
            last = val
    return const,tuple((i,t) for i,t in enumerate(boundary+credit+tcost+ycost) if t)


def main():
    profiles = json.loads((HERE/'exit.json').read_text())
    from multiple.data import TABLE
    keys = {0:Counter(),2:Counter()}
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
        marks,delta = TABLE[file.stem][4:6]
        assert delta*16==(5 if marks else 0)
        for _,_,depth,K,M,sharp,_,items in data:
            assert K>=10
            cat = (marks,2**(depth+1) if sharp or M==3 else 0,M,sharp)
            for rows in items:
                g,t,r = rows[-3:]
                debit = [marks*g[j]+sum(m*rows[M+m-1][j] for m in range(1,M+1))
                         for j in range(10)]
                prefix = [x for row in rows[:M] for x in row[:10]]
                seen[cat].add(tuple(prefix+debit+t[:10]+r[:10]))
                total[cat] += 1
    checked = 0
    for cat,vectors in sorted(seen.items()):
        marked,n,M,sharp = cat
        tests = [coefficients(key,n,M,sharp,profiles) for key in keys[marked]]
        for v in vectors:
            for c,terms in tests:
                assert c+sum(v[j]*t for j,t in terms)>=0
        checked += total[cat]*sum(keys[marked].values())
        print('marks',marked,'grid',n,'orders',M,'sharp',sharp,'profiles',total[cat],
              'distinct truncations',len(vectors),'distinct scores',len(tests))
    print('PASS,',sum(total.values()),'profiles,',checked,'cases before grouping')


if __name__=='__main__':
    main()
