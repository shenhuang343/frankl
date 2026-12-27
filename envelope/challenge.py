"""Cross-check the meshes and remove one valid hypothesis at a time."""
from fractions import Fraction as F
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions are required.")
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from envelope import verify as forward, exact as reverse
from envelope.data import CLAIMS, THIRD
from itertools import product
from copy import deepcopy
from paired.verify import lines


def inputs(key):
    return forward.read(key)[1]


def grids(key,part):
    x,y,d,K,M,sharp,_,_ = part
    b,t = F(x),F(y)
    c = CLAIMS[key]
    start = forward.local.setup(key,x,y,d,K,M,sharp,c.profile())[:3]
    unit,z,rows,L,H = forward.prev.narrow(c,b,*start,K)
    state,lo,hi = reverse.prior.mesh(key,b,t,d,K,M,sharp,c)
    extent,p,vals = state[1:4]
    assert len(rows)==len(vals)==M
    for a,q in zip([z]+rows,[p]+vals):
        assert len(a)==len(q)
        assert all(u*extent==v*unit for u,v in zip(a,q))
    assert len(L)==len(H)==K and len(lo)==len(hi)==K-1
    for i in range(1,K):
        assert L[i]==max(lo[:i]) and H[i]==min(hi[i-1:])
    cap = min(t,c.limit)
    assert F(z[H[1]],unit)==cap
    if c.demand:
        delta = c.source-c.section
        for j,v in ((1,c.demand*b**delta/2),(2**(delta-1),c.demand*b/2)):
            w = F(z[L[j]],unit)
            assert w<=v<w+F(1,131072)
    return len(z)


def without(key,idx,what):
    """Keep the original knots, change just the permitted box."""
    part = inputs(key)[idx]
    x,y,d,K,M,sharp,tree,items = part
    b,t = F(x),F(y)
    c = CLAIMS[key]
    params = c.profile()

    def strip(lo,hi,end):
        if what=='upper':
            assert hi[0]<end
            hi[0] = end
            return
        u = 2**(c.source-c.section-1)
        if what=='singleton':
            assert lo[0]>0 and u>=2
            lo[:u-1] = [0]*(u-1)
        elif what=='projected':
            assert lo[u-1]>lo[0]
            lo[u-1:] = [lo[0]]*(K-u)
        else:
            assert max(lo)>0
            lo[:] = [0]*(K-1)

    def weakened(unit,z,rows,K):
        new,p,w,lo,hi = forward.prev.narrow(c,b,unit,z,rows,K)
        low,high = lo[1:],hi[1:]
        strip(low,high,len(p)-1)
        return new,p,w,[0]+low,[len(p)-1]+high

    def left():
        forward.local.block(key,part,params,weakened)

    def right():
        state,lo,hi = reverse.prior.mesh(key,b,t,d,K,M,sharp,c)
        strip(lo,hi,len(state[2])-1)
        todo = [(tree,lo,hi)]
        while todo:
            node,L,H = todo.pop()
            if node[0]==0:
                reverse.ref.leaf(key,b,t,d,K,M,sharp,items[node[1]],L,H,params,state,reverse.quick)
            else:
                i,p,l,r = node
                low,high = L[:],H[:]
                low[i-1] = max(low[i-1],p)
                high[i-1] = min(high[i-1],p)
                todo.extend([(l,L,high),(r,low,H)])

    def fails(run):
        try:
            run()
        except ValueError as e:
            if 'gave' in str(e):
                return True
            raise
        except AssertionError as e:
            if e.args and type(e.args[0]) is tuple and e.args[0][0]==key:
                return True
            raise
        return False
    return fails(left),fails(right)


def verdict(f):
    try:
        f()
    except (AssertionError,ValueError):
        return False
    return True


def group_checks():
    n = ok = 0
    for k in range(1,8):
        for seq in product((-2,0,1,2,4),repeat=k-1):
            r = [0,*seq,0]
            for u in (0,1,2):
                a = verdict(lambda:lines(r,k,u))
                b = verdict(lambda:reverse.group(k,r,u))
                c = verdict(lambda:reverse.quick(k,r,u))
                assert a==b==c,(k,seq,u)
                ok += a
                n += 1
    print(n,'group comparisons,',ok,'accepted,',n-ok,'rejected')


def local_faults():
    key = 'S204'
    c = CLAIMS[key]
    sample = inputs(key)[0]
    assert sample[6]==[0,0]
    m = sample[4]
    def paired(entry):
        b = F(entry[0])
        def refine(*args):
            return forward.prev.narrow(c,b,*args)
        return (verdict(lambda:forward.local.block(key,entry,c.profile(),refine)),
                verdict(lambda:reverse.part(key,c,b,entry)))
    assert paired(sample)==(True,True)
    n = 0
    for pos,diff in [(m,forward.S),(2*m,forward.S),(2*m+1,1),(2*m+2,1)]:
        bad = deepcopy(sample)
        bad[-1][0][pos][-1] += diff
        assert paired(bad)==(False,False)
        n += 1
    bad = deepcopy(sample)
    bad[-1].append(deepcopy(bad[-1][0]))
    assert paired(bad)==(False,False)
    bad[6] = [1,1,[0,0],[0,0]]
    assert paired(bad)==(False,False)
    print(n,'terminal mutations and 2 leaf coverage errors rejected by both')


def cross_check():
    rows = forward.options()
    second,cuts = reverse.statements()
    seen = set()
    for ix,bounds,first in forward.cells():
        box = [(0,THIRD)]+bounds[1:]+[first[i] for i in (5,6,7)]
        scores,selected = forward.choose(rows,bounds,first)
        assert scores==reverse.optimum(box,second)
        for n in (10,11,16):
            assert forward.rounded(n,bounds,scores)==reverse.integer_bound(n,box,scores)
        # Find the least box of the derived partition containing this one.
        big = []
        for pair,pts in zip(box,cuts):
            hit = [span for span in reverse.pieces(pts)
                   if span[0]<=pair[0] and pair[1]<=span[1]]
            assert len(hit)==1
            big.append(hit[0])
        assert scores==reverse.optimum(big,second)
        seen.add(tuple(big))
    assert seen==set(product(*(reverse.pieces(pts) for pts in cuts)))
    print('All 25920 explicit boxes agree with the 23328 derived boxes, section by section')


def main():
    group_checks()
    counts = [grids(key,p) for key in CLAIMS for p in inputs(key)]
    print(len(counts),'pairs of meshes and',sum(counts),'knots match exactly')
    local_faults()
    tests = [('S204',2,'projected'),('S204',15,'singleton'),
             ('S208',2,'projected'),('S208',8,'singleton'),
             ('S301',3,'projected'),('S301',11,'singleton'),
             ('S303',2,'projected'),('S303',4,'singleton'),
             ('S304',1,'projected'),('S304',5,'singleton'),('S401',1,'all'),
             ('S403',1,'projected'),('S403',2,'singleton'),
             ('S409',1,'projected'),('S409',3,'singleton'),
             ('S501',2,'upper'),('S503',1,'upper'),('S601',1,'upper'),
             ('S602',0,'upper'),('S604',0,'upper')]
    for key,idx,kind in tests:
        assert without(key,idx,kind)==(True,True)
        print('both reject',key,idx,'without',kind,'restriction')
    cross_check()
    print('PASS,',len(tests),'removed conditions and 6 witness corruptions detected')


if __name__=='__main__':
    main()
