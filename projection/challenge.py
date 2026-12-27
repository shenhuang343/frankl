"""Cross-check the meshes and remove one valid hypothesis at a time."""
from fractions import Fraction as F
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Assertions are required.")
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from projection import verify as forward, exact as reverse
from projection.data import CLAIMS, THIRD


def inputs(key):
    return json.loads((forward.HERE/'tables'/(key+'.json')).read_text())[1]


def grids(key,part):
    x,y,d,K,M,sharp,_,_ = part
    b,t = F(x),F(y)
    c = CLAIMS[key]
    start = forward.previous.setup(key,x,y,d,K,M,sharp,c.profile())[:3]
    unit,z,rows,L,H = forward.narrow(c,b,*start,K)
    state,lo,hi = reverse.mesh(key,b,t,d,K,M,sharp)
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
        new,p,w,lo,hi = forward.narrow(c,b,unit,z,rows,K)
        low,high = lo[1:],hi[1:]
        strip(low,high,len(p)-1)
        return new,p,w,[0]+low,[len(p)-1]+high

    def left():
        forward.previous.block(key,part,params,weakened)

    def right():
        state,lo,hi = reverse.mesh(key,b,t,d,K,M,sharp)
        strip(lo,hi,len(state[2])-1)
        todo = [(tree,lo,hi)]
        while todo:
            node,L,H = todo.pop()
            if node[0]==0:
                reverse.ref.leaf(key,b,t,d,K,M,sharp,items[node[1]],L,H,params,state)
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

def main():
    counts = [grids(key,part) for key in CLAIMS for part in inputs(key)]
    print(len(counts),'pairs of meshes and',sum(counts),'knots match exactly')
    tests = [('U5',1,'projected'),('U5',5,'singleton'),
             ('B64',1,'projected'),('B64',1,'singleton'),
             ('U64',1,'projected'),('U64',4,'singleton'),
             ('Q64',1,'projected'),('Q64',5,'singleton'),
             ('G23',0,'upper'),('G01',2,'upper'),
             ('F0',2,'upper'),('F3',0,'upper')]
    for key,idx,kind in tests:
        assert without(key,idx,kind)==(True,True)
        print('rejected by both',key,idx,kind,'condition removed')
    # Move a certified cell across a threshold while leaving the
    # estimates fixed. Each application must reject the weaker input.
    faults = 0
    for values,box,bounds in forward.cells():
        if values==(0,0,0,1,0,1):
            forward.estimate(values,box,bounds)
            for idx,trials in [(5,[(F(0),THIRD)]),
                               (6,[(F(0),F(1,8)),(F(3,32),THIRD)])]:
                for pair in trials:
                    fake = dict(bounds)
                    fake[idx] = pair
                    try:
                        forward.estimate(values,box,fake)
                    except ValueError:
                        faults += 1
    assert faults==3
    print('PASS,',len(tests),'local negative controls and',faults,'cell faults detected')


if __name__=='__main__':
    main()
