"""Exact checks of the face and LP calculations in weighted.md.

Run without -O. Only Python's standard library is required. The local
scores and the combinatorial lemmas are separate inputs to these checks.
"""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from math import ceil, floor
import json
import sys

if not __debug__:
    raise SystemExit("Run without -O")

def q(x):
    return F(str(x))

def quantize(x, method=ceil):
    return F(method(x * 100000), 100000)

# The same fractions work for all the lines below.
emin, emax = q("1.44269"), q("1.4427")
rates = [("7.5","3.5106"), ("8","3.5694"), ("8.5","3.6225"), ("9","3.6706"),
         ("10","3.7536"), ("10.5","3.7894"), ("11","3.8218"), ("11.5","3.8511"),
         ("12","3.8774"), ("12.5","3.9011"), ("13.5","3.9416"), ("14.5","3.9734"),
         ("15","3.9866"), ("16","4")]
rates = [(q(l),q(r)) for l,r in rates]
scales = list(map(q, ("1.75",2,"2.5",3,"3.5")))
speed = list(map(q, ("4.68","4.72","4.77","4.81")))
lines = [[q(x) for x in row.split()] for row in (
    ".3781 .0754 .448", ".4019 .0658 .457", ".4228 .0588 .462",
    ".4402 .0538 .463", ".4636 .0482 .444", ".4888 .0431 .406",
    ".5073 .04 .344")]
# The pairs are x and (D_3/2,D_1,D_0). Each row uses the next x as its upper endpoint.
tiles = [list(map(q,row.split())) for row in (
    "0 .03 .018 .0068", "2 .03 .018 .0068", "3.25 .03 .018 .0068",
    "3.8 .0296 .018 .0068", "4 .0294 .018 .0068", "4.1 .0283 .018 .0068",
    "4.25 .02685 .018 .0068", "4.4 .02685 .018 .0068",
    "4.5 .02436 .0163 .0068","5 .02065 .01209 .0058","6")]

@lru_cache(None)
def log_bound(x, upper=False):
    """Take the first one-sided fraction within 1/50000, using integer powers."""
    assert isinstance(x,F) and x>=1
    a,b=x.numerator,x.denominator
    # A relative gap at most t/80000 puts the log within 1/50000.
    # The sign of the bound is checked on the integer powers themselves.
    A=B=1
    for t in range(1,5001):
        A*=a
        B*=b
        w=(A//B).bit_length()-1
        if upper and (B<<w)!=A:w+=1
        lhs,rhs=A,B<<w
        if abs(lhs-rhs)*80000>min(lhs,rhs)*t:continue
        assert (lhs<=rhs if upper else lhs>=rhs)
        return F(w,t)
    raise ValueError(x)

def lo(x):
    return log_bound(q(x))

def hi(x):
    return log_bound(q(x), True)

def intervals():
    """Weighted finite intervals. Check a fresh set of rational log bounds."""
    slack=[]
    for (x,D,E,H),(y,*_) in zip(tiles, tiles[1:]):
        assert x<y
        price=F(4,5)*y*hi(1+1/y)-lo(1+x)/5
        for s,t,z,rate,cap in ((7,8,F(3,2),speed[0],D),(8,10,F(3,2),speed[1],D),
                               (10,12,1,speed[2],E),(12,18,1,speed[3],E),
                               (18,64,0,speed[3],H)):
            for u in (s,t):
                slack.append(2+lo(u)+z-price-cap*(1+y)*u-rate)
    assert min(slack)>0
    print("Finite score intervals",len(slack)//2,"endpoint tests",len(slack),"minimum slack",min(slack))
    assert 7*lo(7)-6*hi(6)>F(41,10)
    assert F(32,25)-lo(6)/5<=q(".79")
    for x,y in [(q(3),q("3.2")),(q("3.2"),q("3.6"))]:
        assert (hi(1+y)+4*y*hi(1+1/y)-2*lo(x))/5<=q(".79")
    assert F(6,5)-(2*lo("3.6")+3*lo("4.6"))/25<=q(".79")
    assert F(28,15)+lo(F(16,5))>q("3.544")
    print("Remaining log checks passed")

@lru_cache(None)
def plane(L,U,i):
    """K(next)-K(previous) <= p X + r Y + s D."""
    assert 2<=L<U and i>=1
    a,b=2/L,2/U
    l,h=lo(L/2),lo(U/2)
    p=quantize(hi(i)-F(1,2)-emin)
    r=quantize(F(1,2)+(-a*l+b*h)/(a-b))
    s=quantize(F(3,100)+emax/i+max(a*(F(1,2)-r-l),b*(F(1,2)-r-h)))
    return p,r,s

@lru_cache(None)
def flat(L,U,i,D):
    """Lower bound with coefficients on X,Z,N,m in this order."""
    assert 0<L<U<=1 and min(i,D)>=1
    Lh,Uh=hi(1/L),hi(1/U)
    p=quantize(2*(Lh-Uh)/(U-L)-2*emax*i)
    r=quantize(2*(lo(i)+emin),floor)
    s=quantize(-emax/D,floor)
    t=quantize(emin-hi(D)+min(-2*Lh-(p+2*emax*i)*L,-2*Uh-(p+2*emax*i)*U),floor)
    return p,r,s,t

class V(tuple):
    """Rational linear forms on N,X,Y,Z,K_A,K_B,K_C,K_P,m."""
    def __add__(self,t):
        return V(a+b for a,b in zip(self,t,strict=True))

    def __sub__(self,t):
        return V(a-b for a,b in zip(self,t,strict=True))

    def __rmul__(self,r):
        return V(r*x for x in self)

N,x,y,z,a,b,c,g,m=[V(F(j==i) for j in range(9)) for i in range(9)]

def top(i):
    l,h=scales[i:i+2]
    return ((l,h),(q(0),q(1)),(q(0),q(1)),(2*l,None),(4*l,None))

def split(panel,j,t):
    l,u=panel[j]
    assert 0<=j<5 and l<t and (u is None or t<u)
    return tuple(panel[:j]+(s,)+panel[j+1:] for s in [(l,t),(t,u)])

def row(i, small, panel, key):
    """Each form is nonpositive. Branch 0 has X>=10, branch 1 has
    X<=9 and Y>=10, branch 2 has Y<=9 (no minimum imposed on Z).
    """
    (dl,du),(xl,xu),(yl,yu),(L,U),(R,S)=panel
    root=rates[10][1] if i==0 else F(4)
    ps=dict(dlo=dl*m-N,dhi=N-du*m,xlo=xl*m-x,xhi=x-xu*m,ylo=yl*m-y,yhi=y-yu*m,
            xy=x-y,yz=y-z,zu=z-m,x0=0*m-x,root=g-c-(4-root)*(m-z))
    if small==0:
        ps["base1"]=a-q(".456")*x
        if i>0:
            u,v,k=lines[i-1]
            ps["lineA"]=x+k*(y-x)-u*m-v*N
    elif small==1:
        ps.update(small1=39*x-9*m,short1=a-F(23,195)*m)
    if small<=1:
        ps["base2"]=b-q(".456")*y
        u,v,k=lines[i+3]
        ps["lineB"]=y+k*(z-y)-u*m-(2*v)*N
    else:
        ps.update(small2=39*y-9*m,short2=b-F(23,195)*m)
    if key in ps:
        return ps[key]
    name,kind=key[0],key[1:]
    if name in ("a","b"):
        if name=="a":X,Y,D,A,B,l,h=x,y,N,a,b,L,U
        else:X,Y,D,A,B,l,h=y,z,2*N,b,c,R,S
        if kind=="l":return l*Y-2*D
        if kind=="u":return 2*D-h*Y
        if kind=="z":return B-A-(4-max(t for j,t in rates if j<=l))*(Y-X)
        if kind=="w":
            assert l>=8
            return B-A-q(".13")*(Y-X)-q(".074")*X
        assert kind.startswith("p")
        p,r,s=plane(l,h,q(kind[1:]))
        return B-A-p*X-r*Y-s*D
    assert name in ("A","B")
    if name=="A":X,l,u,loss=x,xl,xu,2*((z-y)+(z-x))
    else:X,l,u,loss=y,yl,yu,2*(z-y)+m
    p,r,s,t=flat(l,u,q(kind),(dl+du)/2)
    return g-c-(4-speed[i])*(m-z)+F(1,5)*(4*z-c+p*X+r*z+s*N+t*m-loss)


def solve(forms, rhs):
    """Solve for multipliers over Q and check every equation."""
    k=len(forms)
    assert 0<k<=len(rhs)
    mat=[list(w)+[v] for w,v in zip(zip(*forms,strict=True),rhs,strict=True)]
    for j in range(k):
        l=next(i for i in range(j,len(mat)) if mat[i][j])
        mat[l],mat[j]=mat[j],mat[l]
        v=mat[j][j]
        mat[j]=[x/v for x in mat[j]]
        for i in range(len(mat)):
            if i==j or not mat[i][j]:continue
            v=mat[i][j]
            mat[i]=[x-v*y for x,y in zip(mat[i],mat[j],strict=True)]
    mult=[mat[i][-1] for i in range(k)]
    assert all(t>0 for t in mult)
    assert sum((t*f for t,f in zip(mult,forms,strict=True)),V([F(0)]*len(rhs)))==rhs
    return mult

def certify(i,sm,panel,keys):
    impossible=keys[0]=="!"
    keys=keys[int(impossible):]
    forms=[row(i,sm,panel,k) for k in keys]
    if impossible:
        weights=solve(forms,m)
        bound=None
    else:
        weights=solve([V(f[:-1]) for f in forms],g[:-1])
        bound=-sum(w*f[-1] for w,f in zip(weights,forms,strict=True))
        assert bound<F(1,4)
    return keys,weights,bound

def leaves(panel,tree):
    if isinstance(tree[0],str):
        yield panel,tree
    else:
        j,t,left,right=tree
        p,r=split(panel,j,q(t))
        yield from leaves(p,left)
        yield from leaves(r,right)

def run(data,verbose=False):
    assert len(data)==4 and all(len(t)==3 for t in data)
    bounds=[]
    excluded=0
    for i,section in enumerate(data):
        for sm,tree in enumerate(section):
            for panel,k in leaves(top(i),tree):
                keys,mults,value=certify(i,sm,panel,k)
                if value is None: excluded+=1
                else:bounds.append(value)
                if verbose:
                    print(i,sm," ".join(f"[{l},{u or '*'}]" for l,u in panel))
                    print(" ".join(f"{s}={w}" for s,w in zip(keys,mults,strict=True)),value)
    print("Terminal regions",excluded+len(bounds),"infeasible",excluded,"direct bounds",len(bounds))
    print("Largest direct bound",max(bounds),"< 1/4")
    print("Minimum slack",F(1,4)-max(bounds))

def integer_checks():
    for t,k in [(731,4848),(732,4856)]:
        assert 2**(8*(k-1))<=t**(4*t)*2**(15*t)<2**(8*k)
        print("Row count",t,"minimum integer total",k)


def compare(data):
    """Check that the printed coefficients and Lean region statements match."""
    import re
    here = Path(__file__).resolve().parent
    lean = here.parent/"formal"/"Frankl"
    def scan(source, pattern):
        return [tuple(q(w.strip("()")) for w in v.split())
                for v in re.findall(pattern,source,re.M)]
    def read(stem):
        return "\n".join(f.read_text() for f in sorted(lean.glob(stem+"*.lean")))
    band = read("FifthBands")
    cards = [(4*scales[i],v,(rates[10][1] if not i else 4))
             for i,v in enumerate(speed)]
    assert scan(band,r"^  \| s\d : Speed (.+)$")==cards
    block = [(t[0],u[0],*t[1:]) for t,u in zip(tiles,tiles[1:])]
    raw = scan(read("FifthGrid"),r"^lemma tile\d+ : Tile (.+) where$")
    assert [(t[0],t[1],*t[3:]) for t in raw]==block
    assert [int(x) for x in re.findall(r"^  [tuv]\d+ : [DEF]\*\(y\+1\)\*(\d+)",band,re.M)]==[7,8,10,10,12,18,18,64]
    five = [(q(l),q(u),q(z),speed[i]) for l,u,z,i in
            [(7,8,"1.5",0),(8,10,"1.5",1),(10,12,1,2),(12,18,1,3),(18,64,0,3)]]
    for version in ("weighted.md","weighted-zh.md"):
        doc=(here/version).read_text()
        tables=[]
        for line in doc.splitlines():
            if line.startswith("|---"):
                tables.append([])
            elif re.match(r"^\| (?:\d|\$\[)",line):
                tables[-1].append(tuple(map(q,re.findall(r"\d*\.\d+|\d+",line))))
        assert tables==[[(l,h,r) for l,r,h in cards],block,five]
    slabs,charts,regions=set(),set(),[]
    for section,tree in enumerate(data):
        for sub in tree:
            for p,ks in leaves(top(section),sub):
                regions.append(tuple(v or 0 for t in p for v in t))
                for k in ks:
                    if k.startswith(("ap","bp")):
                        l,u=p[3 if k[0]=="a" else 4]
                        slabs.add((l,u,*plane(l,u,q(k[2:]))))
                    if k.startswith(("A","B")):
                        l,u=p[1 if k[0]=="A" else 2]
                        charts.add((l,u,*flat(l,u,q(k[1:]),sum(p[0])/2)))
    assert slabs==set(scan(read("TraceSlabs"),r"^lemma slab\d+ : Plane (.+) := by$"))
    assert charts==set(scan(read("TraceCharts"),r"^lemma chart\d+ : Flat (.+) := by$"))
    assert regions==scan(read("TraceCases"),r"^    \(h : Region m N x y z (.+)\) : g < m/4 := by$")
    print("Both languages and Lean tables agree")
    print("Verified against Lean",len(slabs),"planes",len(charts),"trace estimates",len(regions),"regions")



if __name__=="__main__":
    intervals()
    data=json.loads(Path(__file__).with_name("weighted.json").read_text())
    compare(data)
    run(data,"--verbose" in sys.argv)
    integer_checks()
