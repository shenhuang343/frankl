"""Rational checks of the additive 8/5 proof. Python 3.10+, standard library only."""
from fractions import Fraction as Q
from pathlib import Path


def check(condition):
    if not condition:
        raise ArithmeticError("level check failed")


# ell, reciprocal of narrow height, reciprocal of wide height, bound,
# (weight, t, e, a, b). All four heights are encoded as reciprocal
# denominators. Zero stands for zero in every position.
CASES = {
    "twoA": (2, 1, 1, Q(14,125), [(1,1,1,2,1)]),
    "twoB": (2, 2, 2, Q(14,125), [(1,1,2,0,0), (1,2,2,4,2)]),
    "twoC": (2, 3, 4, Q(14,125), [(6,1,3,0,0), (1,1,3,8,4), (2,2,3,8,4), (5,4,4,0,0)]),
    "twoD": (2, 4, 0, Q(14,125), [(9,1,4,0,0), (2,2,4,0,0), (5,4,4,0,0), (2,8,8,0,0)]),
    "oneA": (1, 1, 4, Q(37,1000), [(1,1,1,8,4), (1,4,4,8,4)]),
    "oneB": (1, 4, 8, Q(37,1000), [(3,1,4,16,8), (1,1,4,32,8), (1,2,4,16,8), (3,4,4,16,8), (2,8,8,0,0), (6,8,8,16,8)]),
    "oneC": (1, 8, 16, Q(37,1000), [(9,1,8,0,0), (3,2,8,32,16), (5,4,8,32,16), (6,8,8,0,0), (4,8,8,32,16), (13,16,16,0,0)]),
    "oneD": (1, 16, 0, Q(37,1000), [(2,1,16,0,0), (1,2,16,0,0), (1,4,16,0,0), (1,8,16,0,0), (2,16,16,0,0), (1,32,32,0,0)]),
    "levelA": (0, 1, 32, Q(1,100), [(2,4,4,64,32), (3,8,8,64,32), (4,16,16,64,32), (9,32,32,64,32), (3,64,64,0,0)]),
    "levelB": (0, 32, 64, Q(1,100), [(2,4,32,0,64), (2,8,32,0,64), (3,16,32,0,64), (4,32,32,0,64), (10,64,64,0,64), (1,0,0,0,0)]),
    "levelC": (0, 64, 0, Q(1,100), [(2,4,64,0,0), (3,8,64,0,0), (3,16,64,0,0), (5,32,64,0,0), (6,64,64,0,0), (6,0,0,0,0)]),
    "levelD": (0, 1, 0, Q(1,125), [(1,4,4,0,0), (2,8,8,0,0), (2,16,16,0,0), (3,32,32,0,0), (3,64,64,0,0)]),
    "levelE": (0, 1, 0, Q(1,125), [(1,1,1,0,0), (1,32,32,0,0)]),
}
KNOTS = (1, 2, 3, 4, 8, 16, 32, 64, 128)
R = Q(16,5)
PSI = (Q(1,3), Q(14,125), Q(37,1000), Q(1,100))
OMIT = {j: Q(2*sum(i.bit_count() for i in range(j)),j) for j in range(1,129)}
TABLES = []


def reciprocal(k):
    return Q(1,k) if k else Q(0)


def vertices(name):
    if name == "levelD":
        yield Q(5), Q(3,5), Q(5,2)
    elif name == "levelE":
        yield Q(6), Q(1,2), Q(3)
    else:
        for z in (Q(3), Q(17,5), Q(4), Q(5 if name.startswith("level") else 6)):
            g = max((16-z)/18, (14-2*z)/9, (5-z)/2)
            check(g <= max(z/(2*z-2), 2/(z-1)))
            yield z, g, Q(2)


def margin(name, j, z, gamma, beta, use_chord=False, no_flat=False):
    ell,r,s,psi,terms = CASES[name]
    total = 0
    omitted = OMIT[j]
    if use_chord:
        k = j.bit_length()-1
        omitted = k-1+Q(j,1<<k)
    for w,T,E,A,B in terms:
        t,e,a,b = map(reciprocal, (T,E,A,B))
        check(w>0 and 0<=a<=b<=e<=t)
        check(a==b or b<=reciprocal(s))
        check(t==e or e>=reciprocal(r))
        check(beta==2 or (t==e and a==b))
        check(T in (0,1,2,4,8,16,32,64) and {E,A,B}<=set(KNOTS[:-1])|{0})
        # Recovery for a single class. The integrated mass rate is
        # beta everywhere except for the two replacement intervals.
        cap = lambda u: min(1,u*j)
        boundary = beta*cap(t)+(cap(t)-cap(e))
        if not no_flat:
            boundary += (b-a)*j*z/2-2*(cap(b)-cap(a))
        injury = (1-gamma*max(0,min(1,2-t*j)))*omitted
        total += w*(ell-boundary+injury)
    return psi*z*j-Q(total,sum(term[0] for term in terms))


def mixtures():
    print("Case z gamma beta | margins at class sizes", *KNOTS)
    count = 0
    for name,(ell,r,s,psi,terms) in CASES.items():
        check(psi==(Q(1,125) if name in ("levelD","levelE") else PSI[3-ell]))
        values = []
        for z,g,beta in vertices(name):
            check(psi*z>=Q(1,128))
            slacks = {j: margin(name,j,z,g,beta) for j in OMIT}
            knots = [slacks[j] for j in KNOTS]
            check(min(slacks.values())==min(knots)>=0)
            print(name,z,g,beta,"|",*knots)
            values.append(min(knots))
            count += len(knots)
        code = " ".join("("+",".join(map(str,term))+")" for term in terms)
        TABLES.append([name,ell,r,s,psi,code,min(values)])
    check(count==414)
    print("Endpoint checks",count,"  Direct checks through 128",count//9*128)
    # Both changes must destroy a pointwise inequality.
    u = margin("twoC",3,Q(3),Q(1),Q(2),use_chord=True)
    v = margin("twoA",2,Q(3),Q(1),Q(2),no_flat=True)
    check(u<0 and v<0)
    print("Failed controls, linearized j=3 and missing plateau",u,v)


def coefficients():
    d = [Q(2,3)]
    for p in PSI[1:]:
        d.append((d[-1]+p)/2)
    check(d==[Q(2,3),Q(146,375),Q(1279,6000),Q(1339,12000)])
    print("D4 D3 D2 D1")
    print(*d)
    print("s M S4 S3 S2 S1")
    M, scores = 1, [4,3,2,1]
    for s in range(8):
        print(s,M,*scores)
        TABLES.append([s,M,*scores])
        N = 2**s
        if s<7:
            check(M<=19)
            for m in range(M+1):
                lw = max((s+L)*m-x for L,x in zip((4,3,2,1),scores))
                check(lw>=max(8*m-12,9*m-24))
        else:
            check((M,scores)==(40,[80,46,26,12]))
            check(3*M<=N and all(x<=y*N for x,y in zip(scores,d)))
        raw = [u+int(N*p) for u,p in zip([M+scores[0]]+scores[:-1],PSI)]
        scores = [u-u%2 if (s+1+L)%2==0 else u for L,u in zip((4,3,2,1),raw)]
        M += N//3
    print("L R margin over 16/5")
    logs = {3:Q(19,12),5:Q(23,10),Q(197,20):Q(33,10),16:Q(4)}
    for L,lo,hi in ((3,3,5), (2,5,Q(197,20)), (1,Q(197,20),16)):
        margins = []
        for z in (lo,hi):
            q = logs[z]
            check(z**q.denominator>=2**q.numerator)
            u = q+L-d[4-L]*z-R
            check(u>0)
            print(L,z,u)
            margins.append(u)
        TABLES.append([L,lo,hi,*margins])


def end_cases():
    for x,g in ((5,Q(7,3)), (Q(6,5),Q(5,19)), (Q(7,6),Q(9,40))):
        check(x**g.denominator<=2**g.numerator)
    for m,g in ((5,Q(7,3)),(16,4)):
        check(8*m-12>=(g+R)*m)
    check(9*19-24>=6*19-32+R*19)
    check(4*(4-1)+(4+Q(19,12))*4>=(1+R)*8)
    for ell in (1,2):
        check(Q(1,6*2**(4-ell))<=PSI[3-ell])
    check(Q(1,7*16)<=PSI[3])
    print("c R margin for the middle range")
    for c,g,p in ((5,Q(5,19),Q(1,100)),(6,Q(9,40),Q(1,125))):
        margins = []
        for k in (4,6):
            u = 1+k-c*g-p*(c+1)*2**(k-1)-R
            check(u>0)
            print(c,1<<k,u)
            margins.append(u)
        TABLES.append([c,p,*margins])
    check(3+Q(2,5)<=Q(30,29)*(3+Q(8,21)))
    check(Q(30,29)*Q(29,20)==Q(3,2))
    short = 5-4*(2-Q(19,12))-R
    long = 2+Q(3,5)*5-Q(3,2)-R
    print("Small shadow and long range margins",short,long)
    check(min(short,long)>0)


def threshold(m,k,p):
    rhs = m**(k*m) << (p*m)
    w = (rhs.bit_length()+2*k-1)//(2*k)
    check(1<<(2*k*(w-1)) <= rhs < 1<<(2*k*w))
    return w


def examples():
    print("m 71/47(m) 71/47(m+1) 8/5(m) 8/5(m+1)")
    for m in (5,6,7,64,128,649,731,1024,2048):
        row = [m]+[threshold(c,k,p) for k,p in ((47,142),(5,16)) for c in (m,m+1)]
        print(*row)
        if m in (64,128,731,1024):
            TABLES.append(row)
    check(865>=threshold(156,5,16))


def articles():
    for name in ("levels.md","levels-zh.md"):
        article = Path(__file__).with_name(name).read_text(encoding="utf-8").splitlines()
        for row in TABLES:
            check(article.count("| "+" | ".join(map(str,row))+" |")==1)


if __name__ == "__main__":
    mixtures()
    coefficients()
    end_cases()
    examples()
    articles()
