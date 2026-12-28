"""Exact independent arithmetic for the 71/47 bound. Uses only the standard library."""
from fractions import Fraction as Q
from pathlib import Path

def check(value):
    if not value:
        raise ArithmeticError("truncation check failed")

# The final column uses t=0.
T = [Q(1,2**r) for r in range(7)]+[Q(0)]
WEIGHTS = {
    2: (4,1,1,0,0,0,0,0),
    1: (12,5,7,8,8,0,0,0),
    0: (0,0,6,8,9,11,12,2),
    -1: (0,0,0,0,0,1,1,2),
}
PSI = {3:Q(1,3), 2:Q(5,36), 1:Q(23,500), 0:Q(1,80), -1:Q(1,192)}
R = Q(142,47)
VERTICES = [(Q(3),Q(1)), (Q(17,5),Q(4,5)), (Q(4),Q(2,3)), (Q(6),Q(5,9))]

def margins(ell, weights, z, gamma):
    for j in [2**k for k in range(8)]:
        k = j.bit_length()-1
        total = 0
        for a, t in zip(weights, T):
            tau = max(0,min(1,2-t*j))
            total += a*(ell-2*min(1,t*j)+(1-gamma*tau)*k)
        yield PSI[ell]*z*j-Q(total,sum(weights))

def check_tables():
    tables=[]
    for ell, weights in WEIGHTS.items():
        slacks=[min(margins(ell,weights,z,g)) for z,g in VERTICES]
        label = str(ell).replace("-", "−")
        tables.append([label,*weights,sum(weights)])
        tables.append([label,*slacks])
    for m in (64,128,731,1024):
        old=[((k**(5*k)).bit_length()+14*k+9)//10 for k in (m-1,m)]
        tables.append([m,*old,threshold(m),threshold(m+1)])
    for name in ("truncation.md","truncation-zh.md"):
        article=Path(__file__).with_name(name).read_text(encoding="utf-8").splitlines()
        for row in tables:
            check(article.count("| "+" | ".join(map(str,row))+" |")==1)

def mixtures():
    print("Per-class slack at the eight dyadic endpoints")
    print("ell z gamma k=0 1 2 3 4 5 6 7")
    for ell, weights in WEIGHTS.items():
        check(len(weights)==len(T) and min(weights)>=0 and sum(weights)>0)
        check(3*PSI[ell] >= Q(1,128))
        check(PSI[ell] >= Q(1,6*2**(4-ell)))
        for z, g in VERTICES:
            check(g == max((16-z)/18,(14-2*z)/9,(5-z)/2))
            row = list(margins(ell, weights, z, g))
            check(min(row)>=0)
            print(ell,z,g,*row)
    # Negative control. Replacing the second truncation by another t=1
    # in the first mixture invalidates an endpoint comparison.
    check(min(margins(2,(5,0,1,0,0,0,0,0),Q(3),Q(1)))<0)

def coefficients():
    data = [Q(2,3)]
    for ell in (2,1,0,-1):
        data.append((data[-1]+PSI[ell])/2)
    check(data == [Q(2,3),Q(29,72),Q(4039,18000),Q(533,4500),Q(8903,144000)])
    print("D4 D3 D2 D1 D0")
    print(*data)
    print("n count score4 score3 score2 score1 score0")
    M, S = 1, list(range(4,-1,-1))
    for n in range(9):
        print(n,M,*S)
        N = 2**n
        if n<=4:
            check(M<=4)
        if 5<=n<=7:
            check(M<=40)
            for m in range(7,M+1):
                w2 = max((n+4-i)*m-a for i,a in enumerate(S))
                check(w2>=max(8*m-15,9*m-27,10*m-48))
        if n==8:
            check((M,S)==(82,[162,97,53,28,15]))
            check(3*M<=N and all(x<=y*N for x,y in zip(S,data)))
        S = [base+int(N*PSI[ell]) for base,ell in
             zip([S[0]+M]+S[:-1],(3,2,1,0,-1))]
        M += N//3
    print("L reciprocal_density slack_above_142/47")
    logs={2:Q(1),4:Q(2),8:Q(3),18:Q(25,6),32:Q(5)}
    for L,lo,hi in [(3,2,4),(2,4,8),(1,8,18),(0,18,32)]:
        for z in (lo,hi):
            h=logs[z]
            check(z**h.denominator >= 2**h.numerator)
            margin = h+L-data[4-L]*z-R
            check(margin>0)
            print(L,z,margin)

def scalar():
    for x,r in [(5,Q(5,2)),(6,Q(13,5)),(7,Q(17,6)),(Q(6,5),Q(116,441))]:
        check(x**r.denominator <= 2**r.numerator)
    check(Q(501,500)*Q(13,9)<Q(29,20))
    check((3+Q(8,21))<=Q(501,500)*(3+Q(3,8)))
    p = 2+Q(13,5)-Q(232,147)-R
    q = 2+Q(13,21)*4-Q(29,20)-R
    print("Sparse margins",p,q)
    check(min(p,q)>0)
    check(4*4-4+3*(4+Q(19,12))>7*(R+1))

def threshold(m):
    right = (m**(47*m)) << (142*m)
    v = (right.bit_length()+93)//94
    check(1 << (94*(v-1)) <= right < 1 << (94*v))
    return v

def examples():
    print("original_rows 7/5_with_empty 7/5_without_empty 71/47_original 71/47_after_adding_empty")
    for m in (5,6,7,64,128,649,731,1024,2048):
        old=[((k**(5*k)).bit_length()+14*k+9)//10 for k in (m-1,m)]
        print(m,*old,threshold(m),threshold(m+1))
    # Check the nine-point construction from the preceding paper.
    check(865>=threshold(156))
    check(threshold(731)==4582 and threshold(732)==4589)

if __name__ == "__main__":
    mixtures()
    coefficients()
    scalar()
    examples()
    check_tables()
