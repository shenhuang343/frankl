"""Report on. Recheck the transfer from the raw data on a new rational mesh."""
from functools import lru_cache
from multiprocessing import get_context
from pathlib import Path
import json
import sys

from catalog import S, P, check_data
from rigor import F, entropy, log, fmt, partition

GAMMA, ALPHA, LAM, WK, ETA = map(F,('.123628','.084745','1.075','2.14','.03'))
CUT0, CUT1 = F('.0000075'), F('.0548')
SLOPES = [[F(line.split()[0]),F(line.split()[1])] for line in (
    '.30672 10', '.31094 7', '.31479 5.22', '.31906 4', '.32056 3.65',
    '.32486 3', '.33333 2.12', '.33805 1.8', '.34336 1.55',
    '.349976 1.38', '.4256 0')]
BASIC = [[F('.305'), F(100)], SLOPES[-1]]


def cost(lines, b):
    return min(a+d*b for a,d in lines)


def proposed(t, left, chi, nu, z, m):
    """Choose a tangent with a continuous search. The proof is below."""
    x, l, k, d, y, s = map(float, (t,left,chi,nu,z,m))
    a, b = .4, .7
    if d <= 0 and l>0:
        a = max(a,-d/(k*s*s*l)+1.e-9)
    for _ in range(23):
        mid = .5*(a+b)
        den = d+k*mid*s*s*x
        if den<=0 or 1-.4042/mid-(1+s)*x/2-y*s*s*x/(den*den)<0:
            a = mid
        else:
            b = mid
    return F(max(400000,min(700000,round(500000*(a+b)))),10**6)


@lru_cache(120000)
def curve(t):
    return t+(1-t)*log(1-t)[1]


def scalar(lo,hi,beta,tau,lam,sigma,H,g):
    chi,nu = 1-tau,1-F('1.5')*tau
    kappa = ETA+P*tau
    a = F('.81')*nu*P*(S-hi)
    d = F('1.7')*hi
    # For t < first, increase b to hi at fixed t/b. Else use the
    # monotonicity of the fraction and replace H*b by H*lo.
    first = F('.019')
    cap = F('.028')
    assert hi*first <= lo*cap and a>0
    assert kappa/cap >= F('.7')*chi*(1+S)/2 + a/(1-S*cap)**2
    choices = [((lam-5*S*flag)*hi,
                max(0,sigma-F('.63')*S*beta*flag)**2*hi) for flag in (0,1)]

    def certify(l,r,rhs):
        t = (l+r)/2
        m = a*t/(1-S*t) - d
        lower = [(v*m + (v-t)*a*t/(1-S*t)**2 if m>0 else 0) for v in (l,r)]
        # The ratio with numerator z*t and denominator D+X*t is concave
        # for D >= 0 and convex for D < 0. Use a tangent or its chord.
        for D,z in choices:
            if D+chi*F('.7')*S*S*l<=0:
                continue
            p = proposed(t,l,chi,D,z,S)
            assert F('.4') <= p <= F('.7')
            X = chi*p*S*S
            if D+X*l <= 0:
                continue
            linear = chi*(p-P*(1+log(p)[0])) - g
            quad = chi*p*(1+S)/2
            for v,credit in zip((l,r),lower):
                if D>=0:
                    ratio = z*(X*t*t+D*v)/(D+X*t)**2
                else:
                    ratio = z*v/(D+X*v)
                upper = linear*v + quad*(t*t-2*t*v) + ratio - credit
                upper += chi*P*curve(v) - kappa*entropy(v)[0]
                if upper > rhs:
                    break
            else:
                return True
        return False
    todo = [(F(0),cap,H*hi),(first,F('.5'),H*lo)]
    n = 0
    while todo:
        l,r,rhs = todo.pop()
        if certify(l,r,rhs):
            n += 1
        else:
            assert r-l>F(1,10**15), (lo,hi,beta,l,r)
            t = (l+r)/2
            todo.extend(((l,t,rhs),(t,r,rhs)))
    return n


def check_group(group):
    lo,hi,rows = group
    partition([(t[0],t[1]) for t in rows], 0,1)
    target = cost(SLOPES,lo)
    ln2 = log(2)[1]
    min_slacks = []
    n = 0
    for b0,b1,R,tau,stub,lam,sigma,H,g in rows:
        assert R>=1 and 0<=tau<=F('.24') and stub==0
        assert lam>0 and sigma>=0 and H>=0
        margin = ALPHA*LAM/2 - GAMMA*tau*log(R)[1]
        assert margin >= 0 and 1-tau >= ln2+lam*hi/S**2
        assert g >= lam*lo/S
        denom = P + 2*S/R + 2*lo*(1-1/R)
        assert lo < denom <= 1+S
        charge = log(denom/lo)[1]
        norm = P*(P+2*lo)/(2*lo)*log(1+2*lo/denom)[1]
        norm += P*(S-lo)/lo*log(1+2*lo/(denom*R))[1]
        miss = F('1.65') + log((1+S)/denom)[1]
        value = H + g - lam*lo/S + lam
        value += max(S*ln2*b*b-2*sigma*b for b in (b0,b1))
        value += tau*(P*charge+norm) + hi*max(tau*miss,WK*ALPHA/(12*GAMMA))
        assert target>value, (lo,b0,target-value)
        min_slacks.append((margin,target-value))
        n += scalar(lo,hi,b0,tau,lam,sigma,H,g)
    return len(rows),n,min(m for m,_ in min_slacks),min(m for _,m in min_slacks)


def main(folder):
    check_data(folder)
    d = json.loads((folder/'tail/reports.json').read_text(),parse_float=F,parse_int=F)
    groups = d.pop('groups')
    assert d == dict(s=S,eta=ETA,alpha=ALPHA,gamma=GAMMA,LAM=LAM,WK=WK,
                     denom=2,vary=1,joint=1,gain=1,old=BASIC[0],slopes=SLOPES)
    assert all(a>0 and b>=0 for a,b in SLOPES)
    partition([(a,b) for a,b,_ in groups],CUT0,CUT1)
    assert cost(BASIC,CUT0) <= cost(SLOPES,0)
    assert cost(SLOPES,CUT1) == cost(BASIC,CUT1) == SLOPES[-1][0]
    assert P/(1+P)<F('.3') and log(P/(1+P))[1]<-1
    assert F('1.5')*log(3)[1] < F('1.65')
    assert log(F('.3'))[1] < -F('1.7')*F('.7') and log(F('.19'))[0] > -F('1.7')
    assert log(257)[1] < 4+F(15,8) and 2*log(2)[0] > F('1.26')+F(1,8)
    available = 1-GAMMA/F('.13507492448')
    assert available >= ALPHA
    with get_context('fork').Pool(4) as pool:
        out = pool.map(check_group,groups,chunksize=5)
    print('Report bands',len(groups),'boxes',sum(x[0] for x in out),
          'scalar intervals',sum(x[1] for x in out))
    print('Unmarked probability above reserve',fmt(available-ALPHA,16))
    print('Min compensation slack',fmt(min(x[2] for x in out),16))
    print('Min price slack',fmt(min(x[3] for x in out),16))
    print('PASS, report on')


if __name__ == '__main__':
    main(Path(sys.argv[1]))
