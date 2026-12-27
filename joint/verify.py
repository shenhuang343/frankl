"""Verify the four cases of the fifth shadow and their exact sums."""
from fractions import Fraction as Q
from pathlib import Path
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from layers import verify as v
from layers.cases import test_dimension

FLOORS = tuple(map(Q,(0,'.27','.30','.32','1/3')))
P = ['.02910','.02865','.02845','.02835']
C = ['.0088','.00710','.00600','.00535']
U = ['.0115','.00980','.00840','.00735']
F = ['.204','.232','.250','.261']
RHO = Q(26917,540000)


def main():
    total = 0
    for k in ('Q','U','B','F'):
        total += v.table(k,v.SPECS[k])
    extra = 0
    costs = []
    for i in range(4):
        lo,hi = FLOORS[i:i+2]
        def active(key,a,cap,free=0,tilt=False):
            return v.table(key+str(i),(a,0,'1/3',0,cap),HERE/'sections',(free,lo,tilt))
        extra += active('P','3/2',P[i],3,True)
        if i:
            extra += active('Q','1/2',C[i],2)
            extra += active('U','3/4',U[i],1)
        if i<3:
            extra += v.table('F'+str(i),('11/4',lo,hi,0,F[i]),HERE/'sections')
        caps = tuple(map(Q,[P[i],C[i],U[i],'.0455',F[i]]))
        cost = sum(x/2**s for s,x in enumerate(caps,1))+Q(11,384)
        costs.append(cost)
        v.check(128*caps[1]>Q(1,3))
        print('branch',i,'case',lo,hi,'cost',cost)
    v.check(max(costs)==Q(26917,480000)==Q(9,8)*RHO and RHO<Q(1,20))
    for d in (6,7):
        test_dimension(d)
    v.check(7+1-Q(2,3)<RHO*Q(7,6)*128 and 14<RHO*Q(7,6)*256)
    for n in range(9,17):
        r = sum((4*s-17)*pow(2,n-s,3) for s in range(6,n-1))
        v.check((n==9 and r==25) or (n>9 and 4*n+r>65))
    v.check(r==299)
    for parity,bound in ((1,3231),(0,3218)):
        val = (max(costs)*2**16-Q(298,12)-(2-parity)*Q(117,8))*Q(8,9)
        v.check(2*((val-parity)//2)+parity==bound)
        print('16 points, parity',parity,'at most',bound,'rows including the empty set')
    print('PASS,',extra,'new leaves,',total,'reused leaves, threshold',RHO,'< 1/20')


if __name__=='__main__':
    main()
