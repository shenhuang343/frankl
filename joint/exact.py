"""Replay without coefficient rounding or reading the forward checker's constants."""
from fractions import Fraction as F
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('Assertions must be enabled.')
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from layers.exact import replay,small

# All stored caps in units of 1e-5, in order of the first omitted coordinate.
LEVELS = [F(0),F(27,100),F(3,10),F(8,25),F(1,3)]
CAPS = [[2910,880,1150,4550,20400],
        [2865,710,980,4550,23200],
        [2845,600,840,4550,25000],
        [2835,535,735,4550,26100]]
PARAM = (F(3,2),F(1,2),F(3,4),F(7,4),F(11,4))
THRESHOLD = F(26917,540000)


def main():
    visited = {}
    count = 0
    sums = []
    for case,row in enumerate(CAPS):
        low,high = LEVELS[case:case+2]
        assert low<high
        for s,(letter,a,cap) in enumerate(zip('PQUBF',PARAM,row),1):
            old = s==4 or (s in (2,3) and case==0) or (s==5 and case==3)
            key = letter if old else letter+str(case)
            dest = HERE.parent/'layers'/'sections' if old else HERE/'sections'
            lower,upper = (low,high) if s==5 and not old else (F(0),F(1,3))
            special = None if old or s>=4 else (4-s,low,s==1)
            data = (a,F(cap,100000),dest,lower,upper,special)
            if key in visited:
                assert visited[key]==data
            else:
                count += replay(key,*data)
                visited[key] = data
        sums.append(sum(F(cap,100000*2**s) for s,cap in enumerate(row,1))+F(11,384))
    assert len(visited)==17
    assert max(sums)*F(8,9)==THRESHOLD<F(1,20)
    small(6)
    small(7)
    assert F(7,6)*THRESHOLD*128>F(22,3)
    assert F(7,6)*THRESHOLD*256>14
    for n in range(9,18):
        maximum = F(0)
        for row in CAPS:
            val = n-F(1,4)+sum(F(cap*2**(n-s),100000) for s,cap in enumerate(row,1)
                              if n!=9 or s!=2)
            val += sum((s-F(17,4))*(2**(n-s)//3) for s in range(6,n-1))
            maximum = max(val,maximum)
        assert maximum<THRESHOLD*F(9,8)*2**n
        if n==16:
            for value in (3231,3218):
                debit = (2-value%2)*(F(5,8)+14)
                assert F(9,8)*value+debit<=maximum<F(9,8)*(value+2)+debit
    print('PASS,',count,'leaves, four closed cases, small dimensions, density and parity')


if __name__=='__main__':
    main()
