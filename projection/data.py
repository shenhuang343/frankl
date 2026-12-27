"""Local claims for the projection argument. All constants are rational."""
from fractions import Fraction as F
from typing import NamedTuple

THIRD = F(1,3)
CLAIMS = {}


class Claim(NamedTuple):
    section: int
    score: F
    lower: F
    upper: F
    floors: tuple
    source: int
    demand: F
    limit: F

    def profile(self):
        s = self.section
        a = F([0,13,5,8,11,19,27,35,43][s],8)
        marked = max(0,3-s)
        return (a,self.score,self.lower,self.upper,marked,
                F(5,16) if marked else F(0),self.floors)


def specify(key, s, cap, low=0, high=THIRD, floors=(), source=0, demand=0, limit=THIRD):
    low,high,cap,demand,limit = map(F,(low,high,cap,demand,limit))
    floors = tuple((v,F(u)) for v,u in floors)
    assert key not in CLAIMS and 1<=s<=8 and 0<=low<high<=THIRD and cap>0
    assert all(0<=v<=6 and 0<=q<THIRD for v,q in floors)
    assert (source==demand==0) or (s<source<=8 and 0<demand<=THIRD)
    assert 0<limit<=THIRD
    CLAIMS[key] = Claim(s,cap,low,high,floors,source,demand,limit)

# Claims below are fixed independently of the coefficient witnesses.
specify('U5',3,'.0015',floors=[(1,'5/32')],source=5,demand='5/32')
specify('F0',5,'.09025',0,'.27',limit='5/32')
specify('F1',5,'.1026','.27','.3',limit='5/32')
specify('F2',5,'.1168','.3','.32',limit='5/32')
specify('F3',5,'.1277','.32',THIRD,limit='5/32')
specify('G01',6,'.24985',0,'.27',limit='3/32')
specify('G02',6,'.2667',0,'.27',limit='1/8')
specify('G12',6,'.30335','.27','.3',limit='1/8')
specify('G03',6,'.27852',0,'.27',limit='3/16')
specify('G13',6,'.3151','.27','.3',limit='3/16')
specify('G23',6,'.3686','.3',THIRD,limit='3/16')
specify('G04',6,'.29998',0,'.27',limit='7/32')
specify('G14',6,'.3366','.27','.3',limit='7/32')
specify('G24',6,'.3901','.3',THIRD,limit='7/32')
specify('U64',3,'.00752',floors=[(2,'.27')],source=6,demand='7/32')
specify('Q64',2,'.00656',floors=[(3,'7/32')],source=6,demand='7/32')
specify('B64',4,'.01028',floors=[(1,'7/32')],source=6,demand='7/32')
specify('U62',3,'.01271',floors=[(2,'1/8')],source=6,demand='1/8')
specify('B62',4,'.01731',floors=[(1,'1/8')],source=6,demand='1/8')
specify('Q61',2,'.00831',floors=[(3,'3/32'),(4,'.27')],source=6,demand='3/32')
specify('U63',3,'.0095',floors=[(2,'3/16'),(3,'.27')],source=6,demand='3/16')
