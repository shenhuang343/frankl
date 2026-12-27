"""Exact claims and parameters. A certificate cannot choose its goal."""
from fractions import Fraction as Q

S = 900_000_000_000
LIMIT = Q(1,3)
TABLE = {}
AUX = {}


def spec(name, a, cap, start=0, end=LIMIT, marks=0, delta=0, floors=()):
    # (v,l) means all but the first v directions have shadow floor l.
    assert name not in TABLE and name not in AUX
    assert type(marks) is int and marks>=0 and 0<=Q(delta)<=1
    assert bool(marks)==bool(delta) and S%Q(delta).denominator==0
    assert all(type(v) is int and v>=0 and 0<=Q(t)<=LIMIT for v,t in floors)
    TABLE[name] = (Q(a),Q(cap),Q(start),Q(end),marks,Q(delta),tuple((v,Q(t)) for v,t in floors))


def aux(name, a, cap, free, floor, mark=0):
    a,cap,floor,mark = map(Q,(a,cap,floor,mark))
    assert name not in TABLE and name not in AUX
    assert 0<=floor<=LIMIT and 0<=mark<=1
    AUX[name] = (a,cap,(free,floor,mark/3))


spec('H','13/8','.01968','.30',marks=2,delta='5/16')
spec('B','13/8','.01968',0,'.30',2,'5/16',[(3,'.30')])
spec('E','13/8','.02037',0,'.30',2,'5/16',[(4,'.30')])
spec('K','13/8','.02250',0,'.30',2,'5/16',[(4,'.27')])
spec('M','13/8','.02415',0,'.30',2,'5/16',[(5,'.27')])
spec('L','13/8','.02578',0,'.30',2,'5/16')
aux('Xa','.625','.00595',2,'.32','5/16')
aux('Xb','.625','.00653',2,'.30','5/16')
aux('Xd','.625','.00775',2,'.27','5/16')
aux('Xm','.625','.00905',4,'.27','5/16')
aux('Xl','.625','.00935',3,0,'5/16')
aux('Ya',1,'.01160',1,'.32')
aux('Yb',1,'.01280',1,'.30')
aux('Yd',1,'.01336',1,'.27')
spec('U7',1,'.01351',floors=[(3,'.27')])
spec('Z',1,'.01385')
spec('Sa','11/8','.01920',floors=[(0,'.32')])
spec('R7','11/8','.01975',floors=[(2,'.27')])
spec('R','11/8','.02430')
spec('T','19/8','.15115','.32')
spec('T3','19/8','.13965','.30','.32')
spec('T2','19/8','.11700','.27','.30')
spec('T0','19/8','.09880',0,'.27')
spec('X6','27/8','.38955',0,'.30')
spec('X60','27/8','.35236',0,'.27')
spec('X7','35/8','.61060',0,'.27')
