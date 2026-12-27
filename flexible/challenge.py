"""Negative controls. Use synthetic local tests and copies of one leaf."""
from fractions import Fraction as Q
from pathlib import Path
from copy import deepcopy
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify as v
import exact as e

S = v.S
assert S==e.S


def rejects(label,forward,backward):
    for test in (forward,backward):
        try:
            test()
        except (AssertionError,ValueError):
            continue
        raise RuntimeError('missed corruption: '+label)
    print('rejected twice:',label)


def local(vectors,amount=0):
    def left():
        A,B,g,T = [[0]+row for row in vectors]
        v.arrows(4,1,[A],[B],g,T,amount)
    def right():
        e.validate(4,1,vectors,amount,[True])
    return left,right


def main():
    zeros = [0]*4
    full = [S//j for j in range(1,5)]
    for run in local([full,zeros,zeros,zeros]):
        run()
    rejects('positive transfer with no drop on two direct-case groups',
            *local([full,zeros,zeros,[S,S//2,0,0]]))
    bad = [49*S//60,5*S//12,S//3,S//4]
    rejects('one source without a direct group',
            *local([bad,zeros,zeros,[S,S//10,S//10,0]]))
    rejects('negative corrected drop with nonnegative ordinary drop',
            *local([[3*S//4,S//4,S//4,S//4],zeros,[S//4,3*S//16,0,0],zeros],3*S//4))
    rejects('source equals destination in size',
            *local([[S//4]*4,zeros,[3*S//8+1,0,0,0],zeros],3*S//4))
    path = v.HERE/'tables'/'P.json'
    original = json.loads(path.read_text())[1][0]
    assert original[5]==[0,0]
    def pair(block):
        b,t,d,k,m,_,data = block
        top = len(e.grid(d,Q(b),Q(t))[2][0])-1
        return (lambda: v.block('P',block),lambda:
                e.leaf(e.PARAM['P'],Q(b),Q(t),d,k,m,data[0],[0]*(k-1),[top]*(k-1)))
    for run in pair(original):
        run()
    for label,i,j,num in [
        ('wrong terminal transfer',-1,-1,1),
        ('one exit assignment above its available layers',2,0,S),
        ('nonmonotone omission weight',-1,0,0),
        ('negative reserve',-2,0,-1)]:
        case = deepcopy(original)
        case[6][0][i][j] = num
        rejects(label,*pair(case))
    # Satisfies the local conditions but has an excessive grid maximum.
    case = deepcopy(original)
    k = case[3]
    case[6][0] = [[0]*k for _ in range(6)]
    case[6][0][-1] = [S//j for j in range(1,k+1)]
    n = case[6][0]
    v.arrows(k,2,[[0]+t for t in n[:2]],[[0]+t for t in n[2:4]],
             [0]+n[-2],[0]+n[-1],3*S//4)
    e.validate(k,2,n,3*S//4,[True,True])
    rejects('valid local tests but excessive score',*pair(case))
    print('PASS, both positive controls and nine negative controls')


if __name__=='__main__':
    main()
