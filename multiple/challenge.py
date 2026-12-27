"""Positive cases at equality and mutations that both checkers must reject."""
from copy import deepcopy
from fractions import Fraction as F
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify as v
import exact as e

S = v.S
assert e.S==S
good = bad = 0


def accept(label, *tests):
    global good
    for run in tests:
        run()
    good += 1
    print('accepted',len(tests),label)


def reject(label, *tests):
    global bad
    for run in tests:
        try:
            run()
        except (ArithmeticError,AssertionError,ValueError):
            continue
        raise RuntimeError('missed mutation '+label)
    bad += 1
    print('rejected',len(tests),label)


def sample(r,t):
    k = len(r)-1
    return (lambda:v.lines(r,k,t),lambda:e.group(k,r,t))


def check_leaf(block):
    a,b,d,k,m,sharp,_,items = block
    stop = len(e.grid(d,F(a),F(b))[2][0])-1
    return (lambda:v.block('B',block),
            lambda:e.leaf('B',F(a),F(b),d,k,m,sharp,items[0],[0]*(k-1),[stop]*(k-1)))


def run():
    # A case that fails the preceding note's test with t=j=1 and h=2:
    # 2 + 2/3 < 4. The two forced units give equality in the new test.
    accept('direct equality with two one-step units',*sample([0,2,2,1,0],2))
    accept('non-direct equality with two one-step units',*sample([0,8,8,8,8,0],6))
    accept('a signed residual on the direct source',*sample([0,20,-5,0],4))
    reject('uncovered direct source at equal sizes',*sample([0,20,-5,-1],4))
    reject('signed residual is too low',*sample([0,20,-9,0],4))
    reject('insufficient non-direct compensation',*sample([0,7,8,8,8,8],6))
    reject('insufficient compensation for a two-coordinate loss',*sample([0,2,2,0,0],2))
    path = v.HERE/'tables'/'B.json'
    block = json.loads(path.read_text())[1][0]
    assert block[4]==2 and block[6]==[0,0]
    accept('first full certificate leaf',*check_leaf(block))
    for label,i,j,amount in [
            ('terminal transfer',5,-1,1),
            ('reservation exceeds entire budget',2,0,S),
            ('negative credit',4,0,-1),
            ('excess credit',4,0,S),
            ('Harris part beyond transfer',6,1,S),
            ('terminal Harris amount',6,-1,1)]:
        fake = deepcopy(block)
        fake[7][0][i][j] = amount
        reject(label,*check_leaf(fake))
    k = block[3]
    zero = deepcopy(block)
    data = [[0]*k for _ in range(7)]
    data[5] = [S//j for j in range(1,k+1)]
    zero[7][0] = data
    def holds():
        w = [[0]+line for line in data]
        v.arrows(k,w[:2],w[2:4],*w[4:],F(5,16))
    accept('local conditions alone',holds,lambda:e.validate(k,data,2,F(5,16),[True,True]))
    reject('excessive score with valid local conditions',*check_leaf(zero))
    data[6][1] = 1
    reject('nonmonotone Harris part',holds,lambda:e.validate(k,data,2,F(5,16),[True,True]))
    data[6][1] = 0
    data[6][0] = S
    reject('nonmonotone complementary part',holds,lambda:e.validate(k,data,2,F(5,16),[True,True]))
    # Corrupt one order-two value at the very density where the sharper
    # profile gives equality for a five-point binary initial segment.
    rows = json.loads((v.HERE/'exit.json').read_text())['64']
    lower,upper = rows[:2]
    upper[20] += 1
    def tri():
        def val(i,j):
            z = upper[j]+(i-j)*v.E-upper[(i+j)//2]-upper[(i+j+1)//2]
            return z+upper[i],z+lower[i]-j*v.E
        for i in range(64):
            for j in range(i):
                e.triangle([val(i,j),val(i+1,j),val(i,j+1)])
                e.triangle([val(i+1,j+1),val(i+1,j),val(i,j+1)])
            e.triangle([val(i,i),val(i+1,i),val(i+1,i+1)])
    reject('one added exit unit on the 64-interval grid',
           lambda:v.check_exit(upper,lower,64),tri)
    # A one-unit violation also matters at order three. On a binary
    # initial segment of eight points all vertices have three exits.
    lower,upper = rows[1:]
    lower[20] -= 1
    upper[8] += 1
    reject('one added third-order exit unit',lambda:v.check_exit(upper,lower,64),tri)
    names = 'K Xd Yd R7 T2 X6'.split()
    bounds = next(box for n,box in v.cases() if n==names)
    accept('fifth shadow supplies a floor from direction six onwards',
           lambda:v.add_bounds(names,bounds))
    bad_box = dict(bounds)
    bad_box[5] = (F(26,100),bounds[5][1])
    reject('missing onset of a shadow floor',lambda:v.add_bounds(names,bad_box))
    wrong = names[:]
    wrong[3] = 'Sa'
    reject('fourth-section estimate used out of range',lambda:v.add_bounds(wrong,bounds))
    print('PASS,',good,'valid cases and',bad,'negative controls')


if __name__=='__main__':
    run()
