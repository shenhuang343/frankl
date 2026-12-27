"""Negative controls for the audit, plus independent high precision spot checks."""
from decimal import Decimal, localcontext
from pathlib import Path
from random import Random
import json
import sys

from rigor import F,log,entropy,partition
from catalog import S,check_data,overlap
from report import check_group
from gibbs import exp_cap
import moments
import core


def reject(label,fn):
    try:
        fn()
    except (ArithmeticError, AssertionError, ValueError):
        print('Rejected',label)
        return
    raise AssertionError(('bad input accepted',label))


def spot():
    rng = Random(240519)
    with localcontext() as context:
        context.prec = 100
        for _ in range(300):
            x = F(rng.randrange(1,10**40),rng.randrange(1,10**40))
            true = (Decimal(x.numerator)/Decimal(x.denominator)).ln()
            assert log(x)[0] <= F(true) <= log(x)[1]
            y = x/(1+x)
            v = Decimal(y.numerator)/Decimal(y.denominator)
            truth = -v*v.ln()-(1-v)*(1-v).ln()
            assert entropy(y)[0] <= F(truth) <= entropy(y)[1]
            assert F((2*v).exp()) <= exp_cap(2*y)
    print('Diagnostic decimal cross-checks',300,'each for log, entropy, exponential')


def main(folder):
    check_data(folder)
    spot()
    reject('nonpositive overlap across different symbols',lambda:
           overlap([(-10**7,0,10**7,0)],True))
    reject('missing interval of width 10^-30', lambda:
           partition([(0,F(1,2)),(F(1,2)+F(1,10**30),1)],0,1))
    reject('increasing slope below the price cut', lambda:
           core.knots([3*10**12//4,0,0,1,1]))
    reject('grid without a midpoint',lambda:core.ceiling_grid([F(0),F(1,3),F(1)]))
    d = json.loads((folder/'tail/reports.json').read_text(),parse_int=F,parse_float=F)
    report = d['groups'][-1]
    # An excessive likelihood penalty should overdraw the reserve.
    report[2][0][2] = F(10**25)
    report[2][0][3] = F('.24')
    reject('overdrawn unmarked reserve',lambda:check_group(report))

    d = json.loads((folder/'tail/moments.json').read_text(),parse_int=F,parse_float=F)
    moments.NORMAL = [F(0)]+[t/2**45 for t in d['knots']]+[F(1)]
    moments.SPLIT = [F(0)]+[t/2**45 for t in d['high']]+[F(1)]
    row = d['groups'][0][0]
    u,v = d['edges'][1],F(1)
    bmax = min(moments.CAP/(2*moments.LN),2*u*row[1]/((1+u*u)*F('.723')))
    total,gap = moments.band((row,u,v,bmax))
    assert total>0 and gap>0
    changed = row.copy()
    changed[3] -= (gap+F(1,10**28))/S
    reject('moment endpoint just below zero',lambda:
           moments.band((changed,u,v,bmax)))
    # Anchor regression. The extra kernel at x=1/4 is positive. Evaluating
    # a right endpoint cannot change the fixed anchor in a closure.
    q = F(1,4)
    a = F('.2')
    limits = (F('.01'),F('.02'))
    _,f = moments.build(moments.NORMAL,a,0,moments.ALPHA,limits,F('.02'),True)
    anchor = 1-F('2.2')*(sum(limits)/2)**2
    expected = 8*F('.63')*a*F('.61')*q*anchor/(10+q/(1-q)+anchor/(1-anchor))
    assert f(F(1),True) == 0 and f(q,True)-f(q,False) == expected > 0
    print('PASS, anchor regression and negative controls')


if __name__=='__main__':
    main(Path(sys.argv[1]))
