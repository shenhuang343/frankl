"""Rational targets, fixed separately from the compressed witnesses."""
from fractions import Fraction as F
from projection.data import THIRD, Claim, CLAIMS as EARLIER
from multiple.data import TABLE, AUX

CLAIMS = {}
# These nine entries have direct Lean proofs in Frankl.SectionCaps.
ANALYTIC = {
    'D63': (6,F(3,10),THIRD,F(371,960)),
    'D72': (7,F(27,100),THIRD,F(243,400)),
    'D73': (7,F(3,10),THIRD,F(163,240)),
    'D82': (8,F(27,100),THIRD,F(697,800)),
    'D83': (8,F(3,10),THIRD,F(47,48)),
    'D6B': (6,THIRD,F(3,10),F(85,192)),
    'D7B': (7,THIRD,F(1,4),F(47,64)),
    'D7C': (7,F(3,10),F(1,4),F(127,192)),
    'D7D': (7,THIRD,F(3,10),F(361,480)),
}


def specify(key, s, cap, low=0, high=THIRD, floors=(), source=0, demand=0, limit=THIRD):
    low,high,cap,demand,limit = map(F,(low,high,cap,demand,limit))
    floors = tuple((v,F(u)) for v,u in floors)
    assert all(key not in obj for obj in (TABLE,AUX,EARLIER,CLAIMS,ANALYTIC))
    assert 1<=s<=8 and 0<=low<high<=THIRD and cap>0
    assert all(type(v) is int and 0<=v<=7-s and 0<=t<THIRD for v,t in floors)
    assert (source==demand==0) or (s<source<=7 and 0<demand<=THIRD)
    assert 0<limit<=THIRD
    CLAIMS[key] = Claim(s,cap,low,high,floors,source,demand,limit)


# Local claims
specify('S101',1,'.0218',0,'.3', floors=[(3,'.27')])
specify('S102',1,'.02365',0,'.3', floors=[(5,'.3')])
specify('S103',1,'.02517',0,'.3')
specify('S201',2,'.00112', floors=[(2,'.32'),(3,'7/32')], source=6, demand='7/32')
specify('S202',2,'.00295', floors=[(3,'.3')], source=6, demand='15/64')
specify('S203',2,'.0038', floors=[(2,'.32')])
specify('S204',2,'.00386', floors=[(3,'15/64'),(4,'5/16')], source=6, demand='15/64')
specify('S205',2,'.00397', floors=[(2,'.3')])
specify('S206',2,'.00402', floors=[(3,'7/32'),(4,'5/16')], source=6, demand='7/32')
specify('S207',2,'.00414', floors=[(3,'7/32'),(4,'.3')], source=6, demand='7/32')
specify('S208',2,'.00443', floors=[(4,'5/16')], source=7, demand='1/4')
specify('S209',2,'.0049', floors=[(3,'31/128'),(5,'.3')], source=6, demand='31/128')
specify('S210',2,'.00497', floors=[(3,'7/32'),(5,'.3')], source=6, demand='7/32')
specify('S211',2,'.0057', floors=[(5,'.3')])
specify('S212',2,'.0076')
specify('S301',3,'.00589', floors=[(2,'.3')], source=6, demand='15/64')
specify('S302',3,'.0068', floors=[(1,'.32'),(2,'5/32')], source=6, demand='5/32')
specify('S303',3,'.0068', floors=[(1,'.27'),(2,'7/32'),(3,'5/16')], source=6, demand='7/32')
specify('S304',3,'.00735', floors=[(2,'15/64'),(3,'5/16')], source=6, demand='15/64')
specify('S305',3,'.00858', floors=[(1,'.32')])
specify('S306',3,'.0091', floors=[(2,'7/32'),(3,'.27')], source=6, demand='7/32')
specify('S307',3,'.00948', floors=[(2,'15/64'),(4,'.3')], source=6, demand='15/64')
specify('S308',3,'.01015', floors=[(2,'7/32')], source=6, demand='7/32')
specify('S309',3,'.0104', floors=[(3,'.3')], source=7, demand='1/4')
specify('S310',3,'.01098', floors=[(2,'3/16')], source=6, demand='3/16')
specify('S311',3,'.01126', floors=[(2,'.27')], source=6, demand='1/8')
specify('S312',3,'.01138', floors=[(3,'.3')])
specify('S313',3,'.01293', floors=[(4,'.27')])
specify('S401',4,'.0015', floors=[(0,'5/32')], source=5, demand='5/32')
specify('S402',4,'.00419', floors=[(1,'.3')], source=6, demand='15/64')
specify('S403',4,'.00593', floors=[(1,'31/128'),(2,'5/16')], source=6, demand='31/128')
specify('S404',4,'.00645', floors=[(1,'7/32'),(2,'.3')], source=6, demand='7/32')
specify('S405',4,'.00765', floors=[(0,'3/32')], source=5, demand='3/32')
specify('S406',4,'.0083', floors=[(1,'31/128'),(3,'.3')], source=6, demand='31/128')
specify('S407',4,'.00892', floors=[(1,'15/64')], source=6, demand='15/64')
specify('S408',4,'.00951', floors=[(1,'3/16'),(2,'.3')], source=6, demand='3/16')
specify('S409',4,'.01263', floors=[(0,'.27'),(1,'5/32'),(2,'5/16')], source=6, demand='5/32')
specify('S410',4,'.01339', floors=[(1,'3/16')], source=6, demand='3/16')
specify('S411',4,'.0143', floors=[(1,'5/32'),(2,'.3')], source=6, demand='5/32')
specify('S412',4,'.01444', floors=[(1,'.27')], source=6, demand='1/8')
specify('S413',4,'.0157', floors=[(1,'5/32'),(3,'.3')], source=6, demand='5/32')
specify('S414',4,'.01608', floors=[(1,'.27')], source=6, demand='3/32')
specify('S415',4,'.01885', floors=[(1,'3/32'),(3,'.3')], source=6, demand='3/32')
specify('S416',4,'.0211', floors=[(3,'.27')])
specify('S501',5,'.08697',0,'.27', floors=[(0,'.27')], limit='5/32')
specify('S502',5,'.1018',0,'.3', floors=[(0,'.3')], limit='5/32')
specify('S503',5,'.12667', limit='3/32')
specify('S601',6,'.268',0,'.27', limit='5/32')
specify('S602',6,'.2845','.27','.3', limit='3/32')
specify('S603',6,'.3265',0,'.27', floors=[(0,'5/16')], limit='15/64')
specify('S604',6,'.335',0,'.27', limit='31/128')
specify('S605',6,'.3354','.3',THIRD, limit='3/32')
specify('S606',6,'.357','.3',THIRD, limit='5/32')
specify('S607',6,'.416','.3',THIRD, limit='15/64')
