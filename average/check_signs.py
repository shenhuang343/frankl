"""Arithmetic for the 9/5 mean criterion, using only integer comparisons."""
import json
import sys
from pathlib import Path
from fractions import Fraction as F
from functools import cache

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import projected
import projected_exact
import check_specs

# d, d', x, L, r, C for the final step
BANDS = """3 3.15 .608 8 3.87 .074
3.15 3.4 .623 8.2 3.87 .063
3.4 3.7 .639 8.55 3.87 .052
3.7 4 .655 9 3.87 .042
4 4.4 .675 9.4 4 .092
4.4 4.8 .694 10 4 .076
4.8 5.2 .713 10.5 4 .061
5.2 5.55 .728 11 4 .047
5.55 5.8 .738 11.1 4 .039
5.8 6 .747 11.6 4 .035"""
COLUMNS = """0 2.4 3.4 3.8 4 4.1 4.25 4.5 5 6 7 8 8.5 9.25 10 11"""
CAPS = {
    6: "3.8/.0296 4/.0294 4.1/.0283 4.25/.02685 4.5/.02436 5/.02065 6/.01786 7/.0157 8/.0148 8.5/.0136 9.25/.0126 10/.01145",
    4: "4.5/.0163 5/.01209 7/.01068 8/.01010 8.5/.00931 9.25/.00864 10/.00793",
    0: "3/.0068 5/.0058 7/.0053 8/.0051 8.5/.00471 9.25/.00437 10/.004"
}
RATES = [(F(12), F("3.87"), F(0)), (F(16), F(4), F(0))]


def ranges():
    return [tuple(map(F, row.split())) for row in BANDS.splitlines()]


def scores():
    for k, line in CAPS.items():
        for j, word in enumerate(line.split()):
            c, d = word.split("/")
            yield f"J{k:02d}_{j:02d}", F(k, 4), F(c), F(d)


def statements():
    """Compare the inputs in the Lean proof and the two expositions."""
    check_specs.check("increments", "signed", "RateGrid", "NewCaps", 26)
    data = (ROOT.parent/"formal"/"Frankl"/"WindowValues.lean").read_text()
    fields = []
    rates = []
    for line in data.splitlines():
        if line.startswith("lemma window"):
            nums = line.split(" : Window ")[1].split(" :=")[0]
            fields.append(tuple(F(v.strip("()")) for v in nums.split()))
        if " : Rate α " in line:
            nums = line.split(" : Rate α ")[1]
            rates.append(tuple(F(v.strip("()")) for v in nums.split()))
    assert fields == ranges()
    assert rates == RATES+[r[3:] for r in ranges()]
    for name in ["signed.md", "signed-zh.md"]:
        found = []
        for line in (ROOT/name).read_text().splitlines():
            cells = line.strip("|").split("|")
            if line.startswith("| ") and len(cells) == 6 and cells[0].strip()[0].isdigit():
                found.append(tuple(map(F, cells)))
        assert found == ranges()
    print(len(fields), "intervals", len(rates), "rates match Lean")


def tables():
    folder = ROOT/"increments"
    names = {p.stem for p in folder.glob("*.json")}
    spec = {key: tuple(json.loads((folder/(key+".json")).read_text())[0])
            for key, u, c, d in scores()}
    assert set(spec) == names
    count = 0
    for key, u, c, d in scores():
        stated = [u, 1/c, F(0), F(1), d]
        assert list(map(F, spec[key])) == stated
        m = projected.table(key, spec, folder)
        assert projected_exact.check(key, stated, folder) == m
        count += m
    print(len(names), "tables", count, "leaves")


@cache
def lower(t):
    """Compute floor(2^14 log2 t) / 2^14 by integer powers."""
    assert t > 0
    k = 2**14
    a = t.numerator**k
    b = t.denominator**k
    n = a.bit_length()-b.bit_length()
    if (a << max(0, -n)) < (b << max(0, n)):
        n -= 1
    return F(n, k)


def upper(t):
    return -lower(1/t)


def pressure(x, R):
    beta = (1-x)/x
    assert 0 < x < 1 and 1 <= R
    score = upper(R)+max(0, beta*upper(beta*R))
    return F(7, 2)-score


def signs():
    before = 3
    for d, end, x, L, r, C in ranges():
        assert before == d < end and F(1, 2) < x < 1
        before = end
        a = pressure(x, end/x)
        b = pressure(2*d/L, L) if 2*d < L else 1
        assert 4*d >= (12 if r == F("3.87") else 16)
        assert C >= 0 and r in [F("3.87"), 4]
        gap = (r-F(7, 2))*(1-x)-C*x-F(1, 10)
        assert min(a, b, gap) > 0
        print("window", d, end, "margins", a, b, gap)
    assert before == 6


def increments():
    points = list(map(F, COLUMNS.split()))
    assert points == sorted(set(points)) and points[0] == 0 and points[-1] == 11 and 6 in points
    rates = RATES+[(L,r,C) for _,_,_,L,r,C in ranges()]
    data = list(scores())+[("P",F(3, 2),F(3),F(".030")), ("Q1",F(1),F(3),F(".018"))]
    used = set()
    worst = 1
    for x, y in zip(points, points[1:]):
        fees = y*upper(1+1/y)
        names = []
        gap = 1
        for l, h, u in [(8,22,F(3,2)), (22,42,F(1)), (42,128 if x < 6 else 64,F(0))]:
            d, name = min((d, k) for k, a, c, d in data if u == a and c <= max(3, x))
            names.append(name)
            used.add(name)
            for L, r, C in rates:
                for R in (max(l, L), h):
                    assert L <= R <= h
                    margin = 1+lower(F(R))+u-fees-d*(1+y)*R/2 + C*x-r
                    gap = min(gap, margin)
        print("step", x, y, *names, "margin", gap)
        assert gap > 0
        worst = min(worst, gap)
    assert len(used) == len(data)
    print("worst", worst)


def dyadic():
    assert 5-1+F(5,8)-3 == F(13,8)
    print("height",0,"gain",F(13,8))
    for i in range(-5, 3):
        t = F(2)**i
        o = i+5
        gain = t-1-i
        for a, v in zip((8,4,2,1,F(1,2)), (6,16,22,28,28)):
            gain += F(v,100)*(3*(min(1,t*a)-1)+F(3,8)*o*max(0,min(1,2-a*t)))
        assert gain >= F(3,5)
        print("height",t, "gain",gain)
    assert 6**(5*6) <= 2**8*5**(5*6)
    assert 5*upper(F(6,5)) < F(8,5)


def totals():
    for m in [64,128,731,1024]:
        for n in (m,m+1):
            v = n**(5*n)*2**(18*n)
            w = (v.bit_length()+9)//10
            assert 2**(10*(w-1)) <= v < 2**(10*w)
            print("total",m,n,w)


if __name__ == "__main__":
    statements()
    tables()
    signs()
    increments()
    dyadic()
    totals()
    print("PASS")
