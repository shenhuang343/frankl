"""Compare the v1 preprint tables with exact arithmetic from levels.py."""
from contextlib import redirect_stdout
from fractions import Fraction as Q
import io
from pathlib import Path
import re
import runpy

base = Path(__file__).resolve().parent
model = runpy.run_path(str(base / "levels.py"))
check = model["check"]
with redirect_stdout(io.StringIO()):
    for function in ("mixtures","coefficients","end_cases","examples","articles"):
        model[function]()
data = model["TABLES"]
source = (base.parent/"docs/frankl-average-v1.tex").read_text(encoding="utf-8")
tables = re.findall(r"\\begin\{tabular\}\{.*?\}\n(.*?)\\end\{tabular\}",source,re.S)
check(len(tables)==4)


def rows(table):
    s = re.sub(r"\\(?:midrule|toprule|bottomrule)|\$", "", table)
    return [[w.strip() for w in line.split("&")] for line in s.split(r"\\") if line.strip()][1:]


mixtures = []
for row in rows(tables[0]):
    check(len(row)==5)
    if row[0]:
        mixtures.append(row[:4]+[""])
    else:
        check(row[:4]==[""]*4)
    mixtures[-1][-1] += " "+row[4].replace("\\ ", " ")
check(len(mixtures)==13)
for original,printed in zip(data[:13],mixtures):
    name,ell,u,d,psi,terms,minimum = original
    label = str(ell)+name[-1]
    check(printed[:4]==[r"\comb{"+label+"}",str(u),str(d),str(minimum)])
    check(printed[4].split()==terms.split())
check(len(rows(tables[1]))==5)
digits = [[int(x) for x in row[1:]] for row in rows(tables[1])]
check(all(len(row)==8 for row in digits))
check([list(row) for row in zip(*digits)]==[row[1:] for row in data[13:21]])
for t,part in ((2, data[21:24]), (3, data[24:26])):
    check(rows(tables[t])==[list(map(str,row)) for row in part])

# Check the example in the last paragraph of the class calculation.
ell,r,s,psi,terms = model["CASES"]["twoC"]
values = []
for weight,t,e,l,u in terms:
    t,e,l,u = map(model["reciprocal"],(t,e,l,u))
    cap = lambda x: min(1,x*3)
    values.append(ell-3*cap(t)+cap(e)+Q(4,3)*min(1,max(0,3*t-1))
                  +2*(cap(u)-cap(l))-Q(9,2)*(u-l))
check(values == [Q(4,3),Q(4,3)+Q(3,16),Q(2,3)+Q(3,16),Q(1,2)])
weights = [row[0] for row in terms]
value = sum(w*v for w,v in zip(weights,values))/sum(weights)
check(value==Q(659,672) and psi*9-value==Q(2297,84000))
check(r"\frac43,\qquad \frac43+\frac3{16},\qquad" in source)
check(r"\frac23+\frac3{16},\qquad \frac12" in source)
check("126/125-659/672=2297/84000" in source)
for m in [731,732]:
    check(str(model["threshold"](m,5,16)) in source)
print("All four tables, the 2C calculation and the 731-row thresholds agree.")
