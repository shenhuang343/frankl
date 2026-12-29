"""Check the eight projected estimates, the two texts and the endpoint arithmetic."""
import sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import projected
import projected_exact
import check_specs

if not __debug__:
    raise RuntimeError("Enable assertions")


SPEC = {
    "P11": ("11/5","1/3","0","1/9",".100"),
    "P21": ("21/10","1/3",".12","1",".078"),
    "A20": ("2","1/3",".12","1",".060"),
    "A18": ("1.8","1/3","0","1",".0505"),
    "B18": ("1.8","1/3",".12","1",".0365"),
    "C18": ("1.8","1/3",".14","1",".0260"),
    "Y28": ("2.8","1/3","0",".21",".2255"),
    "Z28": ("2.8","1/3","0",".24",".252"),
}


def tables():
    folder = ROOT/"endpoints"
    names = {p.stem for p in folder.glob("*.json")}
    data = check_specs.rows("endpoint.md", names)
    assert data == check_specs.rows("endpoint-zh.md", names)
    fields = check_specs.lean("DenseScores", "Plan")
    small = (ROOT.parent/"formal"/"Frankl"/"DenseEdge.lean").read_text()
    assert ("9*#(FullRows.inside V B) ≤ 2^#V →\n"
            "      11/5*(#B:ℝ) - surplus V B ≤ 1/10*2^#V") in small
    fields["p11"] = [F(11, 5), F(1, 3), F(0), F(1, 9), F(1, 10)]
    assert set(SPEC) == names and {k.lower() for k in names} == set(fields)
    count = 0
    for key in SPEC:
        spec, leaves = data[key]
        assert spec == fields[key.lower()] == list(map(F, SPEC[key]))
        assert projected.table(key, SPEC, folder) == leaves
        assert projected_exact.check(key, fields[key.lower()], folder) == leaves
        count += leaves
    assert count == 370
    print(len(SPEC), "bounds", count, "leaves")


def lines():
    C = F(709, 200)
    assert 16**87 <= 5**87*2**146 and F(28, 15)+F(146, 87) < C
    endpoints = [(3, 19, 12), (F(16, 5), None, None), (F(37, 10), 100, 53),
                 (F(39, 10), 53, 27), (F(83, 20), 232, 113), (5, 65, 28)]
    bounds = [(4, F(2, 3)), (F(16, 5), F(5, 12)), (F("3.1"), F(".389")),
              (3, F(109, 300)), (F("2.8"), F(".3151"))]
    for j, (L, D) in enumerate(bounds):
        for R, n, d in endpoints[j:j+2]:
            if n is None:
                assert L-D*R == F(28, 15)
                print(L, R, "exact contact")
            else:
                assert 2**n <= R**d
                margin = F(n, d)+L-D*R-C
                assert margin >= 0
                print(L, R, "margin", margin)
    for m in range(10, 20):
        w = max(4*m-5, (9*m-21)//2)
        assert (16*m)**(15*m)*2**(28*m) < 5**(15*m)*2**(30*w)
        print("six points", m, w)


if __name__ == "__main__":
    tables()
    lines()
    print("PASS")
