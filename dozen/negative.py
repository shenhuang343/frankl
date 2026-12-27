"""Fault injection. Run offline with Python, optionally with the C++ replay."""
from pathlib import Path
from fractions import Fraction as Q
from tempfile import TemporaryDirectory
from subprocess import run
import runpy
import sys

here = Path(__file__).resolve().parent
r = runpy.run_path(str(here/"replay.py"))
witness = r["Witness"]
lines = (here/"witnesses.txt").read_text("ascii").splitlines()
rows = [list(map(int, s.split())) for s in lines]


def regression():
    # In the first search run the last witness used Z = 3.32935137
    # at p = .46. The polynomial + exponential exceeds zero in between
    # grid points. Recompute a strict lower bound at this dyadic row.
    x = Q(23, 50)
    y = Q(17509, 32768)
    s = 1-y
    g = Q("-4.50465887")+Q("3.32900364")*s
    F = y**4
    A, B, C = map(Q, ["380.10355136", "-852.95618813", "60.07840034"])
    T, E = map(Q, ["33.04389988", "67.79803325"])
    R = (r["exponential"](g)[0]+F*(Q("1.618")*(1-x)*r["ln"](F)[0]
         -Q("0.00000001")*s*s-A-B*s)-C*(s-Q(1, 2))-Q("3.32935137")+max(0, T-E*y))
    if R <= Q("0.000000198"):
        raise RuntimeError("regression missing")
    print("PASS old upper bound fails by more than 198 e-9 at y = 17509/32768")


def reject(i, field, value, reason, target=None):
    bad = rows[i].copy()
    bad[field] = value
    try:
        if field in [1, 2] or len(bad) < 20:
            data = lines.copy()
            data[i] = " ".join(map(str, bad))
            r["verify"](data)
        else:
            w = witness(bad)
            if field >= 8:
                w.rows(w.p, w.clients[0])
            w.outer()
    except ValueError as ex:
        if reason not in str(ex):
            raise
    else:
        raise RuntimeError("fault passed Python checker")
    if target:
        with TemporaryDirectory() as dr:
            fn = Path(dr)/"fault.txt"
            data = lines.copy()
            data[i] = " ".join(map(str, bad))
            fn.write_text("\n".join(data)+"\n", "ascii")
            p = run([target, str(fn)], capture_output=True, text=True, check=False)
            if p.returncode != 1 or "Rejected at line" not in p.stderr:
                raise RuntimeError("fault passed C++ checker")
    print("Rejected", i+1 if i >= 0 else len(rows)+i+1, field, reason)


if __name__ == "__main__":
    regression()
    target = sys.argv[1] if len(sys.argv) > 1 else None
    for test in [(0, 1, 1, "frequency gap"),
                 (0, 5, -1, "score signs"),
                 (0, 7, 0, "crude diameter price"),
                 (1, 3, 1, "tangent domain"),
                 (1, 3, 330000000000, "pair tangent"),
                 (0, 10, -1, "row multipliers"),
                 (0, 4, -9000000000, "outer gap"),
                 (0, 13, -10000000000, "row test"),
                 (1, 20, 1, "test power"),
                 (-1, 13, 332935137, "row test")]:
        reject(*test, target=target)
    print("PASS ten rejections in Python"+(" and C++" if target else ""))
