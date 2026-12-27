"""Malformed data and a regression for the signed normalization term."""
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
import runpy
import subprocess
import sys

root = Path(__file__).resolve().parent
m = runpy.run_path(str(root/"replay.py"))
sizes = m["read"](root/"bands.txt")
data = m["read"](root/"cert.txt")
program = sys.argv[1] if len(sys.argv) > 1 else None


def reject(label, sizes, rows, diagnostic, trial):
    try:
        m["verify"](sizes, rows)
    except ValueError as err:
        if str(err) != diagnostic:
            raise
    else:
        raise RuntimeError("false acceptance in rational replay")
    if program:
        with TemporaryDirectory() as tmp:
            files = [Path(tmp)/name for name in ("sizes", "trials")]
            for arr, f in zip((sizes, rows), files):
                f.write_text("".join(" ".join(map(str, a))+"\n" for a in arr), "ascii")
            test = subprocess.run([program, *map(str, files)], capture_output=True, text=True)
            if test.returncode != 1 or f"Rejected at trial {trial} (" not in test.stderr:
                raise RuntimeError((label, test.stderr.strip()))
    print("Rejected", label)


def regression():
    # Found by omitting the lower scale in the proposal search. The
    # pointwise envelope passes, but its integrated price is negative.
    bad = [0, 0, 340000000000, -45511701289, 57288143250, 0,
           -20681587235, 0, 0, 31507851107, -23279355514, 53688366629,
           24204050376, 92902088779, 9596924, 80, 1, 112249254017, 0,
           90, 1, 37394740220, 0, 95, 1, 68022709780, 0, 98, 1, 41957658807, 0]
    t = m["Trial"](bad, m["check_bands"](sizes))
    t.rows()
    fee = t.Z+t.r.e*t.E-t.r.t*t.T
    if fee >= 0:
        raise RuntimeError("expected a negative integrated price")
    # Here both base scores are affine, and Gamma is negative. Check
    # every other endpoint as in the proof. Force only the price scale.
    (c, a, k), (d, b, h) = t.scores
    if k or b or h or any(j != 1 for _, j, _, _ in t.terms):
        raise RuntimeError("unexpected trial form")
    g = []
    for x in [t.p, t.q]:
        coef = m["gamma"](x)
        g.append(1+m["B"]+m["B"]*(c+a*x*(2-x))+d-t.A-t.D*x
                 -coef*t.r.l+(coef-m["w"](x))*m["log_bounds"](t.r.q1)[1])
    upper_only = min(g)-fee*t.r.q1
    both = min(g)-fee*t.q0
    if upper_only <= Q(".55") or both >= -2:
        raise RuntimeError("normalization regression")
    print("PASS one-scale trial passes rows and gives > 0.55 with upper scale alone")
    print("PASS its lower-scale test gives < -2")
    reject("upper scale alone", sizes, [bad]+data[1:], "outer gap", 1)


def change(arr, i, j, value):
    copy = arr.copy()
    copy[i] = copy[i].copy()
    copy[i][j] = value
    return copy


if __name__ == "__main__":
    regression()
    for label, row, col, value, why in [
        ("left size omitted", 2, 1, 10391, "gap in sizes"),
        ("incompatible powers", 2, 0, 3, "incompatible powers"),
        ("epsilon rounded down", 0, 4, 1, "epsilon"),
        ("small cap", 0, 3, 429000000000, "frequency cap"),
        ("large cap", 1, 3, 411000000000, "frequency cap"),
        ("missing final sizes", -1, 2, 99999999, "size endpoint"),
    ]:
        reject(label, change(sizes, row, col, value), data, why, 0)
    for label, row, col, value, why in [
        ("frequency hole", 0, 1, 1, "frequency coverage"),
        ("bad score", 0, 5, -1, "scores"),
        ("nonmonotone cross score", 0, 8, 1, "scores"),
        ("negative marking price", 0, 12, -1, "prices"),
        ("invalid hinge power", 0, 16, 3, "penalty"),
        ("negative penalty", 0, 17, -1, "penalty"),
        ("invalid outer bound", 0, 3, -500000000000, "outer gap"),
        ("invalid row", 0, 14, -10**10, "row value"),
        ("wrong moment interval", 1, 2, 402000000000, "distance range"),
    ]:
        reject(label, sizes, change(data, row, col, value), why, row+1)
    print("PASS sixteen rejections in Python"+(" and C++" if program else ""))
