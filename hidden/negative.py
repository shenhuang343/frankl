"""Fault injection on the public proof trees and on local inequalities."""
from pathlib import Path
import runpy
from fractions import Fraction as F


source = Path(__file__).with_name("tree.txt")
module = runpy.run_path(str(source.with_name("replay.py")))
replay, trial = module["replay"], module["trial"]


def reject(tag, check):
    try:
        check()
    except (ValueError, StopIteration) as err:
        print("Rejected", tag, str(err) or "incomplete tree")
        return
    raise RuntimeError("bad certificate accepted")


def tail_regression():
    # The original handwritten tail used denominator alpha even when
    # P - alpha = -1/(2L). Use D0 >= 0 to bound the true product below.
    alpha = F(701604297, 1735355000)
    old = -1/(2*alpha)+F(".00002")
    correct = max(-1/(2*alpha), -1/(2*(1-alpha)))
    if correct-old <= F(".39"):
        raise ValueError("failed to recover the signed denominator error")
    print("PASS incorrect single denominator fails by more than 0.39")


if __name__ == "__main__":
    tail_regression()
    tree = source.read_text("ascii").splitlines()
    idx = next(i for i, r in enumerate(tree) if r[0].isdigit())
    reject("premature end", lambda: replay(iter(tree[:idx])))
    for title, new in [
        ("invalid pruning", "x"),
        ("zero exponential", "0 0 0 1000000 0 0"),
        ("two legal constant tests", "1000000 0 0 1000000 0 0"),
    ]:
        data = tree.copy()
        data[idx] = new
        reject(title, lambda: replay(iter(data)))
    fake = tree.copy()
    fake[0] = "L" if fake[0] == "s" else "s"
    reject("reversed split", lambda: replay(iter(fake)))
    for name, values in [
        ("incorrect derivative", [3000000, 0, 210000]),
        ("unpaid variance", [20000000, 0, 600000]),
        ("scaled without cubic", [20000000, 0, -1]),
        ("insufficient cubic", [20000000, 10000, -1]),
    ]:
        reject(name, lambda: trial(values, 0, F(".41"), F(".42"), F(".45"), F(".03")))
    print("PASS")
