"""Optional cross-check with the interval routine in Long's source archive.

Obtain the source ZIP from https://hexagonmath.org/src/2612.08301v2
and pass its local path as the single argument. This script executes
the pinned third-party Python source. Review it before running.
"""
import hashlib
import json
import sys
import zipfile
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify import SPEC
from check_sections import ROOT, check

ZIP = "a28bd3995151f159d7c23c34dd2d8a5191912b23f199c7e35b155c8f1762d5bc"
SOURCE = "ad5e296df8b40ddd62abd05b7bcd165f5d9f11795c45c0444a39c6c2f8da4608"


def main(path):
    check(hashlib.sha256(path.read_bytes()).hexdigest() == ZIP, "source ZIP mismatch")
    with zipfile.ZipFile(path) as archive:
        source = archive.read("anc/check.py")
    check(hashlib.sha256(source).hexdigest() == SOURCE, "upstream code mismatch")
    upstream = {"__name__": "long_check"}
    exec(compile(source, "anc/check.py", "exec"), upstream)
    total = 0
    for name, spec in SPEC.items():
        params, pieces = json.loads((ROOT/"sections"/(name+".json")).read_text())
        a, lo, end, inherited, cap = map(Q, spec)
        check(list(map(Q, params)) == list(map(Q, spec)))
        leaves = 0
        for endpoint, depth, limit, tree in pieces:
            hi = Q(endpoint)
            check(lo < hi <= end)
            values = upstream["interval"](a, max(lo, inherited), hi, depth, limit, tree)
            check(max(values) < cap)
            leaves += len(values)
            lo = hi
        check(lo == end)
        print("PASS", name, leaves, "leaves")
        total += leaves
    check(total == 930)
    print("PASS", total, "leaves using Long's interval routine")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
