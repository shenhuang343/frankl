"""Inspect numerical margins in the pinned thirteen-point prior.

This diagnostic imports the independent referee supplied inside the specified archive.
Use Python 3.11 or later with -IB and the ZIP named in upstream.md.
"""

import hashlib
import importlib.util
import io
import sys
import tempfile
import zipfile
from pathlib import Path

DIGEST = "2d8a895219478cd3812e3bf360295c00de73659a0564a5ec07084304a6c389e2"


def inspect(ref):
    # Read local variables on return. Leave every certificate entry unchanged.
    records = []
    code = ref.check_tree.__code__

    def profile(frame, event, arg):
        if event == "return" and frame.f_code is code:
            loc = frame.f_locals
            if "gap" in loc:
                given, gap = loc["tree"][2], loc["gap"]
                assert gap == loc["lower"] - loc["right"] and gap > 0
                records.append((len(records) + 1, given, gap))

    tree = ref.load(ref.D13 / "unique10_clean.json.gz")
    ctx = ref.Ctx(True)
    sys.setprofile(profile)
    try:
        ref.check_tree(tree, 3, (7,), set(ref.TRIPLES) - {7}, ctx, pure=1023 << 3)
    finally:
        sys.setprofile(None)
    bad = [entry for entry in records if entry[1] != entry[2]]
    assert len(records) == ctx.stats["leaf"] == 105
    assert len(bad) == 33 and ctx.stats["claimed_gap_match"] == 72
    assert min(g for _, _, g in records) == ctx.mingap == 14802
    print("unique_M10   105 linear leaves   72 exact matches   33 discrepancies")
    print("one-based leaf, stored gap, recomputed gap, change")
    for i, given, actual in bad:
        print(i, given, actual, actual - given, sep=", ")
    print("Minimum over all 105", ctx.mingap)
    print("Minimum over mismatches", min(t[2] for t in bad))
    # The six-point sensitivity check is described in Long's audit/audit/prior.md.
    rows = ref.load(ref.D13 / "basicmax6.json.gz")[1]
    item = [98039, "fc", 504, 4, 6]
    assert rows.count(item) == 1
    for trial, value in [(rows, 1970029), ([r for r in rows if r != item], 1087683)]:
        ctx = ref.Ctx(False)
        ref.check_tree(["linear", trial], 3, (7,), set(), ctx, pure=504)
        assert ctx.mingap == value
        print("basicmax6", len(trial), "rows, margin", value)


def main(path):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != DIGEST:
        raise ValueError("Unexpected ZIP digest")
    with tempfile.TemporaryDirectory() as tmp, zipfile.ZipFile(io.BytesIO(raw)) as arc:
        arc.extractall(tmp)
        source = Path(tmp) / "frankl-13" / "independent" / "referee_check.py"
        spec = importlib.util.spec_from_file_location("referee", source)
        referee = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(referee)
        inspect(referee)


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("Run python3 -IB rows/margins.py /path/to/frankl-13-publication.zip")
    main(Path(sys.argv[1]))
