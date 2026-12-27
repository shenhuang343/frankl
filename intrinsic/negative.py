"""Fault-inject the published tree and exercise the independent verifier."""
from pathlib import Path
from io import StringIO
from replay import walk, unit


def check(data, label):
    try:
        stream = StringIO(data)
        walk(stream, 38196*unit//100000, unit//2, 0, unit//4, 0)
    except (ValueError, StopIteration):
        print(f"Rejected: {label}")
    else:
        raise ArithmeticError(f"accepted bad tree: {label}")


if __name__ == "__main__":
    rows = Path(__file__).with_name("tree.txt").read_text(encoding="ascii").splitlines()
    i = next(j for j, token in enumerate(rows) if token.isdigit())
    check("\n".join(rows[:i]), "missing subtree")
    for tag, desc in [("0", "zero scale"), ("1", "positive but inadequate scale"),
                      (str(unit-1), "excessive scale")]:
        test = rows.copy()
        test[i] = tag
        check("\n".join(test), desc)
    test = rows.copy()
    test[0] = "c" if rows[0] == "u" else "u"
    check("\n".join(test), "interchanged first split")
    print("PASS")
