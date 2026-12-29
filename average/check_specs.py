"""Match the documented projected bounds to Lean and the JSON certificates."""
import json
import re
from fractions import Fraction as F
from pathlib import Path


ROOT = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Enable assertions")


def rows(file, names):
    seen = {}
    for line in (ROOT/file).read_text().splitlines():
        cells = [s.strip() for s in line.strip("|").split("|")]
        if len(cells) != 5 or cells[0] not in names:
            continue
        key, u, rule, target, count = cells
        assert key not in seen
        h, w, v = F(1, 3), F(0), F(1)
        if rule:
            assert rule[0] == rule[-1] == "$"
            if rule.startswith(r"$y\ge") and rule.endswith("h$"):
                w = F(rule[5:-2])
            elif rule.startswith(r"$y\le"):
                v = F(rule[5:-1])
            else:
                assert rule.startswith(r"$h\le")
                h = F(rule[5:-1])
        seen[key] = ([F(u), h, w, v, F(target)], int(count))
    assert set(seen) == names
    return seen


def lean(file, structure):
    text = (ROOT.parent/"formal"/"Frankl"/(file+".lean")).read_text()
    args = "N h b T" if structure == "NewCaps" else "N h y b T"
    block = text.split(f"structure {structure} ({args} : ℝ) : Prop where\n")[1].split("\n\n")[0]
    seen = {}
    for line in block.strip().splitlines():
        key, prop = line.strip().split(" : ")
        assert key not in seen
        h, w, v = F(1, 3), F(0), F(1)
        *cond, bound = prop.split(" → ")
        for term in cond:
            if term.endswith("*h ≤ y"):
                assert w == 0
                w = F(term[:-6])
            else:
                assert term.endswith("*N")
                if term.startswith("y ≤ "):
                    assert v == 1
                    v = F(term[4:-2])
                else:
                    assert term.startswith("h ≤ ") and h == F(1, 3)
                    h = F(term[4:-2])
        z = re.fullmatch(r"(?:(\d+(?:/\d+)?)\*)?b-T ≤ (\d+/\d+)\*N", bound)
        assert z, bound
        seen[key] = [F(z[1] or 1), h, w, v, F(z[2])]
    return seen


def leaves(t):
    return 1 if t[0] == 0 else leaves(t[2])+leaves(t[3])


def check(directory, article, file, structure, length):
    fields = lean(file, structure)
    names = {p.stem for p in (ROOT/directory).glob("*.json")}
    assert {k.lower() for k in names} == set(fields)
    assert len(names) == len(fields) == length
    data = rows(article+".md", names)
    assert data == rows(article+"-zh.md", names)
    for key, (params, count) in data.items():
        values, parts = json.loads((ROOT/directory/(key+".json")).read_text())
        assert params == fields[key.lower()] == list(map(F, values)), key
        assert count == sum(leaves(tree) for _, _, _, tree in parts), key
    print(article, length, "bounds", sum(n for _, n in data.values()), "leaves")


if __name__ == "__main__":
    check("projection", "quarter", "ProjectedCaps", "Caps", 19)
    print("PASS")
