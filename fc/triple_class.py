"""Recover Long's connected triple classification using the local flow criterion."""
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path

base = Path(__file__).resolve().parent
solve = run_path(str(base / "components.py"))["solve"]
check = run_path(str(base / "check_blocks.py"))["check"]


def require(b):
    if not b:
        raise ArithmeticError("triple classification check failed")


def iso(rows):
    # A row permutation together with a matching of identical columns
    # is exactly an isomorphism on the union of the rows.
    ground = set().union(*rows)
    return len(rows), min(tuple(sorted(sum(1 << j for j, e in enumerate(order) if i in e)
                                       for i in ground)) for order in permutations(rows))


def data(rows):
    labels = {x: i+1 for i, x in enumerate(sorted(set().union(*rows)))}
    return {"n": len(labels), "rows": [sorted(labels[i] for i in row) for row in rows]}


def solved(rows):
    item = data(rows)
    cert = solve(item)
    kind = check(item, cert)[0]
    return kind == "FC"


def search():
    single = [(1, 2, 3)]
    require(not solved(single))
    queue = [single]
    known = {iso(single): False}
    stats = {}
    positives = {}
    for rows in queue:
        n = len(set().union(*rows))
        count = [0, 0]
        for e in combinations(range(1, n+3), 3):
            if e in rows:
                continue
            bigger = rows+[e]
            key = iso(bigger)
            # Check each labelled extension, including relabelled duplicates.
            result = solved(bigger)
            count[result] += 1
            if key in known:
                require(known[key] == result)
                continue
            known[key] = result
            if result:
                positives[key] = bigger
            else:
                queue.append([tuple(x) for x in data(bigger)["rows"]])
        stats[iso(rows)] = count
    minimal = {}
    for key, rows in positives.items():
        if not any(solved(rows[:i]+rows[i+1:]) for i in range(len(rows))):
            minimal[key] = rows
    return stats, minimal


def parse(s):
    return [tuple(int(c, 16) for c in e) for e in s.split()]


if __name__ == "__main__":
    stats, minimal = search()
    # Compare the independently recovered lists with Tables 1 and 2 in
    # C. D. Long, Hexagon 2612.06648v2.
    table1 = ["123", "123 345", "123 345 567", "123 345 567 789",
              "123 124", "123 124 356", "123 124 356 678"]
    table2 = ["123 124 134", "123 124 125", "123 134 145", "123 134 156",
              "123 145 167", "123 124 345", "123 345 156", "127 348 569 789",
              "125 346 578 678", "123 124 356 567", "135 237 458 678",
              "123 124 356 467", "123 124 356 456", "123 345 567 789 9ab",
              "123 124 356 678 79a", "124 346 578 678 129", "123 345 567 789 19a"]
    require(set(stats) == {iso(parse(s)) for s in table1})
    require(set(minimal) == {iso(parse(s)) for s in table2})
    print("non-FC connected types", len(stats))
    print("minimal FC types", len(minimal))
    print("one-step tests", sum(map(sum, stats.values())))
    for s in table1:
        print(s, "non-FC, FC", *stats[iso(parse(s))])
