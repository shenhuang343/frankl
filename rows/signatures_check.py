"""All possible record families on at most four positions, including the empty family."""
from itertools import combinations, product
from collections import Counter


def project(family, coords):
    return {tuple(row[i] for i in coords) for row in family}


def check(d):
    vertices = tuple(range(d))
    words = list(product((0, 1), repeat=d))
    counts = Counter()
    largest = 0
    for size in range(len(words)+1):
        for family in combinations(words, size):
            counts['all'] += 1
            blocked = set()
            for pair in combinations(vertices, 2):
                if len(project(family, pair)) < 4:
                    blocked.update(pair)
            active = set(vertices) - blocked
            p = len(project(family, sorted(blocked)))
            g = len(active)
            assert len(blocked) != 1
            assert 2*p <= 2**len(blocked) + 2
            if blocked and 2*p == 2**len(blocked) + 2:
                counts['equality'] += 1
            assert size <= 2**g * p
            missing = [sum(row[i] == 0 for row in family) for i in active]
            assert 2*size <= sum(missing) + (g+2)*p
            reserve = sum(max(0, n-1) for n in missing)
            if 2*size > 2**d:
                counts['above'] += 1
                if g >= 2:
                    assert size <= d+1+reserve
                if 2*size > 2**d+4:
                    assert g >= 2
            if size > d+1+reserve:
                counts['survive'] += 1
                largest = max(largest, size)
                assert d >= 3
                assert 2*size <= 2**d+4
                if d == 3:
                    assert size == 5 and not active
    assert counts['all'] == 2**(2**d)
    # Sharpness for the no-universal-position bound.
    if d >= 2:
        star = [r for r in words if not r[0] or not any(r[1:])]
        assert len(star) == 2**(d-1)+1
        assert all(len(project(star, (0, i))) == 3 for i in range(1, d))
    print(d, counts['all'], counts['equality'], counts['above'], counts['survive'], largest)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("d families exterior_equality above_half surviving largest_surviving")
    for d in range(5):
        check(d)
