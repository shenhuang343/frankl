"""Check the deletion equivalence for arbitrary families and the increasing examples."""
from functools import cache


def require(condition):
    if not condition:
        raise ArithmeticError("failed verification")


def subsets(s):
    x = s
    while x:
        yield x
        x = (x-1) & s
    yield 0


def singles(s):
    while s:
        i = s & -s
        yield i
        s -= i


def check_all(n):
    full = (1 << n)-1
    points = list(singles(full))
    masks = [sum(1 << y for y in subsets(s)) for s in range(full+1)]
    supersets = [sum(1 << (s | y) for y in subsets(s ^ full)) for s in range(full+1)]
    total = 1 << (full+1)
    accepted = high = 0
    for family in range(total):
        rows = [x for x in range(full+1) if family >> x & 1]
        union = [0]*(full+1)
        for x in rows:
            for y in subsets(full ^ x):
                union[x | y] |= x
        shadow = {i: sum(1 << y for y, u in enumerate(union) if u & i)
                  for i in points}
        direct = all(any(6*(shadow[i] & masks[s]).bit_count() < 1 << s.bit_count()
                         for i in singles(s)) for s in range(1, full+1))

        @cache
        def remove(s):
            if not s:
                return True
            answers = set()
            for i in singles(s):
                face = [x ^ i for x in rows if x & i and x & s == x]
                count = sum(any(x & y == x for x in face) for y in subsets(s ^ i))
                if 3*count < 1 << (s.bit_count()-1):
                    answers.add(remove(s ^ i))
            require(len(answers) <= 1)
            return True in answers

        require(remove(full) == direct)
        accepted += direct
        if direct and rows and all(supersets[x] & family == supersets[x] for x in rows):
            high += 1
            require(3*len(rows) < 1 << n)
            require(all(2*sum(bool(x & i) for x in rows) >= len(rows) for i in points))
            gap_check(rows)
    print(n, total, accepted, high)


def gap_check(rows):
    m = len(rows)
    w = sum(x.bit_count() for x in rows)
    require((1 << (2*w)) > (12*m)**m)
    return m, w


def product(r, t):
    # Fill the last (2^r-1)/3 positions on the original binary interval.
    b = ((1 << r)-1)//3
    base = range((1 << r)-b, 1 << r)
    rows = {x | (y << r) for x in base for y in range(1, 1 << t)}
    m, w = gap_check(rows)
    require(m == ((1 << t)-1)*b)
    require(2*w == (r+t+2)*m+t*b)
    require(all(x | i in rows for i in singles((1 << (r+t))-1) for x in rows))
    # In an increasing family U_i consists of exactly the rows containing i.
    for s in range(1, 1 << (r+t)):
        i = s & (-s) if s < 1 << r else 1 << (s.bit_length()-1)
        require(6*sum((y | i) in rows for y in subsets(s ^ i)) < 1 << s.bit_count())
    if t >= 4:
        # Raise the additive error bound 2/t to integer powers.
        require((1 << (t*t*(b+m))) < (16*((1 << t)-1)**t)**m)
    print(r, t, m, w)


if __name__ == "__main__":
    print("n families pass increasing-nonempty-pass")
    for dim in range(1, 5):
        check_all(dim)
    print("old-points new-points rows total-size")
    for d in range(1, 5):
        for length in (1, 4):
            product(2*d, length)
    product(4, 5)
