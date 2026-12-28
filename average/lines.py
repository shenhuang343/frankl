"""Independent exact checks for the two affine lines and the limits of the recurrence."""
from fractions import Fraction as Q
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions.")


def cost(a, b, profile):
    q = max(a, 3*b)
    # Try every potentially maximizing integer parameter.
    return max((r+2)*b-Q((1 << r)*b, q) for r in range(q.bit_length()+1))-profile[b]


def lines(m):
    return max((Q(t, 2)+s)*m - c*2**t + Q(5, 4)
               for t in range(m.bit_length()+3)
               for s, c in [(2, Q(43, 48)), (Q(13, 6), Q(9, 8))])


def verify():
    assert 11**15 < 2**52 and Q(7, 15) < Q(43, 88)
    # Verify the three points of the convex-chord argument.
    for x, y in [(1, 0), (Q(11, 8), Q(43, 88)), (2, 1)]:
        assert Q(53, 48)*x + Q(x, 2)*y <= max(2*x-Q(43, 48), Q(13, 6)*x-Q(9, 8))
    assert lines(3) == 7 and lines(4) <= 10
    table = (Path(__file__).parent/"rounded.txt").read_text().splitlines()
    data = [list(map(int, line.split())) for line in table[1:]]
    assert [m for m, _, _ in data] == list(range(5, 1025))
    for m, w, _ in data:
        a = lines(m)
        assert a <= w
        u = 48*a
        assert u.denominator == 1
        # Directly compare the unrounded logarithmic and two-line bounds.
        lhs, rhs = m**(24*m)*2**(53*m+60), 2**int(u)
        assert lhs <= rhs and ((lhs == rhs) == (m.bit_count() == 1))
        if m in (5, 16, 64, 128, 256, 512, 731, 1024):
            minimal = (m**(24*m)*2**(53*m+60)).bit_length()
            print(m, (minimal+47)//48, -(-a//1), w)
    print("rounded table agrees through", data[-1][0])


def limits():
    f = [0]
    for i in range(16*2**14):
        f.append(f[-1]+i.bit_count())
    for k in range(15):
        u = 2**k
        def step(a, b):
            return cost(a*u, b*u, f)
        # Midpoint comparison at 9u, then additions from 9u to 12u to 16u.
        first = step(8, 2)/2 + step(9, 3) + step(12, 4)
        base = ((k+4)*16*u-(k+3)*8*u)//2
        assert (first-base)/(8*u) == Q(53, 48)
        second = sum(step(a, b) for a, b in [(16, 5), (21, 7), (28, 8), (36, 12), (48, 16)])
        base = ((k+6)*64*u-(k+4)*16*u)//2
        assert (second-base)/(48*u) == Q(281, 252)
    print("recurrence comparisons at fifteen scales", Q(53, 48), Q(281, 252))


if __name__ == "__main__":
    print("m logarithmic two_lines rounded")
    verify()
    limits()
