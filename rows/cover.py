"""All labelled base families on two through four points and two local examples."""
from itertools import combinations, chain
from collections import Counter


def subsets(s):
    return chain.from_iterable(combinations(s,k) for k in range(len(s)+1))


def closed(P):
    return all(u | v in P for u, v in combinations(P,2))


def maximum(P):
    return next(X for X in P if all(Y <= X for Y in P))


def test(n):
    M = frozenset(range(n))
    other = [frozenset(s) for s in subsets(M) if len(s) < n]
    c = Counter()
    for sub in subsets(other):
        P = list(sub)+[M]
        if not closed(P):
            continue
        c['families'] += 1
        r = len(P)
        j = [sum(x in A for A in P) for x in M]
        if j[0] < 2 or not any(0 in A and 1 not in A for A in P):
            continue
        for a in range(j[0],(r+1)//2):
            mind = [max(0,a+int(t < j[0])-t) for t in j]
            if a + j[1]+mind[1] >= r:
                continue
            c['choices'] += 1
            B,C = (maximum([A for A in P if x not in A]) for x in (1,0))
            K = [A for A in P if A < B and A < C]
            assert len({B,C,M}) == 3 and 0 in B-C and len(K) >= 2
            c['chains'] += C < B
            c['uncovered'] += B|C != M
            c['nonfull_forks'] += not C < B and B|C != M
            for dz in range(mind[1],r-a-j[1]):
                need = 2+mind[0]+dz-(1 not in C)
                assert len(K) >= need
                if dz == r-a-j[1]-1:
                    c['lower_equality'] += len(K) == need
            for x in M-(B|C):
                assert mind[x] >= 2+mind[0]
                c['sharp'] += mind[x] == 2+mind[0]
                c['untied'] += j[x] >= 2 and a-j[x] < 2+mind[0]
            for A,L in combinations(K,2):
                for x in M:
                    assert 2*(int(x in B)+int(x in C))+mind[x] >= 2+(x in A)+(x in L)
    keys = "families choices chains uncovered sharp lower_equality untied nonfull_forks"
    print(n, *(c[k] for k in keys.split()))


def examples():
    # Data local to the cover argument. Deficits are labels, not degrees
    # derived from a putative counterexample.
    def system(L, deficit):
        M = frozenset(L[-1]+'ab')
        P = [frozenset(x+'ab') for x in L]
        Q = [frozenset(x+extra) for x in L for extra in ('','a','b','ab')]
        assert closed(P) and closed(Q) and all(X | A in P for X in Q for A in P)
        j = {x: sum(x in A for A in P) for x in M}
        alpha = {x: j[x]+deficit.get(x,0) for x in M}
        a = min(alpha.values())
        peaks = {x for x in M if alpha[x] == a}
        def pair(y,z):
            assert y in peaks and 2 <= j[y] <= a and 2*a < len(P)
            assert alpha[z]+a < len(P)
            singles = [X for X in Q if X not in P and y in X]
            assert len(singles) >= len(P)-a-j[y] and any(z not in X for X in singles)
            B,C = (maximum([X for X in Q if x not in X]) for x in (z,y))
            assert B in P and C in P and len([A for A in P if A < B and A < C]) >= 2
            return B,C,M-(B|C)
        return peaks, j, pair

    peaks,j,pair = system(['','u','v','uv','uvw','uvwy','uvwyx','uvwyxh'],
                          {'x':1,'h':3})
    assert peaks == {'x','y'} and j['y'] == 3 and j['x'] == 2
    B,C,miss = pair('y','x')
    assert C < B and miss == {'x','h'}
    B,C,miss = pair('x','h')
    assert C < B and miss == {'h'}
    print('tie before and after', 'hx', 'h')
    peaks,j,pair = system(['','u','v','uv','uvy','uvz','uvyz','uvyzx'], {'x':3})
    assert peaks == {'y','z'} and j['y'] == j['z'] == 3
    B,C,miss = pair('y','z')
    assert B-C and C-B and miss == {'x'}
    print('incomparable, missed', 'x')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for n in (2,3,4):
        test(n)
    examples()
