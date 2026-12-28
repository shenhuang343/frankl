// Small tests of the two-base argument. The two distinguished points
// are 0 and 1. We impose the local inequalities, without minimality.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>

#ifdef NDEBUG
#error Build with assertions enabled
#endif

namespace {
using Family = std::uint32_t;
using Count = std::uint64_t;
Family bit(int x) { return Family(1) << x; }
int first(Family f) { return std::countr_zero(f); }
int size(Family f) { return std::popcount(f); }
int join(Family P) {
    int r = 0;
    for (; P; P &= P-1) r |= first(P);
    return r;
}

int n, top;
std::array<Family,5> col;
Count families, choices, chains, uncovered, sharp, tight_size, bad_tie, nonfull;

void inspect(Family P) {
    ++families;
    const int r = size(P), j = size(P & col[0]), l = size(P & col[1]);
    if (j < 2 || 2*j >= r || j+l >= r || !(P & col[0] & ~col[1])) return;
    const int B = join(P & ~col[1]), C = join(P & ~col[0]);
    assert((P & bit(B)) && (P & bit(C)));
    assert(B != top && C != top && (B & 3) == 1 && !(C & 1));
    const bool chain = !(C & 2);
    if (chain) assert((C | B) == B);
    else if (j == 2) assert((B | C) == top);
    Family lower = P & ~col[0] & ~col[1] & ~bit(C);
    assert(size(lower) >= 2);
    for (Family t = lower; t; t &= t-1) {
        int A = first(t);
        assert(A != B && A != C && (A & B & C) == A);
    }
    for (int a = j; 2*a < r && a+l < r; ++a) {
        // Minimum possible deficit at each point, given that y wins ties.
        // For the lower-row count try instead the largest allowed deficit at z.
        const int dy = a-j, dzmax = r-1-a-l;
        const int k = dy+2;
        if (dzmax < std::max(0,a+int(l < j)-l)) continue;
        ++choices;
        chains += chain;
        uncovered += (B | C) != top;
        nonfull += !chain && (B | C) != top;
        int need = 2+dy+dzmax-int(chain);
        assert(size(lower) >= need);
        tight_size += size(lower) == need;
        for (int x = 0; x < n; ++x) {
            const int d = size(P & col[x]);
            const int delta = std::max(0,a+int(d < j)-d);
            const int b = (B >> x) & 1, c = (C >> x) & 1;
            // The weighted inequality at a unit mass on x.
            assert(k*(1+b*c) <= k*(b+c)+delta);
            if (b || c) continue;
            assert((P & col[x] & ~(col[0] & col[1])) == 0);
            assert(d < j && delta >= k);
            if (delta == k) {
                ++sharp;
                assert((P & col[x]) == (P & col[0] & ~bit(B)));
            }
            if (d >= 2 && a-d < k) ++bad_tie;
        }
    }
}

// In decreasing order each nontrivial union with an already chosen
// larger row is itself larger, so its membership has been decided.
void enumerate(int x, Family P) {
    if (x < 0) { inspect(P); return; }
    enumerate(x-1,P);
    for (Family t = P; t; t &= t-1)
        if (!(P & bit(x | first(t)))) return;
    enumerate(x-1,P | bit(x));
}
}

int main() {
    std::cout << "points families choices chains uncovered sharp lower_equality untied nonfull_forks\n";
    for (n = 2; n <= 5; ++n) {
        top = (1 << n)-1;
        col.fill(0);
        for (int x = 0; x <= top; ++x)
            for (int i = 0; i < n; ++i) if (x & (1 << i)) col[i] |= bit(x);
        families = choices = chains = uncovered = sharp = tight_size = bad_tie = nonfull = 0;
        enumerate(top-1,bit(top));
        std::cout << n << ' ' << families << ' ' << choices << ' ' << chains << ' '
                  << uncovered << ' ' << sharp << ' ' << tight_size << ' '
                  << bad_tie << ' ' << nonfull << '\n';
    }
    assert(families == 2747402 && chains && sharp && bad_tie && nonfull);
}
