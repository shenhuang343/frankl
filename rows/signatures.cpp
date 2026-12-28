// Independent small-family tests for the edge-signature arguments.
// P is any nonempty union-closed family with the ground set as top.
// Only the structural lemmas are tested. The degree hypotheses and
// minimality of an actual Frankl counterexample are not imposed.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>

#ifdef NDEBUG
#error Build with assertions enabled
#endif

namespace {
using Family = std::uint32_t;
using Total = std::uint64_t;
Family bit(int x) { return Family(1) << x; }
int first(Family f) { return std::countr_zero(f); }
int count(Family f) { return std::popcount(f); }

int n, top;
Family up[32], column[5];
Total families, marked, eligible, records, positions, list_rows, dense, passes, dense_passes;

void inspect(Family P, Family Q, int y) {
    ++marked;
    // Test that among Q-rows through y no other point is compulsory.
    Family through = Q & column[y];
    int common = top;
    for (Family b = through; b; b &= b-1) common &= first(b);
    if (common != (1 << y)) return;
    ++eligible;
    Family Y = P & column[y], J = Y & ~bit(top);
    int j = count(Y);
    assert(0 < j && j <= 16);
    Family table[32];
    int s = 0;
    for (Family b = P & ~column[y]; b; b &= b-1) {
        int a = first(b);
        Family code = up[a] & J;
        int recovered = top;
        for (Family c = code; c; c &= c-1) recovered &= first(c);
        assert((recovered & ~(1 << y)) == a);
        for (int k = 0; k < s; ++k) assert(table[k] != code);
        table[s++] = code;
    }
    assert(s + j == count(P) && s <= (1 << (j-1)));
    records += s;
    // A projected y-row must contain at least one row of Q through y.
    Family possible = 0;
    for (Family b = through; b; b &= b-1) possible |= up[first(b)];
    int fixed = top;
    for (Family b = P; b; b &= b-1) fixed &= first(b);
    Family seen = 0;
    int reserve = 0, good = 0;
    for (Family b = J; b; b &= b-1) {
        int B = first(b);
        bool ok = true;
        for (Family c = J & ~bit(B); c; c &= c-1) {
            int C = first(c), pairs = 0;
            for (int k = 0; k < s; ++k) {
                int a = (table[k] >> B) & 1, d = (table[k] >> C) & 1;
                pairs |= 1 << (a + 2*d);
            }
            if (pairs != 15) { ok = false; break; }
        }
        if (!ok) continue;
        for (Family c = J & ~bit(B); c; c &= c-1) assert((first(c) | B) == top);
        ++positions;
        ++good;
        int misses = 0;
        for (int k = 0; k < s; ++k) misses += (table[k] & bit(B)) == 0;
        reserve += std::max(0, misses-1);
        Family list = 0;
        for (int d = top ^ B; d; d &= d-1) {
            int x = first(d);
            list |= possible & ~column[x];
            assert(count(P & column[x]) == j - 1 + misses);
        }
        assert((list & seen) == 0);
        seen |= list;
        list_rows += count(list);
        for (Family q = list; q; q &= q-1) {
            int X = first(q);
            assert((B & ~fixed & ~X) == 0);
        }
    }
    if (2*s > (1 << (j-1))) {
        ++dense;
        if (good >= 2 || 2*s > (1 << (j-1)) + 4) assert(s <= j + reserve);
    }
    // Necessary conditions for a surviving projected maximum.
    if (s > j + reserve) {
        ++passes;
        if (2*s > (1 << (j-1))) ++dense_passes;
        assert(j >= 4 && 2*s <= (1 << (j-1)) + 4);
        if (j == 4) assert(s == 5 && !good);
    }
}

void visit(Family P) {
    ++families;
    Family Q = P;
    for (int x = 0; x <= top; ++x) if (!(P & bit(x))) {
        bool allowed = true;
        for (Family t = P; t; t &= t-1)
            if (!(P & bit(x | first(t)))) { allowed = false; break; }
        if (allowed) Q |= bit(x);
    }
    for (int y = 0; y < n; ++y) inspect(P, Q, y);
}

void enumerate(int r, Family old, Family needed) {
    if (r == top) { visit(old | bit(top)); return; }
    if (!(needed & bit(r))) enumerate(r+1, old, needed);
    for (Family b = old; b; b &= b-1) needed |= bit(r | first(b));
    enumerate(r+1, old | bit(r), needed);
}
}

int main() {
    std::cout << "n families marked eligible records good list_rows dense surviving dense_surviving\n";
    for (n = 1; n <= 5; ++n) {
        top = (1 << n) - 1;
        families = marked = eligible = records = positions = list_rows = dense = passes = dense_passes = 0;
        std::fill_n(up, 32, 0);
        std::fill_n(column, 5, 0);
        for (int r = 0; r <= top; ++r) {
            for (int j = 0; j < n; ++j) if (r & (1 << j)) column[j] |= bit(r);
            for (int a = 0; a <= top; ++a) if ((a | r) == r) up[a] |= bit(r);
        }
        enumerate(0, 0, bit(top));
        std::cout << n << ' ' << families << ' ' << marked << ' ' << eligible << ' ' << records
                  << ' ' << positions << ' ' << list_rows << ' ' << dense << ' ' << passes
                  << ' ' << dense_passes << '\n';
    }
    assert(families == 2747402);
}
