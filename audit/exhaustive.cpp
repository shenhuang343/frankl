// Independent finite checks of the geometric arguments. No external libraries.
// C++20, e.g. g++ -O3 -std=c++20 exhaustive.cpp -o /tmp/check && /tmp/check
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <source_location>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using Int = std::int64_t;
using std::popcount;
constexpr Mask bit(int i) { return Mask(1) << i; }
constexpr Mask full(int n) { return n == 64 ? ~Mask(0) : bit(n)-1; }
inline void check(bool ok, std::source_location loc = std::source_location::current()) {
    if (!ok) throw std::logic_error("failed exact test at line " + std::to_string(loc.line()));
}
template<class F> inline void each(Mask x, F f) {
    while (x) {
        int i = std::countr_zero(x);
        f(i);
        x &= x-1;
    }
}
int edges[65];
Mask contains[6], below[64];

// All downsets split uniquely into a lower face and a contained upper face.
void downsets() {
    const int counts[] = {2,3,6,20,168,7581,7828354};
    std::vector<Mask> faces = {0,1};
    for (int d = 1; d <= 6; ++d) {
        int n = 1 << d, visited = 0;
        std::vector<Mask> next;
        for (auto a : faces) for (auto b : faces) {
            if ((b & ~a) != 0) continue;
            auto k = a | (b << (n/2));
            if (d < 6) next.push_back(k);
            ++visited;
            int boundary = 0, size = popcount(k);
            Mask some = 0, two = 0;
            for (int i = 0; i < d; ++i) {
                Mask missing = k & ~contains[i] & ~(k >> (1<<i));
                boundary += popcount(missing);
                two |= some & missing;
                some |= missing;
            }
            const int deficit = boundary - (d*size - 2*edges[size]);
            const int zero = popcount(k & ~some);
            const int shortfall = zero + popcount(k & ~two);
            const int loss1 = std::max(0, 2*size-n);
            const int loss2 = loss1 + std::max(0, 2*size-n/2);
            check(deficit >= 0 && zero <= deficit + loss1);
            check(shortfall <= deficit + loss2);
            if (2*size <= n && deficit == 0) check(zero == 0);
        }
        check(visited == counts[d]);
        std::cout << d << " bits: " << visited << " downsets\n";
        faces.swap(next);
    }
}

// Families, points of the cube, and coordinates are represented separately.
// All generator weights use the common denominator lcm(1,...,32).
struct Families {
    static constexpr int limit = 32;
    int d, n;
    Int den = 1, count = 0, ties = 0, arrows = 0, cuts = 0, sections = 0;
    Mask all, super[limit], allowed[limit][limit]{};
    explicit Families(int dim) : d(dim), n(1<<d), all(full(n)) {
        for (int x = 0; x < n; ++x) {
            den = std::lcm(den, Int(x+1));
            super[x] = 0;
            for (int y = 0; y < n; ++y)
                if ((x&y) == x) super[x] |= bit(y);
        }
        // allowed[x][z] is the set of later y with x & y = z.
        for (int x = 0; x < n; ++x)
            for (int y = x+1; y < n; ++y) allowed[x][x&y] |= bit(y);
    }

    Mask down(Mask fam) const {
        Mask k = 0;
        each(fam,[&](int x){ k |= below[x]; });
        return k;
    }
    // Return the section in the original coordinates, with the prefix removed.
    Mask tail(Mask fam, int prefix, int i) const {
        Mask e = 0;
        each(fam & super[prefix] & ~contains[i], [&](int x){ e |= bit(x^prefix); });
        return e;
    }
    // Check the equivalence used to force an omitted bit, on every generator
    // of each greedily chosen section, before using any analytic bound.
    bool complete(Mask fam, bool nonnegative, bool positive) {
        int prefix = 0;
        for (int t = 0; t < d; ++t) {
            int cap = n >> (t+1), smallest = cap+1, pick = -1;
            Mask shadows[5] = {}, e = 0;
            for (int i = 0; i < d; ++i) if (!(prefix & (1<<i))) {
                Mask rows = tail(fam,prefix,i);
                shadows[i] = down(rows);
                if (popcount(shadows[i]) < smallest) {
                    smallest = popcount(shadows[i]); pick = i; e = rows;
                }
            }
            check(pick >= 0);
            if (3*smallest >= cap) {
                check(!positive);
                if (nonnegative) {
                    for (int i = 0; i < d; ++i) if (!(prefix & (1<<i)))
                        check(2*popcount(fam & contains[i]) == popcount(fam));
                }
                return false;
            }
            ++sections;
            check(!e || (e&1));
            if (t+2 >= d) check(e == 0);
            const int newPrefix = prefix | (1<<pick);
            for (int i = 0; i < d; ++i) if (!(newPrefix & (1<<i))) {
                const Mask face = shadows[i] & ~contains[pick];
                check(2*popcount(face) >= smallest);
                // On the section shadow there exists a section row omitting i
                // over y exactly when the current zero face contains y.
                check((shadows[pick] & ~contains[i] & face) == down(e & ~contains[i]));
                const Mask one = down(tail(fam,newPrefix,i));
                check(popcount(one) <= popcount(face));
            }
            prefix = newPrefix;
        }
        return true;
    }

    void examine(Mask fam) {
        ++count;
        int m = popcount(fam);
        Mask k = down(fam);
        int close[limit]{}, size[limit]{};
        each(k,[&](int y) {
            int x = n-1;
            each(fam & super[y],[&](int a){ x &= a; });
            check((fam & bit(x)) && ((x&y)==y));
            close[y] = x;
            ++size[x];
        });
        bool nonnegative = true, positive = true;
        for (int i = 0; i < d; ++i) {
            int sign = 2*popcount(fam & contains[i])-m;
            nonnegative &= sign >= 0;
            positive &= sign > 0;
            int last = -1, lost[limit] = {}, termCount = 0;
            int destinations[limit] = {}, lengths[limit] = {};
            Int boundary = 0, omitted = 0;
            const int b = 1<<i;
            each(k & ~contains[i], [&](int y) {
                int x = close[y];
                Int v = den/size[x];
                if (x&b) omitted += v;
                if (!(k & bit(y+b))) {
                    boundary += v;
                    return;
                }
                int z = close[y+b];
                check((z&x)==x && size[z] >= size[x]);
                boundary += v - den/size[z];
                if (z==x) return;
                int h = popcount(unsigned(z & ~(x|b)));
                lost[z] += h;
                destinations[termCount] = z;
                lengths[termCount++] = size[x];
                last = std::max(last,size[z]);
                ++arrows;
            });
            check(2*omitted-boundary == den*sign);
            // Directly sum individual cube edges by destination. Multiply by
            // ell*den for the cut 1/ell. The last cut also gives lambda=0.
            for (int ell = 1; ell <= last; ++ell) {
                Int available[limit] = {};
                for (int u = 0; u < termCount; ++u) {
                    int z = destinations[u], a = lengths[u], r = size[z];
                    if (r >= 2*ell) continue;
                    available[z] += (den/a)*std::max(0,ell-a)
                                  - (den/r)*std::max(0,ell-r);
                }
                each(fam & contains[i],[&](int z) {
                    int r = size[z];
                    if (r >= 2*ell || !lost[z]) return;
                    ++cuts;
                    check(available[z] >= (den/r)*(2*lost[z])*std::min(ell,2*ell-r));
                });
            }
        }
        // With bottom present this is the complemented formulation.
        if (fam & 1) {
            bool chosen = complete(fam,nonnegative,positive);
            // In dimension three the bottom/top pair has zero signs and
            // a complete order. A dimension hypothesis matters here.
            if (d == 3 && fam == (bit(0) | bit(7)))
                check(chosen && nonnegative && !positive);
            if (nonnegative) {
                check(!positive && (fam & bit(n-1)));
                int blocks = 0;
                for (int i = 0; i < d; ++i) {
                    check(2*popcount(fam & contains[i]) == m);
                    bool fresh = true;
                    for (int j = 0; j < i; ++j)
                        if ((fam & contains[j]) == (fam & contains[i])) fresh=false;
                    blocks += fresh;
                }
                check(m == (1<<blocks));
                ++ties;
            }
        }
    }
    // Increasing row order. An intersection with a new row is never later
    // than the earlier row, so its membership has already been decided.
    void visit(Mask fam, Mask candidates) {
        each(candidates, [&](int x) {
            Mask more = fam | bit(x), later = 0;
            each(more & below[x], [&](int z){ later |= allowed[x][z]; });
            examine(more);
            if (later & candidates) visit(more,later & candidates);
        });
    }
    void run() {
        const int known[] = {0,3,13,121,4959,2771103};
        const int bell[] = {1,1,2,5,15,52};
        visit(0,all);
        check(count == known[d] && ties == bell[d]);
        std::cout << d << " bits: " << count << " intersection-closed families, "
                  << ties << " balanced, " << arrows << " generator transitions, "
                  << cuts << " nonzero transfer tests, " << sections << " chosen sections\n";
    }
};

int main() {
    for (int x = 0; x < 64; ++x) {
        edges[x+1] = edges[x]+popcount(unsigned(x));
        for (int i = 0; i < 6; ++i) if ((x>>i)&1) contains[i] |= bit(x);
        for (int y = 0; y < 64; ++y) if ((x&y)==y) below[x] |= bit(y);
    }
    downsets();
    for (int d=1; d<=5; ++d) Families(d).run();
    std::cout << "PASS\n";
}
