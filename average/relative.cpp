// Exhaustive checks for the union image and integer rank inequalities.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>

using Bits = std::uint64_t;

void demand(bool condition) {
    if (!condition) throw std::logic_error("check failed");
}
constexpr Bits bit(int position) { return Bits{1} << position; }

class Cube {
    int n, size;
    Bits all;
    std::array<Bits, 5> lower{};
    std::array<int, 33> cost{};
    int families = 0, cone_equal = 0, rank_equal = 0;

    Bits cone(Bits p) const {
        for (int j = 0; j < n; ++j) p |= (p & lower[j]) << (1 << j);
        return p;
    }

    // All rows larger than the candidate x have been decided.
    // q is the set of shifts preserving every row included so far.
    void grow(int x, Bits p, Bits q, int e, int w) {
        if (x < 0) {
            if (!e) return;
            demand((p & q) == p);
            ++families;
            int a = std::popcount(q);
            int u = std::popcount(cone(p));
            int r = std::bit_width(unsigned(a - 1));
            int s = e * size - a * u;
            int t = (w + cost[e]) * a - e * ((r+1)*a - (1 << r));
            demand(s >= 0 && t >= 0);
            cone_equal += (s == 0);
            rank_equal += (t == 0);
            return;
        }
        grow(x-1, p, q, e, w);
        if (!(q & bit(x))) return;
        p |= bit(x);
        for (Bits left = q; left; left &= left - 1) {
            int y = std::countr_zero(left);
            if (!(p & bit(x | y))) q ^= bit(y);
        }
        grow(x-1, p, q, e+1, w+std::popcount(unsigned(x)));
    }

public:
    explicit Cube(int dim) : n(dim), size(1 << dim), all(bit(size) - 1) {
        for (int i = 0; i < size; ++i) {
            for (int j = 0; j < n; ++j)
                if (!(i & (1 << j))) lower[j] |= bit(i);
            cost[i+1] = cost[i] + std::popcount(unsigned(i));
        }
    }

    void products() const {
        int pairs = 0, tight = 0;
        for (Bits b = 0; b <= all; ++b) {
            std::array<Bits, 8> row{};
            Bits u = 0;
            for (int x = 0; x < size; ++x) {
                for (int y = 0; y < size; ++y) {
                    if (b & bit(y)) row[x] |= bit(x | y);
                }
                u |= row[x];
            }
            demand(u == cone(b));
            for (Bits a = 0; a <= all; ++a) {
                Bits c = 0;
                for (Bits left = a; left; left &= left - 1)
                    c |= row[std::countr_zero(left)];
                int gap = size * std::popcount(c) - std::popcount(a) * std::popcount(u);
                demand(gap >= 0);
                ++pairs;
                tight += (gap == 0);
            }
        }
        std::cout << n << ' ' << pairs << ' ' << tight << '\n';
    }

    void run() {
        grow(size - 1, 0, all, 0, 0);
        std::cout << n << ' ' << families << ' ' << cone_equal << ' ' << rank_equal << '\n';
    }
};

int main() {
    std::cout << "Dimension, ordered pairs, product equalities\n";
    for (int n = 0; n <= 3; ++n) Cube(n).products();
    std::cout << "Dimension, nonempty union-closed families, cone and integer rank equalities\n";
    for (int n = 0; n <= 5; ++n) Cube(n).run();
}
