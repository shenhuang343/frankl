// Enumerate labelled union-closed families with the empty set.
// Recover the signed trace transform by the subset recurrence for weights.
// No libraries beyond C++17 are required.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>

namespace {
using Mask = std::uint32_t;
using Count = std::int64_t;
constexpr int N = 32;

void require(bool condition) {
    if (!condition) throw std::logic_error("trace comparison failed");
}

struct Test {
    int n, full, size[N]{};
    int sub[N][N]{}, length[N]{};
    Count families = 0, pairs = 0, coefficients = 0, checks = 0;
    Count by_size[6]{};

    explicit Test(int points) : n(points), full((1 << points)-1) {
        for (int x = 0; x < N; ++x) {
            size[x] = size[x/2] + (x & 1);
            for (int y = 0; y <= x; ++y)
                if ((x & y) == y) sub[x][length[x]++] = y;
        }
    }

    static Mask bit(int x) { return Mask(1) << x; }

    void check(Mask family) {
        ++families;
        int rows[N]{}, count = 0, t = n;
        // With the convention mu(empty)=1, the sum below each other row is zero.
        int mu[N]{};
        mu[0] = 1;
        for (int x = 0; x <= full; ++x) if (family & bit(x)) {
            for (int j = 0; j < count; ++j)
                if ((rows[j] | x) == x) mu[x] -= mu[rows[j]];
            rows[count++] = x;
        }
        bool hit[N]{};
        for (int a = 0; a <= full; ++a) {
            hit[a] = true;
            for (int j = 1; j < count; ++j)
                if (!(a & rows[j])) { hit[a] = false; break; }
            if (hit[a]) t = std::min(t, size[a]);
        }

        for (int T = 0; T <= full; ++T) if (size[T] == t && hit[T]) {
            ++pairs;
            ++by_size[t];
            int exchange[5]{};
            for (int i = 0; i < n; ++i) if (T & (1 << i)) {
                int core = full;
                for (int j = 1; j < count; ++j)
                    if ((rows[j] & T) == (1 << i)) core &= rows[j];
                for (int e = 0; e < n; ++e)
                    if (hit[(T ^ (1 << i)) | (1 << e)]) exchange[i] |= 1 << e;
                require(core == exchange[i]);
            }
            int rank[N]{}, parity[N]{}, levels[N]{};
            for (int j = 0; j < count; ++j) {
                int x = rows[j], y = x & T;
                rank[y] += mu[x]*size[x];
                parity[y] |= 1 << (size[x] % 2);
                levels[y] |= 1 << size[x];
            }
            for (int k = 0; k < length[T]; ++k) {
                int y = sub[T][k], sum = 0;
                for (int i = 0; i < n; ++i)
                    if (y & (1 << i)) sum += size[exchange[i]];
                require(rank[y] == ((size[y] & 1) ? -sum : sum));
                require(parity[y] & (1 << (sum % 2)));
            }

            // All absence monomials, including those of degree greater than t.
            for (int s = 0; s <= full; ++s) {
                int v[N]{};
                for (int j = 0; j < count; ++j) {
                    int x = rows[j];
                    if (!(x & s)) v[x & T] += mu[x];
                }
                // Subset sums of the signed masses give the coefficients
                // up to a sign. Compare to a direct transversal test.
                for (int i = 0; i < n; ++i) if (T & (1 << i)) {
                    int b = 1 << i;
                    for (int k = 0; k < length[T ^ b]; ++k) {
                        int a = sub[T ^ b][k];
                        v[a | b] += v[a];
                    }
                }
                for (int k = 0; k < length[T]; ++k) {
                    int u = sub[T][k];
                    require(v[u] == hit[s | (T ^ u)]);
                    if (size[u] > size[s]) require(!v[u]);
                    ++coefficients;
                }
            }

            // Nonzero residue products on traces.
            for (int p : {2, 3, 5}) for (int D = 2; D < (1 << p); D += 2) {
                int d = size[D];
                if (d >= t) continue;
                int allowed = 0, visible = 0;
                for (int y = 0; y <= n; ++y)
                    if (!(D & (1 << (y % p)))) allowed |= 1 << y;
                for (int k = 0; k < length[T]; ++k)
                    visible += (levels[sub[T][k]] & allowed) != 0;
                require(visible >= (1 << (t-d)));
                ++checks;
            }
        }
    }

    void visit(int next, Mask family) {
        if (next == 0) { check(family); return; }
        visit(next-1, family);
        // A union that is not the new row is larger and has been decided.
        for (int y = next+1; y <= full; ++y)
            if ((family & bit(y)) && !(family & bit(y | next))) return;
        visit(next-1, family | bit(next));
    }

    void run() {
        visit(full, bit(0));
        std::cout << n << " " << families << " " << pairs << " "
                  << coefficients << " " << checks << "  |";
        for (int i = 0; i <= n; ++i) std::cout << " " << by_size[i];
        std::cout << "\n";
    }
};
}

int main() {
    std::cout << "n families minimum-transversals coefficients residue-tests  | by size\n";
    for (int n = 1; n <= 5; ++n) Test(n).run();
    std::cout << "All trace polynomial tests passed\n";
}
