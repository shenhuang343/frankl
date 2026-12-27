// Direct enumeration of all admissible size lists for an eight-bit first
// section. Independent fixed-point upper bounds, no arbitrary precision.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>

namespace {
using Int = std::int64_t;
constexpr int bits = 8;
constexpr int cube = 1 << bits;
constexpr int limit = (cube - 1) / 3;
constexpr Int scale = 10'000'000;
using Line = std::array<Int, limit + 1>;

struct Bound {
    std::array<Line, limit + 1> row{};
    Line pay{};
};
std::array<Bound, 64> rules;
Line rate{};
int used = 0;
Int checked = 0;
int sizes[limit + 1]{}, starts[limit + 1]{};

Int upper(Int x, int d) {
    return x / d + (x % d > 0);
}

void prepare() {
    Int ones[cube + 1]{}, boundary[cube + 1]{};
    for (unsigned i = 1; i <= cube; ++i) {
        ones[i] = ones[i-1] + std::popcount(i-1);
        boundary[i] = bits * i - 2 * ones[i];
    }
    for (int k = 1; k <= limit; ++k) {
        rate[k] = scale;
        for (int i = 1; i <= cube-k; ++i)
            rate[k] = std::min(rate[k], boundary[i] * scale / i);
    }
    for (int ell : {1,4,8,12,16,6,2,3,5,7,9,10,14,11,13,15}) {
        for (int q : {2*ell-1, ell}) {
            for (int m : {2,1}) {
                auto& b = rules.at(used++);
                auto phi = [&](int t) {
                    return boundary[t] - (m-1) * std::max(0, 2*t-cube/2);
                };
                for (int j = 1; j <= limit; ++j) {
                    Int tau = j <= q ? std::min(ell, 2*ell-j)*scale/ell : 0;
                    Int cut = std::max<Int>(0, scale/j - upper(scale, ell));
                    Int bonus = std::min(scale/q, cut);
                    Int reward = 2 * ones[j] * scale;
                    // Each amount subtracted is rounded down.
                    b.pay[j] = tau * reward / j / scale;
                    for (int i = 0; i <= limit-j; ++i) {
                        Int drop = (phi(i) - phi(i+j)) * scale;
                        b.row[j][i] = upper(reward, j) - m*j*bonus
                                      + upper(drop, std::max(j, ell));
                    }
                }
            }
        }
    }
}

bool proves(int k, int n) {
    const Int bad = (2 + n%2 - n) * scale;
    for (int u = 0; u < used; ++u) {
        const auto& b = rules[u];
        Int sum = 0, pay = 0;
        for (int i = 0; i < n; ++i) {
            int j = sizes[i];
            sum += b.row[j][starts[i]];
            pay += b.pay[j];
        }
        if (sum - pay * rate[k] / scale < bad) return true;
    }
    return false;
}

void enumerate(int k, int n, int step) {
    if (!proves(k, n)) throw std::runtime_error("unproved list");
    ++checked;
    starts[n] = k;
    for (int j = std::max(step, sizes[n-1]); j+k <= limit; j += step) {
        sizes[n] = j;
        enumerate(k+j, n+1, step);
    }
}
}  // namespace

int main() {
    prepare();
    sizes[0] = sizes[1] = sizes[2] = 1;
    starts[1] = 1;
    if (!proves(1, 1)) return 1;
    ++checked;
    enumerate(2, 2, 2);
    sizes[2] = 1;
    starts[2] = 2;
    enumerate(3, 3, 1);
    std::cout << checked << " complete lists directly checked\n";
    if (checked != 161'994'113) return 1;
    std::cout << "PASS, S(1) at most 1 in an eight-bit first section\n";
}
