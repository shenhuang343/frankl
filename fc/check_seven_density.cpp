// A complete upper-bound check for FC on seven marked points.
// Build with g++ -O3 -std=c++20 fc/check_seven_density.cpp -o /tmp/seven
// Run /tmp/seven fc/seven_density.weights from the repository root.
// Only nonnegative integer weights are read. Every one is checked.
// See seven-density.md for the mathematical reductions and coverage.

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

namespace {
using namespace std;
using Mask = uint64_t;
using Family = unsigned __int128;
using Weight = int64_t;
using Prices = array<Weight, 7>;

void require(bool ok, const string& why) {
    if (!ok) throw runtime_error(why);
}

int first(Family f) {
    Mask low = Mask(f);
    return low ? countr_zero(low) : 64 + countr_zero(Mask(f >> 64));
}

int count(Family f) {
    return popcount(Mask(f)) + popcount(Mask(f >> 64));
}

constexpr Family bit(int x) { return Family(1) << x; }

struct Hash {
    size_t operator()(Family f) const {
        // Equality of both 64-bit halves is checked by the container.
        return size_t(Mask(f) + Mask(f >> 64) * 1000000007ULL);
    }
};

array<Family, 7> column{};
array<Mask, 64> below{};

// Keep the rows missing a point. Remove that position from their labels.
// The byte table operates on families of rows on the first six points.
Mask packed[6][8][256]{};

void prepare() {
    for (int x = 0; x < 128; ++x)
        for (int i = 0; i < 7; ++i)
            if (x & (1 << i)) column[i] |= bit(x);
    for (int x = 0; x < 64; ++x)
        for (int y = 0; y < 64; ++y)
            if ((x & y) == y) below[x] |= Mask(1) << y;
    for (int i = 0; i < 6; ++i) {
        int position = 0;
        for (int x = 0; x < 64; ++x) {
            if (x & (1 << i)) continue;
            for (int byte = 0; byte < 256; ++byte)
                if (byte & (1 << (x % 8)))
                    packed[i][x / 8][byte] |= Mask(1) << position;
            ++position;
        }
        require(position == 32, "wrong face size");
    }
}

Mask remove_point(Mask f, int i) {
    Mask answer = 0;
    for (int j = 0; j < 8; ++j) {
        answer |= packed[i][j][f & 255];
        f >>= 8;
    }
    return answer;
}

template<int n>
Family renamed(Family f, const array<int, n>& order) {
    int label[n];
    for (int j = 0; j < n; ++j) label[order[j]] = 1 << j;
    Family answer = 0;
    for (; f; f &= f - 1) {
        int x = first(f), y = 0;
        for (; x; x &= x - 1) y |= label[countr_zero(unsigned(x))];
        answer |= bit(y);
    }
    return answer;
}

// Number the columns in nondecreasing order of frequency. Among all
// tie permutations take the least family bit mask.
template<int n>
Family representative(Family f) {
    array<int, n> order, degree;
    iota(order.begin(), order.end(), 0);
    for (int j = 0; j < n; ++j) degree[j] = count(f & column[j]);
    stable_sort(order.begin(), order.end(),
                [&](int a, int b) { return degree[a] < degree[b]; });
    int start[n], groups = 0;
    for (int j = 0; j < n; ++j)
        if (!j || degree[order[j]] != degree[order[j-1]]) start[groups++] = j;
    Family answer = ~Family(0);
    for (;;) {
        answer = min(answer, renamed<n>(f, order));
        int end = n, g = groups;
        while (g && !next_permutation(order.begin() + start[g-1], order.begin() + end))
            end = start[--g];
        if (!g) return answer;
    }
}

// The upper face of coordinate i with i suppressed. Generate every
// required superset by successively adjoining each available point.
Mask upper_face(Family f, int i, int n) {
    Mask t = 0;
    for (f &= column[i]; f; f &= f - 1) {
        int x = first(f);
        int y = (x & ((1 << i) - 1)) | ((x >> (i+1)) << i);
        t |= Mask(1) << y;
    }
    for (int j = 0; j < n-1; ++j) t |= (t & ~Mask(column[j])) << (1 << j);
    return t;
}

// On the free downset a vertex with positive score must send its full
// score to subsets with negative score. First try a direct allocation.
// Failure here triggers an independent exact network check from scratch.
bool direct(Mask free, const Weight score[]) {
    Weight space[64];
    Mask negative = 0;
    for (Mask t = free; t; t &= t - 1) {
        int x = countr_zero(t);
        if (score[x] < 0) {
            space[x] = -score[x];
            negative |= Mask(1) << x;
        }
    }
    for (; free; free &= free - 1) {
        int x = countr_zero(free);
        Weight left = score[x];
        while (left > 0) {
            Mask choices = negative & below[x];
            if (!choices) return false;
            int y = 63 - countl_zero(choices);
            Weight d = min(left, space[y]);
            left -= d;
            space[y] -= d;
            if (space[y] == 0) negative &= ~(Mask(1) << y);
        }
    }
    return true;
}

// Integral flow on downward edges of the free cube. At most 64 source
// or sink arcs and 192 internal arcs, plus one reverse arc per arc.
struct Network {
    static constexpr int source = 64, sink = 65;
    struct Edge { int to, next; Weight left; };
    Edge edges[512];
    int used, head[66], depth[66], cur[66];

    void add(int a, int b, Weight cap) {
        edges[used] = {b, head[a], cap};
        head[a] = used++;
        edges[used] = {a, head[b], 0};
        head[b] = used++;
    }

    bool breadth() {
        fill_n(depth, 66, -1);
        int todo[66], length = 1;
        todo[0] = source;
        depth[source] = 0;
        for (int j = 0; j < length; ++j) {
            int x = todo[j];
            for (int e = head[x]; e >= 0; e = edges[e].next) {
                int y = edges[e].to;
                if (edges[e].left && depth[y] < 0) {
                    depth[y] = depth[x] + 1;
                    todo[length++] = y;
                }
            }
        }
        return depth[sink] >= 0;
    }

    Weight send(int x, Weight cap) {
        if (x == sink) return cap;
        for (int& e = cur[x]; e >= 0; e = edges[e].next) {
            auto& a = edges[e];
            if (a.left && depth[a.to] == depth[x] + 1) {
                Weight d = send(a.to, min(a.left, cap));
                if (d) {
                    a.left -= d;
                    edges[e ^ 1].left += d;
                    return d;
                }
            }
        }
        return 0;
    }

    bool covers(Mask free, const Weight score[]) {
        used = 0;
        fill_n(head, 66, -1);
        Weight demand = 0;
        for (Mask z = free; z; z &= z - 1) {
            int x = countr_zero(z);
            if (score[x] > 0) {
                demand += score[x];
                add(source, x, score[x]);
            }
            if (score[x] < 0) add(x, sink, -score[x]);
        }
        for (Mask z = free; z; z &= z - 1) {
            int x = countr_zero(z);
            for (int t = x; t; t &= t - 1) add(x, x ^ (t & -t), demand);
        }
        while (demand && breadth()) {
            copy_n(head, 66, cur);
            while (demand) {
                Weight d = send(source, demand);
                if (!d) break;
                demand -= d;
            }
        }
        return demand == 0;
    }
};

bool valid(int n, Family f, const Prices* supplied) {
    Prices q{};
    Mask required[7];
    for (int i = 0; i < n; ++i) {
        required[i] = upper_face(f, i, n);
        q[i] = supplied ? (*supplied)[i] :
            clamp(count(f & column[i]) + popcount(required[i]), 32, 48);
    }
    Weight sum = accumulate(q.begin(), q.end(), Weight(0));
    if (sum == 0) return false;
    const Mask cube = n == 7 ? ~Mask(0) : (Mask(1) << 32) - 1;
    for (int i = 0; i < n; ++i) {
        Mask free = cube & ~required[i];
        Weight score[64];
        score[0] = 2*q[i] - sum;
        for (Mask t = free & ~Mask(1); t; t &= t - 1) {
            int x = countr_zero(t);
            int j = countr_zero(unsigned(x));
            score[x] = score[x & (x-1)] + 2*q[j + (j >= i)];
        }
        if (direct(free, score)) continue;
        Network net;
        if (!net.covers(free, score)) return false;
    }
    return true;
}

set<Mask> positive6, small6;
set<Family> positive7;
array<unordered_set<Mask>, 15> remaining;
unordered_set<Family, Hash> candidates;

// Each record is dimension, hexadecimal family mask, then a weight per point.
// For the stated limit the total flow is at most 64*7*10^13 < 2^63.
void read_prices(const char* path) {
    ifstream in(path);
    require(bool(in), "cannot open weight file");
    int n;
    while (in >> n) {
        require(n == 6 || n == 7, "wrong dimension");
        string hex;
        in >> hex;
        require(!hex.empty() && hex.size() <= (n == 6 ? 16U : 32U), "bad family");
        Family f = 0;
        for (char c : hex) {
            auto x = string("0123456789abcdef").find(c);
            require(x < 16, "bad hex digit");
            f = (f << 4) | x;
        }
        Prices q{};
        for (int i = 0; i < n; ++i)
            require(bool(in >> q[i]) && q[i] >= 0 && q[i] <= 10000000000000LL, "bad price");
        require(valid(n, f, &q), "failed face inequality");
        bool fresh = n == 6 ? positive6.insert(Mask(representative<6>(f))).second
                            : positive7.insert(representative<7>(f)).second;
        require(fresh, "repeated family");
    }
    require(in.eof(), "incomplete weight file");
    cout << "Checked weight records  " << positive6.size() << " on six and "
         << positive7.size() << " on seven" << endl;
}

bool ordered(Mask f) {
    int prev = 0;
    for (int i = 0; i < 6; ++i) {
        int d = popcount(f & Mask(column[i]));
        if (d < prev) return false;
        prev = d;
    }
    return true;
}

// All nonempty rows so far have greater integer masks than x. Every
// union x | y with a previous nonempty row must already be present.
bool can_add(Mask f, int x) {
    for (Mask y = f & ~Mask(1); y; y &= y - 1)
        if (!(f & (Mask(1) << (x | countr_zero(y))))) return false;
    for (int i = 0; i < 6; ++i) {
        if (x & (1 << i)) continue;
        Mask part = f & ~Mask(column[i]);
        if (popcount(part) >= 7) return false;
        for (int j = 0; j < i; ++j)
            if (!(x & (1 << j)) && popcount(part & ~Mask(column[j])) >= 4)
                return false;
    }
    return true;
}

void six_rows(Mask f, int last_row) {
    int z = popcount(f) - 1;
    if (z >= 6 && ordered(f)) small6.insert(Mask(representative<6>(f)));
    if (z == 14) return;
    for (int x = last_row - 1; x >= 7; --x)
        if (popcount(unsigned(x)) >= 3 && can_add(f, x))
            six_rows(f | (Mask(1) << x), x);
}

void prepare_six() {
    six_rows(1, 64);
    int unresolved = 0;
    for (Mask f : small6) {
        if (positive6.erase(f)) continue;
        ++unresolved;
        int z = popcount(f) - 1;
        require(z <= 13, "a fifteen-row case needs weights");
        array<int, 6> p{0,1,2,3,4,5};
        do {
            remaining[z].insert(Mask(renamed<6>(f, p)));
        } while (next_permutation(p.begin(), p.end()));
    }
    require(positive6.empty(), "unused six-point certificate");
    cout << "Six-point classes  " << small6.size() << " examined, "
         << unresolved << " retained" << endl;
}

array<set<Mask>, 22> upper;

// List the closed subfamilies with at least fourteen rows. Delete the
// omitted masks in increasing order. A deletion is possible precisely
// when the proper subrows remaining do not generate its row by union.
void deletions(Mask f, Mask options) {
    int k = popcount(f);
    if (ordered(f)) upper[k].insert(Mask(representative<6>(f)));
    if (k == 14) return;
    while (options) {
        int x = countr_zero(options);
        options &= options - 1;
        int joined = 0;
        for (Mask t = f & below[x] & ~(Mask(1) << x); t; t &= t-1)
            joined |= countr_zero(t);
        if (joined != x) deletions(f ^ (Mask(1) << x), options);
    }
}

void prepare_upper() {
    // Every upset has nested lower and upper sections. Use the same
    // recursion at six points without storing the entire last level.
    vector<Mask> all{0, 1};
    for (int i = 0; i < 5; ++i) {
        vector<Mask> next;
        for (Mask a : all) for (Mask b : all)
            if (!(a & ~b)) next.push_back(a | (b << (1 << i)));
        all.swap(next);
    }
    int seen = 0, kept = 0;
    for (Mask a : all) for (Mask b : all) {
        if (a & ~b) continue;
        ++seen;
        Mask f = a | (b << 32);
        int h = popcount(f);
        if (h < 14) continue;
        int boundary = 0;
        for (int i = 0; i < 6; ++i) boundary += 2*popcount(f & Mask(column[i])) - h;
        if (boundary + h >= 64) continue;
        ++kept;
        require(h <= 21 && !(f & 1), "unexpected upper size");
        deletions(f, f);
    }
    cout << "Increasing sections  " << seen << " examined, " << kept << " retained" << endl;
    cout << "Upper classes from 14 to 21 rows ";
    for (int k = 14; k <= 21; ++k) cout << ' ' << upper[k].size();
    cout << endl;
}

bool stable(Mask a, Mask u) {
    for (a &= ~Mask(1); a; a &= a - 1) {
        int row = countr_zero(a);
        for (Mask t = u; t; t &= t-1)
            if (!(u & (Mask(1) << (row | countr_zero(t))))) return false;
    }
    return true;
}

// After fixing the labels of an upper representative, try *all*
// labellings of each admissible lower family and all seven deletions.
void combine() {
    candidates.reserve(4700000);
    for (int k = 14; k <= 21; ++k) for (Mask u : upper[k]) {
        Mask high[6];
        for (int i = 0; i < 6; ++i) high[i] = remove_point(u, i) << 32;
        for (int z = 27-k; z <= 13; ++z) for (Mask a : remaining[z]) {
            bool possible = true;
            for (int i = 0; i < 6; ++i) {
                Mask projection = high[i] | remove_point(a, i);
                int m = popcount(projection) - 1;
                if (m > 13 || (m >= 6 && !remaining[m].contains(projection))) {
                    possible = false;
                    break;
                }
            }
            if (possible && stable(a, u))
                candidates.insert(representative<7>(Family(a) | (Family(u) << 64)));
        }
    }
    cout << "Seven-point candidates  " << candidates.size() << endl;
}

// The remaining class has the empty set and precisely the masks 101..127.
// The cut in each direction is the smallest required upper face.
void witness(Family f) {
    constexpr Prices q{66,66,69,69,69,103,103};
    require(count(f) == 28, "wrong witness size");
    for (Family t = f; t; t &= t-1)
        for (Family s = f; s; s &= s-1)
            require(f & bit(first(t) | first(s)), "witness fails closure");
    cout << "Negative scores ";
    for (int i = 0; i < 7; ++i) {
        Mask part = upper_face(f, i, 7);
        int h = popcount(part);
        Weight score = q[i]*(h-64);
        for (int j = 0; j < 6; ++j)
            score += q[j+(j >= i)]*(2*popcount(part & Mask(column[j]))-h);
        require(score < 0, "witness needs a negative cut");
        cout << ' ' << score;
    }
    cout << endl;
}

void finish() {
    Family example = 1;
    for (int x = 101; x < 128; ++x) example |= bit(x);
    const Family unique = representative<7>(example);
    witness(example);
    int defaults = 0, extra = 0, exceptions = 0;
    array<int, 128> sizes{};
    for (Family f : candidates) {
        ++sizes[count(f)];
        if (valid(7, f, nullptr)) {
            ++defaults;
        } else if (positive7.erase(f)) {
            ++extra;
        } else {
            require(f == unique, "a further seven-point case needs weights");
            ++exceptions;
        }
    }
    require(positive7.empty() && exceptions == 1, "certificate coverage mismatch");
    cout << "Counts by size";
    for (int k = 0; k < 128; ++k) if (sizes[k]) cout << "  " << k << " -> " << sizes[k];
    cout << endl << "Default weights  " << defaults << "    Extra records  " << extra
         << "    Exceptions  " << exceptions << endl;
    cout << "Maximum 28 rows on seven points, one class up to relabelling" << endl;
}
} // namespace

int main(int argc, char** argv) {
    try {
        require(argc == 2, "expected the path to seven_density.weights");
        prepare();
        read_prices(argv[1]);
        prepare_six();
        prepare_upper();
        combine();
        finish();
        return 0;
    } catch (const exception& e) {
        cerr << "Check failed. " << e.what() << '\n';
        return 1;
    }
}
