// Independent replay on seven points. Read the decompressed integer table
// from standard input. A block is the complement of one required row.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using namespace std;
using Word = uint64_t;
using Code = pair<Word, Word>;
constexpr int top = 127;
int size_of[128], label[128], covers[70], action[5040][70];
vector<int> blocks, edges;
int selected[22];
int hist[22], accepted;
long long terms;

void require(bool b) {
    if (!b) throw runtime_error("Seven-point replay failed");
}

int read(int lo, int hi) {
    int n;
    require(bool(cin >> n));
    require(lo <= n && n <= hi);
    return n;
}

void init() {
    for (int i = 1; i < 128; ++i) size_of[i] = size_of[i/2] + i%2;
    for (int k : {4, 3}) {
        for (int b = top; b >= 0; --b) if (size_of[b] == k) {
            label[b] = int(blocks.size());
            blocks.push_back(b);
        }
    }
    for (int e = top; e >= 0; --e) if (size_of[e] == 2) edges.push_back(e);
    require(blocks.size() == 70 && edges.size() == 21);
    for (int i = 0; i < 70; ++i)
        for (int k = 0; k < 21; ++k)
            if ((blocks[i] & edges[k]) == edges[k]) covers[i] |= 1 << k;
    array<int, 7> p{0, 1, 2, 3, 4, 5, 6};
    int r = 0;
    do {
        for (int i = 0; i < 70; ++i) {
            int b = 0;
            for (int j = 0; j < 7; ++j)
                if ((blocks[i] >> j) & 1) b |= 1 << p[j];
            action[r][i] = label[b];
        }
        ++r;
    } while (next_permutation(p.begin(), p.end()));
    require(r == 5040);
}

Code put(Code z, int i) {
    if (i < 35) z.first |= Word(1) << (34-i);
    else z.second |= Word(1) << (69-i);
    return z;
}

bool first_label(int n, Code z) {
    // An earlier sorted list has a larger pair of incidence words.
    for (int g = 1; g < 5040; ++g) {
        Code t{};
        for (int j = 0; j < n; ++j) {
            t = put(t, action[g][selected[j]]);
            if (t > z) return false;
        }
    }
    return true;
}

bool local(int n) {
    for (int i = 1; i <= 64; i *= 2) {
        int count = 0;
        for (int k = 0; k < n; ++k) {
            int b = blocks[selected[k]];
            if (size_of[b] == 4 && !(i & b)) ++count;
        }
        if (count > 2) return false;
    }
    for (int e : edges) {
        int joined = e;
        for (int k = 0; k < n; ++k) {
            int b = blocks[selected[k]];
            if ((e & b) == e) joined |= b;
        }
        if (joined == top) return false;
    }
    return true;
}

void verify(int n, int used) {
    vector<int> rows;
    for (int j = 0; j < n; ++j) rows.push_back(top ^ blocks[selected[j]]);
    for (int k = 0; k < 21; ++k)
        if (!(used & (1 << k))) rows.push_back(top ^ edges[k]);
    require(int(rows.size()) == read(1, 21));
    for (int a : rows) require(read(0, top) == a);
    int w[7], total = 0;
    for (int &v : w) {
        v = read(0, 1000000);
        total += v;
    }
    require(total > 0);
    long long c[128];
    for (int y = 0; y < 128; ++y) {
        c[y] = -total;
        for (int j = 0; j < 7; ++j)
            if ((y >> j) & 1) c[y] += 2*w[j];
        require(size_of[y] <= 3 ? c[y] <= 0 : c[y] >= 0);
    }

    long long spend[128]{}, pay[128][8]{};
    int count = read(0, 4096);
    terms += count;
    for (int k = 0; k < count; ++k) {
        int y = read(0, top), x = read(0, top), a = read(1, 10000000);
        require((x & y) == x && size_of[x] < 4 && 4 <= size_of[y] && size_of[y] <= 5);
        spend[x] += a;
        pay[y][7] += a;
        for (int j = 0; j < 7; ++j)
            if ((x >> j) & 1) pay[y][j] += a;
    }
    for (int y = 0; y < 128; ++y) {
        if (size_of[y] <= 3) require(spend[y] <= -c[y]);
        if (size_of[y] != 4 && size_of[y] != 5) continue;
        int have = 0;
        for (int a : rows) if ((y & a) == a) have |= a;
        require(pay[y][7] >= c[y]);
        for (int j = 0; j < 7; ++j)
            if (((y ^ have) >> j) & 1) require(pay[y][j] >= c[y]);
    }

    for (int i = 0; i < 7; ++i) {
        int bit = 1 << i;
        // Sum over the mandatory large and all possible negative sets.
        long long balance = 30LL*(34*w[i] - 5*total);
        for (int y = 0; y < 128; ++y) if ((y & bit) && size_of[y] == 5) {
            long long least = 30*c[y];
            for (int e : edges) if ((e & bit) && (e & y) == e) {
                long long saved = -3*c[e];
                for (int t = 1; t <= 64; t *= 2)
                    if (t & (y ^ e)) saved -= 5*c[e | t];
                least = min(least, saved);
            }
            balance += least;
        }
        require(balance >= 0);
    }
    for (int i = 1; i < 128; ++i) if (size_of[i] >= 2) {
        long long balance = 0;
        for (int x = i; x < 128; ++x)
            if ((i & x) == i && (c[x] < 0 || size_of[x] >= 6)) balance += c[x];
        require(balance >= 0);
    }
    ++hist[n];
    ++accepted;
}

void visit(int n, int lo, int used, int repeated, Code z) {
    verify(n, used);
    for (int i = lo; i < 70; ++i) {
        if (!(covers[i] & ~used)) continue;
        int twice = repeated | (used & covers[i]);
        bool minimal = true;
        for (int j = 0; j < n; ++j)
            if (!(covers[selected[j]] & ~twice)) minimal = false;
        if (!minimal) continue;
        selected[n] = i;
        Code next = put(z, i);
        if (local(n+1) && first_label(n+1, next))
            visit(n+1, i+1, used | covers[i], twice, next);
    }
}
}

int main() {
    std::ios_base::sync_with_stdio(false);
    std::cin.tie(nullptr);
    init();
    visit(0, 0, 0, 0, Code{});
    std::cin >> std::ws;
    require(std::cin.eof() && accepted == 18922);
    std::cout << "Complementary covers by depth";
    for (int c : hist) if (c) std::cout << ' ' << c;
    std::cout << "\nCovers " << accepted << " positive shares " << terms << '\n';
}
