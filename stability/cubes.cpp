// Power-of-two sizes through dimension five. By translating we can insist
// that the family contains the all-zero vertex. All orientations are kept.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;
constexpr Word bit(int n) { return Word(1) << n; }

void check(bool c) {
    if (!c) throw std::logic_error("dyadic test failed");
}

std::vector<Word> cubes(int n, int d) {
    std::vector<Word> result;
    for (Word s=0; s<bit(n); ++s) {
        if (std::popcount(s)!=d) continue;
        for (Word w=0; w<bit(n); ++w) {
            if (s & w) continue;
            Word c=0;
            for (int v=0; Word(v)<bit(n); ++v)
                if ((v & ~s)==w) c |= bit(v);
            check(std::popcount(c)==(1<<d));
            result.push_back(c);
        }
    }
    return result;
}

void run(int n, int d) {
    int N=1<<n, m=1<<d;
    auto blocks=cubes(n,d);
    std::array<Word,5> lo{};
    for (int i=0; i<n; ++i) {
        for (int x=0; x<N; ++x)
            if (!(x & (1<<i))) lo[i] |= bit(x);
    }
    Word count=0, exact=0, opposite=0, worst=0;
    int largest=std::max(1,d-1);
    std::array<Word,6> equality{};
    Word tail=bit(m-1)-1;
    do {
        Word a=1+(tail<<1);
        int internal=0;
        for (int i=0; i<n; ++i)
            internal += std::popcount((a>>bit(i)) & a & lo[i]);
        int excess=d*m-2*internal;
        int distance=2*m;
        for (Word c: blocks)
            distance=std::min(distance,std::popcount(a^c));
        check(excess>=0 && (excess==0)==(distance==0));
        check(2*excess>=m || 2*distance<m);
        for (int j=1; j<=largest; ++j) {
            if ((1<<j)*distance<m) continue;
            int slack=(1<<j)*excess-j*m;
            check(slack>=0);
            equality[j] += slack==0;
        }
        ++count;
        exact += distance==0;
        opposite += 2*distance>=m;
        worst += 2*distance>=m && 2*excess==m;
        if (!tail) break;
        // Next integer with the same number of occupied bits.
        Word low=tail & (Word(0)-tail);
        Word inc=tail+low;
        tail=inc | (((inc^tail)>>2)/low);
    } while (tail<bit(N-1));

    Word choose=1;
    for (int i=1; i<=m; ++i) choose=choose*(N+1-i)/i;
    check(count*(N/m)==choose);
    check(exact*(N/m)==blocks.size());
    std::cout << n << ' ' << d << ' ' << count << ' ' << choose << ' '
              << exact << ' ' << opposite << ' ' << worst;
    for (int j=1; j<=largest; ++j) std::cout << ' ' << equality[j];
    std::cout << std::endl;
}

int main() {
    std::cout << "n d tested labelled cubes far sharp-half dyadic-equalities-by-j\n";
    for (int n=0; n<=5; ++n)
        for (int d=0; d<=n; ++d) run(n,d);
}
