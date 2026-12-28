// Compare every stable test with tests having one full lower face.
// n <= 4. A bit of an unsigned integer represents one subset of the ground.
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

constexpr unsigned radix=6;
constexpr unsigned width=radix*radix*radix*radix;
using Bits=std::bitset<width>;
void require(bool condition) {
    if (!condition) throw std::logic_error("canonical comparison failed");
}

void run(unsigned n) {
    const unsigned size=1u<<n, count=1u<<size;
    unsigned weights=1;
    for (unsigned i=0;i<n;++i) weights*=radix;
    std::vector<Bits> neg(count), simple(count);
    unsigned closed=0, canonical=0;
    for (unsigned h=0;h<count;++h) {
        unsigned stable=0;
        for (unsigned x=0;x<size;++x) {
            bool ok=true;
            for (unsigned z=h;z;z&=z-1)
                if (!((h>>(x|std::countr_zero(z)))&1u)) { ok=false; break; }
            if (ok) stable|=1u<<x;
        }
        if (h&~stable) continue;
        ++closed;
        std::array<int,4> balance{};
        bool lower=false;
        for (unsigned i=0;i<n;++i) {
            bool full=true;
            for (unsigned x=0;x<size;++x) {
                bool hit=(x>>i)&1u;
                if ((h>>x)&1u) balance[i]+=hit?1:-1;
                else if (!hit) full=false;
            }
            lower|=full;
        }
        canonical+=lower;
        if (lower) require(h==stable);
        Bits bad;
        for (unsigned w=0;w<weights;++w) {
            int total=0;
            unsigned t=w;
            for (unsigned i=0;i<n;++i,t/=radix)
                total+=balance[i]*int(t%radix);
            if (total<0) bad.set(w);
        }
        neg[stable]|=bad;
        if (lower) simple[stable]|=bad;
    }
    // A family of prescribed rows need not be union-closed.
    // Propagate each violation to every subfamily of the stabilizer.
    for (unsigned i=1;i<count;i*=2)
        for (unsigned k=0;k<count;++k) if (!(k&i)) {
            neg[k]|=neg[k|i];
            simple[k]|=simple[k|i];
        }
    std::uint64_t violations=0;
    for (unsigned k=0;k<count;++k) {
        require(neg[k]==simple[k]);
        violations+=neg[k].count();
    }
    std::cout<<n<<' '<<closed<<' '<<canonical<<' '<<count<<' '<<weights<<' '
             <<std::uint64_t(count)*weights<<' '<<violations<<'\n';
}

int main() {
    std::cout<<"n union_closed one_full_face prescriptions weights comparisons violations\n";
    for (unsigned n=1;n<=4;++n) run(n);
}
