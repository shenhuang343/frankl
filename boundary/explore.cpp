// Independent tests of the reserved edges on actual intersection systems.
// No table, optimizer or certificate arithmetic is imported. C++20.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <source_location>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using Int = __int128_t;
using std::max;
using std::min;
using std::popcount;
constexpr Mask bit(int i) { return Mask{1} << i; }
void check(bool x, std::source_location loc = std::source_location::current()) {
    if (!x) throw std::logic_error("failed at line " + std::to_string(loc.line()));
}
template<class F> void each(Mask xs, F f) {
    while (xs) {
        f(std::countr_zero(xs));
        xs &= xs-1;
    }
}
int bins[65];
Mask lower[64], with_bit[6];

int profile(int d, int k) { return d*k-2*bins[k]; }
// m <= d+1, so all breakpoints in twice the measurement are integers.
int penalty(int d, int k, int m) {
    int result = 0;
    for (int r=0; r<m; ++r) result += max(0,2*k-(1 << (d-r)));
    return result;
}

// Independent enumeration by nested parallel faces. Check all 0 <= m <= d+1.
void geometry() {
    std::vector<Mask> old = {0,1};
    const int expected[] = {2,3,6,20,168,7581,7828354};
    for (int d=1; d<=6; ++d) {
        std::vector<Mask> next;
        int number = 0;
        for (Mask a:old) for (Mask b:old) if (!(b & ~a)) {
            ++number;
            Mask k = a | (b<<(1<<(d-1)));
            if (d<6) next.push_back(k);
            // ge[m] contains the points with at least m exits.
            Mask ge[8] = {k};
            int edges = 0, size = popcount(k);
            for (int i=0;i<d;++i) {
                Mask out = k & ~with_bit[i] & ~(k>>(1<<i));
                edges += popcount(out);
                for (int r=i+1;r>=1;--r) ge[r] |= ge[r-1] & out;
            }
            int lack = 0;
            for (int m=0;m<=d+1;++m) {
                lack += size-popcount(ge[m]);
                check(edges+penalty(d,size,m) >= profile(d,size)+lack);
            }
        }
        check(number==expected[d]);
        std::cout << d << " bits, " << number << " downsets through order " << d+1 << '\n';
        old.swap(next);
    }
}

struct System {
    int d, n;
    Mask upper[32]{}, future[32][32]{};
    long long count=0, tested=0, cuts=0, active=0, strict=0;
    explicit System(int d) : d(d), n(1<<d) {
        for (int x=0;x<n;++x)
            for (int y=0;y<n;++y) {
                if ((x&y)==x) upper[x] |= bit(y);
                if (x<y) future[x][x&y] |= bit(y);
            }
    }
    void inspect(Mask rows) {
        ++count;
        Mask shadow=0;
        each(rows,[&](int x){ shadow |= lower[x]; });
        int k=popcount(shadow);
        if (3*k>n) return;
        ++tested;
        int cls[32]{}, size[32]{}, rank[32]{}, sign=0;
        each(shadow,[&](int y){
            int z=n-1;
            each(rows & upper[y],[&](int x){ z &= x; });
            check((rows & bit(z)) && (z&y)==y);
            cls[y]=z;
            ++size[z];
        });
        each(shadow,[&](int y){ rank[y]=size[cls[y]]; });
        each(rows,[&](int x){ sign += 2*popcount(unsigned(x))-d; });

        // Use the forcing event on each zero face of this very family.
        // This also exercises cases where the entrance factor is below 1.
        int cap=0;
        for (int j=0;j<d;++j) {
            Mask omit=0;
            each(rows & ~with_bit[j],[&](int x){ omit |= lower[x]; });
            cap=max(cap,n/2-popcount(omit));
        }
        int num=1,div=1;
        for (int i=1;i<=cap;++i)
            if (profile(d-1,i)*div<num*i) { num=profile(d-1,i);div=i; }
        std::int64_t scale=1;
        for (int i=1;i<=max(2*k+2,n/2);++i) scale=std::lcm(scale,std::int64_t(i));
        // Here k <= 10 and n <= 32. S^3 times all sums fits in signed 128 bits.
        const Int S=scale, unit=S*S*S;
        const Int C=num*(S/div);
        int z[12]{}, bd[12]{}, lack[12][7]{};
        for (int r=1;r<=k+1;++r) {
            each(shadow,[&](int y){
                if (rank[y]>r) return;
                ++z[r];
                int edges=0;
                for (int i=0;i<d;++i) if (!(y>>i&1)) {
                    int j=rank[y | (1<<i)];
                    if (j==0 || j>r) ++edges;
                }
                bd[r]+=edges;
                for (int m=0;m<=d+1;++m) lack[r][m]+=max(0,m-edges);
            });
        }
        for (int ell=1;ell<=k+1;++ell) for (int q=ell;q<2*ell;++q) {
            Int inside=0, outside=0, transfer=0, reserve=0, omissions=0, rem=0;
            auto u = [&](int i)->Int { return i?max(Int(0),S/i-S/ell):0; };
            each(shadow,[&](int y){
                int i=rank[y];
                Int tau = i<=q?min(S,2*S-i*(S/ell)):0;
                Int weight = 2*(S/i)*popcount(unsigned(cls[y]^y));
                omissions+=weight*S*S;
                transfer+=weight*tau*C;
                reserve+=min(S/q,u(i));
                for (int t=0;t<d;++t) if (!(y>>t&1)) {
                    int j=rank[y|(1<<t)];
                    check(!j || j>=i);
                    (j && j<=q?inside:outside)+=u(i)-u(j);
                }
            });
            each(rows,[&](int x) {
                int i=size[x];
                Int tau=i<=q?min(S,2*S-i*(S/ell)):0;
                rem+=2*bins[i]*(S/i)*(S*S-tau*C);
            });
            check(inside*S*S>=transfer);
            check(omissions<=transfer+rem);
            if (transfer>0) ++active;
            Int low=0;
            for (int r=ell;r<=k+1;++r) low+=bd[r]*(S/r-(r<=k?S/(r+1):0));
            check(sign*unit==omissions-(inside+outside+low)*S*S);
            for (int m=0;m<=d+1;++m) {
                ++cuts;
                Int adj=0, deficit=0;
                for (int r=ell;r<=k+1;++r) {
                    Int p=S/r-(r<=k?S/(r+1):0);
                    adj+=p*(profile(d,z[r])-penalty(d,z[r],m));
                    deficit+=p*lack[r][m];
                }
                check(low>=adj+deficit);
                check(outside+deficit>=m*reserve);
                check(sign*unit<=rem-S*S*(adj+m*reserve));
                if (m*reserve>0 && outside<m*reserve) ++strict;
            }
        }
    }
    void visit(Mask rows, Mask candidates) {
        each(candidates,[&](int x){
            Mask more=rows|bit(x), later=0;
            each(more & lower[x],[&](int i){ later |= future[x][i]; });
            inspect(more);
            if (later & candidates) visit(more,later & candidates);
        });
    }
    void run() {
        const int known[]={0,3,13,121,4959,2771103};
        visit(0,bit(n)-1);
        check(count==known[d]);
        std::cout << d << " bits, " << count << " families, " << tested
                  << " with small shadow, " << cuts << " cut/order tests, " << active
                  << " positive transfers, " << strict << " using the shortfall\n";
    }
};

int main() {
    for (int x=0;x<64;++x) {
        bins[x+1]=bins[x]+popcount(unsigned(x));
        for (int y=0;y<64;++y) if ((x&y)==y) lower[x]|=bit(y);
        for (int i=0;i<6;++i) if ((x>>i)&1) with_bit[i]|=bit(x);
    }
    geometry();
    for (int d=1;d<=5;++d) System(d).run();
    std::cout << "PASS\n";
}
