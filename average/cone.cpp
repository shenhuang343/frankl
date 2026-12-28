// Direct, integer-only tests on labelled families.
// The six-point run retains only families admitting small shadows on every subground.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
using Mask = std::uint64_t;
constexpr Mask bit(int x) { return Mask(1) << x; }

void check(bool ok) {
    if (!ok) throw std::logic_error("cone test failed");
}

// Up to m=64 the products below use fewer than 2304 bits.
struct Product {
    std::array<std::uint32_t,72> a{1};
    void times(int t, int e) {
        for (int j=0; j<e; ++j) {
            Mask carry=0;
            for (auto &x: a) {
                Mask z=Mask(x)*t+carry;
                x=std::uint32_t(z);
                carry=z>>32;
            }
            check(carry==0);
        }
    }
    int bits() const {
        for (int i=int(a.size()); i-->0;)
            if (a[i]) return i*32+int(std::bit_width(a[i]));
        return 0;
    }
};

int price(int m) {
    if (m<3) return 0;
    if (m==3) return 7; // Exact equality can occur for the internal result.
    Product p;
    p.times(m,3*m);
    p.times(3,9*m-36);
    // For m>=5 a strict comparison is needed. At m=4 the exponent
    // of the power of two on the right is 90, not 8m mod 6.
    return (66+p.bits()-8*m+5)/6;
}

int one_third(int b) {
    Product p;
    p.times(b,3*b);
    for (auto &x: p.a) if (x-- != 0) break;
    return (10*b+p.bits()+5)/6;
}

struct Run {
    const int n, N;
    Mask families=0, low=0, united=0, tests=0, small=0, exact=0, powered=0;
    std::array<int,65> floor{}, cone{}, F{};
    std::array<Mask,64> cube{}, up{}, has{};

    explicit Run(int d) : n(d), N(1<<n) {
        for (int x=0; x<N; ++x) {
            floor[x+1]=price(x+1);
            cone[x+1]=one_third(x+1);
            F[x+1]=F[x]+std::popcount(unsigned(x));
            for (int y=0; y<N; ++y) if ((x&y)==x) {
                up[x]|=bit(y);
                cube[y]|=bit(x);
            }
            for (int i=1; i<N; i*=2) if (i&x) has[i]|=bit(x);
        }
    }

    Mask shadow(Mask p) const {
        Mask q=0;
        for (; p; p &= p-1) q|=up[std::countr_zero(p)];
        return q;
    }

    // Directly test each nonempty subground of the support.
    bool reduces(Mask p, int support) const {
        for (int s=support; s; s=(s-1)&support) {
            int k=std::popcount(cube[s]);
            bool ok=false;
            for (int t=s; t; t &= t-1) {
                int i=t&-t;
                if (6*std::popcount(shadow(p&has[i]&cube[s])&cube[s]) < k) {
                    ok=true;
                    break;
                }
            }
            if (!ok) return false;
        }
        return true;
    }

    void test(Mask p, int m, int w) {
        if (!m) return;
        ++families;
        if (m>=5 && w<floor[m]) {
            ++low;
            int best=0;
            for (int i=1; i<N; i*=2) best=std::max(best,std::popcount(p&has[i]));
            check(2*best>=m);
        }
        if (3*std::popcount(shadow(p))<=N) {
            ++small;
            check(w>=cone[m]);
        }
        if (m>=5 && std::has_single_bit(unsigned(m))) {
            bool sparse=true;
            for (int s=3; s<N; ++s) {
                int j=std::popcount(cube[s]);
                if (j>=4 && 3*std::popcount(cube[s]&p)>j) {
                    sparse=false;
                    break;
                }
            }
            if (sparse) {
                ++powered;
                check(4*w>=m*(2*std::countr_zero(unsigned(m))+1));
            }
        }
        if (n<6 && !reduces(p,N-1)) return;
        ++united;
        if (m>=3) {
            check(w>=floor[m]);
            exact+=(m==3 && w==7);
        }
        for (int i=1; i<N; i*=2) {
            Mask top=p&has[i];
            int b=std::popcount(top);
            if (!b || 6*std::popcount(shadow(top))>=N) continue;
            int inner=-b;
            for (Mask t=top; t; t &= t-1)
                inner+=std::popcount(unsigned(std::countr_zero(t)));
            // Count all projected rows. Joining any of these to an upper
            // face row stays in that face.
            int q=std::max(3*b,std::popcount((p&~has[i])|(top>>i)));
            int r=int(std::bit_width(unsigned(q-1)));
            check(q*std::popcount(shadow(top))<=b*N/2);
            check(q*(inner+F[b])+b*(1<<r)>=b*q*(r+1));
            check(inner>=cone[b]);
            ++tests;
        }
    }

    void visit(int x, Mask p, int m, int w) {
        if (x<0) {
            test(p,m,w);
            return;
        }
        visit(x-1,p,m,w);
        if (n==6 && x && std::popcount(unsigned(x))<3) return;
        for (Mask z=p&~up[x]; z; z &= z-1)
            if (!(p&bit(x|std::countr_zero(z)))) return;
        if (n==6 && x && !reduces(p|bit(x),N-1)) return;
        visit(x-1,p|bit(x),m+1,w+std::popcount(unsigned(x)));
    }

    void run() {
        visit(N-1,0,0,0);
        std::cout<<n<<' '<<families<<' '<<low<<' '<<small<<' '<<powered<<' '
                 <<united<<' '<<exact<<' '<<tests<<std::endl;
    }
};

int main() {
    std::cout<<"n families low_m>=5 cone_1/3 sparse_powers_m>=5 reduces tight splits\n";
    for (int n=0; n<=5; ++n) Run(n).run();
    std::cout<<"Restricted to the reduces condition\n";
    Run(6).run();
    std::cout<<"Minimum integer weight in the internal bound, m=3,...,64\n";
    for (int i=3; i<=64; ++i) std::cout<<price(i)<<(i==64?'\n':' ');
}
