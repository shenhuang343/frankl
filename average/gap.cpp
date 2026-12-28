// Check the one-fifth theorem with counts and integer powers only.
// The enumeration chooses rows in decreasing numerical order.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>

using Bits = std::uint64_t;
constexpr Bits row(int x) { return Bits(1) << x; }

void require(bool p) {
    if (!p) throw std::logic_error("failed gap test");
}

class Check {
    int n, N;
    int families=0, sparse=0, low=0, low_large=0, orders=0;
    std::array<int, 33> need{};
    std::array<Bits, 32> cube{}, above{}, has{};

    void intervals(Bits p, int m, int w) {
        ++orders;
        // The original row at each occupied vertex.
        std::array<int, 32> origin{};
        for (int x=0; x<N; ++x) origin[x]=x;
        Bits f=p;
        for (int i=0; i<n; ++i) {
            for (int x=0; x<N; ++x) {
                int y=x | (1<<i);
                if ((f & row(x)) && !(f & row(y))) {
                    f ^= row(x) | row(y);
                    origin[y]=origin[x];
                }
            }
        }
        require(std::popcount(f)==m);
        int wh=0, total=0;
        Bits h=0;
        std::array<int, 6> length{};
        for (Bits t=f; t; t &= t-1) {
            int top=std::countr_zero(t);
            int y=N-1-top;
            int x=origin[top];
            require((top & x)==x && (row(x)&p));
            int d=std::popcount(unsigned(top^x));
            h |= row(y);
            wh += std::popcount(unsigned(y));
            total += 1<<d;
            ++length[d];
        }
        require(total<=N);
        for (int s=0; s<N; ++s) {
            int r=std::popcount(unsigned(s));
            int u=0;
            for (int i=0; i<n-r; ++i) u+=length[i];
            int size=1<<r;
            int inside=std::popcount(p & cube[s]);
            int extra=size-std::popcount(h & cube[s]);
            require(u+inside+2*extra>=size);
            if (r>=2) require(3*u+6*extra>=2*size);
            int g=w+wh-r*m;
            require(g>=2*(m-size) && 2*g>=2*(m-size)+u);
        }
    }

    void test(Bits p, int m, int w) {
        if (!m) return;
        ++families;
        bool thin=true, is_low=(w<need[m]);
        if (is_low && p!=1) {
            ++low;
            low_large += (m>=5);
            int best=0;
            for (int i=0; i<n; ++i) best=std::max(best,std::popcount(p & has[i]));
            require(2*best>=m);
        }
        if (m<5) return;
        for (int s=0; s<N; ++s) {
            int k=std::popcount(cube[s]);
            if (k>=4 && 3*std::popcount(cube[s]&p)>k) {
                thin=false;
                break;
            }
        }
        if (thin) {
            require(!is_low);
            ++sparse;
            intervals(p,m,w);
        }
    }

    void visit(int x, Bits p, int m, int w) {
        if (x<0) {
            test(p,m,w);
            return;
        }
        visit(x-1,p,m,w);
        // Only unions strictly larger than both operands need a test.
        for (Bits z=p & ~above[x]; z; z &= z-1)
            if (!(p & row(x | std::countr_zero(z)))) return;
        visit(x-1,p | row(x),m+1,w+std::popcount(unsigned(x)));
    }

public:
    explicit Check(int dim): n(dim), N(1<<n) {
        for (int s=0; s<N; ++s) {
            for (int x=0; x<N; ++x) {
                if ((x & s)==x) cube[s] |= row(x);
                if ((x & s)==s) above[s] |= row(x);
            }
            for (int i=0; i<n; ++i)
                if (s & (1<<i)) has[i] |= row(s);
        }
        for (int m=1; m<=N; ++m) {
            // Compute 2^(2m) m^(5m) - 1 in base 2^32.
            // Before subtracting one this is at most 2^864.
            std::array<std::uint32_t, 28> limbs{};
            limbs[2*m/32]=std::uint32_t(1)<<(2*m%32);
            for (int i=0; i<5*m; ++i) {
                Bits carry=0;
                for (auto &digit: limbs) {
                    Bits v=Bits(digit)*m+carry;
                    digit=std::uint32_t(v);
                    carry=v>>32;
                }
                require(carry==0);
            }
            for (auto &digit: limbs) if (digit-- != 0) break;
            int bits=0;
            for (int k=0; k<28; ++k)
                if (limbs[k]) bits=32*k+std::bit_width(limbs[k]);
            need[m]=(bits+9)/10;
        }
    }

    void run() {
        visit(N-1,0,0,0);
        std::cout << n << ' ' << families << ' ' << low << ' ' << low_large
                  << ' ' << sparse << ' ' << orders << '\n';
        if (n==5) {
            std::cout << "First total size outside the low range for m=1,...,32\n";
            for (int i=1; i<=N; ++i) std::cout << need[i] << (i==N ? '\n' : ' ');
        }
    }
};

int main() {
    std::cout << "n, nonempty families, low with nonempty row, low m>=5, sparse m>=5, rising runs\n";
    for (int n=0; n<=5; ++n) Check(n).run();
}
