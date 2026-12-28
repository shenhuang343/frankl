// Check generator weights directly on union-closed families in dimension <= 6.
// All arithmetic is integral. The largest support has at most 21 vertices.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>

using U = std::uint64_t;
using Z = std::int64_t;

constexpr U bit(int i) { return U(1) << i; }
void require(bool b) {
    if (!b) throw std::logic_error("generator test failed");
}

struct Test {
    int n, N;
    Z unit=1, count=0, total=0, sharp=0, uniform=0, exact=0;
    std::array<int,65> rank{}, profile{};
    std::array<Z,65> expansion{}, twice{};
    std::array<U,64> up{};

    explicit Test(int d) : n(d), N(1<<d) {
        for (int j=1; j<=N/3; ++j) unit=std::lcm(unit,Z(j));
        require(unit<=232792560);
        expansion[0]=unit*n;
        for (int j=1; j<=N/3; ++j) {
            // Count the edges of the initial segment separately at each size.
            int edges=0;
            for (int x=0; x<j; ++x)
                for (int i=1; i<N; i*=2)
                    edges+=((x&i)!=0);
            profile[j]=edges;
            twice[j]=2*unit*edges/j;
            expansion[j]=std::min(expansion[j-1],n*unit-twice[j]);
            require(expansion[j]>=2*unit);
        }
        for (int x=0; x<N; ++x) {
            rank[x]=std::popcount(unsigned(x));
            for (int y=0; y<N; ++y)
                if ((x&y)==x) up[x]|=bit(y);
        }
    }

    void check(U rows, U shadow, int m, int w) {
        if (!m) return;
        ++count;
        total+=m;
        int h=std::popcount(shadow);
        U available=shadow;
        Z cost=0;
        int first=0;
        bool same=true;
        while (rows) {
            int x=int(std::bit_width(rows))-1;
            rows^=bit(x);
            U layer=up[x]&available;
            available^=layer;
            int j=std::popcount(layer);
            require(j>0);
            int holes=0;
            for (U p=layer; p; p &= p-1)
                holes+=rank[std::countr_zero(p)]-rank[x];
            require(holes<=profile[j]);
            cost+=twice[j];
            if (!first) first=j;
            same=same && first==j;
        }
        require(!available);
        uniform+=same;
        Z left=(2*w-n*m)*unit;
        require(left+cost>=m*expansion[h]);
        sharp+=left+cost==m*expansion[h];
        // Maximize the linear bound by comparing consecutive ranks.
        int r=0;
        while ((h<<r)<N*m) ++r;
        Z slack=Z(N)*((2*w-(r+1)*m)*unit-m*expansion[h])+(unit*h<<r);
        require(slack>=0);
        exact+=slack==0;
    }

    void visit(int x, U rows, U shadow, int m, int w) {
        if (x<0) return check(rows,shadow,m,w);
        visit(x-1,rows,shadow,m,w);
        U next=shadow|up[x];
        if (3*std::popcount(next)>N) return;
        for (U p=rows&~up[x]; p; p &= p-1)
            if (!(rows&bit(x|std::countr_zero(p)))) return;
        visit(x-1,rows|bit(x),next,m+1,w+rank[x]);
    }

    void run() {
        visit(N-1,0,0,0,0);
        std::cout<<n<<' '<<count<<' '<<total<<' '<<uniform<<' '<<sharp<<' '<<exact<<'\n';
    }
};

int main() {
    std::cout<<"n families classes uniform tight_aggregate tight_linear\n";
    for (int n=0; n<=6; ++n) Test(n).run();
}
