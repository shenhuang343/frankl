// Exhaust the local upper faces in dimension at most six.
// The only inputs are the definitions of stability, Controls, Charges and Caps.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using Mask = std::uint64_t;
constexpr Mask bit(int j) { return Mask{1} << j; }
constexpr int take(Mask x) { return std::countr_zero(x); }
constexpr int size(Mask x) { return std::popcount(x); }

void require(bool ok) {
    if (!ok) throw std::logic_error("local inequality failed");
}

// Represent an up-set by a mask whose set bits are the subsets in it.
struct Cube {
    const int n, N;
    std::array<Mask,64> up{}, down{}, has{};
    std::vector<std::array<int,64>> maps;
    Mask shape_count=0, labelled=0, closed=0, eligible=0;
    Mask negative=0, equal=0, quarter=0;
    int best3=0, best5=0;

    explicit Cube(int d) : n(d), N(1<<n) {
        for (int i=0;i<N;++i) {
            for (int j=i;j<N;++j)
                if ((i&j)==i) {
                    up[i]|=bit(j);
                    down[j]|=bit(i);
                }
            for (int j=1;j<N;j*=2) if (i&j) has[j]|=bit(i);
        }
        std::vector<int> p(n);
        std::iota(p.begin(),p.end(),0);
        do {
            std::array<int,64> z{};
            for (int i=0;i<N;++i)
                for (int j=0;j<n;++j)
                    if (i&(1<<j)) z[i]|=1<<p[j];
            maps.push_back(z);
        } while (std::next_permutation(p.begin(),p.end()));
    }

    Mask shadow(Mask a) const {
        Mask r=0;
        for (;a;a&=a-1) r|=up[take(a)];
        return r;
    }

    // The largest possible lower family for this B consists of all X
    // satisfying X union Y in B for every Y in B.
    void test(Mask b, int h, Mask multiplicity) {
        Mask lower=up[0];
        int t=0;
        for (Mask v=b;v;v&=v-1) {
            int y=take(v);
            t+=2*size(y)-n;
            for (Mask u=up[y]&~b;u;u&=u-1) {
                int z=take(u);
                lower&=~(up[z^y]&down[z]);  // X union Y equals Z
            }
        }
        if (b&~lower) return;   // union closure
        closed+=multiplicity;
        for (int i=1;i<N;i*=2)
            if (2*size(shadow(lower&has[i]))<h) return;
        eligible+=multiplicity;
        require(size(shadow(b))==h);
        int q=3*size(b)-2*t, r=q+2*size(b);
        best3=std::max(best3,q);
        best5=std::max(best5,r);
        if (q<0) negative+=multiplicity;
        if (q==0) equal+=multiplicity;
        if (4*r==N) quarter+=multiplicity;
        // q,r are twice the numerators of S(3/2), S(5/2).
        require(50*r<=19*N);
        require(50*q<=3*N);
        if (6*h>=N && 5*h<=N) require(500*q<=21*N);
        if (5*h>=N && 9*h<=2*N) require(1000*q<=51*N);
        if (9*h>=2*N && 17*h<=4*N) require(1000*q<=57*N);
        int y=0;
        for (Mask v=b;v;v&=v-1) if (!(up[take(v)]&~b)) ++y;
        int j=size(b);
        require(2*j<=h+y);
        // ProjectedCaps in QuarterMean, multiplied by 10000*N.
        int q2=10000*(2*j-t);
        int q9=22500*j-10000*t;
        int q5=12500*j-10000*t;
        int q1=10000*(j-t);
        require(q2<=730*N);
        if (1000*y>=115*h) require(q2<=630*N);
        if (100*h<=21*N) require(q2<=470*N);
        if (100*h<=23*N) require(q2<=560*N);
        if (100*h<=24*N) require(q2<=590*N);
        if (100*y<=22*N) require(5000*r<=1580*N);
        if (100*y>=11*h) require(5000*q<=130*N);
        require(q9<=1150*N);
        if (100*h<=27*N) require(q9<=860*N);
        if (100*h<=30*N) require(q9<=990*N);
        if (100*y<=12*N) require(q9<=1060*N);
        require(q5<=240*N);
        if (100*y>=6*h) require(q5<=90*N);
        if (1000*y>=31*h) require(q5<=170*N);
        if (1000*y>=45*h) require(q5<=140*N);
        require(q1<=180*N);
        if (1000*y>=17*h) require(q1<=134*N);
        if (1000*y>=23*h) require(q1<=110*N);
        if (1000*y>=27*h) require(q1<=100*N);
        // Eight bounds for the range from 1/5 upwards.
        int q18=18000*j-10000*t;
        int q22=22000*j-10000*t;
        int q28=28000*j-10000*t;
        if (9*y<=N) require(q22<=1000*N);
        require(q22<=1000*N);  // analytic treatment above 1/9
        if (100*y>=12*h) {
            require(21000*j-10000*t<=780*N);
            require(q2<=600*N);
            require(q18<=365*N);
        }
        require(q18<=505*N);
        if (100*y>=14*h) require(q18<=260*N);
        if (100*y<=21*N) require(q28<=2255*N);
        if (100*y<=24*N) require(q28<=2520*N);
        // The 26 extra estimates used for the nine-fifths threshold.
        if (19*h<=5*N) require(50000*q<=2960*N);
        if (4*h<=1*N) require(50000*q<=2940*N);
        if (41*h<=10*N) require(50000*q<=2830*N);
        if (17*h<=4*N) require(50000*q<=2685*N);
        if (9*h<=2*N) require(50000*q<=2436*N);
        if (5*h<=1*N) require(50000*q<=2065*N);
        if (6*h<=1*N) require(50000*q<=1786*N);
        if (7*h<=1*N) require(50000*q<=1570*N);
        if (8*h<=1*N) require(50000*q<=1480*N);
        if (17*h<=2*N) require(50000*q<=1360*N);
        if (37*h<=4*N) require(50000*q<=1260*N);
        if (10*h<=1*N) require(50000*q<=1145*N);
        if (9*h<=2*N) require(10*q1<=1630*N);
        if (5*h<=1*N) require(10*q1<=1209*N);
        if (7*h<=1*N) require(10*q1<=1068*N);
        if (8*h<=1*N) require(10*q1<=1010*N);
        if (17*h<=2*N) require(10*q1<=931*N);
        if (37*h<=4*N) require(10*q1<=864*N);
        if (10*h<=1*N) require(10*q1<=793*N);
        if (3*h<=1*N) require(-100000*t<=680*N);
        if (5*h<=1*N) require(-100000*t<=580*N);
        if (7*h<=1*N) require(-100000*t<=530*N);
        if (8*h<=1*N) require(-100000*t<=510*N);
        if (17*h<=2*N) require(-100000*t<=471*N);
        if (37*h<=4*N) require(-100000*t<=437*N);
        if (10*h<=1*N) require(-100000*t<=400*N);
        // Count points in blocks of size at most two directly by their rows.
        int single=0, z=0;
        for (Mask v=shadow(b);v;v&=v-1) {
            Mask pattern=down[take(v)]&b;
            int count=0;
            for (int i=0;i<N;++i)
                if ((down[i]&b)==pattern) ++count;
            require(count>0);
            if (count==1) ++single;
            if (count<=2) ++z;
        }
        require(single==y && y<=z && z<=h);
        // Entries of Charts, multiplied by 100000*N.
        require(117000*j-100000*t<=1980*N);  // B17a
        if (h<=40*y && 23*h<=400*z) require(117000*j-100000*t<=1650*N);  // B17b
        if (33*h<=1000*y && 7*h<=100*z) require(117000*j-100000*t<=1150*N);  // B17c
        if (h<=25*y && 17*h<=200*z) require(117000*j-100000*t<=500*N);  // B17d
        if (43*h<=1000*y && 19*h<=200*z) require(117000*j-100000*t<=200*N);  // B17e
        if (N<=64*h && 23*h<=500*y && h<=10*z) require(117000*j-100000*t<=0*N);  // B17n
        if (9*h<=250*y && 3*h<=40*z) require(117000*j-100000*t<=780*N);  // B17q
        if (3*h<=100*y && 13*h<=200*z) require(117000*j-100000*t<=1300*N);  // B17t
        if (3*h<=25*y && 200*y<=23*N) require(217000*j-100000*t<=9125*N);  // D17
        if (200*y<=23*N) require(217000*j-100000*t<=9400*N);  // D17a
        if (4*h<=N) require(217000*j-100000*t<=7200*N);  // D17r
        if (10*h<=3*N) require(217000*j-100000*t<=7900*N);  // D17s
        if (5*h<=N) require(217000*j-100000*t<=4000*N);  // D17t
        if (100*h<=23*N) require(217000*j-100000*t<=5700*N);  // D17v
        if (N<=64*h && 11*h<=100*y) require(140000*j-100000*t<=0*N);  // B40n
        if (6*h<=125*y && h<=10*z) require(140000*j-100000*t<=1580*N);  // B40q
        if (11*h<=200*y && 11*h<=100*z) require(140000*j-100000*t<=1190*N);  // B40r
        if (39*h<=1000*y && 2*h<=25*z) require(140000*j-100000*t<=1900*N);  // B40t
        if (50*y<=3*N) require(240000*j-100000*t<=12900*N);  // D40b
        if (25*h<=6*N) require(240000*j-100000*t<=7900*N);  // D40r
        if (10*h<=3*N && 50*y<=11*N) require(240000*j-100000*t<=11500*N);  // D40s
        if (40*h<=11*N && 50*y<=11*N) require(240000*j-100000*t<=10400*N);  // D40t
        if (25*h<=8*N && 50*y<=11*N) require(240000*j-100000*t<=12750*N);  // D40v
        if (50*y<=11*N) require(240000*j-100000*t<=13400*N);  // D40y
        if (7*h<=200*y && 2*h<=25*z) require(160000*j-100000*t<=3300*N);  // B60l
        if (39*h<=500*y && 27*h<=200*z) require(160000*j-100000*t<=2600*N);  // B60n
        if (13*h<=250*y) require(160000*j-100000*t<=3000*N);  // B60q
        if (13*h<=100*y) require(160000*j-100000*t<=680*N);  // B60s
        if (h<=8*y && 17*h<=100*z) require(160000*j-100000*t<=850*N);  // B60w
        if (25*h<=6*N) require(260000*j-100000*t<=10300*N);  // D60q
        if (10*h<=3*N && 40*y<=9*N) require(260000*j-100000*t<=16000*N);  // D60s
        if (100*y<=11*N) require(260000*j-100000*t<=17180*N);  // D60v
        if (40*y<=9*N) require(260000*j-100000*t<=18000*N);  // D60y
    }

    void enumerate(Mask h, Mask mult) {
        ++shape_count;
        labelled+=mult;
        // Every minimal point is mandatory, as are their nonempty unions.
        Mask force=0;
        for (Mask s=h;s;s&=s-1) {
            int y=take(s);
            if ((h&down[y])!=bit(y)) continue;
            for (Mask a=force;a;a&=a-1) force|=bit(y|take(a));
            force|=bit(y);
        }
        require(shadow(force)==h);
        Mask free=h&~force;
        for (Mask sub=free;;sub=(sub-1)&free) {
            test(force|sub,size(h),mult);
            if (!sub) break;
        }
    }

    void run() {
        std::vector<Mask> layer{0};
        for (int k=0;3*k<=N;++k) {
            std::unordered_set<Mask> seen;
            std::vector<Mask> next;
            for (Mask h:layer) {
                if (seen.contains(h)) continue;
                auto before=seen.size();
                for (const auto& perm:maps) {
                    Mask x=0;
                    for (Mask v=h;v;v&=v-1) x|=bit(perm[take(v)]);
                    seen.insert(x);
                }
                enumerate(h,seen.size()-before);
                for (int y=0;y<N;++y) if ((up[y]&~h)==bit(y))
                    next.push_back(h|bit(y));
            }
            layer.swap(next);
        }
        std::cout<<n<<' '<<shape_count<<' '<<labelled<<' '<<closed<<' '<<eligible
                 <<' '<<negative<<' '<<equal<<' '<<best3<<' '<<best5<<' '<<quarter<<std::endl;
    }
};

int main() {
    std::cout<<"n shadow_types shadows closed eligible q_negative q_zero max_q max_r r_quarter\n";
    for (int n=0;n<=6;++n) Cube(n).run();
}
