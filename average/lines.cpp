// Integer arithmetic independent of logarithms and the Lean files.
// Check the two-line induction before rounding at every split through 2^14.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using Z=std::int64_t;
constexpr int limit=1<<14;
void check(bool cond) {
    if (!cond) throw std::logic_error("binary growth comparison failed");
}

Z price(int m, int t, bool second) {
    return (24*t+(second?104:96))*Z(m)+60-(second?54:43)*(Z(1)<<t);
}

int main() {
    std::vector<Z> lines(limit+1), F(limit+1), rounded{0,0,3,7,10};
    lines[2]=144;
    Z left=0, right=0, ties=0, splits=0, equal=0, integral=0;
    std::cout<<"m numerator_over_48 first_weight rounded_recursion\n";
    for (int m=1; m<=limit; ++m) {
        F[m]=F[m-1]+std::popcount(unsigned(m-1));
        if (m<3) continue;
        int k=int(std::bit_width(unsigned(m)))-1;
        Z h=price(m,k,false), j=price(m,k,true);
        lines[m]=std::max(h,j);
        left+=h>j;
        right+=j>h;
        ties+=h==j;
        for (int t=0; t<=k+3; ++t)
            for (bool second: {false,true})
                check(price(m,t,second)<=lines[m]);
        if (m>4) {
            Z best=Z(1)<<50;
            for (int b=1; b<=m; ++b) {
                int a=m-b, q=std::max(a,3*b);
                int r=int(std::bit_width(unsigned(q-1)));
                Z increment=b*((r+2)*Z(q)-(Z(1)<<r))-F[b]*q;
                Z gap=48*increment-(lines[m]-lines[a])*q;
                ++splits;
                check(gap>=0);
                equal+=gap==0;
                best=std::min(best,rounded[a]+(increment+q-1)/q);
            }
            rounded.push_back(best);
        }
        check(48*rounded[m]>=lines[m]);
        integral+=lines[m]%48==0;
        if (std::has_single_bit(unsigned(m)) || m==3 || m==5 || m==731)
            std::cout<<m<<' '<<lines[m]<<' '<<(lines[m]+47)/48<<' '<<rounded[m]<<'\n';
    }
    std::cout<<"left right ties integer_values splits zero_slack\n"
             <<left<<' '<<right<<' '<<ties<<' '<<integral<<' '<<splits<<' '<<equal<<'\n';
}
