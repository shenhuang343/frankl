// Dynamic programming upper-face costs, with all intermediate weights rounded up.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using Z=std::int64_t;
constexpr int limit=16384;

int main() {
    std::vector<Z> old{0,0,3,7,10}, direct=old, both=old, ones(limit+1);
    for (int i=1; i<=limit; ++i)
        ones[i]=ones[i-1]+std::popcount(unsigned(i-1));
    Z splits=0, extra=0;
    std::cout<<"m rising classes combined a_classes a_combined\n";
    for (int m=5; m<=limit; ++m) {
        Z x=Z(1)<<40, y=x, z=x;
        int j=-1, k=-1;
        for (int a=0; a<m; ++a) {
            ++splits;
            Z b=m-a, q=std::max<Z>(a,3*b);
            Z r=std::bit_width(unsigned(q-1));
            Z u=b*((r+2)*q-(Z(1)<<r))-q*ones[b];
            Z v=b*((r+5)*q-(Z(1)<<r));
            Z first=(u+q-1)/q, second=(v+2*q-1)/(2*q);
            x=std::min(x,old[a]+first);
            if (direct[a]+second<y) {
                y=direct[a]+second;
                j=a;
            }
            Z value=both[a]+std::max(first,second);
            if (value<z) {
                z=value;
                k=a;
            }
        }
        old.push_back(x);
        direct.push_back(y);
        both.push_back(z);
        extra+=z>y;
        if (m<=1024 || std::has_single_bit(unsigned(m)))
            std::cout<<m<<' '<<x<<' '<<y<<' '<<z<<' '<<j<<' '<<k<<'\n';
    }
    std::cerr<<"Through "<<limit<<" rows, "<<splits<<" splits, "<<extra
             <<" strict improvements from combining the two costs.\n";
}
