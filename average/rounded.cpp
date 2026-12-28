// Independent replay of the integer recurrence up to 1024 rows.
// Scan all relevant ranks, including both maximizers at powers of two.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>

int main() {
    constexpr int n=1024;
    std::array<int,n+1> bound{0,0,3,7,10}, ones{};
    for (int m=2; m<=n; ++m)
        ones[m]=m/2+ones[m/2]+ones[(m+1)/2];
    std::cout << "m lower_bound minimizing_lower_face\n";
    for (int m=5; m<=n; ++m) {
        int best=1<<26, choice=-1;
        for (int a=0; a<m; ++a) {
            int b=m-a, q=std::max(a,3*b);
            // The increment decreases past 2^r = q.
            int cost=0;
            for (int r=0; r<=12; ++r) {
                int lhs=b*((r+1)*q-(1<<r));
                if (lhs>0) cost=std::max(cost,(lhs+q-1)/q);
            }
            int t=bound[a]+b+cost-ones[b];
            if (t<best) {
                best=t;
                choice=a;
            }
        }
        if (choice<0 || best<1) throw std::logic_error("empty minimum");
        bound[m]=best;
        std::cout<<m<<' '<<best<<' '<<choice<<'\n';
    }
}
