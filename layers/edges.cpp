// Compare the delayed charge with individual drops on actual cube edges.
// Enumerate shadows first, then all choices of optional rows within each.
// g++ -std=c++20 -O3 -Wall -Wextra -fsanitize=undefined edges.cpp -o /tmp/edges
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
using Int = std::int64_t;
using Wide = __int128_t;
using std::min;
using std::max;
using std::popcount;
constexpr Mask bit(int i) {return Mask{1}<<i;}
// 4 times lcm(1,...,16), sufficient for all fractions used below.
constexpr Int S=4*720720;
constexpr Wide cube=Wide(S)*S*S;
inline void check(bool ok,std::source_location p=std::source_location::current()) {
    if (!ok) throw std::logic_error("mismatch on line "+std::to_string(p.line()));
}
template<class F> void scan(Mask xs,F f) {
    for (;xs;xs&=xs-1) f(std::countr_zero(xs));
}

int f[33];
Mask up[32],down[32],axes[5];
Int visits,faces,cuts,charged,comparisons,nonzero,subsets,credits;
int iso(int d,int j) {return d*j-2*f[j];}

void test(int d,Mask rows,Mask H) {
    ++visits;
    int n=1<<d,k=popcount(H);
    int cls[32]{},count[32]{},label[32]{},sign=0;
    scan(H,[&](int y) {
        int x=n-1;
        scan(rows & up[y],[&](int w){x&=w;});
        check(rows & bit(x));
        cls[y]=x;
        ++count[x];
    });
    scan(H,[&](int y){label[y]=count[cls[y]];});
    scan(rows,[&](int w){sign+=2*popcount(unsigned(w))-d;});

    // Construct the actual entrance events on the d-1 dimensional faces.
    Int rates[5]{};
    for (int b=0;b<n;++b) {
        int omitted[32]{};
        scan(H,[&](int y){omitted[cls[y]]+=popcount(unsigned((cls[y]^y)&b));});
        int mask=(1<<popcount(unsigned(b)))-1;
        scan(rows,[&](int w) {
            ++subsets;
            int total=0;
            for (int m=0;m<count[w];++m) total+=popcount(unsigned(m&mask));
            check(omitted[w]<=total);
        });
    }
    for (int i=0;i<d;++i) {
        Mask omit=0;
        scan(rows & ~axes[i],[&](int w){omit |= down[w];});
        int x=n/2-popcount(omit);
        rates[i]=S;
        for (int u=1;u<=x;++u) rates[i]=min(rates[i],(S/u)*iso(d-1,u));
    }
    Int sorted[5]{};
    std::copy(rates,rates+d,sorted);
    for (int i=1;i<d;++i) for (int j=i;j>0 && sorted[j]<sorted[j-1];--j) std::swap(sorted[j],sorted[j-1]);
    int z[12]{},bd[12]{},exits[12][32]{},shortfall[12][3]{};
    for (int r=1;r<=k+1;++r) {
        scan(H,[&](int y) {
            if (label[y]>r) return;
            ++z[r];
            for (int i=0;i<d;++i) if (!(y>>i&1)) {
                int j=label[y+(1<<i)];
                if (!j || j>r) ++exits[r][y];
            }
            bd[r]+=exits[r][y];
            for (int m=1;m<=2;++m) shortfall[r][m]+=max(0,m-exits[r][y]);
        });
    }
    for (int ell=1;ell<=k+1;++ell) {
        Int tau[12]{},b[12]{},v[12]{},u[12]{},alloc[12][12]{};
        for (int j=1;j<=k;++j) {
            v[j]=S/j;
            u[j]=max(Int(0),v[j]-S/ell);
            b[j]=min(S/ell,u[j]);
            Int r=(S/ell)*j;
            tau[j]=min({S,max(Int(0),2*S-r),max(Int(0),5*S/4-r/2+max(Int(0),S-3*r/4))});
            Int budget=0;
            for (int l=ell;l<=k+1;++l) {
                Int paid=min(b[j],S/l)-(l<=k?min(b[j],S/(l+1)):0);
                check(paid>=0 && paid<=S/l-(l<=k?S/(l+1):0));
                alloc[j][l]=paid;
                budget+=paid;
            }
            check(budget==b[j]);
        }
        Int freeCost=0,loss=0,available=0,credit=0;
        scan(H,[&](int y) {
            int j=label[y];
            check(u[j]-b[j]==max(Int(0),v[j]-2*(S/ell)));
            credit+=u[j]-b[j];
        });
        Wide need=0,rem=0;
        for (int i=0;i<d;++i) {
            Int kept[32]{},forced[32]{},required[32]{};
            Int local=0,outside=0;
            scan(rows & axes[i],[&](int w){
                int j=count[w];
                required[w]=j*(u[j]-b[j])*S;
            });
            scan(H & ~axes[i],[&](int y){
                int x=cls[y],j=label[y],a=y+(1<<i),t=label[a];
                if (t) check(t>=j);
                if ((x>>i)&1) need+=Wide(2)*rates[i]*v[j]*tau[j];
                Int used=0;
                for (int l=ell;l<=k+1;++l)
                    if (j<=l && (!t || t>l)) used+=alloc[j][l];
                check(used==max(Int(0),b[j]-v[t]));
                Int spare=u[j]-u[t]-used;
                check(spare>=0);
                available+=spare;
                freeCost+=used;
                if (used && t) ++charged;
                if (!t) {
                    check(!((x>>i)&1) && spare==u[j]-b[j]);
                    outside+=spare*S;
                    return;
                }
                if (cls[a]==x) return;
                check(!((x>>i)&1));
                required[cls[a]]+=(u[j]-b[j])*S;
                int w=cls[a];
                int extra=popcount(unsigned(w & ~(x|(1<<i))));
                kept[w]+=spare*S;
                forced[w]+=2*extra*v[t]*tau[t];
            });
            scan(rows & axes[i],[&](int w){
                check(kept[w]>=forced[w]);
                check(8*(kept[w]-forced[w])+6*S*S>=required[w]);
                local+=required[w];
                ++comparisons;
                if (forced[w]) ++nonzero;
            });
            check(local+outside==credit*S);
            ++credits;
        }
        check(Wide(available)*S*S>=need);
        for (int i=0;i<d;++i) {
            int mass=popcount(rows&axes[i]);
            check(8*(Wide(available)*S*S-need)+6*mass*cube>=Wide(credit)*S*S);
        }
        Wide omissions=0;
        scan(H,[&](int y){
            int j=label[y],o=popcount(unsigned(cls[y]^y));
            omissions+=Wide(2*o)*v[j]*S*S;
        });
        scan(rows,[&](int x) {
            int j=count[x];
            // In increasing order of the entrance coefficients each
            // initial segment uses the designated-coordinate bound.
            for (int m=0;m<j;++m)
                for (int i=0;i<d;++i) if (m>>i&1)
                    rem+=Wide(2)*v[j]*(S*S-sorted[i]*tau[j]);
        });
        check(omissions<=need+rem);
        for (int r=ell;r<=k+1;++r) loss+=(S/r-(r<=k?S/(r+1):0))*bd[r];
        check(Wide(sign)*cube==omissions-Wide(available+freeCost+loss)*S*S);
        // t=k+2 represents infinite t, including the entire coalesced tail.
        for (int t=ell;t<=k+2;++t) {
            ++cuts;
            Int paid=0,extra=0,expected=0;
            for (int r=ell;r<=k+1;++r) {
                int m=1+(r<t);
                Int p=S/r-(r<=k?S/(r+1):0);
                Int local=0,bonus=0;
                scan(H,[&](int y){
                    local+=alloc[label[y]][r]*exits[r][y];
                    bonus+=alloc[label[y]][r]*m;
                });
                check(local+p*shortfall[r][m]>=bonus);
                paid+=local;
                extra+=bonus;
                expected+=p*(iso(d,z[r])-(m-1)*max(0,2*z[r]-n/2));
            }
            check(paid==freeCost);
            Int total=0;
            scan(H,[&](int y) {
                Int a=b[label[y]];
                total+=a+max(Int(0),a-(t<=k+1?S/t:0));
            });
            check(total==extra);
            check(paid+loss>=expected+extra);
            check(Wide(sign)*cube<=rem-Wide(expected+extra)*S*S);
        }
    }
}

int main() {
    for (int x=0;x<32;++x) {
        f[x+1]=f[x]+popcount(unsigned(x));
        for (int y=0;y<32;++y) if ((x&y)==x) {
            up[x]|=bit(y);down[y]|=bit(x);
        }
        for (int i=0;i<5;++i) if ((x>>i)&1) axes[i]|=bit(x);
    }
    const int expected[]={0,0,1,7,110,9062};
    std::vector<Mask> layer={0,1};
    for (int d=1;d<=5;++d) {
        visits=faces=cuts=charged=comparisons=nonzero=subsets=credits=0;
        std::vector<Mask> next;
        for (Mask a:layer) for (Mask b:layer) if (!(b&~a)) {
            Mask H=a|(b<<(1<<(d-1)));
            next.push_back(H);
            if (!H || 3*popcount(H)>(1<<d)) continue;
            ++faces;
            Mask optional=0;
            scan(H,[&](int x){optional |= down[x]^bit(x);});
            for (Mask p=optional;;p=(p-1)&optional) {
                Mask rows=H^p;
                bool ok=true;
                scan(rows,[&](int x){
                    scan(rows,[&](int y){if (!(rows & bit(x&y))) ok=false;});
                });
                if (ok) test(d,rows,H);
                if (!p) break;
            }
        }
        layer.swap(next);
        check(visits==expected[d]);
        std::cout << d << " bits, " << faces << " shadows, " << visits
                  << " families, " << cuts << " cut pairs, " << charged
                  << " reserved internal edges, " << comparisons << " destinations, "
                  << nonzero << " with positive transfer, " << subsets << " designated subsets, "
                  << credits << " directional credit totals\n";
    }
    std::cout << "PASS\n";
}
