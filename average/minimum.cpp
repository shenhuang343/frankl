// Labelled union-closed families of nonempty rows with the small-shadow property.
// Test all choices of a least shadow, including ties and unused coordinates.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
using Mask = std::uint64_t;
constexpr Mask bit(int j) { return Mask(1) << j; }
void check(bool ok) {
    if (!ok) throw std::logic_error("minimum-shadow test failed");
}

int power_bits(int m, int e) {
    std::array<std::uint32_t,600> a{1};
    while (e--) {
        Mask carry=0;
        for (auto &x: a) {
            Mask t=Mask(x)*m+carry;
            x=std::uint32_t(t);
            carry=t>>32;
        }
        check(!carry);
    }
    for (int i=int(a.size());i-->0;)
        if (a[i]) return 32*i+int(std::bit_width(a[i]));
    throw std::logic_error("nonpositive power");
}

struct Run {
    const int n, N;
    Mask families=0, ties=0, tests=0, active=0, transfer=0, dense=0;
    std::array<int,65> F{}, limit{}, strong{}, cut_floor{}, level_floor{};
    // n <= 6 gives h <= 10. 64*2520 clears the dyadic truncations
    // and every class size. The entry-rate denominator is kept separately.
    using Int = std::int64_t;
    using Fees = std::array<Int,8>;
    static constexpr Int scale=64*2520;
    std::array<std::array<Fees,11>,11> fees{};
    std::array<Mask,64> up{}, down{}, has{};
    int max_size=0;
    Mask above_two=0;

    explicit Run(int d) : n(d), N(1<<d) {
        for (int x=0;x<N;++x) {
            int m=x+1;
            F[m]=F[x]+std::popcount(unsigned(x));
            limit[m]=(power_bits(m,5*m)+14*m+9)/10;
            strong[m]=(power_bits(m,m)+4*m+1)/2;
            cut_floor[m]=(power_bits(m,47*m)+142*m+93)/94;
            level_floor[m]=(power_bits(m,5*m)+16*m+9)/10;
            for (int y=0;y<N;++y) if ((x&y)==x) {
                up[x]|=bit(y);
                down[y]|=bit(x);
            }
            for (int i=1;i<N;i*=2) if (x&i) has[i]|=bit(x);
        }
        // Each fee is 2*min(1,t*j) - (1-gamma*tau(t*j))*2F(j)/j.
        // We compute the values for every class size before enumeration.
        for (int h=1;6*h<N;++h) {
            check(h<=10);
            Int den=N-2*h, num=std::max(N/2,4*h);
            for (int j=1;j<=h;++j) for (int r=0;r<8;++r) {
                Int u=(r==7?0:64>>r)*j;
                Int cap=std::min<Int>(64,u);
                Int tau=std::clamp<Int>(128-u,0,64);
                fees[h][j][r]=2*cap*den*(scale/64)
                    -(64*den-num*tau)*(scale/(64*j))*2*F[j];
            }
        }
    }

    Mask shadow(Mask p) const {
        Mask result=0;
        for (;p;p&=p-1) result|=up[std::countr_zero(p)];
        return result;
    }

    bool reduces(Mask p) const {
        for (int s=1;s<N;++s) {
            int k=std::popcount(down[s]);
            bool ok=false;
            for (int t=s;t;t&=t-1) {
                int i=t&-t;
                if (6*std::popcount(shadow(p&has[i]&down[s])&down[s])<k) {
                    ok=true;
                    break;
                }
            }
            if (!ok) return false;
        }
        return true;
    }

    // Inspect every nonzero level of the weight 1/j. Work in the
    // original coordinates, so the level sets are increasing.
    void layers(Mask top, int h, int T, const std::array<int,64>& count,
                const std::array<int,64>& owner) const {
        const int M=N/2;
        std::array<int,11> size{}, bias{};
        for (Mask y=shadow(top);y;y&=y-1) {
            const int z=std::countr_zero(y), j=count[owner[z]];
            ++size[j];
            bias[j]+=2*(std::popcount(unsigned(z))-1)-(n-1);
        }
        int num=1, den=2;
        if (6*h>=M) {
            den=2*(M-h);
            num=std::max(M,4*h);
        }
        int v=0, edge=0;
        for (int j=1;j<=h;++j) {
            check(size[j]%j==0);
            v+=size[j];
            edge+=bias[j];
            check(edge>=(n-1)*v-2*F[v] && edge>=2*v);
            if (6*v<=M) check(edge>=3*v);
            if (6*v>=M) check(2*edge>=M);
            if (5*h<=M) check(2*edge>=5*v);
        }
        check(v==h);
        // t=0 or 1/r. Compare the actual capped variation with
        // the score plus the part of the omission bound left unpaid.
        for (int r: {0,1,2,3,4,8,16,32,64}) {
            const Int t=r ? scale/r : 0;
            Int change=0, unpaid=0;
            for (int j=1;j<=h;++j) if (size[j]) {
                change+=bias[j]*std::min(scale/j,t);
                const Int pay=std::clamp(2*scale/j-t,Int(0),scale/j);
                unpaid+=(den*(scale/j)-num*pay)*(2*F[j])*(size[j]/j);
            }
            check(change*den-unpaid<=T*scale*den);
        }
    }

    void face(Mask p, int i, int h) {
        ++tests;
        Mask top=p&has[i];
        if (!top) { check(!h); return; }
        ++active;
        int b=std::popcount(top), M=N/2;
        Mask projected=(p&~has[i])|(top>>i);
        check(h*std::popcount(projected)<=b*M);
        for (int j=1;j<N;j*=2) if (j!=i)
            check(2*std::popcount(shadow(projected&has[j])&~has[i])>=h);
        // For each superset take the union of the top rows it contains.
        // This is the complement version of intersection closure.
        std::array<int,64> count{}, owner{};
        check(h<=10);
        for (Mask y=shadow(top);y;y&=y-1) {
            int x=0;
            for (Mask z=top&down[std::countr_zero(y)];z;z&=z-1)
                x|=std::countr_zero(z);
            check(top&bit(x));
            ++count[x];
            owner[std::countr_zero(y)]=x;
        }
        constexpr int D=2520; // lcm(1,...,10)
        int O=0, T=-(n-1)*b;
        Fees total{};
        for (Mask z=top;z;z&=z-1) {
            int x=std::countr_zero(z), j=count[x];
            check(0<j && D%j==0);
            O+=2*F[j]*(D/j);
            for (int r=0;r<8;++r) total[r]+=fees[h][j][r];
            T+=2*(std::popcount(unsigned(x))-1);
        }
        for (int d=0;d<=5;++d)
            check((O-(d-1)*b*D)*(1<<d)<=h*D);
        check((T-2*b)*D+O>=0);
        if (5*h<=M) check((2*T-5*b)*D+2*O>=0);
        if (6*h<=M) check((T-3*b)*D+O>=0);
        if (6*h>=M) {
            ++transfer;
            check((2*h-M)*O<=2*(M-h)*T*D);
            check((3*h-M)*O<=(M-h)*T*D);
            for (Int c: total) check(c<=scale*(N-2*h)*T);
        }
        if (7*h>=M) layers(top,h,T,count,owner);
        check(125*(2*b-T)<=14*M && 1000*(b-T)<=37*M && -100*T<=M);
        if (6*h>=M && 5*h<=M) check(-125*T<=M);
        check(192*(-b-T)<=M && -80*T<=M && 500*(b-T)<=23*M &&
              36*(2*b-T)<=5*M && 3*(3*b-T)<=M);
        check(156*(-b-T)<=M && -32*T<=M && 12*(b-T)<=M &&
              6*(2*b-T)<=M && 3*(3*b-T)<=M);
    }

    void test(Mask p, int m, int w) {
        if (!p) return;
        ++families;
        max_size=std::max(max_size,m);
        check(w>=limit[m]);
        // A row from the increasing part has every immediate extension
        // present. Use the whole up-set for this independent count.
        int full=0;
        for (Mask z=p;z;z&=z-1) full+=!(up[std::countr_zero(z)]&~p);
        // The absent singleton rows keep the empty row out of this part.
        // Use the larger count m+1, which tests both versions.
        check(n>=3 && 30*(m+1)<=7*N+15*full && 5*(m+1)<=N+5*full);
        // The original family and the family obtained by adjoining the empty set.
        check(m<64 && w>=cut_floor[m]);
        if (m+1>=5) check(w>=cut_floor[m+1]);
        if (m>=5) check(w>=level_floor[m]);
        if (m+1>=5) check(w>=level_floor[m+1]);
        check(w>=4*(m+1)-6 && 2*w>=9*(m+1)-24);
        above_two+=(w>=strong[m]);
        dense+=(25*m>=N);
        int u=n*m-2*w;
        check(3*m<=N && 3*(u+4*m)<=2*N && 12*(u+3*m)<=5*N &&
              4*(u+2*m)<=N && 64*(u+m)<=9*N && 4992*u<=367*N);
        int least=N;
        std::array<int,64> size{};
        for (int i=1;i<N;i*=2) {
            size[i]=std::popcount(shadow(p&has[i]));
            least=std::min(least,size[i]);
        }
        check(6*least<N);
        Mask before=tests;
        for (int i=1;i<N;i*=2) if (size[i]==least) face(p,i,least);
        ties+=tests-before>1;
    }

    void visit(int x, Mask p, int m, int w) {
        if (!x) { test(p,m,w); return; }
        visit(x-1,p,m,w);
        int r=std::popcount(unsigned(x));
        if (r<3) return;
        for (Mask y=p&~up[x];y;y&=y-1)
            if (!(p&bit(x|std::countr_zero(y)))) return;
        if (reduces(p|bit(x))) visit(x-1,p|bit(x),m+1,w+r);
    }

    void run() {
        visit(N-1,0,0,0);
        std::cout<<n<<' '<<families<<' '<<ties<<' '<<tests<<' '<<active<<' '
                 <<transfer<<' '<<dense<<' '<<max_size<<' '<<above_two<<std::endl;
    }
};

int main() {
    std::cout<<"n families ties minima nonzero transfer dense max_m gap_strictly_above_two\n";
    for (int n=0;n<=6;++n) Run(n).run();
}
