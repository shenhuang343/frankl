// Last-position inequalities for band.md, with common scalar routines from suffix.cpp.
// Compile with signed overflow checks enabled, as in eighth.md. All divisions are directed.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using I=long long;
using Wide=__int128_t;
using Vec=vector<I>;
constexpr I S=100000000000LL, u=S/1000, phi=161803398875LL;

constexpr I L0=1460*u; // empty-row numerator, fixed for the entire run
constexpr I infinity=9000000000000000LL;
constexpr int N=4000;
void demand(bool ok,const char* label="invalid data"){
    if(!ok)throw runtime_error(label);
}
I floor_ratio(Wide v,I d){
    demand(d>0);
    Wide z=v/d;
    if(v<0 && v%d) --z;
    demand(z<(Wide(1)<<62) && z>-(Wide(1)<<62));
    return I(z);
}
I lo(I x,I y=1,I d=S){return floor_ratio(Wide(x)*y,d);}
I hi(I x,I y=1,I d=S){return -lo(-x,y,d);}
I divlo(I x,I d){return lo(x,1,d);}
I divhi(I x,I d){return hi(x,1,d);}
struct Range { I a,b; };
Range lg0(I x,I y){
    // log(x/y) for 1 <= x/y <= 2. Evaluate 19 terms at both endpoints.
    demand(y>0 && y<=x && x<=2*y);
    I l=lo(x-y,S,x+y),h=hi(x-y,S,x+y);
    I a=lo(l,l),b=hi(h,h);
    I low=0,high=1;
    for(int k=37;k>=1;k-=2){
        low=2*S/k+lo(low,a);
        high=divhi(2*S,k)+hi(high,b);
    }
    return {lo(low,l),hi(high,h)+1};
}
Range lg(I x){
    static const auto ln2=lg0(2,1);
    demand(x>0 && x<=2000*S);
    I y=S,e=0;
    while(x<y){x*=2;--e;}
    while(x>=2*y){y*=2;++e;}
    auto [l,h]=lg0(x,y);
    return {l+e*(e>0?ln2.a:ln2.b),h+e*(e>0?ln2.b:ln2.a)};
}
Range exponential(I x){
    // Taylor on [0, 1/4] at scale 10^16. Take a reciprocal for negative x.
    demand(-32*S<=x && x<=S);
    constexpr I D=10000000000000000LL;
    I a=D,b=D,t=abs(x);
    for(I j=14;j>=1;--j){
        a=D+lo(a,t,128*j*S);
        b=D+hi(b,t,128*j*S);
    }
    ++b;
    if(x<0){
        I n=lo(D,D,b);
        b=hi(D,D,a);
        a=n;
    }
    for(int j=0;j<7;++j){a=lo(a,a,D);b=hi(b,b,D);}
    return {lo(a,S,D),hi(b,S,D)};
}
I entropy(I x){return !x?0:max(0LL,-hi(x,lg(x).b));}
I homogeneous(I x){return max(0LL,lo(S+x,lg(S+x).a)+entropy(x));}
I ambiguous(I w){
    static map<I,I> memo;
    if(auto it=memo.find(w);it!=memo.end())return it->second;
    demand(0<=w&&w<=S);
    return memo[w]=homogeneous(exponential(lo(3270*u,lo(w,w))-hi(8320*u,w)).a);
}
constexpr I golden=38196*(S/100000);
constexpr I lines[][2]={{0,0},{2103,2},{4201,4},{7283,7},{10289,10},{13223,13},{16086,16},
{19800,20},{24280,25},{28591,30},{32742,35},{36741,40},{40596,45},{44313,50},
{47900,55},{51363,60},{54708,65},{57941,70},{64088,80},{69843,90},{75239,100},
{82727,115},{89566,130},{97805,150},{106901,175},{114880,200},{123247,230},
{130535,260},{138907,300},{147686,350},{156365,410},{164623,480},{172290,560},
{179303,650},{185665,750},{191888,870},{197389,1000},{202598,1150},{208209,1350},
{212751,1550},{217383,1800},{221872,2100},{227652,2600},{233564,3300},{239950,4500}};
I bound(I q,I one,I h){
    demand(0<=one && one<=q && h>=0);
    // All lines are certified by the scalar subdivision.
    const I scale=q-one;
    int l=0,r=int(size(lines))-1;
    while(l<r){
        int i=(l+r)/2;
        if((lines[i+1][0]-lines[i][0])*scale>1000*(lines[i+1][1]-lines[i][1])*h)l=i+1;
        else r=i;
    }
    return lo(golden,one)+max(0LL,lo(lines[l][0],scale,1000000)-hi(lines[l][1],h,1000));
}
constexpr int caps[][17]={
    {75,1840,7,232,50,12,211,31,20,193,20,30,181,14,50,167,9},
    {100,1997,7,238,54,12,216,34,20,198,22,30,185,16,50,171,10},
    {125,2156,7,243,59,12,220,38,20,202,24,30,189,17,50,174,11},
    {150,2316,7,248,64,12,226,41,20,207,26,30,193,19,50,178,12},
    {175,2475,7,253,69,12,230,45,20,211,29,30,198,20,50,182,13},
    {200,2635,7,258,75,12,236,48,20,216,31,30,202,22,50,186,14},
    {225,2793,7,262,81,12,241,52,20,221,34,30,206,24,50,190,16},
    {250,2949,7,267,86,12,245,57,20,226,37,30,211,26,50,194,17},
    {275,3104,7,271,92,12,251,61,20,231,40,30,216,28,50,199,18},
    {300,3256,7,275,98,12,255,66,20,236,43,30,220,31,50,203,20},
    {400,3835,7,285,121,12,272,84,20,254,57,30,239,41,50,220,27},
    {500,4360,7,282,141,12,282,103,20,268,73,30,256,53,50,237,35}};
I capped(I alpha,I q,I lambda,I denom,I prev,I v,I h,I T){
    const I R=lo(golden,q)-hi(lambda,100,T-100);
    for(auto const& item:caps)if(v<=item[0]*u){
        I b=hi(h,S,denom)+prev;
        for(int j=2;j<17;j+=3){
            I mass=b+h*item[j];
            if(hi(item[j+1],mass,1000)<=R)
                alpha=max(alpha,lo(R-hi(item[j+2],mass,1000),T-100,T));
        }
        break;
    }
    return alpha;
}
struct Box {
    int index,reserve,charge,mode,M,n;
    I goal,p0,p1,h1,w1,t,r,curvature,mj,mk;
    array<I,N+1> Y,J;
    I q,lambda,empty,H,lowEntropy=0,nFee=0,capEntropy=0;
    bool read(){
        if(!(cin>>index))return false;
        cin>>reserve>>charge>>mode>>M>>n>>goal>>p0>>p1>>h1>>w1>>t>>r>>curvature>>mj>>mk;
        cin>>lowEntropy>>nFee;
        demand(nFee>=0&&(n==17||nFee==0));
        demand(index>=0&&index<1797&&reserve>=0&&reserve<=1700);
        demand(charge>=-1&&charge<=5000&&(n!=15||charge==-1));
        for(auto &x:Y)cin>>x;
        for(auto &x:J)cin>>x;
        demand(cin.good() && M==729&&n>=15&&n<=17 && p0>=0&&p0<=p1&&p1<=500);
        demand(w1>=0&&w1<=500&&h1>=70&&h1<=1000&&r>=0&&t>=0&&curvature>=0);
        q=S-p1*u;
        if(p1>0)capEntropy=-lo(q,lg(q).a)-lo(S-q,lg(S-q).a);
        lambda=hi(phi,S-p0*u);
        empty=lo(L0,S,M*h1*u);
        H=lg(M*h1*u).b+1780*p1*(u/1000)+3270*w1*(u/1000)-lo(lo(L0,lg(L0).a),S,M*h1*u);
        demand(0<empty && empty<q);
        return true;
    }
};
// T is in hundredths here and in all fixed-point routines (eta = 100/T).
struct Discount {
    static constexpr int ratio=1000;
    array<I,ratio+1> input{},output{};
    array<I,4> five{};
    I uniform[10][11]{};
    int T;
    I root(I x,I y) const {
        return exponential(lo(lg(x).a-lg(y).b,100,T)).a;
    }
    Discount(int T1):T(T1){
        demand(600<=T && T<=2000);
        for(I i=1;i<=ratio;++i){
            I x=i*(S/ratio);
            input[i]=homogeneous(x);
            I a=exponential(hi(lg(x).b,T,T-100)).b;
            I z=exponential(hi(lg(S+a).b,T-100,T)).b;
            output[i]=max(0LL,S+x-z);
        }
        const int code[]={0,1,3,5,7},weights[]={1,1,6,6,14};
        for(int i=0;i<5;++i){
            I sum=0;
            for(int m=0;m<8;++m){
                int k=0;
                for(int j=0;j<5;++j)if((code[i]&~m)==(code[j]&~m))k+=weights[j];
                sum+=root(weights[i]*S,k*S)*((m==0||m==7)?3:1);
            }
            int z=i<2?0:(i<4?1:2);
            five[z]=(i==1||i==3)?min(five[z],sum/12):sum/12;
        }
        for(int r=1;r<=9;++r)for(int e=6;e<=8;++e){
            I sum=0;
            for(int j=0;j<r;++j){
                I v=(1<<j)*S;
                v=min(v,S+(r==1?0:hi(e-1,j*S,r-1)));
                I a=v/S,b=v%S;
                sum+=lo(S-b,root(S,a*S))+lo(b,root(S,(a+1)*S));
            }
            uniform[r][e]=sum/r;
        }
    }
    I chord(I a,I b,const array<I,ratio+1>& v) const {
        if(b>a)swap(a,b);
        if(b==0)return 0;
        demand(a>0 && b>0);
        I l=b*ratio/a,w=b*ratio-l*a;
        I c=lo(v[l],a);
        if(w)c+=lo(w,v[l+1]-v[l]);
        return max(0LL,c);
    }
};
const Discount& fees(int T){
    static map<int,Discount> tab;
    return tab.try_emplace(T,T).first->second;
}

// Pointwise minimum of affine prices with nonnegative integer arguments.
#ifdef RATIONAL_HULL
// Independent envelope. Keep intersections as fractions, binary
// search the retained lines by exact adjacent evaluations.
struct Hull {
    struct Line { I a,b; };
    vector<Line> lines;
    void add(I a,I b){
        demand(b>=0);
        while(!lines.empty()){
            auto [v,w]=lines.back();
            demand(w>=b);
            if(w==b){
                if(v<=a)return;
                lines.pop_back();
                continue;
            }
            if(lines.size()==1)break;
            auto [x,y]=lines[lines.size()-2];
            if(Wide(v-x)*(w-b)<Wide(a-v)*(y-w))break;
            lines.pop_back();
        }
        lines.push_back({a,b});
    }
    I get(I x)const{
        demand(!lines.empty()&&0<=x&&x<=S);
        auto y=[&](int i){return Wide(lines[i].a)*S+Wide(lines[i].b)*x;};
        int a=0,b=int(lines.size())-1;
        while(a<b){
            int c=(a+b)/2;
            if(y(c)<y(c+1))b=c;
            else a=c+1;
        }
        return floor_ratio(y(a),S);
    }
};
#else
struct Hull {
    struct Line {I start,a,b;};
    vector<Line> lines;
    // Insert a+b*x/S. The slope decreases as the base score increases.
    void add(I a,I b){
        demand(b>=0);
        I first=0;
        while(!lines.empty()){
            auto [z,c,d]=lines.back();
            demand(d>=b,"nonmonotone slope");
            if(a<=c){lines.pop_back();continue;}
            if(a-c>d-b)return;
            I y=hi(a-c,S,d-b);
            if(y<=z){lines.pop_back();continue;}
            first=y;
            break;
        }
        lines.push_back({first,a,b});
    }
    I get(I x) const {
        demand(!lines.empty() && 0<=x && x<=S);
        auto it=upper_bound(lines.begin(),lines.end(),x,[](I y,const Line& l){return y<l.start;});
        --it;
        return it->a+lo(it->b,x);
    }
};
#endif
struct Prices {
    I kappa=0;
    array<Hull,13> h;
};

// High conditional entropies. Minimize a linear price over the mesh in b.
I penalty(I k,I l,I g,int j,I h){
    I best=0;
    for(I a=2;a<=(1<<j);++a){
        I v=min(l/2,I(sqrt(k*k*a)));
        demand(v*v<=k*k*a && 2*v<=l);
        I z=v*u;
        best=max(best,hi(h,hi(z,z))-z+hi(l*u,693148*(S/1000000))+hi(g*u,lg(a*S).b));
    }
    return best+2*hi(k*u,k*u);
}
Vec tails(const Box& E,I th,I credit){
    static map<array<I,5>,Vec> cache;
    array<I,5> name={E.M,E.p1,E.h1,th,credit};
    if(auto it=cache.find(name);it!=cache.end())return it->second;
    const I a[][3]={{0,0,0},{230,650,0},{275,1100,198},{285,1600,236},{290,2300,268},
                 {235,2550,252},{185,2550,218},{150,2550,192},{115,2550,165},{95,2550,139}};
    const I b[][3]={{0,0,0},{210,600,0},{230,900,151},{240,1300,188},{240,1800,220},
                 {230,2250,218},{205,2550,206},{170,2550,183},{135,2550,162},{110,2550,145}};
    const auto A=E.q<585*u?b:a;
    const I step=u/4;
    I mid=infinity,raw=infinity;
    vector<pair<I,I>> high;
    demand(0<th&&th<450&&0<=credit&&credit<=3000);
    for(I x=th*u;x<694*u;x+=step){
        I base=E.M*lo(x,bound(E.q,E.empty,x+step));
        I z=max(0LL,x-194*u),bonus=lo(z,z,S+hi(S,S,E.M*E.empty));
        raw=min(raw,base+bonus);
        I v=base+lo(credit*u,x);
        if(x<450*u)mid=min(mid,v);else high.emplace_back(x,v);
    }
    Vec z(10),result(10);
    for(int j=1;j<=9;++j){
        auto [k,l,g]=A[j];
        z[j]=penalty(k,l,g,j,hi(E.h1*u,S,L0));
        I v=0,slope=0;
        for(int i=j;i>0;--i){
            slope+=A[i][2];
            I cost=infinity,c=(slope+A[i][1])*u;
            for(auto [x,y]:high)cost=min(cost,y+lo(c,x));
            v+=cost-z[i];
        }
        result[j]=max(raw*j,min(mid+result[j-1],v));
    }
    return cache[name]=result;
}
I segmentPrice(I l,int i,I step){return lo(l,min(S,(l<0?i+1:i)*step));}
bool stopWithinPass(int pass,I sum,I goal){return pass>0 && sum>goal;}
// The pivot is the first low-entropy position of edge count at most eight.
// afterPivot records a lower bound on the edge count after deleting the pivot.
int pivot=0,afterPivot=0;

struct Omission {
    I v=0,t=0;
    int count=0;
    I prob=0;
};
struct Cell {
    const Box& E;
    Omission omit;
    const Discount& D;
    int G,T;
    I step;
    Vec nu,V,slack,marked,topIn,topOut;
    vector<vector<pair<I,I>>> edges;
    Cell(const Box& box,int mesh,int den,Omission omission):
      E(box),omit(omission),D(fees(den)),G(mesh),T(den),step(S/G),
      nu(G+1),V(G+1),slack(G+1),marked(G+1),topIn(G+1),topOut(G+1),edges(G+1){
        demand(G>=10&&N%G==0);
        I factor=exponential(-divhi(E.curvature,8*N*N)).a;
        for(int i=0;i<=G;++i){
            I x=infinity,a=-infinity,b=-infinity;
            int upper=min(N,(i+1)*(N/G));
            for(int j=i*(N/G);j<=upper;++j){
                x=min(x,E.Y[j]);
                a=max(a,E.J[j]);
                b=max(b,E.J[N-j]-lo(E.r,j*S/N));
            }
            I s=upper*S/N;
            nu[i]=lo(exponential(-hi(1780*u,s)-hi(3270*u,hi(s,s))).a,S,E.h1*u);
            V[i]=lo(x,factor);
            slack[i]=E.mj-a;
            marked[i]=E.mk-b;
            demand(min({slack[i],marked[i],V[i],nu[i]})>=0,"grid");
        }
        for(int i=0;i<=G;++i){
            int j=max(G-i-1,0);
            topIn[i]=D.chord(nu[j],nu[G],D.input);
            topOut[i]=D.chord(V[j],E.Y[N],D.output);
        }
        if(omit.v){
            I ex=exponential(-omit.v).a;
            for(int i=0;i<=G;++i){
                slack[i]=0;
                V[i]=lo(ex,V[i]);
            }
        }
    }
    // Dual estimate for a prescribed number of nonempty internal rows.
    I reduction() const {
        I v=omit.v,t=omit.t,x=omit.prob;
        I ex=S-exponential(-v).b;
        I factor=exponential(-divhi(E.curvature,8*N*N)).a;
        I z=infinity;
        for(int i=0;i<=N;++i){
            int j=min(i+1,N);
            I L=lo(min(E.Y[i],E.Y[j]),factor);
            I s=j*S/N;
            I F=exponential(-hi(1780*u,s)-hi(3270*u,hi(s,s))).a;
            z=min(z,lo(L,ex)+lo(F,t)+E.mj-max(E.J[i],E.J[j]));
        }
        return omit.count*z+lo(t,L0)-hi(t,E.M*hi(E.h1*u,x))-hi(v,E.M*hi(x,x));
    }
    // A dual bound for the event of an all-zero prefix.
    I zeros(int count,I x) const {
        I result=0;
        demand(count>=2&&0<=x&&x<=S);
        for(I c=250;c<=12000;c+=250){
            I y=c*u;
            I z=infinity;
            for(int j=0;j<=G;++j)z=min(z,V[j]+slack[j]+lo(lo(E.h1*u,y),nu[j]));
            I mass=(count-1)*z+lo(y,L0)-hi(y,E.M*hi(E.h1*u,x));
            if(mass<=0)continue;
            for(I v=100*u;v<=3*S;v+=100*u){
                I val=lo(S-exponential(-v).b,mass)-hi(v,E.M*hi(x,x));
                result=max(result,val);
            }
        }
        return result;
    }
    I mark(int i,I l) const {return marked[i]+segmentPrice(l,i,step);}
    I line(I l) const {
        if(!l)return 0;
        I z=infinity;
        for(int i=0;i<=G;++i)z=min(z,mark(i,l));
        return z;
    }
    I middle(I l,I a) const {
        static map<array<I,5>,pair<I,I>> memo;
        array<I,5> name={E.q,E.lambda,E.M,T,a};
        if(!memo.count(name)){
            I direct=infinity,small=0;
            for(I x=0;x<694*u;x+=u/4){
                I y=x+u/4;
                I b=bound(E.q,0,y);
                if(x>=8*u)direct=min(direct,E.M*lo(x,b)+lo(a*u,x));
                else small=min(small,lo(y,divlo(((T-100)*b-100*E.lambda)*E.M,T)+a*u));
            }
            memo[name]={direct,small};
        }
        auto [direct,small]=memo.at(name);
        I m=infinity;
        for(int i=0;i<=G;++i)m=min(m,mark(i,l)+topOut[i]);
        return max(0LL,min(direct,small+m-line(l)));
    }
    // Price paid for a middle position at output denominator 16.
    map<pair<I,I>,Vec> prices;
    static constexpr int gran=10, cut=130;
    I rich(I l,I cred,int r){
        constexpr int Tmid=1600, e=15;
        int U=r?min(T,Tmid):Tmid;
        auto& table=prices[{l,U}];
        if(table.empty()){
            auto& Dm=fees(Tmid);
            I disc=fees(U).root(S,e*S);
            I subtract=line(l);
            for(int k=0;k<=cut;k+=gran) table.push_back(infinity);
            for(int i=0;i<=G;++i){
                int j=max(G-i-1,0);
                I highout=Dm.chord(V[j],E.Y[N],Dm.output),debit=mark(i,l)-subtract;
                Vec bestOrdinary(table.size(),infinity);
                for(int z=0;z+i<=G;++z){
                    int b=z+i,h=min(b+1,G);
                    I x=Dm.chord(nu[z],nu[h],Dm.input);
                    I y=lo(disc,Dm.chord(V[z],min(V[b],V[h]),Dm.output));
                    for(int k=0;k<=cut;k+=gran)bestOrdinary[k/gran]=min(bestOrdinary[k/gran],y+lo(k*u,x));
                }
                for(int k=0;k<=cut;k+=gran){
                   I val=lo(disc,highout)+lo(k*u,topIn[i])+debit+(e-1)*bestOrdinary[k/gran];
                   table[k/gran]=min(table[k/gran],val);
                }
            }
        }
        I best=infinity;
        for(I b=0;b<694*u;b+=u/4){
            I y=b+u/4,z=bound(E.q,0,y);
            I direct=E.M*lo(z,b)+lo(cred*u,b);
            if(direct>=best)continue;
            if(b<75*u){
                I a=E.M*divlo((Tmid-100)*z-100*E.lambda,Tmid)+cred*u;
                for(int k=0;k<=cut;k+=gran){
                    I price=a-E.M*k*u;
                    direct=max(direct,table[k/gran]+lo(price,price>0?b:y));
                }
            }
            best=min(best,direct);
        }
        return best;
    }
    I prefix(int k,int r,int threshold,int floorH,I level,I l) {
        I result=r==k?0:tails(E,threshold,0)[k-r];
        if(level==0)return result;
        if(level<=910){
            I f=middle(l,level);
            if(floorH==1500&&f<hi(level*u,570*u))floorH=930;
            if(3*f<hi(level*u,floorH*u))return result;
            I total=f*(E.n-3-k)-hi(level*u,E.H-floorH*u);
            if(k>r)total+=tails(E,threshold,level)[k-r];
            return max(result,total);
        }
        I ans=result;
        for(I a=1200;a<=level;a+=100){
            I f=rich(l,a,r);
            I pay=0;
            if(floorH>=930){
                pay=lo(a*u,930*u)+lo(min(a*u,E.M*132*u/100),I(floorH-930)*u);
                if(floorH==1500)pay=min(pay,f+lo(a*u,930*u));
            }
            I total=(E.n-3-k)*f+min(pay,3*f)-hi(a*u,E.H);
            if(k>r)total+=tails(E,threshold,a)[k-r];
            ans=max(ans,total);
        }
        return ans;
    }
    void prepare(int i){
        if(!edges[i].empty())return;
        edges[i].reserve(G-i+1);
        for(int j=0;j+i<=G;++j){
            int k=j+i,h=min(k+1,G);
            auto b=D.chord(V[j],min(V[k],V[h]),D.output);
            edges[i].emplace_back(D.chord(nu[j],nu[h],D.input),b);
        }
    }

    array<vector<Prices>,10> prepared;
    // For at least seventeen columns a base in a direction of size
    // below eight can be charged in at most three directions in total.
    I pay(int i,int r,I alpha,I kappa,I weight){
        if(prepared[r].empty())prepared[r].resize(G+1);
        auto& p=prepared[r][i];
        if(p.kappa!=kappa){
            prepare(i);
            p=Prices();p.kappa=kappa;
            auto& h=p.h;
            I k=min(kappa,2*E.t/r);
            // Some adjacent slopes can differ by one rounding unit.
            I before=infinity;
            bool sorted=true;
            for(auto [x,y]:edges[i]){if(x>before)sorted=false;before=x;}
            vector<I> order;
            if(!sorted){
                for(int j=0;j+i<=G;++j)order.push_back(j);
                sort(order.begin(),order.end(),[&](I a,I b){return edges[i][a].first>edges[i][b].first;});
            }
            for(int s=0;s+i<=G;++s){
                int j=sorted?s:int(order[s]);
                auto [x,y]=edges[i][j];
                I fee=slack[j]/r,share=slack[j]/min(3,r),L=j*step,H=min(S,L+step);
                I a=share+lo(D.five[0],y),b=share+lo(D.five[1],y);
                I c=share+lo(D.uniform[r][6],y);
                h[0].add(a,x);h[1].add(b,x);
                h[2].add(a+lo(kappa/2,L),x);h[3].add(b-hi(kappa,H),x);
                h[4].add(c,x);h[5].add(c+lo(k/2,L),x);h[6].add(c-hi(k,H),x);
                I a7=share+lo(D.uniform[r][7],y),a8=fee+lo(D.uniform[r][8],y);
                h[7].add(a7,x);
                h[9].add(a7+lo(k/2,L),x); h[10].add(a7-hi(k,H),x);
                h[11].add(a8+lo(k/2,L),x);h[12].add(a8-hi(k,H),x);
                h[8].add(fee+lo(D.uniform[r][8],y),x);
            }
        }
        demand(kappa>0);
        auto y=[&](int j){return p.h[j].get(alpha);};
        I w=max(0LL,S-(i+1)*step);
        I b5=lo(D.five[2],topOut[i])+max(2*(y(0)+y(1)),2*(y(2)+y(3))+lo(kappa,w));
        I z=y(4);
        I b6=lo(D.uniform[r][6],topOut[i])+max(5*z,2*(y(5)+y(6))+lo(min(kappa,2*E.t/r),w)+z);
        I b7=lo(D.uniform[r][7],topOut[i])+max(6*y(7),2*(y(9)+y(10)+y(7))+lo(min(kappa,2*E.t/r),w));
        I b8=lo(D.uniform[r][8],topOut[i])+max(7*y(8),2*(y(11)+y(12))+3*y(8)+lo(min(kappa,2*E.t/r),w));
        return weight+lo(alpha,topIn[i])+min({b5,b6,b7,b8});
    }


    map<array<I,4>,vector<array<Hull,3>>> memo2;
    vector<vector<I>> minima;
    I discount(int b,int e,int room)const{
        demand(1<=b&&b<=9&&e>=5&&room>=1);
        static map<array<int,4>,I> cache;
        auto key=array{T,b,e,room};
        auto& f=cache[key];
        if(f)return f;
        for(int k=0;k<b;++k){
            I x=min(I(e)*S,(I(room)<<k)*S);
            x=min(x,S*room+(b>1?hi(max(0,e-room),k*S,b-1):0LL));
            I a=x/S,y=x%S;
            f+=lo(S-y,D.root(S,a*S))+lo(y,D.root(S,(a+1)*S));
        }
        return f/=b;
    }
    I ordinary(int i,int r,I alpha,I d,bool two,I k=0){
        auto& lines=memo2[{r,d,two,k}];
        if(lines.empty())lines.resize(G+1);
        auto& h=lines[i];
        if(h[0].lines.empty()){
            if(two&&minima.empty()){
                for(int a=0;a<=G;++a){
                    Vec t;t.reserve(G+1-a);
                    I f=infinity;
                    for(int b=a;b<=G;++b)t.push_back(f=min(f,V[b]));
                    minima.emplace_back(move(t));
                }
            }
            vector<array<I,3>> dots;
            bool sorted=true;
            for(int z=0;z+i<=G;++z){
                int y=z+i,m=min(G,y+1+(two?i+1:0));
                I x=D.chord(nu[z],nu[m],D.input);
                I out=D.chord(V[z],two?minima[y][m-y]:min(V[y],V[m]),D.output);
                if(z&&dots.back()[0]<x)sorted=false;
                dots.push_back({x,slack[z]/r+lo(d,out),z*step});
            }
            if(!sorted)sort(dots.rbegin(),dots.rend());
            for(auto [x,y,s]:dots){
                h[0].add(y,x);
                if(k){
                    h[1].add(y+lo(k/2,s),x);
                    h[2].add(y-hi(k,min(S,s+step)),x);
                }
            }
        }
        auto z=h[0].get(alpha);
        if(!k)return z;
        I rem=max(0LL,S-(i+1)*step);
        return max(4*z,2*(h[1].get(alpha)+h[2].get(alpha))+lo(k,rem));
    }
    I bill(int i,int r,int j,I alpha,I w,int e,bool two){
        if(E.n==15){
            I d=discount(r,15,1);
            return w+lo(alpha,topIn[i])+lo(d,topOut[i])+14*ordinary(i,r,alpha,d,false);
        }
        const int b=pivot?pivot:r;
        int k0=two?r-b:b;
        int init=two?1<<(b-1):1;

        I m=w+lo(alpha,topIn[i]);
        I k=min(700*u,2*E.t/r);
        // Only the case a=5 certifies EXACTLY five edges. All other
        // shifted sums pay for the possible degree deficit.
        auto base=[&](int a,int n,int extras,int room){
            I d=discount(k0,n+extras,room);
            I ordinary1=ordinary(i,r,alpha,d,false);
            I covered=ordinary(i,r,alpha,d,false,a==5?800*u:k);
            I result=m+lo(d,topOut[i])+max((n-1)*ordinary1,(n-5)*ordinary1+covered);
            if(extras) result+=extras*ordinary(i,r,alpha,d,true);
            return result;
        };
        if(two){
            I result=infinity;
            // Five actual edges leave three to five distinct projected pairs.
            // t is their number of collisions. All extras project elsewhere.
            for(int t=0;t<=2;++t)
                result=min(result,base(6,5,e-5+t,init+t));
            I d=discount(k0,e,init);
            result=max(result,m+lo(d,topOut[i])+2*ordinary(i,r,alpha,d,false)+(e-3)*ordinary(i,r,alpha,d,true));
            return result;
        }
        if(pivot==j){
            I result=infinity;
            if(afterPivot==9)return base(8,8,0,1);
            demand(afterPivot==11);
            for(int t=5;t<=7;++t)result=min(result,base(t,t,0,1));
            return result;
        }
        return base(e,e,0,1);
    }
    I trial(int i,int r,int j,I threshold,I prev,I cap,I kappa,I weight,I target){
        if(weight>=target)return target;
        I v=min(S,(i+1)*step);
        I denom=ambiguous(min(j*v,divhi(cap*j,r)));
        I y=threshold,slope=0;
        for(int it=0;it<7;++it){
            I d=max(E.empty,E.q-hi(y,S,denom)-prev);
            I a=bound(E.q,d,y);
            if(a<=slope)break;
            slope=a;y=min(y,hi(target-weight,S,slope*E.M));
        }
        I alpha=divlo((T-100)*slope-100*E.lambda,T);

        bool two=pivot&&j>pivot;
        int e=two?afterPivot:9;
        alpha=capped(alpha,E.q,E.lambda,denom,prev,two?min(S,2*v):v,y,T);
        I loss=min(0LL,E.M*lo(alpha,y));
        if(E.n>=17)return clamp(pay(i,r,max(0LL,alpha),kappa,weight)+loss,weight,target);
        I v0=bill(i,r,j,max(0LL,alpha),weight,e,two)+loss;
        return clamp(v0,weight,target);
    }
    I least(int r,int j,I th,I past,I cap,I kappa,I price,I target,I prec){
        I v=target;
        I prev=hi(722*u,past);
        for(int i=0;i<=G;++i){
            I weight=mark(i,price);
            if(weight>=v)continue;
            auto test=[&](I goal){return trial(i,r,j,th*u,prev,cap,kappa,weight,goal);};
            I x=test(v),y=v;
            while(y-x>prec){
                I mid=x+(y-x)/2,a=test(mid);
                if(a>=mid)x=mid;
                else{y=mid;x=max(x,a);}
            }
            v=x;
        }
        return v;
    }
    // Under failure of the overall target, all other positions retain their
    // certified minima even when this one only uses the direct entropy bound.
    I ceiling(int r,int j,I theta,I past,I cap,I price,I budget) const {
        I prev=hi(722*u,past),result=0;
        for(int i=0;i<=G;++i){
            I weight=mark(i,price);
            if(weight>budget)continue;
            I v=min(S,(i+1)*step);
            I denom=ambiguous(min(j*v,divhi(cap*j,r)));
            I y=theta,slope=0;
            for(int it=0;it<9;++it){
                I d=max(E.empty,E.q-hi(y,S,denom)-prev);
                I a=bound(E.q,d,y);
                if(a<=slope)break;
                slope=a;
                y=min(y,hi(budget-weight,S,slope*E.M));
                if(y<=result)break;
            }
            result=max(result,y);
            if(result==theta)break;
        }
        return result;
    }
    bool feedback=false;
    I tighten(const Vec& th,int r,I base,I right,I price,I goal){
        I sum=base;
        Vec low(r),y(r);
        for(int j=0;j<r;++j)y[j]=th[j]*u;
        for(int pass=0;pass<4;++pass){
            I past=0;
            bool changed=false;
            for(int j=0;j<r;++j){
                if(pass){
                    I budget=goal-sum+low[j];
                    I v=ceiling(r,j+1,y[j],past,right,price,budget);
                    if(v<y[j]){y[j]=v;changed=true;}
                }
                I x=least(r,j+1,divhi(y[j],u),past,right,800*u,price,2500*u,u/10);
                if(!pass||x>low[j]){sum+=x-low[j];low[j]=x;changed=true;}
                past+=y[j];
                // Prices can be negative. Complete the first pass in full.
                if(stopWithinPass(pass,sum,goal))break;
            }
            // When sum is still insufficient, the entire pass ran.
            // Compare the new ceilings with the same total entropy floor.
            if(E.n<=16&&sum<=goal){
                I delta=E.lowEntropy-((E.n-r)*E.capEntropy+past);
                if(delta>0){feedback=true;return goal+delta;}
            }
            if(!changed||sum>goal)break;
        }
        return sum;
    }
    I refined(const Vec& th,int r,int floorH,I level,I goal,I offset){
        int k=int(th.size());
        demand(r>0 && r<=k);
        feedback=false;
        I x=infinity,left=0;
        for(I right:{500,560,610,660,720,780,860,1000}){
            I price=(left?600*u-(left-500)*4*u:(r<5?300:650)*u)+offset;
            I base=-infinity;
            for(I l=max(0LL,price);l<=3500*u;l+=100*u){
                I H=prefix(k,r,k==r?0:int(th[r]),floorH,level,l);
                base=max(base,H+(E.n-r)*line(l)-l+lo(l-price,left*u));
            }
            I value=tighten(th,r,base,right*u,price,goal);
            x=min(x,value);left=right;
            if(x<=goal)break;
        }
        return x;
    }
    I attempt(const Vec& th,int r,int floorH,I level,I lambda,I kappa,bool split,I prec,I goal){
        int k=int(th.size());
        I H=prefix(k,r,k==r?0:int(th[r]),floorH,level,lambda);
        if(!r){demand(lambda==0);return H;}
        const Vec ticks=split?Vec{530,600,660,720,780,860,1000}:Vec{1000};
        const I target=goal+u/10;
        I result=infinity,lower=0,base=H+(E.n-r)*line(lambda)-lambda;
        for(auto right:ticks){
            I price=max(0LL,lambda-(lower<530?0:(lower-480)*3*u));
            I total=base+lo(lambda-price,lower*u),past=0;
            const I limit=divhi(target-total,r)+600*u;
            for(int j=1;j<=r&&total<target;++j){
                total+=least(r,j,th[j-1],past,right*u,kappa,price,min(limit,target-total),prec);
                past+=th[j-1]*u;
            }
            lower=right;
            result=min(result,total);
            if(result<=goal)break;
        }
        return result;
    }
};
struct Method {int G,T,l4,l5,l6,l7;bool split;I precision;};
const Method runs[]={{100,9,900,900,900,900,false,2*u},
    {200,9,850,850,850,850,false,u},
    {400,9,500,800,1250,1250,true,u/4},
    {500,8,800,800,1200,1200,true,u/4},
    {500,9,1350,1350,1350,1350,true,u/4},
    {500,9,400,650,950,1350,true,u/10}, {500,9,500,700,1100,1550,true,u/10}};
constexpr I gain=800*u;
struct Suite {
    Box& E;
    Omission omit;
    map<pair<int,int>,Cell> memo;
    Cell& cells(int G,int T){return memo.try_emplace({G,T},E,G,T,omit).first->second;}
    int solve(const Vec& th,int r,I floorH,I level,I goal,I& excess){
        demand(floorH>=0&&level<=3000);
        int which=-1;
        I sum=0;
        for(int j=0;j<r;++j)sum+=th[j]*u;
        if(E.n<=16){
            I delta=E.lowEntropy-((E.n-r)*E.capEntropy+sum);
            if(delta>0){excess=delta;return 16;}
        }else{
            E.n=17;while(E.n<=E.M/2&&(E.n-r)*E.capEntropy+sum<E.lowEntropy)++E.n;
            goal-=(E.n-17)*E.nFee;
        }
        if(E.n==15&&(floorH<930||(E.p0>=380&&E.p1<=445))){
            // Fifteen actual edges at each middle position.
            for(int t:{900,1100}){
                I got=cells(200,t).attempt(th,r,floorH,2600,0,gain,false,u/20,goal);
                excess=max(excess,got-goal);
                if(excess>0)return t==900?17:18;
                if(!r)break;
            }
        }
        for(auto [G,T,a,b,c,d,split,eps]:runs){
            ++which;
            I l=(r<=3?0:r==4?a:r==5?b:r==6?c:d)*u;
            I got=cells(G,100*T).attempt(th,r,floorH,level,l,gain,split,eps,goal);
            excess=max(excess,got-goal);
            if(excess>0)return which;
        }
        if(r>0)for(int T:{900,1000,950,1050,800,850,775}){
            ++which;
            for(I offset:{0,-250,250}){
                auto& c=cells(500,T);
                I got=c.refined(th,r,floorH,level,goal,u*offset);
                excess=max(excess,got-goal);
                if(excess>0){
                    return c.feedback?15:which;
                }
            }
        }
        return -1;
    }
};

void controls(){
    demand(Wide(phi)*(phi-S)>Wide(S)*S && Wide(phi-1)*(phi-1-S)<Wide(S)*S);
    demand(golden+phi<2*S);
    // On [.2,.3] a negative slope gives its minimum at .3.
    demand(segmentPrice(-300*u,2,S/10)==-90*u,"negative price");
    demand(segmentPrice(300*u,2,S/10)==60*u,"positive price");
    demand(segmentPrice(-300*u,10,S/10)==-300*u,"last cell");
    // The initial partial sum 1.1 followed by -.2 would miss a goal of 1.
    demand(!stopWithinPass(0,1100*u,S),"incomplete pass");
    demand(!stopWithinPass(1,S,S)&&stopWithinPass(1,S+1,S));
    auto z=lg(2*S);
    demand(z.a>=693147*u/1000 && z.b<=693148*u/1000);
    for(I a:{S/8,S/2,S,3*S/2,2*S}){
        auto l=lg(a);
        demand(exponential(l.a).a<=a&&exponential(l.b).b>=a);
    }
    Hull h;h.add(5,13);h.add(5,12);h.add(7,8);h.add(14,3);h.add(16,0);
    for(I i=0;i<=1000;++i){
        I x=i*u;
        demand(h.get(x)==min({5+lo(13,x),5+lo(12,x),7+lo(8,x),14+lo(3,x),16LL}));
    }
}
void ordered(const Vec& v){
    I last=450;
    for(I t:v){
        demand(t>0&&t<450&&t<=last,"threshold order");
        last=t;
    }
}

// A complete schedule is fixed before the low count is known.
const Vec fifteen{55,50,43,37,35,32,26};
const Vec seven{37,37,37,36,35,32,26};
const Vec eight{36,35,34,33,32,31,30,26};
const Vec nine{40,38,36,35,34,33,32,30,26};
struct Record {
    I checked=0,tests=0,margin=infinity;
    array<I,19> techniques{};
    void note(int how,I extra) {
        demand(extra>0&&how>=0&&how<int(techniques.size()));
        margin=min(margin,extra);
        ++tests;
        ++techniques[how];
    }
    void summary(string tag)const{
        if(!checked)return;
        cout<<tag<<" schedules "<<checked<<" cases "<<tests<<" methods";
        for(auto x:techniques) cout<<' '<<x;
        cout<<" min "<<margin<<'\n';
    }
};
Record lowSeven,lowEight,lowNine,paidEight,zeros14,zeros15;
I smallZero=0,weakCount=0,lowerCount=0;
bool schedule(Suite& test,const Vec& th,I goal,Record& summary,bool required=true){
    auto& E=test.E;
    Record copy=summary;
    ++copy.checked;
    const int k=int(th.size());
    // A pivot beyond the low positions is recorded by zero.
    for(int r=0;r<=k;++r){
        int stop=E.n==16?r:0;
        for(pivot=0;pivot<=stop;++pivot){
            for(afterPivot=11;afterPivot>=(pivot?9:11);afterPivot-=2){
                I extra=-infinity;
                int method=test.solve(th,r,E.reserve,830,goal,extra);
                if(method<0) {
                    if(required)cerr<<"row "<<E.index<<" p "<<E.p0<<" k "<<k<<" low "<<r
                        <<" pivot "<<pivot<<" afterPivot "<<afterPivot<<" deficit "<<-extra<<'\n';
                    return false;
                }
                copy.note(method,extra);
            }
        }
    }
    summary=copy;
    return true;
}

bool internal(Box& E,Omission o,Record& report) {
    Suite test{E,o,{}};
    I adjusted=E.goal-test.cells(100,900).reduction();
    if(adjusted<0){
        ++lowerCount;
        return true;
    }
    return schedule(test,eight,adjusted,report);
}
bool certify(Box& E){
    if(E.goal<0)return true;
    Suite test{E,{},{}};
    if(E.n==15)return schedule(test,fifteen,E.goal,lowSeven);
    I reduced=E.goal-E.M*max(0,E.charge)*(u/1000);
    if(E.n==16){
        if(E.charge<0)return schedule(test,seven,E.goal,lowSeven);
        if(E.charge>0){
            // No free eight within thirteen forces at least 146 internal rows.
            ++smallZero;
            if(test.cells(100,900).zeros(146,200*u)<=E.goal){
                cerr<<"zero estimate on thirteen, row "<<E.index<<'\n';
                return false;
            }
            if(!schedule(test,seven,reduced,lowSeven))return false;
        }
        return schedule(test,eight,E.goal,lowEight);
    }
    // First try eight free positions, independent of the chosen prefix.
    if(schedule(test,eight,E.goal,lowEight,E.charge<=0))return true;
    if(E.charge<=0)return false;
    ++weakCount;
    if(!schedule(test,eight,reduced,paidEight))return false;
    if(!schedule(test,nine,E.goal,lowNine))return false;
    if(!internal(E,{550*u,1250*u,119,200*u},zeros14))return false;
    if(E.reserve==1500&&!internal(E,{500*u,1400*u,283,390*u},zeros15))return false;
    return true;
}
int main(int argc,char** argv){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    demand(argc==2,"supply 15, 16 or 17 and the matching stream");
    const int n=stoi(argv[1]);
    demand(n==15||n==16||n==17);
    controls();
    for(const auto& t:{fifteen,seven,eight,nine})ordered(t);
    int direct=0,failed=0,prior=-1;
    Box E;
    for(int j=0;j<1827;++j){
        demand(E.read()&&E.n==n&&E.index>=prior&&E.index<=prior+1,"incomplete stream or row order");
        prior=E.index;
        direct+=E.goal<0;
        if(!certify(E))++failed;
    }
    string end;
    demand(prior==1796&&(cin>>end)&&end=="complete"&&!(cin>>end),"termination");
    demand(!failed,"unresolved positions");
    cout<<"Columns "<<(n==17?"17 or more":to_string(n))<<", 1827 boxes, direct "<<direct<<'\n';
    lowSeven.summary("Seven");
    lowEight.summary("Eight");
    paidEight.summary("Eight with prefix credit");
    lowNine.summary("Nine");
    zeros14.summary("Zero prefix, fourteen columns");
    zeros15.summary("Zero prefix, fifteen columns");
    cout<<"Thirteen-column checks "<<smallZero<<", nine-position splits "<<weakCount
        <<", direct internal estimates "<<lowerCount<<'\n';
    cout<<"Passed for every odd size from 701 through 729, scale "<<S<<'\n';
}
