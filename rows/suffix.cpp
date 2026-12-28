// Independent evaluation of the suffix inequalities in weighted.md, eighth.md, lift.md, fourteen.md, fifteen.md, seventh.md and ten.md.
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
bool lift=false,fixed14=false,fixed15=false,sevenEdges=false,tenEdges=false;
int feedbackHits=0;
I L0=S; // empty-row numerator, fixed for the entire run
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
        if(lift)cin>>lowEntropy>>nFee;
        demand(nFee>=0);
        for(auto &x:Y)cin>>x;
        for(auto &x:J)cin>>x;
        demand(cin.good() && M>=601&&M<=900&&n>=13&&n<=30 && p0>=0&&p0<=p1&&p1<=500);
        demand(w1>=0&&w1<=500&&h1>=70&&h1<=1000&&r>=0&&t>=0&&curvature>=0);
        q=S-p1*u;
        if(lift&&p1>0)capEntropy=-lo(q,lg(q).a)-lo(S-q,lg(S-q).a);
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
        for(int r=1;r<=9;++r)for(int e=6;e<=(tenEdges?10:8);++e){
            I sum=0;
            for(int j=0;j<r;++j){
                I v=(1<<j)*S;
                if(e<=7||lift)v=min(v,S+(r==1?0:hi(e-1,j*S,r-1)));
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
struct Prices {
    I kappa=0;
    array<Hull,9> h;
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
bool scan=false;
struct Cell {
    const Box& E;
    const Discount& D;
    int G,T;
    I step;
    Vec nu,V,slack,marked,topIn,topOut;
    vector<vector<pair<I,I>>> edges;
    Cell(const Box& box,int mesh,int den):
      E(box),D(fees(den)),G(mesh),T(den),step(S/G),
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
    I prefix(int k,int r,int threshold,int floorH,I level,I l) const {
        I result=r==k?0:tails(E,threshold,0)[k-r];
        if(level==0)return result;
        I f=middle(l,level);
        if(floorH==1500&&f<hi(level*u,570*u))floorH=930;
        if(3*f<hi(level*u,floorH*u))return result;
        I total=f*(E.n-3-k)-hi(level*u,E.H-floorH*u);
        if(k>r)total+=tails(E,threshold,level)[k-r];
        return max(result,total);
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

    I direct(int i,int r,I alpha,I kappa,I weight){
        prepare(i);
        I w=max(0LL,S-(i+1)*step);
        I markedGain=weight+lo(alpha,topIn[i]);
        I ret=infinity;
        for(int e=tenEdges?10:sevenEdges?7:5;e<=(tenEdges?10:8);++e){
            I d0=e==5?D.five[2]:D.uniform[r][e];
            I d1=e==5?D.five[0]:d0,d2=e==5?D.five[1]:d0;
            I base=markedGain+lo(d0,topOut[i]);
            I k=e==5?kappa:(e==(sevenEdges?7:6)?min(kappa,2*E.t/r):0);
            I q1=infinity,q2=infinity,m1=infinity,m2=infinity;
            for(int j=0;j+i<=G;++j){
                auto [input,output]=edges[i][j];
                I price=lo(alpha,input)+slack[j]/r;
                I a=price+lo(d1,output),b=e==5?price+lo(d2,output):a;
                q1=min(q1,a);q2=min(q2,b);
                if(k){
                    m1=min(m1,a+lo(k/2,j*step));
                    m2=min(m2,b-hi(k,min(S,(j+1)*step)));
                }
            }
            I v=e==5?2*(q1+q2):(e-1)*q1;
            if(k)v=max(v,2*(m1+m2)+lo(k,w)+(e-5)*q1);
            ret=min(ret,base+v);
        }
        return ret;
    }

    array<vector<Prices>,10> prepared;
    I pay(int i,int r,I alpha,I kappa,I weight){
        if(scan)return direct(i,r,alpha,kappa,weight);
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
                I fee=slack[j]/r,L=j*step,H=min(S,L+step);
                if(tenEdges){
                    h[8].add(fee+lo(D.uniform[r][10],y),x);
                    continue;
                }
                if(sevenEdges){
                    I c=fee+lo(D.uniform[r][7],y);
                    h[4].add(c,x);h[5].add(c+lo(k/2,L),x);h[6].add(c-hi(k,H),x);
                    h[8].add(fee+lo(D.uniform[r][8],y),x);
                    continue;
                }
                I a=fee+lo(D.five[0],y),b=fee+lo(D.five[1],y);
                I c=fee+lo(D.uniform[r][6],y);
                h[0].add(a,x);h[1].add(b,x);
                h[2].add(a+lo(kappa/2,L),x);h[3].add(b-hi(kappa,H),x);
                h[4].add(c,x);h[5].add(c+lo(k/2,L),x);h[6].add(c-hi(k,H),x);
                h[7].add(fee+lo(D.uniform[r][7],y),x);
                h[8].add(fee+lo(D.uniform[r][8],y),x);
            }
        }
        demand(kappa>0);
        auto y=[&](int j){return p.h[j].get(alpha);};
        I w=max(0LL,S-(i+1)*step);
        if(tenEdges)
            return weight+lo(alpha,topIn[i])+lo(D.uniform[r][10],topOut[i])+9*y(8);
        if(sevenEdges){
            I z=y(4);
            I b7=lo(D.uniform[r][7],topOut[i])+max(6*z,2*(y(5)+y(6)+z)+lo(min(kappa,2*E.t/r),w));
            I b8=lo(D.uniform[r][8],topOut[i])+7*y(8);
            return weight+lo(alpha,topIn[i])+min(b7,b8);
        }
        I b5=lo(D.five[2],topOut[i])+max(2*(y(0)+y(1)),2*(y(2)+y(3))+lo(kappa,w));
        I z=y(4);
        I b6=lo(D.uniform[r][6],topOut[i])+max(5*z,2*(y(5)+y(6))+lo(min(kappa,2*E.t/r),w)+z);
        I b7=lo(D.uniform[r][7],topOut[i])+6*y(7);
        I b8=lo(D.uniform[r][8],topOut[i])+7*y(8);
        return weight+lo(alpha,topIn[i])+min({b5,b6,b7,b8});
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
        alpha=capped(alpha,E.q,E.lambda,denom,prev,v,y,T);
        I loss=min(0LL,E.M*lo(alpha,y));
        I v0=pay(i,r,max(0LL,alpha),kappa,weight)+loss;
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
            if(fixed15&&sum<=goal){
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
    map<pair<int,int>,Cell> memo;
    Cell& cells(int G,int T){return memo.try_emplace({G,T},E,G,T).first->second;}
    int solve(const Vec& th,int r,I floorH,I level,I goal,I& excess){
        demand(floorH>=0&&level<=3000);
        int which=-1;
        if(lift){
            I sum=0;
            for(int j=0;j<r;++j)sum+=th[j]*u;
            if(fixed14||fixed15){
                demand(E.n==(fixed14?14:15)&&E.nFee==0);
                I delta=E.lowEntropy-((E.n-r)*E.capEntropy+sum);
                if(delta>0){excess=delta;return size(runs)+5;}
            }else{
                E.n=16;
                while(E.n<=E.M/2 && (E.n-r)*E.capEntropy+sum<E.lowEntropy)++E.n;
                demand(E.n<=E.M/2,"infeasible dimension");
                goal-=(E.n-16)*E.nFee;
            }
        }
        for(auto [G,T,a,b,c,d,split,eps]:runs){
            ++which;
            I l=(r<=3?0:r==4?a:r==5?b:r==6?c:d)*u;
            I got=cells(G,100*T).attempt(th,r,floorH,level,l,gain,split,eps,goal);
            excess=max(excess,got-goal);
            if(excess>0)return which;
        }
        if(lift&&r>0)for(int T:{800,900,850,775}){
            ++which;
            for(I offset:{0,-250,250}){
                auto& c=cells(500,T);
                I got=c.refined(th,r,floorH,level,goal,u*offset);
                excess=max(excess,got-goal);
                if(excess>0){
                    if(c.feedback)++feedbackHits;
                    return which;
                }
            }
        }
        if(sevenEdges&&r>0){
            ++which;
            for(I offset:{0,-250,250}){
                auto& c=cells(1000,900);
                I got=c.refined(th,r,floorH,level,goal,u*offset);
                excess=max(excess,got-goal);
                if(excess>0){
                    if(c.feedback)++feedbackHits;
                    return which;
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
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    bool legacy=false;
    for(int j=1;j<argc;++j){
        string arg=argv[j];
        if(arg=="--scan")scan=true;
        else if(arg=="--legacy")legacy=true;
        else if(arg=="--lift")lift=true;
        else if(arg=="--fourteen")fixed14=true;
        else if(arg=="--fifteen")fixed15=true;
        else if(arg=="--seven-edges")sevenEdges=true;
        else if(arg=="--ten-edges")tenEdges=true;
        else throw runtime_error("options are --legacy, --lift, --fourteen, --fifteen, --seven-edges, --ten-edges and --scan");
    }
    demand(int(legacy)+int(lift)+int(fixed14)+int(fixed15)+int(sevenEdges)+int(tenEdges)<=1);
    if(tenEdges)sevenEdges=true;
    if(sevenEdges)fixed15=true;
    if(fixed14||fixed15)lift=true;
    if(lift)L0=1460*u;
    controls();
    const Vec seven={37,37,37,36,35,32,26},eight={36,35,34,33,32,31,30,26};
    const Vec six={38,37,36,35,32,27},wide={44,44,44,36,35,32,26};
    ordered(wide);
    ordered(six);ordered(seven);ordered(eight);
    const int M=tenEdges?699:sevenEdges?683:fixed14?601:(legacy||fixed15)?651:lift?699:683;
    int count=0,tests=0,active=0,basic=0,aux=0,dual=0,pairs=0,noEight=0;
    I least=infinity,leastEvent=infinity;
    array<int,size(runs)+6> chosen{};
    for(int i=0;i<1797;++i){
        int times=i==368?5:(!legacy&&!fixed14&&i==1558)?3:(!legacy&&!fixed14&&i==1603)?2:1;
        if(lift&&!fixed14){
            if(i==790||i==1590)times=4;
            if(i==789||i==824||i==980||i==1234||i==1369)times=2;
        }
        if(tenEdges&&i==1625)times=2;
        for(int it=0;it<times;++it){
            Box E;
            demand(E.read()&&E.index==i&&E.M==M&&E.n==(fixed14?14:fixed15?15:16),"box order or size");
            if(sevenEdges)demand(E.charge==-1,"seven positions without an extra charge");
            if(fixed15)demand(E.nFee==0,"fifteen-column settings");
            if(fixed14)demand(E.charge==-1&&E.reserve==0&&E.nFee==0,"fourteen-column settings");
            ++count;
            if(E.goal<0){least=min(least,-E.goal);continue;}
            ++active;
            auto H=E.reserve;
            demand(H==0||H==930||H==1500||H==1650||H==1700);
            const I level=fixed14?0:830;
            demand(1320*M>=level*1000);
            Suite engine{E,{}};
            auto test=[&](const Vec& th,I target){
                if(target<0){least=min(least,-target);return;}
                for(int r=0;r<=int(th.size());++r){
                    I z=-infinity;
                    int j=engine.solve(th,r,H,level,target,z);
                    if(j<0){
                        cerr<<"box "<<i<<" low "<<r<<" length "<<th.size()<<" excess "<<z<<"\n";
                        throw runtime_error("insufficient suffix bound");
                    }
                    demand(z>0);
                    ++chosen[j];++tests;
                    least=min(least,z);
                }
            };
            if(E.charge==-1){
                ++basic;
                if(tenEdges&&i==1625){
                    demand(E.mode==16&&E.h1==214+it&&H==1500);
                    test(wide,E.goal);
                }else test((fixed14||fixed15)&&!sevenEdges?six:seven,E.goal);
                continue;
            }
            demand(!legacy&&0<=E.charge&&E.charge<=5000);
            // A missing free suffix forces many rows internal to a set of columns.
            auto &C=engine.cells(200,900);
            auto trace=[&](int rows,I probability){
                I v=C.zeros(rows,probability);
                if(v<=E.goal)cerr<<"zero event at box "<<i<<", excess "<<v-E.goal<<"\n";
                demand(v>E.goal,"zero event");
                leastEvent=min(leastEvent,v-E.goal);
                ++noEight;
            };
            if(fixed15){
                if(!E.charge){
                    demand(E.mode==0||E.mode==1);++pairs;
                }else{
                    demand(E.mode>=2&&(H==1500||H==1650));
                    ++dual;
                    trace(186,200*u);
                    test(six,E.goal-E.charge*(u/1000)*M);
                }
                test(seven,E.goal);
                continue;
            }
            if(!E.charge){
                demand(E.mode==1&&H==930);++pairs;
                trace(364,420*u);
            }else{
                demand(E.mode>=2 && (H==1500||H==1650));
                ++dual;
                if(H==1500){++aux;trace(364,420*u);}
                trace(126,200*u);
                test(seven,E.goal-E.charge*(u/1000)*M);
            }
            test(eight,E.goal);
        }
    }
    string end;
    demand(bool(cin>>end)&&end=="complete"&&!(cin>>end),"incomplete or extra input");
    demand(count==((legacy||fixed14)?1801:tenEdges?1816:lift?1815:1804)&&active==basic+dual+pairs&&least>0);
    demand(noEight==(fixed15?dual:dual+aux+pairs));
    cout<<"Upper odd size "<<M<<"\n";
    if(tenEdges)cout<<"Fifteen columns, ten edges per direction\n";
    cout<<"Boxes "<<count<<", direct "<<count-active<<", suffix "<<active<<"\n";
    if(fixed14){
        demand(basic==active&&noEight==0&&tests==7*active);
        cout<<"Six free columns, ruled out by total entropy "<<chosen.back()<<"\n";
    }else if(sevenEdges){
        demand(basic==active&&noEight==0&&tests==8*active);
        cout<<"Seven free columns, total entropy exclusions "<<chosen.back()
            <<", accepted using updated ceilings "<<feedbackHits<<"\n";
    }else if(fixed15){
        cout<<"Six only "<<basic<<", seven only "<<pairs<<", both "<<dual<<"\n";
        cout<<"Total entropy exclusions "<<chosen.back()<<", accepted using updated ceilings "<<feedbackHits<<"\n";
    }else cout<<"Seven only "<<basic<<", pair "<<pairs<<", triple "<<dual<<", including "<<aux<<" with a pair option\n";
    if(!legacy&&!fixed14&&!sevenEdges){
        demand(leastEvent>0&&noEight>0);
        cout<<"Zero-event checks "<<noEight<<", least excess "<<leastEvent<<" / "<<S<<"\n";
    }
    cout<<"Low-count cases "<<tests<<", methods";
    for(size_t j=0;j<size(runs)+(sevenEdges?5:lift?4:0);++j)cout<<" "<<chosen[j];
    cout<<"\nLeast certified excess "<<least<<" / "<<S<<"\n";
    cout<<"All suffix checks passed\n";
}
