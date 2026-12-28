// Second enumeration. Nodes are recorded by the irreducibles below
// them. Replay the integer constraints separately for every free count.
// --from-653 checks the earlier interval in bridge.md.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#ifdef NDEBUG
#error Enable assertions
#endif

namespace {
using std::min;
using std::max;
constexpr int maxE=14, N=1<<(maxE-1), maxScore=8000;
int base=685, tail=5;
constexpr int top[]={0,0,5042,4983,4881,4666,4316,3740,2980,2273,1698,2122};
int pop(int m){return std::popcount(unsigned(m));}

struct Region {
    int size, cost;
    // Scan every candidate cardinality of the family on the last s columns.
    void make(int s,int score){
        size=cost=100000;
        int den=0,num=0;
        for(int x=0;x<(1<<s);++x)if(pop(x)>=3){
            ++den;
            num+=2*pop(x)-s;
        }
        for(int n=3;n<=(1<<s);++n){
            int bill=max(0,(num*(n-3)+den-1)/den-s-2*(s-4));
            if(top[s]+(107-8*s)*n-8*bill>=score){
                size=min(n,size);
                cost=min(bill,cost);
            }
        }
    }
} region[12][maxScore+1];

int edge, nodes[maxE], isNode[N]={1}, readouts[maxE+1][N], length[maxE+1]={0,1};
int where[maxE], parent[maxE], bucket[N];
int minScore, maxSuffix, floorQ[12];
int64_t families, active, hits[12];

// Upon fixing all remaining coordinates this many rows can still
// give the same exterior. The individual readouts use only r bits.
int peak(int fixed){
    int z=0;
    const int *end=readouts[edge]+length[edge];
    for(auto it=readouts[edge];it<end;++it)bucket[*it&fixed]=0;
    for(auto it=readouts[edge];it<end;++it)z=max(z,++bucket[*it&fixed]);
    return z;
}
void verify(int r,int free,int ordinary,int minimum,int score,int s,int *price){
    auto [g,c]=region[s][score];
    const int all=(1<<r)-1;
    for(int outside=0;outside<=all;++outside){
        int reps=r-pop(outside), C=0, ways=0;
        if(reps>s||reps+free+ordinary<s)continue;
        for(int j=0;j<r;++j)if(!(outside&(1<<j)))C-=price[j];
        for(int a=max(0,s-reps-ordinary);a<=min(free,s-reps);++a){
            int b=C-a*(edge+1)-(s-reps-a)*minimum;
            if(b<c)continue;
            if(!ways)ways=peak(outside);
            int L=ways*(1<<a);
            if(L*(1<<(14-s))<(base+1)/2)continue;
            // h*t <= (s-2)(m-e) + b + (h-alt)*bad.
            int h=(s-2)*g+c;
            assert(h>=s && h>=2*(s-2)*L);
            int alt=base==653?(g-g/2)*(s-2)+2:s;
            assert(g>=2 && h>=alt);
            int64_t credit=int64_t(L)*((base-edge)*(s-2)+b+(h-alt)*((b-c)/2));
            assert(credit<int64_t((base+1)/2)*h);
            ++hits[s];
            floorQ[s]=max(floorQ[s],int(credit/h));
        }
    }
}

void analyse(int r){
    ++families;
    int patterns=length[edge];
    if((patterns<<(14-r))<(base+1)/2)return;
    ++active;
    // The smallest cost always occurs on an irreducible. A reducible
    // has at least three proper predecessors including the bottom.
    int price[maxE]{}, ordered[maxE+2]{};
    for(int j=0;j<r;++j){
        int weight=0;
        for(int y=0;y<edge;++y)weight+=1-((nodes[y]>>j)&1);
        assert(weight>0&&weight<edge);
        price[j]=ordered[j]=2*(weight==1?3:weight)+1-edge;
        for(int a=j;a&&ordered[a]<ordered[a-1];--a)
            std::swap(ordered[a],ordered[a-1]);
    }
    for(int k=0;k<=14-r;++k){
        if((patterns<<k)<(base+1)/2)continue;
        const int extra=14-k-r;
        // Place the three smallest coefficients on the three largest charges.
        int v=16*(base-edge), prefix[15]={};
        for(int j=0;j<14;++j){
            int z=j>=14-k?edge+1:ordered[max(0,j-extra)];
            prefix[j+1]=prefix[j]+z;
            v+=z*(j<11?16:j<13?11:0);
        }
        assert(v%2==0&&v>2*5149);
        for(int j=2;j<tail;++j)assert(v>2*(top[j]+(107-8*j)*(1<<(j-1))));
        v/=2;
        assert(v<=maxScore);
        minScore=min(minScore,v);
        for(int s=1;s<=14;++s)if(prefix[s]<=0){
            maxSuffix=max(maxSuffix,s);
            assert(s<12);
            if(s>=tail&&region[s][v].cost<=-prefix[s])
                verify(r,k,extra,ordered[0],v,s,price);
        }
    }
}

// In increasing cardinality, place composite nodes before generators.
// Ties among generators are resolved by their (unique) parent mask.
// For equal parents, break the residual symmetry by first difference.
void extend(int n,int r,int degree,int previous,bool newBit){
    if(n==edge){
        analyse(r);
        return;
    }
    int pending=0;
    for(int j=1;j<r;++j)if(parent[j]==parent[j-1]){
        bool diff=false;
        for(int a=where[j]+1;a<n;++a)
            if(((nodes[a]>>(j-1))^(nodes[a]>>j))&1){diff=true;break;}
        if(!diff)pending|=1<<j;
    }
    int *u=readouts[n], *next=readouts[n+1];
    auto visit=[&](int x,int q,int d,bool gen){
        assert(q>0&&q<=(1<<(r+int(gen))));
        length[n+1]=q;
        assert(!isNode[x]);
        isNode[x]=1;
        nodes[n]=x;
        if(gen){
            parent[r]=x^(1<<r);
            where[r]=n;
        }
        extend(n+1,r+int(gen),d,gen?parent[r]:x,gen);
        isNode[x]=0;
    };
    for(int a=0;a<length[n];++a){
        int x=u[a];
        if(isNode[x]||(x&pending&~(x<<1)))continue;
        int d=pop(x);
        if(d<degree||(d==degree&&(newBit||x<=previous)))continue;
        int q=0;
        for(int j=0;j<length[n];++j){
            int z=x&u[j];
            if(z==x||isNode[z])next[q++]=u[j];
        }
        visit(x,q,d,false);
    }
    for(int a=0;a<n;++a){
        int x=nodes[a], d=pop(x)+1;
        if(d<degree||(d==degree&&newBit&&x<previous)||(x&pending&~(x<<1)))continue;
        int q=length[n];
        std::copy_n(u,q,next);
        for(int j=0;j<length[n];++j)if((u[j]&x)==x)
            next[q++]=u[j]|(1<<r);
        visit(x|(1<<r),q,d,true);
    }
}
}

int main(int argc,char **argv){
    assert(argc==1||argc==2);
    bool early=argc==2&&std::string(argv[1])=="--from-653";
    if(early){base=653;tail=4;}
    int stop=early?9:argc==1?maxE:std::stoi(argv[1]);
    assert(7<=stop&&stop<=maxE);
    for(int s=tail;s<12;++s)for(int v=5150;v<=maxScore;++v)
        region[s][v].make(s,v);
    for(edge=early?5:7;edge<=stop;++edge){
        minScore=maxScore;
        families=active=maxSuffix=0;
        std::fill_n(floorQ,12,0);
        std::fill_n(hits,12,0);
        extend(1,0,0,0,false);
        assert(active>0);
        std::cout<<"Edges "<<edge<<", representations "<<families<<", viable "<<active
                 <<", minimum score "<<minScore<<", maximum stop "<<maxSuffix<<'\n';
        for(int s=tail;s<=maxSuffix;++s)if(hits[s])
            std::cout<<"  size "<<s<<", allocations "<<hits[s]<<", floor "<<floorQ[s]<<'\n';
        std::cout.flush();
    }
    std::cout<<"Verified through "<<stop<<" edges\n";
}
