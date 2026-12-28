// Second order enumeration for double.md, using the representation
// by irreducibles in ideals.cpp. Try all possible total free counts.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif

namespace {
using namespace std;
constexpr int maxE=11, N=1<<(maxE-1);
int pop(int m){return popcount(unsigned(m));}
bool first;
constexpr int high=200000;
int limit, minimum;
using Data=array<int,3>;
map<pair<int,int>,int> totals[15];

int edge, nodes[maxE], isNode[N]={1}, readouts[maxE+1][N], length[maxE+1]={0,1};
int where[maxE], parent[maxE], bucket[N];
int64_t families, active;

// Upon fixing all remaining coordinates this many rows can still
// give the same exterior. The individual readouts use only r bits.
int peakCount(int fixed){
    int z=0;
    const int *end=readouts[edge]+length[edge];
    for(auto it=readouts[edge];it<end;++it)bucket[*it&fixed]=0;
    for(auto it=readouts[edge];it<end;++it)z=max(z,++bucket[*it&fixed]);
    return z;
}

int score(int count,int* array,int inside){
    assert(3<=count&&count<=14);
    int a=-100,b=-100,c=-100,total=inside-edge;
    for(int i=0;i<count;++i){
        int t=array[i];
        total+=t;
        if(t>=a){c=b;b=a;a=t;}
        else if(t>=b){c=b;b=t;}
        else if(t>=c)c=t;
    }
    int sum=16*total-16*a-5*(b+c);
    assert(sum%2==0);
    return sum/2;
}
void analyse(int r){
    ++families;
    int dim=14+int(first), cost=edge+int(first), need=first?351:343;
    if((length[edge]<<(dim-r))<need)return;
    int p[16], floor=cost;
    for(int j=0;j<r;++j){
        int n=0;
        for(int i=0;i<edge;++i)if(!(nodes[i]&(1<<j)))++n;
        assert(n>0&&n<edge);
        int m=(first&&n==1)?3:n;
        p[j]=2*m-cost+2*int(first);
        floor=min(floor,p[j]);
    }
    if(first&&floor>0)return;
    ++active;
    int all=(1<<r)-1,ways[N]={};
    for(int free=0;free<=dim-r;++free){
        if((length[edge]<<free)<need)continue;
        int extra=dim-r-free;
        int sorted[16]={};
        copy_n(p,r,sorted);
        fill_n(sorted+r,free,cost);
        fill_n(sorted+r+free,extra,floor);
        sort(sorted,sorted+dim);
        minimum=min(minimum,score(14,sorted,0));
        int prefix=0;
        for(int s=1;s<=14;++s){
            prefix+=sorted[s-1];
            if(prefix>limit*s)break;
            if(s<4)continue;
            int remain=14-s;
            // Fix the outside representatives. Distribute all other
            // places between free and additional coordinates.
            for(int out=0;out<=all;++out){
                int outside=pop(out);
                if(outside>remain||outside+free+extra<remain)continue;
                int in=0,peak=floor,q[16]{},number=0;
                for(int i=0;i<r;++i){
                    if(out&(1<<i))q[number++]=p[i];
                    else {in+=p[i];peak=max(peak,p[i]);}
                }
                for(int z=max(0,remain-outside-extra);z<=min(free,remain-outside);++z){
                    int a=free-z, b=extra-remain+outside+z;
                    int c=in+a*cost+b*floor;
                    if(first)c-=min((a?cost:peak),(edge==10?3:cost));
                    if(c>s*limit)continue;
                    if(!ways[out])ways[out]=peakCount(out);
                    int per=ways[out]*(1<<a);
                    if(per*(1<<remain)<need)continue;
                    int v=0;
                    if(remain>=3){
                        fill_n(q+number,z,cost);
                        fill_n(q+number+z,remain-number-z,floor);
                        v=score(remain,q,c);
                    }
                    auto it=totals[s].try_emplace({c,v},per).first;
                    it->second=max(per,it->second);
                }
            }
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
void calculate(){
    minimum=high;
    families=active=0;
    // Supremum of the possible price deficit per coordinate in
    // a partner order. The tested pairs are listed in double.md.
    if(first){
        int t=edge==5?11:edge<=7?10:16-edge;
        limit=t-2;
    }else{
        int r=edge==11?5:max(7,min(10,16-edge));
        limit=r-5;
    }
    extend(1,0,0,0,false);
    assert(active&&minimum<high);
    cout<<(first?"first ":"second ")<<edge<<" "<<minimum<<'\n';
    int kept=0;
    for(int s=4;s<=14;++s){
        vector<Data> v;
        for(auto [key,capacity]:totals[s]){
            auto [charge,sum]=key;
            bool discard=false;
            for(auto [c,x,y]:v)
                if(c<=charge&&x<=sum&&y>=capacity){discard=true;break;}
            if(!discard)v.push_back({charge,sum,capacity});
        }
        vector<Data> lines;
        for(auto [c,x,y]:v)lines.push_back({-y,c,x});
        sort(lines.begin(),lines.end());
        for(auto [l,c,x]:lines)cout<<s<<" "<<-l<<" "<<c<<" "<<x<<'\n';
        kept+=int(v.size());
        totals[s].clear();
    }
    cout.flush();
    cerr<<(first?"First ":"Second ")<<edge<<", representations "<<families
        <<", viable "<<active<<", retained "<<kept<<'\n';
}
}

int main(){
    first=true;
    for(edge=5;edge<=10;++edge)calculate();
    first=false;
    for(edge=3;edge<=11;++edge)calculate();
}
