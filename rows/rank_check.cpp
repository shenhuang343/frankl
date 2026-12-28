// Direct checks on all labelled union-closed families in at most five
// columns which contain the full set. No boundary inequality is assumed.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#ifdef NDEBUG
#error Enable assertions
#endif

namespace {
using Rows=uint32_t;
int s,full, weight[32], cube[6], sum[6], count, stopped, outside;
Rows up[32], point[5], subsets[32], rankAt[6];
Rows bit(int x){return Rows(1)<<x;}
int first(Rows X){return std::countr_zero(X);}
int size(Rows X){return std::popcount(X);}
bool stable(Rows H,int x){
    for(Rows z=H;z;z&=z-1)if(!(H&bit(x|first(z))))return false;
    return true;
}
// The maximum union-closed family preserving H under union is exactly
// the set of stable x. By monotonicity use its test at the empty prefix.
bool stop(Rows H){
    Rows F=H;
    for(int x=0;x<=full;++x)if(!(H&bit(x))&&stable(H,x))F|=bit(x);
    for(int i=0;i<s;++i){
        Rows covered=0;
        for(Rows z=F&point[i];z;z&=z-1)covered|=up[first(z)];
        if(6*size(covered)<full+1)return false;
    }
    return true;
}
int cost(Rows H){
    int v=0;
    for(Rows z=H;z;z&=z-1)v+=weight[first(z)];
    return v;
}
void check(Rows H){
    ++count;
    if(!stop(H)){
        if(cost(H)<0)++outside;
        return;
    }
    ++stopped;
    if(!(H&1)&&s>=2)assert(cost(H)>=2);
    for(int j=0;j<=s;++j){
        Rows T=rankAt[j]&H;
        int total=cost(T), must=0;
        for(Rows z=T;z;z&=z-1){
            int x=first(z), common=x;
            for(Rows t=T&subsets[x];t;t&=t-1)common&=first(t);
            must+=size(common);
        }
        assert(total>=must);
        assert(total*cube[j]>=size(T)*sum[j]);
    }
}
void enumerate(int x,Rows h){
    if(x<0){check(h);return;}
    enumerate(x-1,h);
    if(stable(h,x))enumerate(x-1,h|bit(x));
}
}
int main(){
    for(s=1;s<=5;++s){
        full=(1<<s)-1;
        count=stopped=outside=0;
        for(int i=0;i<s;++i)point[i]=0;
        for(int x=0;x<=full;++x){
            weight[x]=2*size(x)-s;
            up[x]=subsets[x]=0;
            for(int y=0;y<=full;++y){
                if((x&y)==x)up[x]|=bit(y);
                if((x&y)==y)subsets[x]|=bit(y);
            }
            for(int i=0;i<s;++i)if(x&(1<<i))point[i]|=bit(x);
        }
        for(int j=0;j<=s;++j){
            rankAt[j]=0;
            for(int x=0;x<=full;++x)if(size(x)>=j)rankAt[j]|=bit(x);
            cube[j]=size(rankAt[j]);
            sum[j]=cost(rankAt[j]);
        }
        enumerate(full-1,bit(full));
        assert(stopped>0 && (s<=2||outside>0));
        std::cout<<s<<" columns, "<<count<<" families, "<<stopped
                 <<" passing the stop, "<<outside<<" with negative charge outside\n";
    }
}
