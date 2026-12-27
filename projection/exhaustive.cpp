// Two sections of an arbitrary intersection-closed family. The order
// need not be greedy. Test every generator and every threshold.
// C++20. Enumeration follows ../paired/exhaustive.cpp.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <source_location>
using Mask = std::uint64_t; using std::popcount; using Int=std::int64_t;
constexpr Mask bit(int i){return Mask(1)<<i;}
inline void check(bool ok,std::source_location p=std::source_location::current()){
 if(!ok)throw std::logic_error("check failed on line "+std::to_string(p.line()));
}
template<class F> inline void each(Mask x,F f){
 while(x){f(std::countr_zero(x));x&=x-1;}
}
Mask below[32],contains[5],above[32],allowed[32][32];
int d,n;
Int count,pairs,queries,subsets,products,tight,locks,unique,corr;
struct Section {
  Mask rows=0,shadow=0,gen[32]={};
  int cl[32]={},sz[32]={},total=0;
};
void examine(Mask fam){
 ++count;
 Section part[5];
 each(fam&~bit(n-1),[&](int row){
   int s=std::countr_one(static_cast<unsigned>(row));
   part[s].rows |= bit(row>>(s+1));
 });
 for(int i=0;i<d;++i){
  auto &u=part[i];
  each(u.rows,[&](int x){u.shadow|=below[x];});
  u.total=popcount(u.shadow);
  each(u.shadow,[&](int y){
    int z=n-1;
    each(u.rows&above[y],[&](int x){z&=x;});
    check((u.rows&bit(z))!=0);
    u.cl[y]=z;
    u.gen[z]|=bit(y);
    ++u.sz[z];
  });
 }
 for(int i=0;i<d-1;++i)for(int r=i+1;r<d;++r){
  auto &u=part[i]; auto &v=part[r];
  if(!u.total || !v.total)continue;
  ++pairs;
  int last=d-i-1,den=1<<last;
  Mask free[5]={};
  // A query at local index j ignores j, the prefix and i.
  each(fam,[&](int row){
    if((row&((1<<i)-1))!=(1<<i)-1)return;
    int tail=row>>(i+1);
    for(int j=0;j<r-i-1;++j)if(!(tail&(1<<j)))
      free[j]|=below[tail|(1<<j)];
  });
  int gap=r-i-1;
  int factor=1<<gap;
  each(u.shadow,[&](int y){
   int t=y>>(gap+1);
   if((y&factor) || !(v.shadow&bit(t)))return;
   ++queries;
   int x=u.cl[y],z=v.cl[t];
   check(!(x&factor) && !((x>>(gap+1))&~z));
   each(u.gen[x],[&](int w){
    ++subsets;
    check(!(w&factor));
    check(v.gen[z]&bit(w>>(gap+1)));
   });
   check(u.sz[x]<=factor*v.sz[z]);
   if(u.sz[x]==factor*v.sz[z])++tight;
   if(v.sz[z]==1){
     check((x>>(gap+1))==t);
     ++locks;
     int fixed=0,num=0;
     for(int j=0;j<gap;++j)if(free[j]&bit(y)){
       ++num;
       if(!(y&(1<<j))){
         ++fixed;
         check(!(x&(1<<j)));
       }
     }
     check(u.sz[x] <= (factor>>fixed));
     if(num==gap){
       ++unique;
       check(x==y && u.sz[x]==1);
     }
   }
  });
  for(int k=1;k<=v.total;++k){
   ++products;
   int a=0,b=0,joint=0;
   each(v.shadow,[&](int y){b+=(v.sz[v.cl[y]]<=k);});
   each(u.shadow,[&](int y){
    a+=(u.sz[u.cl[y]]<=factor*k);
    int t=y>>(gap+1);
    joint+=(!(y&factor) && (v.shadow&bit(t)) && v.sz[v.cl[t]]<=k);
   });
   check(a>=joint && (joint<<(d-r))>=b*u.total);
   if(k==1){
     int mult=1,cd=1;
     for(int j=0;j<gap;++j){
       mult*=popcount(free[j]);
       cd*=den;
       int bound=factor>>(j+1),small=0;
       each(u.shadow,[&](int y){small+=(u.sz[u.cl[y]]<=bound);});
       ++corr;
       check((Int(small)<<(d-r+j+1))*cd>=Int(b)*u.total*mult);
       if(j==gap-1)check((Int(small)<<(d-r))*cd>=Int(b)*u.total*mult);
     }
   }
  }
 }
}
void visit(Mask fam,Mask next){
 each(next,[&](int x){
  Mask f=fam|bit(x),cand=0;
  each(below[x]&f,[&](int z){cand|=allowed[x][z];});
  examine(f);
  if(cand&next)visit(f,cand&next);
 });
}
int main(){
 for(int x=0;x<32;++x){
  for(int i=0;i<5;++i)if(x&(1<<i))contains[i]|=bit(x);
  for(int y=0;y<32;++y){
   if((x&y)==x)below[y]|=bit(x),above[x]|=bit(y);
   if(y>x)allowed[x][x&y]|=bit(y);
  }
 }
 for(d=1;d<=5;++d){
  count=pairs=queries=subsets=products=tight=locks=unique=corr=0;
  n=1<<d;
  visit(0,bit(n)-1);
  const int known[]={0,3,13,121,4959,2771103};
  check(count==known[d]);
  std::cout<<d<<" coordinates, "<<count<<" families, "<<pairs<<" pairs of sections, "
           <<queries<<" pointwise comparisons, "<<tight<<" at equality, "
           <<subsets<<" projections, "<<products<<" cumulative comparisons, "<<locks<<" forced tails, "
           <<unique<<" fully fixed points, "<<corr<<" product bounds\n";
 }
 std::cout<<"PASS\n";
}
