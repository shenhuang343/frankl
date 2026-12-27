// C++20. Check the pairing, the one-step bound and the cumulative
// omission inequality directly on every nonempty intersection-closed
// family in dimensions one through five.
// Extraction to convert to full standalone test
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
Int directs=0, others=0, forced=0, count=0, aggregate=0;
Int comparisons=0;
int n,d;
void examine(Mask fam){
 ++count;
 Mask k=0,gen[32]={}; int cl[32]={},sz[32]={};
 each(fam,[&](int x){k|=below[x];});
 each(k,[&](int y){
  int z=n-1;
  each(fam&above[y],[&](int x){z&=x;});
  check((fam&bit(z))!=0);gen[z]|=bit(y);cl[y]=z;++sz[z];
 });
 for(int i=0;i<d;i++){
  int b=1<<i;
  // The largest downset for which this family supplies witnesses
  // missing i. A query ignores coordinate i.
  Mask l=0;
  each(fam&~contains[i],[&](int z){ l|=below[z]; });
  l|=l<<b;
  int removed[33]={},volume[33]={};
  Mask present=0;
  each(fam,[&](int z){
   int r=sz[z];present|=bit(r);
   volume[r]+=r;
   if(z&b){
    Mask misses=gen[z]&~contains[i];
    check(!(misses&l));
    check(((misses<<b)&gen[z])==(misses<<b));
    removed[r]+=popcount(misses);
   }
  });
  int sum=0,omit=0;
  each(present,[&](int r){
   sum+=volume[r];omit+=removed[r];
   check(2*omit*n<=(n-popcount(l))*sum);
   ++comparisons;
  });
  each(fam&contains[i],[&](int z){
   int r=sz[z],m=popcount(gen[z]&~contains[i]);
   bool dir=fam&bit(z-b);check(dir==(m==0));
   if(dir)++directs;else ++others;
   int t=dir?sz[z-b]:m;
   int s=0,S1=0;
   Mask sources=0;
   each(gen[z]&contains[i],[&](int w){
    int x=cl[w-b];
    if(x!=z)sources|=bit(x);
   });
   each(sources,[&](int x){
    int h=popcount(unsigned(z&~(x|b))),j=sz[x];
    s+=j; S1+=h==1?j:0;
    check((j<<h)+m<=r && j<=t);
   });
   check(s+2*m==r);
   each(sources,[&](int x){
    int h=popcount(unsigned(z&~(x|b))),j=sz[x];
    if(h<2)return;
    ++aggregate;
    int u=0;
    each(z&~(x|b),[&](int q){
     int a=(z-b)^(1<<q);
     if(fam&bit(a)){check((sources&bit(a))&&sz[a]>=j);++u;}
    });
    check(t>=(h+1-u)*j);
    check(S1>=u*j && S1>=j*std::max(0,h+1-t/j));
    if(u>0)++forced;
   });
  });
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
  directs=others=forced=count=aggregate=comparisons=0;
  n=1<<d;
  visit(0,bit(n)-1);
  const int known[]={0,3,13,121,4959,2771103};
  check(count==known[d]);
  std::cout<<d<<" bits, "<<count<<" families, "<<directs<<" direct, "
           <<others<<" without a direct source, "<<aggregate<<" multiple extras, "
           <<forced<<" with at least one restored one-step source, "
           <<comparisons<<" cumulative comparisons\n";
 }
 std::cout<<"PASS\n";
}
