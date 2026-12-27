// All nonempty union-closed families on each labelled ground set
// of size 1 to 5. No frequency or minimal-counterexample filter.
// C++20. Generate complements as in ../projection/exhaustive.cpp.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <source_location>
#include <array>
#include <vector>

using Mask = std::uint64_t;
using std::popcount;
constexpr Mask bit(int i){return Mask(1)<<i;}
void check(bool ok,std::source_location loc=std::source_location::current()){
 if(!ok)throw std::logic_error("check failed at line "+std::to_string(loc.line()));
}
template<class F> inline void each(Mask a,F f){
 while(a){f(std::countr_zero(a));a&=a-1;}
}
int d,n;
Mask all,contains[5],allowed[32][32],lower[32];
Mask families,eligible,arcs,steps,fixed,stars,strictly_greater;
bool subset(Mask x,Mask y){return !(x&~y);}
struct Columns{
 Mask col[5]={}, minimal=0,maximal=0;
 int degree=0;
 bool sep=true,star=true;
 explicit Columns(Mask f){
  for(int i=0;i<d;++i){
   col[i]=f&contains[i];
   degree=std::max(degree,popcount(col[i]));
   if(!col[i]||col[i]==f)sep=false;
   for(int j=0;j<i;++j)if(col[i]==col[j])sep=false;
  }
  if(!sep)return;
  for(int i=0;i<d;++i){
   int down=0,up=0;
   for(int j=0;j<d;++j)if(i!=j){
    down+=subset(col[j],col[i]);
    up+=subset(col[i],col[j]);
   }
   if(!down)minimal|=bit(i);
   if(!up)maximal|=bit(i);
   if(up>1)star=false;
  }
 }
};
void remove_top(Mask f,const Columns& c){
 ++stars;
 Mask deleted=bit(n-1);
 for(int i=0;i<d;++i){
  int w=0;
  each(f&~contains[i],[&](int x){w|=x;});
  check((bit(w)&f)&&!(bit(w)&deleted));
  deleted|=bit(w);
 }
 check(popcount(deleted)==d+1);
 for(int i=0;i<d;++i){
  int absent=popcount(deleted&~contains[i]);
  check(absent==((c.maximal&bit(i))?1:2));
  check(popcount(c.col[i]&~deleted)+d<=c.degree);
 }
}
void examine(Mask f){
 ++families;
 Columns c(f);
 if(!c.sep)return;
 ++eligible;
 check(f&bit(n-1));
 bool unchanged=true;
 each(c.minimal,[&](int y){
  Mask step=bit(y);
  check(f&bit((n-1)^int(step)));
  for(int i=0;i<d;++i){
   if(i==y||!subset(c.col[y],c.col[i]))continue;
   ++arcs;
   Mask src=c.col[i]&~c.col[y]&~(f>>step);
   if(!src)continue;
   unchanged=false;
   ++steps;
   Mask target=(f^src)|(src<<step);
   check(popcount(target)==popcount(f));
   check((target&~all)==0);
   each(target,[&](int j){each(target,[&](int k){check(target&bit(j|k));});});
   Columns b(target);
   check(b.sep&&b.degree<=c.degree);
   int added=0;
   for(int j=0;j<d;++j){
    int diff=popcount(b.col[j])-popcount(c.col[j]);
    check(diff==(j==y?popcount(src):0));
    added+=diff;
   }
   check(added>0);
   strictly_greater+=added;
  }
 });
 if(unchanged){++fixed;check(c.star);}
 if(c.star)remove_top(f,c);
}
void visit(Mask f,Mask next){
 each(next,[&](int x){
  Mask g=f|bit(x),cand=0;
  each(lower[x]&g,[&](int z){cand|=allowed[x][z];});
  Mask a=0;
  each(g,[&](int i){a|=bit(n-1-i);});
  examine(a);
  if(cand&next)visit(g,cand&next);
 });
}
void arms(){
 std::vector<std::pair<int,int>> list[32];
 for(int x=0;x<32;++x)for(int y=0;y<32;++y)list[x|y].emplace_back(x,y);
 Mask pairs=0,far=0,both=0;
 for(const auto& w:std::array<std::array<int,5>,5>{
     {{1,1,1,1,1},{0,2,3,0,4},{1,2,4,8,16},{5,7,9,11,13},{18,19,20,21,22}}}){
  int s[32]={};
  for(int i=0;i<32;++i)each(Mask(i),[&](int j){s[i]+=w[j];});
  for(int z=0;z<32;++z)for(auto [x,y]:list[z])for(auto [a,b]:list[z]){
   ++pairs;
   check(2*s[z]==s[x]+s[y]+s[x^y]);
   check(s[x|a]+s[x|b]==s[z]+s[x|(a&b)]);
   int lo=std::min({s[x],s[y],s[a],s[b]}),hi=std::max({s[x],s[y],s[a],s[b]});
   // Twice the four-score midpoint and the smallest tolerance.
   int c=lo+hi,e=hi-lo;
   if(2*s[x^y]>12*e){
    ++far;
    check(2*s[z]>c+5*e);
    check(2*std::max(s[x|a],s[x|b])>c+e);
   }
   if(2*std::min(s[x^a],s[x^b])>12*e){
    ++both;
    check(2*std::min(s[x|a],s[x|b])>c+e);
   }
  }
 }
 check(pairs==500000&&far&&both);
 std::cout<<pairs<<" weighted pairs of decompositions, "<<far<<" far, "
          <<both<<" far from both second rows\n";
}
int main(){
 for(int x=0;x<32;++x){
  for(int i=0;i<5;++i)if(x&(1<<i))contains[i]|=bit(x);
  for(int y=0;y<32;++y){
   if((x&y)==x)lower[y]|=bit(x);
   if(y>x)allowed[x][x&y]|=bit(y);
  }
 }
 for(d=1;d<=5;++d){
  families=eligible=arcs=steps=fixed=stars=strictly_greater=0;
  n=1<<d;all=bit(n)-1;
  visit(0,all);
  const Mask known[]={0,3,13,121,4959,2771103};
  check(families==known[d]);
  std::cout<<d<<" coordinates, "<<families<<" families, "<<eligible<<" eligible, "
           <<arcs<<" moves tested, "<<steps<<" effective ("<<strictly_greater
           <<" rows moved), "<<fixed<<" stationary, "<<stars<<" deletion tests\n";
 }
 arms();
 std::cout<<"PASS\n";
}
