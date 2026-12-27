// Integer certificate generator for the intrinsic rates.
// All endpoints are multiples of 1/N. Floating point supplies a root guess only.
// Run with one argument to write the optional tree for replay.py.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using I = std::int64_t;
using W = __int128;
using std::min;
using std::max;
constexpr I N=1000000000000LL;
constexpr int S=22;
struct Box{ I lo,hi; };
void need(bool cond){if(!cond)throw std::logic_error("invalid integer bound");}
I floorq(W a,I b=N){
 need(b>0 && -W(b)*100000*N<a && a<W(b)*100000*N);
 return I((a-(a<0?b-1:0))/b);
}
I ceilq(W a,I b=N){return -floorq(-a,b);}
I dn(I a,I b){return floorq(W(a)*b);}
I up(I a,I b){return ceilq(W(a)*b);}
I divup(I a,I b){return ceilq(W(a)*N,b);}
I root(W a){
 need(0<=a && a<=W(1000*N)*(1000*N));
 I b=I(std::sqrt((long double)a));
 while(W(b)*b<a)++b;
 need(b==0 || W(b-1)*(b-1)<a);
 return b;
}
// Enclose ln(a/b). The series uses 2 atanh((a-b)/(a+b)) on [1,2].
// The tail after the 35th power is < 2*(1/3)^37*9/(8*37) < 1/N.
Box small(I a,I b){
 need(b<=a && a<=2*b);
 I l=floorq(W(a-b)*N,a+b), h=divup(a-b,a+b);
 I u=dn(l,l), v=up(h,h), L=0,H=1;
 for(I j=1;j<=35;j+=2){
  L+=2*l/j;H+=(2*h+j-1)/j;
  l=dn(l,u); h=up(h,v);
 }
 return {L,H};
}
Box logq(I a,I b=N){
 need(a>0 && b>0);
 static const Box two=small(2,1);
 if(a<b){auto t=logq(b,a);return {-t.hi,-t.lo};}
 I k=0;
 while(a>2*b){b*=2;++k;}
 auto t=small(a,b);return {t.lo+k*two.lo,t.hi+k*two.hi};
}
Box ent(I a){
 need(0<=a && a<=N);
 if(a==0 || a==N)return {0,0};
 auto r=logq(N,a),s=logq(N,N-a);
 return {dn(a,r.lo)+dn(N-a,s.lo),up(a,r.hi)+up(N-a,s.hi)};
}
struct Tilt { I t2,mean,end; };
struct Order {
 I gain,base,T,q2,sharp;
 std::vector<Tilt> tilts;
};
struct Band{
 I a,b,F,D,t2sq;
 std::array<Order,S+1> row;
 Band(I low,I high):a(low),b(high){
  need(38196*(N/100000)<=a && a<=b && 2*b<=N);
  const I q=N-b,Q=N-a,x=N-2*a;
  auto ha=ent(a), hb=ent(b);
  F=floorq(W(a)*Q/N*logq(Q,a).lo,x);
  D=up(N-dn(q,q),logq(2*N-b).hi)-dn(dn(q,q),logq(N,q).lo);
  I t2=logq(2*N-b,q).hi;
  t2sq=up(t2,t2);
  I lo=q,hi=Q,H=N,T=0,C=up(b,q),qq=up(Q,Q),power=qq+C;
  auto logb=logq(N,b).lo;
  for(I s=2;s<=S;++s){
   lo=dn(lo,q);hi=up(hi,Q);
   T=up(T,qq)+H;
   H=up(H,qq)+power;
   power=up(power,qq+C);
   need(2*hi<N && lo>0);
   auto &r=row[s];
   r.gain=N-min(N,max(divup(s*logq(N,N-hi).hi,logb),divup(ent(hi).hi,ha.lo)));
   r.base=ent(lo).lo-hb.hi;
   r.sharp=0;
   if(s==2 || (s==3 && W(3)*q*q>=W(N)*N)){
    I k=floorq(W(N)*(logb-s*logq(N,N-hi).hi),qq);
    I z=floorq(W(N)*(ha.lo-ent(hi).hi),C);
    r.sharp=max(I(0),min(k,z));
   }
   r.T=T; r.q2=dn(lo,lo);
   for(I j:{25,18,31,22,27,15,35,20,40,24,28,26,29,21,23,16,17,19,14,13,12,11,33,38,45}){
    auto t=logq(j,10);
    I a0=dn(N-hi,t.lo)-logq(10*N+b*(j-10),10*N).hi;
    r.tilts.push_back({up(t.hi,t.hi),a0,up(t.hi,min(s*b,N)-(N-hi))});
   }
  }
 }
};
// The last two cases use ell / J <= 1 and <= 3/2, respectively.
I lambda_hi(I b,int mode){
 I d=b-4*(N/10), z=b-38196*(N/100000);
 I full=518*(N/1000)+ceilq(W(27)*d,100)+7*up(d,d);
 if(mode==0)return full;
 if(mode==1)return min(full,b+ceilq(z,3)+16*up(z,z));
 if(mode==2)return ceilq(N,6);
 return N/50;
}
I cost(I R,int mode){
 return mode<2?0:(mode==2?R:ceilq(3*R,2));
}
I saving(I b,I l){
 I x=N-2*b, z=dn(x,x), t=4*l;
 return 2*l+(dn(t,2*z+t)/12)
       +dn(t,3*dn(z,z)+3*dn(z,t)+dn(t,t))/30;
}
// B >= y iff both endpoints are >= y and 4(a-y)(R-y) >= w.
bool test_div(const Order &r,I y,I R,I var){
 if(y<=0)return true;
 if(y>R)return false;
 for(auto t:r.tilts){
  if(t.mean<y)continue;
  if(R-t.end>=y || W(4)*(t.mean-y)*(R-y)>=W(t.t2)*var)return true;
 }
 return false;
}
I lower_B(I a,I r,I v){
 I d=a-r;
 return floorq(a+r-root(W(d)*d+W(v)*N),2);
}
struct Cell{
 const Band &c;
 I l,h,h2,plus,positive;
 std::array<I,S+1> var{},prob{},inc{};
 Cell(const Band &band,I bot,I top):c(band),l(bot),h(top),h2(up(h,h)){
  auto [a,b]=Box{c.a,c.b};I v=dn(a,N-a);
  positive=dn(v,v)+dn(l,l);
  plus=saving(b,l);
  for(int s=2;s<=S;++s){
   auto &r=c.row[s];
   var[s]=up(r.T,h2);
   inc[s]=max(dn(plus,r.gain),dn(r.sharp,l));
   if(s>2 && var[s]>0)
    prob[s]=min(divup(var[s],var[s]+r.q2),b+up(N-b,prob[s-1]));
   if(s==3){
    I Q=N-a;
    // The triple event bounds its three residuals simultaneously.
    I mu=up(up(b,N-b),up(Q,Q)+ceilq(3*(3*b-N),2))-dn(l,l);
    I pol=divup(up(b,max(I(0),mu)),floorq(W(N-b)*(4*a-N),2*N));
    prob[s]=min(prob[s],pol);
   }
  }
 }
 I pair(I R)const{
  I Y=dn(min(2*N,floorq(W(R)*N,up(c.b,c.b))),positive);
  const auto &r=c.row[2];
  for(auto t:r.tilts){
   if(t.mean<=Y)continue;
   Y=max({Y,min(t.mean,R-t.end),lower_B(t.mean,R,up(h2,t.t2))});
  }
  I d=R-c.D;
  I e=inc[2]+max(Y-c.D,lower_B(0,d,up(h2,c.t2sq)));
  if(d>0 && W(8)*r.gain*d>=W(c.t2sq)*h)e=max(e,I(0));
  return e;
 }
 bool valid(I R,int mode)const{
  need(R>0 && R<N);
  I a=c.a,b=c.b, x=N-2*a;
  I e=pair(R);
  if(e<0 && 2*b==N)return false;
  I f=floorq(W(e>=0?a:b)*e,e>=0?x:N-2*b)-up(R,lambda_hi(b,mode));
  I v=dn(a,c.F)+f;
  if(v<=0 || dn(x,c.F)+e<=0)return false;
  for(int s=3;s<=S;++s){
   I n=s-2;
   if(n*v>=ceilq(x,2)+e+694*(N/1000)+cost(R,mode))return true;
   auto &r=c.row[s];
   I y=e-dn(n*a-x,c.F)-n*f-r.base-inc[s];
   y+=up(cost(R,mode),prob[s]);
   if(y>0 && !test_div(r,y+(mode?up(R,prob[s]):0),R,var[s]))return false;
  }
  return false;
 }
};
// Nodes split along c or u. Children include their common boundary.
std::map<std::pair<I,I>,Band> bands;
I leaves,depthmax;
std::ofstream tree;
void cover(I a,I b,I l,I h,int mode,int dep){
 auto key=std::make_pair(a,b);
 auto &c=bands.try_emplace(key,a,b).first->second;
 Cell z(c,l,h);
 const I m=(a+b)/2,u=(l+h)/2;
 I tryR=0;
 auto trial=[&](I R){if(tryR==0 && z.valid(R,mode))tryR=R;};
 trial(c.D);
 trial(2*dn(a,a));
 trial(c.D+3*u);
 trial(N*64/1000+m*64/100-N/5);
 for(I j:{175,160,250,320,350,145,135,120,185,285,205,230,150,170,220,265,275,300})
  trial(j*(N/1000));
 if(!tryR && dep>9){
  for(I j=114;j<=368 && !tryR;j+=(j<180?2:5))trial(j*(N/1000));
 }
 if(tryR){
  ++leaves;depthmax=max(depthmax,I(dep));
  if(tree.is_open())tree<<tryR<<'\n';
  return;
 }
 if(dep>50){
  std::cerr<<"unresolved "<<mode<<" "<<a<<" "<<b<<" "<<l<<" "<<h<<"\n";
  throw std::runtime_error("coverage incomplete");
 }
 if((b-a)*2>h-l){
  need(a<m && m<b);
  if(tree.is_open())tree<<"c\n";
  cover(a,m,l,h,mode,dep+1);cover(m,b,l,h,mode,dep+1);
 }else{
  need(l<u && u<h);
  if(tree.is_open())tree<<"u\n";
  cover(a,b,l,u,mode,dep+1);cover(a,b,u,h,mode,dep+1);
 }
}
int main(int argc,char **argv){
 if(argc==2){tree.open(argv[1]);need(tree.good());}
 for(int mode:{0,1,2,3}){
  leaves=depthmax=0;
  cover(38196*(N/100000),N/2,0,N/4,mode,0);
  std::cout<<std::array<const char*,4>{"Full","Hamming","Log","3/2"}[mode]<<": "<<leaves<<" leaves, depth "<<depthmax<<std::endl;
 }
 if(tree.is_open()){tree.close();need(tree.good());}
 std::cout<<"PASS\n";
}
