// Closed rectangles for the finite hidden-label estimate.
// Exact arithmetic for acceptance. Floating point just suggests scores.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
using std::min;
using std::max;
using I=std::int64_t;
using W=__int128;
constexpr I N=10000000000LL, B=888628*(N/1000000), K=B+N/2;
constexpr I a0=4042*(N/10000), half=N/2, tick=1000000, unit=N/tick;
void need(bool test){if(!test)throw std::logic_error("arithmetic or tree guard");}
I fl(W n,I d=N){
 need(0<d && -W(d)*400000000*N<n && n<W(d)*400000000*N);
 return I((n-(n<0?d-1:0))/d);
}
I ce(W n,I d=N){return -fl(-n,d);}
I dn(I a,I b){return fl(W(a)*b);}
I up(I a,I b){return ce(W(a)*b);}
I du(I a,I b){return ce(W(a)*N,b);}
I dd(I a,I b){return fl(W(a)*N,b);}
struct Interval{ I l,h; };
Interval small(I a,I b){
 need(b>0 && a>=b && a<=2*b);
 I l=dd(a-b,a+b), r=du(a-b,a+b);
 I u=dn(l,l), v=up(r,r), L=0,H=1;
 for(I j=1;j<=31;j+=2){
  L+=2*l/j;H+=(2*r+j-1)/j;
  l=dn(l,u);r=up(r,v);
 }
 return {L,H};
}
Interval lg(I a,I b=N){
 need(0<a && 0<b && max(a,b)<=500000000*N);
 if(a==b)return {0,0};
 if(a<b){auto t=lg(b,a);return {-t.h,-t.l};}
 static const auto two=small(2,1);
 I i=0;
 while(a>2*b){b*=2;++i;}
 auto t=small(a,b);
 return {t.l+i*two.l,t.h+i*two.h};
}
const I c=fl(W(701604297)*N,1735355000), C=c+1;
// u(P) is increasing. Return an enclosure at P=p.
Interval uscale(I p,bool refined){
 if(!refined)return {dd(p,N-p),du(p,N-p)};
 W d=W(N-p)*(N-p)*2;
 W n=4*W(p)*p-3*W(p)*N+W(N)*N;
 // d does not fit in int64_t.
 return {I(n*N/d),I((n*N+d-1)/d)};
}
struct Input{
 I A,D,k;  // A in units 1/tick. D is the ratio eta/kappa.
            // k >= 0 encodes b=1, k=-1 uses the exact contact at b=u(P).
};
struct Row{I score,tau;Input tr;};
struct Cell{
 I a,b,l,h,f,m,r,pl,ph,Pl,Ph,ul,uh,coef,dm,dh,dl,logL,logH;
 bool outside=false,refined=false;
 Interval D(I x)const{
  if(f)return {dn(f-C,x),up(f-c,x)};
  auto w=lg(60*x/100+40*(N/100)),z=lg(ce(60*x,100)+40*(N/100));
  return {26*w.l/100,ce(26*z.h,100)};
 }
 Cell(I a,I b,I l,I h,I fixed):a(a),b(b),l(l),h(h),f(fixed){
  m=(a+b)/2;r=(l+h)/2;
  need(3*N<=a && a<=b && b<=100000*N && 0<=l && l<=h && h<=4*N);
  auto low=D(a),high=D(b);dh=high.h;dl=low.l;
  if(l>dh+N){outside=true;return;}
  dm=D(m).h;
  pl=f?f:c+dd(high.l,b);
  ph=f?f:min(473*(N/1000),C+du(low.h,a));
  Pl=max({I(0),pl-du(h,a),c+dd(dl-h,dl>=h?b:a)});
  Ph=min({ph,ph-dd(l,b),C+du(dh-l,dh>=l?a:b)});
  if(Ph<Pl){outside=true;return;}
  need(Pl<=Ph && Ph<=473*(N/1000));
  refined=Pl>=4*N/10;
  ul=uscale(Pl,refined).l;uh=uscale(Ph,refined).h;
  coef=refined?N:2*N-3*Pl;
  logL=lg(a).l;logH=lg(b).l;
 }
 // Upper tangent to D at m, evaluated at either endpoint.
 I cost(I L)const{
  if(f)return up(L,f-c);
  return dm+ce(W(26*60)*(L-m)*N,100*(60*m+40*N));
 }
 bool check(Input tr,int j,Row &out)const{
  need(0<=j && j<=1 && tick<=tr.A && tr.A<=1000000*tick &&
       0<=tr.D && tr.D<=10*tick && -1<=tr.k && tr.k<=20*tick);
  const I A=tr.A*unit, delta=tr.D*unit;
  bool scaled=tr.k<0;
  I bl=scaled?ul:N, bh=scaled?uh:N;
  if(bl<4*N/10 || bh>N || bl>bh)return false;
  I E=A-N,low=lg(A).l,hi=lg(A).h;
  I kl=tr.k*unit, kh=kl;
  if(scaled){
   if(E==0 || !delta)return false;
   kl=fl(W(A+N)*low-2*W(N)*E,E+delta);
   kh=ce(W(A+N)*hi-2*W(N)*E,E+delta);
  }
  if(kl<0 || kh>low || E<hi+kh)return false;
  if(E==0 && !scaled && kh==0){
   out={0,du(N,N-ph),tr};return true;
  }
  I eta=up(delta,kh);
  if(!scaled && W(A+N)*low-2*W(N)*E<W(E+delta)*kh)return false;
  if(2*(E-hi-eta)<up(hi+kh,hi+kh))return false;
  if(kh){
   if(!kl || E<hi+kh+eta)return false;
   I x=scaled?9*N/8:N;
   I margin=N-up(hi+kh,x)+dn(E-hi-kh-up(eta,N+x),dn(x,x));
   if(delta && margin<du(N,A))return false;
  }else if(scaled)return false;
  // M is bounded using negative and positive terms separately.
  I num=E-dn(N-bh,low+kl)+up(du(N-bl,bl),eta);
  I amp=N+du(num,dn(bl,bl));
  I tau=du(amp,N-ph);
  need(tau>0 && tau<50000000*N);
  if(kh){
   I H=N+ce(W(tau)*h,a);
   I t=ce(coef+j*N,1+j);
   if(delta){ if(delta<up(up(bh,t),H))return false; }
   else if(up(j?N:B,up(t,kh))>(j?10:32)*(N/100))return false;
  }
  I score=scaled?dn(min(dd(Pl,uscale(Pl,refined).h),dd(Ph,uh)),low):dn(Pl,low+dn(kl,N-uh));
  out={score/(1+j),tau,tr};
  return true;
 }
 // Logarithm tangent at m+tau*r, using a rounded rational contact.
 I logbound(I tau,I L,I t)const{
  I center=m+up(tau,r);
  return lg(center).h+du(L-center+up(tau,t),center);
 }
 bool positive(Row u,Row v)const{
  I factor=max(du(Ph,a0),du(N-Pl,N-a0));
  I penalty=up(up(1398974448LL,factor),lg(N,N-Ph).h);
  I z=Pl-C;
  penalty+=up(du(max(I(0),a0-Pl),2*(N-a0)),lg(N+du(h,dn(a,N-ph))).h);
  I corr=dn(z,z<0?lg(N+du(h,dn(a,N-ph))).h:lg(N+dd(l,up(b,N-pl))).l);
  for(I L:{a,b})for(I t:{l,h}){
   I d=cost(L)-t-corr;
   I g=up(K,du(d,d>=0?c:N-C));
   I y=(L==a?logL:logH);
   I err=up(B,logbound(u.tau,L,t)-y-u.score)+(logbound(v.tau,L,t)-y-v.score);
   if(err+g+penalty>=0)return false;
  }
  return true;
 }
 Row choose(int j,int depth)const{
  Row cur;need(check({tick,0,0},j,cur));double best=-1e20;
  auto update=[&](Input w){
   Row u;
   if(!check(w,j,u))return;
   double val=double(u.score)/N-std::log1p(double(r)/m*(double(u.tau)/N));
   if(val>best){best=val;cur=u;}
  };
  // Select an exponential scale near the Bernoulli optimum.
  double P=.5*(Pl+Ph)/N, U=1.-double(ph)/N, t=double(r)/m/U;
  double cf=(double(coef)/N+j)/(1+j);
  if(P<.12)return cur;
  for(int scaled:{0,1}){
   double bot=scaled?double(ul)/N:1.,top=scaled?double(uh)/N:1.;
   if(bot<.4)continue;
   double b0=(bot+top)/2;
   double z=P/b0/(1+j);
   if(z>=.95)continue;
   double opt=std::log(z*b0*b0/(1-z)/max(1e-12,t));
   auto proposal=[&](double x){
    if(x<=.001)return;
    double A=min(std::exp(x),1e6), l=std::log(A), E=A-1;
    double y=double(h)/a/U;
    double delta=cf*top*(1+y*A);
    double k=0;
    if(!scaled){
     update({I(A*tick),0,0});
     double cash=j?.1:.32/.888628;
     double w=std::min(cash/cf, ((A+1)*l-2*E)/E);
     if(w>0)update({I(A*tick),0,I(.99995*w*tick)});
     if(delta>=9.99)return;
     double w1=((A+1)*l-2*E)/(E+delta);
     double w2=std::sqrt(delta*delta+2*l*delta+2*E-2*l)-l-delta;
     double w3=(A-1/A-2*l)/(2*(1+delta));
     k=.99992*min({w1,w2,w3,(E-l)/(1+delta)});
     if(k<=0)return;
    }else{
     if(l<.9)return;
     delta=cf*top*(1+y*(1+E/bot/bot));
     for(int i=0;i<9;++i){
      double kap=((A+1)*l-2*E)/(E+delta);
      double M=1+(E-(1-top)*(l+kap)+(1/bot-1)*kap*delta)/(bot*bot);
      delta=cf*top*(1+y*M);
      if(delta>=9.995)return;
     }
    }
    update({I(A*tick),I(delta*tick)+25,scaled?-1:I(k*tick)});
   };
   for(double x:{0.,-.10,-.05,-.02,.05,.15,.25,.35,.45,.55})proposal(opt+x);
   if(depth>14)for(int i=-18;i<=18;++i)proposal(opt+i*.01);
  }
  return cur;
 }
};
std::ofstream tree;
I leaves,depthmax,empty,scaled;
void cover(I a,I b,I l,I h,I fixed,int dep){
 Cell z(a,b,l,h,fixed);
 auto leaf=[&](){++leaves;depthmax=max(depthmax,I(dep));};
 if(z.outside){leaf();++empty;if(tree.is_open())tree<<"x\n";return;}
 if(b-a<a && h-l<2*N){
  Row u=z.choose(0,dep),v=z.choose(1,dep);
  if(z.positive(u,v)){
   leaf();scaled+=(u.tr.k<0)+(v.tr.k<0);
   if(tree.is_open()){
    tree<<u.tr.A<<" "<<u.tr.D<<" "<<u.tr.k<<" "
        <<v.tr.A<<" "<<v.tr.D<<" "<<v.tr.k<<"\n";
   }
   return;
  }
  if(dep>60){
   std::cerr<<"unresolved "<<fixed<<" "<<a<<" "<<b<<" "<<l<<" "<<h
     <<" scores "<<u.tr.A<<" "<<u.tr.D<<" "<<u.tr.k<<" "<<v.tr.A<<" "<<v.tr.D<<" "<<v.tr.k<<"\n";
   throw std::runtime_error("coverage incomplete");
  }
 }
 I m=(a+b)/2,r=(l+h)/2;
 if(b-a>a || W(N)*(b-a)*2>W(a)*(h-l)*5){
  need(a<m && m<b);
  if(tree.is_open())tree<<"L\n";
  cover(a,m,l,h,fixed,dep+1);cover(m,b,l,h,fixed,dep+1);
 }else{
  need(l<r && r<h);
  if(tree.is_open())tree<<"s\n";
  cover(a,b,l,r,fixed,dep+1);cover(a,b,r,h,fixed,dep+1);
 }
}
int main(int argc,char **argv){
 if(argc==2){tree.open(argv[1]);need(tree.good());}
 for(auto [l,h,p]:std::array<std::array<I,3>,7>{{
  {31700,32200,4590},{32500,33000,4620},{33300,33700,4650},
  {34000,34400,4670},{34600,35000,4690},{35263,37400,4706},
  {37000,1000000000,0}
 }}){
  leaves=depthmax=scaled=empty=0;
  cover(l*(N/10000),h*(N/10000),0,4*N,p*(N/10000),0);
  std::cout<<l<<": "<<leaves<<" leaves, "<<empty<<" out, "<<scaled<<" contacts, depth "<<depthmax<<std::endl;
 }
 if(tree.is_open()){tree.close();need(tree.good());}
 std::cout<<"PASS\n";
}
