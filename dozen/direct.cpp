// Alternative check from the integer witnesses, C++17 with __int128.
// Enclose rows in the original score coordinate using first derivatives.
// Use the two mutual informations for the price of a large diameter.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using Int=std::int64_t;
using Big=__int128;
using std::min; using std::max;
constexpr Int grid=100000000000000LL;
void need(bool ok,const char* s){if(!ok)throw std::logic_error(s);}
Int narrow(Big n){
 need(n>=-Big(80000)*grid && n<=Big(80000)*grid,"size");
 return Int(n);
}
Int floorq(Big n, Big d){
 need(d>0,"division");
 return narrow((n-(n<0?d-1:0))/d);
}
Int ceilq(Big n,Big d){return -floorq(-n,d);}
struct I{
 Int l,h;
 I(Int n=0):l(narrow(Big(n)*grid)),h(l){}
 I(Int a,Int b):l(narrow(a)),h(narrow(b)){need(a<=b,"order");}
};
I point(Int a){return I(a,a);}
I ratio(Int n,Int d){return I(floorq(Big(n)*grid,d),ceilq(Big(n)*grid,d));}
I operator-(I x){return I(-x.h,-x.l);}
I operator+(I x,I y){return I(narrow(Big(x.l)+y.l),narrow(Big(x.h)+y.h));}
I operator-(I x,I y){return x+(-y);}
I operator*(I x,I y){
 Big a=Big(x.l)*y.l,b=Big(x.l)*y.h,c=Big(x.h)*y.l,d=Big(x.h)*y.h;
 return I(floorq(min({a,b,c,d}),grid),ceilq(max({a,b,c,d}),grid));
}
I operator/(I x,I y){
 need(y.l>0,"denominator");
 return I(floorq(Big(x.l)*grid,x.l<0?y.l:y.h),ceilq(Big(x.h)*grid,x.h<0?y.h:y.l));
}
I power(I x,int n){
 I a=1;
 for(;n>0;n/=2){if(n%2)a=a*x;if(n>1)x=x*x;}
 return a;
}
I basic_log(Big n,Big d){
 need(d<=n&&n<=2*d,"log reduction");
 I y(floorq((n-d)*grid,n),ceilq((n-d)*grid,n));
 I t(0,1); // sum_{j>52} (1/2)^j/j < 10^-14
 // The final extra unit also covers the part of the tail beyond
 // the truncated Horner expression.
 for(int i=52;i>0;--i)t=y*(t+ratio(1,i));
 return I(t.l,t.h+1);
}
I log_unit(Int x){
 static const I two=basic_log(2,1);
 need(x>0,"log");
 Big n=x,d=grid;int j=0;
 while(n<d){n*=2;--j;}
 while(n>=d*2){d*=2;++j;}
 return basic_log(n,d)+j*two;
}
I ln(I x){return I(log_unit(x.l).l,log_unit(x.h).h);}
I ex(I x){
 need(x.h<=9*grid && x.l>=-1000*grid,"exp domain");
 int k=0;
 while(max(x.h,-x.l)>grid/2){x=x/2;++k;}
 // Taylor polynomial through 17. Absolute error below 10^-14
 // on [-1/2,1/2] by 2/(2^18 18!).
 I z=1;
 for(int j=17;j>0;--j)z=1+x*z/j;
 z=z+I(-1,1);
 for(int j=0;j<k;++j)z=z*z;
 return z;
}
I exp_range(I x){return I(ex(point(x.l)).l,ex(point(x.h)).h);}
const I phi=ratio(809,500);
const I half=ratio(1,2);
const std::array<int,10> edge={310,430,490,530,568,623,734,832,922,1040};
const std::array<int,9> tilt={2,2,1,1,1,3,4,4,4};
I mass(int k,I y){
 if(k==1)return y*(1+y+6*y*y)/8;
 return power(y,k);
}
I mprime(int k,I y){
 if(k==1)return (1+2*y+18*y*y)/8;
 return k*power(y,k-1);
}
struct Test{int j;I t,b;};
struct Prices{I A,B,C,T,E,Z;};
struct Claim{
 int id,h,r;
 I lo,hi,p,q,contact,c,a,k,u;
 Prices left,right;
 std::vector<Test> terms;
};
Int take(std::istringstream& in){Int z;need(bool(in>>z),"missing integer");return z;}
Claim decode(std::string s){
 Claim w{};
 std::istringstream in(s);
 Int b=take(in);
 need(0<=b && b<9,"band");
 w.id=int(b);w.h=tilt[b];w.r=b<=6?12:(b==7?11:10);
 w.lo=ratio(edge[b],100);w.hi=ratio(edge[b+1],100);
 w.p=ratio(take(in),1000000);
 w.q=ratio(take(in),1000000);
 w.contact=ratio(take(in),1000000000000LL);
 need(w.p.l>=0&&w.q.h<=grid/2&&w.p.h<w.q.l,"p box");
 auto par=[&](){return ratio(take(in),100000000);};
 w.c=par();w.a=par();w.k=par();w.u=par();
 need(min({w.a.l,w.k.l,w.u.l})>=0,"coefficient");
 for(auto z:{&w.left,&w.right}){
  z->A=par();z->B=par();z->C=par();z->T=par();z->E=par();z->Z=par();
  need(min({z->C.l,z->T.l,z->E.l})>=0,"budget price");
 }
 while(!(in>>std::ws).eof()){
  Int j=take(in);need(2<=j && j<=200,"power");
  I t=ratio(take(in),1000);I h=par();
  need(t.l>=0&&h.l>0,"test");
  w.terms.push_back({int(j),t,h});
 }
 return w;
}
I information(I p,I d){
 // The two equal marginal probabilities are p. The off-diagonal
 // probabilities are both d.
 I q=1-p;
 return (p-d)*(ln(p-d)-2*ln(p))+(q-d)*(ln(q-d)-2*ln(q))
      +2*d*(ln(d)-ln(p)-ln(q));
}
void price(const Claim& w){
 I p=w.q,q=1-p,d=w.contact;
 if(!d.l){need((w.u-w.k*p).l>=0,"trivial diameter bound");return;}
 need(w.p.l>=grid*3/10&&p.h<=grid*46/100&&(d-p*q).l>0&&(p-d).l>0,"diameter");
 I t=d*(2*q-d);
 I gain=phi*q*information(p,d)-information(q*q,t);
 auto slope=[](I r,I x){return 2*ln(x)-ln(r-x)-ln(1-r-x);};
 I deriv=phi*q*slope(p,d)-2*(q-d)*slope(q*q,t);
 need((w.u-w.k*p*q).l>=0,"small distances");
 for(auto x:{p*q,p})need((gain+(x-d)*deriv-p*q*(x*w.k-w.u)).l>=0,"tangent");
}
Int cells=0, outer=0, prices=0;
Int least=grid;
void budget(const Claim& w,I x,const Prices& z){
 I Q0=1/mass(w.h,1-w.p),Q1=1/mass(w.h,half);
 I dp=w.q-w.p;
 I error=dp*(w.left.B-w.right.B-(w.a+w.k)*dp)/4;
 I benefit=1+w.c+x*((2-x)*w.a-w.u-w.k*x)-z.A-z.B*x-point(max(Int(0),error.h));
 for(auto t:w.terms)benefit=benefit-t.b*t.t*t.t;
 I middle=(w.lo+w.hi)/2;
 // Split Q more finely than the rational replay for concave log tangents.
 I b=1-phi*(1-x);
 int n=b.l>=0?1:8;
 for(int i=0;i<n;i++){
  I Q=Q0+(Q1-Q0)*ratio(2*i+1,2*n);
  for(int j=i;j<=i+1;j++){
   I q=Q0+(Q1-Q0)*ratio(j,n);
   I logq=n==1?ln(q):ln(Q)+(q-Q)/Q;
   for(auto L:{w.lo,w.hi})for(auto y:{ex(-L),ex(-middle)*(1+middle-L)}){
    I frac=y+(1-y)/w.r;
    I gap=benefit-b*(L-logq)-q*(z.Z+(z.E-z.C/2)*y-z.T*frac);
    need(gap.l>0,"size and scale");++outer;
    least=min(least,gap.l);
   }
  }
 }
}
struct Row{I basic,read;};
Row evaluate(const Claim& w,I p,const Prices& z,I s,bool deriv){
 I v=1-p,y=1-s;
 I g=w.c+s*(w.a-w.k*s),dg=w.a-2*w.k*s;
 I t=2*v*w.k-w.u;
 I pol=(t*s-z.B)*s-z.A,dp=2*t*s-z.B;
 for(auto r:w.terms){
  I k=r.b*power(y,r.j-1);
  g=g+k*y;dg=dg-k*r.j;
  pol=pol-2*r.t*k*y;dp=dp+2*r.t*k*r.j;
 }
 I F=mass(w.h,y);
 I logpart=F.l>0?phi*v*ln(F):I(0);
 I A=exp_range(g);
 I base=A+F*(logpart+pol)-z.C*(s-half)-z.Z;
 if(!deriv)return {base,0};
 I ds=dg*A-mprime(w.h,y)*(logpart+phi*v+pol)+dp*F-z.C;
 return {base,ds};
}
void check_rows(const Claim& w,I p,const Prices& z,I cell,int depth=0){
 need(depth<42,"no clearance on a row");
 Int split=(cell.l+cell.h)/2;
 bool done=false;
 I g=w.c+cell*(w.a-w.k*cell);
 for(auto t:w.terms)g=g+t.b*power(1-cell,t.j);
 if(g.h<=4*grid&&g.l>=-999*grid){
  bool interior=mass(w.h,1-cell).l>0;
  Row nat=evaluate(w,p,z,cell,interior);
  I s=point(split);
  Row center=evaluate(w,p,z,s,false);
  done=true;
  for(int r=0;r<=1;r++){
   I M=nat.basic+r*(z.T-z.E*(1-cell));
   if(M.h<0)continue;
   if(interior){
    I F=center.basic+r*(z.T-z.E*(1-s))+(cell-s)*(nat.read+r*z.E);
    if(F.h<0)continue;
   }
   done=false;break;
  }
 }
 if(done){++cells;return;}
 need(cell.l<split&&split<cell.h,"split");
 check_rows(w,p,z,I(cell.l,split),depth+1);
 check_rows(w,p,z,I(split,cell.h),depth+1);
}
int main(int argc,char** argv){
 std::ifstream input(argc>1?argv[1]:"witnesses.txt");
 if(!input)return 1;
 int n=0;
 try{
  std::array<Int,9> next{};
  std::string line;
  while(std::getline(input,line)){
   ++n;
   Claim w=decode(line);
   need(next[w.id]==w.p.l,"missing frequency range");
   next[w.id]=w.q.h;
   price(w);if(w.contact.l>0)++prices;
   budget(w,w.p,w.left);budget(w,w.q,w.right);
   check_rows(w,w.q,w.right,I(0,grid));
   check_rows(w,w.p,w.left,I(0,grid));
  }
  need(input.eof(),"read failure");
  for(Int x:next)need(x==grid/2,"unfinished band");
  std::cout<<"PASS "<<n<<" witnesses, "<<prices<<" tangents, "<<cells<<" row intervals\n";
  std::cout<<"PASS "<<outer<<" outer tests with margin >= "<<least<<" e-14\n";
 }catch(std::exception& e){
  std::cerr<<"Rejected at line "<<n<<" ("<<e.what()<<")\n";
  return 1;
 }
}
