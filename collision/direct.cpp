// Second implementation of the clipped-entropy test. Integer bounds,
// no derivatives, no external inputs and no shared numeric code.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
using I = std::int64_t;
using W = __int128;
constexpr I n=10000000000000LL, Q=595699, P=1000000-Q;
constexpr I cut=206*(n/1000), beta=62, target=cut/100*beta;
constexpr I x0=52*(n/1000), x1=n-x0;
struct Bound { I lo,hi; };
void check(bool a){if(!a)throw std::logic_error("failed integer enclosure");}
I down(W x,I y){check(x>=0 && y>0 && x < W(y)*10000000000000000LL);return I(x/y);}
I up(W x,I y){return down(x+y-1,y);}
I mul(I a,I b){return down(W(a)*b,n);}
I mulup(I a,I b){return up(W(a)*b,n);}

// Enclose -log(x/n) for n/2 <= x <= n. After powers 1,...,39
// the remainder in units of n is <= 2*n*9/(8*41*3^41) < 1.
Bound small(I x){
 check(n/2<=x && x<=n);
 I a=down(W(n-x)*n,n+x), b=up(W(n-x)*n,n+x);
 I u=mul(a,a), v=mulup(b,b);
 I L=0,H=1;
 for(I j=1;j<40;j+=2){
  L+=2*a/j; H+=(2*b+j-1)/j;
  a=mul(a,u); b=mulup(b,v);
 }
 return {L,H};
}
Bound nl(I x){
 static const auto two=small(n/2);
 check(x>0 && x<=n);
 I k=0;
 while(x<n/2){x*=2;++k;}
 auto z=small(x);
 return {z.lo+k*two.lo,z.hi+k*two.hi};
}
Bound g(I x){
 if(x==n)return {0,0};
 auto a=nl(x), b=nl(n-x);
 return {a.lo+down(W(n-x)*b.lo,x),a.hi+up(W(n-x)*b.hi,x)};
}
struct Node{
 I x;
 Bound v;
 I square;
 explicit Node(I y):x(y),v(g(x)),square(g(mulup(x,x)).lo){}
};
const I v0=down(W(target)*1000000,Q),v1=up(W(target)*1000000,Q);
I one_count=0,two_count=0,skips=0;
void first(Node a,Node b){
 auto e=down(W(n)*cut,b.x);
 if(W(Q)*b.square+W(P)*(e-v1)>W(1000000)*a.v.hi){++one_count;return;}
 check(a.x+1<b.x);
 Node m((a.x+b.x)/2);
 first(a,m);first(m,b);
}
bool second(Node a,Node b,Node c,Node d){
 if(d.v.lo>v1){++skips;return true;}
 I A=up(W(n)*cut,a.x),B=down(W(n)*cut,b.x);
 check(B>v1);
 I l=c.v.hi>=v0?0:down(W(n)*(v0-c.v.hi),A-c.v.hi);
 I r=up(W(n)*(v1-d.v.lo),B-d.v.lo);
 check(0<=l && l<=r && r<=n);
 I mid=g(mulup(b.x,d.x)).lo;
 // Direct monotonicity of G. Expectation of G(xy) is concave
 // in the mixing weight, so test both ends of its enclosure.
 for(I u:{l,r}){
  I w=n-u;
  I z=down(W(u)*b.square+W(w)*mid,n);
  I t=down(W(u)*mid+W(w)*d.square,n);
  W out=W(u)*z+W(w)*t, in=W(u)*a.v.hi+W(w)*c.v.hi;
  if(W(Q)*out<=W(1000010)*in)return false;
 }
 return true;
}
void rectangle(Node a,Node b,Node c,Node d){
 if(second(a,b,c,d)){++two_count;return;}
 if(b.x-a.x>2*(d.x-c.x)){
  check(a.x+1<b.x);
  Node m((a.x+b.x)/2);
  rectangle(a,m,c,d);rectangle(m,b,c,d);
 }else{
  check(c.x+1<d.x);
  Node m((c.x+d.x)/2);
  rectangle(a,b,c,m);rectangle(a,b,m,d);
 }
}
int main(){
 Node a(x0),b(x1),t(n);
 check(W(b.v.hi)*b.x<W(cut)*n && b.v.lo>v1 && W(n)*cut>W(v1)*x1);
 check(W(Q)*b.square>W(1000010)*b.v.hi);
 first(a,b);
 rectangle(a,b,b,t);
 std::cout<<"Scalar intervals: "<<one_count<<"\nClosed rectangles: "<<two_count
          <<"\nOutside the boundary test: "<<skips<<"\nPASS\n";
}
