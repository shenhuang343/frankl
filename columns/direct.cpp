// Second verification of bands.txt and cert.txt. All intervals are
// multiples of 10^-24. The row proof uses first derivatives in s,
// including the one-sided derivatives at all internal knots.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <gmpxx.h>
using Z = mpz_class;
using std::min;
using std::max;

void need(bool condition, const char* reason) {
    if (!condition) throw std::logic_error(reason);
}
const Z scale("1000000000000000000000000");
Z down(const Z& n, const Z& d) {
    need(d > 0, "division");
    Z a;
    mpz_fdiv_q(a.get_mpz_t(), n.get_mpz_t(), d.get_mpz_t());
    return a;
}
Z up(const Z& n, const Z& d) {return -down(-n,d);}
struct I {
    Z l,h;
    I(long n=0):l(scale*n),h(l) {}
    I(const Z& a, const Z& b):l(a),h(b) {need(l<=h,"interval order");}
};
I raw(const Z& n) {return I(n,n);}
I rat(const Z& n, const Z& d) {
    return I(down(n*scale,d),up(n*scale,d));
}
I operator-(I x) {return I(-x.h,-x.l);}
I operator+(I x, I y) {return I(x.l+y.l,x.h+y.h);}
I operator-(I x, I y) {return x+(-y);}
I operator*(I x, I y) {
    Z a=x.l*y.l, b=x.l*y.h, c=x.h*y.l, d=x.h*y.h;
    return I(down(min({a,b,c,d}),scale),up(max({a,b,c,d}),scale));
}
I operator/(I x, I y) {
    need(y.l>0,"denominator");
    return I(down(x.l*scale,x.l<0?y.l:y.h),up(x.h*scale,x.h<0?y.h:y.l));
}
I maxval(I x, I y) {return I(max(x.l,y.l),max(x.h,y.h));}
I nonnegative(I x) {return maxval(I(0),x);}
I power(I x, int j) {
    I r=1;
    while (j>0) {
        if (j%2) r=r*x;
        if (j>1) x=x*x;
        j/=2;
    }
    return r;
}
I basic(const Z& n, const Z& d) {
    // -log(1-y) where y = 1-d/n. After term 80 the tail
    // is at most 2^-80/81, less than one unit.
    need(d<=n && n<=2*d, "log reduction");
    I y=rat(n-d,n), z=0;
    for (int j=80;j;--j) z=y*(z+rat(1,j));
    return I(z.l,z.h+1);
}
I logunit(Z n) {
    need(n>0,"log domain");
    static const I two=basic(2,1);
    int t=0;
    Z d=scale;
    while(n<d) {n*=2;--t;}
    while(n>2*d) {d*=2;++t;}
    return basic(n,d)+t*two;
}
I ln(I x) {
    if(x.l==x.h) return logunit(x.l);
    return I(logunit(x.l).l,logunit(x.h).h);
}
I exponential(I x) {
    // Taylor through degree 23 after halving. The truncation
    // error on [-1/2,1/2] is at most 2/(2^24 24!).
    need(x.l>=-5000*scale && x.h<=30*scale,"exp range");
    int d=0;
    while(x.h>scale/2 || x.l<-scale/2) {x=x/2;++d;}
    I s=1;
    for (int k=23;k;--k) s=1+x*s/k;
    s=s+I(-1,1);
    while(d-->0) s=s*s;
    return s;
}
const I half=rat(1,2), a=rat(4042,10000), B=rat(888628,1000000), K=B+half;
const I alpha=a*K/(K-rat(344,1000000));
I G(I p) {return K*maxval((p-alpha)/alpha,(p-alpha)/(1-alpha));}
I top(I p) {return nonnegative(a-p)/(2*(1-a));}
I z(I p) {
    return rat(123628,1000000)*rat(11316,10000)*maxval(p/a,(1-p)/(1-a));
}
struct Band {
    int n;
    I l,h,b,eps,theta,Q;
};
struct Score {I c,u,k;};
struct Penalty {I knot;int degree;I m,n;};
struct Trial {
    int index;
    I p,q;
    Score f,g;
    I A,D,C,T,E,H;
    std::vector<Penalty> terms;
};

Z number(std::istream& in) {
    long i=0;
    need(bool(in>>i),"missing integer");
    return Z(i);
}
int small(std::istream& in) {
    Z x=number(in);
    need(x>=0 && x<10000000,"small integer");
    return int(x.get_si());
}
std::vector<Band> load(const char* path) {
    std::ifstream in(path);
    need(bool(in),"size file");
    std::vector<Band> v;
    std::string line;
    I bottom=rat(1039,100);
    while(std::getline(in,line)) {
        std::istringstream r(line);
        Band b{};
        b.n=small(r);
        b.l=rat(number(r),1000);
        b.h=rat(number(r),1000);
        b.b=rat(number(r),Z("1000000000000"));
        b.eps=rat(number(r),Z("10000000000000000"));
        need((r>>std::ws).eof(),"trailing size fields");
        need(b.n==3 || b.n==4,"power");
        need(b.l.l==bottom.h && b.l.h<b.h.l && b.h.h<=100000*scale,"size coverage");
        need((ln(b.eps)+b.l).l>=0 && (b.eps-rat(31,1000000)).h<=0,"epsilon");
        need(b.b.h<=rat(4301,10000).l,"cap upper");
        if(b.l.l<12*scale) {
            need(b.b.l>=rat(4301,10000).h,"cap near maximum");
        } else {
            I d=2*b.l+40;
            I gap=(b.b-alpha)*b.l-rat(262,1000)*(ln(b.l*b.l+d)-ln(d));
            need(gap.l>0,"cap");
        }
        b.theta=1-half/(1-b.b);
        b.Q=2/(power(1-b.b,b.n-1)*(1-b.eps));
        need(b.Q.l>scale && ln(b.Q).h<b.l.l,"upper scale");
        if(v.size()>=2) {
            int match=0;
            for(int i=0;i<2;++i)
                if(v[i].n==b.n && b.l.l>=v[i].l.h && b.h.h<=v[i].h.l) ++match;
            need(match==1,"low and high frequency branches");
        }
        v.push_back(b);
        bottom=b.h;
        if(v.size()==2) {
            need(bottom.l==100000*scale,"lower branch finish");
            bottom=rat(1039,100);
        }
    }
    need(in.eof() && v.size()>=4 && bottom.l==100000*scale,"upper branch finish");
    return v;
}
Trial parse(const std::string& line) {
    std::istringstream s(line);
    Trial t{};
    auto price=[&]() {return rat(number(s),Z("10000000000"));};
    t.index=small(s);
    t.p=rat(number(s),Z("1000000000000"));
    t.q=rat(number(s),Z("1000000000000"));
    need(t.p.l>=0 && t.p.h<t.q.l && t.q.h<=rat(431,1000).l,"frequencies");
    t.f={price(),price(),price()};
    t.g={price(),price(),price()};
    t.A=price();t.D=price();t.C=price();t.T=price();t.E=price();t.H=price();
    need(min({t.f.u.l,t.f.k.l,t.g.k.l,(t.g.u-2*t.g.k).l,t.C.l,t.T.l,t.E.l})>=0,
         "coefficient sign");
    while(!(s>>std::ws).eof()) {
        Penalty p{};
        p.knot=rat(number(s),100);
        p.degree=small(s);
        p.m=price();p.n=price();
        need(p.knot.l>0 && p.knot.h<scale && (p.degree==1 || p.degree==2)
             && min(p.m.l,p.n.l)>=0,"penalty");
        t.terms.push_back(p);
    }
    return t;
}
I linear(I p, I q) {
    if(p.l>=rat(2,5).h) return 1;
    if(p.l<rat(17,50).h) return 2-3*p;
    need(q.h<=rat(2,5).l,"middle range");
    return rat(19,20)+q/10;
}
I moment(I p, I x) {
    if(p.l<rat(17,50).h) return 2*x*x;
    I b=1-2*x;
    if(p.l<rat(2,5).h) b=b*21/20;
    return x*x+b*x+x*(x-b)/2;
}

Z least=scale;
int sizes=0, leaves=0;
void outer(const Band& b, const Trial& t) {
    I Q=1/(power(1-t.p,b.n)*(1-b.theta+4*b.eps));
    need(Q.l>scale && Q.h<=b.Q.l,"lower scale");
    I fee=t.H-t.T*b.theta+t.E*b.eps;
    for(I x:{t.p,t.q}) {
        I y=x*(2-x), w=moment(t.p,x);
        I left=B*(t.f.c+t.f.u*y-t.f.k*w)
            +t.g.c+(t.g.u*(x+y)-t.g.k*w)/2;
        for(auto& h:t.terms) if(h.degree==2)
            left=left-(B*h.m+h.n)*(power(2*x-h.knot,2)-2*x*x);
        for(I m:{b.l,b.h}) for(I u:{Q,b.Q}) for(I r:{Q,b.Q}) {
            I right=G(x)*(m-ln(u))+top(x)*ln(u)+t.A+t.D*x+r*fee;
            I gap=1+B+left-right;
            need(gap.l>0,"outer gap");
            least=min(least,gap.l);
            ++sizes;
        }
    }
}

I derivative_of_positive(I x) {
    if(x.h<0) return 0;
    if(x.l>0) return 1;
    return I(0,scale);
}
struct Estimate { I value, derivative; };
Estimate residual(const Band& b, const Trial& t, I s, I co, I eta) {
    I y=1-s;
    I F=power(y,b.n);
    I density=b.n*power(y,b.n-1);
    I cost=(B*t.f.k*co+t.g.k*(1+co)/2);
    I dpoly=2*cost*s-t.D, poly=(cost*s-t.D)*s-t.A;
    I f=t.f.c+(t.f.u-t.f.k*s)*s;
    I g=t.g.c+(t.g.u-t.g.k*s)*s;
    I df=t.f.u-2*t.f.k*s, dg=t.g.u-2*t.g.k*s;
    for(auto& l:t.terms) {
        I a=s-l.knot;
        I x=nonnegative(a);
        I h=B*l.m+l.n;
        if(l.degree==2) {
            f=f-l.m*x*x;g=g-l.n*x*x;
            df=df-2*l.m*x;dg=dg-2*l.n*x;
            poly=poly+2*h*s*s;dpoly=dpoly+4*h*s;
        } else {
            I m=derivative_of_positive(a);
            f=f-l.m*x;g=g-l.n*x;
            df=df-l.m*m;dg=dg-l.n*m;
            poly=poly+h*nonnegative(2*s-l.knot);
            dpoly=dpoly+2*h*derivative_of_positive(2*s-l.knot);
        }
    }
    I ef=B*exponential(f), eg=exponential(g);
    I value=ef+eg+F*poly-t.C*(s-half)-t.H;
    I derivative=ef*df+eg*dg+F*dpoly-density*poly-t.C;
    if(y.l>0) {
        I q=eta*ln(F);
        value=value+F*q;
        derivative=derivative-density*(q+eta);
    } else {
        // Only the upper endpoint of value is used. F log F <= 0.
        // -ln y <= 1/y controls its derivative even at y=0 by continuity.
        derivative=derivative-eta*density+
            eta*b.n*b.n*I(0,power(y,b.n-2).h);
    }
    return {value,derivative};
}
void inner(const Band& b, const Trial& t) {
    I co=linear(t.p,t.q);
    I eta=1+B+top(t.q)-G(t.q)-z(t.q);
    need(eta.l>0,"entropy factor");
    std::vector<I> stack={I(0,scale)};
    while(!stack.empty()) {
        I s=stack.back();
        stack.pop_back();
        I center=raw((s.l+s.h)/2);
        bool ok=false;
        if(s.h-s.l<=scale/16) {
            Estimate a=residual(b,t,s,co,eta);
            Estimate h=residual(b,t,center,co,eta);
            ok=true;
            for(int flag=0;flag<2;++flag) {
                I dz=flag*t.E;
                I bound=a.value+flag*t.T-dz*(1-s);
                if(bound.h<0) continue;
                I tangent=h.value+flag*t.T-dz*(1-center)+(a.derivative+dz)*(s-center);
                if(tangent.h>=0) ok=false;
            }
        }
        if(ok) {++leaves;continue;}
        need(s.l<center.l && center.h<s.h,"row subdivision");
        stack.emplace_back(s.l,center.h);
        stack.emplace_back(center.l,s.h);
    }
}
int main(int argc,char** argv) {
    int n=0;
    try {
        std::vector<Band> bands=load(argc>1?argv[1]:"bands.txt");
        std::ifstream file(argc>2?argv[2]:"cert.txt");
        need(bool(file),"trial file");
        I edge=rat(4043,10000);
        std::vector<I> next(bands.size(),edge);
        next[0]=next[1]=0;
        std::string s;
        while(std::getline(file,s)) {
            ++n;
            Trial t=parse(s);
            size_t id=t.index;
            need(id<bands.size() && next[id].h==t.p.l,"frequency coverage");
            next[id]=t.q;
            outer(bands[id],t);
            inner(bands[id],t);
        }
        need(file.eof(),"trial read");
        for(size_t i=0;i<bands.size();++i)
            need(i<2?next[i].l==edge.h:next[i].l>=(bands[i].b+5*bands[i].eps).h,
                 "right frequency endpoint");
        std::cout<<"PASS "<<bands.size()<<" bands, "<<n<<" trials, "
                 <<leaves<<" row intervals\n";
        std::cout<<"PASS "<<sizes<<" outer evaluations, least bound "
                 <<least<<" e-24\n";
    } catch(std::exception& e) {
        std::cerr<<"Rejected at trial "<<n<<" ("<<e.what()<<")\n";
        return 1;
    }
}
