// Intersection orders of complements of bases. Integer proof in orders.md.
// --from-653 checks the earlier interval in bridge.md.
// Build with -std=c++20 -O3. No solver, floating point or saved search tree.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
using namespace std;

namespace {
constexpr int last=14, masks=1<<(last-1);
// The lower endpoint also controls where the short-tail check ends.
constexpr int dim=14;
int start=685,need=343,firstTail=5;
constexpr int front[]={5149,5149,5042,4983,4881,4666,4316,3740,2980,2273,1698,2122};
using I=int64_t;
void check(bool b,const char* why){if(!b)throw runtime_error(why);}
int bits(int a){return popcount(unsigned(a));}
int indexOf(int a){return countr_zero(unsigned(a))+1;}
int roundUp(int a,int b){
    check(b>0,"denominator");
    return a<=0?0:(a+b-1)/b;
}

// Lower bounds for the charge and size of the internal family.
struct Tail { int bill,rows; };
Tail tail(int s,int score){
    int h=s*(s-1)*(s-2)/2, l=(1<<s)-1-s-s*(s-1)/2;
    int q=107-8*s, delta=score-front[s], bonus=3*s-8;
    check(s>=firstTail && s<=11 && delta>0 && q>0,"tail parameters");
    int c=roundUp(h*(delta-3*q)-q*l*bonus,q*l-8*h);
    int g=roundUp(delta+8*c,q);
    // One further application of the integer rank inequality.
    c=max(c,roundUp(h*(g-3)-l*bonus,l));
    g=roundUp(delta+8*c,q);
    return {c,g};
}

struct Result {
    I branches=0,margin=INT64_MAX;
    int largest=0;
    void use(int e,int s,int cap,int patterns,Tail v){
        int w=s-2, h=w*v.rows+v.bill;
        check(cap>=v.bill&&h>=s,"fibre budget");
        int bad=(cap-v.bill)/2;
        int alternative=start==653 ? 2+w*((v.rows+1)/2) : s;
        check(v.rows>=2&&h>=alternative,"alternative");
        I num=I(patterns)*(w*(start-e)+cap+(h-alternative)*bad);
        I gap=I(need)*h-num;
        if(2*patterns*w>h || gap<=0){
            cerr<<"e "<<e<<" s "<<s<<" C "<<cap<<" L "<<patterns
                <<" c "<<v.bill<<" g "<<v.rows<<" margin "<<gap<<'\n';
            check(false,"unexcluded allocation");
        }
        ++branches;
        largest=max(largest,int(num/h));
        margin=min(margin,gap);
    }
};

struct Order {
    int e,price[last]{},down[last]{},present[masks]{},count[masks]{};
    int allowed[last+1][masks]{},length[last+1]{};
    I generated=0,viable=0;
    int least=100000,most=0;
    Result result[12];

    explicit Order(int target):e(target){
        present[0]=1;
        length[1]=1;
    }

    // The representative coordinates in 'fixed' have specified values.
    int copies(int fixed){
        int best=0;
        for(int i=0;i<length[e];++i)
            best=max(best,++count[allowed[e][i]&fixed]);
        for(int i=0;i<length[e];++i)count[allowed[e][i]&fixed]=0;
        return best;
    }

    void test(){
        ++generated;
        int J=0,low=10000;
        for(int i=1;i<e;++i){
            int j=0;
            for(int z=0;z<e;++z)j+=((down[z]&down[i])!=down[i]);
            check(j>=1&&j<e,"incidence");
            price[i]=1-e+2*(j==1?3:j);
            low=min(low,price[i]);
            if(present[down[i]^(1<<(i-1))])J|=1<<(i-1);
        }
        int r=bits(J),k0=0;
        while((I(length[e])<<k0)<need)++k0;
        if(k0+r>dim)return;
        ++viable;
        // One column per representative, the others charged the least
        // permitted value. The k free coordinates have price e+1.
        int rep[dim]{},u=0;
        for(int t=J;t;t&=t-1)rep[u++]=price[indexOf(t)];
        check(r==u&&r<=dim,"representatives");
        for(int p=1;p<u;++p)for(int i=p;i>0&&rep[i]<rep[i-1];--i)
            swap(rep[i],rep[i-1]);
        int total[dim+1]{},limit[dim+1]{};
        bool any=false;
        for(int k=k0;k+r<=dim;++k){
            int sum=0,discount=0;
            int first=dim-k-r;
            for(int i=0;i<dim;++i){
                int x=i<first?low:i<dim-k?rep[i-first]:e+1;
                sum+=x;
                if(sum<=0)limit[k]=i+1;
                if(i+3>=dim)discount+=(i+1==dim?16:5)*x;
            }
            check(discount%2==0,"parity");
            total[k]=8*(start-e+sum)-discount/2;
            if(k!=k0)check(total[k]>=total[k-1]&&limit[k]<=limit[k-1],"free coordinate");
            if(k==k0){
                least=min(least,total[k]);
                most=max(most,limit[k]);
                // Complete order, and stops below the first tail size.
                check(total[k]>front[0],"complete order");
                for(int s=2;s<firstTail;++s)
                    check(total[k]>front[s]+(107-8*s)*(1<<(s-1)),"short tail");
                check(limit[k]<=11,"long tail");
                sum=0;
                for(int i=0;i<limit[k];++i){
                    sum+=i<first?low:i<dim-k?rep[i-first]:e+1;
                    if(i+1>=firstTail && tail(i+1,total[k]).bill<=-sum)any=true;
                }
                if(!any)return;
            }
        }
        for(int t=J;;t=(t-1)&J){
            int n=bits(t),charge=0,ways=0;
            for(int a=t;a;a&=a-1)charge+=price[indexOf(a)];
            for(int a=0;a<=min(limit[k0]-n,dim-r);++a){
                // A larger k replaces ordinary columns outside the tail.
                int k=max(k0,a);
                for(int s=max(firstTail,n+a);s<=min(limit[k],n+a+dim-k-r);++s){
                    int cap=-charge-a*(e+1)-(s-n-a)*low;
                    if(cap<0)continue;
                    Tail v=tail(s,total[k]);
                    if(cap<v.bill)continue;
                    if(!ways)ways=copies(J^t);
                    int per=ways<<a;
                    if((I(per)<<(dim-s))<need)continue;
                    result[s].use(e,s,cap,per,v);
                }
            }
            if(!t)break;
        }
    }

    // Add one maximal node. The proper lower set must itself be an
    // allowed mask for the preceding order. A later bit distinguishes
    // adjacent identical predecessors in the lexicographically first order.
    void visit(int n){
        if(n==e){test();return;}
        int previous=n==1?0:down[n-1]^(1<<(n-2));
        int ties=0;
        for(int i=2;i<n;++i){
            if((down[i]^(1<<(i-1)))!=(down[i-1]^(1<<(i-2))))continue;
            bool same=true;
            for(int j=i+1;j<n;++j)
                if(((down[j]>>(i-2))^(down[j]>>(i-1)))&1){same=false;break;}
            if(same)ties|=1<<(i-1);
        }
        for(int j=0;j<length[n];++j){
            int x=allowed[n][j];
            if((x&ties&~(x<<1))||pair(bits(x),x)<pair(bits(previous),previous))continue;
            int z=down[n]=x|(1<<(n-1));
            int size=0;
            for(int i=0;i<length[n];++i){
                int b=allowed[n][i],q=b&x;
                if(q==x)allowed[n+1][size++]=b|(1<<(n-1));
                if(present[q])allowed[n+1][size++]=b;
            }
            check(1<=size&&size<=(1<<n),"mask count");
            length[n+1]=size;
            present[z]=1;
            visit(n+1);
            present[z]=0;
        }
    }
    void report(){
        check(generated>=viable&&viable>0,"empty enumeration");
        cout<<"Edges "<<e<<", orders "<<generated<<", capacity "<<viable
            <<", minimum score "<<least<<", maximum stop "<<most<<'\n';
        for(int s=firstTail;s<=most;++s)if(auto a=result[s];a.branches){
            cout<<"  size "<<s<<", branches "<<a.branches<<", floor "<<a.largest
                <<", integer margin "<<a.margin<<'\n';
        }
        cout.flush();
    }
};
}

int main(int argc,char**argv){
    check(argc==1||argc==2,"usage: orders [maximum edges | --from-653]");
    bool early=argc==2&&string(argv[1])=="--from-653";
    if(early){start=653;need=327;firstTail=4;}
    int to=early?9:argc==2?stoi(argv[1]):last;
    check(7<=to&&to<=last,"edge range");
    for(int e=early?5:7;e<=to;++e){
        Order x(e);
        x.visit(1);
        x.report();
    }
    cout<<"All orders through "<<to<<" excluded\n";
}
