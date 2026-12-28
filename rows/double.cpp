// The two projections of double.md. List the surviving triples of
// internal sum, lower score and capacity for each order size.
// Keep the order enumeration in step with orders.cpp.
#include <algorithm>
#include <bit>
#include <iostream>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;

namespace {
constexpr int last=11, masks=1<<(last-1);
using I=long long;
void check(bool b,const char* why){if(!b)throw runtime_error(why);}
int bits(int a){return popcount(unsigned(a));}
int indexOf(int a){return countr_zero(unsigned(a))+1;}
constexpr int large=100000;

struct Entry { int inside, score, capacity; };
struct Family {
    vector<Entry> list[15];
    int global=large;
    void print(bool first,int e) const{
        cout<<(first?"first ":"second ")<<e<<" "<<global<<'\n';
        for(int s=4;s<=14;++s)for(auto [c,v,l]:list[s])
            cout<<s<<" "<<l<<" "<<c<<" "<<v<<'\n';
        cout.flush();
    }
};

struct Order {
    int e,price[last]{},down[last]{},present[masks]{},count[masks]{};
    int allowed[last+1][masks]{},length[last+1]{};
    I generated=0,viable=0;
    bool first;
    Family profile;
    map<pair<int,int>,int> best[15];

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

    // The first order uses fifteen columns, including the one
    // discarded at the next projection. The second uses fourteen.
    void test(){
        ++generated;
        int J=0,low=large;
        int free=e+int(first),dim=14+int(first),need=first?351:343;
        for(int i=1;i<e;++i){
            int j=0;
            for(int z=0;z<e;++z)j+=((down[z]&down[i])!=down[i]);
            check(j>=1&&j<e,"incidence");
            price[i]=int(first)-e+2*((first&&j==1)?3:j);
            low=min(low,price[i]);
            if(present[down[i]^(1<<(i-1))])J|=1<<(i-1);
        }
        int r=bits(J),k0=0;
        while((length[e]<<k0)<need)++k0;
        if(k0+r>dim||(first&&low>0))return;
        ++viable;

        // Global lower bound, unrestricted placement of column j.
        int fee[16]{},u=0;
        for(int t=J;t;t&=t-1)fee[u++]=price[indexOf(t)];
        for(int j=0;j<k0;++j)fee[u++]=free;
        while(u<dim)fee[u++]=low;
        sort(fee,fee+dim);
        int val=-8*e;
        for(int j=0;j<13;++j)val+=8*fee[j];
        val-=5*(fee[11]+fee[12])/2;
        profile.global=min(profile.global,val);

        for(int t=J;;t=(t-1)&J){
            int n=bits(t),charge=0,ways=0,peak=low;
            int outside[16]{},n0=0;
            for(int a=t;a;a&=a-1){
                int p=price[indexOf(a)];
                charge+=p;
                peak=max(peak,p);
            }
            for(int a=J^t;a;a&=a-1)outside[n0++]=price[indexOf(a)];
            for(int a=0;a<=dim-r;++a){
                int k=max(k0,a);
                for(int z=0;z<=dim-r-k;++z){
                    int s=n+a+z-int(first);
                    if(s<4)continue;
                    // Four squares force the price of j down to at
                    // most 3 in the ten-edge first projection.
                    int drop=first?(a?free:peak):0;
                    if(first&&e==10)drop=min(drop,3);
                    int inside=charge+a*free+z*low-drop;
                    // The other order cannot offset a larger sum.
                    constexpr int firstLimit[]={0,0,0,0,0,9,8,8,6,5,4};
                    constexpr int secondLimit[]={0,0,0,5,5,5,5,4,3,2,2,0};
                    if(inside>s*(first?firstLimit[e]:secondLimit[e]))continue;
                    if(!ways)ways=copies(J^t);
                    int per=ways<<a;
                    if((per<<(14-s))<need)continue;

                    // Only the first 14-s positions can receive the
                    // discounts. For s>=12 we only test the sum and
                    // capacity. There must be no surviving pair.
                    int score=0;
                    if(s<=11){
                        int x=n0;
                        for(int j=0;j<k-a;++j)outside[x++]=free;
                        while(x<14-s)outside[x++]=low;
                        check(x==14-s&&x>=3,"position count");
                        score=-8*e+8*inside;
                        int p=-large,q=-large,h=-large;
                        for(int j=0;j<x;++j){
                            score+=8*outside[j];
                            int v=outside[j];
                            if(v>p)swap(v,p);
                            if(v>q)swap(v,q);
                            if(v>h)swap(v,h);
                        }
                        check((q+h)%2==0,"parity");
                        score-=8*p+5*(q+h)/2;
                        check(score>=val,"global score");
                    }
                    auto key=make_pair(-per,inside);
                    auto it=best[s].try_emplace(key,score).first;
                    it->second=min(it->second,score);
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
    void run(bool primary){
        first=primary;
        visit(1);
        check(viable>0&&profile.global<large,"empty enumeration");
        I kept=0;
        for(int s=4;s<=14;++s){
            for(auto [p,v]:best[s]){
                int l=-p.first,c=p.second;
                auto &z=profile.list[s];
                bool skip=false;
                for(auto [x,y,k]:z)
                    if(x<=c&&y<=v&&k>=l){skip=true;break;}
                if(!skip){z.push_back({c,v,l});++kept;}
            }
        }
        cerr<<(first?"First ":"Second ")<<e<<", orders "<<generated
            <<", viable "<<viable<<", retained "<<kept<<'\n';
        profile.print(first,e);
    }
};
}

int main(){
    for(int r=5;r<=10;++r)Order(r).run(true);
    for(int t=3;t<=11;++t)Order(t).run(false);
}
