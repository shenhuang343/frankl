// Independent small-tail check. Work with rows, joining downward
// through the levels and enforcing all required larger unions.
#include <algorithm>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;

namespace {
using U=unsigned long long;
U one(int i){return 1ULL<<i;}
int first(U a){assert(a);return countr_zero(a);}
int pop(U a){return popcount(a);}
struct Search{
    int s,all,least,limit;
    U layer[7]{},above[64]{},edge[64]{};
    long long raw=0,closed=0;
    int most=0;
    Search(int d,int n,int c):s(d),all((1<<s)-1),least(n),limit(c){
        for(int i=0;i<=all;++i){
            layer[pop(i)]|=one(i);
            for(int j=i;j<=all;++j)if((j&i)==i)above[i]|=one(j);
        }
    }
    U allowed(U h,int k){
        U pool=0;
        for(U v=layer[k];v;v&=v-1){
            int a=first(v);
            bool ok=true;
            for(U z=h&~1ULL;z;z&=z-1)
                if(!(h&one(a|first(z)))){ok=false;break;}
            if(ok)pool|=one(a);
        }
        for(U x=pool;x;x&=x-1){
            int a=first(x);
            U ok=0;
            for(U y=x&(x-1);y;y&=y-1)
                if(h&one(a|first(y)))ok|=one(first(y));
            edge[a]=ok;
        }
        return pool;
    }
    bool stop(U h){
        U hit[6]={};
        for(U z=h;z;z&=z-1){
            int q=first(z);
            for(int a=q;a;a&=a-1)hit[first(a)]|=above[q];
        }
        for(int i=0;i<s;++i)if(3*pop(hit[i])<(1<<(s-1)))return false;
        return true;
    }
    // Assign each pair either one of the two single lifts or both bits.
    void colour(U h,U left,U a,U b){
        if(pop(a)>2||pop(b)>2)return;
        if(left){
            U pick=one(first(left));
            colour(h,left^pick,a|pick,b);
            colour(h,left^pick,a,b|pick);
            colour(h,left^pick,a,b);
            return;
        }
        int once=0,twice=0;
        for(U z=a|b;z;z&=z-1){
            int v=first(z);
            if(twice&v)return;
            twice|=once&v;
            once|=v;
        }
        if(pop(a|b)==4&&once==twice)return;
        auto free=[&](U except){
            U allowed=h;
            for(U z=h&layer[2]&~except;z;z&=z-1)allowed&=~above[first(z)];
            return pop(allowed);
        };
        most=max(most,min(free(a),free(b)));
    }
    void pairs(U h,U y,int n,int c){
        ++raw;
        if(n>=least&&c<=limit){
            if(s==6)assert(!stop(h));
            else {++closed;colour(h,h&layer[2],0,0);}
        }
        int bound=pop(y);
        if(n+bound<least||c-(s-4)*bound>limit)return;
        for(;y;y&=y-1){
            int i=first(y);
            if(n+pop(y)<least)break;
            pairs(h|one(i),y&edge[i],n+1,c-(s-4));
        }
    }
    void triples(U h,U t,int n,int c,int pt){
        if(n+pop(t)+pt<least)return;
        if(n+pt>=least&&c-pt*(s-4)<=limit){
            U y=allowed(h,2);
            if(n+pop(y)>=least)pairs(h,y,n,c);
        }
        for(;t;t&=t-1){
            int i=first(t);
            if(n+pop(t)+pt<least)break;
            triples(h|one(i),t&edge[i],n+1,c+6-s,pt);
        }
    }
    void upper(U h,U y,int n,int c){
        // At six coordinates only, the pair count p satisfies
        // c-2p+6 >= 2p. Adding one more four-set raises c by two.
        int pt=s==6?(s+c)/4:pop(layer[2]);
        if(s==6&&c-pt*2>limit)return;
        if(n+pt+pop(layer[3])>=least){
            U t=allowed(h,3);
            triples(h,t,n,c,pt);
        }
        if(s==6)for(;y;y&=y-1){
            int i=first(y);
            upper(h|one(i),y&edge[i],n+1,c+8-s);
        }
    }
    void run(){
        U h=one(all)|1;
        if(s==4)upper(h,0,2,0);
        else for(int i=0;i<=s;++i){
            U t=s==6?allowed(h,4):0;
            upper(h,t,2+i,(s-2)*i);
            if(i<s)h|=one(all^(1<<i));
        }
        cout<<"Size "<<s<<", pair search nodes "<<raw;
        if(s==6)cout<<", stops 0\n";
        else {
            cout<<", internal families "<<closed<<", maximum smaller unforced count "<<most<<'\n';
            assert(closed==(s==4?7:386)&&most==(s==4?2:4));
        }
    }
};
}

int main(){
    Search(4,11,8).run();
    Search(5,16,13).run();
    Search(6,23,10).run();
}
