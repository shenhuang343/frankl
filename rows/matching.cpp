// Direct construction independent of the boundary proof and Hall's test.
// Masks for rows have at most five bits. Masks for families have at most 32.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>

#ifdef NDEBUG
#error Keep the assertions enabled
#endif

namespace {
using Family=std::uint32_t;
int n,top;
Family supersets[32],subsets[32],with[5],prior[32][32];
std::uint64_t total,stops,matched,outside,weak,pinned,rerouted,profiles,extra_full,max_cases;
Family avoid[5],request[5],maximal[5][16],covered[5];
int counts[5];
bool printed=false;
int first(Family a){return std::countr_zero(a);}
int size(Family a){return std::popcount(a);}
Family mark(int a){return Family(1)<<a;}

bool test_stop(Family H){
    Family K=H;
    for(int a=0;a<=top;++a) if(!(H&mark(a))){
        bool ok=true;
        for(Family b=H;b;b&=b-1)
            if(!(H&mark(a|first(b)))){ok=false;break;}
        if(ok)K|=mark(a);
    }
    // Count the covered configurations in the face containing j.
    bool stopped=true;
    for(int j=0;j<n;++j){
        Family hit=0;
        for(Family b=K&with[j];b;b&=b-1)hit|=supersets[first(b)];
        if(6*size(hit)<top+1)stopped=false;
        covered[j]=hit;
        // The bit position of row y+j exceeds that of y by 2^j.
        avoid[j]=(H&~with[j])&~(H>>(1<<j));
    }
    return stopped;
}

// One vertex for each missing or present incidence. The direct pairs
// are reserved. An augmenting path uses only the remaining vertices.
struct Allocation {
    static constexpr int N=5*32;
    int mate[N],seen[N],stamp;
    Family family;
    bool keep;
    explicit Allocation(Family H):stamp(0),family(H),keep(false){
        std::fill_n(mate,N,-1);std::fill_n(seen,N,0);
    }
    bool extend(int a){
        int y=a/5,j=a%5;
        Family choices=family&supersets[y]&~mark(y);
        if(keep)choices&=with[j];
        for(;choices;choices&=choices-1){
            int x=first(choices);
            for(int b=x^y;b;b&=b-1){
                int i=first(b),target=5*x+i;
                if((family&mark(x^(1<<i)))||seen[target]==stamp)continue;
                if(keep&&(family&subsets[x]&with[j]&~with[i]))continue;
                seen[target]=stamp;
                if(mate[target]<0||extend(mate[target])){
                    mate[target]=a;
                    return true;
                }
            }
        }
        return false;
    }
    bool run(bool restrict_added){
        keep=restrict_added;
        std::fill_n(mate,N,-1);
        for(Family Z=family;Z;Z&=Z-1){
            int y=first(Z);
            for(int b=top^y;b;b&=b-1){
                int j=first(b),x=y|(1<<j);
                if(family&mark(x))mate[5*x+j]=5*y+j;
                else if((request[j]&mark(y))!=0){
                    ++stamp;
                    if(!extend(5*y+j))return false;
                }
            }
        }
        return true;
    }
    void verify(bool count){
        int assigned[32]={};
        for(int q=0;q<N;++q) if(mate[q]>=0){
            int x=q/5,i=q%5,y=mate[q]/5,j=mate[q]%5;
            assert((family&mark(x))&&(family&mark(y)));
            assert((x&y)==y&&(x&(1<<i))&&!(y&(1<<i)));
            assert(!(y&(1<<j))&&!(assigned[y]&(1<<j)));
            assert(keep&&(x&(1<<j)));
            for(Family t=family;t;t&=t-1){
                int w=first(t);
                if((w|x)==x&&(w&(1<<j)))assert(w&(1<<i));
            }
            assigned[y]|=1<<j;
            if(family&mark(y|(1<<j))){
                assert(x==(y|(1<<j))&&i==j);if(count)++pinned;
            }else{
                assert(!(family&mark(x^(1<<i)))&&size(x^y)>=2);
                assert(request[j]&mark(y));
                if(count)++rerouted;
            }
        }
        for(int x=0;x<=top;++x){
            int needed=0;
            if(family&mark(x))for(int j=0;j<n;++j)
                if(!(x&(1<<j))&&((request[j]&mark(x))||(family&mark(x|(1<<j)))))
                    needed|=1<<j;
            assert(assigned[x]==needed);
        }
    }
};

bool tails(Family H){
    int c=0;
    for(int l=n;l>=0;--l){
        int a=0;
        for(Family b=H;b;b&=b-1)if(size(first(b))==l)++a;
        c+=a*(2*l-n);
        if(c<l*a)return false;
    }
    return true;
}

void exhibit(Family H){
    if(!printed){
        printed=true;
        std::cout<<"rank tests hold but no unlabelled matching, rows";
        for(Family t=H;t;t&=t-1)std::cout<<" "<<first(t);
        std::cout<<"\n";
    }
}
// For each label j retain all maximal sets of nonedge requests obtainable
// from one common base. A matching remains valid after removing requests.
void faces(){
    for(int j=0;j<n;++j){
        int m=0;
        for(int b=0;b<=top;++b)if(!(b&(1<<j))){
            Family face=supersets[b|(1<<j)];
            if(size(covered[j]&face)*3<size(face))continue;
            Family take=avoid[j]&supersets[b];
            bool sub=false;
            for(int k=0;k<m;++k)if(!(take&~maximal[j][k]))sub=true;
            if(sub)continue;
            int kept=0;
            for(int k=0;k<m;++k)if(maximal[j][k]&~take)maximal[j][kept++]=maximal[j][k];
            assert(kept<16);
            maximal[j][kept]=take;m=kept+1;
        }
        if(!m){maximal[j][0]=0;m=1;}
        counts[j]=m;
    }
}
void combinations(Allocation& a,int j,bool all){
    if(j==n){
        assert(a.run(true));a.verify(false);++profiles;
        if(all)++extra_full;
        return;
    }
    for(int k=0;k<counts[j];++k){
        request[j]=maximal[j][k];
        combinations(a,j+1,all&&request[j]==avoid[j]);
    }
}

void inspect(Family H){
    ++total;
    bool stop=test_stop(H);
    Allocation a(H);
    std::copy_n(avoid,n,request);
    if(stop){
        ++stops;
        assert(a.run(true));a.verify(true);++matched;
        return;
    }
    if(a.run(false))++outside;
    else if(tails(H)){++weak;exhibit(H);}
    faces();
    auto old=profiles;
    combinations(a,0,true);
    max_cases=std::max(max_cases,profiles-old);
}

// Enumerate in increasing order. All unions with earlier rows are
// either the new row or strictly later, so their inclusion is forced.
void visit(int a,Family H,Family need){
    if(a==top){inspect(H|mark(top));return;}
    if(!(need&mark(a)))visit(a+1,H,need);
    Family force=0;
    for(Family t=H;t;t&=t-1)force|=prior[a][first(t)];
    visit(a+1,H|mark(a),need|force);
}
}

int main(){
    for(n=1;n<=5;++n){
        top=(1<<n)-1;
        total=stops=matched=outside=weak=pinned=rerouted=0;
        profiles=extra_full=max_cases=0;
        for(int j=0;j<n;++j)with[j]=0;
        for(int x=0;x<=top;++x){
            supersets[x]=subsets[x]=0;
            for(int y=0;y<=top;++y){
                prior[x][y]=mark(x|y);
                if((x|y)==y)supersets[x]|=mark(y);
                if((x|y)==x)subsets[x]|=mark(y);
            }
            for(int i=0;i<n;++i)if(x&(1<<i))with[i]|=mark(x);
        }
        visit(0,0,0);
        assert(total>=stops&&stops==matched);
        std::cout<<"n "<<n<<" total "<<total<<" stopped "<<stops<<" matched "<<matched
                 <<" direct "<<pinned<<" other "<<rerouted
                 <<" other families with weak matching "<<outside<<" rank tests only "<<weak<<"\n"
                 <<"   outside stop, local choices "<<profiles<<" full "<<extra_full
                 <<" maximum per family "<<max_cases<<"\n";
    }
}
