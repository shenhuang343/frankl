// All pairs with one or two nonclosed supports. No floating point.
// With --stream, send only the tables that improve on independence.
#include "families.hpp"

constexpr int S=65536;
int low[257], high[257]; // lower and upper bounds on S*t*log2(t)
struct Model {
    int canon, n, k;
    Cells x;
    Order q, w;
};

void logs() {
    for (int t=1; t<=256; t++) {
        Z z=power(t,S);
        int l=mpz_sizeinbase(z.get_mpz_t(),2)-1;
        low[t]=t*l;
        high[t]=t*(l+int(!has_single_bit(unsigned(t))));
    }
}
// k is the maximum number, capped at two, of disjoint pairs
// whose unions are different and outside the support.
int packing(const Law& a) {
    vector<pair<int,int>> bad;
    for (int i=0; i<a.n; i++) for (int j=0; j<i; j++) {
        int u=a.x[i]|a.x[j], pair=(1<<i)|(1<<j);
        if (a.mask&(1<<u)) continue;
        for (auto [v,b] : bad) if (u!=v && !(b&pair)) return 2;
        bad.emplace_back(u,pair);
    }
    return !bad.empty();
}

Model makeModel(int mask) {
    Law a{};
    a.mask=a.canon=mask;
    for (int x=15; x>=0; x--) if (mask&(1<<x)) a.x[a.n++]=x;
    int k=packing(a);
    int lo[16]{}, hi[16]{};
    for (int h=0; h<16; h++) {
        Cells hist{};
        for (int i=0; i<a.n; i++) hist[a.x[i]&h]++;
        for (int t : hist) {lo[h]+=low[t]; hi[h]+=high[t];}
        if (has_single_bit(unsigned(h))) a.q[countr_zero(unsigned(h))]=hist[0];
    }
    vector<Order> reads;
    for (Order p : orders) {
        int b=0;
        for (int i=0; i<a.n; i++) b|=1<<renameRow(a.x[i],p);
        a.canon=min(a.canon,b);
        if (a.q[p[0]]<=a.q[p[1]] && a.q[p[1]]<=a.q[p[2]] && a.q[p[2]]<=a.q[p[3]])
            reads.push_back(p);
    }
    if (!k) {
        assignOrders(a);
        reads.clear();
        for (const auto& w:a.good) reads.push_back(w.read);
    }
    Order w{};
    for (Order p:reads) {
        int h=0;
        for (int i:p) {
            int r=h|(1<<i);
            w[i]+=hi[h]-lo[r];
            h=r;
        }
    }
    int cnt=int(reads.size());
    require(cnt>0,"no order");
    for(int& u:w) u=(u+cnt-1)/cnt;
    return {a.canon,a.n,k,a.x,a.q,w};
}

int cost(const Cells& c) {
    int sum=0;
    for(int e:c) sum+=high[e];
    return sum;
}
long long tested=0, moved=0, labeled=0;
long long minSlack=1LL<<60;

void pairProof(const Model& a,const Model& b,int x,int y,bool stream) {
    int n=a.n, m=b.n;
    long long target=0;
    for(int i=0;i<4;i++) target+=a.w[i]*b.q[i]+a.q[i]*b.w[i];
    // Factor five avoids division when subtracting the 8/5 allowance.
    long long bound=5*(low[n*m]-target)+8LL*S*(m*a.k+n*b.k);
    Cells c{};
    for(int i=0;i<n;i++) for(int j=0;j<m;j++) c[a.x[i]|b.x[j]]++;
    int h=cost(c);
    if(5LL*h>bound) {
        Table T{};
        for(auto& row:T) row.fill(1);
        for(int step=0;step<20 && 5LL*h>bound;step++) {
            bool changed=false;
            for(int i=0;i<n && 5LL*h>bound;i++) for(int j=0;j<m;j++) if(T[i][j])
                for(int u=0;u<i;u++) for(int v=0;v<m;v++) if(v!=j) {
                    int A=a.x[i]|b.x[j],B=a.x[u]|b.x[v],D=a.x[i]|b.x[v],E=a.x[u]|b.x[j];
                    while(T[i][j] && T[u][v]) {
                        int t=c[A]--; int s=c[B]--; int r=++c[D]; int z=++c[E];
                        int gain=high[t]-high[t-1]+high[s]-high[s-1]
                                -high[r]+high[r-1]-high[z]+high[z-1];
                        if (gain<=0) {c[A]++;c[B]++;c[D]--;c[E]--;break;}
                        h-=gain; changed=true;
                        T[i][j]--;T[u][v]--;T[i][v]++;T[u][j]++;
                    }
                }
            if(!changed) break;
        }
        // Recompute from the actual integer matrix.
        Cells col{}, actual{};
        string record;
        if(stream) for(int id:{x,y}) {
            record.push_back(char(id&255));record.push_back(char(id>>8));
        }
        for(int i=0;i<n;i++) {
            int row=0;
            for(int j=0;j<m;j++) {
                int t=T[i][j];
                require(0<=t && t<=m,"bad cell");
                col[j]+=t;row+=t;
                actual[a.x[i]|b.x[j]]+=t;
                if(stream) record.push_back(char(t));
            }
            require(row==m,"bad row");
        }
        for(int j=0;j<m;j++) require(col[j]==n,"bad column");
        require(actual==c && h==cost(actual),"inconsistent histogram");
        if(stream) cout.write(record.data(),record.size());
        moved++;
    }
    if(5LL*h>bound) {
        cerr<<"unproved pair "<<x<<" "<<y<<"\n";
        throw runtime_error("entropy");
    }
    minSlack=min(minSlack,bound-5LL*h);
    tested++;
}

int main(int argc,char** argv) {
    bool stream=argc==2 && string(argv[1])=="--stream";
    require(argc==1 || stream,"argument");
    ios::sync_with_stdio(false);
    ostream& log=stream?cerr:cout;
    logs();
    Order p{0,1,2,3};
    do { orders.push_back(p); } while(next_permutation(p.begin(),p.end()));
    for(int i=0;i<=16;i++) f[i]=power(i,i);
    vector<Model> data(65536);
    int orbits=0,groups[3]{}, multiplicity[65536]{};
    for(int i=1;i<=65535;i++) {
        data[i]=makeModel(i);
        groups[data[i].k]++;
        multiplicity[data[i].canon]++;
    }
    for(int i=1;i<=65535;i++) if(data[i].canon==i) {
        orbits++;
        for(int j=1;j<=65535;j++) if(data[j].canon>=i && (data[i].k || data[j].k)) {
            pairProof(data[i],data[j],i,j,stream);
            labeled+=1LL*multiplicity[i]*(data[j].canon==i?1:2);
        }
    }
    require(labeled==65535LL*65535-4959LL*4959,"labeled count");
    require(!stream || bool(cout.flush()),"write");
    log<<"orbits "<<orbits<<" k=0 "<<groups[0]<<" k=1 "<<groups[1]<<" k=2 "<<groups[2]<<"\n"
       <<"checked "<<tested<<" labeled "<<labeled<<" changed "<<moved<<"\n"
       <<"minimum slack in units of 1/(5*65536*nm) "<<minSlack<<"\n";
}
