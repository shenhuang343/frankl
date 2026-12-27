// No floating-point computations. Compile with -std=c++20 -lgmpxx -lgmp.
// --stream emits one binary transportation table per tested pair for replay.py.
#include "families.hpp"
vector<Law> allLaws() {
    vector<Law> laws;
    for (int mask=1; mask<65536; mask++) {
        Law a{};
        a.canon=a.mask=mask;
        for (int x=15; x>=0; x--) if (mask&(1<<x)) a.x[a.n++]=x;
        bool closed=true;
        for (int j=0; j<a.n; j++) for (int i=0; i<j; i++)
            if (!(mask&(1<<(a.x[i]|a.x[j])))) closed=false;
        if (!closed) continue;
        for (Order p : orders) {
            int b=0;
            for (int i=0; i<a.n; i++) b |= 1<<renameRow(a.x[i],p);
            a.canon=min(a.canon,b);
        }
        assignOrders(a);
        laws.push_back(move(a));
    }
    return laws;
}
struct Ratio { Z u,v; };
Ratio largest(const Law& a, const Order& q) {
    Ratio best{0,1};
    for (const Charge& w : a.good) {
        Z u=1, v=1;
        for (int i=0; i<4; i++) if (q[i]) {
            u*=power(w.num[i],q[i]);
            v*=power(w.den[i],q[i]);
        }
        if (u*best.v>v*best.u) best={move(u),move(v)};
    }
    return best;
}
// Rank all products of two consecutive-cost ratios. Used only for search.
int rank2[513][513];
void ranks(int cap) {
    struct Pair { int i,j; Z u,v; };
    vector<Pair> list;
    for (int i=1; i<=cap; i++) for (int j=1; j<=i; j++)
        list.push_back({i,j,f[i]*f[j],f[i-1]*f[j-1]});
    sort(list.begin(),list.end(),[](const Pair& a,const Pair& b){return a.u*b.v < b.u*a.v;});
    int k=0;
    for (size_t t=0; t<list.size(); t++) {
        const Pair& a=list[t];
        if (t==0 || list[t-1].u*a.v!=list[t-1].v*a.u) k++;
        rank2[a.i][a.j]=rank2[a.j][a.i]=k;
    }
}
Z product(const Cells& c) {
    Z v=1;
    for (int k : c) if (k>1) v*=f[k];
    return v;
}
struct Search {
    const Law &a,&b;
    Ratio score; // 2^(mn*required entropy)
    Table table{};
    Cells count{};
    Search(const Law& a, const Law& b) : a(a), b(b) {
        Ratio l=largest(a,b.q), r=largest(b,a.q);
        score={l.u*r.u,l.v*r.v};
    }
    void tally() {
        count.fill(0);
        for (int i=0; i<a.n; i++) for (int j=0; j<b.n; j++)
            count[a.x[i]|b.x[j]]+=table[i][j];
    }
    bool swaps(int mult) {
        Z bound=(f[mult*a.n*b.n]*power(score.v,mult))/power(score.u,mult);
        for (auto& row : table) row.fill(mult);
        tally();
        if (product(count)<=bound) return true;
        for (int round=0; round<16; round++) {
            bool changed=false;
            for (int i=0;i<a.n;i++) for (int j=0;j<b.n;j++) if (table[i][j])
                for (int u=0;u<i;u++) for (int v=0;v<b.n;v++) if (v!=j) {
                    int A=a.x[i]|b.x[j], B=a.x[u]|b.x[v];
                    int D=a.x[i]|b.x[v], E=a.x[u]|b.x[j];
                    for (int r=1;r<=min(table[i][j],table[u][v]);r++) {
                        int t=count[A]--; int s=count[B]--;
                        int y=++count[D]; int z=++count[E];
                        if (rank2[t][s] <= rank2[y][z]) {
                            count[A]++; count[B]++; count[D]--; count[E]--; break;
                        }
                        changed=true;
                        table[i][j]--; table[u][v]--; table[i][v]++; table[u][j]++;
                        if (product(count)<=bound) return true;
                    }
                }
            if (!changed) break;
        }
        return false;
    }
    // Split both current lists on the same coordinate, nesting the two omission events.
    bool nest(Order p,int k,unsigned I,unsigned J,int mass) {
        if (!mass) return true;
        if (k==4) {
            require(has_single_bit(I)&&has_single_bit(J),"unsplit leaf");
            table[countr_zero(I)][countr_zero(J)]+=mass;
            return true;
        }
        unsigned X=0, Y=0;
        for (int i=0;i<a.n;i++) if (!(a.x[i]&(1<<p[k]))) X|=I&(1u<<i);
        for (int i=0;i<b.n;i++) if (!(b.x[i]&(1<<p[k]))) Y|=J&(1u<<i);
        int n=popcount(I),m=popcount(J);
        int x=mass*popcount(X), y=mass*popcount(Y);
        if (x%n || y%m) return false;
        x/=n; y/=m;
        return nest(p,k+1,X,Y,min(x,y)) && nest(p,k+1,X,J^Y,max(0,x-y))
            && nest(p,k+1,I^X,Y,max(0,y-x)) && nest(p,k+1,I^X,J^Y,mass-max(x,y));
    }
    bool byOrder(int mult) {
        int total=mult*a.n*b.n;
        Z bound=(f[total]*power(score.v,mult))/power(score.u,mult);
        for (Order p : orders) {
            table={};
            if (!nest(p,0,(1u<<a.n)-1,(1u<<b.n)-1,total)) continue;
            tally();
            if (product(count)<=bound) return true;
        }
        return false;
    }
    // Independent of how the table was found.
    bool verify(int mult, bool stream) {
        int N=mult*a.n*b.n;
        Cells col{};
        string line;
        if (stream) for (int mask : {a.mask,b.mask}) {
            line.push_back(char(mask&255)); line.push_back(char(mask>>8));
        }
        for (int i=0; i<a.n; i++) {
            int row=0;
            for (int j=0; j<b.n; j++) {
                int e=table[i][j];
                require(e>=0 && e<=mult*b.n,"bad cell");
                row+=e; col[j]+=e;
                if (stream) line.push_back(char((2/mult)*e));
            }
            require(row==mult*b.n,"row sum");
        }
        for (int j=0; j<b.n; j++) require(col[j]==mult*a.n,"column sum");
        tally();
        Z left=f[N]*power(score.v,mult), right=product(count)*power(score.u,mult);
        require(left>=right,"entropy failure");
        if (stream) cout.write(line.data(),line.size());
        return left==right;
    }
};
int main(int argc, char** argv) {
    bool stream=argc==2 && string(argv[1])=="--stream";
    require(argc==1 || stream,"unrecognized option");
    ios::sync_with_stdio(false);
    ostream& out=stream?cerr:cout;
    Order p{0,1,2,3};
    do { orders.push_back(p); } while (next_permutation(p.begin(),p.end()));
    for (int i=0; i<=512; i++) f[i]=power(i,i);
    auto laws=allLaws();
    ranks(512);
    int reps=0, checks=0, equal=0;
    long long choices=0;
    int used[4]{};
    for (const Law& a : laws) if (a.mask==a.canon) {
        reps++;
        for (const Law& b : laws) if (b.canon>=a.canon) {
            Search test(a,b);
            int method=test.swaps(1)?0:test.byOrder(1)?1:test.swaps(2)?2:test.byOrder(2)?3:4;
            if (method==4) {
                cerr<<"failed pair "<<a.mask<<" "<<b.mask<<"\n";
                return 1;
            }
            used[method]++;
            equal+=test.verify(method<2?1:2,stream);
            choices+=a.good.size()*b.good.size();
            checks++;
        }
    }
    require(laws.size()==4959 && reps==367 && checks==911296,"coverage");
    require(!stream || bool(cout.flush()),"stream failed");
    out<<"families "<<laws.size()<<" orbits "<<reps<<" sorted orders "<<sortedOrders
       <<" retained "<<accepted<<"\n"
       <<"pairs "<<checks<<" order pairs covered "<<choices<<" tight "<<equal<<"\n"
       <<"denominator mn by exchanges "<<used[0]<<" by nesting "<<used[1]<<"\n"
       <<"denominator 2mn by exchanges "<<used[2]<<" by nesting "<<used[3]<<"\n";
}
