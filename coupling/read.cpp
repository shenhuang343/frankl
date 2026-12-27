// Independent table checker. Its inputs are the text from catalog.py and
// a binary stream of the modified tables. Only the standard library is needed.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace std;
using Word = array<int,16>;
struct Law {
    int rep, k, n;
    array<long long,4> w, omit;
    Word row;
};
static Law dataSet[65536];
static long long lo[257], hi[257], seen, replacements, exact, labeled;
static int multiplicity[65536];

void check(bool ok) { if (!ok) throw runtime_error("replay failure"); }
void load(ifstream& src) {
    for (int i=0;i<=256;i++) src>>lo[i]>>hi[i];
    for (int code=1;code<=65535;code++) {
        Law& a=dataSet[code];
        int x;
        src>>x>>a.rep>>a.k;
        check(x==code && 1<=a.rep && a.rep<=code && 0<=a.k && a.k<=2);
        check(dataSet[a.rep].rep==a.rep && dataSet[a.rep].k==a.k);
        ++multiplicity[a.rep];
        for(auto& u:a.w) {src>>u;check(0<=u && u<1100000);}
        for(int h=15;h>=0;h--) if ((code>>h)&1) {
            for(int i=0;i<4;i++) a.omit[i]+=!(h&(1<<i));
            a.row[a.n++]=h;
        }
    }
    check(bool(src));
    long long extra;
    check(!(src>>extra));
}

long long budget(const Word& totals,int mass) {
    long long h=lo[mass];
    for(int t:totals) h-=hi[t];
    return h;
}

int nextCode() {
    int a=cin.get(),b=cin.get();
    check(a>=0 && b>=0);
    return a+256*b;
}

void verify(int x,int y) {
    const Law& a=dataSet[x];
    const Law& b=dataSet[y];
    long long goal=-8LL*65536*(a.k*b.n+b.k*a.n);
    for(int i=0;i<4;i++) goal+=5*(a.omit[i]*b.w[i]+b.omit[i]*a.w[i]);
    int count=a.n*b.n;
    Word c{};
    for(int j=0;j<b.n;j++) for(int i=0;i<a.n;i++) ++c[b.row[j]|a.row[i]];
    long long lhs=5*budget(c,count);
    if (lhs<goal) {
        check(nextCode()==x && nextCode()==y);
        unsigned char e[256];
        check(bool(cin.read(reinterpret_cast<char*>(e),count)));
        Word ra{},rb{},z{};
        for(int l=0;l<count;l++) {
            int i=l/b.n,j=l%b.n;
            ra[i]+=e[l];
            rb[j]+=e[l];
            z[a.row[i]|b.row[j]]+=e[l];
        }
        for(int i=0;i<a.n;i++) check(ra[i]==b.n);
        for(int j=0;j<b.n;j++) check(rb[j]==a.n);
        lhs=5*budget(z,count);
        check(lhs>=goal);
        ++replacements;
    }
    if(lhs==goal) ++exact;
    ++seen;
    labeled+=multiplicity[x]*(b.rep==x?1:2);
}
int main(int argc,char**argv) {
    check(argc==2);
    ios::sync_with_stdio(false);
    ifstream src(argv[1]);
    load(src);
    int fixed=0,closed=0;
    for (int i=1;i<65536;i++) {
        if (dataSet[i].k==0) ++closed;
        if (dataSet[i].rep!=i) continue;
        ++fixed;
        for (int j=1;j<65536;j++) {
            if(dataSet[j].rep<i) continue;
            if(dataSet[i].k+dataSet[j].k>0) verify(i,j);
        }
    }
    check(cin.get()==EOF && cin.eof());
    check(fixed==3983 && closed==4959 && labeled==65535LL*65535-4959LL*4959);
    cout<<"orbits "<<fixed<<" closed "<<closed<<" labeled "<<labeled<<"\n";
    cout<<"checked "<<seen<<" changed "<<replacements<<" rounded ties "<<exact<<"\n";
}
