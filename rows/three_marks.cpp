// Local tests for the three-mark proof. The three low bits are the marks.
// Only the local hypotheses are imposed. No minimality assumption is used.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#ifdef NDEBUG
#error Build with assertions enabled
#endif

namespace {
using Fam = std::uint32_t;
using Num = std::uint64_t;

int first(Fam f) { return std::countr_zero(f); }
Fam bit(int x) { assert(0 <= x && x <= 31); return Fam(1) << x; }
bool has(Fam f, int x) { return (f & bit(x)) != 0; }
int cnt(Fam f) { return std::popcount(f); }
Fam positions[5], sub[32];
int top;
Num families, bare, tight_tests, sites, ordinary, triangle, later, strict_move,
    extra_one, extra_two, single_base_wrong, checks, pairs, tails[3];
constexpr int mark[3] = {1,2,4};

int gap(Fam F, int i) { return cnt(F) - 2*cnt(F & positions[i]); }
Fam fill(Fam F, int X) {
    Fam H = F;
    for (Fam f=F; f; f&=f-1) H |= bit(first(f) | X);
    return H;
}
bool closed(Fam F) {
    for (Fam f=F; f; f&=f-1) {
        int X=first(f);
        for (Fam g=f&(f-1); g; g&=g-1) if (!has(F,X|first(g))) return false;
    }
    return true;
}
bool generator(Fam F, int x) {
    assert(x && has(F,x));
    int join=0;
    for (Fam f=F & sub[x] & ~bit(x); f; f&=f-1) join |= first(f);
    return join != x;
}
bool maximal(Fam F, int B, int t) {
    if (has(F,B|t)) return false;
    bool occupied=false;
    for (Fam f=F; f; f&=f-1) {
        int v=first(f)&~7;
        if (v==B) occupied=true;
        if (v!=B && (v&B)==B && !has(F,v|t)) return false;
    }
    return occupied;
}
void check(Fam F, Fam H) {
    ++checks;
    assert(has(H,0) && closed(H));
    int cost=cnt(F^H);
    std::array<int,3> gs{};
    for (int i=0;i<3;++i) gs[i]=gap(H,i)-gap(F,i);
    std::sort(gs.begin(),gs.end());
    assert(gs[0]>=0);
    int j=int(std::count(gs.begin(),gs.end(),0));
    assert(j<3 && gs[j]>=(1<<j));
    assert(cost+(1<<j)<=8);
    ++tails[j];
    for (int i=3;i<5;++i) assert(gap(F,i)-gap(H,i)<=cost);
}
void visit(Fam F) {
    ++families;
    bool full=true;
    for (int B=8;B<=top;B+=8) {
        if (!maximal(F,B,0)) continue;
        full=false;
        ++sites;
        Fam H=fill(F,B);
        assert(closed(H) && has(H,B));
        Fam E=H & ~F;
        assert(!(E & ~(Fam(255)<<B)));
        Fam D=E>>B;
        assert(has(D,0) && !has(D,7));
        int a=0,b=0,c=0;
        for (int i:mark) for (int j:mark) if (j!=i) {
            int k=7^i^j;
            if (has(D,i) && has(D,j) && !has(D,k) && has(D,i|j) && has(D,i|k)) {
                a=i; b=j; c=k;
            }
        }
        if (a) {
            ++later;
            assert(!has(H,B|c));
            bool found=false;
            for (int V=B;V<=top;V+=8) {
                if ((V&B)!=B || !maximal(H,V,c)) continue;
                found=true;
                strict_move+=(V!=B);
                assert(has(H,V));
                Fam J=fill(H,V|c);
                Fam added=J&~H;
                assert(has(added,V|c) && !(added & ~(bit(V|c)|bit(V|b|c))));
                if (has(D,b|c)) assert(cnt(added)==1);
                if (cnt(added)==1) ++extra_one;
                else ++extra_two;
                check(F,J);
            }
            assert(found);
            if (!closed(H | bit(B|c) | bit(B|b|c))) ++single_base_wrong;
            continue;
        }
        Fam remove=0;
        for (int i:mark) for (int j:mark) if (i<j) {
            int t=i|j;
            if (!has(D,t) || (has(D,i) && has(D,j))) continue;
            int X=-1;
            for (Fam f=F&sub[B|t]; f; f&=f-1)
                if ((first(f)&7)==t) { X=first(f); break; }
            assert(X>0 && (X&~7)!=B);
            assert(generator(F,X) && generator(H,X));
            remove|=bit(X);
            ++pairs;
        }
        if (cnt(remove)==3) {
            ++triangle;
            check(F,F&~remove);
        } else {
            ++ordinary;
            check(F,H&~remove);
        }
    }
    if (full) {
        ++bare;
        for (Fam f=F; f; f&=f-1) assert(has(F,first(f)&~7));
        for (int i=0;i<3;++i) {
            if (gap(F,i)!=0 || has(F,mark[i])) continue;
            ++tight_tests;
            bool found=false;
            for (Fam f=F&positions[i]; f; f&=f-1) {
                int X=first(f);
                if ((X&7)!=mark[i] && generator(F,X)) { found=true; break; }
            }
            assert(found);
        }
    }
}
// Descending order. Excluding a larger union cannot be undone later.
void enumerate(int x,Fam F) {
    if (!x) { visit(F|1); return; }
    enumerate(x-1,F);
    for (Fam f=F;f;f&=f-1) if (!has(F,x|first(f))) return;
    enumerate(x-1,F|bit(x));
}
}
int main() {
    top=31;
    for (int x=0;x<=top;++x) {
        for (int i=0;i<5;++i) if ((x>>i)&1) positions[i]|=bit(x);
        for (int y=0;y<=top;++y) if ((x&y)==y) sub[x]|=bit(y);
    }
    enumerate(top-1,bit(top));
    assert(sites==ordinary+triangle+later && checks==ordinary+triangle+extra_one+extra_two);
    std::cout << "families " << families << " all_bare " << bare << " tight_tests " << tight_tests
        << "\nmaximal_bases " << sites << " ordinary " << ordinary << " triangle " << triangle
        << " two_steps " << later << " selected_pair_generators " << pairs
        << "\nsecond_adds_one " << extra_one << " second_adds_two " << extra_two
        << " strictly_larger " << strict_move << " invalid_if_forced_local " << single_base_wrong
        << "\nverified " << checks << " remaining_marks " << tails[0] << ' ' << tails[1]
        << ' ' << tails[2] << '\n';
    assert(families==1373701 && later && strict_move && extra_one && extra_two && single_base_wrong);
}
