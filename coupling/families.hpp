#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <gmpxx.h>
using namespace std;
using Z = mpz_class;
using Order = array<int,4>;
using Cells = array<int,16>;
using Table = array<Cells,16>;

void require(bool ok, const char *what) {
    if (!ok) throw runtime_error(what);
}
Z power(const Z& a, int n) {
    Z z;
    mpz_pow_ui(z.get_mpz_t(), a.get_mpz_t(), n);
    return z;
}
Z f[513]; // f[t] = t^t, including f[0] = 1
vector<Order> orders;
struct Charge {
    // 2^(family size * entropy increment) is a rational number.
    Order read;
    array<Z,4> num, den;
};
struct Law {
    int mask, canon, n;
    Cells x{};
    Order q{}; // omission counts
    vector<Charge> good;
};
long long accepted = 0, sortedOrders = 0;
int renameRow(int x, Order p) {
    int y = 0;
    for (int i=0; i<4; i++) if (x&(1<<i)) y |= 1<<p[i];
    return y;
}
void assignOrders(Law& a) {
    Z D[16]; // product of f[cell size] under each projection
    Cells hist[16]{};
    for (int r=0; r<16; r++) {
        for (int t=0; t<a.n; t++) hist[r][a.x[t]&r]++;
        D[r]=1;
        for (int c : hist[r]) D[r]*=f[c];
    }
    for (int i=0; i<4; i++) a.q[i]=hist[1<<i][0];
    for (Order p : orders) {
        if (a.q[p[0]]>a.q[p[1]] || a.q[p[1]]>a.q[p[2]] || a.q[p[2]]>a.q[p[3]]) continue;
        sortedOrders++;
        int r=0;
        Charge w;
        w.read=p;
        for (int i : p) {
            w.num[i]=D[r]; r |= 1<<i; w.den[i]=D[r];
        }
        bool ok=true;
        for (int s=0; s<16 && ok; s++) {
            Z u=1, v=1;
            for (int j=0; j<4; j++) if (s&(1<<j)) {
                u*=w.num[j]; v*=w.den[j];
            }
            for (int j=0; j<4; j++) if (!(s&(1<<j))) {
                int b=1<<j;
                // N/M = 2^(n J) for a single fair bit j, zero on s, one elsewhere.
                Z N=f[a.n], M=1;
                for (int h=0; h<16; h++) if (hist[s][h]) {
                    int t=hist[s|b][h], z=hist[s|b][h|b];
                    if (t<=z) M*=f[t]*f[z];
                    else { N<<=t+z; M*=f[t+z]; }
                }
                Z lhs=u*M, rhs=v*N;
                lhs<<=a.q[j];
                if (lhs*lhs*w.num[j] > rhs*rhs*w.den[j]) { ok=false; break; }
            }
        }
        if (ok) { a.good.push_back(w); accepted++; }
    }
    require(!a.good.empty(),"no order");
}
