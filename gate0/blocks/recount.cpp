#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <utility>
#include <vector>

using U = unsigned long long;
using W = unsigned __int128;
using Axis = std::pair<int,int>;
constexpr int M = 1663200;

void need(bool good, const char* message) {
    if (!good) {
        std::cerr << "VIOLATION: " << message << '\n';
        std::exit(10);
    }
}

bool prime(int n) {
    for (int i=2; i<=n/i; ++i) if (n%i==0) return false;
    return n>1;
}

bool passes(U q) {
    U n = 2*q+1;
    W r = 1, b = 2;
    for (U e=n-1; e; e/=2) {
        if (e%2) r = r*b%n;
        b = b*b%n;
    }
    return r==1;
}

// Mark ordinary residue classes on the whole period, without gcd histograms.
int bound(int d, const std::vector<int>& base) {
    std::vector<unsigned char> available(M,1);
    for (int q : base) if (std::gcd(q,d)==1)
        for (int i=0; i<M; i+=q) available[i]=0;
    int total=0;
    for (int i=0; i<M; i+=d) total+=available[i];
    return total;
}

int block(const std::vector<Axis>& axes, const std::vector<Axis>& caps) {
    // All column fractions and the tail have common denominator prod(s*p^2*(p-1)).
    W den=1, inf=1;
    int cases=1;
    for (auto [p,h] : axes) {
        U factor=(p-h)*p*p*(p-1);
        den*=factor;
        inf*=factor+p*p*p;
        cases*=4;
    }
    W enumerated=0, extra=0;
    std::vector<std::pair<int,W>> simple;
    for (int mask=0; mask<cases; ++mask) {
        int rem=mask, drop=0, support=0, degree=0;
        W weight=den;
        U k=1;
        for (auto [p,h] : axes) {
            int e=rem%4;
            rem/=4;
            if (e==0) continue;
            degree+=e;
            ++support;
            drop=h;
            weight/=p-h;
            k*=p;
            for (int t=1; t<e; ++t) {
                k*=p;
                weight/=p;
            }
        }
        enumerated+=weight;
        if (!mask) continue;
        // caps are sorted descending by capacity, including ties.
        for (auto [n,d] : caps) if (W(k)*d >= (W(1)<<63) || passes(k*d)) {
            if (degree==1 && drop>0) {
                --drop;
                continue;
            }
            if (degree==support) simple.emplace_back(n,weight);
            else extra+=weight*n;
        }
    }
    need(inf>=enumerated,"geometric remainder");
    for (auto item : caps) extra+=(inf-enumerated)*item.first;
    int current=M;
    for (int j=0; j<10; ++j) {
        W charge=extra;
        for (auto [n,w] : simple) charge+=w*std::min(n,current);
        current=static_cast<int>(std::min<W>(current,charge/den));
    }
    return current;
}

int main(int argc, char **argv) {
    std::set<int> used={2,3,6,9,18,36,48,54,90,96,120,135,216,270,288,1080};
    std::vector<int> ds, base;
    int left=M;
    for (int d=1; d<=M; ++d) if (M%d==0) {
        ds.push_back(d);
        if (d>=2 && !used.count(d) && prime(2*d+1)) {
            left-=bound(d,base);
            base.push_back(d);
        }
    }
    std::vector<Axis> caps;
    for (int d : ds) caps.emplace_back(bound(d,base),d);
    std::sort(caps.rbegin(),caps.rend());
    std::vector<int> primes, costs;
    for (int p=13; p<=101; ++p) if (prime(p)) primes.push_back(p);
    const int h[]={5,6,6,14,13,17,23,25,30,34,33,43,47,50,56,62,62,71,73,71,80};
    need(primes.size()==sizeof(h)/sizeof(*h),"prime enumeration");
    int total=0;
    for (int mode : {0,2,3}) {
        int subtotal=0;
        for (size_t i=0; i<primes.size();) {
            int size=mode ? mode : (i==0 ? 3 : 2);
            std::vector<Axis> axes;
            while (size-- && i<primes.size()) {
                axes.emplace_back(primes.at(i),h[i]);
                ++i;
            }
            costs.push_back(block(axes,caps));
            subtotal+=costs.back();
        }
        total=std::max(total,subtotal);
    }
    for (int p=102; p<=int(ds.size())+33; ++p) if (prime(p)) {
        int n=0;
        for (int d : ds) n+=passes(p*d);
        int target = p<107 ? 21 : (p<109 ? 27 : 32);
        need((p-n)*(p-1)>=int(ds.size())+p*target,"isolated prime");
    }
    int sieve=0;
    for (int k=1; k<105; ++k) if (k%3 && k%5 && k%7) {
        int survivors=0;
        for (int d : ds) {
            U x=2ULL*k*d+1;
            if (x%3 && x%5 && x%7) ++survivors;
        }
        sieve=std::max(sieve,survivors);
    }
    need(81*sieve<21*27*32,"external triples");
    if (argc>1 && std::string(argv[1])=="--self-test") {
        need(left>total+(argc>2 ? left-total : 0),"deficit too small");
        std::cout << "CONTROL_OK\n";
        return 0;
    }
    need(left>total,"no obstruction");
    std::cout << "replay " << M << " " << ds.size() << " " << sieve << " " << base.size() << " " << left;
    for (int cost : costs) std::cout << " " << cost;
    std::cout << " " << total << " " << left-total << '\n';
}
