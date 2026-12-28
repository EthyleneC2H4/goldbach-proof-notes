// Independent verification of the sharp bound on [1, 1000000].
// No real arithmetic. Store an enclosing pair of truncated integer products.
// Compile with clang++ -std=c++20 -O3 verify_products.cpp -o check_product.
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using u64 = std::uint64_t;
using i128 = __int128;
constexpr int cap = 1000000;
constexpr i128 unit = 1000000;
struct Product {
    u64 a = 1, b = 1;
    int offset = 0;
    // Bounds on the exact product: a * 2^offset <= P <= b * 2^offset.
    void add(int p) {
        i128 low = i128(a)*p, high = i128(b)*p;
        if (high >= (i128(1)<<61)) {
            low >>= 20;
            high = (high + ((1<<20)-1)) >> 20;
            offset += 20;
        }
        if (low < 1 || low > high || high >= (i128(1)<<62)) std::abort();
        a = u64(low); b = u64(high);
    }
    // 693147/1e6 < log 2 < 693148/1e6.
    // For u in [1,2), 1-1/u <= log u <= u-1. This also handles P = 1.
    i128 lower() const {
        int k=std::bit_width(a)-1;
        u64 base = u64(1)<<k;
        return (offset+k)*i128(693147)+unit*(a-base)/a;
    }
    i128 upper() const {
        int k=std::bit_width(b)-1;
        u64 base = u64(1)<<k;
        return (offset+k)*i128(693148)+(unit*(b-base)+base-1)/base;
    }
};
int main() {
    std::vector<int> factor(cap+1), pp(cap+1);
    for (int i=2; i<=cap; ++i) if(factor[i]==0)
        for(int j=i; j<=cap; j+=i) if(factor[j]==0) factor[j]=i;
    int count = 0;
    for (int i=2; i<=cap; ++i) {
        int p=factor[i], t=i/p;
        if(t==1 || pp[t]==p) { pp[i]=p; ++count; }
    }
    int eq=0, residues=0, checks=0, jumps=0;
    for(int q=3; q<=105; ++q){
        int phi=0;
        for(int r=1; r<q; ++r) phi += std::gcd(q,r)==1;
        for(int r=1; r<q; ++r) if(std::gcd(q,r)==1){
            ++residues;
            Product b;
            auto verify = [&](int n, bool preceding){
                // At a left limit check n/phi - psi, at a right value check psi - n/phi.
                i128 diff = preceding ? unit*n-phi*b.lower() : phi*b.upper()-unit*n;
                ++checks;
                if(diff<=0) return;
                if(diff >= (i128(1)<<60)) std::abort();
                i128 left = 4*diff*diff, right = 7*unit*unit*n*phi*phi;
                if(left>=right) {
                    std::printf("%s q=%d a=%d n=%d phi=%d before=%d\n",
                        left==right ? "equal" : "unresolved",q,r,n,phi,int(preceding));
                    if(left>right)return std::abort();
                    ++eq;
                }
            };
            verify(1,false); verify(1,true);
            for (int n=r; n<=cap; n+=q) if(pp[n]){
                verify(n,true); b.add(pp[n]); verify(n,false); ++jumps;
            }
            verify(cap,true); verify(cap,false);
        }
    }
    std::printf("prime powers %d; residues %d; jumps %d; checks %d; equalities %d\n",
        count,residues,jumps,checks,eq);
    if(eq!=1 || jumps!=8107713 || residues!=3372 || count!=78734) return 1;
    std::puts("PASS");
}
