// Exact BMOR cross-check.  C++20, a 128-bit integer type and primesieve 12.9.
// All proof-critical comparisons use integers; a sqrt seed is corrected in both directions.
// The first million is checked separately in check_ap.py and verify_products.cpp.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
#include <primesieve.hpp>

using namespace std;
using I=__int128_t;
using U=__uint128_t;
using n64=uint64_t;
using n32=uint32_t;
using Moment=chrono::steady_clock;
static constexpr int bits=56;
static constexpr I unit=I(1)<<bits;
static constexpr n64 bottom=1000000, limit=10000000000000ULL;
constexpr int slots=106*106;
constexpr int shift=43;
constexpr n64 mark=n64(1)<<shift;
constexpr n64 magic=0x424d4f5200261228ULL;

static void require(bool b,const char* s){
    if(!b)throw runtime_error(s);
}
struct Range{
    I lo=0,hi=0;
    void add(Range a){lo+=a.lo;hi+=a.hi;}
};
static n64 root(n64 n){
    n64 d=n64(sqrt(double(n)));
    while(U(d)*d>n)--d;
    while(U(d+1)*(d+1)<=n)++d;
    return d;
}
static Range logratio(n64 a,n64 b){
    // log((1+t)/(1-t)) with t=a/b in [0,1/3].
    require(b && 3*a<=b,"invalid log argument");
    if(!a)return {};
    U l=U(a)*unit/b, h=(U(a)*unit+b-1)/b;
    U l2=(l*l)>>bits,h2=(h*h+unit-1)>>bits;
    U s=0,t=0;
    for(int j=1;j<=35;j+=2){
        s+=2*l/j;t+=(2*h+j-1)/j;
        l=l*l2>>bits;h=(h*h2+unit-1)>>bits;
    }
    // Tail <= (9/4)/(37*3^37). One unit covers it.
    static_assert(9*unit < I(4)*37*450283905890997363ULL);
    return {I(s),I(t+1)};
}
static Range logarithm(n64 a){
    require(a>0&&a<=limit,"log outside domain");
    static const Range log2B=logratio(1,3);
    const int k=int(bit_width(a))-1;
    const n64 b=n64(1)<<k;
    Range r=logratio(a-b,a+b);
    return {r.lo+k*log2B.lo,r.hi+k*log2B.hi};
}
struct Power{n64 n;int p;Range logp;};
struct Peak{
    n64 millionths=0,lo=0,hi=0;
    int q=0,r=0,side=0;
};
struct Status{
    n64 version=magic,x=bottom,pi=0,powers=0,blocks=0,splits=0,checks=0;
    array<Range,slots> prefix{};
    n64 refinements[106]{};
    Peak worst[106]{};
};
static string fmt(I x){
    if(x<0)return "-"+fmt(-x);
    string s;
    do{s.push_back('0'+int(x%10));x/=10;}while(x);
    reverse(s.begin(),s.end());return s;
}
struct Level{
    int q,phi=0,length=0;
    vector<int> units;
    int bucket=0;
};
static int cell(int q,int a){return q*106+a;}

// Every q is assigned to a multiple. Use the smallest such length.
constexpr int lengths[]={276,792,1020,1140,1470,2496,3034,3127,3600,4042,4087,4536,5005,5183,5394,6557,8633,10403};
constexpr int space=[](){int s=0;for(int x:lengths)s+=x;return s;}();
constexpr int start(int L){
    int s=0;
    for(int x:lengths){
        if(x==L)return s;
        s+=x;
    }
    return -1;
}
struct alignas(64) Grid{
    alignas(64) array<n64,space> data;
    template<int L> inline void push(n64 p,n64 z){data[start(L)+p%L]+=z;}
    template<size_t... J> inline void add(n64 p,n64 z,index_sequence<J...>){
        (push<lengths[J]>(p,z),...);
    }
    void gather(n64 a,n64 b,const n64* first,const n64* last){
        require(b-a<=3162277,"oversized block");
        data.fill(0);
        for(auto it=first;it!=last;++it)add(*it,mark+(*it-a),make_index_sequence<size(lengths)>{});
    }
    void project(const Level& h,n64* __restrict z) const{
        const n64* __restrict s=data.data()+h.bucket;
        int q=h.q;
        fill_n(z,q,0);
        for(int t=0;t<h.length;t+=q)
            for(int r=0;r<q;r++)z[r]+=s[t+r];
    }
};
static Status status0;
static Grid grid;
static array<Range,slots> nextCells;
static array<Range,slots> additions;
static vector<Level> levels;
static vector<Power> powers;
static vector<n64> primes;
static string folder;
static void initialize(){
    int total=0;
    for(int q=3;q<=105;q++){
        Level h{};h.q=q;
        for(int L:lengths)if(L%q==0){h.length=L;h.bucket=start(L);break;}
        require(h.length>0 && h.length%q==0,"uncovered modulus");
        for(int a=0;a<q;a++)if(gcd(q,a)==1)h.units.push_back(a);
        h.phi=int(h.units.size());total+=h.phi;levels.push_back(std::move(h));
    }
    require(total==3372,"wrong count of reduced residues");
    int cap=int(root(limit));vector<char> sieve(cap+1,1);
    for(int i=2;i<=cap/i;i++)if(sieve[i])for(int j=i*i;j<=cap;j+=i)sieve[j]=0;
    for(int p=2;p<=cap;p++)if(sieve[p]){
        Range v=logarithm(p);
        for(n64 n=p;;){
            if(n<=bottom){
                if(n==n64(p))++status0.pi;else ++status0.powers;
                for(int q=3;q<=105;q++)if(gcd(p,q)==1)status0.prefix[cell(q,n%q)].add(v);
            }else if(n>n64(p))powers.push_back({n,p,v});
            if(n>limit/p)break;
            n*=p;
        }
    }
    sort(powers.begin(),powers.end(),[](auto& x,auto& y){return x.n<y.n;});
    for(size_t i=1;i<powers.size();i++)require(powers[i-1].n<powers[i].n,"repeated prime power");
    require(status0.pi==78498 && status0.powers==236,"initial sieve count");
}

// For u in (a,b], log a + (u-a)/b <= log u <= log a + (u-a)/a.
// If a segment cannot be certified, bisect it and recompute both halves.
// If the rectangular enclosure exceeds a stringent target, inspect
// the two one-sided values at every jump for that modulus. Keep the
// common lower denominator from the left end of the block.
static I sharp_peak(int q,int phi,n64 a,n64 b,const n64* first,const n64* last,
                    size_t index,size_t end,Range L,I rlo,I rhi,int& who,int& side){
    array<Range,106> v{};
    I peak=-1;
    auto see=[&](int r,I z,int sign){if(z>peak)peak=z,who=r,side=sign;};
    for(int r=1;r<q;r++)if(gcd(q,r)==1){
        v[r]=status0.prefix[cell(q,r)];
        see(r,phi*v[r].hi-a*unit,1);
    }
    auto update=[&](n64 n,Range value){
        int r=int(n%q);
        if(gcd(r,q)==1){
            see(r,n*unit-phi*v[r].lo,-1);
            v[r].add(value);
            see(r,phi*v[r].hi-n*unit,1);
        }
    };
    for(auto it=first;it!=last;++it){
        while(index<end&&powers[index].n<*it){update(powers[index].n,powers[index].logp);++index;}
        n64 offset=*it-a;
        update(*it,{L.lo+offset*rlo,L.hi+offset*rhi});
    }
    while(index<end){update(powers[index].n,powers[index].logp);++index;}
    for(int r=1;r<q;r++)if(gcd(r,q)==1){
        auto w=nextCells[cell(q,r)];
        require(w.lo==v[r].lo&&w.hi==v[r].hi,"refinement sum mismatch");
        see(r,b*unit-phi*v[r].lo,-1);
    }
    return peak;
}

static void block(n64 b,const n64* first,const n64* last,size_t p0,size_t p1){
    const n64 a=status0.x;
    require(a<b&&b-a<=root(a),"block too wide");
    // Every bucket and every projection can contain at most ceil(W/3)
    // events. The sum of all offsets is at most W(W+1)/2 < 2^43.
    require((b-a+2)/3 < (n64(1)<<(64-shift)) &&
            (b-a)*(b-a+1)/2 < mark,"packed sums overflow");
    grid.gather(a,b,first,last);
    if(p1>p0){
        for(size_t u=p0;u<p1;u++){
            auto& e=powers[u];require(e.n>a&&e.n<=b,"power index mismatch");
            for(int q=3;q<=105;q++)if(gcd(e.p,q)==1)additions[cell(q,e.n%q)].add(e.logp);
        }
    }
    const Range L=logarithm(a);
    const I rlo=unit/b,rhi=(unit+a-1)/a;
    const n64 sqrt1000=root(1000000ULL*a); // floor(1000 sqrt(a))
    alignas(64) n64 totals[112];
    Peak updates[106]{};
    bool fail=false;
    for(auto const& h:levels){
        const int q=h.q,phi=h.phi;
        grid.project(h,totals);
        I peak=-1;int who=-1,which=0;
        n64 num=0,delta=0;
        for(int r:h.units){
            int index=cell(q,r);
            n64 count=totals[r]>>shift,dist=totals[r]&(mark-1);
            num+=count;delta+=dist;
            I l=status0.prefix[index].lo;
            I u=status0.prefix[index].hi;
            Range v{l+L.lo*count+dist*rlo,u+L.hi*count+dist*rhi};
            if(p0!=p1)v.add(additions[index]);
            nextCells[index]=v;
            // If x in [a,b], psi(a)<=psi(x)<=psi(b).
            I upper=phi*v.hi-a*unit;
            I lower=b*unit-phi*l;
            if(upper>peak)peak=upper,who=r,which=1;
            if(lower>peak)peak=lower,who=r,which=-1;
        }
        require(num==n64(last-first)&&delta<=num*(b-a),"prime tally mismatch");
        I denom=I(sqrt1000)*phi*unit;
        // |D| <= 2*(limit+105)*32*unit < 2^106. Reject a corrupt
        // prefix before multiplying large scaled quantities.
        require(peak>=0 && peak<(I(1)<<106),"peak arithmetic range");
        if(peak*200000>I(349)*denom ||
           peak*1000000000>I(1322875)*denom){
            peak=sharp_peak(q,phi,a,b,first,last,p0,p1,L,rlo,rhi,who,which);
            ++status0.refinements[q];
        }
        if(peak*200000>I(349)*denom){
            if(b==a+1) {
                cerr<<"unresolved q="<<q<<" r="<<who<<" dir="<<which<<" interval=["<<a<<","<<b<<"] D="<<fmt(peak)<<endl;
                throw runtime_error("unresolved singleton block");
            }
            fail=true;break;
        }
        if(peak*1000000000>denom*status0.worst[q].millionths)
            updates[q]={n64((peak*1000000000+denom-1)/denom),a,b,q,who,which};
    }
    if(p0!=p1){
        for(size_t u=p0;u<p1;u++)for(int q=3;q<=105;q++)additions[cell(q,powers[u].n%q)]={};
    }
    if(fail){
        ++status0.splits;
        n64 mid=a+(b-a)/2;
        auto cut=upper_bound(first,last,mid);
        size_t pm=p0;while(pm<p1&&powers[pm].n<=mid)++pm;
        block(mid,first,cut,p0,pm);block(b,cut,last,pm,p1);return;
    }
    for(auto const& h:levels){
        int q=h.q;
        for(int r:h.units)status0.prefix[cell(q,r)]=nextCells[cell(q,r)];
        if(updates[q].millionths)status0.worst[q]=updates[q];
    }
    status0.pi+=last-first;status0.powers+=p1-p0;status0.x=b;status0.blocks++;
    status0.checks+=2*3372;
}

static void review_counts(){
    // Independent count checkpoints for the prime stream.
    const n64 ps[]={78498ULL,664579ULL,5761455ULL,50847534ULL,455052511ULL,4118054813ULL,37607912018ULL,346065536839ULL};
    n64 x=bottom;for(n64 expected:ps){
        if(status0.x==x)require(status0.pi==expected,"prime-count checkpoint mismatch");
        x*=10;
    }
}
static void save(string label){
    review_counts();
    string base=folder+"/"+label;
    ofstream out(base+".tmp",ios::binary);
    out.write((char*)&status0,sizeof status0);
    out.close();require(out.good(),"checkpoint write");
    filesystem::rename(base+".tmp",base+".dat");
    ofstream t(base+".txt");
    t<<"verified_through "<<status0.x<<"\nprimes "<<status0.pi<<"\nhigher_powers "<<status0.powers
      <<"\nblocks "<<status0.blocks<<"\nbisections "<<status0.splits<<"\nchecks "<<status0.checks<<"\n";
    for(auto& h:levels){
        auto w=status0.worst[h.q];
        t<<"q "<<h.q<<" upper_millionths "<<w.millionths<<" interval "<<w.lo<<" "<<w.hi
         <<" residue "<<w.r<<" side "<<w.side<<" refinements "<<status0.refinements[h.q]<<"\n";
    }
    t.close();require(t.good(),"checkpoint report write");
}
int main(int argc,char** argv){
    try{
        if(argc<3)throw runtime_error("usage: full LAST OUTPUT_DIRECTORY [resume.dat]");
        n64 end=stoull(argv[1]);folder=argv[2];
        require(bottom<end&&end<=limit,"limit");filesystem::create_directories(folder);
        auto t0=Moment::now();
        initialize();
        if(argc>3){
            ifstream in(argv[3],ios::binary);Status temp{};
            in.read((char*)&temp,sizeof temp);
            require(in.good()&&temp.version==magic&&temp.x<end&&temp.x>=bottom,"invalid checkpoint");
            status0=temp;
        }
        review_counts();
        primes.reserve(400000);
        n64 x=status0.x,stop=bottom*10;
        while(stop<=x)stop*=10;
        primesieve::iterator it(x+1,end);
        n64 p=it.next_prime();
        size_t k=0;
        while(k<powers.size()&&powers[k].n<=x)k++;
        cout<<"start "<<x<<" goal "<<end<<" primes "<<status0.pi<<endl;
        n64 iter=0;
        auto stamp=t0;
        while(x<end){
            n64 y=min(min(x+root(x),end),stop);
            primes.clear();
            while(p<=y){primes.push_back(p);p=it.next_prime();}
            size_t u=k;
            while(k<powers.size()&&powers[k].n<=y)k++;
            block(y,primes.data(),primes.data()+primes.size(),u,k);
            x=y;++iter;
            bool milestone=(x==stop||x==end);
            if(x==stop)stop*=10;
            if(milestone||(iter&2047)==0){
                auto now=Moment::now();
                if(milestone||chrono::duration<double>(now-stamp).count()>90){
                    stamp=now;
                    save("resume");
                    if(milestone)save("through-"+to_string(x));
                    cout<<"end "<<x<<" prime "<<status0.pi<<" pp "<<status0.powers<<" blocks "<<status0.blocks
                        <<" halves "<<status0.splits<<" time "<<chrono::duration<double>(now-t0).count()<<endl;
                }
            }
        }
        cout<<"PASS "<<status0.x<<endl;
    }catch(exception& e){cerr<<"failure: "<<e.what()<<endl;return 1;}
}
