// Uniform lower bound on J_2(x). The low parameters are checked at
// every integer using affine interpolation in log(x). Above the switch
// we use outward enclosures on short multiplicative intervals.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using u64=uint64_t;using u32=uint32_t;using U=__uint128_t;using I=__int128_t;
using Clock=chrono::steady_clock;
static void ensure(bool b,const char*s){if(!b)throw runtime_error(s);}
constexpr int frac=29;constexpr u64 S=1ULL<<frac,last=10000000000ULL;
#include "../log.inc"
constexpr u64 M=1ULL<<52,block=1ULL<<19;
struct Coeff {u64 phi=0,rem=0;int mu=0;};
static vector<u64>phi(block),rem(block);
static vector<int8_t>mu(block);
static vector<u32> primes;
static u64 start=0,endx=0,limit=0;
static u64 positive=0,negative=0,pluscount=0,minuscount=0;
static I weighted=0;
static u64 minimum=UINT64_MAX,site=0,stopAt=0,tests=0;
static void fillBlock(u64 a){
 ensure(a%2,"odd base");
 start=a;endx=min(a+2*(block-1),limit);
 size_t n=1+(endx-a)/2;
 for(size_t i=0;i<n;i++){phi[i]=rem[i]=a+2*i;mu[i]=1;}
 for(u64 p:primes){
  if(p*p>endx)break;
  u64 x=((a+p-1)/p)*p;if(!(x&1))x+=p;
  for(size_t j=(x-a)/2;j<n;j+=p)if(mu[j]){
   rem[j]/=p;phi[j]-=phi[j]/p;mu[j]=-mu[j];
   if(rem[j]%p==0)mu[j]=0;
  }
 }
 for(size_t i=0;i<n;i++)if(mu[i]&&rem[i]>1){
  phi[i]-=phi[i]/rem[i];mu[i]=-mu[i];
 }
}
// Log(d) is bracketed by lo/S and hi/S. Positive terms are
// underestimated in magnitude, negative terms overestimated.
static void add(u64 d,u64 lo,u64 hi){
 if(d>endx)fillBlock(d);
 size_t i=(d-start)/2;
 ensure(i<block&&d==start+2*i,"index");
 if(!mu[i])return;
 ensure(phi[i]>0&&phi[i]<=d,"totient");
 if(mu[i]>0){
  u64 w=M/phi[i];ensure(positive<=UINT64_MAX-w,"positive sum");
  positive+=w;weighted+=I(w)*hi;++pluscount;
 }else{
  u64 w=(M+phi[i]-1)/phi[i];ensure(negative<=UINT64_MAX-w,"negative sum");
  negative+=w;weighted-=I(w)*lo;++minuscount;
 }
}
static void checkRange(u64 a,u64 b,Bound l,Bound h){
 I lower=I(positive)*l.l-I(negative)*h.h-weighted;
 if(lower*1000<I(M)*S*1318){cerr<<"unresolved "<<a<<" "<<b<<endl;throw runtime_error("low main term");}
 u64 u=lower*1000000000/(I(M)*S);
 if(u<minimum)minimum=u,site=a,stopAt=b;
 ++tests;
}
int main(int argc,char**argv){
 try{
  limit=argc>1?stoull(argv[1]):last;
  ensure(limit>=65536&&limit<=last,"range");
  auto t0=Clock::now();
  vector<bool>p(100001,true);
  for(int j=2;j<=100000;++j)if(p[j]){
   if(j>2)primes.push_back(j);
   if(j<=100000/j)for(int i=j*j;i<=100000;i+=j)p[i]=false;
  }
  ensure(primes.size()==9591,"base primes");
  for(u64 i=1;i<=65536;i++){
   auto z=logEnclosure(i);if(i%2)add(i,z.l,z.h);
   if(i>=5)checkRange(i,i,z,z);
  }
  // The first new odd d has d>a. Its omitted positive term is bounded
  // below by a nonpositive expression and its negative term by the worst
  // right endpoint. Thus all real x in [a,b] are covered.
  auto stamp=t0;
  for(u64 a=65536;a<limit;){
   u64 b=min(limit,a+a/65536);
   auto l=logEnclosure(a),h=logEnclosure(b);
   for(u64 i=a+1+(a%2);i<=b;i+=2)add(i,l.l,h.h);
   checkRange(a,b,l,h);a=b;
   if(a==limit||(tests&2047)==0){
    auto now=Clock::now();
    if(a==limit||chrono::duration<double>(now-stamp).count()>30){
     stamp=now;
     cout<<"end "<<a<<" cells "<<tests<<" plus "<<pluscount<<" minus "<<minuscount
         <<" min_billionths "<<minimum<<" at "<<site<<" "<<stopAt
         <<" time "<<chrono::duration<double>(now-t0).count()<<endl;
    }
   }
  }
  cout<<"PASS continuous 5 to "<<limit<<endl;
 }catch(exception&e){cerr<<e.what()<<endl;return 1;}
}
