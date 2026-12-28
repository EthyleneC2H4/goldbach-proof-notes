// Short-divisor ramp, finite dyadic windows. Arithmetic is integer and
// threshold comparisons are strict except where only >= is requested.
// Uses the monotonicity of the principal sum proved in RampUniform.lean.
#include <primesieve.hpp>
#include <arm_neon.h>
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using u8=uint8_t;using u16=uint16_t;using u32=uint32_t;using u64=uint64_t;
using I=__int128_t;using U=__uint128_t;
using V=uint8x16_t;using Clock=chrono::steady_clock;
#include "../medium/fastfold.inc"
static void ensure(bool b,const char* s){if(!b)throw runtime_error(s);}
constexpr int frac=22;constexpr u64 S=1ULL<<frac;
constexpr u64 last=1000000000000ULL;
#include "log.inc"
using i64=int64_t;
constexpr unsigned tiles=1024;
// mu and phi for the odd squarefree moduli. Cases with mu=0 never enter.
struct Mod {
 int d,m,phi,stride;
 Bound ld;
 vector<int> units;
 vector<u64> low,high;
 explicit Mod(int n) :d(n),m(1),phi(n),stride(n),ld(logEnclosure(n)){
  int r=d;
  for(int p=2;p<=r/p;p++)if(r%p==0){
   r/=p;phi-=phi/p;m=-m;
   if(r%p==0){m=0;return;}
  }
  if(r>1)m=-m,phi-=phi/r;
  for(int j=0;j<d;++j)if(gcd(j,d)==1)units.push_back(j);
  ensure((int)units.size()==phi,"wrong phi");
  if(d<64)stride=d*((63+d)/d);
  ensure(stride%d==0&&64<=stride&&stride<=10000,"fold width");
  low.resize(d);high.resize(d);
 }
};
struct Source {
 primesieve::iterator it;
 u64 p;
 vector<u8> marks,bits;
 int len=0,primes=0;
 u64 origin=0;
 Source(u64 a,u64 b) :it(a+1,b),p(it.next_prime()){}
 void generate(u64 a,u64 b){
  ensure(a%2==0&&b%2==0&&b>a&&b-a<=(1<<23),"bad source");
  ensure(p>a,"out of order");
  origin=a+1;
  int n=(b-a)/2;len=(n+1)/2;
  marks.assign(2*len+32,0);
  primes=0;
  while(p<=b){
   ++primes;marks[(p-origin)/2]=1;p=it.next_prime();
  }
  bits.assign(len+32,0);
  for(int i=0;i<len;i++)bits[i]=marks[i]+16*marks[i+len];
 }
 void histogram(Mod const&t,u32*res)const{
  alignas(64)u32 folded[10000];
  memset(folded,0,t.stride*sizeof(u32));memset(res,0,t.d*sizeof(u32));
  ensure(len<=65535*t.stride,"count lane overflow");
  nibble<15>(folded,bits.data(),t.stride,len,0);
  int j=origin%t.d;u64 num=0;
  for(int i=0;i<t.stride;i++){
   res[j]+=folded[i];num+=folded[i];
   j+=2;if(j>=t.d)j-=t.d;if(j>=t.d)j-=t.d;
  }
  ensure(num==u64(primes),"count mismatch");
 }
};
struct Logs{
 Bound A,B,C,D;
 Logs(u64 a,u64 b):A(logEnclosure(a)),B(logEnclosure(b)),C(logEnclosure(2*a)),D(logEnclosure(2*b)){}
};
struct Result{
 i64 worst=INT64_MAX;
 u64 at=0,failed=0,miss=0;
 void add(u64 a,u64 b,I margin){
  // margin = a*(Mlo-3*S)*S - sum Wi*Di. Scaled in S^2.
  i64 u=margin*1000000/(I(a)*S*S);
  if(u<worst)worst=u,at=a;
  if(margin<0){
   if(failed<4)cout<<"uncertified segment "<<a<<" "<<b<<" margin "<<u<<endl;
   ++failed;miss+=3*(b-a)/2;
  }
 }
};
static i64 pos(u64 u,u64 v){return u>v?i64(u-v):0;}
static void octave(int j,Clock::time_point ts){
 ensure(j>=11&&j<=32,"octave bounds");
 u64 x=u64(1)<<j,delta=x/tiles;
 vector<Mod>mods;for(int d=1;u64(d)*d*d<=6*x;d+=2){
  Mod g(d);if(g.m)mods.push_back(std::move(g));
 }
 Source bottom(x,2*x),top(x,4*x);
 u32 c[10000],r[10000];
 // Start at (x,2*x] on exactly the same set of tiles used when removing primes.
 for(u64 a=x;a<2*x;a+=delta){
  u64 b=a+delta;
  top.generate(a,b);Logs logs(a,b);
  for(auto&h:mods){
   top.histogram(h,c);
   for(auto i:h.units)h.low[i]+=c[i]*logs.A.l,h.high[i]+=c[i]*logs.B.h;
  }
 }
 Result best;
 for(u64 a=x;a<2*x;a+=delta){
  u64 b=a+delta;
  Logs logs(a,b);Bound l=logEnclosure(3*a),u=logEnclosure(3*b);
  bottom.generate(a,b);top.generate(2*a,2*b);
  I M=0,E=0;
  // X is in (3a,3b], hence a <= (X+1)/3 <= b+1.
  // Inner cell (b,2a] and outer cell (a,2b] bracket every central sum.
  for(auto&h:mods){
   bottom.histogram(h,r);top.histogram(h,c);
   u64 lo=UINT64_MAX,hi=0;int m=h.phi;
   for(auto k:h.units){
    ensure(h.low[k]>=r[k]*logs.A.l&&h.high[k]>=r[k]*logs.B.h,"removal");
    u64 L=h.low[k]-r[k]*logs.A.l,H=h.high[k]+c[k]*logs.D.h;
    lo=min(lo,L);hi=max(hi,H);
    h.low[k]=L+c[k]*logs.C.l;h.high[k]=H-r[k]*logs.B.h;
    ensure(h.low[k]<=h.high[k],"prefix mismatch");
   }
   // W=3 log(z/d), z=X^(1/3). Always include the possible d with
   // d^3 between the two cutoffs, with a zero positive part if absent.
   u64 Wlow=pos(l.l,3*h.ld.h),Whigh=pos(u.h,3*h.ld.l);
   if(h.m==1){
    M+=Wlow/m;
    E+=I(Whigh)*pos((S*(b+1)+m-1)/m,lo);
   }else{
    M-=I((Whigh+m-1)/m);
    E+=I(Whigh)*pos(hi,S*a/m);
   }
  }
  best.add(a,b,I(a)*(M-3*S)*S-E);
 }
 cout<<"octave "<<j<<" first_exclusive "<<3*x<<" last "<<6*x<<" moduli "<<mods.size()
     <<" min_margin_ppm "<<best.worst<<" at "<<best.at
     <<" failed "<<best.failed<<" undecided "<<best.miss
     <<" time "<<chrono::duration<double>(Clock::now()-ts).count()<<endl;
}
int main(int argc,char**argv){
 try{
  ensure(argc==3,"usage grid lo hi");
  auto t0=Clock::now();
  for(int j=atoi(argv[1]);j<=atoi(argv[2]);j++)octave(j,t0);
 }catch(exception&e){cerr<<e.what()<<endl;return 1;}
}
