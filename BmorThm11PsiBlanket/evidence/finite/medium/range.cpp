// BMOR blanket estimate, finite middle range. x real, 8*10^9 <= x <= 17*10^11,
// all reduced classes for 106 <= q <= 10000. Designed for 64-bit ARM.
// Compile: clang++ -std=c++20 -march=native -O3 range.cpp -o range
// Usage: ./range <0,1,2> END DIRECTORY [RESUME]
// Each of the three shards is required. All comparisons are exact.
#include <arm_neon.h>
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using u8=uint8_t;using u16=uint16_t;using u32=uint32_t;using u64=uint64_t;using U=__uint128_t;
using V=uint8x16_t;using Clock=chrono::steady_clock;
#include "fastfold.inc"
namespace middle {
constexpr u64 first=8000000000ULL,last=1700000000000ULL;
constexpr u64 initial=1000000;
constexpr int maxq=10000,lowq=106;
constexpr int frac=20;
constexpr u64 S=1ULL<<frac;
constexpr u64 version=0x42524d3236313237ULL;
constexpr int wheel[8]={1,7,11,13,17,19,23,29};
constexpr u64 milestones[]={initial,10000000,100000000,1000000000,first,10000000000,100000000000,1000000000000,last};
constexpr int maxTile=3*(1<<20);
static void ensure(bool ok,const char* s){if(!ok)throw runtime_error(s);}
struct Bound {u64 l=0,h=0;};
struct Wide {U l=0,h=0;};
static constexpr U scale=U(1)<<60;
static Wide series(u64 a,u64 b){
 ensure(0<b&&a*3<=b,"bad ratio");
 if(!a)return {};
 U l=scale*a/b,h=(scale*a+b-1)/b;
 U L=(l*l)>>60,H=(h*h+scale-1)>>60,low=0,high=0;
 for(unsigned j=1;j<=39;j+=2){
  low+=l*2/j;high+=(h*2+j-1)/j;
  l=l*L>>60;h=(h*H+scale-1)>>60;
 }
 static_assert(9*scale < U(4)*41*3486784401ULL*3486784401ULL*3);
 return {low,high+1};
}
static Bound logEnclosure(u64 n){
 ensure(n<=last,"log input");
 if(n<2)return {};
 int k=bit_width(n)-1;u64 u=1ULL<<k;
 static const Wide l2=series(1,3);
 auto r=series(n-u,n+u);
 u64 lo=(r.l+k*l2.l)>>(60-frac);
 u64 hi=(r.h+k*l2.h+(1ULL<<(60-frac))-1)>>(60-frac);
 ensure(lo<=hi&&hi-lo<=2&&hi<=30*S,"log range");
 return {lo,hi};
}
struct Base {u32 p;array<u32,8> origin;};
struct Power {u64 n;Bound logp;bool prime;};
struct High {u64 at=0,end=0;int q=0,r=0,sgn=0;u32 bound=0;};
struct Header{
 u64 magic=version,x=0,pi=0,higher=0,blocks=0,active=0,checks=0;
 int shard=0,num=0;
 High worst{};
};
struct Mod{
 int q=0,phi=0,g=0,owner=0;
 vector<int> units;
 vector<u32> counts;
 vector<u64> lower,upper;
 High worst{};
};
struct Group{
 int d;vector<u32> sums;vector<int> targets;
 explicit Group(int x):d(x),sums(x,0){}
};
static Header state;
static vector<Mod> mods;
static vector<Group> groups;
static vector<Base> base;
static vector<Power> pp;
static vector<u8> primal(maxTile+32),pairs(maxTile/2+32);
static bool checked;
static string folder;

static int phi(int q){
 int v=q;
 for(int j=2;j<=q/j;++j)if(q%j==0){
  v-=v/j;while(q%j==0)q/=j;
 }
 if(q>1)v-=v/q;
 return v;
}
static void assign(int shard){
 ensure(shard>=0&&shard<3,"invalid shard");
 state.shard=shard;
 array<bool,maxq+1> has{};
 vector<int> select;
 for(int q=lowq;q<=maxq;q++)if((phi(q)<384)==(shard==0)){
   select.push_back(q);has[q/gcd(q,30)]=true;
 }
 vector<int> maximal;
 for(int d=1;d<=maxq;d++)if(has[d]){
   bool ok=true;
   for(int j=2*d;j<=maxq;j+=d)if(has[j])ok=false;
   if(ok)maximal.push_back(d);
 }
 array<int,maxq+1> lookup;lookup.fill(-1);
 for(size_t j=0;j<maximal.size();j++)if(shard==0||(j%2+1)==size_t(shard)){
  lookup[maximal[j]]=groups.size();groups.emplace_back(maximal[j]);
 }
 size_t cells=0,active=0;
 for(int q:select){
   int g=gcd(q,30),d=q/g;
   int cover=0;for(int m:maximal)if(m%d==0){cover=m;break;}
   ensure(cover&&cover<=maxq&&cover%d==0,"no group");
   int ix=lookup[cover];if(ix<0)continue;
   groups[ix].targets.push_back(mods.size());
   Mod h;h.q=q;h.phi=phi(q);h.g=g;h.owner=cover;
   for(int i=1;i<q;i++)if(gcd(q,i)==1)h.units.push_back(i);
   ensure(h.phi==(int)h.units.size()&&h.phi>=32,"bad totient");
   h.counts.resize(q);h.upper.resize(q);h.lower.resize(q);
   mods.push_back(std::move(h));cells+=q;active+=phi(q);
 }
 ensure(!groups.empty()&&!mods.empty(),"empty assignment");
 for(auto&g:groups)ensure(g.d>=30&&g.d<=maxq&&!g.targets.empty(),"group bounds");
 state.num=mods.size();
 cout<<"shard "<<shard<<" moduli "<<mods.size()<<" groups "<<groups.size()<<" slots "<<cells
     <<" active "<<active<<" minD "<<groups.front().d<<endl;
}
static void init(){
 constexpr int cap=1303841;
 static_assert(u64(cap)*cap>=last);
 vector<bool>sieve(cap+1,true);
 for(int p=2;p<=cap;p++)if(sieve[p]){
  if(p<=cap/p)for(int i=p*p;i<=cap;i+=p)sieve[i]=false;
  if(p>5){
   Base z{};z.p=p;
   int inv=1;while((inv*p)%30!=1)++inv;
   ensure(inv<30,"wheel inverse");
   for(int j=0;j<8;j++){
    int r=wheel[j];
    int h=((r*inv)%30)*p-r;
    if(h<0)h+=30*p;
    ensure(h%30==0&&h/30<p&&(30*(h/30)+r)%p==0,"wheel root");
    z.origin[j]=h/30;
   }
   base.push_back(z);
  }
  auto w=logEnclosure(p);
  for(u64 n=p;;){
   if(n!=u64(p)||p<=5)pp.push_back({n,w,n==u64(p)});
   if(n>last/p)break;
   n*=p;
  }
 }
 sort(pp.begin(),pp.end(),[](auto&a,auto&b){return a.n<b.n;});
 for(size_t i=1;i<pp.size();++i)ensure(pp[i-1].n<pp[i].n,"repeated powers");
}
// Each tile consists of j in [t,t+len) with candidate 30*j+wheel[id].
// A prime p>=7 marks j=origin mod p starting at 30*j+r >= p*p.
static u64 tile(int id,u64 t,int len){
 ensure(len>0&&len<=maxTile,"bad tile length");
 int r=wheel[id];u64 end=t+len,big=30*(end-1)+r;
 memset(primal.data(),1,len);primal[len]=0;
 if(t==0&&r==1)primal[0]=0;
 for(const auto&z:base){
   u64 p=z.p,p2=p*p;if(p2>big)break;
   u64 from=max(t,(p2+29-r)/30);
   u64 shift=z.origin[id]+p-(from%p);if(shift>=p)shift-=p;
   u64 begin=(from-t)+shift;
   for(u64 j=begin;j<u64(len);j+=p)primal[j]=0;
 }
 int m=(len+1)/2;
 u64 count=0;
 for(int i=0;i<m;i++){
  u8 x=primal[i],y=primal[i+m];count+=x+y;
  pairs[i]=x|(y<<4);
 }
 memset(pairs.data()+m,0,16);
 for(auto&g:groups){
  int d=g.d;ensure(m<=65535*d,"lane overflow");
  nibble<15>(g.sums.data(),pairs.data(),d,m,int(t%d));
 }
 return count;
}
static u64 ordinary(u64 a,u64 b){
 for(auto&h:mods)fill(h.counts.begin(),h.counts.end(),0);
 u64 total=0;
 for(int j=0;j<8;j++){
  int r=wheel[j];u64 t0=(a+30-r)/30,t1=(b+30-r)/30;
  for(auto&g:groups)fill(g.sums.begin(),g.sums.end(),0);
  ensure(t1>=t0&&t1-t0<(1ULL<<31),"group count limit");
  u64 n=0;
  for(u64 t=t0;t<t1;t+=maxTile)n+=tile(j,t,min<u64>(maxTile,t1-t));
  total+=n;
  for(auto&g:groups){
   if(checked||((state.blocks&127)==0))
    ensure(accumulate(g.sums.begin(),g.sums.end(),u64(0))==n,"fold sum");
   // 30*d is divisible by each child q, so the projection is exact.
   for(int ix:g.targets){
    auto&h=mods[ix];int q=h.q;
    int y=r;
    for(u32 v:g.sums){h.counts[y]+=v;y+=30;if(y>=q)y-=q;}
    ensure(y==r,"projection period");
   }
  }
 }
 return total;
}
static void independent(u64 a,u64 b,u64 count){
 ensure(b-a<=2000000,"audit range too long");
 vector<u8>p(b+1,1);p[0]=p[1]=0;
 for(u64 k=2;k<=b/k;k++)if(p[k])for(u64 j=k*k;j<=b;j+=k)p[j]=0;
 vector<u64>v;
 for(u64 k=max<u64>(a+1,7);k<=b;k++)if(p[k])v.push_back(k);
 ensure(v.size()==count,"independent count");
 for(auto&h:mods){
  vector<u32>t(h.q);
  for(u64 x:v)t[x%h.q]++;
  ensure(t==h.counts,"independent cell discrepancy");
 }
}
static void step(u64 b,size_t&ix){
 u64 a=state.x;
 ensure(a<b&&b<=last&&b-a<=10000000000ULL,"segment dimensions");
 u64 count=ordinary(a,b);
 if(checked)independent(a,b,count);
 Bound w{logEnclosure(a).l,logEnclosure(b).h};
 bool active=a>=first;
 size_t ref=ix;
 while(ix<pp.size()&&pp[ix].n<=b){
  ensure(a<pp[ix].n,"power below segment");
  if(pp[ix].prime)++state.pi;else ++state.higher;
  ++ix;
 }
 for(auto&h:mods){
  int q=h.q;u64 m=h.phi;
  ensure(accumulate(h.counts.begin(),h.counts.end(),u64(0))==count,"projected count mismatch");
  // Upper prefix at b receives all exceptional jumps before the interval
  // test. Lower prefix at a stays unchanged until the test has passed.
  for(size_t j=ref;j<ix;j++)h.upper[pp[j].n%q]+=pp[j].logp.h;
  U peak=0;int pos=0,side=0;
  for(int r:h.units){
    u64 c=h.counts[r];
    ensure(c<=(b-a)/q+1,"progression bound");
    u64 hi=(h.upper[r]+=c*w.h),lo=h.lower[r];
    ensure(hi>=lo&&U(hi)<=U(30*S)*(b/q+1),"prefix overflow");
    if(active){
      U ma=U(m)*hi,mb=U(m)*lo;
      U D=(ma>S*a)?ma-S*a:0;U E=(mb<S*b)?S*b-mb:0;
      if(D>peak)peak=D,pos=r,side=1;
      if(E>peak)peak=E,pos=r,side=-1;
    }
    h.lower[r]+=c*w.l;
  }
  for(size_t j=ref;j<ix;j++)h.lower[pp[j].n%q]+=pp[j].logp.l;
  if(active){
   // For a<=t<=b, t/(840 log t) >= a/(840 log b) >= S*a/(840*w.h).
   U lhs=peak*840*w.h,rhs=U(a)*m*S*S;
   if(lhs>=rhs){
    cerr<<"unresolved "<<q<<" "<<pos<<" "<<side<<" "<<a<<" "<<b<<" multiple "<<u64(lhs*1000000/rhs)<<endl;
    throw runtime_error("segment not certified");
   }
   u32 ratio=(lhs*1000000+rhs-1)/rhs;
   High e{a,b,q,pos,side,ratio};
   if(h.worst.bound<ratio)h.worst=e;
   if(state.worst.bound<ratio)state.worst=e;
   state.checks+=2*m;
  }
 }
 state.x=b;state.pi+=count;++state.blocks;if(active)++state.active;
}
static void check_counts(){
 constexpr u64 points[]={initial,10000000,100000000,1000000000,10000000000,100000000000,1000000000000};
 constexpr u64 vals[]={78498,664579,5761455,50847534,455052511,4118054813ULL,37607912018ULL};
 for(size_t j=0;j<size(points);j++)
  if(state.x==points[j])ensure(state.pi==vals[j],"sieve count checkpoint mismatch");
}
static void report(string const& label){
 ofstream out(folder+"/"+label+".txt");
 out<<"shard "<<state.shard<<" through "<<state.x<<" primes "<<state.pi<<" higher_powers "<<state.higher
    <<" segments "<<state.blocks<<" active "<<state.active<<" checks "<<state.checks<<" moduli "<<state.num<<'\n';
 for(auto&h:mods){
  auto&r=h.worst;
  out<<"q "<<h.q<<" phi "<<h.phi<<" d "<<h.owner<<" upper_millionths "<<r.bound
     <<" a "<<r.at<<" b "<<r.end<<" residue "<<r.r<<" direction "<<r.sgn<<'\n';
 }
 out.close();ensure(out.good(),"summary write");
}
static void save(){
 auto name=folder+"/resume";
 ofstream f(name+".tmp",ios::binary);
 f.write((char*)&state,sizeof state);
 for(auto&h:mods){
  f.write((char*)&h.q,sizeof h.q);
  f.write((char*)&h.worst,sizeof h.worst);
  for(int i:h.units){f.write((char*)&h.lower[i],8);f.write((char*)&h.upper[i],8);}
 }
 f.close();ensure(f.good(),"checkpoint write");
 filesystem::rename(name+".tmp",name+".dat");
 report("resume");
}
static void restore(string name){
 ifstream f(name,ios::binary);Header tmp{};
 f.read((char*)&tmp,sizeof tmp);
 ensure(f.good()&&tmp.magic==version&&tmp.x>=initial&&tmp.x<last&&tmp.shard==state.shard&&tmp.num==state.num,"resume header");
 for(auto&h:mods){
  int q=0;f.read((char*)&q,sizeof q);ensure(q==h.q,"wrong ordered modulus");
  f.read((char*)&h.worst,sizeof h.worst);
  for(int i:h.units){f.read((char*)&h.lower[i],8);f.read((char*)&h.upper[i],8);}
  ensure(f.good(),"truncated checkpoint");
 }
 state=tmp;check_counts();
}
int main_impl(int argc,char**argv){
 ensure(argc>=4,"usage: range {0,1,2} END DIRECTORY [resume.dat]");
 int shard=stoi(argv[1]);u64 stop=stoull(argv[2]);folder=argv[3];
 ensure(1<=stop&&stop<=last,"invalid end");
 checked=getenv("DIRECT_CHECK")!=nullptr;
 filesystem::create_directories(folder);
 auto start=Clock::now();assign(shard);init();
 if(argc>=5)restore(argv[4]);
 ensure(state.x<stop,"invalid cutoff");
 auto next=upper_bound(begin(milestones),end(milestones),state.x);
 size_t k=0;while(k<pp.size()&&pp[k].n<=state.x)++k;
 auto tick=start,checkpoint=start;
 cout<<"from "<<state.x<<" goal "<<stop<<" primes "<<state.pi<<endl;
 while(state.x<stop){
  u64 width=state.x<first?(shard?30000000:2000000):state.x/(shard?176:2304);
  u64 b=min({state.x+width,stop,*next});
  step(b,k);
  bool marker=state.x==*next,done=state.x==stop;
  if(marker)++next;
  auto t=Clock::now();auto elapsed=[&](auto a){return chrono::duration<double>(t-a).count();};
  if(marker||done||elapsed(tick)>120){
   check_counts();
   if(done||elapsed(checkpoint)>1200||state.x==first){save();checkpoint=t;}
   if(marker||done)report("through-"+to_string(b));
   tick=t;
   cout<<"end "<<b<<" primes "<<state.pi<<" pp "<<state.higher<<" segments "<<state.blocks
       <<" checked "<<state.active<<" worst "<<state.worst.bound<<" q "<<state.worst.q
       <<" time "<<elapsed(start)<<endl;
  }
 }
 cout<<"PASS "<<state.x<<" shard "<<shard<<endl;
 return 0;
}
}
int main(int argc,char**argv){
 try{return middle::main_impl(argc,argv);}
 catch(exception&e){cerr<<e.what()<<endl;return 1;}
}
