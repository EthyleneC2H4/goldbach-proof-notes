// Finite, integer enclosures for the first rows of J. Buethe, Table 1.
// R(t)=(t-psi(t))/sqrt(t).  Maximize +R and -R separately.  A pre-jump
// witness gives a limit of values inside the interval, not a point value.
// C++20 with signed and unsigned 128-bit integer arithmetic.
#include <primesieve.hpp>
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using u64=uint64_t;
using u32=uint32_t;
using Wide=__int128_t;
using U=__uint128_t;
using Clock=chrono::steady_clock;
static void check(bool ok,const char* msg){if(!ok)throw runtime_error(msg);}
static constexpr int bits=62;
static constexpr Wide S=Wide(1)<<bits;
static constexpr u64 scale=10000000, rootScale=4096, loX=1000000, hiX=400000000000000ULL;
static constexpr u64 magic=0x2026122842544854ULL;
static string formatInt(Wide x){
 if(x<0)return "-"+formatInt(-x);
 string s;
 do{s+=char('0'+x%10);x/=10;}while(x);
 reverse(s.begin(),s.end());return s;
}
static u64 root(U x){
 // seed is corrected by two exact comparisons
 u64 y=u64(sqrt(double(x)));
 while(U(y)*y>x)--y;
 while(U(y+1)*(y+1)<=x)++y;
 return y;
}
struct Bounds{
 Wide l=0,u=0;
 void add(Bounds x){l+=x.l;u+=x.u;}
};
// Directed atanh series for log((1+w)/(1-w)), w in [0,1/3].
static Bounds atanhRatio(u64 r,u64 t){
 if(!r)return {};
 check(r*3<=t,"bad atanh domain");
 U x=U(r)*S/t,y=(U(r)*S+t-1)/t;
 U a=x*x>>bits,b=(y*y+S-1)>>bits;
 U l=0,u=0;
 for(unsigned j=1;j<=39;j+=2){
  l+=2*x/j;u+=(2*y+j-1)/j;
  x=x*a>>bits;y=(y*b+S-1)>>bits;
 }
 // 2 * (1/3)^41 / (41*(1-1/9)) < 1/S
 static_assert(9*S < Wide(4)*41*Wide(3486784401ULL)*3486784401ULL*3);
 return {Wide(l),Wide(u+1)};
}
static Bounds logBox(u64 x){
 check(x>0&&x<=hiX,"log out of bounds");
 static const Bounds logTwo=atanhRatio(1,3);
 const int e=bit_width(x)-1;
 const u64 h=1ULL<<e;
 const Bounds w=atanhRatio(x-h,x+h);
 return {logTwo.l*e+w.l,logTwo.u*e+w.u};
}
struct Power{u64 n;Bounds weight;};
struct Max{
 u64 lower=0,upper=0,site=0;
 bool left=false;
};
struct Row {
 u64 x;unsigned neg,pos;
};
static constexpr u64 B=10000000000ULL;
static constexpr Row rows[]={
 {B,77,85},{2*B,75,64},{4*B,73,80},{8*B,80,86},{16*B,88,68},{32*B,88,78},{64*B,66,74},
 {100*B,80,81},{200*B,79,76},{400*B,73,73},{800*B,80,76},{1600*B,80,68},
 {3200*B,67,93},{6400*B,78,77}};
constexpr unsigned len=size(rows);
struct Extrema{Max plus,minus;u64 blocks=0,refined=0;};
struct Record{
 u64 version=magic,x=loX,pi=0,higher=0,blocks=0;
 Bounds psi;
 array<Extrema,len> result{};
};
static vector<Power> extra;
static vector<u64> ordinary;
static size_t used;
static vector<u64> milestones;
static Record rec;
static string folder;
// The outputs include a witness for each nonnegative peak lower bound.
// With raw numerator D scaled by S, sqrt(a) <= sqrt(t) <= sqrt(b).
static inline u64 outBound(Wide D,u64 rootDown){
 if(D<=0)return 0;
 check(D<(Wide(1)<<87),"scaled discrepancy too large");
 Wide v=S*rootDown;
 return u64((D*scale*rootScale+v-1)/v);
}
static inline u64 inBound(Wide D,u64 rootUp){
 if(D<=0)return 0;
 check(D<(Wide(1)<<87),"scaled discrepancy too large");
 return u64(D*scale*rootScale/(S*rootUp));
}
struct Candidate {
 Wide low=0,high=0;
 u64 site=0;
 bool left=false;
 void see(Wide l,Wide h,u64 x,bool before){
  if(l>low)low=l,site=x,left=before;
  high=max(h,high);
 }
 void commit(Max& m,u64 rootDown,u64 rootUp)const{
  u64 v=inBound(low,rootUp);
  if(v>m.lower)m.lower=v,m.site=site,m.left=left;
  m.upper=max(m.upper,outBound(high,rootDown));
 }
};
static void init(){
 u64 n=root(hiX);
 vector<bool> ok(n+1,true);
 for(u64 p=2;p<=n;p++)if(ok[p]){
  if(p<=n/p)for(u64 i=p*p;i<=n;i+=p)ok[i]=false;
  Bounds t=logBox(p);
  for(u64 v=p;;){
   if(v<=loX){
    rec.psi.add(t);if(v==p)++rec.pi;else ++rec.higher;
   }else if(v>p)extra.push_back({v,t});
   if(v>hiX/p)break;
   v*=p;
  }
 }
 check(rec.pi==78498&&rec.higher==236,"initial prime counts");
 sort(extra.begin(),extra.end(),[](const Power& u,const Power& v){return u.n<v.n;});
 for(size_t j=1;j<extra.size();j++)check(extra[j].n>extra[j-1].n,"repeated power");
 for(u64 t=loX*10;t<=hiX;t*=10)milestones.push_back(t);
 for(auto r:rows){milestones.push_back(r.x);milestones.push_back(2*r.x);}
 sort(milestones.begin(),milestones.end());
 milestones.erase(unique(milestones.begin(),milestones.end()),milestones.end());
}
// For p in (a,b], use log(a)+(p-a)/b <= log(p) <= log(a)+(p-a)/a.
// The divisions are rounded outwards once per sum, not once per prime.
static inline Bounds contribution(u64 a,u64 b,Bounds base,u64 cnt,u64 offsets){
 return {base.l*cnt+S*offsets/b,base.u*cnt+(S*offsets+a-1)/a};
}
struct Rise{u64 a,b;Candidate p,m;};
static vector<Rise> history;
static u64 refined=0;
// Use the Kim Walisch primesieve 12.9 Erat and SievingPrimes interfaces.
// The short segment driver follows PrimeGenerator.cpp (BSD, see COPYING).
// We independently reduce the bit arrays by 256-byte pieces; only a
// candidate for a new extremum requires an explicit list of primes.
#include "Erat.hpp"
#include "SievingPrimes.hpp"
#include "MemoryPool.hpp"
#if defined(__aarch64__) && !defined(SCALAR)
#include <arm_neon.h>
#endif
#include <cstring>
static constexpr unsigned tails[8]={7,11,13,17,19,23,29,31};
class Bytes : private primesieve::Erat {
 primesieve::MemoryPool pool;
 primesieve::SievingPrimes strike;
 u64 next=0;
public:
 const uint8_t* ptr=nullptr;
 u64 origin=0;
 size_t left=0;
 Bytes(u64 begin,u64 stop){
   auto size=primesieve::get_sieve_size();
   Erat::init(begin,stop,size,pool);
   strike.init(this,size,pool);
   next=strike.next();
 }
 bool pull(){
   if(!hasNextSegment())return false;
   auto r=root(segmentHigh_);
   origin=segmentLow_;
   while(next<=r){addSievingPrime(next);next=strike.next();}
   Erat::sieveSegment();
   ptr=sieve_.data();left=sieve_.size();
   check(left>0,"empty bytes");return true;
 }
 bool final()const{return !hasNextSegment();}
};
struct Slab {u64 n,sum;};
static Slab buckets[512];
static u64 nb;
static constexpr auto lookup=[](){
 array<u32,256> x{};
 for(int i=0;i<256;i++)
  for(int j=0;j<8;j++)if((i>>j)&1)x[i]+=tails[j];
 return x;
}();
static inline Slab plain(const uint8_t* s,u64 n){
 u64 sum=0,count=0;
 for(u64 i=0;i<n;i++){
  unsigned byte=s[i],c=popcount(byte);
  count+=c;sum+=30*i*c+lookup[byte];
 }
 return {count,sum};
}
static inline Slab packed(const uint8_t* s,u64 n){
#if defined(__aarch64__) && !defined(SCALAR)
 if(n==256){
  static const uint8x16_t low=[](){uint8_t a[16];for(int i=0;i<16;i++)a[i]=lookup[i];return vld1q_u8(a);}();
  static const uint8x16_t high=[](){uint8_t a[16];for(int i=0;i<16;i++)a[i]=lookup[i*16];return vld1q_u8(a);}();
  uint8x16_t indices={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};
  uint8x16_t num=vdupq_n_u8(0);
  uint16x8_t offs=vdupq_n_u16(0),wt=vdupq_n_u16(0);
  for(int j=0;j<256;j+=16){
    auto bytes=vld1q_u8(s+j);
    auto a=vqtbl1q_u8(low,vandq_u8(bytes,vdupq_n_u8(15)));
    auto b=vqtbl1q_u8(high,vshrq_n_u8(bytes,4));
    auto c=vcntq_u8(bytes);
    offs=vpadalq_u8(offs,vaddq_u8(a,b));
    num=vaddq_u8(num,c);
    // Each lane <= 16*2*8*255 = 65280.
    wt=vmlal_u8(wt,vget_low_u8(c),vget_low_u8(indices));
    wt=vmlal_high_u8(wt,c,indices);
    indices=vaddq_u8(indices,vdupq_n_u8(16));
  }
  return {vaddlvq_u8(num),30ULL*vaddlvq_u16(wt)+vaddlvq_u16(offs)};
 }
#endif
 return plain(s,n);
}
static u64 read_sieve(const uint8_t* s,u64 base,u64 n){
 nb=0;used=0;u64 total=0;
 check(n<=256*size(buckets)&&base<=rec.x&&rec.x-base<=35,"covered by sieve");
 for(size_t j=0;j<n;j+=256){
  auto v=packed(s+j,min<u64>(256,n-j));
  buckets[nb++]=v;
  total+=v.sum+30*j*v.n;
  used+=v.n;
 }
 check(total>=(rec.x-base)*used,"word offsets");
 return total-(rec.x-base)*used;
}
static bool contenders(u64 base,u64 b,Bounds step,u64 k,u64 end){
 auto &prev=history.back();
 auto cur=rec.psi;
 u64 x=rec.x;
 for(size_t j=0;j<nb;j++){
   auto y=(j+1==nb)?b:base+30*256*(j+1)+1;
   check(x<y && y<=b,"bucket");
   if(S*y-cur.l>prev.p.low)return true;
   Wide cnt=buckets[j].n;
   cur.l+=step.l*cnt;cur.u+=step.u*cnt;
   while(k<end && extra[k].n<=y)cur.add(extra[k++].weight);
   if(cur.u-S*x>prev.m.low)return true;
   x=y;
 }
 check(x==b && k==end,"bucket endpoint");return false;
}
static void unpack_all(const uint8_t* s,u64 base,u64 n,u64 b,u64 offsets){
 u64 index=0,delta=0;
 auto visit=[&](u64 value){
  check(index<used && rec.x<value && value<=b,"prime bounds");
  ordinary[index++]=value;delta+=value-rec.x;
 };
 for(size_t j=0;j<n;j+=8){
   u64 z=0;memcpy(&z,s+j,min<u64>(8,n-j));
   static_assert(std::endian::native==std::endian::little);
   while(z){
     auto t=countr_zero(z);
     visit(base+30*(j+t/8)+tails[t%8]);z&=z-1;
   }
 }
 check(index==used && delta==offsets,"recomputed count and sum");
}

static void segment(u64 b,u64 offsets,size_t k,size_t end,const uint8_t* s,u64 base,u64 n){
 const u64 a=rec.x;
 check(a<b&&b-a<=root(a)/8,"segment width");
 check(offsets<=(b-a)*(b-a+1)/2,"offset tally");
 Bounds cur=rec.psi,L=logBox(a),finish=cur;
 finish.add(contribution(a,b,L,used,offsets));
 for(size_t i=k;i<end;++i){
  check(a<extra[i].n&&extra[i].n<=b,"higher power out of segment");
  finish.add(extra[i].weight);
 }
 // Store a rise only if an unnormalized error can set a new record.
 // A fixed translation of the errors at a later starting anchor does
 // not change their order. All omitted upper numerators are dominated
 // by an earlier record; the earlier denominator is no larger.
 const auto& prev=history.back();
 if((S*b-cur.l>prev.p.low || finish.u-S*a>prev.m.low)
#ifndef REFERENCE
    && contenders(base,b,{L.l,L.u+(S*(b-a)+a-1)/a},k,end)
#endif
   ){
   unpack_all(s,base,n,b,offsets);
   ++refined;
   Candidate plus=prev.p,minus=prev.m;
   u64 count=0,delta=0;size_t first=0,ix=k;Bounds q=cur;
   auto post=[&](u64 u,Bounds t){minus.see(t.l-S*u,t.u-S*u,u,false);};
   auto pre=[&](u64 u,Bounds t){plus.see(S*u-t.u,S*u-t.l,u,true);};
   post(a,q);
   // Cheap enclosure for every ordinary jump in this segment.
   // It may only exclude candidates which cannot move either exact
   // endpoint. Every possible improvement is still evaluated with
   // the original count and offset sums.
   Bounds rough=q;
   const Bounds step={L.l,L.u+(S*(b-a)+a-1)/a};
   auto eval=[&](){Bounds v=q;v.add(contribution(a,b,L,count,delta));return v;};
   // Before reading individual jumps, bound a short stretch containing
   // only ordinary primes. All its pre-jump positive numerators are at
   // most last*S - rough.l, and all negative ones after a jump are at
   // most rough.u + batch*step.u - first*S. If these cannot improve the
   // attained lower records, both directed records stay unchanged.
   constexpr size_t batch=64;
   const Bounds jump{step.l*batch,step.u*batch};
   while(first<used||ix<end){
    if(used-first>=batch){
     const u64 lastP=ordinary[first+batch-1];
     if((ix==end||lastP<extra[ix].n) && S*lastP-rough.l<=plus.low &&
         rough.u+jump.u-S*ordinary[first]<=minus.low){
      u64 offsets=0;
      for(size_t j=0;j<batch;++j)offsets+=ordinary[first+j]-a;
      delta+=offsets;count+=batch;first+=batch;rough.add(jump);
      continue;
     }
    }
    bool e=(first==used||(ix<end&&extra[ix].n<ordinary[first]));
    u64 t=e?extra[ix].n:ordinary[first];
    if(S*t-rough.l>plus.low)pre(t,eval());
    if(e){rough.add(extra[ix].weight);q.add(extra[ix++].weight);}
    else{++count;delta+=t-a;++first;rough.add(step);}
    if(rough.u-S*t>minus.low)post(t,eval());
   }
   Bounds values=eval();
   check(rough.l<=values.l&&values.u<=rough.u,"coarse check");
   check(values.l==finish.l&&values.u==finish.u,"endpoint disagreement");
   plus.see(S*b-finish.u,S*b-finish.l,b,false);

   check(plus.low<=plus.high && minus.low<=minus.high,"bad records");
   if(plus.low!=prev.p.low||plus.high!=prev.p.high||minus.low!=prev.m.low||minus.high!=prev.m.high)
      history.push_back({a,b,plus,minus});
 }
 rec.psi=finish;rec.x=b;rec.pi+=used;rec.higher+=end-k;++rec.blocks;
}

static void save(u64 anchor,bool final){
 string tmp=folder+"/restart.tmp";
 ofstream f(tmp,ios::binary);
 u64 n=history.size();
 f.write((char*)&rec,sizeof rec);f.write((char*)&anchor,8);
 f.write((char*)&refined,8);f.write((char*)&n,8);
 f.write((char*)history.data(),n*sizeof(Rise));f.close();
 check(f.good(),"offset checkpoint");
 filesystem::rename(tmp,folder+"/restart.dat");
 if(!final)return;
 ofstream g(folder+"/relative.txt");
 g<<"from "<<anchor<<" through "<<rec.x<<" primes "<<rec.pi
   <<" powers "<<rec.higher<<" scale "<<formatInt(S)
   <<" deltaL "<<formatInt(rec.psi.l-S*anchor)
   <<" deltaH "<<formatInt(rec.psi.u-S*anchor)<<" blocks "<<rec.blocks
   <<" refined "<<refined<<" records "<<n<<"\n";
 for(auto&t:history){
  g<<t.a<<" "<<t.b;
  for(auto v:{t.p,t.m})
   g<<" "<<formatInt(v.low)<<" "<<formatInt(v.high)<<" "<<v.site<<" "<<(v.left?'L':'R');
  g<<"\n";
 }
 g.close();check(g.good(),"offset report");
}
int main(int argc,char**argv){
 try{
  check(argc==4||argc==5,"usage: relative START STOP FOLDER [restart.dat]");
  u64 anchor=stoull(argv[1]),stop=stoull(argv[2]);folder=argv[3];
  check(B<=anchor&&anchor<stop&&stop<=hiX,"range");
  filesystem::create_directories(folder);
  auto t0=Clock::now(),stamp=t0;init();
  rec=Record{};rec.x=anchor;rec.psi={S*anchor,S*anchor};
  history.push_back({anchor,anchor,{0,0,anchor,false},{0,0,anchor,false}});
  if(argc==5){
   ifstream f(argv[4],ios::binary);u64 old,n;
   f.read((char*)&rec,sizeof rec);f.read((char*)&old,8);
   f.read((char*)&refined,8);f.read((char*)&n,8);
   check(f.good()&&old==anchor&&rec.version==magic&&rec.x>=anchor&&rec.x<stop&&n>0&&n<=rec.blocks+1,"restart header");
   history.resize(n);f.read((char*)history.data(),n*sizeof(Rise));
   check(f.good()&&history.back().b<=rec.x,"restart data");
  }
  u64 a=rec.x;
  Bytes scan(a+1,stop);
#ifdef AUDIT
  primesieve::iterator it(a+1,stop);u64 p=it.next_prime();
#endif
  size_t k=0;while(k<extra.size()&&extra[k].n<=a)++k;
  ordinary.resize(root(hiX)/8+1);
  cout<<"anchor "<<anchor<<" start "<<a<<" goal "<<stop<<endl;
  while(a<stop){
   if(!scan.left)check(scan.pull(),"missing segment");
   u64 base=scan.origin;
   u64 n=min<u64>(scan.left,(root(a)/8-90)/30);
   check(n>0,"empty slab");
   u64 b=scan.final() && n==scan.left? stop : base+30*n+1;
   auto s=scan.ptr;
   u64 sum=read_sieve(s,base,n);
#ifdef AUDIT
   unpack_all(s,base,n,b,sum);
   for(u64 i=0;i<used;i++){check(p==ordinary[i],"sieve prime mismatch");p=it.next_prime();}
   check(p>b,"lost prime");
   for(u64 i=0;i<nb;i++){
     auto q=plain(s+i*256,min<u64>(256,n-i*256));
     check(q.n==buckets[i].n && q.sum==buckets[i].sum,"lane mismatch");
   }
#endif
   scan.left-=n;scan.ptr+=n;scan.origin+=30*n;
   size_t j=k;while(k<extra.size()&&extra[k].n<=b)++k;
   segment(b,sum,j,k,s,base,n);a=b;

   if(a==stop||(rec.blocks&65535)==0){
    auto now=Clock::now();
    if(a==stop||chrono::duration<double>(now-stamp).count()>=90){
     stamp=now;save(anchor,a==stop);
     cout<<"through "<<a<<" primes "<<rec.pi<<" powers "<<rec.higher<<" blocks "<<rec.blocks
       <<" refined "<<refined<<" records "<<history.size()<<" time "<<chrono::duration<double>(now-t0).count()<<endl;
    }
   }
  }
  cout<<"PASS relative "<<anchor<<" "<<stop<<endl;
 }catch(exception&e){cerr<<e.what()<<endl;return 1;}
}
