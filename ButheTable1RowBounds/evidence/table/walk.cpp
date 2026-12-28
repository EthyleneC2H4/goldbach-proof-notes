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
static constexpr u64 scale=10000000, rootScale=4096, loX=1000000, hiX=128000000000000ULL;
static constexpr u64 magic=0x2026122742544841ULL;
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
static void segment(u64 b,u64 offsets,size_t k,size_t end){
 const u64 a=rec.x;
 check(a<b&&b-a<=root(a)/8,"segment width");
 check(offsets<=(b-a)*(b-a+1)/2,"offset tally");
 Bounds cur=rec.psi,L=logBox(a),finish=cur;
 finish.add(contribution(a,b,L,used,offsets));
 for(size_t i=k;i<end;++i){
  check(a<extra[i].n&&extra[i].n<=b,"higher power out of segment");
  finish.add(extra[i].weight);
 }
 if(a>=B){
  const u64 rlo=root(U(a)*rootScale*rootScale);
  const u64 rhi=root(U(b)*rootScale*rootScale)+1;
  const u64 pos=outBound(S*b-cur.l,rlo),neg=outBound(finish.u-S*a,rlo);
  bool refine=false,active=false;
  for(unsigned j=0;j<len;j++)if(a>=rows[j].x&&b<=2*rows[j].x){
   auto& t=rec.result[j];active=true;++t.blocks;
   if(pos>t.plus.upper||neg>t.minus.upper)refine=true;
  }
  check(active,"table coverage gap");
  if(refine){
   Candidate plus,minus;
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
   for(unsigned j=0;j<len;j++)if(a>=rows[j].x&&b<=2*rows[j].x){
    auto& t=rec.result[j];++t.refined;
    plus.commit(t.plus,rlo,rhi);minus.commit(t.minus,rlo,rhi);
    check(t.plus.lower<=t.plus.upper&&t.minus.lower<=t.minus.upper,"reversed enclosure");
    check(t.plus.upper<=rows[j].pos*(scale/100)&&t.minus.upper<=rows[j].neg*(scale/100),"threshold unresolved");
   }
  }
 }
 rec.psi=finish;rec.x=b;rec.pi+=used;rec.higher+=end-k;++rec.blocks;
}
static void save(string name){
 string path=folder+"/"+name;
 ofstream raw(path+".tmp",ios::binary);raw.write((char*)&rec,sizeof rec);raw.close();
 check(raw.good(),"checkpoint write");filesystem::rename(path+".tmp",path+".dat");
 ofstream txt(path+".txt");
 txt<<"verified_through "<<rec.x<<"\nprimes "<<rec.pi<<"\nhigher_powers "<<rec.higher
    <<"\nbase "<<formatInt(S)<<"\npsi_lower "<<formatInt(rec.psi.l)<<"\npsi_upper "<<formatInt(rec.psi.u)
    <<"\nsegments "<<rec.blocks<<"\nscale "<<scale<<"\n";
 for(unsigned j=0;j<len;j++){
  auto& t=rec.result[j];auto r=rows[j];
  if(rec.x<=r.x)continue;
  txt<<"row "<<j<<" start "<<r.x<<" end "<<min(rec.x,r.x*2)
     <<" minus "<<t.minus.lower<<" "<<t.minus.upper<<" at "<<t.minus.site<<" "<<(t.minus.left?'L':'R')
     <<" plus "<<t.plus.lower<<" "<<t.plus.upper<<" at "<<t.plus.site<<" "<<(t.plus.left?'L':'R')
     <<" segments "<<t.blocks<<" refined "<<t.refined<<"\n";
 }
 txt.close();check(txt.good(),"report write");
}
static void counts(){
 const u64 cnt[]={78498,664579,5761455,50847534,455052511,4118054813ULL,37607912018ULL,346065536839ULL,3204941750802ULL};
 u64 x=loX;
 for(u64 n:cnt){if(x==rec.x)check(n==rec.pi,"power of 10 mismatch");x*=10;}
}
int main(int argc,char**argv){
 try{
  if(argc<3)throw runtime_error("bounds END FOLDER [resume.dat]");
  u64 stop=stoull(argv[1]);folder=argv[2];check(loX<stop&&stop<=hiX,"end out of range");
  filesystem::create_directories(folder);
  auto t0=Clock::now(),stamp=t0;init();counts();
  if(argc>3){ifstream f(argv[3],ios::binary);Record temp;
   f.read((char*)&temp,sizeof temp);
   check(f.good()&&temp.version==magic&&loX<=temp.x&&temp.x<stop,"invalid local checkpoint");
   rec=temp;counts();
  }
  u64 a=rec.x;
  primesieve::iterator it(a+1,stop);u64 p=it.next_prime();
  size_t k=0;while(k<extra.size()&&extra[k].n<=a)++k;
  auto h=upper_bound(milestones.begin(),milestones.end(),a);
  ordinary.resize(root(hiX)/8+1);
  cout<<"start "<<a<<" goal "<<stop<<endl;
  while(a<stop){
   check(h!=milestones.end(),"no upper endpoint");
   u64 b=min({a+root(a)/8,*h,stop}),sum=0;
   // In primesieve v12.9 the entries i_..size_-1 are sorted valid
   // primes. Read the consecutive stretch <= b, starting at the
   // current prime, before requesting another buffer.
   used=0;
   while(p<=b){
    const u64 *src=it.primes_+it.i_,*stop=it.primes_+it.size_;
    const u64 *last=stop[-1]<=b?stop:upper_bound(src,stop,b);
    size_t take=size_t(last-src);
    check(take&&used+take<=ordinary.size(),"bad buffer length");
    u64 *dest=ordinary.data()+used;
    for(size_t i=0;i<take;i++){dest[i]=src[i];sum+=src[i]-a;}
    used+=take;
    it.i_+=take-1;
    p=it.next_prime();
   }
   size_t j=k;while(k<extra.size()&&extra[k].n<=b)++k;
   segment(b,sum,j,k);a=b;
   bool milestone=a==stop||a==*h;
   if(a==*h)++h;
   if(milestone||(rec.blocks&65535)==0){
    auto now=Clock::now();
    if(milestone||chrono::duration<double>(now-stamp).count()>=90){
     stamp=now;counts();save("resume");if(milestone)save("through-"+to_string(a));
     cout<<"end "<<a<<" prime "<<rec.pi<<" pp "<<rec.higher<<" blocks "<<rec.blocks
         <<" time "<<chrono::duration<double>(now-t0).count()<<endl;
    }
   }
  }
  cout<<"PASS "<<rec.x<<endl;
 }catch(exception&e){cerr<<"failed: "<<e.what()<<endl;return 1;}
}
