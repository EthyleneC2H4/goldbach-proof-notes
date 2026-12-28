// Shafts of the short-divisor calculation: prime weights in progressions
// for the relevant odd squarefree moduli. All tests with integer endpoints.
// The modulus range and interval are recorded per row.
#include <algorithm>
#include <array>
#include <arm_neon.h>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
#include <primesieve.hpp>
using namespace std;
using u8=uint8_t;using u16=uint16_t;using u32=uint32_t;using u64=uint64_t;
using I=__int128_t;using U=__uint128_t;using V=uint8x16_t;using Clock=chrono::steady_clock;
#include "../../medium/fastfold.inc"
static void ensure(bool b,const char*s){if(!b)throw runtime_error(s);}
constexpr u64 last=10000000000000ULL,small=1000000,first=8000000000ULL,change=4000000000000ULL;
constexpr int frac=22;constexpr u64 S=u64(1)<<frac;
constexpr u64 tag=0x2026122752415001ULL;
#include "../log.inc"
constexpr int qmin=107,qmax=1350,qshort=900;
constexpr int residues[8]={1,7,11,13,17,19,23,29};
constexpr int chunk=1048576;
static int lookup[30];
struct Line{
 int q=0,phi=0;
 u64 upTo=small,checks=0;
 u32 ratio=0;
 int r=0,side=0;
 u64 start=0,end=0;
};
struct Level{
 Line line;
 vector<int> units;
 vector<u32> counts;
 vector<Bound> prefix;
};
struct Group{
 int d;vector<u32> sums;vector<int> children;
 Group(int d):d(d),sums(d,0){}
};
struct Facts{
 u64 version=tag,x=small,pi=0,blocks=0;
 int n=0;
 u32 worst=0;
};
static Facts status;
static vector<Level> levels;
static vector<Group> groups;
static vector<u8> flags(8*chunk+128),two(chunk/2+48);
static string outdir;
static bool sf(int q){for(int p=2;p*p<=q;p++)if(q%(p*p)==0)return false;return true;}
static u64 floorRoot(u64 x){
 u64 v=u64(sqrt(double(x)));
 while(v*v>x)--v;
 while((v+1)*(v+1)<=x)++v;
 return v;
}
static void grouping(){
 int cap=status.x<change?qmax:qshort;
 vector<bool>yes(cap+1,false);
 for(auto const&h:levels)if(h.line.q<=cap)yes[h.line.q/gcd(h.line.q,30)]=true;
 groups.clear();
 for(int i=1;i<=cap;i++)if(yes[i]){
  bool keep=true;
  for(int j=2*i;j<=cap;j+=i)if(yes[j])keep=false;
  if(keep)groups.emplace_back(i);
 }
 for(int i=0;i<int(levels.size());++i){
  int q=levels[i].line.q;if(q>cap)continue;
  bool found=false;
  for(auto&g:groups)if((30*g.d)%q==0){g.children.push_back(i);found=true;break;}
  ensure(found,"coverage");
 }
 ensure(!groups.empty()&&groups.front().d>10,"group size");
 cout<<"cover "<<cap<<" groups "<<groups.size()<<" min "<<groups.front().d<<endl;
}
static void init(){
 fill_n(lookup,30,-1);
 for(int i=0;i<8;i++)lookup[residues[i]]=i;
 for(int q=qmin;q<=qmax;q+=2)if(sf(q)){
  Level h;h.line.q=q;
  for(int j=0;j<q;j++)if(gcd(q,j)==1)h.units.push_back(j);
  h.line.phi=h.units.size();h.counts.resize(q);h.prefix.resize(q);levels.push_back(std::move(h));
 }
 status.n=levels.size();
 // Start with a separate elementary sieve.
 vector<bool>s(small+1,true);
 for(u64 i=2;i<=small;i++)if(s[i]){
  ++status.pi;
  if(i<=small/i)for(u64 j=i*i;j<=small;j+=i)s[j]=false;
  Bound L=logEnclosure(i);
  for(auto&h:levels){
   auto&v=h.prefix[i%h.line.q];v.l+=L.l;v.h+=L.h;
  }
 }
 ensure(status.pi==78498,"initial primes");
}
static void step(u64 B,primesieve::iterator&it,u64& p){
 u64 A=status.x;
 ensure(A<B&&B-A<=256*floorRoot(A),"wide segment");
 auto L=logEnclosure(A),Upp=logEnclosure(B);
 for(auto&h:levels)if(h.line.upTo==A)fill(h.counts.begin(),h.counts.end(),0);
 u64 n=0;
 // 30*j+r, with r one of eight units. Pad the first and last
 // quotient blocks with zeroes. Each prime in (A,B] is consumed once.
 u64 firstJ=A/30,endJ=B/30+1;
 for(u64 j=firstJ;j<endJ;j+=chunk){
  int size=min<u64>(endJ-j,chunk),half=(size+1)/2;
  int stride=size+1;
  memset(flags.data(),0,stride*8);
  while(p<=B&&p<30*(j+size)){
   ensure(p>A&&p/30>=j,"stream order");
   int k=lookup[p%30];ensure(k>=0,"wheel residue");
   flags[k*stride+(p/30-j)]=1;
   ++n;p=it.next_prime();
  }
  for(int k=0;k<8;k++){
   const u8* v=flags.data()+stride*k;
   for(int r=0;r<half;r++)two[r]=v[r]+16*v[half+r];
   memset(two.data()+half,0,16);
   for(auto&g:groups){
    ensure(half<=g.d*65535,"fold lane");
    memset(g.sums.data(),0,g.d*sizeof(u32));
    nibble<15>(g.sums.data(),two.data(),g.d,half,int(j%g.d));
    for(int i:g.children){
     auto&h=levels[i];auto& C=h.counts;int x=residues[k],q=h.line.q;
     for(u32 u:g.sums){C[x]+=u;x+=30;if(x>=q)x-=q;}
     ensure(x==residues[k],"project");
    }
   }
  }
 }
 ensure(p>B,"incomplete segment");
 u64 root=floorRoot(A);
 for(auto&h:levels){
  auto&w=h.line;
  if(w.upTo!=A)continue;
  if(A>=change&&w.q>qshort)continue;
  u64 phi=w.phi,tally=0;
  I peak=-1;int who=0,sign=0;
  for(int r:h.units){
   u64 c=h.counts[r];tally+=c;
   auto&v=h.prefix[r];
   ensure(c<=(B-A)/w.q+1,"bad count");
   v.h+=c*Upp.h;
   ensure(v.h>=v.l&&U(v.h)<=U(30*S)*(B/w.q+1),"prefix range");
   I up=I(phi)*v.h-I(A)*S,down=I(B)*S-I(phi)*v.l;
   if(up>peak)peak=up,who=r,sign=1;
   if(down>peak)peak=down,who=r,sign=-1;
   v.l+=c*L.l;
  }
  ensure(tally==n,"projected count");
  if(A>=first){
   I divisor=I(S)*root*(3*phi+700);
   if(2*peak>divisor){
    cerr<<"miss "<<w.q<<" "<<who<<" "<<sign<<" "<<A<<" "<<B<<" ratio ppm "<<u64(2*peak*1000000/divisor)<<endl;
    throw runtime_error("failed");
   }
   w.checks+=2*phi;
   u32 ratio=(2*peak*1000000+divisor-1)/divisor;
   if(ratio>w.ratio)w.ratio=ratio,w.r=who,w.start=A,w.end=B,w.side=sign;
   status.worst=max(status.worst,w.ratio);
  }
  w.upTo=B;
 }
 status.x=B;status.pi+=n;++status.blocks;
}
static void output(bool keep){
 auto x=status.x;
 u64 a=small;for(u64 target:{78498ULL,664579ULL,5761455ULL,50847534ULL,455052511ULL,4118054813ULL,37607912018ULL,346065536839ULL}){
  if(x==a)ensure(status.pi==target,"count at decimal milestone");
  a*=10;
 }
 string path=outdir+"/resume";
 ofstream f(path+".tmp",ios::binary);
 f.write((char*)&status,sizeof status);
 for(auto&h:levels){
  f.write((char*)&h.line,sizeof h.line);
  f.write((char*)h.prefix.data(),h.prefix.size()*sizeof(Bound));
 }
 f.close();ensure(f.good(),"write checkpoint");filesystem::rename(path+".tmp",path+".dat");
 if(keep)path=outdir+"/through-"+to_string(x);
 ofstream t(path+".txt");
 t<<"through "<<x<<" primes "<<status.pi<<" segments "<<status.blocks<<" moduli "<<status.n<<'\n';
 for(auto&h:levels){
  auto&w=h.line;
  t<<"q "<<w.q<<" phi "<<w.phi<<" upper "<<w.upTo<<" tests "<<w.checks<<" fraction_ppm "<<w.ratio
   <<" a "<<w.start<<" b "<<w.end<<" residue "<<w.r<<" sign "<<w.side<<'\n';
 }
 t.close();ensure(t.good(),"summary write");
}
int main(int argc,char**argv){
 try{
  ensure(argc>=3,"usage resolve END FOLDER [resume.dat]");
  u64 goal=stoull(argv[1]);outdir=argv[2];filesystem::create_directories(outdir);
  auto start=Clock::now(),tick=start;init();
  if(argc==4){
   ifstream f(argv[3],ios::binary);Facts t{};f.read((char*)&t,sizeof t);
   ensure(f.good()&&t.version==tag&&t.n==status.n,"restore header");status=t;
   for(auto&h:levels){
    Line w;f.read((char*)&w,sizeof w);
    ensure(f.good()&&w.q==h.line.q&&w.phi==h.line.phi,"modulus");
    h.line=w;f.read((char*)h.prefix.data(),h.prefix.size()*sizeof(Bound));ensure(f.good(),"read");
   }
  }
  ensure(status.x<goal&&goal<=last,"limit");
  grouping();
  primesieve::iterator it(status.x+1,goal);u64 p=it.next_prime();
  const u64 stops[]={10000000,100000000,1000000000,first,10000000000,100000000000,1000000000000,change,last};
  auto stop=upper_bound(begin(stops),end(stops),status.x);
  cout<<"start "<<status.x<<" target "<<goal<<" moduli "<<status.n<<endl;
  while(status.x<goal){
   u64 y=min({status.x+232*floorRoot(status.x),goal,*stop});
   step(y,it,p);
   bool keep=(y==goal||y==*stop);
   if(y==*stop)++stop;
   if(y==change)grouping();
   auto now=Clock::now();
   if(keep||chrono::duration<double>(now-tick).count()>150){
    output(keep);tick=now;
    cout<<"end "<<y<<" primes "<<status.pi<<" worst "<<status.worst<<" segments "<<status.blocks
        <<" time "<<chrono::duration<double>(now-start).count()<<endl;
   }
  }
  cout<<"PASS "<<status.x<<endl;
 }catch(exception&e){cerr<<"failure "<<e.what()<<endl;return 1;}
}
