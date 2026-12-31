// Independent total psi and theta enclosures for the AP / Buethe audits.
// No segmented prime generator or external library. We eliminate composites
// by least prime factor, retaining the number and log sum of survivors at
// the distinct quotient arguments floor(X/i). All comparisons are integral.
// Written with OpenAI GPT-6 and Codex.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <string>
#include <stdexcept>
#include <vector>
using N=std::uint64_t;
using W=__int128_t;
using U=__uint128_t;
constexpr N limit=800000000000000ULL;
constexpr W S=W(1)<<70;
// 8e14 is below 2^50. Even 4 copies of an initial factorial log
// with the scale S and log n bounded above by 36 fit in the positive
// range of signed int128. All interval widths are guarded below.
static_assert(limit < (N(1)<<50));
static_assert(U(4)*limit*36*U(S)<(U(1)<<127));
static_assert((U(1)<<25)*(U(1)<<25)>limit);
constexpr int b=12;
constexpr W D=W(1)<<b;
void check(bool ok,const char* msg){if(!ok)throw std::runtime_error(msg);}
std::string show(W a){
 if(a<0)return "-"+show(-a);
 std::string z;
 do{z+=char('0'+a%10);a/=10;}while(a);
 std::reverse(z.begin(),z.end());return z;
}
N root(N n){
 N r=0;
 for(N t=1ULL<<24;t;t>>=1)if((r+t)*(r+t)<=n)r+=t;
 check(r*r<=n&&(r+1)*(r+1)>n,"root");return r;
}
struct Bound{
 W l=0,h=0;
 void add(Bound v){l+=v.l;h+=v.h;}
};
// Exact floor(a*b/S) for 0<=a,b<=S. Limbs contain 35 bits.
inline W smaller(W a,W b0){
 constexpr W mask=(W(1)<<35)-1;
 W x=a>>35,y=b0>>35,r=a&mask,t=b0&mask;
 W m=((x*t+y*r)<<35)+r*t;
 return x*y+(m>>70);
}
Bound artanh2(N a,N z){
 check(z&&3*a<=z,"argument");
 if(!a)return {};
 W x=S*a/z,y=x+1,l=0,h=0;
 W u=smaller(x,x),v=smaller(y,y)+1;
 for(int j=1;j<=45;j+=2){
  l+=2*x/j;
  h+=2*y/j+1;
  x=smaller(x,u);y=smaller(y,v)+1;
 }
 // 9/(4*47*3^47) < 1/S
 static_assert(9*S < W(4)*47*3486784401ULL*3486784401ULL*2187);
 return {l,h+1};
}
Bound logbox(N x){
 check(x&&x<=limit,"outside domain");
 static Bound L=artanh2(1,3);
 unsigned k=std::bit_width(x)-1;
 N n=N(1)<<k;
 Bound s=artanh2(x-n,x+n);
 return {s.l+k*L.l,s.h+k*L.h};
}
Bound mainterm(N n,Bound v){
 // (n+1/2)*log n - n
 return {W(n)*v.l+v.l/2-W(n)*S,W(n)*v.h+(v.h+1)/2-W(n)*S};
}
struct Fact{
 N base;
 Bound common;
 W error;
 Fact(N n,Bound factorial):base(n){
  // R(n) = log(n!)-(n+1/2)log n+n.
  // For j>=n set t=1/(2j+1). Then
  // R(j)-R(j+1)=sum_{k>=1} t^{2k}/(2k+1).
  // This is in [1/(12j(j+1)) - 1/(48 n^2 j(j+1)),1/(12j(j+1))].
  // Thus R(v) = R(n)-1/(12n)+1/(12v)+epsilon for v>=n
  // with 0<=epsilon<=1/(48 n^3).
  auto A=mainterm(n,logbox(n));
  common={factorial.l-A.h-S/(12*n)-1,factorial.h-A.l-S/(12*n)};
  error=S/(W(48)*n*n*n)+1;
 }
 Bound at(N v)const{
  check(v>=base,"factorial order");
  Bound A=mainterm(v,logbox(v));
  W term=S/(12*v);
  return {A.l+common.l+term,A.h+common.h+term+1+error};
 }
};
// The log sum is between l and l+rad*D. Round widths upward only.
struct Bucket{
 W l=0;
 N rad=0,n=0;
 void set(N count,Bound ln){
  check(ln.l<=ln.h&&ln.l>=0&&((ln.h-ln.l+D-1)>>b)<(W(1)<<64),"initial width");
  l=ln.l;rad=N((ln.h-ln.l+D-1)>>b);n=count;
 }
 inline W upper()const{return l+(W(rad)<<b);}
};
static_assert(sizeof(Bucket)==32);
struct Removal{
 Bucket a;Bound logp;
 inline void apply(Bucket& here,const Bucket& sub)const{
  // Strip multiples p times each earlier survivor >=p. A=(p-1).
  if(sub.n<a.n)throw std::runtime_error("decreasing counts");
  N c=sub.n-a.n;if(!c)return;
  if(here.n<c)throw std::runtime_error("count underflow");
  W w=W(here.rad)+sub.rad+a.rad+((c*(logp.h-logp.l)+D-1)>>b);
  if(w>=(W(1)<<64))throw std::runtime_error("width overflow");
  here.l-=sub.upper()-a.l+c*logp.h;
  if(here.l<0)throw std::runtime_error("log underflow");
  here.rad=N(w);here.n-=c;
 }
};
void solve(N X){
 check(1000000<=X&&X<=limit,"unsupported N");
 auto start=std::chrono::steady_clock::now();
 N r=root(X),h=X/(r+1);
 std::vector<Bucket> low(r+1),high(h+1);
 Bound fact;
 for(N i=1;i<=r;i++){fact.add(logbox(i));low[i].set(i-1,fact);}
 Fact F(r,fact);
 for(N i=1;i<=h;i++){N v=X/i;high[i].set(v-1,F.at(v));}
 Bound powers;
 N times=0,count=0,prime=0;
 for(N p=2;p<=r;p++){
  if(low[p].n==low[p-1].n)continue;
  check(low[p].n==low[p-1].n+1,"prime indicator");++prime;
  N pp=p*p;
  auto z=logbox(p);
  for(N m=pp;;){
   powers.add(z);++count;
   if(m>X/p)break;
   m*=p;
  }
  Removal op{low[p-1],z};
  const N k=std::min(h,X/pp),cut=h/p,v=X/p;
  check(cut<=k,"quotient cut");
  // floor(floor(X/i)/p)=floor(X/(i*p)). Larger indices are unchanged.
  for(N i=1;i<=cut;i++)op.apply(high[i],high[i*p]);
  for(N i=cut+1;i<=k;i++)op.apply(high[i],low[v/i]);
  times+=k;
  if(pp<=r){
   times+=r-pp+1;
   N i=r;
   for(N j=r/p;j>=p;j--){
    for(;i>=p*j;--i)op.apply(low[i],low[j]);
   }
   check(i+1==pp,"low loop");
  }
 }
 auto t=high[1];
 check(low[r].n==prime&&t.n>=prime&&count>=prime,"totals");
 auto sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
 std::cout<<"x "<<X<<" pi "<<t.n<<" powers "<<count<<" base "<<show(S)
  <<" theta_l "<<show(t.l)<<" theta_h "<<show(t.upper())
  <<" psi_l "<<show(t.l+powers.l)<<" psi_h "<<show(t.upper()+powers.h)
  <<" prime_sqrt "<<prime<<" updates "<<times<<" seconds "<<sec<<std::endl;
}
int main(int argc,char**argv){
 try{
  for(int j=1;j<argc;j++)solve(std::stoull(argv[j]));
 }catch(std::exception&e){std::cerr<<e.what()<<std::endl;return 1;}
}
