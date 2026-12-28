// Integer majorization of the error budget on 2950 <= X^(1/3) <= 10^7.
// Requires the analytic lemmas in the accompanying proof, and the
// independent AP certificates. No line is accepted using a float test.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using u64=uint64_t;using u32=uint32_t;using U=__uint128_t;
static void ensure(bool x,const char*s){if(!x)throw runtime_error(s);}
constexpr int frac=20;constexpr u64 S=1ULL<<frac,last=10000000000ULL;
#include "../log.inc"
static u64 root(U x){
 u64 y=u64(sqrt(double(x)));
 while(U(y)*y>x)--y;
 while(U(y+1)*(y+1)<=x)++y;
 return y;
}
template<class A,class B>static u64 up(A a,B b){return u64((a+b-1)/b);}
static string repr(U a){
 string s;do{s.push_back('0'+a%10);a/=10;}while(a);
 reverse(s.begin(),s.end());return s;
}
struct Mod {u32 d,phi,low,high,logphi;};
struct Endpoint {
 u64 lower,upper,L;U maxY;
 explicit Endpoint(U l,U u,u64 L_):lower(root(l)),upper(root(u)+1),L(L_),maxY(u){
  ensure(lower>=89000 && L<=49*S,"endpoint outside proof");
 }
 U error(const Mod& h)const{
  if(h.d==1)return U(upper)*up(L*L,25*S);
  if(h.d<=105&&maxY<=10000000000000ULL)return U(upper)*up(1745*S,1000);
  // Delta = min(3 phi / sqrt y,1/18). V bounds asinh(2T), T=2/delta.
  u64 m=h.phi,u=h.high;
  u64 delta=min(up(S,18),up(3*m*S,lower));
  static const u64 log83=3*logEnclosure(2).h-logEnclosure(3).l;
  static const u64 log144=logEnclosure(144).h;
  u64 top=log83+up(L,2);
  u64 v=max(log144,top>h.logphi?top-h.logphi:0)+up(S,10000);
  ensure(v>=4*S&&v<=27*S&&u<=17*S,"log domain");
  u64 t=up(v*(v+2*u-(444*S)/100),2*S)+up(1126*u,1000)
        +up(22*v+25*S,m)-(118*S)/100;
  u64 P=up(t*100,314);
  u64 l=L+up(12*S,100);
  u64 main=up(P*(100*S+55*delta),100*S);
  u64 princ=up(U(l)*l*(100*S+112*delta),U(25)*m*100*S*S);
  u64 rem=3*S+up(18*delta,5)+up(S,50);
  u64 bound=main+princ+rem;
  // If a direct theta bound is smaller, choose it at this endpoint.
  if(h.d>=107 && ((h.d<=1350&&maxY<=4000000000000ULL)||
                (h.d<=900&&maxY<=10000000000000ULL)))
     bound=min(bound,3*S/2+up(350*S,m));
  return U(upper)*bound;
 }
};
static vector<Mod> mods;
static constexpr unsigned limit=10000000;
static void init(){
 vector<unsigned>phi(limit+1);vector<bool>sf(limit+1,true);
 for(unsigned i=0;i<=limit;i++)phi[i]=i;
 for(unsigned i=2;i<=limit;i++)if(phi[i]==i){
  for(unsigned j=i;j<=limit;j+=i)phi[j]-=phi[j]/i;
  if(i<=limit/i)for(unsigned j=i*i;j<=limit;j+=i*i)sf[j]=false;
 }
 mods.reserve(4100000);
 for(unsigned i=1;i<=limit;i+=2)if(sf[i]){
  auto b=logEnclosure(i);auto p=logEnclosure(phi[i]);
  mods.push_back({i,phi[i],u32(b.l),u32(b.h),u32(p.l)});
 }
}
// Every odd squarefree divisor of a nonzero n<=X is the product
// of a subset of the odd prime factors. Replace the kth such prime
// by the kth odd prime to bound each decreasing positive-part weight.
static u64 divisorCharge(U X,u64 b,u64 logb){
 vector<u64>D={1};U product=1;
 constexpr int primes[]={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79};
 bool done=false;
 for(u64 p:primes){
  if(p*product>X){done=true;break;}
  product*=p;int n=D.size();
  for(int j=0;j<n;++j)if(D[j]*p<=b)D.push_back(D[j]*p);
 }
 ensure(done,"primorial range");u64 cost=0;
 for(u64 d:D)cost+=logb-logEnclosure(d).l;
 return cost;
}
static u64 block(u64 a,u64 b,ostream&f){
 ensure(2950<=a&&a<b&&b<=limit,"cubic block");
 U A=U(a)*a*a,B=U(b)*b*b;
 u64 logb=logEnclosure(b).h,low=3*logb-logEnclosure(3).l,high=low+logEnclosure(2).h;
 Endpoint lo((A-1)/3,(B+2)/3,low),hi((2*A)/3,(2*B+2)/3,high);
 U E=0;int num=0;
 for(auto&h:mods){
  if(h.d>b)break;
  E+=(logb-h.low)*(lo.error(h)+hi.error(h));
  ++num;
 }
 u64 H=divisorCharge(B,b,logb);
 U pp=U(H)*(up(U(139)*S*hi.upper,100)+U(2)*b*high);
 U den=U(S)*S*A;
 // avoid multiplying by big scales until the range is checked
 ensure(E+pp<den,"coarse envelope");
 u64 e=up((E+pp)*100000,den);
 f<<a<<" "<<b<<" "<<num<<" "<<repr(E)<<" "<<repr(pp)<<" "<<repr(den)<<" "<<e<<"\n";
 return e;
}
int main(int argc,char**argv){
 try{
  ensure(argc==2,"usage far FILE");
  auto now=chrono::steady_clock::now();init();
  cout<<"odd squarefree "<<mods.size()<<endl;
  ofstream f(argv[1]);ensure(f.good(),"open");
  f<<"a b odd_sf spectral pp denominator ratio_100000\n";u64 peak=0,site=0,n=0,bad=0;
  for(u64 i=2950;i<limit;){
   u64 next=min<u64>(limit,i+(i<56000?i/500:i/80));
   u64 e=block(i,next,f);++n;
   if(e>peak)peak=e,site=i;
   if(e>=10600){++bad;if(bad<7)cout<<"unsettled "<<i<<" "<<next<<" "<<e<<endl;}
   if((n%500)==0)cout<<"z "<<next<<" largest "<<peak<<" at "<<site<<endl;
   i=next;
  }
  f.close();ensure(f.good(),"write");
  cout<<"blocks "<<n<<" largest "<<peak<<" at "<<site<<" unresolved "<<bad
      <<" time "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
  ensure(!bad,"unresolved blocks");cout<<"PASS analytic envelope"<<endl;
 }catch(exception&e){cerr<<e.what()<<endl;return 1;}
}
