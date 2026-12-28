// Direct integer enclosure of the original short-divisor sum on the
// initial even targets. It also checks the long-divisor companion using
// the identity sum_{d|m} mu(d)log(z/d) = Lambda(m), m>1.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using u32=uint32_t;using u64=uint64_t;using i64=int64_t;using I=__int128_t;using U=__uint128_t;
constexpr int frac=22;constexpr u64 S=1ULL<<frac;
constexpr u64 last=1000000000000ULL;
static void ensure(bool b,const char*s){if(!b)throw runtime_error(s);}
#include "log.inc"
int main(int argc,char**argv){
 int cap=argc>1?atoi(argv[1]):6144;
 ensure(cap>=128&&cap<=1000000,"bad cap");
 vector<bool> p(cap+1,true);p[0]=p[1]=false;
 vector<Bound> values(cap+1);
 vector<int>pr;vector<int>mu(cap+1,1);
 for(int j=2;j<=cap;++j){
  values[j]=logEnclosure(j);
  if(p[j]){
   pr.push_back(j);
   for(int v=j;v<=cap;v+=j)mu[v]=-mu[v];
   if(j<=cap/j){
    for(int v=j*j;v<=cap;v+=j)p[v]=false;
    for(int v=j*j;v<=cap;v+=j*j)mu[v]=0;
   }
  }
 }
 vector<i64>A(cap+1),left(cap+1),right(cap+1);
 i64 lower=INT64_MAX,lowerT=INT64_MAX;
 int idx=0,idxT=0,d=1,steps=0;
 for(int n=128;n<=cap;n+=2){
  while(d*d*d<=n){
   if(mu[d]!=0){
    i64 a=mu[d],l=-3*a*i64(a==1?values[d].h:values[d].l),
         h=-3*a*i64(a==1?values[d].l:values[d].h);
    for(int v=d;v<=cap;v+=d){A[v]+=a;left[v]+=l;right[v]+=h;}
   }
   ++d;
  }
  I Hlo=0,Hhi=0,main=0;
  for(auto j=lower_bound(pr.begin(),pr.end(),(n+2)/3);j!=pr.end()&&*j<=2*n/3;++j){
   int a=*j,b=n-a;
   i64 l=A[b]*i64(A[b]>=0?values[n].l:values[n].h)+left[b],
       u=A[b]*i64(A[b]>=0?values[n].h:values[n].l)+right[b];
   Hlo+=I(l)*(l>=0?values[a].l:values[a].h);
   Hhi+=I(u)*(u>=0?values[a].h:values[a].l);
   if(p[b])main+=I(3)*values[a].l*values[b].l;
  }
  I t=I(n)*S*S;ensure(Hhi>=Hlo&&Hlo>=t&&main+t>Hhi,"inequality violated");
  i64 gap=1000000*(Hlo-t)/t,gapT=1000000*(main+t-Hhi)/t;
  if(gap<lower)lower=gap,idx=n;
  if(gapT<lowerT)lowerT=gapT,idxT=n;
  ++steps;
 }
 cout<<"PASS even 128 to "<<cap<<" steps "<<steps<<" floor_gap_ppm "<<lower<<" n "<<idx
     <<" tail_gap_ppm "<<lowerT<<" n "<<idxT<<endl;
}
