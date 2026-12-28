// Supplement to arithmetic progression theta counts. Explicit, integer-only
// ceiling for higher powers in each invertible class, including powers of two.
// Output uses millionths of sqrt x. OpenAI GPT-6 with Codex.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using N=std::uint64_t;
using namespace std;
static void check(bool b,const char*s){if(!b)throw runtime_error(s);}
static N root(N n){
 N l=0,r=4000000;
 while(r-l>1){N m=(l+r)/2;if(m*m<=n)l=m;else r=m;}
 check(l*l<=n && (l+1)*(l+1)>n,"integer root");return l;
}
static bool sf(unsigned q){for(unsigned j=2;j*j<=q;j++)if(q%(j*j)==0)return false;return true;}
struct Power {N x,w,s;};
int main(){
 const N first=8000000000,stop=10000000000000,change=4000000000000;
 N L=root(stop);
 vector<bool> composite(L+1);
 vector<Power> powers;
 for(N p=2;p<=L;p++)if(!composite[p]){
   if(p*p<=L)for(N j=p*p;j<=L;j+=p)composite[j]=true;
   for(N b=p*p;;){
     // log p < bit_width(p)*log 2 < bit_width(p)*0.693148.
     powers.push_back({b,693148u*bit_width(p),root(max(b,first))});
     if(b>stop/p)break;
     b*=p;
   }
 }
 sort(powers.begin(),powers.end(),[](Power a,Power b){return a.x<b.x;});
 check(powers.size()==230567,"power count");
 for(size_t i=1;i<powers.size();++i)check(powers[i-1].x<powers[i].x,"duplicate");
 cout<<"q,upper,phi,tail_ppm,x_at_ppm,class,powers_seen\n";
 for(unsigned q=107;q<=1350;q+=2)if(sf(q)){
   N top=q<=900?stop:change;
   vector<N> mass(q);
   vector<uint8_t> unit(q);
   int phi=0;
   for(unsigned i=0;i<q;i++)phi+=(unit[i]=(gcd(q,i)==1));
   N ppm=0,x=0,n=0;unsigned a=0;
   for(auto z:powers){
     if(z.x>top)break;
     ++n;
     unsigned b=z.x%q;
     if(!unit[b])continue;
     auto &v=mass[b];v+=z.w;
     if(v>ppm*z.s){ppm=(v+z.s-1)/z.s;a=b;x=max(z.x,first);}
   }
   check(ppm>8 && ppm<200000,"unexpected higher-power allowance");
   cout<<q<<','<<top<<','<<phi<<','<<ppm<<','<<x<<','<<a<<','<<n<<'\n';
 }
}
