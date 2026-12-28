// Exact enumeration of sufficient inequalities for three GN45 questions.
// Only nonnegative integer arithmetic decides a pass. The ratios printed
// with decimal points are summaries, not tests. OpenAI GPT-6 with Codex.
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <gmp.h>
using U=uint32_t;
using L=uint64_t;
using W=__uint128_t;
using Table=std::vector<U>;
static constexpr U P=2013265921u;
static constexpr U G=31;
void check(bool h,const char*s){if(!h){fprintf(stderr,"FAIL %s\n",s);std::exit(2);}}
U mul(U a,U b){return L(a)*b%P;}
U power(U a,U e){
 U b=1;
 while(e){if(e&1)b=mul(b,a);a=mul(a,a);e>>=1;}return b;
}
void transform(Table& a,bool back){
 U n=a.size();check(n && !(n&(n-1)) && !((P-1)%n),"size");
 for(U i=1,j=0;i<n;i++){
  U u=n>>1;for(;j&u;u>>=1)j^=u;j^=u;
  if(i<j)std::swap(a[i],a[j]);
 }
 Table w(n/2);
 for(U sz=2;sz<=n;sz*=2){
  U root=power(G,(P-1)/sz);
  if(back)root=power(root,P-2);
  check(power(root,sz/2)==P-1,"root order");
  U half=sz/2;w[0]=1;
  for(U i=1;i<half;i++)w[i]=mul(w[i-1],root);
  for(U j=0;j<n;j+=sz)for(U i=0;i<half;i++){
   U x=a[j+i],y=mul(a[j+i+half],w[i]);
   a[j+i]=(x+y<P?x+y:x+y-P);a[j+i+half]=(x>=y?x-y:x+P-y);
  }
 }
 if(back){U z=power(n,P-2);for(auto&x:a)x=mul(x,z);}
}
bool prime_direct(U n){
 if(n<2)return false;
 for(U i=2;L(i)*i<=n;i++)if(n%i==0)return false;
 return true;
}
std::vector<unsigned char> prime;
U direct(U n,U m){
 U t=0;for(U i=3;i<n&&i<m;i+=2)t+=(prime[i]&&m-i<n&&prime[m-i]);return t;
}
U bits(U n){return 32U-__builtin_clz(n);}
struct Ratio{
 L num=0,den=1;U center=0,slot=0;
 void record(L a,L b,U n,U j=0){
  if(!center || W(a)*den<W(num)*b){num=a;den=b;center=n;slot=j;}
 }
 void show(const char*k){
  printf("%s %llu %llu %u %u %.9g\n",k,(unsigned long long)num,
     (unsigned long long)den,center,slot,double(num)/den);
 }
};
int main(int argc,char**argv){
 auto t0=std::chrono::steady_clock::now();
 check(argc==2||argc==3,"usage: grid log2_length [output]");
 unsigned lg=std::stoul(argv[1]);check(17<=lg&&lg<=27,"exponent");
 U N=1u<<lg;U stop=N-6*lg-2;
 check(prime_direct(P)&&N<P&&L(2)*P<=(1ull<<32),"prime and sizes");
 prime.assign(N,1);prime[0]=prime[1]=0;
 for(U i=2;i*i<N;i++)if(prime[i])for(U j=i*i;j<N;j+=i)prime[j]=0;
 prime[2]=0;
 Table data(N);
 U all=0;
 for(U i=0;i<N/2;i++)all+=(data[i]=prime[2*i+1]);
 transform(data,false);for(auto &x:data)x=mul(x,x);transform(data,true);
 L total=0;
 for(U i=0;i<N;i++){
  check(data[i]<=all,"coefficient bound");
  check((data[i]&1)==(i%2==0&&prime[i+1]),"diagonal parity");
  total+=data[i];
 }
 check(total==L(all)*all,"pair total");
 printf("length %u high %u oddprimes %u total %llu\n",N,stop,all,(unsigned long long)total);
 if(argc==3){
  auto f=std::fopen(argv[2],"wb");check(f&&fwrite(data.data(),sizeof(U),N,f)==N&&fclose(f)==0,"table");
 }
 U u=0;for(U i=3;i<65536;i+=2)u+=prime[i];
 Table small;for(U i=3;i<=6*lg;i+=2)if(prime[i])small.push_back(i);
 std::array<U,56> r{};
 std::array<U,6> fail{};
 U bad=0,count=0,comp=0,present=0;
 Ratio rr,dd,pop,density;
 mpz_t a,b;mpz_inits(a,b,NULL);
 for(U n=65536;n<=stop;n+=2){
   U k=bits(n),v=n/2-1,R=data[v];
   U flags=0;
   if(!R)flags|=1;
   if(W(u)*u*k>W(n)*n)flags|=2;
   if(W(4)*u*u*u*k>=W(18)*n*n*R)flags|=4;
   if(L(k)*k*R<n)flags|=8;
   density.record(L(k)*k*R,n,n);
   pop.record(L(n)*n,L(u)*u*k,n);
   if(n <= (1u<<20))dd.record(L(18)*n*n*R,L(4)*u*u*u*k,n);
   for(U i=0;i<=2*k;i++){
    U m=n-6*k+6*i;
    U c=data[m/2-1];
    if(m>n)for(U p:small){if(p>m-n)break;if(prime[m-p]){check(c>=2,"truncation");c-=2;}}
    if(n==65536||n==stop||(count%1000003==1&&i==k+4)){
      check(c==direct(n,m),"direct sample");comp++;
    }
    r[i]=c;
    if(!c)flags|=16;
   }
   check(R==r[k],"center");
   for(U i=1;i<2*k;i++){
    L m1=L(k)*r[i]*r[i],m2=L(4)*r[i-1]*r[i+1];
    if(m1<=m2)flags|=16;
    if(m2>0)rr.record(m1,m2,n,i);
   }
   mpz_ui_pow_ui(a,R,2*k);mpz_mul_2exp(a,a,k);mpz_mul_ui(a,a,2139);
   mpz_set_ui(b,10000);
   for(U i=1;i<=k;i++)mpz_mul_ui(b,b,L(r[k-i])*r[k+i]);
   if(mpz_cmp(a,b)<=0)flags|=32;
   if(flags){
     if(bad<20)printf("miss n=%u k=%u A=%u primes=%u flags=%u\n",n,k,R,u,flags);
     bad++;for(U j=0;j<6;j++)fail[j]+=bool(flags&(1u<<j));
   }
   present+=(R>0);
   count++;u+=prime[n+1];
   if(count%1000000==0){printf("through %u failures %u\n",n,bad);fflush(stdout);}
 }
 mpz_clears(a,b,NULL);
 rr.show("root");pop.show("disc1");dd.show("disc2_upto_1048576");density.show("rate");
 printf("centers %u represented %u direct %u failed %u flags %u %u %u %u %u %u\n",count,present,comp,bad,fail[0],fail[1],fail[2],fail[3],fail[4],fail[5]);
 check(count==(stop-65536)/2+1,"coverage");
 printf("finished %.3f s\n",std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count());
 return bad?1:0;
}
