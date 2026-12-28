// Independent check of a Goldbach count table and the GN45 conclusions.
// Compare two forward split-in-frequency transforms in a second field.
// For each center, evaluate the actual integer recurrence. OpenAI GPT-6 / Codex.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <vector>
#include <gmp.h>
using word=std::uint32_t;
using big=std::uint64_t;
using wide=__uint128_t;
constexpr big q=2281701377ull;
void require(bool yes,const char* msg,word i=0){
 if(!yes){fprintf(stderr,"invalid %s at %u\n",msg,i);std::exit(2);}
}
word raised(big x,word n){
 if(!n)return 1;
 big v=raised(x*x%q,n>>1);
 return ((n&1)?v*x:v)%q;
}
using Arr=std::vector<word>;
void spectrum(Arr& a){
 word n=a.size();
 require((q-1)%n==0,"field");
 for(word h=n/2;h;h/=2){
  big w=raised(3,(q-1)/(2*h));
  require(raised(w,h)==q-1,"order",h);
  for(word i=0;i<n;i+=2*h){
   big z=1;
   for(word j=i;j<i+h;j++){
    big u=a[j],v=a[j+h],d=u>=v?u-v:q+u-v;
    a[j]=(u+v>=q)?u+v-q:u+v;a[j+h]=d*z%q;
    z=z*w%q;
   }
  }
 }
}
Arr input(const char* path,word n){
 auto p=fopen(path,"rb");require(p,"open");Arr a(n);
 require(fread(a.data(),sizeof(word),n,p)==n && fgetc(p)==EOF && !ferror(p),"size");
 fclose(p);return a;
}
int main(int argc,char**argv){
 require(argc==3,"usage: verify length_exponent table");
 word L=std::stoul(argv[1]);require(17<=L && L<=27,"length");
 word n=1u<<L;
 for(big i=2;i*i<=q;i++)require(q%i!=0,"modulus");
 std::vector<bool> odd(n/2,true);odd[0]=false;
 for(word i=1;(2*i+1)*(2*i+1)<n;++i)if(odd[i]){
   word p=2*i+1;
   for(word j=(p*p-1)/2;j<n/2;j+=p)odd[j]=false;
 }
 auto pi=std::count(odd.begin(),odd.end(),true);
 {
  Arr s(n),v=input(argv[2],n);
  for(word i=0;i<n/2;i++)s[i]=odd[i];
  require(*std::max_element(v.begin(),v.end())<=n/2,"coefficients");
  spectrum(v);spectrum(s);
  for(word i=0;i<n;i++)require(v[i]==big(s[i])*s[i]%q,"evaluation",i);
  printf("PASS all %u evaluations mod %llu, odd primes %lld\n",n,(unsigned long long)q,(long long)pi);
  fflush(stdout);
 }
 auto data=input(argv[2],n);
 word last=n-6*L-2,checked=0,primes=0;
 std::array<word,60> a{};
 std::array<big,30> weights{};
 std::vector<word> low;
 for(word i=1;i<=3*L;i++)if(odd[i])low.push_back(2*i+1);
 mpz_t prev,curr,term,product,bound;
 mpz_inits(prev,curr,term,product,bound,NULL);
 for(word m=2;m<=last;m+=2){
  primes+=odd[m/2-1];
  if(m<65536)continue;
  word k=1;for(word a=m;a>=2;a/=2)++k;
  for(word i=0;i<=2*k;i++){
   word t=m-6*k+6*i;
   word r=data[t/2-1];
   if(i>k){
    word loss=0;
    for(word p:low)if(t-p>=m)loss+=odd[(t-p-1)/2];
    require(r>=2*loss,"endpoints",m);r-=2*loss;
   }
   require(r>0,"nonempty",m);a[i]=r;
   if(i>=2)require(big(a[i-1])*a[i-1]*k>4ull*a[i]*a[i-2],"root",m);
  }
  word r=a[k];
  require(big(k)*k*r>=m,"rate",m);
  require(wide(primes)*primes*k<=wide(m)*m,"disc radius",m);
  require(wide(4)*k*primes*primes*primes<wide(18)*r*m*m,"disc margin",m);
  mpz_set_ui(product,1);
  for(word j=k;j>0;j--){
    weights[j]=big(a[k-j])*a[k+j];
    mpz_mul_ui(product,product,weights[j]);
  }
  mpz_set_ui(prev,1);mpz_set_ui(curr,r);
  for(word i=2;i<=2*k;++i){
    mpz_mul_ui(term,prev,weights[i/2]);
    mpz_addmul_ui(term,curr,r);
    mpz_swap(prev,curr);mpz_swap(curr,term);
  }
  mpz_mul_2exp(bound,product,k);
  require(mpz_cmp(curr,bound)>0,"strict actual ladder",m);
  mpz_ui_pow_ui(bound,r,2*k);mpz_mul_2exp(bound,bound,k);mpz_mul_ui(bound,bound,2139);
  mpz_mul_ui(product,product,10000);
  require(mpz_cmp(bound,product)>0,"cubic test",m);
  checked++;
  if(!(checked%2000000)){printf("checked %u centers through %u\n",checked,m);fflush(stdout);}
 }
 mpz_clears(prev,curr,term,product,bound,NULL);
 require(checked==(last-65536)/2+1,"coverage");
 printf("PASS all %u even centers [65536,%u], direct ladder recurrence and all six tests\n",checked,last);
}
