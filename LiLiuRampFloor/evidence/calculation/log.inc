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
