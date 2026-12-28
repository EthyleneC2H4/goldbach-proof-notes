// Integer enclosures of the conditional sieve integrals for G010.
// Li (2026), Lemma 2.1 and eq. (12). Lichtman (2309.08522), (6.7)-(6.10).
// This numerical test does not supply the prime-distribution estimates.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
using Z=int64_t;
using W=__int128_t;
using namespace std;
constexpr Z P=1000000000000LL, M=100000, eps=P/10000, a=P*9/100, w=P*6/100;
constexpr Z c=P*13/100, endR=P*139/1000, b=50*P/309;
constexpr Z z=P*7/32;
Z down(W x,Z y){assert(x>=0&&y>0);W v=x/y;assert(v<(W(1)<<62));return Z(v);}
Z up(W x,Z y){return down(x+y-1,y);}
Z mulL(Z x,Z y){return down(W(x)*y,P);}
Z mulU(Z x,Z y){return up(W(x)*y,P);}
Z divL(Z x,Z y){return down(W(x)*P,y);}
Z divU(Z x,Z y){return up(W(x)*P,y);}
struct Cell { Z l,h;
  Z low() const {return divL(2*(h-l),h+l);}
  Z high() const {return (divU(h-l,h)+divU(h-l,l)+1)/2;}
  Z sqhi() const {return divU(divU(h-l,h),l);}
  Z sqlo() const {return divL(divL(h-l,h),l);}
};
Cell add(Cell x,Cell y){return {x.l+y.l,x.h+y.h};}
// Lower bounds for the available level throughout each box.
Z one(Cell x){
 return min({(P+x.l)/2,(32*P-34*x.h)/39,(2*P-z-3*x.h)/2});
}
Z greedy(Z last){
 // First two factors are < .162, hence 1-2t_2 > .676.
 return min((132*P-68*last)/214,(5*P-z-3*last)/8);
}
Z support(Cell t,Z last){
 // Either the direct t branch applies or the small-last-factor case does.
 Z g=greedy(last);
 return max(one(t),g)-eps;
}
Z tri(Cell t,Cell r,Cell v){
 Z d=max(support(t,v.h),one(add(t,r))-eps);
 Z h=one(add(t,v))-eps;
 if(h>=t.h+2*r.h+v.h+eps) d=max(d,h);
 h=one(add(r,v))-eps;
 if(h>=2*t.h+r.h+v.h+eps) d=max(d,h);
 assert(d>t.h+r.h+2*v.h);
 return d;
}
// U(x)=2 exp(-gamma) F(x), L(x)=2 exp(-gamma) f(x).
// The nonnegative numerators xU and xL are nondecreasing. On every
// mesh interval use their endpoint bounds and the opposite denominator.
// Both delay equations have unit lag, so all right endpoints are known.
vector<Z> U,L;
void profiles(){
 U.resize(8*M+1);L.resize(8*M+1);
 vector<Z> upper(8*M+1,4*P),lower(8*M+1);
 for(Z i=2*M;i<8*M;++i){
  Z j=i-M;
  upper[i+1]=upper[i]+up(lower[j+1],j);
  lower[i+1]=lower[i]+down(upper[j],j+1);
 }
 // Also enclose the entire profile between a grid node and any
 // larger argument up to 8, without assuming profile monotonicity.
 Z u=0,l=100*P;
 for(Z i=8*M;i>=M;--i){
  u=max(u,up(W(upper[min(i+1,8*M)])*M,i));
  l=min(l,down(W(lower[i])*M,min(i+1,8*M)));
  U[i]=u; L[i]=l;
 }
}
Z indexOf(Z x,Z y){assert(x>0&&x<=8*y);return down(W(x)*M,y);}
Z F(Z x,Z y){Z i=indexOf(x,y); assert(i>=M);return U[i];}
Z f(Z x,Z y){Z i=indexOf(x,y);return i<=2*M ? 0:L[i];}
int main(int argc,char**argv){
 profiles();
 int n=argc>1?atoi(argv[1]):10000;
 assert(n>=1000&&n<=100000&&n%1000==0&&P%n==0);
 Z step=P/n;
 Z plus1=0,minus2=0,plus3=0,minusTail=0,boxes=0;
 for(Z ti=a;ti<=b;ti+=step){
  Cell t{ti,min(ti+step,b+1)},tn{ti,min(ti+step,b)};
  assert(t.h<162*P/1000&&2*t.h<support(t,a));
  plus1+=mulU(t.high(),divU(F(support(t,a)-t.h,a),a));
  for(Z ri=a;ri<t.h&&ri<endR;ri+=step){
   Cell r{ri,ri+step};
   // Negative terms use a subset of the triangle. On a full
   // diagonal box the log-measure is half that of the square.
   bool diag=ti==ri;
   Z neg=diag?mulL(tn.low(),tn.low())/2:mulL(tn.low(),r.low());
   if(ri>=c){
    Z d=one(t)-eps;
    assert(d>t.h+3*r.h);
    Z s=f(d-t.h-r.h,r.h);
    minusTail+=mulL(neg,divL(s,r.h));
    continue;
   }
   Z d=max(support(t,w),one(add(t,r))-eps);
   assert(d>t.h+2*r.h && d>t.h+r.h+2*w);
   minus2+=mulL(neg,divL(f(d-t.h-r.h,w),w));
   Z pos=diag?(mulU(t.high(),t.high())+1)/2:mulU(t.high(),r.high());
   Z inner=0;
   for(Z vi=w;vi<r.h;vi+=step){
    Cell v{vi,vi+step};
    Z e=tri(t,r,v);
    inner+=mulU(v.sqhi(),F(e-t.h-r.h-v.h,v.h));
    ++boxes;
   }
   plus3+=mulU(pos,inner);
  }
 }
 Z total=plus1-minus2+plus3-minusTail;
 printf("mesh %d profile %lld boxes %lld\n",n,(long long)M,(long long)boxes);
 printf("scale %lld single_up %lld pair_lo %lld triple_up %lld tail_lo %lld cost_up %lld\n",
  (long long)P,(long long)plus1,(long long)minus2,(long long)plus3,(long long)minusTail,(long long)total);
 bool ok=W(total)*750000000000LL<W(4456410524533LL)*P;
 printf("%s\n",ok?"WITHIN CONDITIONAL BUDGET":"NOT CERTIFIED");
 return ok?0:1;
}
