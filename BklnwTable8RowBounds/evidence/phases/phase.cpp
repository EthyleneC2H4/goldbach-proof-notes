// Integer enclosure engine for ordinate boxes. No floating point operations.
// The vector for a positive ordinate g at t represents 2*exp(i*g*t)/g.
// It is updated by multiplication by exp(i*g*h). Each component is rounded
// down on the 2^-60 grid. Coefficient errors are reported in l1 units,
// bounding the Euclidean distance. Only the imaginary part enters the sum.
// Developed with OpenAI GPT-6 and Codex.
#include <algorithm>
#include <string>
#include <stdexcept>
#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;
using W=__int128_t;
using N=int64_t;
constexpr W S=W(1)<<60;
void valid(bool b){if(!b)throw runtime_error("invalid input or overflow");}
string decimal(W a){if(a<0)return "-"+decimal(-a);string s;do{s+=char('0'+a%10);a/=10;}while(a);reverse(s.begin(),s.end());return s;}
bool box(N x,N y){return x>=-S && x<=S && y>=-S && y<=S;}
int main(){
 try {
  N n,m;valid(bool(cin>>n>>m));valid(1<=n&&n<=(1<<22)&&1<=m&&m<=(1<<22));
  vector<W> v(m+1,0);
  W start=0,step=0;
  for(N j=0;j<n;++j){
    N a,b,c,d,r0,r1;valid(bool(cin>>a>>b>>c>>d>>r0>>r1));
    valid(0<=r0&&r0<=S&&0<=r1&&r1<=S&&box(a,b)&&box(c,d));
    start+=r0;step+=r1+2;
    // All four products fit in signed 128 bits. Multiplication by the
    // exact step preserves the existing Euclidean error. Using the
    // inexact step on (a,b)/S adds at most r1/S, as |a|+|b| <= S.
    for(N k=0;k<=m;++k){
      valid(W(abs(a))+abs(b)<=S);
      v[k]+=b;
      W A=W(a)*c-W(b)*d,B=W(a)*d+W(b)*c;
      a=N(A>>60);b=N(B>>60);
    }
  }
  string extra;valid(!(cin>>extra));
  W hi=0;N where=-1;
  for(N k=0;k<=m;++k){
    W test=(v[k]<0?-v[k]:v[k])+start+k*step;
    if(test>hi){hi=test;where=k;}
  }
  cout<<decimal(hi)<<" "<<where<<" "<<decimal(v[where])<<" "<<decimal(start)<<" "<<decimal(step)<<"\n";
 }catch(const exception&e){cerr<<e.what()<<"\n";return 1;}
}
