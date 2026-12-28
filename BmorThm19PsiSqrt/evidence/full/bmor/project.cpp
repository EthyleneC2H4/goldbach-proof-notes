// Audit the complete prefix array using the decomposition of psi over each
// modulus. This reader uses the same C++ ABI as full.cpp.
#include "projection-abi.inc"
int main(int argc,char**argv){
 try{
  require(argc==2,"usage: project ARCHIVE.dat");
  ifstream in(argv[1],ios::binary);Status s{};
  in.read((char*)&s,sizeof s);
  require(in.good()&&s.version==magic&&bottom<s.x&&s.x<=limit,"bad status");
  require(s.checks==2*3372*s.blocks,"wrong count of inequalities");
  cout<<"x "<<s.x<<" scale "<<fmt(unit)<<" primes "<<s.pi<<" powers "<<s.powers<<'\n';
  for(int q=3;q<=105;q++){
   Range total;int count=0;
   require(s.worst[q].q==q&&s.worst[q].millionths<=1745000,"large AP discrepancy");
   for(int r=0;r<q;r++){
    auto v=s.prefix[cell(q,r)];
    if(gcd(q,r)==1){
     require(v.lo>=0&&v.lo<=v.hi,"invalid interval");
     total.add(v);++count;
    }else require(v.lo==0&&v.hi==0,"nonzero unused cell");
   }
   // Remaining jumps are exactly the powers of primes dividing q.
   for(int p=2;p<=q;p++)if(q%p==0){
    bool prime=true;
    for(int z=2;z*z<=p;z++)if(p%z==0)prime=false;
    if(prime){
     for(n64 pw=p;pw<=s.x;){
      total.add(logarithm(p));
      if(pw>s.x/p)break;
      pw*=p;
     }
    }
   }
   cout<<q<<" "<<count<<" "<<fmt(total.lo)<<" "<<fmt(total.hi)<<'\n';
  }
 }catch(exception& e){cerr<<"error: "<<e.what()<<endl;return 1;}
 return 0;
}
