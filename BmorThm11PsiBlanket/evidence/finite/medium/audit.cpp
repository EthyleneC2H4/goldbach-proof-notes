// Test code paths separately. The exhaustive finite run itself does not use
// primesieve. In this audit we compare the 30-wheel with that external sieve.
#define main original_main
#include "range.cpp"
#undef main
#include <primesieve.hpp>
#include <random>
namespace middle{
static void test_vectors(){
 mt19937 rng(61825);
 vector<int>lens={1,2,3,14,15,16,17,28,29,30,31,32,33,359,360,361,
      12269,12345,262143,262144,262145,3145727,3145728};
 u64 tested=0,entries=0;
 for(int d:{30,31,32,33,37,63,64,65,101,119,180,307,1000,8191,9997,10000}){
  vector<u32> truth(d),real(d);
  for(int h:{14,15,16,29,30,31})for(int j:{-1,0,1})lens.push_back(2*h*d+j);
  for(int len:lens){
   int m=(len+1)/2;unsigned offset=rng()%d;
   for(int kind:{0,1}){
    for(int i=0;i<len;i++){
     primal[i]=kind==0?1:(rng()%11==3);truth[(offset+i)%d]+=primal[i];
    }
    primal[len]=0;
    for(int i=0;i<m;i++)pairs[i]=primal[i]+16*primal[i+m];
    memset(pairs.data()+m,0,16);
    nibble<15>(real.data(),pairs.data(),d,m,offset);
    ensure(real==truth,"independent nibble check");
    ++tested;entries+=len;
   }
  }
  lens.resize(23);
 }
 cout<<"bitstreams "<<tested<<" positions "<<entries<<" PASS\n";
}
static void auditOrd(int shard){
 assign(shard);init();
 vector<u64> primes;
 primesieve::generate_primes(u64(1303841),&primes);
 vector<pair<u64,u64>> E;
 for(u64 p:primes){
  if(p<=5)E.push_back({p,p});
  for(u64 u=p;u<=last/p;){u*=p;E.push_back({u,p});}
 }
 sort(E.begin(),E.end());
 ensure(E.size()==pp.size(),"independent power count");
 for(size_t j=0;j<E.size();j++)ensure(E[j].first==pp[j].n,"independent power event");
 cout<<"extra "<<E.size()<<" ok"<<endl;
 for(auto [a,b]:vector<pair<u64,u64>>{{91,1820391},{8000000000ULL,8001955123ULL},
    {last-3621031,last},{1234567891234ULL,1234567891567ULL}}){
  primes.clear();primesieve::generate_primes(a+1,b,&primes);
  u64 n=ordinary(a,b);
  ensure(n==primes.size(),"independent high prime count");
  for(auto&h:mods){
    vector<u32> counts(h.q);
    for(auto x:primes)counts[x%h.q]++;
    ensure(counts==h.counts,"independent class count");
  }
  cout<<"sample "<<a<<" "<<b<<" prime "<<n<<" moduli "<<mods.size()<<" ok"<<endl;
 }
}
}
int main(int argc,char**argv){
 if(argc==1)middle::test_vectors();else middle::auditOrd(atoi(argv[1]));
 cout<<"PASS"<<endl;
}
