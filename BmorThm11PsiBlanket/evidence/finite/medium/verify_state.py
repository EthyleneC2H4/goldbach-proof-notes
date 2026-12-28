"""Audit all final units, fill omitted prime-power jumps, then compare the
independent projections to all divisors through 105 and Buethe's total.
Use native little-endian Record ABI as in range.cpp for the dump. Only the
summary reports and integer projection totals are portable.
"""
from array import array
from fractions import Fraction
import math,struct,hashlib,functools,sys,os,csv,json
from pathlib import Path
D=Path(__file__).resolve().parent
first=8000000000;last=1700000000000;S=2**20
def need(test,why):
 if not test:raise ValueError(why)
@functools.lru_cache(None)
def factors(n):
 v=[];p=2
 while p*p<=n:
  if n%p==0:
   v.append(p)
   while n%p==0:n//=p
  p+=1
 if n>1:v.append(n)
 return v
def phi(n):
 ans=n
 for p in factors(n):ans=ans//p*(p-1)
 return ans
def lnpart(a,b):
 t=Fraction(a,b)
 # error of the truncated series is at most 9/(4*33*3^33)
 v=2*sum(t**i/i for i in range(1,32,2))
 return v,v+Fraction(9,4*33*3**33)
@functools.lru_cache(None)
def log(p):
 k=p.bit_length()-1;m=2**k
 l0,h0=lnpart(1,3);l,h=lnpart(p-m,p+m)
 return math.floor(S*(k*l0+l)), math.ceil(S*(k*h0+h))
def assign():
 group={}
 for small in (True,False):
  Q=[q for q in range(106,10001) if (phi(q)<384)==small]
  tt={q//math.gcd(q,30)for q in Q}
  mm=sorted(k for k in tt if not any(j in tt for j in range(2*k,10001,k)))
  chosen={}
  for j,m in enumerate(mm):
   for d in range(1,math.isqrt(m)+1):
    if m%d:continue
    for k in (d,m//d):chosen.setdefault(k,(m,0 if small else j%2+1))
  for q in Q:group[q]=chosen[q//math.gcd(q,30)]
 return group
def grid(i):
 stops=[10**6,10**7,10**8,10**9,first,10**10,10**11,10**12,last]
 a=j=0;st=set();segments=0
 while a<last:
  w=(30000000 if i else 2000000)if a<first else a//(176 if i else 2304)
  b=min(a+w,stops[j]);need(a<b,(a,b))
  if a>=first:st.add((a,b))
  segments+=1
  a=b
  if a==stops[j]:j+=1
 return st,segments
def read_summary(s):
 p=s.split();return {a:int(b) for a,b in zip(p[::2],p[1::2])}
def read(f,pattern):
 n=struct.calcsize(pattern);x=f.read(n);need(len(x)==n,'truncated')
 return struct.unpack(pattern,x)
def verify(shards):
 need(sys.byteorder=='little'and array('Q').itemsize==8,'ABI')
 group=assign();seen=set();full={};coverage={};cnt=ch=tc=0;peak=(0,0);sizes=[]
 totals=[]
 out=D/('audit-final' if len(shards)==3 else 'audit-'+'-'.join(str(i)for i in shards))
 out.mkdir(exist_ok=True)
 for i in shards:
  slots=0;edges,segments=grid(i)
  p=D/f'all{i}';a=p/f'through-{last}.txt'
  lines=a.read_text().splitlines();hdr=read_summary(lines[0])
  with (p/'resume.dat').open('rb')as f:
   version,end,pi,pp,blocks,active,tests,idn,nn=read(f,'<7Q2I')
   wa,wb,wq,wr,wd,wpeak=read(f,'<QQiiiI')
   need(version==0x42524d3236313237 and idn==i and end==last,'header')
   need(active==len(edges) and blocks==segments,'grid')
   need(hdr==dict(shard=i,through=last,primes=pi,higher_powers=pp,segments=blocks,active=active,checks=tests,moduli=nn),'header mismatch')
   need(pi==62680547806 and pp==102106,'counts')
   need(nn==len(lines)-1,'moduli')
   pm=0
   for line in lines[1:]:
    z=read_summary(line);q=z['q'];m=phi(q)
    need(q not in seen and 106<=q<=10000 and group[q]==(z['d'],i),('group',q));seen.add(q)
    need(z['phi']==m and z['upper_millionths']<1000000 and z['upper_millionths']>0,q)
    need((z['a'],z['b'])in edges and math.gcd(z['residue'],q)==1 and 0<=z['residue']<q and z['direction']in(-1,1),q)
    bound=z['upper_millionths'];pm=max(pm,bound);peak=max(peak,(bound,q))
    need(read(f,'<i')==(q,),q);need(read(f,'<QQiiiI')==(z['a'],z['b'],q,z['residue'],z['direction'],bound),q)
    vv=array('Q');vv.fromfile(f,2*m)
    lo=[0]*q;hi=[0]*q
    itr=iter(vv);c=0
    for r in range(1,q):
     if math.gcd(q,r)==1:
      lo[r],hi[r]=next(itr),next(itr);c+=1
      if not 0<lo[r]<=hi[r]<=30*S*(1+last//q):raise ValueError(('bad bounds',q,r))
    need(c==m,('totient',q));slots+=c
    for pr in factors(q):
     L,H=log(pr);pw=pr
     while pw<=last:
      lo[pw%q]+=L;hi[pw%q]+=H
      pw*=pr
    for d in range(1,106):
     if q%d:continue
     ranges=full.setdefault(d,[[0,2**100]for k in range(d)])
     coverage[d]=coverage.get(d,0)+1;tc+=d
     for r in range(d):
      lower=sum(lo[r::d]);upper=sum(hi[r::d])
      ll=max(lower,ranges[r][0]);hh=min(upper,ranges[r][1])
      if ll>hh:raise ValueError(('projection conflict',i,q,d,r,ll,hh))
      ranges[r]=[ll,hh]
      if d==1:totals.append([q,i,m,lower,upper])
   need(not f.read(1),'trailing bytes')
   need(pm==wpeak and tests==2*slots*active,'totals');ch+=tests;cnt+=slots
  sizes.append(hdr);print('shard',i,'PASS units',slots,'checks',tests,'largest ppm',pm,flush=True)
 if len(shards)==3:
  need(seen==set(range(106,10001)) and cnt==30394112,'missing residue classes')
  need(set(coverage)==set(range(1,106)),'coverage')
  need(all(v==(10000//d-105//d)for d,v in coverage.items()),'wrong number of comparisons')
 psi=D.parent/'buthe/cross-medium'/f'through-{last}.txt'
 compare=None
 if psi.exists():
  b=dict(row.split()for row in psi.read_text().splitlines()[:8])
  need(int(b['primes'])==pi and int(b['higher_powers'])==pp,'independent count')
  lo,hi=full[1][0];l=max(lo*2**42,int(b['psi_lower']));h=min(hi*2**42,int(b['psi_upper']))
  need(l<=h,'independent total')
  compare=[l,h];print('independent sum at 2^62',l,h)
 if len(shards)==3:need(compare,'run Buethe total first')
 with (out/'totals.csv').open('w')as z:
  x=csv.writer(z);x.writerow(['q','shard','phi','psi_lower_scaled_20','psi_upper_scaled_20']);x.writerows(sorted(totals))
 row=dict(shards=sizes,moduli=len(seen),units=cnt,comparisons=ch,worst_ppm=peak[0],mod_at_worst=peak[1],projection_cells=tc,projection_count=coverage,intervals=full,total_scaled62=compare)
 (out/'projection.json').write_text(json.dumps(row,separators=(',',':'))+'\n')
 print('PASS',len(seen),cnt,ch,peak,'projection cells',tc)
if __name__=='__main__':verify(list(map(int,sys.argv[1:])) or [0,1,2])
