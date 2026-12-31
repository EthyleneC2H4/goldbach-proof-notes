"""Test divisibility-sieve bounds by intersecting every independent projection
as integers. Input paths are relative to the evidence directory.
"""
from pathlib import Path
from math import gcd, isqrt
import csv,sys,hashlib,json
D=Path(__file__).resolve().parent
R=D.parent
S=2**70
def require(ok,*why):
 if not ok:raise ValueError(why)
def pairs(t):
 s=t.split()
 require(len(s)%2==0 and len(set(s[::2]))==len(s)//2,t)
 return {k:int(v)for k,v in zip(s[::2],s[1::2])if k!='seconds'}
def readlog(path):
 out={}
 for t in path.read_text().splitlines():
  if not t.strip():continue
  u=pairs(t)
  x=u['x']
  require(x not in out and u['base']==S and 0<u['theta_l']<=u['theta_h']<u['psi_l']<=u['psi_h'],x)
  out[x]=u
 return out
def anchors():
 run=readlog(D/'common.log')
 require(set(run)=={10**j for j in range(6,14)}|{13*10**8,8*10**9,17*10**11},'common')
 trial=readlog(D/'trial.log')
 require(set(trial)=={x for x in run if x<=10**10} and all(trial[x]==run[x] for x in trial),'audit')
 if (D/'anchors.log').is_file():run.update(readlog(D/'anchors.log'))
 return run
def fun():
 run=anchors();results=[]
 high=0
 for x,r in sorted(run.items()):
  pi=r['pi'];pp=r['powers']
  keys=[];projs=0
  lo=r['psi_l'];hi=r['psi_h']
  def join(l,h,scale):
   nonlocal lo,hi,projs
   require(0<l<=h and S%scale==0,'scale',x,l,h)
   lo=max(lo,l*(S//scale));hi=min(hi,h*(S//scale));projs+=1
   require(lo<=hi,'disjoint psi',x,keys,lo,hi)
  if x==10**6:
   require(pi==78498 and pp==236 and r['prime_sqrt']==168,x)
   keys.append('base')
  for prefix in ('bmor/cross/AP','stronger/small/P'):
   p=R/(prefix+str(x)+'.txt')
   if not p.exists():continue
   keys.append(prefix)
   head,*lines=p.read_text().splitlines();t=pairs(head)
   require(t==dict(x=x,scale=2**56,primes=pi,powers=pp) and len(lines)==103,x,p)
   for q,l in enumerate(lines,3):
    j,c,a,b=map(int,l.split())
    require(q==j and c==sum(gcd(k,q)==1 for k in range(q)),x,j)
    join(a,b,t['scale'])
  short=f'through-{x}.txt'
  for folder in ('production','cross-early','cross-medium','joinLeadA','joinLeadB','joinA','joinB','joinC',*('joinAdd'+ch for ch in 'ABCDEF'),*(f'joinNext{j:02}'for j in range(12))):
   p=R/'buthe'/folder/('end.txt' if folder.startswith('join')else short)
   if not p.exists():continue
   u=dict((k,int(v))for k,v in map(str.split,p.read_text().splitlines()[:8]))
   if u['verified_through']!=x:
    require(folder.startswith('join'),p);continue
   keys.append('buthe/'+folder)
   require(u['primes']==pi and u['higher_powers']==pp and u['base']==2**62,x,u)
   join(u['psi_lower'],u['psi_upper'],u['base'])
  p=R/'ramp/ap/work'/short
  if p.exists():
   t=pairs(p.read_text().splitlines()[0])
   require(t['through']==x and t['primes']==pi,x,p)
   keys.append('ramp/AP-pi')
  if x in (8*10**9,17*10**11):
   sec='stronger' if x==8*10**9 else 'medium'
   folder=R/sec/'audit-final'
   if not folder.is_dir():folder=R/sec/'audit-0-1'
   if not folder.is_dir():folder=R/sec/'audit-0'
   seen=set()
   with (folder/'totals.csv').open() as f:
    for row in csv.DictReader(f):
     q=int(row['q']);require(q not in seen,'dup')
     seen.add(q)
     join(int(row['psi_lower_scaled_20']),int(row['psi_upper_scaled_20']),2**20)
   require((seen==set(range(106,10001))if folder.name=='audit-final'else len(seen)==(5270 if folder.name=='audit-0-1'else 627)),x)
   keys.append(f'{sec}-{len(seen)}')
  if x<=10**13:require(keys and (projs>0 or x==10**6),x)
  elif projs==0:
   print('pending independent direct check',x)
   continue
  else:high+=1
  results.append(dict(x=x,pi=pi,powers=pp,projections=projs,intersection_lower_70=lo,intersection_upper_70=hi,inputs=keys))
  print('PASS',x,'pi',pi,'higher powers',pp,'psi projections',projs,*keys)
 if 'full' in sys.argv:require({10**14,128*10**12,200*10**12}.issubset({j['x']for j in results}),'missing high anchor')
 if 'extended' in sys.argv:require({a*10**12 for a in [100,128,200,244,284,320,352,380,400]}.issubset({j['x']for j in results}),'extended anchors')
 if 'seventeenth' in sys.argv:
  require({(400+400*k//12)*10**12 for k in range(1,13)}.issubset({j['x']for j in results}),'row 17')
 (D/'intersections.json').write_text(json.dumps(results,indent=1)+'\n')
 print('PASS points',len(results),'intersections',sum(row['projections']for row in results))
if __name__=='__main__':fun()
