"""Re-read the published thresholds, join the overlapping and clipped rows,
and compare both ends as exact integers. No binary floating-point operations.
"""
import json,ast,hashlib,sys,csv
from pathlib import Path
from combine import initial,combine,save,must,Q,S
D=Path(__file__).resolve().parent
sig='a8733e432a8d69e93ca8c53a4c3ba38a36b65b946a1f6e40e55da25533e7c582'
T=10**12
def readtarget():
 v=json.loads((D/'target.json').read_text())
 must(hashlib.sha256(v['statement'].encode()).hexdigest()==v['statement_sha256']==sig,'target')
 r=ast.literal_eval(v['statement'].split(':=')[1].split('∀')[0].strip())
 must(len(r)==31 and r[13][0]==64*T and r[14][0]==100*T,'table')
 return r
def direct(f,rows):
 h=initial(f)
 end=h['verified_through'];d={}
 for line in f.read_text().splitlines()[8:]:
  t=line.split()
  must(t[0:7:2]==['row','start','end','minus'] and t[9]=='at' and t[12]=='plus' and
    t[15]=='at' and t[18]=='segments' and t[20]=='refined' and len(t)==22,'layout',line)
  i=int(t[1]);a,b=map(int,[t[3],t[5]])
  must(i not in d and 0<=i<=13 and a==rows[i][0] and a<b==min(end,2*a),'direct endpoint',i)
  u=dict(start=a,end=b,segments=int(t[19]),refined=int(t[21]))
  for name,pos in [('minus',7),('plus',13)]:
   u[name]=list(map(int,[t[pos],t[pos+1],t[pos+3]]))+[t[pos+4]]
  d[i]=u
 must(sorted(d)==[i for i in range(14)if rows[i][0]<end],'absent rows')
 return d
def merge(x,y):
 must(x['end']==y['start'],'gap',x,y)
 z=dict(start=x['start'],end=y['end'],segments=x['segments']+y['segments'],refined=x['refined']+y['refined'])
 for name in ('minus','plus'):
  a,b=x[name],y[name]
  c=(a if a[0]>=b[0]else b)
  z[name]=[c[0],max(a[1],b[1]),c[2],c[3]]
 return z
def common(d,e):
 must((d['start'],d['end'])==(e['start'],e['end']),'interval')
 for k in ('minus','plus'):
  a,b=d[k],e[k]
  must(max(a[0],b[0])<=min(a[1],b[1]),'independent extrema',a,b)
def take(z,rows,i):
 a,l,u=rows[i]
 must((z['start'],z['end'])==(a,2*a) and 0<z['refined']<=z['segments'],'coverage',z)
 for k,t in [('minus',-l),('plus',u)]:
  b,c,w,s=z[k]
  must(0<b<=c<=t*(Q//100) and a<=w<=2*a and s in ['R','L'] and (s!='L'or w>a),'bounds',i,k,z)
 m,p=z['minus'],z['plus']
 return dict(row=i+1,start=a,end=2*a,required_min_100=l,required_max_100=u,
    inf_lower_Q=-m[1],inf_upper_Q=-m[0],sup_lower_Q=p[0],sup_upper_Q=p[1],min_site=m[2],
    min_side=m[3],max_site=p[2],max_side=p[3],segments=z['segments'],refined=z['refined'])
def root_pair(p,x):
 a=initial(p);b=initial(x)
 must(all(a[i]==b[i]for i in ('primes','higher_powers','verified_through')),'endpoint count')
 must(max(a['psi_lower'],b['psi_lower'])<=min(a['psi_upper'],b['psi_upper']),'endpoint psi')
def join_start(first,parts,end):
 prev=first;z=None
 for part,to in parts:
  h,y=combine(prev,part);save(h,y,to)
  prev=to/'end.txt'
  z=merge(z,y) if z is not None else y
 must(h['verified_through']==z['end']==end and initial(first)['verified_through']==z['start'],'chain')
 return prev,z
def report():
 rows=readtarget()
 paths=sorted((D/'production').glob('through-*.txt'),key=lambda p:int(p.stem.split('-')[1]))
 results={};hi=0
 for f in paths:
  h=initial(f);x=h['verified_through']
  must(f.name==f'through-{x}.txt'and 0<hi+1<=x<=128*T,'index')
  hi=x
  d=direct(f,rows)
  for i,z in d.items():
   if z['end']==2*z['start']:
    if i in results:must(results[i]==z,'changed completed row',i)
    results[i]=z
 start=D/'production'/f'through-{100*T}.txt'
 prefix=None
 if start.exists():prefix=direct(start,rows)[13]
 first=D/'production'/f'through-{64*T}.txt'
 parts=[(D/f'lead{n}/relative.txt',D/f'joinLead{n}')for n in 'AB']
 if first.exists()and all(p.exists()for p,_ in parts):
  anchor,pre=join_start(first,parts,100*T)
  if start.exists():
   root_pair(start,anchor);common(prefix,pre)
   print('PASS two computations of 64 to 100 trillion')
  start=anchor;prefix=pre
 if prefix is not None and (D/'riseA/relative.txt').exists():
  h,a=combine(start,D/'riseA/relative.txt');save(h,a,D/'joinA')
  must(h['verified_through']==128*T,'A')
  e=merge(prefix,a)
  if 13 in results:
   common(results[13],e)
   ref=initial(D/'production'/f'through-{128*T}.txt')
   must(all(h[k]==ref[k] for k in ('primes','higher_powers','verified_through')),'end counts')
   must(max(h['psi_lower'],ref['psi_lower'])<=min(h['psi_upper'],ref['psi_upper']),'final psi')
   print('PASS two computations of 64 to 128 trillion')
  results[13]=e
  prev=D/'joinA/end.txt';z=a
  for b in 'BCDEF':
   part=D/f'rise{b}/relative.txt'
   if not part.exists():break
   h,y=combine(prev,part);save(h,y,D/f'join{b}')
   prev=D/f'join{b}/end.txt'
   z=merge(z,y)
   if z['end']==200*T:
    results[14]=z;break
 if 14 in results:
  # All subsequent relative inputs are anchored on [200T,400T].
  tail=None
  for name in 'ABCDEFGHIJKL':
   path=D/f'add{name}/relative.txt'
   if not path.exists():break
   h,y=combine(prev,path);save(h,y,D/f'joinAdd{name}')
   prev=D/f'joinAdd{name}/end.txt'
   tail=merge(tail,y) if tail is not None else y
   if tail['end']==400*T:
    results[15]=tail;break
 if 15 in results:
  output17=None;starts=D/'joinAddF/end.txt'
  for k in range(12):
   r=D/'row17'/f'bin{k:02}/relative.txt'
   if not r.exists():break
   h,piece=combine(starts,r)
   must(piece['start']==(400+400*k//12)*T and piece['end']==(400+400*(k+1)//12)*T,'bounds',k)
   save(h,piece,D/f'joinNext{k:02}')
   starts=D/f'joinNext{k:02}/end.txt'
   output17=piece if output17 is None else merge(output17,piece)
   if k==11:results[16]=output17
 must(sorted(results)==list(range(len(results)))and results,'noncontiguous')
 output=[take(z,rows,i)for i,z in sorted(results.items())]
 with (D/'enclosures.csv').open('w')as f:
  wr=csv.DictWriter(f,fieldnames=output[0].keys());wr.writeheader();wr.writerows(output)
 for i,z in enumerate(output,1):
  print(i,z['start'],z['end'],'inf',z['inf_lower_Q'],z['inf_upper_Q'],'sup',z['sup_lower_Q'],z['sup_upper_Q'])
 print('PASS',len(output),'of',len(rows),'rows','scale',Q,'through',output[-1]['end'])
 if 'full15' in sys.argv:must(len(output)>=15,'unfinished')
 if 'full16' in sys.argv:must(len(output)>=16,'unfinished')
 if 'full17' in sys.argv:must(len(output)==17,'unfinished')
if __name__=='__main__':report()
