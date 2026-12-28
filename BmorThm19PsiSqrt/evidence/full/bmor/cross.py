from pathlib import Path
import subprocess as sp,sys,math
r=Path(__file__).resolve().parent
v=r/'cross'
v.mkdir(exist_ok=True)
for j in range(7,14):
 x=10**j;ap=(r/'production'/f'through-{x}.dat')
 ps=r.parent/'buthe/production'/f'through-{x}.txt'
 if not (ap.exists() and ps.exists()):continue
 obj=sp.check_output([str(r/'project'),str(ap)]).decode();(v/f'AP{x}.txt').write_text(obj)
 u,*rest=obj.splitlines()
 def parse(t):return dict(zip(t.split()[::2],map(int,t.split()[1::2])))
 t=parse(u);b={z.split()[0]:int(z.split()[1])for z in ps.read_text().splitlines()[:8]}
 assert t['x']==b['verified_through']==x and t['primes']==b['primes'] and t['powers']==b['higher_powers']
 assert t['scale']==1<<56 and b['base']==1<<62
 assert len(rest)==103
 lo,hi=b['psi_lower'],b['psi_upper']
 w=0
 for k,row in enumerate(rest,3):
  q,c,l,h=map(int,row.split())
  assert q==k and c==sum(math.gcd(i,q)==1 for i in range(q))
  assert 0<l<=h
  w=max(w,h-l)
  lo,hi=max(lo,l*64),min(hi,h*64)
  assert lo<=hi
 print(x,t['primes'],t['powers'],103,'intersect',lo,hi,'scaled',2**62,'worst_width_scaled56',w)
