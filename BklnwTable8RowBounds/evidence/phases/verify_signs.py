"""Independently certify the sign of Re xi(1/2 + it) at each dyadic endpoint.
No count, indexing, multiplicity, or zero oracle enters the sign proof.
"""
from gains import *
from time import monotonic
def xi(i,p=104):
 for prec in (p,160,240,360):
  ctx.prec=prec
  z=acb(arb(1)/2,arb(i)/base)
  t=z*(z-1)*z.zeta()*(z/2).gamma()*(-arb.pi().log()*z/2).exp()/2
  need(t.imag.contains(0),'nonreal',i,t)
  if t.real>0:return 1
  if t.real<0:return -1
 raise ValueError(('inconclusive',i))
def verify(n):
 start=monotonic()
 v=points(n);s=Path('xi');s.mkdir(exist_ok=True)
 for j in range(0,n,512):
  f=s/('%07d.txt'%(j+1));u=[]
  for k in v[j:j+512]:
   a=xi(k);b=xi(k+1)
   need(a*b==-1,'crossing',k,a,b)
   u.append(f'{k} {a} {b}\n')
  prior=Path('signs')/f.name
  if prior.exists():
   old=prior.read_text().splitlines()
   need(len(old)==len(u)and all(int(a.split()[1])==-int(b.split()[1]) and a.split()[0]==b.split()[0] for a,b in zip(old,u)),'previous gamma form')
  f.write_text(''.join(u))
  print('verified',j+len(u),'time',round(monotonic()-start,2),flush=True)
 print('PASS',n)
if __name__=='__main__':verify(int(sys.argv[1]))
