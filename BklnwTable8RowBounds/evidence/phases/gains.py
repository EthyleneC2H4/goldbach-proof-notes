from flint import arb,acb,ctx
from pathlib import Path
import subprocess as sp
from fractions import Fraction as F
import json,sys,math,hashlib
ctx.prec=112;ctx.threads=1
base=2**32
S=2**60
def need(b,*why):
 if not b:raise ValueError(why)
def points(n):
 out=[]
 for i in range(1,n+1,512):
  r=list(map(int,(Path('ordinates')/('%07d.txt'%i)).read_text().split()))
  need(len(r)==512,i)
  out+=r
 need(14*base<out[0]and all(a+1<b for a,b in zip(out,out[1:])),'order')
 return out[:n]
def box(i):
 return arb(2*i+1,1)/(2*base)
def component(y):
 y*=S
 a=int(y.mid().floor().unique_fmpz())
 r=int(abs(y-a).upper().ceil().unique_fmpz())+1
 need(a-r<y<a+r,(y,a,r))
 return a,r
def pair(g):
 a,i=component(g.real);b,j=component(g.imag)
 return a,b,i+j
def rational(y):return arb(y.numerator)/y.denominator
def floor(y):return int(y.lower().floor().unique_fmpz())
def ceil(y):return int(y.upper().ceil().unique_fmpz())
def solve(n,m,left,right,lam,fmt='./phase'):
 a=F(left);b=F(right);d=(b-a)/m
 need(40<a<b<51,'interval')
 order=points(n)
 folder=Path('grid');folder.mkdir(exist_ok=True)
 job=folder/(str(n)+'-'+str(left)+'-'+str(right))
 data=Path(str(job)+'.txt')
 print('start',n,m,a,b,lam,flush=True)
 A=rational(a);H=rational(d);total=arb(0);curvature=0
 with data.open('w')as f:
  print(n,m,file=f)
  for i in order:
   g=box(i)
   need(g.contains(arb(i)/base)and g.contains(arb(i+1)/base),'radius')
   total+=2/g-2/(g*g)-arb(4)/(lam-1)
   curvature+=2*(i+1)
   z0=acb(0,g*A).exp()*2/g
   z1=acb(0,g*H).exp()
   a0,b0,r0=pair(z0);a1,b1,r1=pair(z1)
   print(a0,b0,a1,b1,r0,r1,file=f)
 with data.open('r')as f:result=sp.check_output([fmt],stdin=f).decode()
 upper,where,mid,r0,r1=map(int,result.split())
 need(upper==abs(mid)+r0+where*r1 and 0<=where<=m,'peak')
 grid=F(upper,S);err=F(curvature,base)*d*d/8
 L=F(floor(total*10**10),10**10)
 imin=math.floor((L-err-grid)*10**6)
 out=dict(count=n,steps=m,lo=left,hi=right,parameter=lam,base=base,unit=S,
  lower_base=str(L),grid_max=str(grid),interpolation=str(err),curvature=str(F(curvature,base)),
  witness_index=where,signed_at_witness=mid,initial_error=r0,step_error=r1,
  min_gain_ppm=imin,data_hash=hashlib.sha256(data.read_bytes()).hexdigest())
 Path(str(job)+'.json').write_text(json.dumps(out,indent=1)+'\n')
 print('base %.8f grid %.8f interp %.8f profit %d/10^6'%(float(L),float(grid),float(err),imin),flush=True)
 return out
jobs={'a':(4096,8192,'43.6','43.9',628299999),'b':(4096,4096,'44.999','45.2',942449999),
      'c':(4096,4096,'49.999','50.2',9424499999),'d':(65536,131072,'43.30','43.90',628299999)}
if __name__=='__main__':
 for k in sys.argv[1:]:solve(*jobs[k])
