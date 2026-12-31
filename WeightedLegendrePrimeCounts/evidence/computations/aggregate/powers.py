"""Rebuild every higher prime power, and the first million ordinary primes
by value, using the Python standard library only. A direct Eratosthenes
sieve and 50 significant decimal digits are used for this cross-check.
"""
from pathlib import Path
from math import isqrt
from decimal import Decimal,localcontext
import json,sys
from check import D,anchors,require,S
def base_sieve(u):
 v=bytearray(b'\x01')*(u+1)
 v[:2]=bytes(2)
 for p in range(2,isqrt(u)+1):
  if v[p]:v[p*p::p]=bytes((u-p*p)//p+1)
 return v
def audit(maximum):
 data={x:r for x,r in anchors().items() if x<=maximum}
 end=max(data);lim=max(isqrt(end),10**6)
 m=base_sieve(lim);ps=sorted([n for n in range(2,lim+1) if m[n]])
 sums={x:[0,0,0,0]for x in data}
 small=[0,0,0]
 A=10**36
 with localcontext() as ctx:
  ctx.prec=50
  for p in ps:
   c=int(Decimal(p).ln()*A)
   if p<=10**6:
    small[0]+=1;small[1]+=c-1;small[2]+=c+2
   if p*p>end:continue
   for x,(n,k,l,h)in list(sums.items()):
    if p*p>x:continue
    n+=1;j=p*p
    while j<=x:
     k+=1;l+=c-1;h+=c+2;j*=p
    sums[x]=[n,k,l,h]
 print('direct',small)
 out={}
 for x,r in sorted(data.items()):
  n,k,l,h=sums[x]
  require((r['prime_sqrt'],r['powers'])==(n,k),'higher powers',x,n,k)
  a=r['theta_l'];b=r['theta_h']
  require((r['psi_l']-a)*A<=l*S<=h*S<=(r['psi_h']-b)*A,'powers',x)
  if x==10**6:
   require(small[0]==r['pi'] and a*A<=small[1]*S<=small[2]*S<=b*A,'theta')
   require(r['psi_l']*A<=(small[1]+l)*S<=(small[2]+h)*S<=r['psi_h']*A,'psi')
  print('PASS',x,n,k)
  out[x]=dict(primes_through_root=n,higher_powers=k,extra_l=l,extra_h=h)
 (D/'powers.json').write_text(json.dumps(dict(scale=A,first_million=small,rows=out),indent=1)+'\n')
 print('PASS',len(data))
if __name__=='__main__':audit(int(sys.argv[1])if len(sys.argv)>1 else 8*10**14)
