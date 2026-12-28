"""Recompute each limiting value, independently of the segmented sieve.
The normalization uses the original site u. The prefix is evaluated at
u-1 for a left limit and at u for an included right value.
"""
from check import D,R,readlog,require,S
from math import isqrt
import csv,sys,subprocess,json,os
Q=10**7
def check():
 jobs=[]
 with (R/'buthe/enclosures.csv').open()as f:
  for row in csv.DictReader(f):
   j=int(row['row'])
   for name,mode,sign in [('min','inf',-1),('max','sup',1)]:
    u=int(row[name+'_site'])
    side=row[name+'_side']
    lo,hi=[int(row[mode+'_lower_Q']),int(row[mode+'_upper_Q'])]
    x=u-(side=='L')
    require(side in ('R','L') and int(row['start'])<=x<=u<=int(row['end']),'endpoint')
    jobs.append((j,name,u,x,lo,hi,sign))
 f=D/'sites.log';res=readlog(f)if f.exists()else{}
 output=[]
 for j,name,u,x,lo,hi,sign in jobs:
  if x not in res:
   if 'run'in sys.argv:
    z=subprocess.check_output([str(D/'rank'),str(x)])
    with f.open('ab')as ff:ff.write(z)
    res=readlog(f)
   elif 'partial'in sys.argv:continue
   else:raise ValueError(('missing',x))
  z=res[x]
  # Bound |R|*Q on both sides by squaring, so no sqrt approximation enters.
  a=u*S-z['psi_h'];b=u*S-z['psi_l']
  if sign<0:a,b=-b,-a;lo,hi=-hi,-lo
  require(0<lo<=hi and 0<a<=b and (lo*S)**2*u<=(a*Q)**2
     and (b*Q)**2<=(hi*S)**2*u,j,u,a,b,lo,hi)
  h=10**12
  i=isqrt((a*h)**2//(S*S*u));k=isqrt((b*h)**2//(S*S*u))+1
  if sign<0:i,k=-k,-i
  print('PASS',j,name,u,'prefix',x,'scaled 1e12',i,k,flush=True)
  output.append(dict(row=j,side=name,site=u,prefix=x,lower_1e12=i,upper_1e12=k))
 (D/'witnesses.json').write_text(json.dumps(output,indent=1)+'\n')
 print('PASS',len(output),'of',len(jobs),flush=True)
if __name__=='__main__':check()
