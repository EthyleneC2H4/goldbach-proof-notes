"""Verify the recorded coverage and the independent all-residue projections.
This script checks report consistency. Recomputing every segment requires full.cpp.
"""
from pathlib import Path
from math import gcd
from hashlib import sha256
import sys
folder=Path(__file__).resolve().parent
def read_map(lines):
 return {a:int(b) for a,b in map(str.split,lines)}
def expect(e,why):
 if not e: raise ValueError(why)
def main():
 totals=[664579,5761455,50847534,455052511,4118054813,37607912018,346065536839]
 older={q:(0,0) for q in range(3,106)}
 for j in range(7,14):
  n=10**j
  s=(folder/'production'/f'through-{n}.txt').read_text().splitlines()
  meta=read_map(s[:6]); rows=s[6:]
  expect(meta['verified_through']==n and meta['primes']==totals[j-7],n)
  expect(meta['checks']==2*3372*meta['blocks'] and len(rows)==103,n)
  vals=[]
  for q,l in enumerate(rows,3):
   tt=l.split()
   expect(tt[::2][:2]==['q','upper_millionths'],l)
   k,val,x,y,a,side,refine=map(int,[tt[i] for i in [1,3,5,6,8,10,12]])
   expect(k==q and 0<val<=1322875 and 10**6<=x<y<=n and (y-x)**2<=x,l)
   expect(0<a<q and gcd(a,q)==1 and side in {-1,1},l)
   expect(val>=older[q][0] and refine>=older[q][1],l)
   older[q]=(val,refine);vals.append(val)
  proof=(folder/'cross'/f'AP{n}.txt').read_text().splitlines()
  header=dict(zip(proof[0].split()[::2],map(int,proof[0].split()[1::2])))
  summary=read_map((folder.parent/'buthe'/'production'/f'through-{n}.txt').read_text().splitlines()[:8])
  expect(n==header['x']==summary['verified_through'],n)
  expect(header['primes']==summary['primes']==meta['primes'],n)
  expect(header['powers']==summary['higher_powers']==meta['higher_powers'],n)
  expect(header['scale']==2**56 and summary['base']==2**62 and len(proof)==104,n)
  lo=summary['psi_lower'];hi=summary['psi_upper']
  for q,l in enumerate(proof[1:],3):
   u,phi,x,y=map(int,l.split())
   expect(q==u and phi==sum(gcd(r,q)==1 for r in range(q)),l)
   lo=max(lo,64*x);hi=min(hi,64*y)
   expect(lo<=hi,l)
  print('checked',n,'primes',meta['primes'],'higher powers',meta['higher_powers'],'qmax_upper',max(vals),'common psi interval at scale 2^62',lo,hi)
 expect(meta['higher_powers']==230567,n)
 expect(max(vals)==1322863 and meta['blocks']==6322573 and meta['checks']==42639432312,meta)
 expect(4*1322875**2<7*1000000**2 and 7*1000000**2<4*1745000**2,'square comparison')
 expect(sum(v[1]for v in older.values())==2616,'refinements')
 print('PASS: 7 x 103 projections, 3372 classes, 2616 refined modulus-block pairs')
if __name__=='__main__':main()
