"""Certified disjoint ordinate boxes, computed directly from the FLINT library.
We only use existence of one zero in each box. A separate sign test can be
applied to each interval and uses no information about the index order.
"""
from flint import acb,arb,ctx
from pathlib import Path
import json,time,sys
ctx.prec=72;ctx.threads=1
B=2**32; total=int(sys.argv[1]); per=512
folder=Path('ordinates');folder.mkdir(exist_ok=True)
low=0;start=time.monotonic()
for k in range(1,total+1,per):
 f=folder/('%07d.txt'%k)
 if f.exists():
  L=list(map(int,f.read_text().split()))
  if len(L)!=per or low>=L[0]or not all(i+1<j for i,j in zip(L,L[1:])):raise ValueError('cache')
  low=L[-1];continue
 s=acb.zeta_zeros(k,per)
 v=[]
 for x in s:
  assert x.real==arb(1)/2
  i=int((x.imag*B).floor().unique_fmpz())
  assert low+1<i and arb(i)/B<x.imag<arb(i+1)/B
  v.append(i);low=i
 assert len(v)==per
 f.write_text(''.join(str(i)+'\n'for i in v))
 print('end',k+per-1,'through',v[-1]/B,'time',round(time.monotonic()-start,2),flush=True)
