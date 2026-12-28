"""Read the text records. A fresh sieve is a separate check."""
import math,json
from pathlib import Path
from verify_state import read_summary,assign,phi
root=Path(__file__).resolve().parent.parent
def check(b,label,end,names,logs):
 parts=assign();tot=units=traces=peak=0;covered=set();by=[]
 for i,(path,log) in enumerate(zip(names,logs)):
  f=root/b/path/f'through-{end}.txt'
  if not f.exists():continue
  raw=f.read_text().splitlines();h=read_summary(raw[0])
  assert h['through']==end and h['shard']==i and len(raw)==h['moduli']+1
  assert f'PASS {end} shard {i}' in (root/b/log).read_text()
  n=0
  for s in raw[1:]:
   t=read_summary(s);q=t['q']
   assert q not in covered and 106<=q<=10000 and parts[q]==(t['d'],i)
   assert t['phi']==phi(q) and t['a']<t['b']<=end and t['direction'] in (-1,1)
   assert 0<t['upper_millionths']<=677000 and math.gcd(q,t['residue'])==1
   n+=t['phi'];covered.add(q);peak=max(peak,t['upper_millionths'])
  assert h['checks']==2*n*h['active']
  tot+=h['moduli'];units+=n;traces+=h['checks'];by.append(i)
 finished=(by==[0,1,2])
 if finished:
  assert (tot,units)==(9895,30394112)
  p=json.loads((root/b/'audit-final/projection.json').read_text())
  assert (p['moduli'],p['units'],p['comparisons'],p['worst_ppm'])==(tot,units,traces,peak)
  assert p['projection_cells']==1038632 and p['total_scaled62'][0]<=p['total_scaled62'][1]
  for d in range(1,106):
   assert p['projection_count'][str(d)]==10000//d-105//d
   assert len(p['intervals'][str(d)])==d
   assert all(0<=x<=y and (x>0 or math.gcd(j,d)>1) for j,(x,y) in enumerate(p['intervals'][str(d)]))
 print(label, 'complete' if finished else 'partial',by,'moduli',tot,'reduced classes',units,'integer comparisons',traces,'ppm',peak)
 return finished
def main():
 early=check('stronger','1e9-8e9',8*10**9,['fine0','m1','m2'],['fine0.log','m1.log','m2.log'])
 high=check('medium','8e9-1.7e12',17*10**11,['all0','all1','all2'],['all0.log','all1.log','all2.log'])
 f=root/'stronger/small/through-1300000000.txt';l=f.read_text().splitlines()
 assert l[0]=='verified_through 1300000000'and len(l)==109
 for j,s in enumerate(l[6:],3):
  fields=s.split()
  assert int(fields[1])==j and int(fields[3])<=1220000
 print('through 1.3e9 from 1e6, all 103 small moduli','PASS')
 print('ALL FINITE SUMMARY CHECKS PASSED' if high and early else 'An unfinished group remains.')
if __name__=='__main__':main()
