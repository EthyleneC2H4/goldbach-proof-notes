"""Match the full endpoint evidence to the exact list used in MeshCore.
The sign checks may be repeated independently of a proposed root list.
"""
from pathlib import Path
from fractions import Fraction as F
import re,json,hashlib
def must(t,*args):
 if not t:raise RuntimeError(args)
allks=[];changes=[]
for j in range(1,65537,512):
 file='%07d.txt'%j
 part=list(map(int,(Path('ordinates')/file).read_text().split()))
 certificate=[tuple(map(int,v.split()))for v in (Path('xi')/file).read_text().splitlines()]
 must(len(part)==len(certificate)==512 and part==[v[0]for v in certificate],j)
 must(all(a*b==-1 for _,a,b in certificate),j)
 allks+=part;changes+=certificate
must(14*2**32<allks[0]and all(i+1<j for i,j in zip(allks,allks[1:])),'overlap')
src=Path('formal/Ticks.lean').read_text()
groups={int(k):list(map(int,v.split(',')))for k,v in re.findall(r'def ticks(\d+) : List Int := \[(.*?)\]',src)}
order=list(map(int,re.findall(r'ticks(\d+)',src.split('def ticks :=')[1].split('set_option')[0])))
terms=[k for j in order for k in groups[j]]
must(terms==allks[:640],'typed heights')
Path('signs640.tsv').write_text('tick\txi_at_left\txi_at_right\n'+''.join(f'{x}\t{a}\t{b}\n' for x,a,b in changes[:640]))
print('PASS 640 disjoint sign brackets match the complete Lean list in order')
print('PASS',len(allks),'ordered brackets, each record has opposite endpoint signs')
z=json.loads(Path('grid/65536-43.30-43.90.json').read_text())
must(z['base']==2**32 and z['steps']==131072 and z['parameter']==628299999 and z['count']==65536 and z['unit']==2**60,'spec')
must(z['lo']=='43.30' and z['hi']=='43.90','domain')
d=F(z['lower_base'])-F(z['grid_max'])-F(z['interpolation'])
must(F(1207,100) <=d and z['min_gain_ppm']==(d*10**6)//1,'gain')
must(F(z['curvature']) == F(2*sum(x+1 for x in allks),2**32),'second derivative')
must(F(z['interpolation']) == F(z['curvature'])*(F(3,5)/131072)**2/8,'mesh')
print('PASS wide certificate summary',z['min_gain_ppm'],'millionths >= 12070000')
print('remaining first interval  exp(40) <= x <',2622000000**2)
