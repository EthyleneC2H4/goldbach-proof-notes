"""Independent finite prefix check. Absolute head starts at zero.
This verifier is only for the printed table and finite prefixes.
The unbounded statements are proved solely in Lean.
"""
from pathlib import Path
import csv, json, re, math
ROOT=Path(__file__).resolve().parent
SRC=ROOT/'lean'
if not SRC.is_dir(): SRC=ROOT/'lib'
text=(SRC/'Cycle17.lean').read_text()
roles={k:int(v)for k,v in re.findall(r'^private abbrev (\w) : Fin 17 := (\d+)',text,re.M)}
assert set(roles.values())==set(range(17))
trans={}
def op(w,r,c):return ('1' if w=='true'else'0')+('R' if r=='true'else'L')+chr(65+roles[c])
for line in text.splitlines():
 if re.match(r'^  \(op ',line):
  vals=re.findall(r'op (true|false) +(true|false) +(\w)',line);assert len(vals)==2
  role=line.split('-- ')[-1].strip()
  i=roles[role]
  for b in range(2):
   assert (i,b) not in trans
   trans[i,b]=op(*vals[b])
assert len(trans)==34
for i,line in enumerate((ROOT/'machine.txt').read_text().splitlines()):
 a,c,d=line.split()
 assert a==chr(65+i)and [c,d]==[trans[i,0],trans[i,1]]
assert i+1==17
def advance(n,x,S):
 w,d,t=trans[n,int(x in S)]
 if w=='1':S.add(x)
 else:S.discard(x)
 return ord(t)-65,x+1 if d=='R'else x-1
n=x=0;S=set();hit={}
for t in range(1025):
 hit.setdefault((n,int(x in S)),t)
 if t==58:assert n==roles['B']and S=={x-4,x-3,x+1,x+2,x+3}
 n,x=advance(n,x,S)
assert len(hit)==34 and max(hit.values())==1024
rows=list(csv.DictReader((ROOT/'first.csv').open()))
assert len(rows)==17
for i,row in enumerate(rows):
 assert i==int(row['state'])==roles[row['role']]
 assert [int(row[a])for a in ('zero','one')]==[hit[i,0],hit[i,1]]
for q in range(3,2054,2):
 n=roles['B'];x=0;S={-2,-1,*range(1,q+1)}
 initial=(n,x,S.copy())
 for _ in range(2):n,x=advance(n,x,S)
 assert (n,x,S)==initial
def prime(p):return p>=2 and all(p%i for i in range(2,math.isqrt(p)+1))
P={p for p in range(2,2053)if prime(p)}
witnesses=[next(p for p in range(2,n)if p in P and n-p in P)for n in range(4,2053,2)]
assert len(witnesses)==1025 and max(witnesses)==73
print('TABLE 17/17  CELLS 34/34  BOOT 58  LAST NEW READ 1024  EVEN CHECKS 1025/1025')
