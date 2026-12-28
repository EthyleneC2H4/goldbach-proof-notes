"""Combine a separately verified initial value with the records from a suffix.
All scales and directions agree with quick.cpp. A positive numerator not
setting a record is bounded by one attained at a no-larger denominator.
"""
from math import isqrt
from pathlib import Path
import sys,json
Q=10**7;R=4096;S=2**62
def must(test,*why):
 if not test:raise ValueError(why)
def initial(path):
 s=Path(path).read_text().splitlines()
 h={k:int(v) for k,v in map(str.split,s[:8])}
 must(h['base']==S and h['scale']==Q and h['psi_lower']<=h['psi_upper'],'head')
 return h
def combine(startfile,relfile):
 h=initial(startfile);anchor=h['verified_through']
 with Path(relfile).open()as f:
  u=f.readline().split();r={k:int(v)for k,v in zip(u[::2],u[1::2])}
  must(anchor==r['from'] and anchor<r['through'] and r['scale']==S and 0<r['deltaL']<=r['deltaH'],'boundaries')
  b0=anchor
  gaps=[(anchor*S-h['psi_upper'],anchor*S-h['psi_lower']),(h['psi_lower']-anchor*S,h['psi_upper']-anchor*S)]
  prev=[(0,0),(0,0)];sol=[[0,0,anchor,'R'],[0,0,anchor,'R']]
  num=0
  for j,line in enumerate(f):
   t=line.split();must(len(t)==10,'format')
   a,b=map(int,t[:2]);must(b0<=a<=b<=r['through'] and b-a<=isqrt(a)//8 and ((j!=0)or(a==b==anchor)),'span',j)
   b0=b
   rootLo=isqrt(a*R*R);rootHi=isqrt(b*R*R)+1
   for i,k in enumerate([2,6]):
    l,u,x=map(int,t[k:k+3]);side=t[k+3]
    must(side in ['L','R'] and prev[i][0]<=l<=u and prev[i][1]<=u,'records',j)
    must(anchor<=x<=b and (l==prev[i][0] or a<=x),'witness',x)
    if side=='L':must(anchor<x,'left domain')
    prev[i]=(l,u)
    gl,gu=gaps[i];lo=(max(0,l+gl)*Q*R)//(S*rootHi);hi=(max(0,u+gu)*Q*R+S*rootLo-1)//(S*rootLo)
    if lo>sol[i][0]:sol[i][0]=lo;sol[i][2:]=x,side
    sol[i][1]=max(hi,sol[i][1])
   num+=1
  must(num==r['records'],'records')
 h['verified_through']=r['through'];h['primes']+=r['primes'];h['higher_powers']+=r['powers']
 h['psi_lower']+=r['deltaL'];h['psi_upper']+=r['deltaH'];h['segments']+=r['blocks']
 return h,dict(start=anchor,end=r['through'],plus=sol[0],minus=sol[1],segments=r['blocks'],refined=r['refined'],records=num)
def save(h,sol,d):
 folder=Path(d);folder.mkdir(exist_ok=True,parents=True)
 (folder/'end.txt').write_text(''.join(f'{k} {v}\n'for k,v in h.items()))
 (folder/'extrema.json').write_text(json.dumps(sol,indent=1)+'\n')
def compare(h,sol,f):
 want=initial(f);must(h==want,h,want)
 lines=[l.split()for l in Path(f).read_text().splitlines()[8:]]
 vals=[t for t in lines if int(t[3])==sol['start'] and int(t[5])==sol['end']]
 must(len(vals)==1,vals);t=vals[0]
 for i,name in enumerate(('minus','plus')):
  k=7+6*i
  old=[int(t[k]),int(t[k+1]),int(t[k+3]),t[k+4]]
  actual=sol[name]
  must(max(old[0],actual[0])<=min(old[1],actual[1]),actual,old)
  print(name,actual,'direct',old)
if __name__=='__main__':
 h,sol=combine(*sys.argv[1:3])
 save(h,sol,sys.argv[3])
 print(h,sol)
 if len(sys.argv)>4:compare(h,sol,sys.argv[4])
 print('PASS')
