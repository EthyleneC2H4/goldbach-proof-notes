"""Independent enumeration of the original grid conditions up to n=998.
This does not use any derived congruences, extremal corners or class bounds.
OpenAI GPT-6 and Codex assisted.
"""
from math import isqrt
from pathlib import Path
import json
def factors(n):
    out=[]
    while n>1:
        p=next((d for d in range(2,isqrt(n)+1) if n%d==0),n)
        out.append(p)
        n//=p
    return out
N=998
F=[factors(i)for i in range(2*N+1)]
P=[len(f)==1 for f in F]
def central(x,y):
    return x+y<3*x<2*(x+y)
def fits(p,q,h):
    assert 0<h<=p and 2*h<=q and p+q<=N
    for x in (p-h,p,p+h):
        for y in (q-2*h,q+2*h):
            if not (P[x] and P[y] and central(x,y)):return False
        if not (q>1 and P[x] and central(x,q) and x+q<F[q][0]**5):return False
    return True
out={}
for h in range(1,N//3+1):
    ps=[p for p in range(h,N-2*h+1)if P[p-h]and P[p]and P[p+h]]
    qs=[q for q in range(2*h,N-h+1)if P[q-2*h]and P[q+2*h]]
    for p in ps:
        for q in qs:
            if p+q>N:break
            if fits(p,q,h):
                k=len(F[q])
                out.setdefault(k,[]).append((p+q,p,q,h))
def summary(values):
    n=min(values)[0]
    return {'grids':len(values),'centers':len({v[0]for v in values}),
            'least':n,'at_minimum':sorted(v for v in values if v[0]==n)}
T={k:summary(out[k])for k in sorted(out)}
assert sorted(T)==[1,2,3,4]
assert [v['at_minimum'] for v in T.values()]==[[(78,37,41,6)],[(72,37,35,6)],[(226,101,125,12)],[(998,373,625,24)]]
report={'max_n':N,'positive_step':True,'fields':['n','p','q','h'],'classes':T}
Path('classes.json').write_text(json.dumps(report,indent=2)+'\n')
print(T)
