"""Independent finite tests of the ray recurrence. No tests supply Lean inputs.
The first three columns are coordinate columns before an invertible
integer change of coordinates. Thus two free nonnegative coefficients
enumerate every feasible vector for a given scale.
OpenAI GPT-6 and Codex assisted.
"""
from itertools import product,combinations
from fractions import Fraction
import json
from pathlib import Path
def det(x,y,z):
    a,b,c=x;d,e,f=y;g,h,i=z
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def bound(A):
    return max(abs(det(*a))for a in combinations(A,3))
def minimum(t,b,u,v,w):
    x,y,z=(a*t for a in b)
    top=x*w[0]+y*w[1]+z*w[2]
    U=[(q,d)for q,d in zip((x,y,z),u)if d]
    V=[(q,d,k)for q,d,k in zip((x,y,z),v,u)if d]
    du=w[3]-sum(q*d for q,d in zip(w,u))
    dv=w[4]-sum(q*d for q,d in zip(w,v))
    # Cost is affine in the second free coefficient, so its minimum
    # occurs at an endpoint of each one-dimensional integer interval.
    lim=min(q//d for q,d in U)
    return top+min(i*du+min(0,dv)*min((q-k*i)//d for q,d,k in V)for i in range(lim+1))
def test(B,b,u,v,w,scale,family):
    def change(z):
        p,q,r=z
        return (p-q,q-r,scale*r)
    base=[(1,0,0),(0,1,0),(0,0,1),u,v]
    A=list(map(change,base))
    assert all(c>=0 for row in base for c in row) and any(u) and any(v)
    assert bound(A)==scale*B and all(det(*a)%scale==0 for a in combinations(A,3))
    assert tuple(sum(b[i]*A[i][j] for i in range(3))for j in range(3))==change(b)
    N=max(B-1,0)*max(B-2,0)
    T=N+4*B+13
    f=[minimum(t,b,u,v,w)for t in range(T+1)]
    assert f[0]==0
    ratio=min(Fraction(f[j],j)for j in range(1,T+1))
    best=[j for j in range(1,2*B+4)if Fraction(f[j],j)==ratio]
    assert best and best[0]<=B
    checks=0
    for h in best:
        for t in range(N,T-h+1):
            assert f[t+h]==f[t]+f[h],(family,B,h,t)
            checks+=1
    if family=='sharp':
        assert B-1 in best and f[N-1+B-1]!=f[N-1]+f[B-1]
    return dict(B=B,N=N,kind=family,columns=A,scale=scale,b=change(b),x=list(b)+[0,0],
        w=w,checked_to=T,best_steps=best,comparisons=checks)
records=[]
for B in range(1,13):
    if B>=3:records.append(test(B,(1,0,0),(B-1,0,0),(B,0,0),(1,0,0,0,0),2,'sharp'))
    for w in [(4,3,2,1,1),(2,0,1,2,1),(0,0,0,0,0)]:
        for u,v in [((B,1,0),(B-1,1,0)),((B,0,1),(1,1,0)),((B,1,1),(1,1,1))]:
            records.append(test(B,(1,2,1),u,v,w,5,'mixed'))
    records.append(test(B,(0,0,0),(B,0,0),(1,0,0),(1,2,3,4,5),1,'zero'))
report={'systems':len(records),'checks':sum(r['comparisons'] for r in records),
        'multiple_best':sum(len(r['best_steps'])>1 for r in records),
        'sharp_cases':sum(r['kind']=='sharp'for r in records),'records':records}
Path('examples.json').write_text(json.dumps(report,indent=2)+'\n')
print({k:v for k,v in report.items() if k!='records'})
