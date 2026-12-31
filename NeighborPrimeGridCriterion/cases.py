from math import isqrt
import json
def mf(q):
 if q==0:return 2
 return next((i for i in range(2,isqrt(q)+1) if q%i==0),q)
M=[mf(q)for q in range(1025)]
P=[k>1 and k==M[k]for k in range(len(M))]
def pair(t,u,v):return P[u] and P[v] and u+v==t and t<3*u<2*t
def keep(t,u):return u<t and P[u] and t<3*u<2*t and 1<t-u and t<M[t-u]**5
a=b=c=e=f=0
examples=[]
for p in range(201):
 for q in range(201):
  n=p+q
  for h in range(min(p,q//2)+1):
   i=all(pair(n+(s+r)*h,p+s*h,q+r*h)for s in (-1,0,1)for r in (-2,2))and all(keep(n+s*h,p+s*h)for s in (-1,0,1))
   j=P[p-h]and P[p]and P[p+h]and P[q-2*h]and P[q+2*h]and q+4*h<2*p and p+5*h<2*q and n+h<M[q]**5
   assert i==j,(p,q,h)
   a+=1;b+=int(i);c+=int(i and h>0);e+=int(q+4*h==2*p);f+=int(p+5*h==2*q)
   if i and h>0 and len(examples)<4:examples.append([n,p,q,h])
out=dict(total=a,true=b,positive_h=c,left_equality=e,right_equality=f,examples=examples,range_pq=[0,200])
print(out);open('cases.json','w').write(json.dumps(out,indent=2)+'\n')
