from bern import *
from pathlib import Path
import math
dest=Path('../stage')
def tolean(p):
 return S.sstr(p).replace('**','^').replace('h','h')
def makeY(P):
 r=P.degree(t)
 return S.Poly(S.cancel(P.as_expr().subs(t,1/n)*n**r),n,h)
def parts(R,m,idx):
 M=R.degree(h)
 U=S.Poly(S.expand(R.as_expr().subs({n:z+1,h:(idx+v)/m})),z,v)
 T=[]
 for i in range(M+1):
  row=[]
  for j in range(U.degree(z)+1):
   w=sum(q(comb(i,k),comb(M,k))*U.coeff_monomial(z**j*v**k) for k in range(i+1))*comb(M,i)
   row.append(w)
  T.append(row)
 assert min(min(l)for l in T)>=0
 den=math.lcm(*(int(S.denom(c))for l in T for c in l))
 return [[int(den*x)for x in l]for l in T],den
def file():
 s='''
-- Integer polynomial certificates for the remainder in the smoothed
-- harmonic sum. The polynomial identities are checked by ring.
def cal (n h : ℝ) : ℝ :=
  1/(2*n)-1/(12*n^2)+7/12 - (2*n*(n+1)*(2*n+1))/(3*(n+h)^3) +
    3*n^2*(n+1)^2/(4*(n+h)^4) -
    2*(h/(2*n+h)+(h/(2*n+h))^3/3)
def rest (n h : ℝ) := h^5/(2*n*(n+h)*(2*n+h)^3)
'''
 lo=[];hi=[]
 for P,a,m,final in zip(pol(),['Lo','Hi'],[2,4],['cal n h - rest n h + 7/(50*(n+h)^3)','7/(50*(n+h)^3)-cal n h-1/(96*n^4)']):
  b=makeY(P);d=b.degree(n)
  e=d-4
  poldef=tolean(b.as_expr())
  s+=f'''
def poly{a} (n h : ℝ) : ℝ :=
  {poldef}

lemma identity{a} {{n h : ℝ}} (hn : 0 < n) (hh : 0 ≤ h) :
    poly{a} n h = (n^{e}*(n+h)^4*(2*n+h)^3)*({final}) := by
  unfold poly{a} cal{(' rest'if a=='Lo'else '')}
  field_simp
  ring
'''
  for idx in range(m):
   table,den=parts(b,m,idx)
   k=len(table)-1
   terms=[]
   for i,l in enumerate(table):
    coeff=' + '.join(str(x)+(f'*u^{j}'if j>0 else '')for j,x in enumerate(l)if x)
    piece=f'({m}*h-{idx})^{i}*({idx+1}-{m}*h)^{k-i}*({coeff})'
    terms.append(piece)
   code=' +\n        '.join(terms)
   s+=f'''
set_option maxHeartbeats 4000000 in
private lemma segment{a}{idx} {{u h : ℝ}} (hu : 0 ≤ u)
    (ha : 0 ≤ {m}*h-{idx}) (hb : 0 ≤ {idx+1}-{m}*h) : 0 ≤ poly{a} (u+1) h := by
  have e : {den} * poly{a} (u+1) h =
        {code} := by
    unfold poly{a}
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<{den})
  rw [e]
  positivity
'''
  s+=f'''
theorem nonneg{a} {{n h : ℝ}} (hn : 1 ≤ n) (ha : 0 ≤ h) (hb : h ≤ 1) :
    0 ≤ poly{a} n h := by
  have hu : 0 ≤ n-1 := by linarith
  rw [show n = n-1+1 by ring]
'''
  for i in range(m-1):
   s+=f'''  by_cases h{i} : {m}*h ≤ {i+1}
  · exact segment{a}{i} hu (by linarith) (by linarith)
'''
  s+=f'''  exact segment{a}{m-1} hu (by linarith) (by linarith)
'''
 (dest/'Li1').write_text(s)
if __name__=='__main__':file()
