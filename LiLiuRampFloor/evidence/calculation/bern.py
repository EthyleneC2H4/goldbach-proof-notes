import sympy as S
from math import comb
n,h,t,y,z,v=S.symbols('n h t y z v')
q=S.Rational
R=1+h*t
B=2+h*t
lo=2*h*t/B+q(2,3)*(h*t/B)**3
hi=lo+q(1,2)*(h*t)**5/R/B**3
F=t/2-t*t/12+q(7,12)-q(2,3)*(1+t)*(2+t)/R**3+q(3,4)*(1+t)**2/R**4
def pol(c=q(14,100),den=96):
 return [S.Poly(S.cancel((F-hi+c*t**3/R**3)*R**4*B**3/t**3),h,t),S.Poly(S.cancel((-F+lo+c*t**3/R**3-t**4/den)*R**4*B**3/t**3),h,t)]
def bern(P,K,a=0,b=1):
 # Bernstein in h and t
 hmax,tmax=P.degree_list()
 p=S.Poly(P.as_expr().subs(h,a+(b-a)*h).expand(),h,t)
 return [[sum(q(comb(i,k[0])*comb(j,k[1]),comb(K,k[0])*comb(tmax,k[1]))*c for k,c in p.terms()if i>=k[0] and j>=k[1])for j in range(tmax+1)]for i in range(K+1)]
if __name__=='__main__':
 for P in pol():
  print(P.degree_list(),len(P.terms()),P.as_expr())
  for m in (1,2,3,4,5,6,8):
   print('m',m,'min', min(float(min(sum(bern(P,P.degree(0),q(i,m),q(i+1,m)),[]))) for i in range(m)))
