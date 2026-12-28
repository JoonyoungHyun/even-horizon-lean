import sympy as s
from functools import cache
p,m,L,V=s.symbols('p m L V')
q=1-p;z=1-2*p;u=4*p*q
def step(i):return u*(2*i+1)/(2*i+2)
def base(i):
 j=m+i
 l=L;v=V
 if i==-1:l=L/step(m-1);v-=z*l/2
 if i==1:v+=z*l/2;l*=step(m)
 assert i in [-1,0,1]
 return l+(1-q/p)*(1-v-l/2),l/(j+1)
@cache
def col(i,k):
 if k==0:
    b,c=base((i+1)//2)
    return b-(1-i%2)*c
 return s.cancel((col(i+1,k-1)-(q*col(i,k-2) if k>1 else p*col(i,0)))/p)
def O(j):return (a-b)/2-z/((1+z)*(2*j-1))+6*q/(j+2)-c/(j+1)
a=4/(1+z)**2;b=(5+6*z+5*z*z)/(1-z)**2;c=(1-6*z-5*z*z-2*z**3)/u
J=(a-b)/2+z/(p*(2*m-1))+(1+6*z+z*z)/(u*(1+m))
e=L*q/p*m/(m+1)
stop=L+e+(1-p**2/q**2)*(V-L/2-e)
for parity in [0,1]:
 v=[1-p*p*q,1-p*p,3*p*p*q+p*q*q,p*p,p**3]
 err=stop-sum(x*col(-3+parity,k) for k,x in enumerate(v))-z*(a*V+b*(1-V))-L*(O(m) if parity else J)
 assert s.cancel(err)==0
 print('baseline',parity,'pass')
r={1:1}
for i in range(1,8):
 d={}
 for j,x in r.items():
    for k,w in [(max(0,j-1),p),(j+1,q)]:d[k]=d.get(k,0)+x*w
 if i%2:
    a1=d.pop(1,0)
    assert s.expand(a1-[0,p**2*q,p**3*q*(2-p),p**4*q*(9+8*z+3*z*z)/4][i//2])==0
 r=d
print('first visits pass')
for f in [(m+1)*(O(m)-J),(m+1)*(z*z*(a-b)/2+step(m)*O(m+1)-O(m))]:
 t=s.Symbol('t')
 g=s.cancel(f.subs(m,1/t))
 assert s.denom(g).subs({p:s.Rational(1,2),t:0})!=0
 print('joint limit',g.subs({p:s.Rational(1,2),t:0}))

