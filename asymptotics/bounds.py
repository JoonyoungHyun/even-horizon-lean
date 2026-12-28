from flint import arb as A,ctx
from math import prod
assert __debug__
ctx.prec=200
x,h,y=map(A,['.052','.04','.26'])
p=(1+x)/2
rem=(9+6*x+5*x*x)/(1-x)**2-9-24*x
assert 9-8*x-rem>A('8.45') and 1+24*x+rem<A('2.38')
assert y*A('8.45')/2*A.pi().sqrt()*(-A('.035')-y*y/(1-x*x)).exp()>A('1.75')
O=x*h/(1-x)/(2-9*h)+6*p*h/(1-2*h)+(1+6*x+5*x*x+2*x**3)*h/(1-x*x)/(1-3*h)
J=2*x*h/(1-x)/(2-h)+(1+6*x+x*x)*h/(1-x*x)/(1-h)
P=prod((1+h/(2-(2*i+1)*h))/(1-x*x) for i in range(4))-1
W=p**3+p**4*(3+x)/2+p**5*(9+8*x+3*x*x)/4
print('O J P W',O,J,P,W)
assert O<A('.202') and J<A('.058') and P<A('.11') and W<A('.36')
B=A('2.38')*(A('.5')+y*y/(1-y*y))
assert B+A('.202')<A('1.67')
assert B+A('.058')+A('.36')/A('.64')*(A('.058')+A('.202')+A('.11')*(A('1.19')+A('.202'))+A('2.38')*x*x*A('2.22'))<A('1.67')
assert A(1).tan()/8<A('.2')
assert y/(1-A('.2')/(25*A('.035')))*(201/A.pi().sqrt()+10)*A(100).exp()<10**46
print('analytic bounds PASS')

