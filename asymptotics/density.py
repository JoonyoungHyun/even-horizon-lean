from flint import arb as A,arb_series as S,arb_poly as P,ctx
from math import factorial as fac,comb
assert __debug__
ctx.prec=1200
N=352
scale=12
ctx.cap=N+1
u=S([0,1])
# Expand tanh(s/4) without Bernoulli numbers
L=((u/2).exp()-1)/((u/2).exp()+1)
g=[A(0)]*(N+1)
for j in range(1,N//2+1):
 if j%2:g[2*j]=L[j]*fac(j-1)/(2*scale**(2*j))
def starting():
 a,b=A(0),A(1)/10
 for i in range(1020):
    c=(a+b)/2
    v=c*(9-c.erf())*A.pi().sqrt()*(c*c).exp()-1
    if v>0:b=c
    else:assert v<0;a=c
 return A(a,b-a)
def update(C,odd):
 t=S([0,A(1)/scale]);h=t*t
 y=S(C);z=t*y;U=1-z*z
 assert sum(abs(v) for v in C)<A('0.1')
 # exp[-log(1-h*y^2)/h] and integral before multiplication
 y2=y*y
 E=S([0]);D=S([0]);w=S([1]);v=y2
 for j in range(145):
    E+=v/(j+1)
    D+=w/(2*j+1)
    v=v*h*y2
    w=w*(-y2)*(1-(j+1)*h)/(j+1)
 err=S([A(0,'1e-289')]*ctx.cap)
 E=(E+err).exp()
 I=E*y*(D+err)
 G=E*S(g[:ctx.cap]).exp()*A.pi().sqrt()
 p=(1-z)/2;q=1-p
 da=1/(q*q);db=5-8/p+4/(p*p)
 ap=-t/(q**3);bp=4*t*(1-p)/(p**3)
 X=G/2+I;Y=G/2-I
 R=y*(da*X+db*Y)
 Ry=da*X+db*Y+y*(ap*X+bp*Y+(da*(2*y*X+1)+db*(2*y*Y-1))/U)
 B=(da-db)/2;By=(ap-bp)/2
 def rational(num,dnum,den,dden):
    r=num/den
    return r,(dnum-r*dden)/den
 def gain(i):
    d=2-(2*i+1)*h
    a,b=rational(-z,-t,2*q,t)
    c,e=rational(4*p**3-11*p*p+11*p-3,-t*(12*p*p-22*p+11)/2,p*q,-z*t/2)
    return (B+h*(a/d+6*q/(1+(2-i)*h)-c/(1+(1-i)*h)),
            By+h*(b/d+3*t/(1+(2-i)*h)-e/(1+(1-i)*h)))
 if odd:
    o,d=gain(0)
    return y-(R+o)/(Ry+d)
 a,b=rational(z,t,p,-t/2)
 c,e=rational(p*p-4*p+2,t*(2-p),p*q,-z*t/2)
 F=R+B+h*(a/(2-h)+c/(1+h));Fy=Ry+By+h*(b/(2-h)+e/(1+h))
 # accumulate value and derivative of the shifted majority correction
 H=Hy=0
 for i in range(1,5):
    ratio=1/(U**i)
    for j in range(i):ratio=ratio*(1-j*h)/(1-(2*j+1)*h/2)
    dr=ratio*(2*i*z*t)/U
    H=H+ratio;Hy=Hy+dr
    if i==1:continue
    w,dw=[(1,0),(2-p,t/2),(3*p*p-7*p+5,(7-6*p)*t/2)][i-2]
    W=(p**i)*q*w
    dy=(p**i)*q*dw+W*t*(1/q-i/p)/2
    o,d=gain(i)
    gain_i=R-B*z*z*H+ratio*o
    F=F-W*gain_i
    Fy=Fy-dy*gain_i-W*(Ry-(By*z*z+2*B*z*t)*H-B*z*z*Hy+dr*o+ratio*d)
 return y-F/Fy
def tail(i):
 return A(10)**46*comb(N+1,i)*(A(3)/5)**(N+1)/(A(6)/5)**i/(1-A(3)*(N+2)/(5*(N+2-i)))
def test(odd):
 C=[starting()]
 while len(C)<=N:
    ctx.cap=min(2*len(C),N+1)
    ans=update(C,odd)
    assert ans.prec==ctx.cap
    C.extend(ans[j] for j in range(len(C),ctx.cap))
 H=P([z*scale**j/(A(j+1)/2).gamma() for j,z in enumerate(C)])
 # Recompute the integer certificate inputs using Arb, outside the Lean kernel.
 from pathlib import Path
 name='Odd' if odd else 'Even'
 out=[]
 for i in range(N+1):
    v=H[i]*10**65
    x=int(v.mid().floor().unique_fmpz())
    assert abs(v-x)<1
    out.append(str(x))
 data="import Extension.Horner\nnamespace Signed\ndef table"+name+" : List ℤ := [\n  "+",\n  ".join(out)+"]\nend Signed\n"
 assert (Path(__file__).parent/'Extension'/('Table'+name+'.lean')).read_text(encoding='utf8')==data
 print('Arb coefficient intervals inside Lean input boxes PASS',len(out))
 a,b=(70,74) if odd else (115,118)
 for lo,hi,Q,idx in [(0,a,H,0),(a,b,-H.derivative(),1)]:
    vals=[Q(A(A(2*j+1)/200,A(1)/200))-tail(idx) for j in range(lo,hi)]
    assert all(v>0 for v in vals)
    print('lower',lo,hi,min(v.lower() for v in vals).str(10))
 l,r=A(a)/100,A(b)/100
 assert H(l)>tail(0) and H(r)<-tail(0)
 left,right=(('0.715911475785501279','0.715911475785501280') if odd else
             ('1.163688984814661234','1.163688984814661235'))
 assert H(A(left))>tail(0) and H(A(right)) < -tail(0)
 print('Rates.lean endpoint signs PASS',left,right)
 for _ in range(92):
    w=(l+r)/2
    if H(w)>tail(0):l=w
    else:assert H(w)<-tail(0);r=w
 w=A(l,r-l)
 x=(-w*w).exp();print('w',w.str(24),'lambda',(1/x-1).str(22),'d2',((1/x**2-1)/2).str(18))
 lam=1/x-1
 low=A('0.66950844895986887255' if odd else '2.87355253388328754631')
 assert low < lam < low+A('2e-20')
 print('slope bracket PASS')
for odd in [True,False]:
 print('odd' if odd else 'even')
 test(odd)
