"""Exact checks for Even_Horizon.pdf. Python 3.10+ and SymPy. No network or inputs."""
from fractions import Fraction as F
from math import comb
import sympy as s

def check(condition):
    if not condition:
        raise ArithmeticError("certificate failed")

def cat(j):
    return comb(2*j,j)//(j+1)

def gaps(a,D,n,baseline=False):
    """Integer numerators with denominator D**t. Force waiting above t=3 if baseline."""
    b = D-a
    u = 1
    v = [1,1]+[0]*(n+2)
    for t in range(1,n+1):
        u *= D
        if t%2 == 0:
            j = t//2
            u -= cat(j)*a**(j+1)*b**(j-1)
        v = [a*v[max(i-1,0)]+b*v[i+1] for i in range(len(v)-1)]
        yield u-v[1]
        if not baseline or t<=3:
            v[1] = max(u,v[1])

def brackets():
    # Each witness lies strictly below the root, and its successor above.
    witnesses = [
        468989,471448,474706,477526,479846,481753,483307,
        484536,485545,486398,487131,487767,488327,488823,
        489266,489665,490027,490356,490658,490935,491191,
        491429,491649,491855,492047,492228,492398,492557,
        492708,492851,492987,493115,493237,493354,493465,
        493571,493672,493769,493862,493951,494037,494119,
        494199,494275,494349,494420,494488,494555,494619]
    check(len(witnesses)==49 and witnesses[-1]>490000)
    previous = 0
    for j,a in enumerate(witnesses,2):
        check(previous < a)
        check(list(gaps(a,10**6,2*j))[-1]>0)
        check(list(gaps(a+1,10**6,2*j))[-1]<0)
        previous = a+1
    print("49 disjoint brackets for p_4,...,p_100 (even indices) passed.")

def returns():
    states = {1:1}
    counts = [0]
    for t in range(1,18):
        nxt = {}
        for i,num in states.items():
            for j in (max(i-1,0),i+1):
                nxt[j] = nxt.get(j,0)+num
        if t%2:
            counts.append(nxt.pop(1,0))
        states = nxt
    check(counts[1:]==[0,1,3,9,28,90,297,1001,3432])
    lower = 9-sum(F(2*counts[l]*(9-l),4**l) for l in range(1,9))
    upper = sum(F(2*counts[l]*cat(50-l),cat(50)) for l in range(1,10))
    check(lower==F(221423,32768) and lower*18>110)
    check(upper==F(175622032995,318219269134) and upper<F(56,100))
    check(22-38*upper>F(72,100))
    print("Odd-return counts and bounds passed:",lower,upper)

p,m,y,z = s.symbols("p m y z")
q = 1-p
v3 = [1-p*p*q,1-p*p,3*p*p*q+p*q*q,p*p,p**3,0]
g = [a-b for a,b in zip(v3,v3[1:])]

def ratio(a,b):
    # binomial(2m+a,m+b)/binomial(2m,m) with integral shifts
    return s.rf(2*m+1,a)/(s.rf(m+1,b)*s.rf(m+1,a-b))

def gradient(a,i):
    total = 0
    for j in range(5):
        if (a+i-j)%2:
            continue
        b = (a+i-j)//2
        total += (ratio(a,b)-ratio(a,b+j+1))*p**b*q**(a-b)*g[j]
    return s.factor((m+1)*total)

def coeff_check(expr,start,count):
    # Parameterize the closed p interval except p=1/2, checked separately.
    for substitution in [(49+50*z)/(100+100*z),s.Rational(1,2)]:
        e = s.cancel(expr.subs({p:substitution,m:start+y}))
        n,d = [s.Poly(t,y,z,domain=s.QQ) for t in s.fraction(e)]
        if d.eval({y:0,z:0})<0:
            n,d = -n,-d
        check(d.eval({y:0,z:0})>0)
        check(min(d.coeffs())>=0 and min(n.coeffs())>=0)
        if substitution.has(z):
            check(len(n.coeffs())==count)

def differences():
    def delta(a):
        return s.factor(q*q*(gradient(a,1)+gradient(a,2))-p*p*gradient(a,0)
                        -p*p*(4*m+2)/(m+2))
    A,B = delta(-3),delta(-2)
    J = s.factor(q*gradient(-3,1)-p*gradient(-3,0))
    for e,start,count in [(A-s.Rational(22,100),50,12),(B,7,23),(B-s.Rational(18,100),40,24),
                    (s.Rational(38,100)-B,40,24),(s.Rational(110,100)-J,50,12)]:
        coeff_check(e,start,count)
    print("All five polynomial bounds passed, including the fair endpoint.")
    # Independent integer Bellman comparisons with the three reflection formulas.
    for a,D in [(49,100),(497,1000),(1,2),(2,5)]:
        G = [0]+[F(w,D**t) for t,w in enumerate(gaps(a,D,111,True),1)]
        for j in (7,8,10,39,40,50,54):
            scale = cat(j)*F(a*(D-a),D**2)**j
            for expr,diff in [(A,G[2*j+2]-G[2*j]),(B,G[2*j+3]-G[2*j+1]),
                              (J,G[2*j+1]-G[2*j])]:
                check(expr.subs({p:s.Rational(a,D),m:j})==s.Rational(diff/scale))
    print("84 independent exact comparisons of the reflection formulas passed.")

def small_odds():
    v = v3[:]
    u = 1-p*p
    for t in range(4,16):
        v = [s.expand(p*v[max(i-1,0)]+q*(v[i+1] if i+1<len(v) else 0))
             for i in range(len(v)+1)]
        if t%2==0:
            j = t//2
            u -= cat(j)*p**(j+1)*q**(j-1)
        else:
            coeff_check(v[1]-u,0,t+1)
    print("Six initial odd signs passed.")

if __name__=="__main__":
    brackets()
    returns()
    differences()
    small_odds()
    print("All finite certificates passed. The general argument is in Even_Horizon.pdf.")
