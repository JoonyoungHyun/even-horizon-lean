"""Supplemental tests. Not used as lemmas in the proof."""
from verify import gaps, check, cat
from fractions import Fraction as F

def odd_weights(a,d,n):
    live={1:1}
    for step in range(1,n):
        nxt={}
        for i,w in live.items():
            for j,b in [(max(i-1,0),a),(i+1,d-a)]:
                nxt[j]=nxt.get(j,0)+w*b
        if step%2:
            yield nxt.pop(1,0)
        live=nxt

def compare(m):
    # Find a rational just above the current even root using integer decisions.
    d=10**10
    lo,hi=49*d//100,d//2
    n=2*m+2
    while hi-lo>1:
        a=(lo+hi)//2
        if list(gaps(a,d,2*m))[-1]>0:
            lo=a
        else:
            hi=a
    a=hi
    opt=[0]+list(gaps(a,d,n))
    base=[0]+list(gaps(a,d,n,True))
    check(all(opt[t]<0 for t in range(4,n,2)))
    weights=list(odd_weights(a,d,n))
    for t in [n-2,n]:
        parts=[h*max(0,base[t-2*l+1]) for l,h in enumerate(weights,1) if t-2*l+1>=5]
        check(base[t]-opt[t]==sum(parts))
        check(not any(parts[9:]))
    scale=cat(m)*(a*(d-a))**m*d*d
    check(10000*(opt[n]-opt[n-2]*d*d)>72*scale)
    print("Horizon %d, p=%d/%d, exact Bellman and odd-return values agree."%(2*m,a,d))

if __name__=="__main__":
    for m in [50,51,60,75,100,160,200]:
        compare(m)
