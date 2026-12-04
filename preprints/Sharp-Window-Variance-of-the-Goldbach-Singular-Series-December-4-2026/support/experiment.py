from fractions import Fraction as F
from math import prod,gcd,isqrt
from collections import defaultdict

def check(ps):
    P=prod(ps); C=prod(F(p*(p-2),(p-1)**2) for p in ps)
    b={1:F(1)}
    for p in ps: b.update({d*p:v/(p-2) for d,v in list(b.items())})
    a=defaultdict(F)
    for d,x in b.items():
        for e,y in b.items(): a[gcd(d,e)]+=C*C*x*y/(d*e)
    v=lambda H:sum(c*(H%g)*(g-H%g) for g,c in a.items())
    peak=(prod(1+F(p+1,(p-1)**3) for p in ps)-1)/4
    vals=[v(H) for H in range(P)]
    assert max(vals)==peak and v((P-1)//2)==peak and v(0)==0
    seq=[C*sum(x for d,x in b.items() if n%d==0)-1 for n in range(P)]
    assert sum(seq)==0
    pref=[F(0)]
    for x in seq*2: pref.append(pref[-1]+x)
    hs=range(P) if P<=105 else [0,1,2,3,7,15,31,105,(P-1)//2,(P+1)//2,P-1]
    for H in hs:
        direct=sum((pref[m+H]-pref[m])**2 for m in range(P))/P
        assert direct==v(H),(ps,H,direct,v(H))
    print('primes',ps,'P',P,'all formula windows',P,'direct windows',len(hs),'peak',peak,'approx',float(peak),'maximizers', [i for i,x in enumerate(vals) if x==peak],flush=True)
for ps in ([3],[3,5],[3,5,7],[3,5,7,11]):check(ps)
y=10000
sieve=bytearray(b'\x01')*(y+1); sieve[:2]=b'\x00\x00'
for p in range(2,isqrt(y)+1):
    if sieve[p]:sieve[p*p:y+1:p]=b'\x00'*((y-p*p)//p+1)
K=prod(1+F(p+1,(p-1)**3) for p in range(3,y+1) if sieve[p])
s=F(1,y-1)+F(1,(y-1)**2)
lo=(K-1)/4; hi=(K/(1-s)-1)/4
print('rigorous enclosing decimals:',float(lo),float(hi),'using exact rational endpoints; rounded displays only')
print('PASS')
