from math import cos, pi, log, ceil
from collections import Counter
import cmath
c = sum(1-cos(2*pi/2**r) for r in range(1,54))
print('c=', c, ' floating cluster audit; exact walk counts')
for t in range(3,15):
    q=2**t-1
    phases=[cmath.exp(2j*pi*a/q) for a in range(q)]
    for L in range(2,min(6,t)+1):
        cl=sum(1-cos(2*pi*(0.5-2**(-L))/2**r) for r in range(L))
        counts=Counter()
        for a in range(1,q):
            w=f'{a:0{t}b}'
            changes=[i for i in range(t) if w[i]!=w[(i+1)%t]]
            R=len(changes)
            K=sum((changes[(j+1)%R]-changes[j])%t>=L for j in range(R))
            counts[R,K]+=1
            m=sum(phases[(a<<j)%q] for j in range(t))/t
            D=t*(1-m.real)
            assert D+1e-9>=max(R,K*cl)
            assert abs(m)**2*(1+2*D/t)<=1+1e-9
            if not K: assert R*L>t
        assert all(v<=2*t**K*(2*L)**R for (R,K),v in counts.items() if K)
    target=t*log(t)/(2*c)
    times=sorted(set([max(0,round(f*target)) for f in (.5,1,1.5,2,3)]))
    p=[0]*q;p[0]=1
    tv=[]
    for k in range(max(times)+1):
        if k in times:
            num=sum(abs(q*x-t**k) for x in p)
            tv.append((k,round(num/(2*q*t**k),6)))
        if k<max(times):
            p=[sum(p[(x-(1<<j))%q] for j in range(t)) for x in range(q)]
    print(t, 'target',round(target,4), 'TV',tv,flush=True)
