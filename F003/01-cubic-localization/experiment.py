from itertools import combinations, combinations_with_replacement
from collections import defaultdict
from math import sqrt
a,k=21,4
for j in range(8):
    N=21+3*k*k
    U=[N+a,N-a,N+3,N-3]
    V=[N+3+k,N+3-k,N+4,N+2]
    assert a*a-19*k*k==137
    assert min(U+V)>0 and len(set(U+V))==8
    assert sum(x**3 for x in U)==sum(x**3 for x in V)
    assert sum(U)-sum(V)==-12
    for e in (1,2):
        p=lambda s:{x**e+y**e for x,y in combinations(s,2)}
        assert not (p(U)&p(V))
    print(j,N,a,k,a/sqrt(N))
    a,k=170*a+741*k,39*a+170*k
# Exact exhaustive tests of the sufficient criterion; no floating comparisons.
checked=0
for N in range(1,121):
    for H in range(N):
        if 9*N*N<=12*N*H*H+8*H**3: break
        fibers={}
        for U in combinations_with_replacement(range(N-H,N+H+1),4):
            w=sum(x**3 for x in U)
            s=sum(U)
            assert fibers.setdefault(w,s)==s,(N,H,U)
        checked+=1
print('rigid windows exhaustively checked:',checked)
from fractions import Fraction
for m in range(3,1004):
    t=3*m
    N=6*m*m+20*m+19
    H=t+10
    U=[N+t,N-t,N+t+10,N-t-10]
    V=[N+3,N+4,N+5,N-6]
    assert len(set(U+V))==8 and min(U+V)>0
    assert all(abs(x-N)<=H for x in U+V)
    assert sum(U)-sum(V)==-6
    assert sum(x**3 for x in U)==sum(x**3 for x in V)
    for e in (1,2):
        p=lambda s:{x**e+y**e for x,y in combinations(s,2)}
        assert not (p(U)&p(V)), (m,e)
    if m in (3,10,100,1000): print('sharp family',m,N,H,H/sqrt(N),Fraction(H*H,N))
print('sharp family: 1001 exact far witnesses')
checked=0
for N in range(1,121):
    for H in range(N):
        if 18*N*N<=12*N*H*H+8*H**3: break
        fibers={}
        for U in combinations_with_replacement(range(N-H,N+H+1),4):
            w=sum(x**3 for x in U);s=sum(U)
            assert fibers.setdefault(w,s)==s,(N,H,U)
        checked+=1
print('mod-six rigid windows exhaustively checked:',checked)
