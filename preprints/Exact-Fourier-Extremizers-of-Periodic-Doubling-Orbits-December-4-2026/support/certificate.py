"""Rigorous finite check of the single-defect extremizer, t=2..56.
Uses integer arithmetic and rational Machin intervals; no float decisions.
Run: python3 certificate.py
Sections 2-4 in ../build/source/main.tex justify pruning by cyclic run count.
"""
from fractions import Fraction
from math import factorial
from itertools import combinations
from functools import lru_cache
S=10**18
E=1000
def atan_interval(n,k=32):
    a=sum((Fraction((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(k)),Fraction(0))
    b=a+Fraction((-1)**k,(2*k+1)*n**(2*k+1))
    return min(a,b),max(a,b)
a,b=atan_interval(5);c,d=atan_interval(239)
PI_LO=16*a-4*d
PI_HI=16*b-4*c
assert 3<PI_LO<PI_HI<Fraction(22,7)
assert PI_HI-PI_LO<Fraction(1,S)
assert S*4**40<factorial(40) and S*4**41<factorial(41)
# The angle x=X/S differs from the exact positive angle by <2/S.
# For cos Taylor terms k=0..19, rounding recurrence error <1 at k=1,
# and thereafter <=(5/6)*previous+1, hence <=6 scaled units each.
# For sin, recurrence after first rounded term has ratio <=1/2.
# Taylor remainder <1/S. Both trig functions are 1-Lipschitz.
# Total error < 20*6+1+2 < E per component in scaled units.
@lru_cache(maxsize=200000)
def positive_trig(r,q):
    assert 0<=2*r<=q
    x=(2*PI_LO.numerator*r*S)//(PI_LO.denominator*q)
    assert 0<=x and x*x<10*S*S
    xx=x*x
    ct=S;st=x;co=ct;si=st
    for k in range(1,20):
        ct=(-ct*xx)//(S*S*(2*k-1)*(2*k))
        st=(-st*xx)//(S*S*(2*k)*(2*k+1))
        co+=ct;si+=st
    return co,si
def norm_bounds(t,a):
    q=(1<<t)-1
    re=im=0
    for _ in range(t):
        if 2*a<=q:r,i=positive_trig(a,q)
        else:r,i=positive_trig(q-a,q);i=-i
        re+=r;im+=i
        a=(2*a)%q
    err=t*E
    lo=max(abs(re)-err,0)**2+max(abs(im)-err,0)**2
    hi=(abs(re)+err)**2+(abs(im)+err)**2
    return lo,hi
def words(t,r):
    # Rotate any mixed word to begin with a 1-run; all positive compositions
    # of t into r even alternating run lengths represent all orbits.
    for cuts in combinations(range(1,t),r-1):
        ends=(0,)+cuts+(t,)
        lengths=tuple(y-x for x,y in zip(ends,ends[1:]))
        if r==2 and min(lengths)==1:continue
        # Avoid duplicate cyclic rotations and bit complements. Correctness
        # does not depend on this optimization: comparison is optional.
        if lengths!=min(lengths[k:]+lengths[:k] for k in range(r)):continue
        a=0
        for j,n in enumerate(lengths):
            a=(a<<n)+((1<<n)-1 if j%2==0 else 0)
        yield a
def check():
    checked=0
    for t in range(2,57):
        if t==4:
            print("t= 4 exact analytic exception; see ../build/source/main.tex",flush=True)
            continue
        lo,_=norm_bounds(t,1)
        assert lo>0
        # G0 <= t-lo/(t*S²). Thus D <= t*(t²*S²-lo)/(2*lo).
        d_num=t*(t*t*S*S-lo);d_den=2*lo
        assert d_num>=0
        rmax=min(t,d_num//d_den)
        count=0;minmargin=None
        if d_num>=4*d_den:
            for r in range(2,rmax+1,2):
                for a in words(t,r):
                    _,hi=norm_bounds(t,a)
                    margin=lo-hi
                    assert margin>0,(t,a,r,margin)
                    minmargin=margin if minmargin is None else min(margin,minmargin)
                    count+=1
        checked+=count
        print(f't={t:2d} max_R={rmax:2d} checked={count:5d} min_scaled_margin={minmargin}',flush=True)
        positive_trig.cache_clear()
    print('PASS: t=2..56 (t=4 handled analytically); nonsingle-defect representatives checked:',checked)
if __name__=='__main__':check()
