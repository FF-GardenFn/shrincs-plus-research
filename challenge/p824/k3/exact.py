"""Directed rational powers and exact inverse prices for the exponential moments."""
from fractions import Fraction as F
from math import ceil

LIMIT = 65536

def power_interval(x,n,prec=224):
    unit=1<<prec
    def run(up):
        def mul(a,b):return (a*b+(unit-1 if up else 0))//unit
        k=n; a=ceil(x*unit) if up else int(x*unit); y=unit
        while k:
            if k&1:y=mul(y,a)
            k//=2
            if k:a=mul(a,a)
        return F(y,unit)
    return run(False),run(True)

def max_extra(ratio,budget):
    # To avoid raising a ratio >1 to millions, compare a small root via bisection.
    unit=1<<160; lo,hi=unit,unit+unit//100
    while hi-lo>1:
        mid=(lo+hi)//2; a,b=power_interval(F(mid,unit),budget)
        if b<LIMIT:lo=mid
        elif a>LIMIT:hi=mid
        else: raise ArithmeticError('increase precision')
    def ok(k):
        a=power_interval(F(lo,unit),k)[0]; b=power_interval(F(hi,unit),k)[1]
        if b<=ratio:return True
        if a>ratio:return False
        raise ArithmeticError('increase precision')
    low,high=0,1
    while ok(high):low,high=high,2*high
    while high-low>1:
        mid=(high+low)//2
        if ok(mid):low=mid
        else:high=mid
    return low

