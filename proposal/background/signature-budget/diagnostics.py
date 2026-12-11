"""Counterfactual shorter-witness tests at the small budget; all other caps fixed."""
import solver as E
from checks import reuse_check

TESTS=('avg','max','mean','p99','kg','both_verify_x2','both_sign_x2','no_reuse_floor','no_counter_floor')

def diagnose(rows,floors,families=('stock','mixed')):
    out={}
    logq=20
    for family in families:
        for m in (1,2):
            for name,exp in floors.items():
                base=rows[logq,family,m,name]
                cap=base['bytes']-1
                for test in TESTS:
                    E.configure(logq,family,relax_abort=test=='no_counter_floor' and family=='mixed')
                    r=None
                    if test=='no_counter_floor' and family!='mixed':
                        pass # these suites have no counter
                    elif test=='no_reuse_floor':
                        r=E.find(m,0.,cap)
                    elif test=='both_verify_x2':
                        r=E.find(m,exp,cap,verify_boost=2)
                    elif test=='both_sign_x2':
                        # Double the two signing caps again, leave keygen intact.
                        r=E.find(m,exp,cap,sign_boost=2)
                    elif test=='no_counter_floor':
                        r=E.find(m,exp,cap)
                    else:
                        r=E.find(m,exp,cap,omit=(test,))
                    if r:
                        assert r['bytes']<base['bytes']
                        assert r['reuse']>=exp or test=='no_reuse_floor'
                        assert r['abort']>=128 or test=='no_counter_floor'
                        for k,v in zip(E.KEYS,E.caps(m)):
                            lim=v*2 if test=='both_sign_x2' and k in ('mean','p99') else v
                            if test=='both_verify_x2' and k in ('avg','max'): lim=2*v
                            assert k==test or r[k]<=lim
                        reuse_check(r,logq)
                        if test in E.KEYS: assert r[test]>dict(zip(E.KEYS,E.caps(m)))[test]
                        if test=='no_counter_floor': assert r['abort']<128
                        if test=='no_reuse_floor': assert r['reuse']<exp
                    out[family,m,name,test]=r
    return out

def half_ceiling():
    """Reverse the optimization at the claimed half-size: maximize raw reuse bits."""
    from math import nextafter, inf
    from settings import HALF
    out={}
    for fam in ('stock','mixed'):
        E.configure(20,fam)
        for mult in (1,2):
            lo=0.;hi=128.; best=E.find(mult,lo,HALF)
            assert best and not E.find(mult,hi,HALF)
            lo=best['reuse']
            while hi-lo>.02:
                x=(lo+hi)/2
                r=E.find(mult,x,HALF)
                if r: best=r; lo=r['reuse']
                else: hi=x
            while True:
                # Finite forest/filter set. Moving by one representable bit
                # value excludes every tie, including the incumbent.
                r=E.find(mult,nextafter(lo,inf),HALF)
                if r is None: break
                assert r['reuse']>lo; lo=r['reuse'];best=r
            reuse_check(best,20)
            out[fam,mult]=best
    return out
