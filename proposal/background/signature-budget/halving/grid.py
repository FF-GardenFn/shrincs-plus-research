"""Primary rectangular grid, calculated only after both regression gates."""
from math import expm1, isfinite, log
from settings import FLOORS, FAMILIES
import model as M
import layers as S
import solver as E
from regress import seed, check_admission
from export import dec, row, tsv

LIFETIMES=(20,25,30)
VERIFICATION=('V0','V1','V2','VU')
MULTIPLES=(1,2,4,8)

def coverage():
    for b in range(1,9):
        d=M.digits(b)
        assert d==d[::-1] and all(x<=y for x,y in zip(d[:len(d)//2],d[1:]))
    for q in LIFETIMES:
        kinds=S.alphabet(q,'mixed')
        assert min(k.n for k in kinds)>=E.MIN_ELEMENT
        # Even omitting the entire top signature leaf, its h joins and its
        # tip leaves at least (2^h-1)*(unit-1) work in the sibling subtrees.
        assert ((1<<E.HMAX)-1)*min(k.unit-1 for k in kinds)>8*E.D['p99']
        assert ((1<<(E.HMAX+1))-1)*min(k.unit-1 for k in kinds)>16*E.D['p99']
        assert max(3/(4*512),1/1024)<-expm1(-(128+q)*log(2)/65536)
    assert 17+16*(E.DMAX+1)*(E.MIN_ELEMENT+1)>E.MAXWIRE


def search(legacy):
    coverage()
    out={}
    for q in LIFETIMES:
        for f in FAMILIES:
            E.configure(q,f)
            candidates=[]
            for rule in VERIFICATION:
                for m in MULTIPLES:
                    for fl,exp in FLOORS.items():
                        key=q,f,rule,m,fl
                        if key in legacy:
                            r=legacy[key]  # just recomputed by the regression
                        else:
                            eligible=[r for r in (seed(q,f,fl,rule),*candidates)
                                      if r['reuse']>=exp and all(r[k]<=v for k,v in
                                         zip(E.KEYS,E.limits(rule,m,r['bytes'])))]
                            r=E.shortest(m,exp,min(eligible,key=lambda x:x['bytes']),rule=rule)
                        check_admission(q,f,rule,m,fl,r)
                        out[key]=r; candidates.append(r)
            print(f'CHECKED 2^{q} {f}: '+ '; '.join(
                rule+' '+', '.join('/'.join(str(out[q,f,rule,m,fl]['bytes'])
                                     for fl in FLOORS) for m in MULTIPLES)
                for rule in VERIFICATION),flush=True)
    assert len(out)==len(LIFETIMES)*len(FAMILIES)*len(VERIFICATION)*len(MULTIPLES)*len(FLOORS)
    return out


def record(key,r):
    q,f,rule,m,fl=key
    base=row((q,f,m,fl),r)
    d={}
    for k,v in base.items():
        if k=='cost_rule':
            d.update(verification_rule=rule,sign_multiple=m)
        elif k=='verify_avg_cap_cmp':
            d[k]=dec(E.D['avg']) if rule=='V0' else 'inf'
        elif k=='verify_max_cap_cmp':
            cap=E.vmax_at(rule,r['bytes'])
            d['verify_max_cap_cmp_at_size']=cap if isfinite(cap) else 'inf'
        else:
            d[k]=v
    d['sign_mean_x_draft']=dec(r['mean']/E.D['mean'])
    return d

def ledger(results):
    return tsv([record(key,r) for key,r in results.items()]).encode()
