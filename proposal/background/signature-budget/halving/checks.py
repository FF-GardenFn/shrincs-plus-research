"""Regression against published numbers and the supplied independent closed form."""
import csv
from decimal import Decimal, localcontext
from functools import lru_cache
from pathlib import Path
import re
import runpy
import model as M
import solver as E

ROOT=Path(__file__).resolve().parent
PROPOSAL=ROOT.parents[2]
with localcontext():
    SIGMA=runpy.run_path(str(ROOT/'closed-form-check.py'))['sigma']

@lru_cache(None)
def closed(logq,H,a,k,g):
    # The source takes k+1 alternating terms. Keep ample guard digits past the
    # small residual, including losses in log(1-x) and the binomial coefficients.
    with localcontext() as ctx:
        ctx.prec=max(110,85+(k*2+2)//3)
        p=SIGMA(H,a,k,Decimal(1<<logq))
        assert 0<p and p<=1+Decimal(10)**(5-ctx.prec)
        return float(-p.ln()/Decimal(2).ln()+g)

def reuse_check(r,logq):
    H=sum(h for h,*_ in r['layers'])
    cf=closed(logq,H,r['a'],r['k'],r['g'])
    assert abs(r['reuse']-cf)<2e-9,(logq,H,r['a'],r['k'],r['g'],r['reuse'],cf)
    return cf

def regression():
    q=M.DRAFT_LOGQ
    spec=(PROPOSAL/'spec/SHRINCS.md').read_text()
    assert [int(re.search('CONST START '+k+r' -->(\d+)<!-- CONST END',spec)[1]) for k in
            ('SPHX_LAYER_COUNT','SPHX_XMSS_HEIGHT','WOTS_TW_CHAIN_BITS','SPHX_FORS_HEIGHT','SPHX_FORS_COUNT')]==[5,9,4,13,10]
    E.configure(q,'mixed')
    with (PROPOSAL/'mixed-layers/candidates.tsv').open() as fp:
        controls=list(csv.DictReader(fp,delimiter='\t'))
    rows=[]
    for label,args,size in [('draft',M.DRAFT,5777),('recommended',E.REC,5115),('reserve2',E.REVIEW11,5131)]:
        r=E.winner(args,q)
        handle=','.join(f'{h}:{m}{b}{s:+d}' for h,m,b,s in r['layers'])
        old=next(c for c in controls if c['bottom_to_top_(height_mode_bits_offset)']==handle and
                 [int(c[key]) for key in ('fors_height','count','filter_bits')]==[r['a'],r['k'],r['g']])
        assert r['bytes']==size
        for key in ('bytes','avg','max','mean','p99','kg','reuse','abort','margin','tunable_margin','tail_before','tail_at'):
            # Integers must match exactly. A float may differ in its last printed digit between Python builds
            # (the published ledger was written at full precision), so floats are compared to one part in 10^12.
            ref=float(old[key])
            assert r[key]==ref or abs(r[key]-ref)<=1e-12*max(1.0,abs(ref)),(label,key,r[key],old[key])
        reuse_check(r,q)
        from audit import audit
        audit(r,q)
        if label!='draft':
            exp=128 if label=='recommended' else E.DRAFT_EXP
            assert r['reuse']>=exp and r['abort']>=128 and all(r[k]<=E.D[k] for k in E.KEYS)
            assert E.find(1,exp,size-1) is None and E.find(1,exp,size)['bytes']==size
        rows.append(r)
        print(f"CHECKED regression {label}: {size} B, V {r['avg']:.3f}/{r['max']}, "
              f"sign {r['mean']:.3f}/{r['p99']}, KG {r['kg']}, g={r['g']}, reuse {r['reuse']-128:+.6f}",flush=True)
    assert round(rows[0]['avg'],3)==1577.615 and round(rows[0]['mean'])==1707229
    return rows

if __name__=='__main__': regression()
