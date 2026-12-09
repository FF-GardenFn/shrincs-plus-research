"""Re-evaluate the supplied round forest's coverage recurrence. No external tables."""
import sys
import json
import importlib.util
from pathlib import Path
from math import log2
from forests import ROUNDS, U_ROUND
from model import LIFE
sys.dont_write_bytecode = True
src=Path(__file__).resolve().parents[3]/'challenge/radical/g3b-work/occupancy.py'
spec=importlib.util.spec_from_file_location('source_occupancy',src)
occ=importlib.util.module_from_spec(spec)
spec.loader.exec_module(occ)


def mass(positions):
    """Upward-rounded binomial masses for LIFE draws; no floating-point tails."""
    u=occ.U
    b=occ.ceil(u*(positions-1),positions)
    x,n=u,LIFE
    while n:
        if n&1:
            x=occ.ceil(x*b,u)
        b=occ.ceil(b*b,u)
        n//=2
    pm=[x]
    for r in range(1,occ.C+2):
        pm.append(occ.ceil(pm[-1]*(LIFE-r+1),r*(positions-1)))
    assert LIFE < (occ.C+2)*(positions-1)//2  # tail from C+1 bounded by 2*p[C+1]
    return pm


def weighted(pred,positions):
    p=mass(positions)
    tot=2*p[-1]
    for q,(full,lo,up) in enumerate(pred):
        a=occ.bu(q,64)
        tot+=occ.rnd(p[q]*full)+occ.rnd(p[q]*a*lo,2)+occ.rnd(p[q]*a*up,2)+occ.rnd(p[q]*a*a,2)
    return tot


def check():
    assert ROUNDS == [occ.R0]+[occ.GL]*4+[occ.G]+[occ.GL]*5+[occ.F]
    upper,lower=list(map(occ.row,ROUNDS[:6])),list(map(occ.row,ROUNDS[6:]))
    pred=[occ.halves(q,upper,lower,True) for q in range(occ.C+1)]
    grand=sum(occ.sums(pred))
    at_life=sum(occ.sums(pred,LIFE))
    assert grand==U_ROUND
    assert at_life==1482972697366682177608533963147670
    print(f'CHECKED source load: coverage <= {grand}/2^{occ.B} ({occ.B-log2(grand):.9f} bits)')
    print(f'CHECKED 2^40 requests, 2^37 positions: <= {at_life}/2^{occ.B} ({occ.B-log2(at_life):.9f} bits)')
    assert weighted(pred,1<<37)==at_life
    out={}
    for h in range(37,73):
        for sites in (0,1,3):
            positions=((1<<h)*7**sites)//8**sites
            if positions>=1<<37:
                out[str(positions)]=weighted(pred,positions)
    (Path(__file__).resolve().parent/'round_coverage.json').write_text(json.dumps(out,indent=1)+'\n')
    print('CHECKED reweighted coverage bits for heights 37..42: '+
          ', '.join(f'{224-log2(out[str(1<<h)]):.3f}' for h in range(37,43)))


if __name__=='__main__':
    check()
