"""Recompute the SHRINCS stateless signature budget tables. Python stdlib, serial."""
import argparse
from time import perf_counter
import model as M
import solver as E
from checks import ROOT, closed, grid_checks, regression, reuse_check

from settings import BUDGETS,FLOORS,FAMILIES,VARIANTS,RULES

def primary(reg,extras=True):
    out={}
    families=FAMILIES+(VARIANTS if extras else ())
    for logq in BUDGETS:
        for fam in families:
            E.configure(logq,fam)
            for mult in RULES:
                for floor,exp in FLOORS.items():
                    params=E.REC if fam=='mixed' and floor=='128' else E.REVIEW11 if fam=='mixed' else M.DRAFT
                    seed=E.winner(params,logq)
                    if logq==M.DRAFT_LOGQ and fam=='mixed' and mult==1:
                        r=reg[1 if floor=='128' else 2]
                    else:
                        r=E.shortest(mult,exp,seed)
                    reuse_check(r,logq)
                    assert r['abort']>=128 and r['reuse']>=exp
                    assert all(r[k]<=v for k,v in zip(E.KEYS,E.caps(mult)))
                    if fam in FAMILIES:
                        print(f"CHECKED 2^{logq} {fam} {mult}x {floor}: {r['bytes']} B",flush=True)
                    out[logq,fam,mult,floor]=r
    return out

def generate():
    from audit import audit
    from diagnostics import diagnose,half_ceiling
    from export import row,tsv,beyond_rows,diag_records,half_records
    from report import render
    from runinfo import runs
    reg=regression()
    grid_checks(BUDGETS)
    rows=primary(reg)
    seen=set()
    for (q,f,m,fl),r in rows.items():
        key=(q,tuple(map(tuple,r['layers'])),r['a'],r['k'],r['g'])
        if key not in seen: audit(r,q);seen.add(key)
    print('CHECKED independent costs, two-sided P99 brackets and closed form for all winner rows',flush=True)
    over=beyond_rows(rows,FAMILIES)
    others=beyond_rows(rows,VARIANTS)
    diag=diagnose(rows,FLOORS)
    ceiling=half_ceiling()
    for r in ceiling.values(): audit(r,20)
    payload={'results.tsv':tsv([row(k,r) for k,r in rows.items() if k[1] in FAMILIES]),
             'beyond.tsv':tsv(over),'sensitivity.tsv':tsv(diag_records(rows,diag)),
             'half-wire.tsv':tsv(half_records(ceiling)),
             'stock-controls.tsv':tsv([row(k,r) for k,r in rows.items() if k[1] in VARIANTS]),
             'stock-controls-beyond.tsv':tsv(others),'REPORT.md':render(reg,rows,over,diag,ceiling)}
    payload={k:v.encode('utf-8') for k,v in payload.items()}
    payload['RUNS.md']=runs(payload)
    return payload

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--regression-only',action='store_true')
    group.add_argument('--runs-only',action='store_true')
    group.add_argument('--logq',type=int,metavar='N',help='print one cell at a lifetime of 2^N, for 20 <= N <= 40')
    parser.add_argument('--family',choices=FAMILIES+VARIANTS,default='mixed')
    parser.add_argument('--rule',type=int,choices=RULES,default=1)
    parser.add_argument('--floor',choices=tuple(FLOORS),default='draft')
    args=parser.parse_args()
    start=perf_counter()
    if args.regression_only: regression()
    elif args.logq is not None:
        from export import row,tsv
        q,f,m,fl=args.logq,args.family,args.rule,args.floor
        if not min(BUDGETS)<=q<=max(BUDGETS): parser.error('logq outside the certified interval')
        reg=regression(); grid_checks((q,)); E.configure(q,f)
        seed=E.winner(E.REVIEW11 if f=='mixed' else M.DRAFT,q)
        r=(reg[1 if fl=='128' else 2] if (q,f,m)==(M.DRAFT_LOGQ,'mixed',1)
           else E.shortest(m,FLOORS[fl],seed))
        reuse_check(r,q); print(tsv([row((q,f,m,fl),r)]),end='')
    elif args.runs_only:
        from runinfo import runs,PRODUCTS
        (ROOT/'RUNS.md').write_bytes(runs({p:(ROOT/p).read_bytes() for p in PRODUCTS}))
    else:
        for name,data in generate().items(): (ROOT/name).write_bytes(data)
    print(f'CHECKED wall {perf_counter()-start:.3f} s',flush=True)
if __name__=='__main__': main()
