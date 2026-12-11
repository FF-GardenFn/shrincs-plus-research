"""Mandatory gates. References are compared AFTER independently finding the sizes."""
import csv
from functools import lru_cache
import json

import model as M
import solver as E
from checks import ROOT, PROPOSAL, regression as draft_controls, reuse_check
from export import row, tsv
from settings import BUDGETS, FAMILIES, FLOORS, RULES


def seed(q,f,fl,rule):
    if f=='mixed':
        args=E.REC if fl=='128' else E.REVIEW11
    else:
        args=E.STOCK_BLOCK_SEED if rule=='V1' else M.DRAFT
    return E.winner(args,q)


def check_admission(q,f,rule,m,fl,r):
    from layers import fields
    hs=r['layers']
    assert r['abort']>=128 and r['reuse']>=FLOORS[fl]
    assert fields(sum(h for h,*_ in hs),hs[0][0],r['a'],r['k'],r['g'])
    if f=='stock':
        assert r['g']==0 and all(x[1]=='T' and x[2]==hs[0][2] for x in hs)
    assert all(r[k]<=v for k,v in zip(E.KEYS,E.limits(rule,m,r['bytes'])))
    reuse_check(r,q)


@lru_cache(None)
def regressions():
    if not __debug__: raise RuntimeError('Run without -O: the comparisons use assertions.')
    from audit import audit
    ctrl=draft_controls()
    old=[]
    results={}
    for q in BUDGETS:
        for f in FAMILIES:
            E.configure(q,f)
            for m in RULES:
                for fl,exp in FLOORS.items():
                    if (q,f,m)==(M.DRAFT_LOGQ,'mixed',1):
                        # The earlier run retained the two published witnesses
                        # at this size. draft_controls() already excluded size-1.
                        r=ctrl[1 if fl=='128' else 2]
                    else:
                        r=E.shortest(m,exp,seed(q,f,fl,'V0'))
                    check_admission(q,f,'V0',m,fl,r)
                    old.append(row((q,f,m,fl),r))
                    results[q,f,'V0',m,fl]=r
    payload=tsv(old).encode()
    ref=(ROOT.parent/'results.tsv').read_bytes()
    assert payload==ref, 'V0 regression failed: regenerated legacy TSV differs'
    print(f'CHECKED V0: all {len(old)} legacy rows reproduce byte for byte.',flush=True)

    with (PROPOSAL/'background/signing-frontier/frontier.tsv').open() as fp:
        refs={(r['regime'],int(r['sign_multiple'])):r for r in csv.DictReader(fp,delimiter='\t')
              if r['regime'] in ('V1','V2') and r['sign_multiple'] in ('1','2','4')
              and r['reuse_floor_bits']=='2.237718'}
    controls={'V1':(5099,4809,4505),'V2':(4925,4539,4265)}
    q=M.DRAFT_LOGQ; f='mixed'; fl='draft'
    E.configure(q,f)
    for rule,sizes in controls.items():
        for m,n in zip((1,2,4),sizes):
            r=E.shortest(m,FLOORS[fl],seed(q,f,fl,rule),rule=rule)
            check_admission(q,f,rule,m,fl,r)
            audit(r,q)
            ref=refs[rule,m]
            assert r['bytes']==n==int(ref['sig_bytes']), (rule,m,r['bytes'],n)
            assert r['layers']==json.loads(ref['layers_bottom_to_top_h_mode_b_offset']), (rule,m,r,ref)
            for k,col in (('a','FORS_height_a'),('k','FORS_trees_k'),('g','filter_bits_g'),
                          ('max','verify_max_cmp'),('p99','sign_p99_cmp'),('kg','stateless_keygen_cmp')):
                assert r[k]==int(ref[col]), (rule,m,k,r[k],ref[col])
            for k,col in (('avg','verify_avg_cmp'),('mean','sign_mean_cmp'),
                          ('abort','lifetime_abort_exponent_bits'),('reuse','reuse_margin_bits')):
                x=r[k]-(128 if k=='reuse' else 0)
                assert f'{x:.9f}'==ref[col], (rule,m,k,x,ref[col])
            assert E.vmax_at(rule,n)==int(ref['verify_max_cap_cmp_at_size'])
        print(f'CHECKED 2^40 {rule} draft floor, 1/2/4x: '+', '.join(map(str,sizes))+' B; witnesses and costs match.',flush=True)
    return results
