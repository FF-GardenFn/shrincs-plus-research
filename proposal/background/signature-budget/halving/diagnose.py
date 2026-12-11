"""Separate security, cost and verification limits at the small-budget minimum."""
from math import inf, nextafter
import solver as E
from checks import reuse_check
from settings import FLOORS, HALF
from export import H, dec, js, tsv

TESTS=('no_mean','no_p99','no_kg','double_sign_only','no_reuse_floor','no_counter_floor')

def diagnoses(rows):
    out={}
    for rule in ('V2','VU'):
        for fl,exp in FLOORS.items():
            q=20; m=8; family='mixed'
            b=rows[q,family,rule,m,fl]['bytes']
            for test in (*TESTS, *(('no_verify',) if rule=='V2' else ())):
                E.configure(q,family,relax_abort=test=='no_counter_floor')
                omit={'no_mean':('mean',),'no_p99':('p99',),'no_kg':('kg',),
                      'no_verify':('max',)}.get(test,())
                boost=2 if test=='double_sign_only' else 1
                e=0 if test=='no_reuse_floor' else exp
                r=E.find(m,e,b-1,omit=omit,sign_boost=boost,rule=rule,wire_limit=b-1)
                if r:
                    assert r['bytes']<b and r['reuse']>=e
                    assert test=='no_counter_floor' or r['abort']>=128
                    caps=dict(zip(E.KEYS,E.limits(rule,m,r['bytes'])))
                    assert all(r[k]<=v*(boost if k in ('mean','p99') else 1)
                               for k,v in caps.items() if k not in omit)
                    if omit: assert r[omit[0]]>caps[omit[0]]
                    if test=='no_counter_floor': assert r['abort']<128
                    if test=='no_reuse_floor': assert r['reuse']<exp
                    if test=='double_sign_only': assert any(r[k]>caps[k] for k in ('mean','p99'))
                    reuse_check(r,q)
                out[rule,fl,test]=(b-1,r)
    E.configure(20,'mixed')
    # VU, 8x includes every small-budget design that meets any of the grid's
    # cost rules, and mixed contains stock. Reverse the wire optimization.
    def try_floor(x):
        return E.find(8,x,HALF,rule='VU',wire_limit=HALF)
    best=try_floor(0)
    assert best and try_floor(128) is None
    lo=best['reuse']; hi=128.
    while hi-lo>.02:
        r=try_floor((lo+hi)/2)
        if r: best=r; lo=r['reuse']
        else: hi=(lo+hi)/2
    while True:
        r=try_floor(nextafter(lo,inf))
        if not r: break
        assert r['reuse']>lo
        best=r; lo=r['reuse']
    reuse_check(best,20)
    assert best['abort']>=128 and all(best[k]<=v for k,v in zip(E.KEYS,E.limits('VU',8,best['bytes'])))
    out['VU','none','max_reuse_at_half']=(HALF,best)
    return out


def diagnostic_ledger(diag):
    records=[]
    for (rule,fl,test),(wire,r) in diag.items():
        rec=dict(label='CHECKED',log2_budget=20,family='mixed',verification_rule=rule,
                 sign_multiple=8,reuse_floor=fl,test=test,wire_limit_bytes=wire,
                 exists='yes' if r else 'no')
        data=dict(sig_bytes=r['bytes'],layers_bottom_to_top_h_mode_b_offset=js(r['layers']),
                  total_height_H=H(r),fors_height_a=r['a'],fors_count_k=r['k'],
                  filter_bits_g=r['g'],verify_avg_cmp=dec(r['avg']),verify_max_cmp=r['max'],
                  sign_mean_cmp=dec(r['mean']),sign_p99_cmp=r['p99'],stateless_keygen_cmp=r['kg'],
                  reuse_exponent_bits=dec(r['reuse']),closed_form_reuse_bits=dec(reuse_check(r,20)),
                  any_lifetime_failure_bits=dec(r['abort'])) if r else dict.fromkeys(
                      ('sig_bytes','layers_bottom_to_top_h_mode_b_offset','total_height_H','fors_height_a',
                       'fors_count_k','filter_bits_g','verify_avg_cmp','verify_max_cmp','sign_mean_cmp',
                       'sign_p99_cmp','stateless_keygen_cmp','reuse_exponent_bits','closed_form_reuse_bits',
                       'any_lifetime_failure_bits'),'')
        records.append(dict(**rec,**data))
    return tsv(records).encode()
