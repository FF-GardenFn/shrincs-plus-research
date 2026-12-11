"""Replay the search in memory, compare exact bytes, independently read the saved results."""
import csv
from itertools import product
import json
from math import inf
from time import perf_counter

from audit import audit
from checks import ROOT, closed
from diagnose import TESTS
from grid import FAMILIES, FLOORS, LIFETIMES, MULTIPLES, VERIFICATION
from half import generate
import layers as L
import model as M
import solver as E

def records(name):
    with (ROOT/name).open(encoding='utf-8',newline='') as fp:
        return list(csv.DictReader(fp,delimiter='\t'))

def equal(x,y):
    x,y=float(x),float(y)
    assert x==y or abs(x-y)<2e-9, (x,y)

def read_witness(t):
    q=int(t['log2_budget'])
    desc=json.loads(t['layers_bottom_to_top_h_mode_b_offset'])
    a,k,g=(int(t[x]) for x in ('fors_height_a','fors_count_k','filter_bits_g'))
    H=sum(h for h,*_ in desc)
    assert all(1<=h<=32 and 1<=b<=8 for h,mode,b,s in desc)
    assert 1<=a<=32 and 1<=k<=1<<(32-a) and 0<=g
    assert int(t['total_height_H'])==H and L.fields(H,desc[0][0],a,k,g)
    layers=M.spec_layers(desc)
    r=dict(layers=desc,a=a,k=k,g=g,**M.score(layers,a,k,g,q))
    # closed() invokes sigma from the local closed-form-check.py with q=2^logq.
    cf=closed(q,H,a,k,g)
    for name in ('reuse_exponent_bits','closed_form_reuse_bits'): equal(cf,t[name])
    if 'reuse_margin_bits' in t: equal(cf-128,t['reuse_margin_bits'])
    equal(cf,r['reuse']); equal(t['any_lifetime_failure_bits'],r['abort'])
    for col,key in (('sig_bytes','bytes'),('verify_avg_cmp','avg'),('verify_max_cmp','max'),
                    ('sign_mean_cmp','mean'),('sign_p99_cmp','p99'),('stateless_keygen_cmp','kg')):
        equal(t[col],r[key])
    return layers,r,cf

def check_primary():
    seen={}; audited=set()
    # The reference exponent is separately evaluated from its published geometry.
    draft_cf=closed(40,45,13,10,0)
    equal(draft_cf,FLOORS['draft'])
    for t in records('half.tsv'):
        q,f,rule,m,fl=(int(t['log2_budget']),t['family'],t['verification_rule'],
                       int(t['sign_multiple']),t['reuse_floor'])
        key=q,f,rule,m,fl
        assert key not in seen and t['label']=='CHECKED' and t['btc_label']=='DERIVED'
        layers,r,cf=read_witness(t)
        a,k,g=r['a'],r['k'],r['g']; b=r['bytes']; vm=r['max']
        sigkey=q,tuple(map(tuple,r['layers'])),a,k,g
        if sigkey not in audited:
            audit(r,q)
            audited.add(sigkey)
        assert int(t['layer_count'])==len(layers) and int(t['signatures_per_key'])==1<<q
        if f=='stock':
            assert g==0 and all(c.mode=='T' and c.b==layers[0][1].b for h,c in layers)
        for col,ls in (('layer_radices',[c.w for _,c in layers]),
                       ('layer_chain_counts',[c.n for _,c in layers]),
                       ('fixed_sum_targets',[len(M.digits(c.b))//2+c.offset if c.p else None for _,c in layers]),
                       ('layer_counter_width_bytes',[2*bool(c.p) for _,c in layers])):
            assert json.loads(t[col])==ls
        floor=128 if fl=='128' else draft_cf
        equal(t['reuse_floor_exponent_bits'],floor); assert cf>=floor and r['abort']>=128
        cx=M.bits_union([c.miss for _,c in layers if c.p])-q
        fx=M.filter_miss(g)-q
        equal(t['counter_lifetime_failure_bits'],cx); equal(t['filter_lifetime_failure_bits'],fx)
        equal(t['any_lifetime_failure_bits'],M.bits_union((cx,fx)))
        equal(t['any_lifetime_failure_margin_bits'],r['abort']-128)
        equal(t['full_screen_margin_bits'],min(128,cf,r['abort'])-128)
        assert int(t['fixed_target_bits'])==128 and int(t['any_prior_full_digest_bits'])==256-q
        equal(t['p_sign_gt_p99_minus_one'],r['tail_before']); equal(t['p_sign_gt_p99'],r['tail_at'])
        assert float(t['p_sign_gt_p99_minus_one'])>.01>=float(t['p_sign_gt_p99'])
        wt=b+550+90; n=4_000_000//wt
        maxcap={'V0':E.D['max'],'V1':(4_000_000//616)*197//n,
                'V2':127*(50+90+b)//50,'VU':inf}[rule]
        avgcap=E.D['avg'] if rule=='V0' else inf
        equal(t['verify_avg_cap_cmp'],avgcap);equal(t['verify_max_cap_cmp_at_size'],maxcap)
        assert r['avg']<=avgcap and vm<=maxcap
        for op,col in (('mean','sign_mean_cap_cmp'),('p99','sign_p99_cap_cmp'),('kg','keygen_cap_cmp')):
            equal(t[col],m*E.D[op]); assert r[op]<=m*E.D[op]
        if rule=='V1': assert n*vm<=(4_000_000//616)*197
        if rule=='V2': assert 50*vm<=127*(50+90+b)
        equal(t['pct_of_draft'],100*b/E.D['bytes']); equal(t['payment_x_p2tr'],wt/616)
        equal(t['sign_mean_x_draft'],r['mean']/E.D['mean'])
        for col,x in (('witness_bytes',b+90),('payment_wu',wt),('payment_wu_minus_p2tr',wt-616),
                      ('payments_per_block',n),('block_max_cmp',n*vm)):
            assert int(t[col])==x
        for rate in (599,197,127):
            equal(t[f'verify_max_schnorr_eq_{rate}'],vm/rate)
            equal(t[f'block_max_schnorr_eq_{rate}'],n*vm/rate)
        seen[key]=b
    assert set(seen)==set(product(LIFETIMES,FAMILIES,VERIFICATION,MULTIPLES,FLOORS))
    return seen,len(audited)

def check_diagnostics(primary):
    expected={(rule,fl,test) for rule in ('V2','VU') for fl in FLOORS for test in TESTS}
    expected.update(('V2',fl,'no_verify') for fl in FLOORS)
    expected.add(('VU','none','max_reuse_at_half'))
    seen=set(); count=0
    for t in records('constraints.tsv'):
        key=t['verification_rule'],t['reuse_floor'],t['test']
        rule,fl,test=key; limit=int(t['wire_limit_bytes'])
        assert key not in seen and t['label']=='CHECKED'
        seen.add(key)
        assert (int(t['log2_budget']),t['family'],int(t['sign_multiple']))==(20,'mixed',8)
        assert limit==(5777//2 if test=='max_reuse_at_half' else primary[20,'mixed',rule,8,fl]-1)
        if t['exists']=='no':
            assert t['sig_bytes']==t['reuse_exponent_bits']==t['closed_form_reuse_bits']==''
            continue
        assert t['exists']=='yes'
        _,r,cf=read_witness(t); count+=1
        assert r['bytes']<=limit and (test=='no_counter_floor' or r['abort']>=128)
        assert test in ('no_reuse_floor','max_reuse_at_half') or cf>=FLOORS[fl]
        if test=='max_reuse_at_half': assert cf<128
    assert seen==expected
    return count

def main():
    start=perf_counter()
    payload=generate()
    for name,data in payload.items():
        old=(ROOT/name).read_bytes()
        if data!=old:
            n=next((i for i,(a,b) in enumerate(zip(old,data)) if a!=b),min(len(old),len(data)))
            raise AssertionError(f'{name}: first differing byte {n}; saved {len(old)}, replayed {len(data)}')
    print(f'CHECKED {len(payload)} products byte-identical. Independently auditing saved witnesses.',flush=True)
    primary,n=check_primary()
    nd=check_diagnostics(primary)
    print(f'CHECKED all {len(primary)} primary rows and {nd} diagnostic witnesses against the supplied '
          f'closed form; independent cost and P99 recount for {n} distinct primary witnesses.',flush=True)
    print(f'CHECKED wall {perf_counter()-start:.3f} s',flush=True)

if __name__=='__main__': main()
