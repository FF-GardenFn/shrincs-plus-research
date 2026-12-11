"""Regenerate in memory, compare every byte, and independently read back all figures."""
import csv
from itertools import product
import json
from math import fsum, inf, isinf
from time import perf_counter
import budget
from checks import ROOT, PROPOSAL, closed
import layers as L
import model as M
import solver as E
from settings import BUDGETS,FAMILIES,FLOORS,RULES,VARIANTS,BLOCK,P2TR,RATES
from diagnostics import TESTS

def records(file):
    with (ROOT/file).open(encoding='utf-8',newline='') as fp:
        return list(csv.DictReader(fp,delimiter='\t'))

def equal(x,y,tol=2e-9):
    x,y=float(x),float(y)
    assert x==y or abs(x-y)<tol,(x,y)

def geometry(t):
    layers=json.loads(t['layers_bottom_to_top_h_mode_b_offset'])
    H=sum(row[0] for row in layers)
    a,k,g=(int(t[x]) for x in ('fors_height_a','fors_count_k','filter_bits_g'))
    assert int(t['layer_count'])==len(layers) and int(t['total_height_H'])==H
    assert L.fields(H,layers[0][0],a,k,g)
    return layers,(H,a,k,g)

def key(t):
    return int(t['log2_budget']),t['family'],int(t['cost_rule']),t['reuse_floor']

def winners(file,families):
    ledger={}
    for t in records(file):
        q,f,m,fl=case=key(t)
        assert t['label']=='CHECKED' and t['btc_label']=='DERIVED' and case not in ledger
        desc,(h,a,k,g)=geometry(t); layers=M.spec_layers(desc)
        assert int(t['signatures_per_key'])==1<<q
        if f!='mixed':
            assert g==0 and all(c.mode=='T' for _,c in layers)
        if f in ('stock','literal','no-pad','source-TW'): assert len({c.b for _,c in layers})==1
        if f in ('literal','source-TW'): assert len({h for h,_ in layers})==1
        if f in ('no-pad','source-TW'): assert all(128%c.b==0 for _,c in layers)
        assert json.loads(t['layer_chain_counts'])==[c.n for _,c in layers]
        assert json.loads(t['layer_radices'])==[c.w for _,c in layers]
        assert json.loads(t['fixed_sum_targets'])==[len(M.digits(c.b))//2+c.offset if c.p else None for _,c in layers]
        r=M.score(layers,a,k,g,q)
        bits=closed(q,h,a,k,g)
        for col in ('reuse_exponent_bits','closed_form_reuse_bits'): equal(t[col],bits)
        equal(t['reuse_margin_bits'],bits-128); equal(t['reuse_floor_exponent_bits'],FLOORS[fl])
        assert r['reuse']>=FLOORS[fl] and r['abort']>=128
        # Independently re-form the two q-scaled failure sums from their components.
        cm=M.bits_union([c.miss for _,c in layers if c.p])-q; fm=M.filter_miss(g)-q
        equal(t['counter_lifetime_failure_bits'],cm);equal(t['filter_lifetime_failure_bits'],fm)
        equal(t['any_lifetime_failure_bits'],M.bits_union([cm,fm]))
        equal(t['any_lifetime_failure_margin_bits'],r['abort']-128)
        equal(t['full_screen_margin_bits'],min(bits,r['abort'],128)-128)
        assert int(t['fixed_target_bits'])==128 and int(t['any_prior_full_digest_bits'])==256-q
        cols=('verify_avg_cmp','verify_max_cmp','sign_mean_cmp','sign_p99_cmp','stateless_keygen_cmp')
        capcols=('verify_avg_cap_cmp','verify_max_cap_cmp','sign_mean_cap_cmp','sign_p99_cap_cmp','keygen_cap_cmp')
        for field,capcol,model,cap in zip(cols,capcols,E.KEYS,E.caps(m)):
            equal(t[field],r[model]); equal(t[capcol],cap); assert r[model]<=cap
        assert float(t['p_sign_gt_p99_minus_one'])>.01>=float(t['p_sign_gt_p99'])
        assert int(t['sig_bytes'])==r['bytes']
        b,vm=r['bytes'],r['max']; wt=b+550+90; n=BLOCK//wt
        equal(t['pct_of_draft'],100*b/E.D['bytes'])
        for col,val in [('witness_bytes',90+b),('payment_wu',wt),('payment_wu_minus_p2tr',wt-P2TR),
                        ('payments_per_block',n),('block_max_cmp',n*vm)]:
            assert int(t[col])==val
        equal(t['payment_x_p2tr'],wt/P2TR)
        for rate in RATES:
            equal(t[f'verify_max_schnorr_eq_{rate}'],vm/rate)
            equal(t[f'block_max_schnorr_eq_{rate}'],n*vm/rate)
        ledger[case]=(desc,(h,a,k,g),b,bits)
    assert set(ledger)==set(product(BUDGETS,families,RULES,FLOORS))
    return ledger

def over(file,ledger):
    seen=set()
    for t in records(file):
        K=key(t);q=K[0];actual=int(t['actual_log2_signatures'])
        desc,args=geometry(t); layers,p,size,base=ledger[K]
        assert desc==layers and args==p and size==int(t['sig_bytes'])
        scenario=t['scenario']; assert (K,scenario) not in seen
        seen.add((K,scenario))
        assert actual=={'x2':q+1,'x4':q+2,'x32':q+5,'x1024':q+10,'at_2^40':M.DRAFT_LOGQ}[scenario]
        assert int(t['actual_signatures'])==1<<actual and int(t['times_budget'])==1<<(actual-q)
        cf=closed(actual,*args); positive=M.itsr(actual,*args[:3])+args[3]
        equal(t['closed_form_reuse_bits'],cf); equal(t['binomial_reuse_bits'],cf); equal(positive,cf)
        equal(t['at_budget_reuse_bits'],base); equal(t['reuse_margin_bits'],cf-128)
        equal(t['loss_from_budget_bits'],base-cf)
    assert seen=={(K,s) for K in ledger if K[0] in (20,30) for s in ('x2','x4','x32','x1024','at_2^40')}

def diagnostic_data(file,field):
    for t in records(file):
        if not t[field]: continue
        desc,(h,a,k,g)=geometry(t);q=int(t['log2_budget']);r=M.score(M.spec_layers(desc),a,k,g,q)
        bits=closed(q,h,a,k,g)
        equal(t[field],bits);equal(r['reuse'],bits)
        if 'reuse_margin_bits' in t: equal(t['reuse_margin_bits'],bits-128)
        equal(t['any_lifetime_failure_bits'],r['abort'])

def published_tables(ledger):
    # Compare only after the search. Neither table supplies parameters to it.
    background = PROPOSAL / 'background'
    stock = json.loads((background / 'stateless-costs/TW.json').read_text())['abs']['1']
    assert stock[:4] == [E.D[k] for k in ('bytes', 'mean', 'max', 'kg')]
    with (background / 'signing-frontier/frontier.tsv').open(newline='') as fp:
        frontier = {(int(t['sign_multiple']), float(t['reuse_floor_bits'])): int(t['sig_bytes'])
                    for t in csv.DictReader(fp, delimiter='\t')
                    if t['regime'] == 'V0' and t['sign_multiple'] in ('1', '2')}
    assert frontier == {(m, round(FLOORS[fl] - 128, 6)): size
                        for (q, f, m, fl), (_, _, size, _) in ledger.items()
                        if q == M.DRAFT_LOGQ and f == 'mixed'}
    print('CHECKED draft costs against the stock table and four mixed sizes against the signing frontier.')

def main():
    start=perf_counter()
    payload=budget.generate()
    for file,data in payload.items():
        actual=(ROOT/file).read_bytes()
        if actual!=data:
            i=next((k for k,(a,b) in enumerate(zip(actual,data)) if a!=b),min(len(actual),len(data)))
            raise AssertionError(f'{file}: first different byte {i}, lengths stored {len(actual)}, regenerated {len(data)}')
    primary=winners('results.tsv',FAMILIES); variants=winners('stock-controls.tsv',VARIANTS)
    published_tables(primary)
    over('beyond.tsv',primary);over('stock-controls-beyond.tsv',variants)
    diagnostic_data('sensitivity.tsv','reuse_exponent_bits');diagnostic_data('half-wire.tsv','max_reuse_exponent_bits')
    assert len(records('sensitivity.tsv'))==len(FAMILIES)*len(FLOORS)*len(RULES)*len(TESTS)
    assert len(records('half-wire.tsv'))==len(FAMILIES)*len(RULES)
    print(f'CHECKED {len(payload)} files byte-identical; {len(primary)} primary rows and {len(records("beyond.tsv"))} '
          f'primary overuse rows; every serialized reuse value checked against the supplied closed form.',flush=True)
    print(f'CHECKED wall {perf_counter()-start:.3f} s',flush=True)
if __name__=='__main__': main()
