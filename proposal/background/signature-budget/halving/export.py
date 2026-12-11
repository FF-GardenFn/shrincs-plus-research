"""Deterministic TSV records. All primary work is SHA-256 compressions."""
import csv
from io import StringIO
from itertools import groupby
import json
from math import inf
import model as M
import solver as E
from checks import closed
from settings import *

def dec(x): return f'{x:.9f}'
def js(x): return json.dumps(x,separators=(',',':'))
def H(r): return sum(h for h,*_ in r['layers'])
def shape(r):
    labels=[f"{h}{m}{b}"+(f"{s:+d}" if m=='C' else '') for h,m,b,s in r['layers']]
    def label(name,n):return (f'{n}×' if n>1 else '')+name
    return ', '.join(label(name,len(list(g))) for name,g in groupby(labels))
def params(r):
    return dict(layers_bottom_to_top_h_mode_b_offset=js(r['layers']),layer_count=len(r['layers']),
                total_height_H=H(r),fors_height_a=r['a'],fors_count_k=r['k'],filter_bits_g=r['g'])
def btc(size,vm):
    wt=550+90+size
    n=BLOCK//wt
    return dict(btc_label='DERIVED',pct_of_draft=dec(100*size/E.D['bytes']),
                witness_bytes=90+size,payment_wu=wt,payment_wu_minus_p2tr=wt-P2TR,
                payment_x_p2tr=dec(wt/P2TR),payments_per_block=n,
                **{f'verify_max_schnorr_eq_{z}':dec(vm/z) for z in RATES},
                block_max_cmp=n*vm,**{f'block_max_schnorr_eq_{z}':dec(n*vm/z) for z in RATES})

def row(k,r):
    q,f,m,fl=k
    cs=[M.chain(mode,b,s) for h,mode,b,s in r['layers']]
    raw=[c.miss for c in cs if c.p]
    return dict(label='CHECKED',log2_budget=q,signatures_per_key=1<<q,family=f,cost_rule=m,
                reuse_floor=fl,reuse_floor_exponent_bits=dec(FLOORS[fl]),sig_bytes=r['bytes'],**params(r),
                layer_radices=js([c.w for c in cs]),layer_chain_counts=js([c.n for c in cs]),
                fixed_sum_targets=js([len(M.digits(c.b))//2+c.offset if c.p else None for c in cs]),
                layer_counter_width_bytes=js([2*bool(c.p) for c in cs]),
                verify_avg_cmp=dec(r['avg']),verify_max_cmp=r['max'],sign_mean_cmp=dec(r['mean']),
                sign_p99_cmp=r['p99'],stateless_keygen_cmp=r['kg'],reuse_exponent_bits=dec(r['reuse']),
                reuse_margin_bits=dec(r['reuse']-128),closed_form_reuse_bits=dec(closed(q,H(r),r['a'],r['k'],r['g'])),
                counter_lifetime_failure_bits=dec(M.bits_union(raw)-q),
                filter_lifetime_failure_bits=dec(M.filter_miss(r['g'])-q),any_lifetime_failure_bits=dec(r['abort']),
                any_lifetime_failure_margin_bits=dec(r['abort']-128),fixed_target_bits=128,
                any_prior_full_digest_bits=256-q,full_screen_margin_bits=dec(r['margin']),
                p_sign_gt_p99_minus_one=f"{r['tail_before']:.15f}",p_sign_gt_p99=f"{r['tail_at']:.15f}",
                verify_avg_cap_cmp=dec(E.D['avg']),verify_max_cap_cmp=E.D['max'],
                sign_mean_cap_cmp=dec(E.D['mean']*m),sign_p99_cap_cmp=E.D['p99']*m,
                keygen_cap_cmp=E.D['kg']*m,**btc(r['bytes'],r['max']))

def tsv(records):
    buf=StringIO(newline='')
    w=csv.DictWriter(buf,fieldnames=list(records[0]),delimiter='\t',lineterminator='\n')
    w.writeheader(); w.writerows(records)
    return buf.getvalue()

