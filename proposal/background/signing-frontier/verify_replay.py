"""In a fresh interpreter, compare regenerated artifacts with their actual delivered bytes."""
import csv
import hashlib
import json
from pathlib import Path
import runpy
import sys
import time

sys.dont_write_bytecode=True
tick=time.perf_counter()
out=Path(__file__).resolve().parent
names=('frontier.tsv','REPORT.md','marginals.tsv','sensitivity.tsv')
before={n:(out/n).read_bytes() for n in names}
runpy.run_path(str(out/'reproduce.py'),run_name='__main__')
for n in names: assert before[n]==(out/n).read_bytes(),n

def read(name):
    with (out/name).open(newline='') as f: return list(csv.DictReader(f,delimiter='\t'))

def key(r):
    return (r['regime'],float(r.get('sign_multiple',r.get('multiple',r.get('to_budget')))),
            float(r['reuse_floor_bits']))

table={key(r):r for r in read('frontier.tsv')}
assert len(table)==36
for k,r in table.items():
    layers=json.loads(r['layers_bottom_to_top_h_mode_b_offset'])
    assert len(layers)==int(r['layers_d']) and sum(a[0] for a in layers)==int(r['total_height_H'])
    size=int(r['sig_bytes']); w=size+90+550
    assert int(r['payment_weight_wu'])==w and int(r['weight_minus_p2tr_wu'])==w-616
    n=4_000_000//w; bc=n*int(r['verify_max_cmp'])
    assert n==int(r['payments_per_block']) and bc==int(r['block_max_cmp'])
    assert all(abs(bc/v-float(r['block_schnorr_eq_'+str(v)]))<1e-8 for v in (599,197,127))
    assert float(r['reuse_margin_bits'])>=k[2] and float(r['lifetime_abort_exponent_bits'])>=128
for r in read('sensitivity.tsv'):
    from solve import vmax,D
    reg,m,f=key(r); size=int(r['shorter_witness_bytes'])
    assert size<int(table[reg,m,f]['sig_bytes'])
    fail=set()
    if reg=='V0' and float(r['verify_avg'])>D['avg']+1e-8: fail.add('average')
    if int(r['verify_max'])>vmax(reg,size): fail.add('maximum' if reg=='V0' else 'verify')
    if float(r['mean'])>1707229*m: fail.add('mean')
    if int(r['p99'])>1707286*m: fail.add('p99')
    if int(r['keygen'])>292351*m: fail.add('kg')
    assert fail==set(r['removed_caps'].split('+')) and float(r['reuse_margin_bits'])>=f
    assert float(r['lifetime_abort_bits'])>=128
for r in read('marginals.tsv'):
    assert key(r) in table
    for name in ('pi_zero_2_w','pi_zero','esp32_p4','esp32_s3','rp2350'):
        dt=float(r['delta_s_'+name]); rate=r['bytes_per_extra_s_'+name]
        if dt<0: assert rate==''
        else: assert abs(dt*float(rate)-int(r['bytes_saved']))<1e-5
print('CHECKED byte-identical replay of',', '.join(names))
print('CHECKED readback of primary, marginal and counterfactual TSV records.')
print('SHA256 frontier.tsv',hashlib.sha256(before['frontier.tsv']).hexdigest())
print('REPLAY WALL',f'{time.perf_counter()-tick:.6f}')
