"""Offline, one process. From the repository root:

    python3 -B proposal/background/signing-frontier/reproduce.py
"""
import csv
import hashlib
import io
import json
import platform
import sys
import time
from math import floor

started=time.perf_counter()
sys.dont_write_bytecode=True
from check import D, FLOORS, KG, M, MEAN, MULTS, OUT, P99, S
from audit import audit
from controls import screen
from diagnostics import merge, sensitivities
from solve import count, primary, vmax, weight

REGS=('V0','V1','V2')
DEVICES=(('pi_zero_2_w',1.93),('pi_zero',3.91),('esp32_p4',4.89),
         ('esp32_s3',5.79),('rp2350',7.71))


def keys():
    return ((reg,m,f) for reg in REGS for m in MULTS for f in FLOORS)


def write_tsv(name,data):
    s=io.StringIO(newline='')
    w=csv.writer(s,delimiter='\t',lineterminator='\n')
    for row in data: w.writerow(row)
    (OUT/name).write_bytes(s.getvalue().encode('utf-8'))


def j(x):
    return json.dumps(x,separators=(',',':'),ensure_ascii=True)


def floorstr(x):
    return '0' if not x else f'{x:.6f}'


def audits(rows):
    assert len(rows)==len(REGS)*len(FLOORS)*len(MULTS)
    checked=set()
    for (reg,m,f),r in rows.items():
        if j(r['layers'])+j([r['a'],r['k'],r['g']]) not in checked:
            audit(r)
            checked.add(j(r['layers'])+j([r['a'],r['k'],r['g']]))
        assert 0.01<r['tail_before'] and r['tail_at']<=0.01
        assert r['mean']<=m*MEAN and r['p99']<=m*P99 and r['kg']<=m*KG
        assert r['reuse']>=128+f and r['abort']>=128 and r['margin']==0
        if f: assert r['reuse']>=D['reuse']  # also covers unrounded draft floor
        h=r['layers'][0][0]; H=sum(z[0] for z in r['layers'])
        assert S.fields(H,h,r['a'],r['k'],r['g'])
        size=r['bytes']; units=size+90+550; n=4_000_000//units
        assert count(size)==n and n*units<=4_000_000<(n+1)*units
        if reg=='V0': assert r['avg']<=D['avg'] and r['max']<=D['max']
        if reg=='V1': assert r['max']*n<=6493*197
        if reg=='V2': assert 50*r['max']<=(50+90+size)*127
    for b in range(1,9):
        d=M.digits(b); half=len(d)//2
        assert d==d[::-1] and all(x<=y for x,y in zip(d[:half],d[1:half+1]))
    assert S.filterq(19)>4*P99
    src=(OUT.parent/'stateless-costs'/'REPORT.md').read_text()
    assert all(s in src for s in ('Cost projection','no opening algorithm',
               'security is CONJECTURE','Neither the recurrence nor the board certificate'))
    print('CHECKED independent coefficient/tree/ITSR/survival audits, caps, digest fields and block packing:',
          len(rows),'rows',flush=True)


def export(rows,bind,certs):
    ledger=[['regime','sign_multiple','reuse_floor_bits','sig_bytes','layers_bottom_to_top_h_mode_b_offset',
             'layers_d','total_height_H','FORS_height_a','FORS_trees_k','filter_bits_g',
             'verify_avg_cmp','verify_max_cmp','sign_mean_cmp','sign_p99_cmp','stateless_keygen_cmp',
             'reuse_margin_bits','lifetime_abort_exponent_bits','verify_max_cap_cmp_at_size',
             'sign_mean_cap_cmp','sign_p99_cap_cmp','keygen_cap_cmp','witness_bytes','payment_weight_wu',
             'weight_minus_p2tr_wu','weight_x_p2tr','payments_per_block','block_max_cmp',
             'block_schnorr_eq_599','block_schnorr_eq_197','block_schnorr_eq_127','shorter_if_cap_removed']]
    steps=[['regime','from_budget','to_budget','reuse_floor_bits','bytes_saved','delta_mean_cmp',
            *[col+'_'+device for device,t in DEVICES for col in ('estimated_mean_s','delta_s','bytes_per_extra_s')]]]
    marginal={}
    for reg,m,f in keys():
        r=rows[reg,m,f]; size=r['bytes']; wt=weight(size); n=count(size); bc=n*r['max']
        ledger.append([reg,m,floorstr(f),size,j(r['layers']),len(r['layers']),sum(z[0] for z in r['layers']),
                       r['a'],r['k'],r['g'],f"{r['avg']:.9f}",r['max'],f"{r['mean']:.9f}",r['p99'],r['kg'],
                       f"{r['reuse']-128:.9f}",f"{r['abort']:.9f}",vmax(reg,size),
                       f'{m*MEAN:.2f}',floor(m*P99),floor(m*KG),size+90,wt,wt-616,f'{wt/616:.9f}',n,bc,
                       *[f'{bc/v:.9f}' for v in (599,197,127)],bind[reg,m,f]])
        i=MULTS.index(m); prev=rows[reg,MULTS[i-1],f] if i else D
        db=prev['bytes']-size; dm=r['mean']-prev['mean']; vals=[]
        for name,t in DEVICES:
            dt=t*dm/D['mean']
            vals.append((t*r['mean']/D['mean'],dt,db/dt if dt>0 else None))
        marginal[reg,m,f]=(db,dm,vals)
        steps.append([reg,MULTS[i-1] if i else 'draft',m,floorstr(f),db,f'{dm:.9f}',
                      *[f'{x:.9f}' if x is not None else '' for v in vals for x in v]])
    write_tsv('frontier.tsv',ledger)
    write_tsv('marginals.tsv',steps)
    alt=[['regime','multiple','reuse_floor_bits','removed_caps','shorter_witness_bytes','family',
          'params','verify_avg','verify_max','mean','p99','keygen','reuse_margin_bits','lifetime_abort_bits']]
    for (reg,m,f),group,r in certs:
        params=(r['params'] if 'params' in r else [r['layers'],r['a'],r['k'],r['g']])
        alt.append([reg,m,floorstr(f),'+'.join(group),r['bytes'],r.get('family','T/C+FORS'),j(params),
                    f"{r['avg']:.9f}",r['max'],f"{r['mean']:.9f}",r['p99'],r['kg'],
                    f"{r['reuse']-128:.9f}",f"{r['abort']:.6f}"])
    write_tsv('sensitivity.tsv',alt)
    return marginal


def main():
    t=started; stamps=[]
    def stamp(label):
        nonlocal t
        now=time.perf_counter(); stamps.append((label,now-t)); t=now
    rows=primary(); stamp('Regression, byte search and tie selection')
    audits(rows); stamp('Independent audits and integer caps')
    base,cs=sensitivities(rows); stamp('Mixed-family cap-removal searches')
    # Premise for the comparator sensitivity prefilter.
    for (reg,m,f),s in base.items():
        assert set(s.split(', '))=={'V0':{'A','P'},'V1':{'V','P'},'V2':{'P'}}[reg]
    comparisons,extra=screen(rows); stamp('Other study grids and sensitivity prices')
    bind,certs=merge(cs,extra)
    marginal=export(rows,bind,certs)
    from render import report
    report(rows,bind,marginal,comparisons,certs)
    stamp('TSV export and report')
    for name in ('frontier.tsv','marginals.tsv','sensitivity.tsv','REPORT.md'):
        print('SHA256',name,hashlib.sha256((OUT/name).read_bytes()).hexdigest())
    print('Python',platform.python_version(),sys.platform)
    for name,dur in stamps: print('WALL',f'{dur:.6f}',name)
    print('TOTAL WALL',f'{time.perf_counter()-started:.6f}')


if __name__=='__main__':
    main()
