#!/usr/bin/env python3
"""Read-only regeneration, plus checks independent of the generated tables."""
import sys
sys.dont_write_bytecode = True
from time import perf_counter
START = perf_counter()
import csv, io, json, re, runpy
from contextlib import redirect_stdout
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
from sim import DIR, generate, SIZES, METHODS, CASES, Case, expected
import model as m
import rulecheck

REFERENCE = (
    'Matched BIP 143 digest; surviving pairs 127/127 after removal, reversal, sponsorship and fee change.\n'
    "Changing the paired value by one satoshi or changing the destination changed that input's digest.\n"
    'Illustrative all-or-nothing batch survival for 128 independent inputs, each 99% likely unspent: '
    '0.2762516676992086031162215252\n'
)
def upstream():
    output = io.StringIO()
    with localcontext() as ctx, redirect_stdout(output):
        ctx.prec = 28
        runpy.run_path(str(DIR/'offline_migration_bip143_check.py'),run_name='__main__')
    assert output.getvalue() == REFERENCE, 'supplied check output changed'
    print(output.getvalue(),end='')

def verify_inputs():
    manifest=(DIR/'inputs.sha256').read_text().splitlines()
    for s in manifest:
        digest,name=s.split('  ',1)
        assert sha256((DIR/name).read_bytes()).hexdigest()==digest, name
    return len(manifest)

def tiny_distribution():
    # All spend + site masks of a small cohort, rational probabilities, wire sizes
    # taken straight from wire.Transaction, not from the packing/expectation code.
    size=4; spend=F(1,20); failure=F(1,10)
    for late,roll,repair in ((False,False,False),(False,True,False),(True,True,False),(True,True,True)):
        c=Case('tiny',spend,k=2,q=failure,roll=roll,repair=repair,late=late)
        for method in METHODS:
            keys=('E_protected','E_helper_deadline','E_helper_eventual','E_moved_eventual',
                  'E_life5777_vB','E_life548_vB')
            sums=[F(0) for k in keys]
            for bits in product((0,1),repeat=size+2):  # 1 means failed/spent
                j=sum(bits[:size]); down=sum(bits[size:])
                a=down<2; survivors=size-j
                prob=spend**j*(1-spend)**survivors*failure**down*(1-failure)**(2-down)
                pair=method.startswith('pairs')
                root=method=='pairs-root'
                hist=pair and (not roll or (repair and a))
                if method=='direct':
                    x=survivors
                elif pair:
                    x=survivors if a and (not late or hist) else 0
                else:
                    x=size if a and not j and not late else 0
                help_=0 if method=='direct' else x
                by=0 if late else help_
                protected=survivors if hist else (x if method=='direct' or not late else 0)
                ins=[m.EC_IN]*x; outs=[m.PQ_OUT]*x
                if x and pair:
                    ins.append(m.PQ_PAYER if late else m.EC_IN)
                    outs.append(m.PQ_OUT if late else m.EC_CHANGE)
                    if late and root: outs.extend([m.PROOF_OUT]*x)
                asm=m.v.Transaction(2,ins,outs,0).vsize if x else 0
                anchor=m.v.Transaction(2,[m.EC_IN],[m.ROOT_OUT if root else m.REC_OUT,m.EC_CHANGE],0).vsize
                base=asm+(anchor*(1 if root else size) if hist else 0)
                nums=[protected,by,help_,x]+[base+x*m.v.Transaction(2,[m.pqin(s)],[m.PQ_OUT],0).vsize for s in m.SIG]
                sums=[u+prob*v for u,v in zip(sums,nums)]
            computed=expected(size,c,method)
            for key,truth in zip(keys,sums):
                diff=abs(D(computed[key])-D(truth.numerator)/D(truth.denominator))
                assert diff < D('1e-8'),(method,c,key,diff)

def inspect_rows(data):
    rows=list(csv.DictReader(io.StringIO(data.decode('utf-8')),delimiter='\t'))
    ix={(int(r['n']),r['case'],r['approach']):r for r in rows}
    assert len(ix)==len(rows)==len(SIZES)*len(CASES)*len(METHODS)
    assert set(ix)=={(n,c.name,method) for n in SIZES for c in CASES for method in METHODS}
    for (n,case,method),r in ix.items():
        get=lambda k:int(r[k])
        assert 0 <= get('helper_deadline') <= get('helper_eventual') <= get('moved_eventual') <= get('protected') <= get('live') <= n
        assert get('spent')+get('live')==n
        assert get('chain_enroll_vB') == get('initial_enroll_vB') - get('orphan_vB') + get('re_enroll_vB')
        assert get('assembly_WU') == get('assembly_other_WU')+get('sponsor_marginal_WU')+4*get('proof_vB')
        assert get('moved_face_sat')-get('pq_paid_sat')==get('owner_move_fee_sat')
        if method.startswith('pairs'): assert get('pq_paid_sat')==get('moved_face_sat')
        for s in m.SIG:
            paid=get(f'life{s}_vB')
            assert paid == get('chain_enroll_vB')+get('assembly_vB')+get(f'later{s}_vB')
            assert get(f'gross{s}_vB')==paid+get('orphan_vB')
            assert (r[f'life{s}_vB_per_moved']=='NA') == (get('moved_eventual')==0)
    for method in METHODS:
        small=ix[128,'exactly-one',method]
        assert int(small['moved_eventual']) == (0 if method.startswith('fixed') else 127)
    for n in SIZES:
        dropped=ix[n,'one-site-down','pairs-root']
        assert int(dropped['protected'])==n and int(dropped['helper_eventual'])==0
        reorg=ix[n,'orphan-late','pairs-root']
        assert int(reorg['protected'])==n-((n-1)%m.SLOTS+1)
        assert int(ix[n,'fee-rise','fixed-standard']['moved_eventual'])==0
        assert int(ix[n,'fee-rise','pairs-root']['moved_eventual'])==n
    assert abs(D(ix[128,'spend-1pct','fixed-one']['E_protected'])-128*D('.99')**128)<D('1e-11')
    return len(ix)

def compare_reference():
    ref = json.loads((DIR/'reference.json').read_bytes())
    tsv = (DIR/'results.tsv').read_bytes()
    assert ref['results.tsv'] == dict(bytes=len(tsv), sha256=sha256(tsv).hexdigest())
    rows = (DIR/'REPORT.md').read_text(encoding='utf-8').splitlines()[-len(SIZES):]
    actual = {r.split('|')[1].strip(): re.findall(r'\x60([0-9a-f]{64})\x60',r) for r in rows}
    assert len(actual) == len(SIZES) and all(len(v)==3 for v in actual.values())
    assert actual == ref['fixture_hashes'], 'original fixture fingerprints differ'
    print('CHECKED original results.tsv digest and all original root and signature fingerprints.')


def main():
    if not __debug__: raise RuntimeError('run without -O')
    count=verify_inputs()
    upstream()
    rulecheck.check()
    tiny_distribution()
    for name,again in generate().items():
        on_disk=(DIR/name).read_bytes()
        if again != on_disk:
            first=next((i for i,(x,y) in enumerate(zip(again,on_disk)) if x!=y),min(len(again),len(on_disk)))
            raise SystemExit(f'{name}: byte mismatch at offset {first}')
        if name=='results.tsv': nrows=inspect_rows(again)
        print(f'CHECKED byte-identical {name}: {len(again)} bytes, sha256 {sha256(again).hexdigest()}')
    compare_reference()
    print(f'CHECKED {count} source hashes, {nrows} unique result rows, reference output, rule fixtures, exact small distributions.')
    if sys.argv[1:] == []:
        from runs import check
        check()
        print('CHECKED RUNS.md and recorded product digests.')
    elif sys.argv[1:] != ['--data-only']:
        raise SystemExit('usage: verify.py [--data-only]')
    print(f'wall {perf_counter()-START:.3f} s')
if __name__=='__main__': main()
