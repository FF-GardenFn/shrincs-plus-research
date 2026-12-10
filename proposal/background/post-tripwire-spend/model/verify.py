"""Fail closed: rerun regression gates, independent wire checks, and byte comparisons."""
from __future__ import annotations
import argparse
import csv
from dataclasses import replace
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
from model import HERE, VN, KINDS, OPS, Params, generate, sigsize, sweep
from regress import gates, require
from wire import SIGSCRIPT, control, signed, weight

PRODUCTS = ('REPORT.md','results.tsv','network.tsv','phase1.tsv','reveals.tsv','parameters.json')


def independent():
    # A second implementation of tx/witness serialization: size real byte strings, including
    # every length tag, using the pinned upstream code. Import only its pure model.
    sys.path.insert(0,str(VN/'src'))
    from covenant_migration import Transaction, TxIn, TxOut, parse_tx
    p = Params()
    tests=0
    for op in ('plain','certificate','OP_CC','OP_CIV','conduition','recovery'):
        for k in ('SL5777','SF0'):
            s = 5777 if k=='SL5777' else 548
            scripts = []
            def pk_with_sig(sig_len,d): return [bytes(sig_len)+b'\x01', SIGSCRIPT, control(d)]
            for j in range(5):
                if op=='certificate' and k=='SL5777':
                    args=pk_with_sig(s+7 if not j else s-704+4,1)
                elif op=='certificate':
                    args=pk_with_sig(548+16*j,1)
                elif op=='plain' or (not j and op in ('OP_CC','OP_CIV')):
                    args=pk_with_sig(s,1)
                elif op=='OP_CC':
                    args=[bytes(1),control(2)]
                elif op=='OP_CIV':
                    args=[b'',bytes(73),control(6)]
                elif op in ('conduition','recovery'):
                    d=9 if op=='conduition' else 2
                    args=pk_with_sig(s,d) if not j else [SIGSCRIPT,control(d)]
                txin=TxIn(prev_txid=bytes([j])*32,prev_vout=j,witness=args)
                scripts.append(txin)
            tx=Transaction(inputs=scripts,outputs=[TxOut(0,b'\x52\x20'+bytes(32))])
            parsed=parse_tx(tx.serialize())
            row=sweep(op,k,5,Fraction(1),p)
            require(parsed.weight == row['weight_WU'] and parsed.vsize == row['vbytes'], op+' independent wire check')
            tests+=1
    for g,net in ((2,693),(5,2793),(20,13293)):
        z=sweep('certificate','SL5777',g,Fraction(1),p)
        require(z['net_sig_saved_B']==z['saved_WU']==net,'net shared certificate')
    require(sigsize('SF0',p,0)==548 and sigsize('SF0',p,8)==677 and
            sigsize('SF0',p,254)==sigsize('SF0',p,255)==4619 and sigsize('SF0',p,256)==5777,
            'index width, last twin leaf, exhaustion')
    require(len(signed(5777,8))-len(signed(5777,7))==34,'control prefix transition')
    require(sweep('OP_CC','SL5777',20,Fraction(1,2),p)['signatures']==11,
            'ten matching inputs still need a signer')
    # Check a second, deliberately minimal CIV encoding and optional phase-one variants.
    alt=replace(p,layout='aux',civ_leaves=1,nonce=0,vout_mode='minimal',civ_true=0,
                delay=50,expiry_days=15,zk_bytes=1000)
    compact_civ=sweep('OP_CIV','SL5777',5,Fraction(1),alt)
    leaf=bytes([0,32])+bytes(32)+bytes([0,0])  # OP_0, push32 txid, OP_0, CIV
    require(compact_civ['next_witness_B']==TxIn(witness=[b'',leaf,control(1)]).witness_size,
            'short CIV encoding')
    from phase import phases
    ph,rv=phases(alt)
    require(next(x for x in ph if x['method']=='per-wallet-jsalser')['usable_after_maturity_blocks']==2110,
            'rolling maturity window')
    require(any(x['design']=='PQOP-ZK' and x['extra_payload_B']==12+48+5778+1000 for x in rv),
            'alternative supplied proof budget')
    return tests


def integrity(d):
    def rows(name):
        with (d/name).open() as f:
            return list(csv.DictReader(f,delimiter='\t'))
    rs=rows('results.tsv'); ns=rows('network.tsv')
    require(len(rs)==len(OPS)*len(KINDS)*3*2*4 and len(ns)==len(OPS)*len(KINDS)*3*2*2,'grid coverage')
    for r in rs:
        w=int(r['weight_WU'])
        require(w==214+164*int(r['m'])+int(r['witnesses_B']) and w<=400_000,'weight or standard-size limit')
        require(int(r['fee_sat'])==((w+3)//4)*int(r['feerate_sat_vB']), 'transaction rounding')
    sums=json.loads((VN/'data/processed/summary.json').read_bytes())
    for n in ns:
        c=n['cohort']
        tag='all' if c=='all' else 'script-visible'
        require(int(n['utxos']) == sums['all_utxos' if c=='all' else 'script_visible_utxos'] and
                int(n['participants']) == sums['key_results'][tag+'_m'+n['m']]['participants'],'remainder groups')
        if n['option']=='plain' and n['signature']=='SL5777':
            require(int(n['weight_WU'])==int(n['utxos'])*6031+214*int(n['participants']),'independent all-coin ledger')
    for a in rows('phase1.tsv'):
        if a['method']=='aggregate-wallet':
            require(int(a['weight_WU'])==172*int(a['onchain_records']) and
                    int(a['funded_anchor_WU'])==6417*int(a['onchain_records']), 'root carrier arithmetic')
    for a in rows('reveals.tsv'):
        if a['design']=='PQOP-ZK':
            require(a['extra_witness_B_per_input']=='','unpriced ZK proof')
        elif a['design'].startswith('PQOP'):
            require(int(a['historical_signature_and_salt_B'])==104 and int(a['added_current_pq_sig_B'])>0,'missing PQOP authorization')
    return len(rs),len(ns)


def verify(numeric_only=False):
    gates()
    wi=independent()
    with tempfile.TemporaryDirectory(dir=HERE,prefix='.verify-') as td:
        tmp=Path(td)
        generate(tmp,Params())
        rh,rn=integrity(tmp)
        for n in PRODUCTS:
            require((tmp/n).read_bytes()==(HERE/n).read_bytes(),'byte mismatch: '+n)
    print(f'PASS: {wi} independent transaction round trips; {rh} holder rows and {rn} network rows; '
          f'all {len(PRODUCTS)} analytical outputs byte-identical.')
    if not numeric_only:
        from runbook import render, manifest
        record=json.loads((HERE/'run-record.json').read_bytes())
        require(all(hashlib.sha256((HERE/n).read_bytes()).hexdigest()==record['product_hashes'][n]
                    for n in PRODUCTS), 'analytical output differs from the recorded study hash')
        require((HERE/'RUNS.md').read_bytes()==render(record).encode(),
                'byte mismatch: RUNS.md')
        require((HERE/'SHA256SUMS').read_bytes()==manifest().encode(),'source, code, audit or result digest mismatch')
        print('PASS: RUNS.md byte-identical from the archived observations; all input, code, audit and product SHA-256 digests match.')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--numeric-only',action='store_true',help='recording stage, before run log is sealed')
    verify(ap.parse_args().numeric_only)
