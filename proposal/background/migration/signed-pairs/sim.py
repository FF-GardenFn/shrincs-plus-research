#!/usr/bin/env python3
"""Offline cohort experiment. Run from any directory, without -O."""
import sys
sys.dont_write_bytecode = True
import json
import csv
import io
from pathlib import Path
from dataclasses import dataclass, replace
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from time import perf_counter

from model import *
import pairs as p
from pairs import SEED, draw, make_pair

DIR = Path(__file__).resolve().parent
getcontext().prec = 65
SIZES = (128, 1000, 10000)
METHODS = ('direct', 'fixed-one', 'pairs-root', 'pairs-record', 'fixed-standard')
ONE = F(1)
P1, P5, P128 = F(1,100), F(1,20), F(1,128)
def dec(f): return D(f.numerator)/D(f.denominator)
def num(x):
    if x == 0: return '0'
    if x == int(x): return str(int(x))
    return format(x,'.13g')

@dataclass(frozen=True)
class Case:
    name: str
    spend: F = F(0)
    pinned: bool = False
    k: int = 1
    down: int = 0
    q: F = F(0)
    high: bool = False
    roll: bool = False
    repair: bool = False
    late: bool = False
    payer: bool = True
    @property
    def avail(self):
        return ONE - self.q**(self.k-self.down) if self.k > self.down else F(0)
    @property
    def sites(self):
        return sum(draw(b'archive-site', i, 10) >= 10*self.q for i in range(self.down,self.k))
    @property
    def rate(self): return HIGH_RATE if self.high else SIGN_RATE

base = Case('baseline')
combined = Case('combined', P1, k=3, down=1, q=F(1,10), high=True, roll=True, repair=True, late=True)
CASES = [
    base, Case('exactly-one', pinned=True),
    Case('spend-1in128',P128), Case('spend-1pct',P1), Case('spend-5pct',P5),
    Case('one-site-down',down=1), Case('three-one-down', k=3,down=1,q=F(1,10)),
    Case('iid-one-site',q=F(1,10)), Case('iid-three-sites',k=3,q=F(1,10)),
    Case('fee-rise',high=True), Case('no-sponsor',payer=False),
    Case('orphan',roll=True), Case('orphan-repair',roll=True,repair=True),
    Case('deadline-first',late=True), Case('orphan-late',roll=True,late=True),
    combined, replace(combined,name='combined-no-repair',repair=False),
    replace(combined,name='combined-one-site',k=1),
    replace(combined,name='combined-timely',late=False),
    replace(combined,name='combined-1in128',spend=P128),
    replace(combined,name='combined-5pct',spend=P5),
]
def bprob(n, case, start=0):
    if case.pinned: return D(not (start <= 41 < start+n))
    return (1-dec(case.spend))**n

def mean_live(n,case):
    if case.pinned: return D(n - int(41 < n))
    return n*(1-dec(case.spend))

@lru_cache(maxsize=None)
def mean_pack(n, spend, pinned, mode):
    """Binomial sum of integer, ceil-per-tx costs. No packing fractional coins."""
    if pinned: return D(pack(n-int(n>41),mode)[2])
    if not n or not spend: return D(pack(n,mode)[2])
    p0 = dec(spend)
    point = (1-p0)**n
    odds = p0/(1-p0)
    result = D(0)
    for j in range(n+1):
        result += point * pack(n-j,mode)[2]
        point = point*(n-j)*odds/(j+1)
    return result

def anchor_units(n, kind):
    return (n+SLOTS-1)//SLOTS if kind == 'root' else n

def anchor_bill(n,kind):
    return anchor_units(n,kind)*ANCHOR[kind]

def expected(n,c,kind):
    a = dec(c.avail)
    e_spend = mean_live(n,c)
    e_prot = e_moved = e_help = e_hby = e_enroll = e_assembly = anchors = D(0)
    if kind == 'direct':
        e_moved = e_prot = e_spend
        e_assembly = mean_pack(n,c.spend,c.pinned,'direct')
    elif kind.startswith('fixed'):
        gate = a*int(not c.late and not c.high)
        start = 0
        for g in groups(n,n if kind=='fixed-one' else cap('direct')):
            weight = shape(g,'direct')[0]
            prob = gate*bprob(g,c,start)*int(weight<=MAX)
            e_assembly += prob*ceil4(weight)
            e_moved += prob*g
            start += g
        e_prot = e_hby = e_help = e_moved
    else:
        enc = kind.split('-')[1]
        tail = (n-1)%SLOTS + 1
        k_down = n - (tail if c.roll else 0)
        k_up = n if c.repair else k_down
        anchors = D(anchor_bill(n,enc)) - (1 - a*int(c.repair))*int(c.roll)*anchor_bill(tail,enc)
        e_enroll = a*mean_live(k_up,c) + (1-a)*mean_live(k_down,c)
        scope = k_up if c.late else n
        e_moved = e_help = a*int(c.payer)*mean_live(scope,c)
        e_hby = (not c.late)*e_help
        prot_up = n if c.payer and not c.late else k_up
        e_prot = a*mean_live(prot_up,c) + (1-a)*mean_live(k_down,c)
        mode = enc if c.late else 'early'
        e_assembly = a*int(c.payer)*mean_pack(scope,c.spend,c.pinned,mode)
    return dict(E_protected=num(e_prot), E_helper_deadline=num(e_hby),
                E_helper_eventual=num(e_help), E_moved_eventual=num(e_moved),
                E_live_with_anchor=num(e_enroll), E_anchor_vB=num(anchors),
                E_assembly_vB=num(e_assembly),
                **{f'E_life{s}_vB':num(anchors+e_assembly+e_moved*LATER[s]) for s in SIG},
                **{f'E_life{s}_vB_per_start':num((anchors+e_assembly+e_moved*LATER[s])/n) for s in SIG})

def trial(coins, rolls, c, kind):
    n = len(coins)
    live = [not (j==41 if c.pinned else r < int(3200*c.spend)) for j,r in enumerate(rolls)]
    liveids = [j for j in range(n) if live[j]]
    avail = c.sites > 0
    ispair = kind.startswith('pairs')
    rootgroups = (n+SLOTS-1)//SLOTS
    tail = (n-1)%SLOTS+1
    initial = orphan = replacement = anch = ntx = wu = vb = proof = spons = 0
    elig = offline = []
    if kind == 'direct':
        moved = liveids
        ntx,wu,vb,proof,spons = pack(len(moved),'direct')
    elif kind.startswith('fixed'):
        moved = []
        pos = 0
        for g in groups(n,n if kind=='fixed-one' else cap('direct')):
            weight = shape(g,'direct')[0]
            if avail and not c.high and not c.late and weight<=MAX and all(live[pos:pos+g]):
                moved.extend(range(pos,pos+g))
                ntx += 1; wu += weight; vb += ceil4(weight)
            pos += g
        offline = moved
    else:
        enc = kind.split('-')[1]
        initial = anchor_bill(n,enc)
        orphan = anchor_bill(tail,enc) if c.roll else 0
        replacement = orphan if avail and c.repair else 0
        anch = initial-orphan+replacement
        elig = [j for j in liveids if not c.roll or j < n-tail or (c.repair and avail)]
        moved = (elig if c.late else liveids) if avail and c.payer else []
        offline = moved
        ntx,wu,vb,proof,spons = pack(len(moved), enc if c.late else 'early')
        # There is exactly one externally funded input and one change per funded transaction.
        if ntx: assert PAYER_FUNDS > c.rate*ceil4(shape(cap(enc if c.late else 'early'),enc if c.late else 'early')[0])
    moved_by = [] if c.late and kind != 'direct' else moved
    help_by = [] if c.late else offline
    protected = set(elig) | set(moved_by)
    vals = lambda indices: sum(coins[j].value for j in indices)
    moved_value = vals(moved)
    owner_fee = 0 if ispair else vb*c.rate
    assert (not moved) or moved_value > owner_fee
    row = dict(provenance='CHECKED outcomes; ESTIMATED case inputs; DERIVED exact laws',n=n,case=c.name,approach=kind,
               spend_p=str(c.spend) if not c.pinned else 'exactly-one@index41',
               copies=c.k,forced_down=c.down,other_site_failure_p=str(c.q),
               archive_P_up_exact=str(c.avail),sites_up=c.sites,
               roll=int(c.roll),repair=int(c.repair),late=int(c.late),sponsor_offered=int(c.payer),
               sign_sat_vB=SIGN_RATE,exec_sat_vB=c.rate,live=len(liveids),spent=n-len(liveids),
               enrollment_blocks=rootgroups if ispair else 0,orphan_block_owners=tail if c.roll and ispair else 0,
               all_unspent_P_exact=('0' if c.pinned else f'({1-c.spend})^{n}'),
               all_unspent_P=num(bprob(n,c)),fixed_one_standard=int(shape(n,'direct')[0]<=MAX),
               fixed_one_block_possible=int(shape(n,'direct')[0]+4000<=BLOCK),
               live_with_anchor=len(elig),protected=len(protected),
               helper_deadline=len(help_by),helper_eventual=len(offline),
               moved_deadline=len(moved_by),moved_eventual=len(moved),
               initial_enroll_vB=initial,orphan_vB=orphan,re_enroll_vB=replacement,
               chain_enroll_vB=anch,assembly_txs=ntx,assembly_WU=wu,assembly_vB=vb,
               sponsor_marginal_WU=spons,proof_vB=proof,
               assembly_other_WU=wu-spons-4*proof,
               chain_enroll_fee_sat=anch*SIGN_RATE,owner_move_fee_sat=owner_fee,
               sponsor_move_fee_sat=(vb*c.rate if ispair else 0),cohort_value_sat=vals(range(n)),
               protected_face_sat=vals(protected),moved_face_sat=moved_value,pq_paid_sat=moved_value-owner_fee)
    for s in SIG:
        later = len(moved)*LATER[s]
        life = anch+vb+later
        row.update({f'later{s}_vB':later,f'life{s}_vB':life,f'gross{s}_vB':life+orphan,
                    f'life{s}_vB_per_start':format(D(life)/n,'.6f'),
                    f'life{s}_vB_per_moved':format(D(life)/len(moved),'.6f') if moved else 'NA',
                    f'life{s}_fee_sat':anch*SIGN_RATE+(vb+later)*c.rate})
    row.update(expected(n,c,kind))
    assert set(offline) <= set(moved) and set(moved) <= protected <= set(liveids)
    return row

def fixtures(coins):
    # Open every archived branch, then rebuild the last block from signed pairs only.
    roots = []
    for pos in range(0,len(coins),SLOTS):
        block = coins[pos:pos+SLOTS]
        leaves = [a.leaf() for a in block]
        levels = p.tree(leaves)
        root = levels[-1][0]
        for slot,leaf in enumerate(leaves):
            proof = p.branch(levels,slot)
            assert p.open_root(leaf,slot,proof)==root
        roots.append(root)
    assert p.tree([a.leaf() for a in block])[-1][0] == roots[-1]
    assert not p.open_root(p.h(b'other'),slot,proof)==roots[-1]
    # ALL is pre-signed once per fixed group, never re-signed on failure.
    @lru_cache(maxsize=None)
    def signed_group(start,g):
        block = coins[start:start+g]
        msgs = p.fixed_messages(block)
        signatures = [p.sign(a.i,msg,1) for a,msg in zip(block,msgs)]
        assert p.verify_sig(p.fixed(p.scalar(block[0].i)),msgs[0],signatures[0])
        if g > 1: assert p.fixed_messages(block[1:])[0] != msgs[1]
        return p.h(b''.join(p.var(s) for s in signatures))
    fixed = signed_group(0,len(coins))
    pos=0; fixedstd=[]
    for g in groups(len(coins),cap('direct')):
        fixedstd.append(signed_group(pos,g)); pos+=g
    # Real synthetic signatures, unchanged at different indices beside a sponsor.
    reorder = list(reversed(coins[:min(128,len(coins))]))
    ins = [p.ref.fixture(20000)[0]] + [a.inp for a in reorder if a.i != 41]
    assert len({i[0] for i in ins}) == len(ins)
    outs = [p.ref.output(1000,b'\x51')] + [a.output for a in reorder if a.i != 41]
    for j,a in enumerate((a for a in reorder if a.i!=41),1):
        assert p.ref.digest(ins,outs,j,VERSION,LOCK)==a.digest()
    sample=coins[0]
    assert replace(sample,sig=sample.sig[:-1]+b'\x01').leaf() != sample.leaf()
    assert replace(sample,output=sample.output[:-1]+bytes([sample.output[-1]^1])).leaf()!=sample.leaf()
    return dict(n=len(coins), amount=sum(a.value for a in coins),
                min_sig=min(len(a.sig) for a in coins),max_sig=max(len(a.sig) for a in coins),
                roots=p.h(b''.join(roots)).hex(),allhash=fixed.hex(),
                stdhash=p.h(b''.join(fixedstd)).hex())

def generate():
    if not __debug__: raise RuntimeError('run without -O')
    check_weights()
    coins = [make_pair(i) for i in range(max(SIZES))]
    rolls = [draw(b'early-spend',i,3200) for i in range(len(coins))]
    allrows=[]; meta=[]
    for n in SIZES:
        sample = coins[:n]
        meta.append(fixtures(sample))
        for c in CASES:
            for m in METHODS:
                allrows.append(trial(sample,rolls[:n],c,m))
    buf=io.StringIO(newline='')
    wr=csv.DictWriter(buf, fieldnames=list(allrows[0]), delimiter='\t',lineterminator='\n')
    wr.writeheader(); wr.writerows(allrows)
    from report import render
    # All sizes used outside the main table come from the same fixture objects.
    sizes = dict(block_limit_WU=BLOCK, relay_limit_WU=MAX, cutoff=CUTOFF, margin=DEPTH_MARGIN,
                 slots=SLOTS, depth=DEPTH, siblings_bytes=len(p.h(b'')),
                 proof_fields=[len(PROOF_TAG), len(p.u32(CUTOFF)), len(bytes([0]))],
                 proof_payload_bytes=len(PROOF_OUT.script[3:]), proof_output_bytes=PROOF_OUT.size,
                 old_witness_items=len(EC_IN.witness), key_bytes=len(PQ_PAYER.witness[1][1:-1]),
                 control_bytes=len(PQ_PAYER.witness[2]), anchor_vB=ANCHOR,
                 later=[dict(signature_bytes=s, stripped=len(v.Transaction(VERSION,[pqin(s)],[PQ_OUT],LOCK).serialize(False)),
                             witness=pqin(s).witness_size+2, vB=LATER[s]) for s in SIG])
    return {'results.tsv':buf.getvalue().encode(),
            'sizes.json':(json.dumps(sizes,indent=2)+'\n').encode(),
            'REPORT.md':render(allrows,meta).encode()}

if __name__=='__main__':
    t=perf_counter()
    for name,data in generate().items():
        (DIR/name).write_bytes(data)
        print(f'{name}: {len(data)} bytes, sha256 {sha256(data).hexdigest()}')
    print(f'wall {perf_counter()-t:.3f} s')
