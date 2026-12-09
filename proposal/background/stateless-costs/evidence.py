"""Matched changes, a second tree-cost ledger, and checks on every displayed cell."""
from dataclasses import replace
from pathlib import Path
from math import ceil, comb, log2, isclose
import json, re
from model import *
from forests import roundforest, pors, shape_counts, trial_count
from search import TYPES

ROOT=Path(__file__).resolve().parent


def ots(name):
    if name[0]=='T':
        return tw(int(name[1:]))
    if name[0]=='C':
        return cplus(*map(int,name[1:].split('+')))
    l,w,v=map(int,name[1:].split('/'))
    c=count(l,w,v)
    if name[0]=='R':
        assert c>=U
        return OTS(name,w,l,v,v,v)
    assert 0<c<U
    K=divup(120*U,c)
    return OTS(name,w,l,v,v,v,1,U/c,max(2,divup((K-1).bit_length(),8)),(U//c).bit_length()-1,K)


def validate():
    cells=0
    for fam in TYPES:
        data=json.loads((ROOT/(fam+'.json')).read_text())
        for rule,row in data.items():
            for m,entry in row.items():
                if entry is None:
                    continue
                size,sc,vc,kg,d,h,top,name,fn,ctr,t,cap=entry
                o=ots(name)
                assert (ctr,t,cap)==(o.counter,o.carry,o.radix)
                hp,r=divmod(h,d)
                ht=[hp]*(d-r)+[hp+1]*r
                ht.remove(top)
                ht.append(top)
                sites=0
                if fn.startswith('rounds'):
                    sites=int(fn[-1]) if '/s' in fn else 0
                    f=roundforest(h,sites)
                elif fn.startswith('P'):
                    a,k,i,g=map(int,fn[1:].split('/'))
                    f=next(x for x in pors(h,a,k) if x.name==fn)
                else:
                    a,k,g=map(int,fn.split('/'))
                    f=fors(a,k,g)
                    assert g==gate_needed(h,a,k)
                assert f.name==fn
                # Recount the wire as a product of field cardinalities.
                volume=(cap or 1<<(8*ctr))**d << (8*(17+16*f.count-sites)+128*(h+d*o.l)-d*t)
                assert divup((volume-1).bit_length(),8)==size
                # Traverse the set of off-path subtrees, then finish only the roots needed.
                sign=PR+HM*f.trials+f.build+510*sites
                verify=HM+f.verify
                for idx,b in enumerate(ht):
                    for j in range(b):
                        sign+=(1<<j)*o.leaf+(1<<j)-1
                    sign+=o.l*o.w-o.vmean+o.draws
                    if idx<d-1 or sites:
                        sign+=o.vmean+bind(o.l)+b-int(idx==d-1)
                    verify+=o.vmax+o.gate_v+bind(o.l)+b
                root=o.leaf
                for _ in range(top):
                    root=2*root+1
                assert kg==root+510*bool(sites)
                assert verify==vc and isclose(sign,sc,rel_tol=1e-14)
                assert sc<=int(m)*BASE
                assert ((rule not in ('abs','both','printed','kg') or vc<=2792)
                    and (rule not in ('483','both') or 1000*vc<=483*size)
                    and (rule!='820' or 1000*vc<=820*size)
                    and (rule not in ('printed','kg') or 5777*vc<=2792*size)
                    and (rule!='kg' or kg<=292351))
                cells+=1
    print(f'CHECKED {cells} grid and sensitivity cells: field capacity, sibling walks, verifier, keygen, caps.')


def ablations():
    o=tw(4); f=fors(13,10)
    base=totals(o,5,9,f)
    low=next(x for l in range(20,41) if (x:=ranks(l,16,128,False)))
    high=ranks(29,25,128,False)
    assert high.vmax==337
    g=gate_needed(45,13,9)
    short=ranks(24,32,112,True)
    pl=replace(short,radix=0,carry=0)
    lab=replace(short,radix=0)
    control=next(x for l in range(20,41) if (x:=ranks(l,32,128,False)))
    P=[x for x in pors(45,15,11) if x.name=='P15/11/108/3'][0]
    I,total=shape_counts(15,11)[-1]
    unc=replace(P,count=I+1,verify=I+11,trials=trial_count((1<<45)*total,3))
    heights=(7,8)
    extra_kg=sum(1<<(9-i) for i in heights)
    extra_sign=5*extra_kg-len(heights)  # omitted top path
    extra_v=5*len(heights)
    search=2*(256-1)  # two joins on every nonzero independent trial
    def same(x): return totals(x,5,9,f)
    cases=[
        ('checksum to C4',base,same(cplus(4))),
        (f'independent {g}-bit gate; delete one FORS tree',base,totals(o,5,9,fors(13,9,g))),
        ('rank only, radix 16',base,same(low)),
        ('larger radix 16 to 25',same(low),same(high)),
        ('rank rejection, radix 32',same(control),same(pl)),
        ('dense label on that rejection',same(pl),same(lab)),
        ('pack its unchanged counter range',same(lab),same(short)),
        ('PORS path-length filter',totals(o,5,9,unc),totals(o,5,9,P)),
        ('linked rounds in place of FORS',base,totals(o,5,9,roundforest(45))),
        ('one searched byte, both halves available',(1,0,0,0),(0,0,search,search)),
        ('double two levels, keep 128 bits',(0,0,0,0),(0,extra_v,extra_sign,extra_kg)),
        ('double and shorten two levels (cost only)',(extra_v//8,0,0,0),(0,extra_v,extra_sign,extra_kg)),
    ]
    print(f'CHECKED controls: {low.name} -> {high.name}; {control.name} -> {pl.name}; {short.carry} carried bits, K={short.radix}; PORS I={I}->108')
    for name,x,y in cases:
        print(f'{name}: saved {x[0]-y[0]} B; delta mean {y[2]-x[2]:+.1f}; V {y[1]-x[1]:+}; KG {y[3]-x[3]:+}')
    return cases


def sources():
    prop=ROOT.parents[1]; repo=ROOT.parents[2]
    spec=(prop/'spec/SHRINCS.md').read_text()
    def const(name):
        return re.search(r'CONST START '+name+r' -->(.*?)<!-- CONST END',spec)[1]
    assert list(map(int,map(const,['SHRINCS_SL_SIGNATURE_SIZE','STATELESS_VERIFY_COMPRESSIONS_MIN',
           'STATELESS_VERIFY_COMPRESSIONS_MAX','STATELESS_SIGN_COMPRESSIONS_AVG'])))==[5777,467,2792,BASE]
    assert '128 bits of classical and 64 bits of quantum security' in spec
    board=(prop/'background/BOARD-NOTES.md').read_text()
    row=next(s for s in board.splitlines() if s.startswith('| 2,803 |'))
    assert all(s in row for s in ('37 Merkle nodes','2,299 compressions','394,955'))
    rules=(prop/'spec/RULES.md').read_text()
    assert all(s in rules for s in ('3,744,996','4,121','5,024'))
    floor_study=(repo/'challenge/p824/k3/REPORT.md').read_text()
    assert '2,314 blocks, 2,294 calls' in floor_study
    f5=(repo/'challenge/f5/SPEC.md').read_text()
    assert all(s in f5 for s in ('[13,14,13,11]','[15,16,15,14]','18,694'))
    assert sum([15,16,15,14])-sum([13,14,13,11])==9
    s,v=2803,2299
    print(f'CHECKED board arithmetic: V/S={v/s:.6f}; caps at {s} B: literal .483={483*s//1000}, literal .82={820*s//1000}, challenge={4121*s//5024}')
    simp,rd=[json.loads((ROOT/(fam+'.json')).read_text())['both']['1'][0] for fam in ('C+gate','rounds')]
    assert (simp,rd)==(4987,3638)
    print(f'CHECKED gap={5777-s}; {simp} saves {5777-simp} ({(5777-simp)/(5777-s):.1%}); {rd} saves {5777-rd} ({(5777-rd)/(5777-s):.1%}), {rd-s} above board.')
    print(f'CHECKED board-native two-hash change: {37}/8={37/8} bytes of fields; z1 literal padded SHA: 2314+2294={2314+2294} verifier blocks.')


if __name__=='__main__':
    sources()
    validate()
    ablations()
