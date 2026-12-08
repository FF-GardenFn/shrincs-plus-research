"""Rebuild the exact-wire, public first-hit and signing-log lemmas with the pinned native Lean kernel."""
import argparse,json,re,subprocess,tempfile
from pathlib import Path
from codec import LONG_WIDTH,SHORT_WIDTH,RAD,WINDOW,BITS,PREFIX,MIX_LIMIT,S,bases,full,pack,recover
from screen import HERE,ROOT,N,REV,PIN,compile_mod,sha
from log_source import sources

PURE=('Colex','Lanes','CounterWire','ByteWire','Search','FirstHit')
UNITS=(*PURE,'SigningLog','FixtureAscending','FixtureTagged')
BASE='ea390c6e6ee242f5f6933c723911f84ff0c66a48'
COMMAND='python3 -B v3window/wire_check.py --receipt v3window/wire.json'

def fixture(label,v):
    short=(HERE/'vectors'/(label+'.sig')).read_bytes()
    prefix,flags,_=bases(short);cs=tuple(v['recovered_counters']);long=full(prefix,flags,cs)
    assert sha(short)==v['signature_sha256'] and sha(long)==v['core_signature_sha256']
    assert pack(long)==short and recover(short,lambda stage,prev,i:prev==cs[:stage] and cs[stage]==i)==long
    def literal(w):return '0x'+w[::-1].hex()+'#'+str(8*len(w))
    ns='Fixture'+label.title()
    s=f"""import {N}.FirstHit
namespace {N}.{ns}
open {N}.Wire
set_option maxRecDepth 8192
set_option exponentiation.threshold 30000
def expanded : Long := {literal(long)}
def compact : Short := {literal(short)}
theorem bytes_pack : pack expanded=some compact := by decide
theorem bytes_restore : restore compact (honestOffsets expanded)=some expanded :=
  @restores_signed expanded compact bytes_pack
end {N}.{ns}
"""
    return ns,s,dict(full_sha256=sha(long),short_sha256=sha(short),bytes_full=len(long),bytes_short=len(short),counters=cs)

def check(lean,dev=False,last=None,emit=None):
    ver=subprocess.check_output([lean,'--version'],text=True).strip()
    assert '4.33.1' in ver and '819816b2' in ver
    raw=HERE/'codec.py';vr=HERE/'vectors/receipt.json';old=json.loads(vr.read_text())
    assert sha(raw.read_bytes())==old['local_sources']['codec.py']
    assert (PREFIX,PREFIX+sum(LONG_WIDTH)//8,S,LONG_WIDTH,SHORT_WIDTH,RAD,WINDOW,BITS,MIX_LIMIT)==(2912,2944,2942,(41,23,44,23,23,22,16,55,9),(41,44,55,22,10,11,11,11,35),(46,56,65,33),(8,8,4,4,4),(25,23,23,23,22),21416915520)
    assert PREFIX*8+sum(SHORT_WIDTH)==S*8
    deps,source_info=sources()
    modules=[(N+'.'+u,(HERE/(u+'.lean')).read_text(),'Colex.' if u=='Colex' else 'Wire.') for u in PURE]
    modules.extend((m,b,None) for m,b in deps)
    modules.append((N+'.SigningLog',(HERE/'SigningLog.lean').read_text(),'Wire.'))
    vectors={}
    for lab in ('ascending','tagged'):
        u,s,rec=fixture(lab,old['vectors'][lab]);vectors[lab]=rec;modules.append((N+'.'+u,s,u+'.'))
    hashes={};keys={};facts={}
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as td:
        d=ROOT/'.cache/v3window-wire-dev' if dev else Path(td);d.mkdir(exist_ok=True)
        for m,src,ns in modules:
            unit=m.split('.')[-1];hashes[m]=sha(src.encode())
            names=[ns+k for k in re.findall(r'^theorem (\w+)',src,re.M)] if ns else []
            dep=[i for i in re.findall(r'^import (\S+)',src,re.M) if i in keys]
            key=sha((ver+hashes[m]+str(names)+''.join(keys[x] for x in dep)).encode());keys[m]=key
            cache=d/(unit+'.checked.json');obj=d/(m.replace('.','/')+'.olean')
            if dev and obj.exists() and cache.exists() and (cached:=json.loads(cache.read_text()))['key']==key:
                got=cached['facts']
            else:
                got=compile_mod(lean,d,m,src,names)
                if dev:cache.write_text(json.dumps(dict(key=key,facts=got)))
            assert not facts.keys()&got.keys();facts.update(got)
            if emit and ns and not unit.startswith('Fixture'):
                out=emit/(m.replace('.','/')+'.lean');out.parent.mkdir(parents=True,exist_ok=True);out.write_text(src)
            if unit==last:break
    hand={n:sha((HERE/n).read_bytes()) for n in ('wire_check.py','log_source.py','screen.py','codec.py','../wct/source.py')}
    return dict(local_source_base=BASE,promoted_source_revision=REV,promoted_archive_sha256=PIN,
        upstream_declarations=source_info,local_driver_sha256=hand,rv_vector_receipt_sha256=sha(vr.read_bytes()),
        vectors=vectors,lean=ver,command=COMMAND,module_sha256=hashes,theorems=facts,
        full_bytes=2944,short_bytes=2942,official_checker=False,full_vcvio_build=False,
        scope='Exact-byte partial inverse, layered first-hit recovery for arbitrary fixed public predicates under the signer-first premise, freshness and lifetime for the pinned dependent signing log, and concrete fixture bytes. No RV refinement, charged game simulation, cryptographic probability bound or official result follows from this receipt.')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean')
    p.add_argument('--diagnostic',action='store_true',help='reuse dependency-keyed local development objects')
    p.add_argument('--through',choices=UNITS);p.add_argument('--receipt',type=Path);p.add_argument('--emit',type=Path)
    a=p.parse_args()
    if (a.receipt or a.emit) and (a.diagnostic or a.through):p.error('receipt/export requires a clean, complete build')
    r=check(str(a.lean.resolve()),a.diagnostic,a.through,a.emit)
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps(dict(checked=len(r['theorems']),modules=list(r['module_sha256']),official_checker=False)))
