"""Kernel-check the message digest decision on the actual candidate RV64IM verifier image."""
import argparse,json,re,struct,subprocess,tarfile,tempfile
from pathlib import Path
from machine_check import N,HERE,ROOT,REV,PIN,IMG,compile_mod,fetch_body,literal_images,parentlib,sha
from gate_source import G,units
from log_source import decl
BASE='cd919d4727556717c9c6e3ee1c0950bbbc66477e'
def inputs():
    trusted,steps,pins=parentlib.trusted()
    with tarfile.open(IMG) as new,tarfile.open(parentlib.ARCHIVE) as old:
        names=('ShrincsGolf/Parameters.lean','ShrincsGolf/Riscv.lean','lake-manifest.json')
        identical={f:sha(parentlib.get(new,f)) for f in names}
        assert all(identical[f]==sha(parentlib.get(old,f)) for f in names)
        rv=parentlib.get(new,'ShrincsGolf/Riscv.lean').decode()
        hashes={n:decl(rv,n) for n in ('hashArgumentsValid','writeHash')}
    # Supply the two omitted official declarations only in the small native build.
    # The canonical candidate imports ShrincsGolf.Riscv through its usual imports.
    hm='ShrincsGolf.LocalHashDeclarations'
    trusted[hm]='import ShrincsGolf.Riscv\nnamespace ShrincsGolf.Riscv\nopen RiscvZkvm.Rv64\n'+''.join(hashes.values())+'end ShrincsGolf.Riscv\n'
    pins=dict(pins,**{n:sha(s.encode()) for n,s in hashes.items()})
    generated=literal_images()
    generated[N+'.Steps']=steps.replace(parentlib.N,N)
    generated[G+'Base']=(HERE/'FtsGateBase.lean').read_text()
    generated.update(units());generated[G]=(HERE/'FtsGate.lean').read_text()
    generated[G+'AfterHash']=(HERE/'FtsGateAfterHash.lean').read_text()
    generated[N+'.RetryCore']=(HERE/'RetryCore.lean').read_text()
    generated[N+'.FtsFetch']=fetch_body('fts',1400,1383)
    generated[N+'.FtsRetry']=(HERE/'FtsRetry.lean').read_text()
    generated[G+'Cycle']=(HERE/'FtsGateCycle.lean').read_text()
    return trusted,generated,pins,identical

def check(lean,dev=False,target=None,emit=None):
    ver=subprocess.check_output([lean,'--version'],text=True).strip()
    assert '4.33.1' in ver and '819816b2' in ver and sha(IMG.read_bytes())==PIN
    vr=HERE/'vectors/receipt.json';previous=json.loads(vr.read_text())
    image=(HERE/'images/verify.code').read_bytes();dg=sha(image)
    assert dg==previous['images']['images']['verify']['sha256']
    assert sha((HERE/'reference.py').read_bytes())==previous['local_sources']['reference.py']
    trusted,gen,pins,identical=inputs()
    modules=trusted|gen;ordered={}
    def visit(m):
        if m in ordered:return
        src=modules[m]
        for dep in re.findall(r'^(?:public |private )?(?:meta |all )?import (\S+)',src,re.M):
            if dep in modules:visit(dep)
        ordered[m]=src
    local_module='ShrincsGolf.LocalHashDeclarations'
    if not target or target in ('Cycle','AfterHash'):visit(local_module)
    visit(G+('Cycle' if not target else '' if target=='Decision' else target))
    hashes={};keys={};facts={}
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as td:
        d=ROOT/'.cache/v3w-machine-dev' if dev else Path(td);d.mkdir(exist_ok=True)
        for m,canonical in ordered.items():
            src=('import '+local_module+'\n' if m==G+'AfterHash' else '')+canonical
            checks=re.findall(r'^theorem (\w+)',src,re.M) if m in gen else []
            hashes[m]=sha(src.encode());deps=[x for x in re.findall(r'^(?:public |private )?(?:meta |all )?import (\S+)',src,re.M) if x in keys]
            key=sha((ver+hashes[m]+repr(checks)+''.join(keys[x] for x in deps)).encode());keys[m]=key
            cache=d/(m+'.dev.json');obj=d/(m.replace('.','/')+'.olean')
            if dev and obj.exists() and cache.exists() and (old:=json.loads(cache.read_text()))['key']==key:
                got=old['facts']
            else:
                got=compile_mod(lean,d,m,src,checks) if m in gen else parentlib.compile_one(lean,d,m,src,[])
                if dev:cache.write_text(json.dumps(dict(key=key,facts=got)))
            if m.startswith(G):facts.update(got)
            if emit and m in gen:
                f=emit/(m.replace('.','/')+'.lean');f.parent.mkdir(parents=True,exist_ok=True);f.write_text(canonical)
    return dict(command='python3 -B v3window/gate_check.py --receipt v3window/gate.json',local_source_base=BASE,
        source_revision=REV,archive_sha256=PIN,verifier_sha256=dg,rv_semantics_sha256=parentlib.RVD,
        shared_sources=identical,upstream_declaration_sha256=pins,compiler=ver,module_sha256=hashes,
        local_sources={n:sha((HERE/n).read_bytes()) for n in ('gate_check.py','gate_source.py','machine_check.py','FtsGate.lean','FtsGateBase.lean','FtsGateAfterHash.lean','FtsGateCycle.lean','reference.py','log_source.py','../wct/source.py')},
        new_theorems=facts,entry_pc=9632,on_accept_pc=9720,on_failure_pc=9696,
        ordinary_cycles=dict(failed_fields=[4,7,11,15],accepted=16,miss_to_next_hash=[10,13,17,21],last_miss_to_restore=[6,9,13,17]),image_words=[f'{i:08x}' for i in struct.unpack('<16I',image[4*1384:4*1400])],
        official_checker=False,scope='The actual post-HASH message predicate on all response words for the stated PC, response pointer and thresholds. Exact branch destination, memory frame, retry-register preservation and ordinary cycle cost. Binds an arbitrary 256-bit digest through the pinned writeHash, with exact ECALL fetch and argument-validity facts. For a miss, composes the actual retry or exhausted instruction path; a next attempt increments the request header by 256. Does not step the probabilistic execute function or prove setup, restore or whole-program resources.')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean')
    p.add_argument('--diagnostic',action='store_true');p.add_argument('--target',help='development-only FtsGate module suffix')
    p.add_argument('--emit',type=Path);p.add_argument('--receipt',type=Path);a=p.parse_args()
    if (a.emit or a.receipt) and (a.diagnostic or a.target):p.error('receipt/export requires a fresh full run')
    r=check(str(a.lean.resolve()),a.diagnostic,a.target,a.emit)
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps(dict(gate_theorems=len(r['new_theorems']),modules=len(r['module_sha256']),ordinary_cycles=r['ordinary_cycles'],official_checker=False)))
