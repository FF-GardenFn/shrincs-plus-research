"""Replay Window42's ordinary retry paths on the pinned native Lean kernel, without network access."""
import argparse
import json
import os
import re
import struct
import subprocess
from pathlib import Path

from codec import HERE, ROOT
from images import AR, PIN, sha
from adapter_solver import branch, jump
from image_window import image_source
from prove_window import N
from retry_build import trusted_sources

CHECKPOINT = '078ba1f183729f5e90b6c34fe8fc3481c7a5a759'
IMAGE = '2a1ecbf9d2395cc2e25176f95974820d1ff4a5648eba05d97f7f559c6c03c037'
RV = '6f717244e7d67bef46e0424664e37520a3c03c627308d897c06eebaa81cd9e06'
AXIOMS = {'propext', 'Quot.sound', 'Classical.choice'}

def proof_modules():
    """Dependency order and the exported judgments to check for unexpected axioms."""
    m = {'RetryBase': ['incremented_header', 'incremented_other_memory', 'inspect_preserves_memory']}
    for tag in ('Message', 'Wots'):
        s = tag.lower()
        m['Retry'+tag+'Words'] = []
        m['Retry'+tag+'Accept'] = [s+'_accept']
        m['Retry'+tag+'Last'] = [s+'_last']
        m['Retry'+tag+'Prefix'] = [s+'Prefix']
        m['Retry'+tag+'Suffix'] = [s+'Suffix', tag+'Update.outMem', tag+'Update.outPC']
        m['Retry'+tag+'Again'] = [s+'_retry', s+'_retry_header']
    m['CounterStep'] = ['low_nat', 'message_bounded_increment', 'wots_bounded_increment']
    m['Retry'] = []
    return m

def literal_paths(raw):
    """Independent branch-target and instruction-price cross-check, from the bytes."""
    words = [w for (w,) in struct.iter_unpack('<I', raw)]
    cases = {}
    for label, site, success, retry in (('message', 29, 30, 22), ('wots', 161, 162, 154)):
        for case, target, cost in (('accept', success, 3), ('last', 179, 8), ('retry', retry, 13)):
            path, pc, n = [], site, 0
            while pc != target:
                assert pc not in path and len(path) < 14
                path.append(pc)
                w = words[pc]; op = w & 127
                assert op in (3, 19, 35, 51, 55, 99, 111)
                assert not (op == 51 and w >> 25 == 1)
                if op == 111:
                    assert (w >> 7) & 31 == 0
                    pc += jump(w) // 4
                elif op == 99:
                    assert (w >> 12) & 7 == 0
                    take = case != 'accept' if n == 0 else case == 'last'
                    n += 1
                    pc += branch(w) // 4 if take else 1
                else:
                    pc += 1
            assert len(path) == cost and n == (1 if case=='accept' else 2)
            cases[label+'_'+case] = dict(path_words=path, next_word=target, ordinary_cycles=cost, hash_calls=0)
    return cases

def check(lean):
    # A fresh pass compiles every unit from pinned sources; no prior .olean or search path is trusted.
    cache = ROOT/'.cache/window42-retry-kernel'
    cache.mkdir(exist_ok=True)
    rv = ROOT/'sources/riscv-4634e41.tar.gz'
    assert sha(AR.read_bytes()) == PIN and sha(rv.read_bytes()) == RV
    raw = (HERE/'images/verify.code').read_bytes()
    assert sha(raw) == IMAGE
    image = image_source()
    assert sha(image.encode()) == json.loads((HERE/'images-lean.json').read_bytes())['source_sha256']['Images']
    version = subprocess.check_output([lean,'--version'],text=True).strip()
    assert '4.33.1' in version and '819816b2' in version
    units, parts = trusted_sources(rv)
    names = proof_modules()
    for name in names:
        folder = HERE if name in ('Retry','CounterStep') else HERE/'retry_sources'
        units[N+'.'+name] = (folder/(name+'.lean')).read_text()
    digests, facts = {}, {}
    for name, body in units.items():
        checks = names.get(name.removeprefix(N+'.'), [])
        tail = '\nset_option format.width 600\n' + ''.join('#print axioms '+N+'.Retry.'+k+'\n' for k in checks)
        source = cache/(name.replace('.','/')+'.lean')
        source.parent.mkdir(parents=True,exist_ok=True)
        source.write_text(body+tail)
        digests[name] = sha(body.encode())
        r = subprocess.run([lean,'-j1','-M540','-R',str(cache),'-o',str(source.with_suffix('.olean')),str(source)],
            env=dict(os.environ,LEAN_PATH=str(cache)),capture_output=True,text=True,timeout=42)
        if r.returncode or r.stderr or ('warning:' in r.stdout and not name.startswith('RiscvZkvm.')):
            raise RuntimeError(name+'\n'+(r.stdout+r.stderr)[:2500])
        for k in checks:
            ident = re.escape("'"+N+'.Retry.'+k+"'")
            pattern = ident+r" (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
            hits = list(re.finditer(pattern,r.stdout))
            assert len(hits)==1,(k,r.stdout)
            listing=hits[0].group(1)
            deps=[] if listing is None else [x.strip() for x in listing.split(',')]
            assert set(deps) <= AXIOMS, (k,deps)
            facts[k] = deps
    assert len(facts) == 22
    return dict(official_checker=False, source_revision=CHECKPOINT, verifier_sha256=IMAGE, parent_archive=PIN,
        rv_archive=RV, compiler=version, command='python3 -B window42/retry_proof.py --receipt window42/retry.json',
        image_module_sha256=sha(image.encode()), module_source_sha256=digests,
        unchanged_upstream_declarations=parts, theorems=facts, paths=literal_paths(raw),
        scope='For any machine state at either patched continuation, exact fetched ordinary steps, price and final state '
        'for pass, exhausted window and retry. The header write preserves every other address and every non-residue '
        'bit. x10 is the gate result on entry. No walk or termination premise. HASH, gate computation and downstream '
        'tree execution are separate. This native source projection is not a full organizer certificate.')

if __name__=='__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean')
    p.add_argument('--receipt',type=Path)
    a = p.parse_args(); receipt = check(str(a.lean.resolve()))
    if a.receipt: a.receipt.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({'theorems':len(receipt['theorems']), 'paths':len(receipt['paths']), 'official_checker':False}))
