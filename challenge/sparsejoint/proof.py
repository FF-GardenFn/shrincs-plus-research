"""Fresh, serial kernel check of the 2,927-byte wire, source-derived log and finite counting lemmas."""
import argparse,json,os,re,subprocess,sys,tarfile,tempfile
from pathlib import Path
from parent import HERE,ROOT,REV,PIN,A,sha
from wire import expand
sys.path.insert(0,str(ROOT/'wct'))
from source import decl,get
sys.path.pop(0)
N='ShrincsGolfCandidate.SparseJoint'
VCV_SHA='81e0c525e833cf4a5688ba93ee9647a22bf83aa75af8600ef30c6f72f2e958ec'
VCV_REV='25f26bfee60d6700644eb1a69f091091948f15da'
def log_types():
    v=ROOT/'sources/vcvio-25f26bf.tar.gz';assert sha(v.read_bytes())==VCV_SHA and sha(A.read_bytes())==PIN
    with tarfile.open(v) as vt,tarfile.open(A) as t:
        def read(ar,k):return get(ar,k).decode()
        assert VCV_REV in read(t,'lake-manifest.json')
        p=read(t,'ShrincsGolf/Parameters.lean');s=read(t,'ShrincsGolf/Security.lean')
        vs=read(vt,'VCVio/OracleComp/OracleSpec.lean');ts=read(vt,'VCVio/OracleComp/QueryTracking/Structures.lean')
        verified_source={k:sha(get(t,k)) for k in ('ShrincsGolf/Security.lean','ShrincsGolf/Parameters.lean',
            'submission/ShrincsGolfCandidate/Sparse2928/Proof/SparseWire.lean',
            'submission/ShrincsGolfCandidate/Sparse2928/Proof/SparseSearch.lean',
            'submission/ShrincsGolfCandidate/Sparse2928/Proof/SparseLifetime.lean',
            'submission/ShrincsGolfCandidate/Sparse2928/Proof/SparseVerifyComplete.lean')}
    def section(s,start,end):
        a=s.index(start);return s[a:s.index(end,a)].rstrip()+'\n'
    pars={k:decl(p,k) for k in ('Byte','Bytes','Message','PublicKey','SecretKey','Sizes','LIFETIME')}
    parts={k:decl(vs,k) for k in ('OracleSpec','Domain','Range')}
    parts['ofFn and singletonSpec']=section(vs,'@[reducible, always_inline] def ofFn','instance')
    parts['QueryLog']=section(ts,'@[reducible] def QueryLog','namespace QueryLog')
    parts.update({k:decl(s,k) for k in ('SigningSpec','SigningLog','Contains','WithinLifetime')})
    pm='import Init\nnamespace ShrincsGolf\n'+''.join(pars.values())+'end ShrincsGolf\n'
    sm='import ShrincsGolf.Parameters\nuniverse u v\n'+parts['OracleSpec']+'attribute [implicit_reducible] OracleSpec\nnamespace OracleSpec\nvariable {ι : Type u}\n'
    sm+=''.join(parts[k] for k in ('Domain','Range','ofFn and singletonSpec','QueryLog'))+'end OracleSpec\nnamespace ShrincsGolf\nopen OracleSpec\n'
    sm+=parts['SigningSpec']+parts['SigningLog']+'namespace SigningLog\nvariable {sizes : Sizes}\n'+parts['WithinLifetime']+parts['Contains']+'end SigningLog\nend ShrincsGolf\n'
    return {'ShrincsGolf.Parameters':pm,'ShrincsGolf.Security':sm},verified_source,{k:sha(v.encode()) for k,v in (pars|parts).items()}
def check(lean):
    ver=subprocess.check_output([lean,'--version'],text=True).strip();assert '819816b2' in ver
    mods,public,fragments=log_types();mods['ShrincsGolfCandidate.V3Window.Colex']=(ROOT/'v3window/Colex.lean').read_text()
    for name in ('Buckets','Shape','Counters','Capacity','Wire','Tails','Projection','SigningLog'):mods[N+'.'+name]=(HERE/(name+'.lean')).read_text()
    vr=HERE/'vectors/receipt.json';vectors=json.loads(vr.read_bytes())['vectors']
    for name,rec in vectors.items():
        z=(HERE/'vectors'/(name+'.sig')).read_bytes();w=expand(z)
        assert sha(z)==rec['signature_sha256'] and sha(w)==rec['expanded_sha256']
        mods[N+'.Fixture'+name.title()]=f'import {N}.Wire\nnamespace {N}\nset_option maxRecDepth 8000\nset_option exponentiation.threshold 30000\nprivate def f_{name} : Full := 0x{int.from_bytes(w,"little"):x}#23424\nprivate def z_{name} : Compact := 0x{int.from_bytes(z,"little"):x}#23416\ntheorem packs_{name} : pack f_{name}=some z_{name} := by decide +kernel\ntheorem expands_{name} : expand z_{name}=some f_{name} := expands_packed packs_{name}\nend {N}\n'
    results={};module_sha={}
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as td:
        d=Path(td)
        for module,src in mods.items():
            names=re.findall(r'^theorem (\w+)',src,re.M) if module.startswith(N+'.') else []
            if module==N+'.Projection':names=['Projection.'+n for n in names]
            full=src+'\nset_option format.width 800\n'+''.join('#print axioms '+N+'.'+n+'\n' for n in names)
            f=d/(module.replace('.','/')+'.lean');f.parent.mkdir(parents=True,exist_ok=True);f.write_text(full);module_sha[module]=sha(full.encode())
            out=subprocess.run([lean,'-j1','-M540','-R',str(d),'-o',f.with_suffix('.olean'),f],env=dict(os.environ,LEAN_PATH=str(d)),capture_output=True,text=True,timeout=38)
            if out.returncode or out.stderr or 'warning:' in out.stdout:raise RuntimeError(module+'\n'+(out.stdout+out.stderr).replace(str(d)+'/','')[:2400])
            for n in names:
                hits=re.findall(re.escape("'"+N+'.'+n+"'")+r' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])',out.stdout)
                assert len(hits)==1,n
                ax=[x.strip() for x in hits[0].split(',') if x];assert set(ax)<={'propext','Quot.sound','Classical.choice'}
                results[n]=ax
    return dict(command='python3 -B sparsejoint/proof.py --receipt sparsejoint/kernel.json',compiler=ver,
        parent_revision=REV,parent_archive_sha256=PIN,vcvio_revision=VCV_REV,vcvio_source_sha256=VCV_SHA,
        exact_organizer_source_sha256=public,verbatim_log_fragments_sha256=fragments,module_sha256=module_sha,
        candidate_sources_sha256={name:sha((HERE/name).read_bytes()) for name in ('proof.py','wire.py','adapter.c','build.py','parent.py')},
        tested_program_manifest_sha256=sha((HERE/'images/manifest.json').read_bytes()),vector_receipt_sha256=sha(vr.read_bytes()),
        theorems=results,official_checker=False,official_score=None,
        scope='Exact compact/full byte partial inverse and signing-log freshness; cardinality, finite witness arithmetic and adaptive-fiber counting. No claim of full shared-oracle probability, RV refinement or whole-program resource proof.')
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--receipt',type=Path);a=ap.parse_args();r=check(str((ROOT/'.cache/lean-mini/bin/lean').resolve()))
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(len(r['theorems']),'theorems;',len(r['module_sha256']),'fresh modules; official score: none')
