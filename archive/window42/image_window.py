"""Bind the literal Window42 words to actual image admission and pricing in the unmodified interpreter."""
import argparse,json,os,re,struct,subprocess,tarfile
from pathlib import Path
from codec import HERE,ROOT
from images import originals,PIN,AR,sha
from resources_window import words
N='ShrincsGolfCandidate.Window42';O='ShrincsGolfCandidate.Wct5.Machine.Images'
def image_source():
    s='import '+O+'\nnamespace '+N+'\nopen ShrincsGolf ShrincsGolf.Riscv\nset_option maxRecDepth 16384\nset_option maxHeartbeats 5000000\n'
    s+='''def priced (x : BitVec 32) : Bool := match decodeInstruction x with
  | none => false
  | some i => instructionCycles i == (if (x.toNat%128==51 || x.toNat%128==59) && x.toNat/2^25==1 then 4 else 1)
'''
    for n in ['keygen','sign','verify']:
        w=words(n);ss='[\n  '+',\n  '.join(', '.join('0x%08x#32'%v for v in w[k:k+8])for k in range(0,len(w),8))+'\n]'
        s+=f'def {n}Raw : List (BitVec 32) := '+ss+'\n'
        s+=(f'def keygen := {O}.keygenImage\n' if n=='keygen' else f'def {n} : Image := ⟨{n}Raw,[]⟩\n')
        s+=f'theorem {n}_raw : {n}.code={n}Raw := rfl\ntheorem {n}_prices : {n}.code.all priced=true := by decide\ntheorem {n}_bytes : {n}.byteSize={4*len(w)} := by decide\n'
    return s+'end '+N+'\n'
def run(lean):
    c=ROOT/'.cache/window42-image';shared=ROOT/'.cache/rank42-machine';c.mkdir(exist_ok=True)
    (c/'ShrincsGolfCandidate').mkdir(exist_ok=True)
    for k in ('ShrincsGolfCandidate/Wct5','ShrincsGolf','RiscvZkvm'):
        link=c/k;target=shared/k;assert target.is_dir(),'first run wct42/image_proof.py'
        if not link.exists():link.symlink_to(target,target_is_directory=True)
        assert link.resolve()==target.resolve()
    parent=json.loads((ROOT/'wct42/evidence/images.json').read_bytes());assert parent['source_archive']==PIN
    assert sha(AR.read_bytes())==PIN
    for n,d in parent['modules_sha256'].items():
        if n.startswith(('ShrincsGolfCandidate.CounterRank.',)):continue
        source=(shared/(n.replace('.','/')+'.lean')).read_text();assert sha(source.split('\nset_option format.width 300\n')[0].encode())==d,n
    v=subprocess.check_output([lean,'--version'],text=True).strip();assert '819816b2' in v;facts={};hs={}
    for n,src in [('Images',image_source()),('Submission',(HERE/'Submission.lean').read_text())]:
        f=c/(N.replace('.','/')+'/'+n+'.lean');f.parent.mkdir(parents=True,exist_ok=True);hs[n]=sha(src.encode());names=re.findall(r'^theorem (\w+)',src,re.M)
        f.write_text(src+'\nset_option format.width 400\n'+''.join('#print axioms '+N+'.'+k+'\n'for k in names))
        p=subprocess.run([lean,'-j1','-M560','-R',str(c),'-o',str(f.with_suffix('.olean')),str(f)],env=dict(os.environ,LEAN_PATH=str(c)),capture_output=True,text=True,timeout=40)
        if p.returncode or p.stderr or 'warning:'in p.stdout:raise RuntimeError((p.stdout+p.stderr)[:2600])
        for k in names:
            line=next(l for l in p.stdout.splitlines()if "'"+N+'.'+k+"'"in l);ax=line.split('axioms: [',1)[1][:-1].split(', ')if 'axioms: ['in line else []
            assert set(ax)<={'propext','Quot.sound','Classical.choice'};facts[k]=ax
    return {'official_checker':False,'upstream_sha256':PIN,'riscv_source_sha256':parent['original_riscv_archive'],'compiler':v,'source_sha256':hs,'words':sum(len(words(n))for n in ['keygen','sign','verify']),'theorems':facts,'scope':'Actual organizer Admission, cycle-limit proposition, image sizes, every decoded raw word and ordinary dispatch pricing. Run-time behavior and other certificate fields require separate evidence.'}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');p.add_argument('--receipt',type=Path);a=p.parse_args();v=run(str(a.lean.resolve()))
    if a.receipt:a.receipt.write_text(json.dumps(v,indent=2)+'\n')
    print(json.dumps({'words':v['words'],'facts':len(v['theorems']),'official_checker':False}))
