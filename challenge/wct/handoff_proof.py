"""Check full buffer outputs and joining original word 1 on the actual RV data types."""
import argparse,json,os,re,subprocess,tarfile
from pathlib import Path
from images import ROOT,LOCAL,ARCH,PIN
from source import get,decl,sha
from interaction_proof import N
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--receipt',type=Path);ap.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');a=ap.parse_args()
    c=ROOT/'.cache/wct-machine-proof';lean=str(a.lean.resolve());env=dict(os.environ,LEAN_PATH=str(c));prev=json.loads((LOCAL/'evidence/memory.json').read_bytes())
    assert sha((LOCAL/'Memory.lean').read_bytes())==prev['modules_sha256'][N+'.Memory'] and sha(ARCH.read_bytes())==PIN
    with tarfile.open(ARCH) as t:
        rv=get(t,'Wct5/Machine/Rv.lean').decode();he=get(t,'Wct5/Machine/Helpers.lean').decode()
    op='open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64\n'
    nm='ShrincsGolfCandidate.Wct5.Machine.Rv';src=(LOCAL/'Handoff.lean').read_text()
    steps=decl(rv,'Steps.of_eq')+decl(rv,'Steps.trans')
    t='import '+N+'.Memory\nnamespace '+nm+'\n'+op+steps+'end '+nm+'\n'
    # The ABI reader's general contract is an explicit argument above. The project instantiation
    # uses its real finite-sum readBuffer_getLsbD theorem; it is not synthesized as an axiom here.
    stop=src.index('/-- Original challenge readBuffer instantiation.');t+='\n'+src[src.index('namespace '+N):stop]+'end '+N+'\n'
    ns=re.findall(r'^theorem (\w+)',src[:stop],re.M)
    f=c/(N.replace('.','/')+'/Handoff.lean');f.write_text(t+'\nset_option format.width 260\n'+''.join('#print axioms '+N+'.'+n+'\n' for n in ns))
    v=subprocess.run([lean,'-j','1','-M','550','-R',str(c),'-o',str(f.with_suffix('.olean')),str(f)],env=env,capture_output=True,text=True,timeout=30)
    if v.returncode or v.stderr or 'warning:' in v.stdout:raise RuntimeError(v.stdout+v.stderr)
    facts={}
    for n in ns:
        l=next(z for z in v.stdout.splitlines() if "'"+N+'.'+n+"'" in z);xs=l.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in l else [];assert set(xs)<={'propext','Classical.choice','Quot.sound'};facts[n]=xs
    res={'compiler':prev['compiler'],'official_checker':False,'actual_proof_fragment_sha256':sha(src[:stop].encode()),'all_source_sha256':sha(src.encode()),'original_steps_sha256':sha(steps.encode()),'original_reader_lemma_sha256':sha(decl(he,'readBuffer_getLsbD').encode()),'theorems':facts,'scope':'Unconditional full RAM-buffer equality for any start state on both raw adapters, plus genuine execution through word 1 into verifier word 2 with x5=3659. Generic reader theorem checked; final three declarations instantiate the original finite-sum ABI reader in the full project and are staged, not locally checked.'}
    if a.receipt:a.receipt.write_text(json.dumps(res,indent=2)+'\n')
    print(json.dumps({'full_buffer_and_entry_native':len(facts),'official_checker':False}))
if __name__=='__main__':main()
