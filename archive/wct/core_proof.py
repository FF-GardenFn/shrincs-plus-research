"""Verify which entire original RV signing/verification blocks survive each changed ROM word."""
import argparse,json,os,re,subprocess,tarfile
from pathlib import Path
from images import ROOT,LOCAL,ARCH,PIN
from source import sha,get,decl
N='ShrincsGolfCandidate.WctCompact'
def main():
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');p.add_argument('--receipt',type=Path);a=p.parse_args();lean=str(a.lean.resolve());c=ROOT/'.cache/wct-machine-proof'
    base=json.loads((LOCAL/'evidence/steps.json').read_text());assert sha((LOCAL/'Adapters.lean').read_bytes())==base['verified_adapter_source_sha256']
    assert (c/(N.replace('.','/')+'/Adapters.olean')).is_file(),'Run wct/machine_proof.py first'
    assert sha(ARCH.read_bytes())==PIN
    with tarfile.open(ARCH) as tar:codeAt=decl(get(tar,'Wct5/Machine/Rv.lean').decode(),'CodeAt')
    hdr='import ShrincsGolfCandidate.WctCompact.Adapters\nnamespace ShrincsGolfCandidate.Wct5.Machine.Rv\nopen RiscvZkvm.Rv64 ShrincsGolf.Riscv\n'+codeAt+'end ShrincsGolfCandidate.Wct5.Machine.Rv\n'
    aux=c/'NativeCodeAt.lean';aux.write_text(hdr);env=dict(os.environ,LEAN_PATH=str(c))
    v=subprocess.run([lean,'-j','1','-M','550','-R',str(c),'-o',str(aux.with_suffix('.olean')),str(aux)],env=env,capture_output=True,text=True,timeout=15);assert not v.returncode and not v.stderr and not v.stdout,(v.stdout,v.stderr)
    body=(LOCAL/'Core.lean').read_text();names=re.findall(r'^theorem (\w+)',body,re.M);f=c/(N.replace('.','/')+'/Core.lean');f.write_text('import NativeCodeAt\n'+body+'\nset_option format.width 260\n'+''.join('#print axioms '+N+'.'+n+'\n' for n in names))
    r=subprocess.run([lean,'-j','1','-M','550','-R',str(c),'-o',str(f.with_suffix('.olean')),str(f)],env=dict(os.environ,LEAN_PATH=str(c)),capture_output=True,text=True,timeout=38)
    if r.returncode or r.stderr or 'warning:' in r.stdout:raise RuntimeError(r.stdout+r.stderr)
    fs={}
    for n in names:
        l=next(x for x in r.stdout.splitlines() if "'"+N+'.'+n+"'" in x);ax=l.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in l else [];assert set(ax)<={'propext','Classical.choice','Quot.sound'};fs[n]=ax
    res={'compiler':base['compiler'],'official_checker':False,'source_sha256':sha(body.encode()),'machine_receipt_sha256':sha((LOCAL/'evidence/steps.json').read_bytes()),'theorems':fs,'original_CodeAt_sha256':sha(codeAt.encode()),
         'scope':'Checks all original ROM words except the two splice locations; for all machine states and all original Steps witnesses, signing ordinary transitions transfer unchanged. All original verifier ECALL fetches transfer, as do all original signer ECALL fetches away from success word 206. No claim about an old invalid fetch beyond the original image or the all-program result.'}
    if a.receipt:a.receipt.write_text(json.dumps(res,indent=2)+'\n')
    print(json.dumps({'native_core_facts':len(fs),'official_checker':False}))
if __name__=='__main__':main()
