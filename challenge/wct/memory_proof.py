"""Bind the complete memory postconditions of the raw adapter Steps to the exact BitVec wires."""
import argparse,json,os,re,subprocess,sys,tarfile
from pathlib import Path
from images import ROOT,LOCAL,ARCH,PIN
from source import get,decl,sha
from machine_proof import NS,RVN,program
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');ap.add_argument('--receipt',type=Path);a=ap.parse_args();lean=str(a.lean.resolve());c=ROOT/'.cache/wct-machine-proof';env=dict(os.environ,LEAN_PATH=str(c))
    receipt=json.loads((LOCAL/'evidence/steps.json').read_text());assert receipt['verified_adapter_source_sha256']==sha((LOCAL/'Adapters.lean').read_bytes())==sha(program()[0].encode())
    assert sha(ARCH.read_bytes())==PIN and subprocess.check_output([lean,'--version'],text=True).strip()==receipt['compiler']
    for n,h in receipt['modules_sha256'].items():
        f=c/(n.replace('.','/')+'.lean')
        assert sha(f.read_bytes().split(b'\nset_option format.width 260\n#print axioms',1)[0])==h,(n,'Run wct/machine_proof.py first')
    sources={};original={};facts={}
    def compile(mod,s,names=()):
        sources[mod]=sha(s.encode());f=c/(mod.replace('.','/')+'.lean');f.parent.mkdir(parents=True,exist_ok=True);f.write_text(s+'\nset_option format.width 260\n'+''.join('#print axioms '+NS+'.'+n+'\n' for n in names))
        t=subprocess.run([lean,'-j','1','-M','600','-R',str(c),'-o',str(f.with_suffix('.olean')),str(f)],env=env,capture_output=True,text=True,timeout=45)
        if t.returncode or t.stderr or 'warning:' in t.stdout:raise RuntimeError(t.stdout+t.stderr)
        for n in names:
            line=next(z for z in t.stdout.splitlines() if "'"+NS+'.'+n+"' " in z);ax=line.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in line else []
            assert set(ax)<={'propext','Quot.sound','Classical.choice'};facts[n]=ax
    with tarfile.open(ARCH) as t:
        rv=get(t,'Wct5/Machine/Rv.lean').decode();he=get(t,'Wct5/Machine/Helpers.lean').decode()
    nh='ShrincsGolfCandidate.Wct5.Machine.Helpers'
    s='import '+RVN+'\nnamespace '+nh+'\nopen RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv\n'
    for raw,names in [(rv,'byteOffset_eq alignToDword_toNat'),(he,'extractByte_getLsbD getLsbD_mask8 replaceByte_getLsbD extractByte_replaceByte_eq extractByte_replaceByte_ne byteOffset_lt_8 alignToDword_add_byteOffset getByte_setByte_eq getByte_setByte_ne')]:
        for n in names.split():v=decl(raw,n);original[n]=sha(v.encode());s+=v
    compile(nh,s+'end '+nh+'\n')
    for n in ('Wire','Bytes','Memory'):
        s=(LOCAL/(n+'.lean')).read_text();compile(NS+'.'+n,s,re.findall(r'^theorem (\w+)',s,re.M) if n!='Wire' else [])
    r={'compiler':receipt['compiler'],'official_checker':False,'steps_receipt_sha256':sha((LOCAL/'evidence/steps.json').read_bytes()),'modules_sha256':sources,'verbatim_memory_lemmas_sha256':original,'theorems':facts,'scope':'All input byte vectors and machine memories: both raw adapter final memories match the encoded or expanded bit vector in every signature byte; exact frame over all addresses. Uses the pinned machine-state word/byte definitions and original WCT5 byte-store lemmas. Does not establish the preceding/following original core computation.'}
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({'wire_and_machine_memory_theorems':len(facts),'official_checker':False}))
if __name__=='__main__':main()
