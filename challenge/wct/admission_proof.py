"""Evaluate the actual organizer Admission and verificationCycleLimit fields on the exact raw images."""
import argparse,json,os,re,subprocess,tarfile
from pathlib import Path
from images import ROOT,LOCAL,ARCH,PIN
from source import sha,decl,get
from interaction_proof import N
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--receipt',type=Path);ap.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');a=ap.parse_args()
    c=ROOT/'.cache/wct-machine-proof';lean=str(a.lean.resolve());env=dict(os.environ,LEAN_PATH=str(c));assert sha(ARCH.read_bytes())==PIN
    with tarfile.open(ARCH) as t:ps,rv,pr,st=[get(t,'ShrincsGolf/'+f+'.lean').decode() for f in ('Parameters','Riscv','Programs','Statements')]
    src=(LOCAL/'Submission.lean').read_text();defs={};facts={}
    def dd(s,n):
        b=decl(s,n);defs[n]=sha(b.encode());return b
    t='import '+N+'.Keygen\nimport '+N+'.Sign\nimport '+N+'.Verify\nnamespace ShrincsGolf\n'
    for n in ('MAX_PROGRAM_BYTES','MAX_SIGNATURE_BYTES','VERIFICATION_CYCLES_PER_BYTE','Program','Sizes','Layout','Sizes.Valid'):t+=dd(ps,n)
    t+='namespace Riscv\n'
    for n in ('dataBase','layoutBuffers','DisjointBuffers','LayoutValid','Image.Valid'):t+=dd(rv,n)
    t+='end Riscv\n'+dd(pr,'Submission')+dd(st,'Submission.Admission')+'end ShrincsGolf\n'
    for mod,body,names in [('NativeAdmission',t,[]),(N+'.Submission','import NativeAdmission\n'+src[src.index('namespace '+N):],re.findall(r'^theorem (\w+)',src,re.M))]:
        f=c/(mod.replace('.','/')+'.lean');f.write_text(body+'\nset_option format.width 260\n'+''.join('#print axioms '+N+'.'+n+'\n' for n in names))
        r=subprocess.run([lean,'-j','1','-M','550','-R',str(c),'-o',str(f.with_suffix('.olean')),str(f)],env=env,capture_output=True,text=True,timeout=30)
        if r.returncode or r.stderr or 'warning:' in r.stdout:raise RuntimeError(r.stdout+r.stderr)
        for n in names:
            l=next(z for z in r.stdout.splitlines() if "'"+N+'.'+n+"'" in z);axs=l.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in l else [];assert set(axs)<={'propext','Classical.choice','Quot.sound'};facts[n]=axs
    out={'official_checker':False,'compiler':subprocess.check_output([lean,'--version'],text=True).strip(),'source_sha256':sha(src.encode()),'original_declarations_sha256':defs,'theorems':facts,'scope':'Genuine official Admission predicate and exact numerical verificationCycleLimit for the literal candidate Submission using previously checked image modules. This discharges these two proposition shapes in a native source projection; it does not create a Certificate or an official checker receipt.'}
    if a.receipt:a.receipt.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'native_submission_facts':len(facts),'official_checker':False}))
if __name__=='__main__':main()
