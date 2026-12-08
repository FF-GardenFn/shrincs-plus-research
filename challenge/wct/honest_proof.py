"""Verify exact charge and success transport for every shared-oracle message list."""
import argparse,json,re,subprocess,tarfile,os
from pathlib import Path
from images import ROOT,LOCAL,ARCH,PIN
from source import sha,decl,get
from interaction_proof import N
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');ap.add_argument('--receipt',type=Path);a=ap.parse_args()
    c=ROOT/'.cache/wct-wire-proof';lean=str(a.lean.resolve());env=dict(os.environ,LEAN_PATH=str(c));assert sha(ARCH.read_bytes())==PIN
    src=(LOCAL/'HonestTransfer.lean').read_text();orig={};mods={};facts={}
    def dd(s,n):
        v=decl(s,n);orig[n]=sha(v.encode());return v
    with tarfile.open(ARCH) as t:
        pr,pa,rv=[get(t,'ShrincsGolf/'+x+'.lean').decode() for x in ('Programs','Parameters','Riscv')]
    run='import NativeOrganizer\nimport '+N+'.Leaves\nnamespace ShrincsGolf\n'
    run+=dd(pa,'Layout')+'namespace Riscv\n'+dd(rv,'Image')+'end Riscv\n'
    for n in ('Submission','RunResult','HonestResult'):run+=dd(pr,n)
    run+='''
class NativeRuns where
  invoke : (sub : Submission) → (p : Program) → Input sub.sizes p → OracleComp HashSpec (RunResult (Output sub.sizes p))
def Submission.run [NativeRuns] (sub : Submission) := NativeRuns.invoke sub
end ShrincsGolf
namespace Function
def update {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) (b : α) := if b=a then v else f b
end Function
namespace ShrincsGolf
variable [NativeRuns]
'''
    run+=dd(pr,'Submission.honest')+'end ShrincsGolf\n'
    stop=src.index('/-- Actual challenge completeness')
    mid=src[src.index('namespace '+N):stop].replace('theorem honest_observed','variable [NativeRuns] in\ntheorem honest_observed')
    ns=re.findall(r'^theorem (\w+)',src[:stop],re.M)
    for mod,txt,names in [('NativeHonest',run,[]),(N+'.HonestTransfer','import NativeHonest\n'+mid+'end '+N+'\n',ns)]:
        mods[mod]=sha(txt.encode());f=c/(mod.replace('.','/')+'.lean');f.write_text(txt+'\nset_option format.width 260\n'+''.join('#print axioms '+N+'.'+n+'\n' for n in names))
        v=subprocess.run([lean,'-j','1','-M','500','-R',str(c),'-o',str(f.with_suffix('.olean')),str(f)],env=env,capture_output=True,text=True,timeout=25)
        if v.returncode or v.stderr or 'warning:' in v.stdout:raise RuntimeError(v.stdout+v.stderr)
        for n in names:
            l=next(z for z in v.stdout.splitlines() if "'"+N+'.'+n+"'" in z);xs=l.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in l else [];assert set(xs)<={'propext','Classical.choice','Quot.sound'};facts[n]=xs
    out={'compiler':subprocess.check_output([lean,'--version'],text=True).strip(),'official_checker':False,'native_modules_sha256':mods,'original_declarations_sha256':orig,'checked_fragment_sha256':sha(src[:stop].encode()),'all_source_sha256':sha(src.encode()),'theorems':facts,'scope':'Verbatim organizer Submission.honest, RunResult, HonestResult, image and submission types, universal underlying run effects, standard nondependent Nat function update. Both byte formats return identical success and per-program compression charges for the complete three-stage honest interaction, assuming canonical signing and the displayed projected machine effects. A whole finite message list remains one oracle computation. The full Finset/ENNReal certificate wrappers and actual RV64 machine premises are separate.'}
    if a.receipt:a.receipt.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'native_honest_transport_facts':len(facts),'official_checker':False}))
if __name__=='__main__':main()
