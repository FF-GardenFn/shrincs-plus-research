"""Check the actual organizer's charge updates; quantify over arbitrary machine runs."""
import argparse,json,os,re,subprocess,sys,tarfile
from pathlib import Path
from images import ROOT,HERE,AR,PIN,sha
sys.path.append(str(ROOT/'wct'));from source import get,decl
N='ShrincsGolfCandidate.CounterRank'
def main():
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');p.add_argument('--receipt',type=Path);a=p.parse_args();lean=str(a.lean.resolve())
    c=ROOT/'.cache/rank42-walk';old=ROOT/'.cache/wct-wire-proof';env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[c,old])));facts={};parts={};mods={}
    def d(s,n):
        x=decl(s,n);parts[n]=sha(x.encode());return x
    assert sha(AR.read_bytes())==PIN
    with tarfile.open(AR) as t:pa,rv,pr=[get(t,'ShrincsGolf/'+k+'.lean').decode()for k in ('Parameters','Riscv','Programs')]
    base='import NativeRankWalk\nnamespace ShrincsGolf\n'+d(pa,'Layout')+'namespace Riscv\n'+d(rv,'Image')+'end Riscv\n'+''.join(d(pr,n)for n in ('Submission','RunResult','HonestResult'))
    base+='''
class NativeRuns where
  invoke : (sub : Submission) → (p : Program) → Input sub.sizes p → OracleComp HashSpec (RunResult (Output sub.sizes p))
def Submission.run [NativeRuns] (sub : Submission) := NativeRuns.invoke sub
end ShrincsGolf
namespace Function
def update {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) (b : α) := if b=a then v else f b
end Function
namespace ShrincsGolf
variable [NativeRuns]
'''+d(pr,'Submission.honest')+'end ShrincsGolf\n'
    s=(HERE/'Charges.lean').read_text();s='import NativeChargeDefs\n'+s[s.index('namespace '+N):]
    for k in ('before_verify42','budget_coordinates42','honest_success42'):s=s.replace('theorem '+k,'theorem '+k+' [NativeRuns]')
    for n,body in [('NativeChargeDefs',base),(N+'.Charges',s)]:
        names=re.findall(r'^theorem (\w+)',body,re.M);f=c/(n.replace('.','/')+'.lean');mods[n]=sha(body.encode());f.write_text(body+'\nset_option format.width 300\n'+''.join('#print axioms '+N+'.'+k+'\n'for k in names))
        v=subprocess.run([lean,'-j','1','-M','530','-R',str(c),'-o',str(f.with_suffix('.olean')),str(f)],env=env,capture_output=True,text=True,timeout=26)
        if v.returncode or v.stderr or 'warning:'in v.stdout:raise RuntimeError(v.stdout+v.stderr)
        for k in names:
            l=next(z for z in v.stdout.splitlines() if "'"+N+'.'+k+"'"in z);xs=l.split('axioms: [',1)[1][:-1].split(', ')if 'axioms: ['in l else [];assert set(xs)<={'propext','Classical.choice','Quot.sound'};facts[k]=xs
    v={'official_checker':False,'compiler':subprocess.check_output([lean,'--version'],text=True).strip(),'theorems':facts,'original_declarations_sha256':parts,'module_source_sha256':mods,'scope':'Exact official honest and charge updates for arbitrary machine-run effects. For each fixed H, equals keygen and sign charges assuming equal keygen outcome and equal two run charges, whether sign succeeds or is filtered. Positive outcomes plus verification imply honest success; every message in a single OracleComp list then succeeds. Full random-oracle moment, finite table and raw image linkage are separate.'}
    if a.receipt:a.receipt.write_text(json.dumps(v,indent=2)+'\n')
    print(json.dumps({'native_charge_and_completeness_facts':len(facts),'official_checker':False}))
if __name__=='__main__':main()
