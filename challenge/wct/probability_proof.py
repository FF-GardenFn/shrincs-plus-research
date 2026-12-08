"""Check arbitrary cache/state interpreters and terminal probability pushforward implications."""
import argparse,json,os,re,subprocess
from pathlib import Path
from images import ROOT,LOCAL
from source import sha
from interaction_proof import N
def main():
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');p.add_argument('--receipt',type=Path);a=p.parse_args()
    c=ROOT/'.cache/wct-wire-proof';lean=str(a.lean.resolve());env=dict(os.environ,LEAN_PATH=str(c))
    prev=json.loads((LOCAL/'evidence/counted.json').read_bytes());assert sha((LOCAL/'Counted.lean').read_bytes())==prev['modules_sha256'][N+'.Counted']
    txt=(LOCAL/'Probability.lean').read_text();f=c/(N.replace('.','/')+'/Probability.lean');ns=re.findall(r'^theorem (\w+)',txt,re.M)
    f.write_text(txt+'\nset_option format.width 260\n'+''.join('#print axioms '+N+'.'+n+'\n' for n in ns))
    v=subprocess.run([lean,'-j','1','-M','480','-R',str(c),'-o',str(f.with_suffix('.olean')),str(f)],env=env,capture_output=True,text=True,timeout=24)
    if v.returncode or v.stderr or 'warning:' in v.stdout:raise RuntimeError(v.stdout+v.stderr)
    facts={}
    for n in ns:
        l=next(z for z in v.stdout.splitlines() if "'"+N+'.'+n+"'" in z);xs=l.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in l else [];assert set(xs)<={'propext','Classical.choice','Quot.sound'};facts[n]=xs
    out={'compiler':prev['compiler'],'official_checker':False,'proof_sha256':sha(txt.encode()),'theorems':facts,'scope':'The actual WCT5 counter with genuine VCVio simulateQ and Lean StateT: any lazy table handler, initial table and starting count yield identical charges after terminal relabeling. Event domination for any lawful event functional, explicitly assuming pushforward and monotonicity. No rebuild of ENNReal/SPMF or machine refinement claimed.'}
    if a.receipt:a.receipt.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'cache_and_event_facts_native':len(facts),'official_checker':False}))
if __name__=='__main__':main()
