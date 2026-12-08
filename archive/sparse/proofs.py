"""Replay sparse wire, recovery, adaptive game and signer arithmetic with the pinned Lean kernel."""
from pathlib import Path
import argparse,hashlib,json,os,re,shutil,subprocess,tempfile,sys
ROOT=Path(__file__).resolve().parents[1];SP=ROOT/'sparse'
import resources
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--lean',default=os.getenv('SHRINCS_LEAN') or shutil.which('lean') or str(ROOT/'.cache/lean-mini/bin/lean'));ap.add_argument('--receipt',type=Path);a=ap.parse_args()
    version=subprocess.check_output([a.lean,'--version'],text=True).strip();assert '4.33.1' in version and '819816b2e0a3' in version
    results={};cache=ROOT/'.cache'
    with tempfile.TemporaryDirectory(dir=cache) as tmp:
        d=Path(tmp);env=dict(os.environ,LEAN_PATH=str(d));resources.collect(d);signer=d/'SignerCeiling.lean'
        assert signer.read_bytes()==(SP/'evidence/SignerCeiling.lean').read_bytes()
        for mod,p in [('PackedFirst',ROOT/'packed/FirstSuccess.lean'),('PackedTransfer',ROOT/'packed/Transfer.lean'),
                      ('SparseWire',SP/'Wire.lean'),('SparseRecovery',SP/'Honest.lean'),('SparseSignerCeiling',signer)]:
            q=subprocess.run([a.lean,'-M','500','-o',str(d/(mod+'.olean')),str(p)],env=env,capture_output=True,text=True)
            if q.returncode or q.stderr or 'warning:' in q.stdout:raise RuntimeError(q.stderr+q.stdout)
            arr=re.findall(r"'(\w+\.\w+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",q.stdout)
            assert arr and all(set(dep.split(', '))<={'','propext','Quot.sound','Classical.choice'} for _,_,dep in arr)
            if mod=='SparseSignerCeiling':assert q.stdout.splitlines()[0]=='18762362284'
            results[mod]={'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'exit':0,'theorems':{n:(s.split(', ') if s else []) for n,_,s in arr}}
    r={'official_checker':False,'compiler':version,'max_memory_mb_per_module':500,'scope':'physical wire identities, first-hit recovery under signer field hypotheses, generic adaptive interaction and actual sparse freshness, numeric limits. Not the official game or interpreter refinement.','conservative_sign_cycles':18762362284+57,'modules':results}
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({'official_checker':False,'modules':len(results),'reported_theorems':sum(len(x['theorems']) for x in results.values()),'sign_cycles':r['conservative_sign_cycles']}))
if __name__=='__main__':main()
