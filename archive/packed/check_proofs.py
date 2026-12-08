"""Replay the local kernel leaves serially; do not confuse these with an official Certificate."""
from pathlib import Path
import argparse,hashlib,json,os,re,shutil,subprocess,tempfile
from signer_budget import project
ROOT=Path(__file__).resolve().parents[1];P=ROOT/'packed';CACHE=ROOT/'.cache'
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--lean',default=os.getenv('SHRINCS_LEAN') or shutil.which('lean') or str(CACHE/'lean-mini/bin/lean'));ap.add_argument('--receipt',type=Path);a=ap.parse_args()
    version=subprocess.check_output([a.lean,'--version'],text=True).strip()
    assert '4.33.1' in version and '819816b2e0a3' in version
    mods=[('FieldBits',ROOT/'proofs/FieldBits.lean'),('PackedFirst',P/'FirstSuccess.lean'),('PackedWire',P/'Wire.lean'),('PackedTransfer',P/'Transfer.lean')]
    CACHE.mkdir(exist_ok=True)
    results={}
    with tempfile.TemporaryDirectory(dir=CACHE) as td:
        d=Path(td);env=dict(os.environ,LEAN_PATH=str(d));src=d/'SignerCeiling.lean'
        fuel=project(src);assert src.read_bytes()==(P/'evidence/SignerCeiling.lean').read_bytes();mods.append(('PackedSignerCeiling',src))
        for name,s in mods:
            proc=subprocess.run([a.lean,'-M','500','-o',str(d/(name+'.olean')),str(s)],env=env,text=True,capture_output=True)
            if proc.returncode or proc.stderr or 'warning:' in proc.stdout:raise RuntimeError(proc.stderr+proc.stdout)
            reports=re.findall(r"'(\w+\.\w+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",proc.stdout)
            assert reports and not any(set(ax.split(', '))-{'','propext','Quot.sound','Classical.choice'} for _,_,ax in reports)
            results[name]={'source_sha256':digest(s),'exit':proc.returncode,'theorems':{t:(ax.split(', ') if ax else []) for t,_,ax in reports}}
            if name=='PackedSignerCeiling':assert proc.stdout.splitlines()[0]=='18810318473'
    r={'official_checker':False,'compiler':version,'per_module_memory_limit_mb':500,'scope':'wire bit bijection; arbitrary first-success recovery; finite adaptive client, state/log equality and strong freshness; numerical limits; not VCVio or RV64IM refinement','signer_base_conservative':18810318473,'signer_with_encoder':18810318473+55291,'modules':results}
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({'compiler':version,'modules':len(results),'printed_theorems':sum(len(t['theorems']) for t in results.values()),'official_checker':False}))
if __name__=='__main__':main()
