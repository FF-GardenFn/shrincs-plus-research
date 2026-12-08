"""Bounded checks in the pinned Lean 4.33.1 kernel, one compilation at a time."""
import argparse,hashlib,json,os,re,subprocess
from pathlib import Path
from tail_chains import generate,NS
HERE=Path(__file__).resolve().parent;ROOT=HERE.parent
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');ap.add_argument('--receipt',type=Path);a=ap.parse_args()
    c=ROOT/'.cache/rank42-lean';lean=str(a.lean.resolve());env=dict(os.environ,LEAN_PATH=str(c));version=subprocess.check_output([lean,'--version'],text=True).strip()
    assert '4.33.1' in version and '819816b2' in version
    mods={};facts={}
    for mod,src in [('Rank',(HERE/'Rank.lean').read_text()),('Tail',(HERE/'Tail.lean').read_text()),('TailNumbers',generate())]:
        names=re.findall(r'^theorem (\w+)',src,re.M);f=c/(NS.replace('.','/')+'/'+mod+'.lean');f.parent.mkdir(parents=True,exist_ok=True)
        f.write_text(src+'\nset_option format.width 300\n'+''.join('#print axioms '+NS+'.'+n+'\n' for n in names))
        v=subprocess.run([lean,'-j','1','-M','500','-R',str(c),'-o',str(f.with_suffix('.olean')),str(f)],capture_output=True,text=True,env=env,timeout=35)
        if v.returncode or v.stderr or 'warning:' in v.stdout:raise RuntimeError(v.stdout+v.stderr)
        for n in names:
            z=next(l for l in v.stdout.splitlines() if "'"+NS+'.'+n+"'" in l);ax=z.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in z else [];assert set(ax)<={'propext','Classical.choice','Quot.sound'};facts[n]=ax
        mods[mod]=hashlib.sha256(src.encode()).hexdigest()
    r={'official_checker':False,'compiler':version,'modules_sha256':mods,'theorems':facts,'scope':'Actual 27,624-bit and 27,616-bit full signatures; partial inverses, unrepresentable responses, injectivity. Exact success proportions, six rational power bounds and dyadic union inequality; does not instantiate the official shared-oracle completeness event or prove execution of the images.'}
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({'native_facts':len(facts),'official_checker':False}))
if __name__=='__main__':main()
