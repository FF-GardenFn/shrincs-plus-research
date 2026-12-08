"""Check the actual standard BitVec wire functions and theorem bodies, without a VCVio build."""
from pathlib import Path
import argparse,hashlib,json,subprocess,os,tempfile
ROOT=Path(__file__).resolve().parents[1];SP=ROOT/'sparse'
def sha(x):return hashlib.sha256(x).hexdigest()
def main():
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');p.add_argument('--receipt',type=Path);a=p.parse_args()
    lean=str(a.lean.resolve());version=subprocess.check_output([lean,'--version'],text=True).strip();assert '819816b2e0a3' in version
    scope='ShrincsGolfCandidate.Sparse'
    claims={'Wire':['bits_word','word_bits','at_bits','pack_fill','fill_pack','fill_pack_original_low'],
            'Fields':['pack_bit','fill_bit','nonce_source','pack_nonce','low_selector','low_slot','fill_low','fill_high','low_of_field','high_of_field','honest_block_range','original_low_of_nat']}
    sources={n:(SP/'official'/(n+'.lean')).read_bytes() for n in claims};rules=(SP/'Wire.lean').read_bytes();data={}
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as tmp:
        d=Path(tmp);env=dict(os.environ,LEAN_PATH=str(d));out=d/'ShrincsGolfCandidate/Sparse';out.mkdir(parents=True)
        for mod,src in [('WireRules',rules),*((n,b'prelude\n'+s) for n,s in sources.items())]:
            names=claims.get(mod,[])
            f=out/(mod+'.lean');f.write_bytes(src+''.join('#print axioms '+scope+'.'+t+'\n' for t in names).encode())
            proc=subprocess.run([lean,'-M','650','-o',str(f.with_suffix('.olean')),str(f)],env=env,text=True,capture_output=True)
            if proc.returncode or proc.stderr or 'warning:' in proc.stdout:raise RuntimeError(proc.stderr+proc.stdout)
            for t in names:
                line=next(x for x in proc.stdout.splitlines() if "'"+scope+"."+t+"' " in x)
                deps=line.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in line else []
                assert set(deps)<={'propext','Quot.sound','Classical.choice'};data[t]=deps
    res={'compiler':version,'official_checker':False,'full_vcvio_build':False,'source_sha256':{n:sha(s) for n,s in sources.items()},'routing_sha256':sha(rules),'scope':'Native Lean BitVec at the exact official input/output widths and actual overlay pack/fill, nonce and counter extraction. All input bits arbitrary. Only the default import header differs for the small installation.','theorems':data}
    if a.receipt:a.receipt.write_text(json.dumps(res,indent=2)+'\n')
    print(json.dumps({'theorems':len(data),'official_checker':False,'exact_overlay_wire':True}))
if __name__=='__main__':main()
