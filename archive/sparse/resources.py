"""Independent raw CFG accounting and a projected signer-cycle ceiling for the W2A variant."""
from pathlib import Path
import argparse,hashlib,json,sys,importlib.util
ROOT=Path(__file__).resolve().parents[1];LOCAL=ROOT/'sparse'
sp=importlib.util.spec_from_file_location('sparse_gen',LOCAL/'images.py');g=importlib.util.module_from_spec(sp);sp.loader.exec_module(g)
sys.path.insert(0,str(ROOT/'packed'));from raw_bounds import analyze
from signer_budget import project
def collect(out):
    cfg={m:analyze(m,b,LOCAL/'images') for m,b in [('sign',627),('verify',406)]}
    assert cfg['sign']['cycles']==57 and not cfg['sign']['hash_sites'] and not cfg['sign']['loops']
    assert cfg['verify']['cycles']==4701 and cfg['verify']['extra_compressions']==32 and len(cfg['verify']['loops'])==1
    proj=project(out/'SignerCeiling.lean',g.ARCH,g.PIN,(168,627,406),57)
    results={'official_checker':False,'cycles_bound':508712+4701,'cycle_ceiling':4226*200,
             'compressions_bound':1+(6*(1+14)+2*(1+13)+3)+5*(1+600+6)+44+32,'compressions_ceiling':4226*4121//5024,
             'signer_extra_calls':0,'signer_extra_cycles':57,'original_image_bytes':4804,'images':cfg,'signer_fuel_projection':proj}
    assert results['compressions_bound']==3233 and results['cycles_bound']==513413
    return results
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--out',type=Path,default=ROOT/'.cache/sparse-resource');v=a.parse_args();v.out.mkdir(parents=True,exist_ok=True)
    r=collect(v.out);(v.out/'resources.json').write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({k:v for k,v in r.items() if k not in ('images','signer_fuel_projection')},indent=2))
