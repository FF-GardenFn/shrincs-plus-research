"""Recheck identical proof bodies on an organizer-source fixed-answer projection."""
from pathlib import Path
import argparse,tarfile,hashlib,json,subprocess,os
ROOT=Path(__file__).resolve().parents[1];SP=ROOT/'sparse';CACHE=ROOT/'.cache';OUT=CACHE/'sparse-grind'
PIN='382e6d9047fdd607c3c1beb8e3b19605150f28d1c2491384c0d65be185394e3b'
def sha(b):return hashlib.sha256(b).hexdigest()
def main():
    arg=argparse.ArgumentParser();arg.add_argument('--lean',default=str(CACHE/'lean-mini/bin/lean'));arg.add_argument('--receipt',type=Path);a=arg.parse_args()
    tool=str(Path(a.lean).resolve());version=subprocess.check_output([tool,'--version'],text=True).strip();assert '819816b2e0a3' in version
    arc=ROOT/'sources/golf-42da92d.tar.gz';assert sha(arc.read_bytes())==PIN;OUT.mkdir(exist_ok=True)
    source={};parts=[]
    with tarfile.open(arc) as tar:
        for f,lo,hi in [('Params','def T_POW :','\n\n'),('Params','def T_WOTS :','\n\n'),('Fors','def powGrindLoop (','theorem eval_powGrindLoop_some'),('WotsC','def wotsGrindLoop (','theorem eval_wotsGrindLoop_some')]:
            member=next(m for m in tar if m.name.endswith('/W2/Spec/'+f+'.lean'));raw=tar.extractfile(member).read().decode()
            i=raw.index(lo);part=raw[i:raw.index(hi,i)].rstrip()+'\n';parts.append(part);source[lo]=sha(part.encode())
    spec=(SP/'official/Spec.lean').read_text();scan=spec[spec.index('def scan ('):spec.index('def scheme ')];source['scan and decode']=sha(scan.encode())
    proof=(SP/'official/GrindBridge.lean').read_text().split('namespace ShrincsGolfCandidate.Sparse',1)[1]
    projected=(SP/'projection/GrindPrelude.lean').read_text()+'\n'.join(parts)+'\nend ShrincsGolfCandidate.W2.Spec\nnamespace ShrincsGolfCandidate.Sparse\nopen ShrincsGolf OracleComp ShrincsGolfCandidate.W2.Spec\n'+scan+'end ShrincsGolfCandidate.Sparse\nnamespace ShrincsGolfCandidate.Sparse'+proof
    theorems=['eval_scan','original_pow_result','scan_lt_end','original_pow_block','original_wots_interval','honest_wots_width','decode_original','decoded_reencodes']
    p=OUT/'GrindBridge.lean';p.write_text(projected+'\n'+''.join('#print axioms ShrincsGolfCandidate.Sparse.'+x+'\n' for x in theorems))
    env=dict(os.environ,LEAN_PATH=str(OUT));args=[tool,'-M','500'];jobs=[('PackedFirst',ROOT/'packed/FirstSuccess.lean'),('GrindBridge',p)];outputs=''
    native=OUT/'ShrincsGolfCandidate/Sparse';native.mkdir(parents=True,exist_ok=True)
    for mod,path in [('WireRules',SP/'Wire.lean'),('Wire',SP/'official/Wire.lean'),('Fields',SP/'official/Fields.lean')]:
        src=path.read_bytes();local=native/(mod+'.lean');local.write_bytes(src if src.startswith(b'prelude\n') else b'prelude\n'+src)
        run=subprocess.run([*args,'-o',str(local.with_suffix('.olean')),str(local)],env=env,text=True,capture_output=True)
        if run.returncode or run.stderr or 'warning:' in run.stdout:raise RuntimeError(run.stderr+run.stdout)
    for name,path in jobs:
        run=subprocess.run([*args,'-o',str(OUT/(name+'.olean')),str(path)],env=env,text=True,capture_output=True)
        if run.returncode or 'warning:' in run.stdout or run.stderr:raise RuntimeError(run.stdout+run.stderr)
        outputs=run.stdout
    axioms={}
    for t in theorems:
        line=next(x for x in outputs.splitlines() if "'ShrincsGolfCandidate.Sparse."+t+"' " in x)
        deps=line.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in line else []
        assert set(deps)<={'propext','Quot.sound','Classical.choice'};axioms[t]=deps
    result={'official_checker':False,'full_vcvio_build':False,'compiler':version,'archive_sha256':PIN,'verbatim_source_sha256':source,'bridge_file_sha256':sha((SP/'official/GrindBridge.lean').read_bytes()),'projected_source_sha256':sha(p.read_bytes()),'scope':'Unchanged promoted signing loops and candidate scan/decode, native overlay wire and exact field offsets, and shared proof text, with a fixed-answer reader on two distinct typed frames. Actual full VCVio import and machine refinement not checked.','theorems':axioms}
    if a.receipt:a.receipt.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'theorems':len(axioms),'official_checker':False,'full_vcvio_build':False}))
if __name__=='__main__':main()
