"""Check the exact compact wire and original WCT5 signature-field declarations in the pinned Lean kernel."""
import argparse,json,os,re,subprocess,tarfile
from pathlib import Path
from images import ARCH,PIN,ROOT,LOCAL
from source import get,decl,sha
N='ShrincsGolfCandidate.WctCompact';W='ShrincsGolfCandidate.Wct5'
def main():
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');p.add_argument('--receipt',type=Path);a=p.parse_args()
    ln=str(a.lean.resolve());version=subprocess.check_output([ln,'--version'],text=True).strip();assert '819816b2e0a3' in version
    cache=ROOT/'.cache/wct-wire-proof';cache.mkdir(parents=True,exist_ok=True);env=dict(os.environ,LEAN_PATH=str(cache))
    assert sha(ARCH.read_bytes())==PIN
    src={};decls={};facts={};hashes={}
    def pull(t,end,names):
        data=get(t,end).decode();xs=[]
        for n in names.split():
            x=decl(data,n);decls[end+':'+n]=sha(x.encode());xs.append(x)
        return '\n'.join(xs)
    with tarfile.open(ARCH) as t:
        src['ShrincsGolf.Parameters']='namespace ShrincsGolf\n'+pull(t,'ShrincsGolf/Parameters.lean','Byte Bytes')+'end ShrincsGolf\n'
        src[W+'.Params']='import ShrincsGolf.Parameters\nnamespace '+W+'\nopen ShrincsGolf\n'+pull(t,'Wct5/Params.lean','S_BYTES TOTAL_NODES OFF_NODES OFF_HI OFF_CTR_FTS OFF_CTR_HT D_LAYERS M_FTS Node nodeLo nodeHi')+'end '+W+'\n'
        src[W+'.Codebook']='import '+W+'.Params\nnamespace '+W+'.Codebook\n'+pull(t,'Wct5/Codebook.lean','bitVecOfFn getLsbD_bitVecOfFn')+'end '+W+'.Codebook\n'
        src[W+'.Scheme']='import '+W+'.Codebook\nnoncomputable section\nnamespace '+W+'.Scheme\nlocal instance {k n : Nat} : DecidableEq (Fin k → BitVec n) := Classical.typeDecidableEq _\nopen ShrincsGolf '+W+' '+W+'.Codebook\n'+pull(t,'Wct5/Scheme.lean','ParsedSig sigBit encodeSig')+'end '+W+'.Scheme\n'
    for n in ['Wire','Fields']:src[N+'.'+n]=(LOCAL/(n+'.lean')).read_text()
    for mod,s in src.items():
        orig=s;names=[]
        if mod.startswith(N+'.'):
            names=re.findall(r'^theorem (\w+)',s,re.M);s+='\nset_option format.width 260\n'+''.join('#print axioms '+N+'.'+n+'\n' for n in names)
        f=cache/(mod.replace('.','/')+'.lean');f.parent.mkdir(parents=True,exist_ok=True);f.write_text(s);hashes[mod]=sha(orig.encode())
        run=subprocess.run([ln,'-M','600','-R',str(cache),'-o',str(f.with_suffix('.olean')),str(f)],env=env,text=True,capture_output=True,timeout=55)
        if run.returncode or run.stderr or 'warning:' in run.stdout:raise RuntimeError(run.stdout+run.stderr)
        for n in names:
            line=next(l for l in run.stdout.splitlines() if "'"+N+'.'+n+"' " in l);axs=line.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in line else []
            assert set(axs)<={'propext','Quot.sound','Classical.choice'},(n,axs);facts[n]=axs
    res={'compiler':version,'official_checker':False,'full_vcvio_build':False,'modules_sha256':hashes,'original_declarations_sha256':decls,'theorems':facts,'scope':'Exact native BitVec wire and honest-domain proof for the original packaged ParsedSig and encodeSig declarations, without changing their source. Does not check the full OracleComp sign/control flow or the official certificate.'}
    if a.receipt:a.receipt.parent.mkdir(parents=True,exist_ok=True);a.receipt.write_text(json.dumps(res,indent=2)+'\n')
    print(json.dumps({'native_theorems':len(facts),'original_declarations':len(decls),'official_checker':False}))
if __name__=='__main__':main()
