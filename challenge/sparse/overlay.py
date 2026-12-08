"""Materialize a reviewable W2A overlay from immutable local sources. No certificate is claimed."""
from pathlib import Path
import argparse,hashlib,json,struct,tarfile
ROOT=Path(__file__).resolve().parents[1];SP=ROOT/'sparse';IM=SP/'images'
ARCH=ROOT/'sources/golf-42da92d.tar.gz';PIN='382e6d9047fdd607c3c1beb8e3b19605150f28d1c2491384c0d65be185394e3b'
def listwords(ws):
    return '[\n  '+',\n  '.join(', '.join('0x%08x'%w for w in ws[i:i+8]) for i in range(0,len(ws),8))+'\n]'
def write(out):
    assert hashlib.sha256(ARCH.read_bytes()).hexdigest()==PIN
    out.mkdir(parents=True,exist_ok=True);files={}
    with tarfile.open(ARCH) as tar:
        for m in tar:
            if m.isfile() and '/submission/ShrincsGolfCandidate/' in m.name:
                k=m.name.split('/submission/',1)[1];assert '..' not in Path(k).parts
                files[k]=tar.extractfile(m).read()
    files['ShrincsGolfCandidate/Sparse/WireRules.lean']=(SP/'Wire.lean').read_bytes().removeprefix(b'prelude\n')
    files['ShrincsGolfCandidate/Sparse/FirstSuccess.lean']=(ROOT/'packed/FirstSuccess.lean').read_bytes().removeprefix(b'prelude\n')
    for name in ('Wire','Fields','Spec','GrindBridge','Blocks'):
        files['ShrincsGolfCandidate/Sparse/'+name+'.lean']=(SP/'official'/(name+'.lean')).read_bytes()
    parts=['import ShrincsGolfCandidate.W2.Prog.Images','import ShrincsGolfCandidate.W2.Ref.SignTop','namespace ShrincsGolfCandidate.Sparse','open ShrincsGolf ShrincsGolfCandidate.W2.Prog','set_option maxRecDepth 16384','set_option maxHeartbeats 4000000']
    for mode,ns,length in [('keygen','Keygen.keygenImage',168),('sign','Sign.signImage',627),('verify','verifyImage',406)]:
        code=(IM/(mode+'.code')).read_bytes();ws=struct.unpack('<%dI'%(len(code)//4),code)
        assert not (IM/(mode+'.data')).read_bytes()
        if mode=='keygen':parts.append(f'def keygen : Riscv.Image := {ns}')
        else:
            patch=191 if mode=='sign' else 0
            parts.append(f'def {mode}Tail : List (BitVec 32) := '+listwords(ws[length:]))
            parts.append(f'def {mode} : Riscv.Image where\n  code := ({ns}.code.take {patch}) ++ [0x{ws[patch]:08x}] ++ ({ns}.code.drop {patch+1}) ++ {mode}Tail\n  data := []')
        # Exact upstream-list equality is deliberately a real downstream obligation, not an assumed digest.
        parts.append(f'theorem {mode}_raw_words : {mode}.code = '+listwords(ws)+' := by rfl')
    parts+=['theorem original_sign_room : ShrincsGolfCandidate.W2.Ref.SignTop.C_SIGN_TOTAL + 57 < CYCLE_LIMIT := by decide','end ShrincsGolfCandidate.Sparse']
    files['ShrincsGolfCandidate/Sparse/Images.lean']=('\n\n'.join(parts)+'\n').encode()
    s='''import ShrincsGolf
import ShrincsGolfCandidate.Sparse.Images
import ShrincsGolfCandidate.Sparse.GrindBridge
import ShrincsGolfCandidate.Sparse.Blocks

namespace ShrincsGolf.Challenge
open ShrincsGolfCandidate.Sparse

def submission : ShrincsGolf.Submission where
  sizes := ⟨4226⟩
  layout := { message := 0, secretKey := 32, publicKey := 64, signature := 128 }
  image
    | .keygen => keygen
    | .sign => sign
    | .verify => verify

theorem signature_bytes : submission.sizes.signature = 4226 := rfl
theorem layout_offsets : submission.layout =
    { message := 0, secretKey := 32, publicKey := 64, signature := 128 } := rfl
set_option maxRecDepth 16384 in
theorem algorithm_bytes : (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 5464 := by decide
set_option maxRecDepth 16384 in
theorem sparse_admission : submission.Admission := by
  constructor
  · decide
  · intro p; cases p <;> decide

theorem sparse_verify_budget : 513413 ≤ submission.sizes.signature * VERIFICATION_CYCLES_PER_BYTE := by decide

/-- Identical actual program, initialization, output and query trace for every key. -/
theorem sparse_keygen_run (sk : SecretKey) :
    submission.run .keygen sk = ShrincsGolfCandidate.W2.Prog.W2_SUBMISSION.run .keygen sk := rfl

end ShrincsGolf.Challenge
'''
    files['Solution.lean']=s.encode()
    claim={'S':4226,'C':513413,'A':5464,'layout':{'message':0,'secret_key':32,'public_key':64,'signature':128}}
    files['claim.json']=(json.dumps(claim,separators=(',',':'))+'\n').encode()
    assert not any(str(p.relative_to(out)) not in files for p in out.rglob('*') if p.is_file())
    for k,v in files.items():
        dest=out/k;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(v)
    return {'official_checker':False,'full_Lean_build':False,'missing_exports':['certificate'],'claim':claim,
            'files':len(files),'source_sha256':{k:hashlib.sha256(v).hexdigest() for k,v in files.items() if '/Sparse/' in k or k in ('Solution.lean','claim.json')}}
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--out',type=Path,default=ROOT/'.cache/sparse-submission');a.add_argument('--receipt',type=Path);o=a.parse_args();r=write(o.out)
    if o.receipt:o.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps(r,indent=2))
