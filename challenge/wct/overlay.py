"""Produce a partial review overlay in the official layout; there is no certificate export."""
import argparse,json,struct,tarfile
from pathlib import Path
from images import ROOT,LOCAL,ARCH,PIN
from source import sha
NS='ShrincsGolfCandidate.WctCompact';OR='ShrincsGolfCandidate.Wct5.Machine.Images'
def literal(ws):return '[\n  '+',\n  '.join(', '.join('0x%08x#32'%w for w in ws[i:i+8]) for i in range(0,len(ws),8))+'\n]'
def module(mode):
    raw=(LOCAL/'images'/(mode+'.code')).read_bytes();ws=struct.unpack('<%dI'%(len(raw)//4),raw)
    head='import '+OR+'\nnamespace '+NS+'\nopen ShrincsGolf ShrincsGolf.Riscv '+OR+'\nset_option maxRecDepth 16384\nset_option maxHeartbeats 5000000\n'
    if mode=='keygen':body='def keygen : Image := keygenImage\n'
    else:
        length,at=(579,206) if mode=='sign' else (473,0);body=f'def {mode}Tail : List (BitVec 32) := '+literal(ws[length:])+f'\ndef {mode} : Image where\n  code := ({mode}Code.take {at}) ++ [0x{ws[at]:08x}#32] ++ ({mode}Code.drop {at+1}) ++ {mode}Tail\n  data := []\n'
    body+=f'theorem {mode}_raw : {mode}.code = '+literal(ws)+' := rfl\n'
    body+=f'theorem {mode}_bytes : {mode}.byteSize={len(raw)} := by decide\n'
    # HALT/HASH are recognized as ECALL. Their cost is separately assigned by execute.
    body+=f'theorem {mode}_unit_dispatch : {mode}.code.all (fun w => match decodeInstruction w with\n  | some ins => instructionCycles ins == 1\n  | none => false)=true := by decide\n'
    return head+body+'end '+NS+'\n'
def write(out):
    assert sha(ARCH.read_bytes())==PIN
    files={}
    with tarfile.open(ARCH) as t:
        for m in t:
            if m.isfile() and '/submission/ShrincsGolfCandidate/' in m.name:
                name=m.name.split('/submission/',1)[1];assert '..' not in Path(name).parts;files[name]=t.extractfile(m).read()
    for s in ('Wire','Fields','Bytes','Adapters','Memory','SignDomain','Logs','Interaction','GameCore','Counted','Probability','Organizer','Core','Routines','Handoff','Submission','Leaves','HonestTransfer','LoadBase','Loader'):
        files['ShrincsGolfCandidate/WctCompact/'+s+'.lean']=(LOCAL/(s+'.lean')).read_bytes()
    for n in ('keygen','sign','verify'):files['ShrincsGolfCandidate/WctCompact/'+n.title()+'.lean']=module(n).encode()
    text=''.join('import '+NS+'.'+n+'\n' for n in ['Submission','Memory','SignDomain','Leaves','Organizer','Routines','Loader','HonestTransfer'])
    text+='''namespace ShrincsGolf.Challenge
open ShrincsGolfCandidate.WctCompact
def submission : ShrincsGolf.Submission := compactSubmission
theorem signature_bytes : submission.sizes.signature = 3598 := ShrincsGolfCandidate.WctCompact.signature_bytes
theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := ShrincsGolfCandidate.WctCompact.layout_offsets
theorem algorithm_bytes : (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 5472 := ShrincsGolfCandidate.WctCompact.algorithm_bytes
theorem compact_admission : submission.Admission := ShrincsGolfCandidate.WctCompact.admission
theorem compact_verificationCycleLimit : 460480 ≤ submission.sizes.signature * VERIFICATION_CYCLES_PER_BYTE :=
  ShrincsGolfCandidate.WctCompact.verificationCycleLimit
theorem unchanged_keygen (sk : SecretKey) :
    submission.run .keygen sk = ShrincsGolfCandidate.Wct5.Machine.Images.submission.run .keygen sk := rfl
end ShrincsGolf.Challenge
'''
    files['Solution.lean']=text.encode();claim={'S':3598,'C':460480,'A':5472,'layout':{'message':48,'secret_key':0,'public_key':32,'signature':80}}
    files['claim.json']=(json.dumps(claim,separators=(',',':'))+'\n').encode()
    out.mkdir(parents=True,exist_ok=True)
    assert all(p.relative_to(out).as_posix() in files for p in out.rglob('*') if p.is_file())
    for k,v in files.items():
        d=out/k;d.parent.mkdir(parents=True,exist_ok=True);d.write_bytes(v)
    return {'official_checker':False,'missing_exports':['certificate'],'claim':claim,'files':len(files),'overlay_sha256':{p:sha(v) for p,v in files.items() if '/WctCompact/' in p or p in ('claim.json','Solution.lean')}}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,default=ROOT/'.cache/wct-submission');p.add_argument('--receipt',type=Path);a=p.parse_args();r=write(a.out)
    if a.receipt:a.receipt.parent.mkdir(parents=True,exist_ok=True);a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({'claim':r['claim'],'files':r['files'],'official_checker':False}))
