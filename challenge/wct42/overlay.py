"""Generate the current candidate's review source; no positive certificate is fabricated."""
import argparse,json,struct,tarfile
from pathlib import Path
from images import HERE,ROOT,AR,PIN,sha,originals
from tail_chains import generate as tails
from root_proof import parent_roots
from table_source import source as shared_table,bridge
from prob_source import moments
from micro_proof import row_source
from resources import build as aud
N='ShrincsGolfCandidate.CounterRank';O='ShrincsGolfCandidate.Wct5.Machine.Images';W='ShrincsGolfCandidate.WctCompact'
def lit(ws):return '[\n  '+',\n  '.join(', '.join('0x%08x#32'%v for v in ws[i:i+8])for i in range(0,len(ws),8))+'\n]'
def image_module():
    s='import '+O+'\nnamespace '+N+'\nopen ShrincsGolf ShrincsGolf.Riscv '+O+'\nset_option maxRecDepth 16384\nset_option maxHeartbeats 5000000\n'
    s+='''def pricedWord (w : BitVec 32) : Bool := match decodeInstruction w with
  | none => false
  | some i => instructionCycles i == (if (w.toNat%128==51 || w.toNat%128==59) && w.toNat/2^25==1 then 4 else 1)
'''
    for n,old in originals().items():
        b=(HERE/'images'/(n+'.code')).read_bytes();ws=struct.unpack('<%dI'%(len(b)//4),b)
        if n=='keygen':s+='def keygen : Image := keygenImage\n'
        else:
            j=208 if n=='sign' else 0;s+=f'def {n}Tail : List (BitVec 32) := '+lit(ws[len(old):])+f'\ndef {n} : Image where\n  code := ({n}Code.take {j}) ++ [0x{ws[j]:08x}#32] ++ ({n}Code.drop {j+1}) ++ {n}Tail\n  data := []\n'
        s+=f'theorem {n}_raw : {n}.code = '+lit(ws)+' := rfl\n'
        s+=f'theorem {n}_bytes : {n}.byteSize={len(b)} := by decide\ntheorem {n}_prices : {n}.code.all pricedWord=true := by decide\n'
    return s+'end '+N+'\n'
def write(out):
    assert sha(AR.read_bytes())==PIN;files={}
    with tarfile.open(AR) as t:
        for m in t:
            if m.isfile() and '/submission/ShrincsGolfCandidate/' in m.name:
                k=m.name.split('/submission/',1)[1];assert '..' not in Path(k).parts;files[k]=t.extractfile(m).read()
    parent_path='ShrincsGolfCandidate/Wct5/Budgets.lean'
    original_budget_hash=sha(files[parent_path]);files[parent_path]+=bridge().encode()
    # Code-independent generic gameCore and logging library, source-checked on the new definitions.
    for n in ('Wire','Logs','Interaction','GameCore'):
        files[W.replace('.','/')+'/'+n+'.lean']=(ROOT/'wct'/(n+'.lean')).read_bytes()
    for n in ('Rank','Tail','Game','Authority','PublicGame','Secure','Fields','Search','SignGood','CanonicalCore','Canonical','Charges','FamilyMass','Success','Micro','Submission'):
        files[N.replace('.','/')+'/'+n+'.lean']=(HERE/(n+'.lean')).read_bytes()
    for n,s in [('TailNumbers',tails()),('Images',image_module()),('ParentRoots',parent_roots()),('BudgetTransfer',moments()),('SharedTable',shared_table()),('RawRows',row_source()[0])]:files[N.replace('.','/')+'/'+n+'.lean']=s.encode()
    s='''import ShrincsGolfCandidate.CounterRank.Submission
import ShrincsGolfCandidate.CounterRank.Secure
import ShrincsGolfCandidate.CounterRank.TailNumbers
import ShrincsGolfCandidate.CounterRank.SharedTable
import ShrincsGolfCandidate.CounterRank.BudgetTransfer
import ShrincsGolfCandidate.CounterRank.RawRows
namespace ShrincsGolf.Challenge
open ShrincsGolfCandidate.CounterRank
def submission : ShrincsGolf.Submission := submission42
theorem signature_bytes : submission.sizes.signature=3452 := ShrincsGolfCandidate.CounterRank.signature_bytes
theorem layout_offsets : submission.layout={message:=48,secretKey:=0,publicKey:=32,signature:=80} := ShrincsGolfCandidate.CounterRank.layout_offsets
theorem algorithm_bytes : (submission.image .keygen).byteSize+(submission.image .sign).byteSize+
    (submission.image .verify).byteSize=6832 := program_bytes
theorem admission : submission.Admission := admission42
theorem cycleLimit : 510323 ≤ submission.sizes.signature*VERIFICATION_CYCLES_PER_BYTE := cycle_limit42
end ShrincsGolf.Challenge
'''
    claim={**aud()['claim'],'layout':{'message':48,'secret_key':0,'public_key':32,'signature':80}}
    files['Solution.lean']=s.encode();files['claim.json']=(json.dumps(claim,separators=(',',':'))+'\n').encode()
    out.mkdir(parents=True,exist_ok=True)
    assert all(p.relative_to(out).as_posix()in files for p in out.rglob('*')if p.is_file())
    for k,v in files.items():
        path=out/k;path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(v)
    return {'official_checker':False,'certificate_export':False,'source_files':len(files),'upstream_budget_identical_prefix_sha256':original_budget_hash,'appended_transparent_aliases':8,'full_probability_modules_elaborated':False,'claim':claim,'candidate_sha256':{k:sha(v)for k,v in files.items()if '/CounterRank/'in k or k in ['Solution.lean','claim.json']}}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,default=ROOT/'.cache/rank42-submission');p.add_argument('--receipt',type=Path);a=p.parse_args();r=write(a.out)
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({'claim':r['claim'],'files':r['source_files'],'certificate_export':False}))
