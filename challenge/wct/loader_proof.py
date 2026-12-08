"""Build and check the actual verifier input loader on the patched machine and original RV memory."""
import argparse,os,json,re,subprocess,tarfile
from pathlib import Path
from images import ROOT,LOCAL,ARCH,PIN
from source import sha,get,decl
from interaction_proof import N
WN='ShrincsGolfCandidate.Wct5';H=WN+'.Machine.Helpers'
def source(v):
    pre='import '+N+'.Submission\nimport '+N+'.Handoff\nnamespace '+N+'\nopen ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 '+WN+' '+H+'\n'
    pre+='private def SP_INIT : Word := BitVec.ofNat 64 MEMORY_BYTES\nprivate theorem bv_ofNat_toNat_small {n : Nat} (h : n<0x10000000) : (BitVec.ofNat 64 n).toNat=n := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]\n'
    for old in ('initialState_verify_eq','initialState_verify_pc','initialState_verify_sp','initialState_verify_sigBytes','initialState_verify_pk','initialState_verify_msg'):
        d=decl(v,old).replace('private theorem initialState_verify_','theorem load_').replace('initialState_verify_eq','load_eq')
        d=re.sub(r'\bS_BYTES\b','3598',d).replace('LAYOUT_SIG, 3598','LAYOUT_SIG').replace('submission','compactSubmission').replace('verifyImage','verify').replace('pc_writeBytesAsWords]','MachineState.pc_writeBytesAsWords]')
        if old=='initialState_verify_sigBytes':
            pre+='attribute [local irreducible] initialState bytes\n'
            pre+='private theorem byte_sp (s : MachineState) (a : Word) : (s.setReg .x2 SP_INIT).getByte a=s.getByte a := rfl\n'
            b0=d.index('  rw [load_eq]');b1=d.index('  rw [← bv_ofNat_add]',b0)
            d=d[:b0]+'  rw [load_eq,byte_sp]\n'+d[b1:]
        pre+=d
    return pre+r'''
/-- After the prelude the original verifier's PC, x5, sp, public key, message and all signature
bytes are established from the organizer ABI, including arbitrary malformed compact inputs. -/
theorem vr_before_word_one (msg : Message) (pk : PublicKey) (x : Bytes 3598) :
    let s := initialState compactSubmission .verify (msg,pk,x)
    (vr15 s).pc=4100#64 ∧ (vr15 s).getReg .x5=4096#64 ∧ (vr15 s).getReg .x2=BitVec.ofNat 64 MEMORY_BYTES ∧
    (∀ i, i<3599 → (vr15 s).getByte (addr i)=byteAt (expand x) i) := by
  dsimp only
  refine ⟨vr_handoff_pc _,(vr_handoff_regs _ .x5).trans rfl,?_,?_⟩
  · exact (vr_handoff_regs _ .x2).trans (load_sp msg pk x)
  · apply sig_vr_bytes
    exact load_sigBytes msg pk x

theorem vr_low_words (s : MachineState) (a : Word) (ha : a.toNat<80) : (vr15 s).getMem a=s.getMem a := by
  have hneq (k : Word) (hk : 80≤k.toNat) : a≠k := fun h => by rw [h] at ha; omega
  rw [vr_mem,expandMem]
  unfold MachineState.setByte
  rw [MachineState.getMem_setMem_ne (hneq (alignToDword 3659#64) (by decide)),
    MachineState.getMem_setMem_ne (hneq (alignToDword 3663#64) (by decide)),
    MachineState.getMem_setMem_ne (hneq (alignToDword 3678#64) (by decide))]

theorem vr_key_message (msg : Message) (pk : PublicKey) (x : Bytes 3598) :
    let s := vr15 (initialState compactSubmission .verify (msg,pk,x))
    (∀ k, k<2 → s.getMem (BitVec.ofNat 64 (LAYOUT_PK+8*k))=pk.extractLsb' (64*k) 64) ∧
    (∀ k, k<4 → s.getMem (BitVec.ofNat 64 (LAYOUT_MSG+8*k))=msg.extractLsb' (64*k) 64) := by
  dsimp only
  constructor
  · intro k hk
    rw [vr_low_words _ _ (by rw [bv_ofNat_toNat_small (by unfold LAYOUT_PK; omega)]; unfold LAYOUT_PK; omega)]
    exact load_pk msg pk x k hk
  · intro k hk
    rw [vr_low_words _ _ (by rw [bv_ofNat_toNat_small (by unfold LAYOUT_MSG; omega)]; unfold LAYOUT_MSG; omega)]
    exact load_msg msg pk x k hk
end ShrincsGolfCandidate.WctCompact
'''
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');ap.add_argument('--receipt',type=Path);ap.add_argument('--write-source',action='store_true');a=ap.parse_args()
    c=ROOT/'.cache/wct-machine-proof';lean=str(a.lean.resolve());env=dict(os.environ,LEAN_PATH=str(c));assert sha(ARCH.read_bytes())==PIN
    with tarfile.open(ARCH) as t:
        pr,pa,rv=[get(t,'ShrincsGolf/'+x+'.lean').decode() for x in ('Programs','Parameters','Riscv')]
        ps,rr,he,v=[get(t,'Wct5/'+x+'.lean').decode() for x in ('Params','Machine/Rv','Machine/Helpers','Machine/VerifyProof')]
    full=source(v).replace('private theorem bv_ofNat_toNat_small','theorem loader_toNat').replace('bv_ofNat_toNat_small','loader_toNat')
    i=full.index('/-- After the prelude')
    base=full[:i]+'end '+N+'\n'
    src='import '+N+'.LoadBase\nnamespace '+N+'\nopen ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 '+WN+' '+H+'\nattribute [local irreducible] initialState bytes vr15\n'+full[i:]
    if a.write_source:(LOCAL/'LoadBase.lean').write_text(base)
    assert base==(LOCAL/'LoadBase.lean').read_text()
    if a.write_source:(LOCAL/'Loader.lean').write_text(src)
    assert src==(LOCAL/'Loader.lean').read_text()
    parts={};mods={};facts={}
    def dd(x,n):
        b=decl(x,n);parts[n]=sha(b.encode());return b
    pre='import '+N+'.Submission\nimport '+N+'.Handoff\nnamespace ShrincsGolf\n'
    for n in ('SecretKey','Message','PublicKey'):pre+=dd(pa,n)
    pre+='namespace Riscv\nopen RiscvZkvm.Rv64\n'+dd(rv,'initialMachine')+'end Riscv\nopen RiscvZkvm.Rv64\n'
    for n in ('Input','bytes','inputBuffers','initialState'):pre+=dd(pr,n)
    pre+='end ShrincsGolf\nnamespace '+WN+'\n'
    for n in ('LAYOUT_PK','LAYOUT_MSG','LAYOUT_SIG'):pre+=dd(ps,n)
    pre+='end '+WN+'\nnamespace '+H+'\nopen ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64\n'
    for x,n in [(rr,'aligned_add')]+[(he,n) for n in ('bv_ofNat_add','getByte_aligned_eq','extractByte_bytesToWordLE','getMem_writeBytesAsWords_ne','getByte_writeBytesAsWords_eq','getByte_writeBytesAsWords_bytes','getMem_of_getByte','extractWord32_getLsbD','getWord32_of_getByte')]:
        b=dd(x,n)
        if n=='extractByte_bytesToWordLE':
            b=b.replace('interval_cases i <;> simp','have hi8 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega\n     rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp')
        b=b.replace("(b :: bs').length := by simp\n","(b :: bs').length := by simp only [List.length_drop,List.length_cons]; omega\n")
        b=b.replace('  set b :=','  let b :=').replace('  set r :=','  let r :=')
        pre+=b
    pre+='end '+H+'\n'
    for mod,txt,names in [('NativeLoader',pre,[]),(N+'.LoadBase','import NativeLoader\n'+base[base.index('namespace '+N):],re.findall(r'^theorem (\w+)',base,re.M)),(N+'.Loader',src,re.findall(r'^theorem (\w+)',src,re.M))]:
        mods[mod]=sha(txt.encode());f=c/(mod.replace('.','/')+'.lean');f.write_text(txt+'\nset_option format.width 260\n'+''.join('#print axioms '+N+'.'+n+'\n' for n in names))
        v0=subprocess.run([lean,'-j','1','-M','620','-R',str(c),'-o',str(f.with_suffix('.olean')),str(f)],env=env,capture_output=True,text=True,timeout=50)
        if v0.returncode or v0.stderr or 'warning:' in v0.stdout:raise RuntimeError(v0.stdout+v0.stderr)
        for n in names:
            l=next(z for z in v0.stdout.splitlines() if "'"+N+'.'+n+"'" in z);xs=l.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in l else [];assert set(xs)<={'propext','Classical.choice','Quot.sound'};facts[n]=xs
    out={'official_checker':False,'compiler':subprocess.check_output([lean,'--version'],text=True).strip(),'proof_sha256':sha(src.encode()),'base_sha256':sha(base.encode()),'native_modules_sha256':mods,'original_declarations_sha256':parts,'theorems':facts,'scope':'Verbatim official inputBuffers, initialState, bytes, RISC-V word loader, all real layout and image values. Original byte loader lemma with an explicit 8-way case split in place of Mathlib interval_cases. Checks from an arbitrary compact signature, key and message at the actual start to the expanded signature, pk and message words, sp/pc/x5 after the 15-step prelude.'}
    if a.receipt:a.receipt.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'native_input_loader_facts':len(facts),'official_checker':False}))
if __name__=='__main__':main()
