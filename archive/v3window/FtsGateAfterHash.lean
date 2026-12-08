import ShrincsGolfCandidate.V3Window.FtsGate
import Init.Omega

namespace ShrincsGolfCandidate.V3Window
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv
set_option maxRecDepth 8192

def digestGateOK (d : BitVec 256) : Prop :=
  d.toNat%2^32<152000 ∧ d.toNat/2^32%512<384 ∧
  d.toNat/2^128%2^52<7640^4 ∧ d.toNat/2^192%2^51<7640^3*3150

instance (d : BitVec 256) : Decidable (digestGateOK d) := by unfold digestGateOK; infer_instance

def digestGateCost (d : BitVec 256) : Nat :=
  if d.toNat%2^32<152000 then
    if d.toNat/2^32%512<384 then
      if d.toNat/2^128%2^52<7640^4 then
        if d.toNat/2^192%2^51<7640^3*3150 then 16 else 15
      else 11
    else 7
  else 4

theorem fts_hash_ready (s : MachineState) (pc0 : s.pc=9628#64) (call : s.getReg .x5=0#64)
    (src : s.getReg .x10=8192#64) (len : s.getReg .x11=64#64) (cfg : FtsConstants s) :
    fetch verify s=some (.base .ECALL) ∧ s.getReg .x5=0#64 ∧ hashArgumentsValid s=true ∧
      (s.getReg .x11).toNat/64=1 := by
  refine ⟨?_,call,?_,?_⟩
  · unfold fetch; rw [pc0]; rfl
  · unfold hashArgumentsValid; rw [src,len,cfg.response]; decide
  · rw [len]; decide

theorem fts_stored (s : MachineState) (d : BitVec 256) (cfg : FtsConstants s) :
    (writeHash s d).getMem 8736#64=d.extractLsb' 0 64 ∧
    (writeHash s d).getMem 8752#64=d.extractLsb' 128 64 ∧
    (writeHash s d).getMem 8760#64=d.extractLsb' 192 64 := by
  unfold writeHash; rw [cfg.response]; exact ⟨rfl,rfl,rfl⟩

theorem fts_digest_fields (s : MachineState) (d : BitVec 256) (cfg : FtsConstants s) :
    fField0 (writeHash s d)=d.toNat%2^32 ∧ fField1 (writeHash s d)=d.toNat/2^32%512 ∧
    fField2 (writeHash s d)=d.toNat/2^128%2^52 ∧ fField3 (writeHash s d)=d.toNat/2^192%2^51 := by
  obtain ⟨a,b,c⟩ := fts_stored s d cfg
  simp only [fField0,fField1,fField2,fField3,a,b,c]
  change ((d.toNat >>> 0)%2^64)%2^32=_ ∧ (d.toNat >>> 0)%2^64/2^32%512=_ ∧
    ((d.toNat >>> 128)%2^64)%2^52=_ ∧ ((d.toNat >>> 192)%2^64)%2^51=_
  simp only [Nat.shiftRight_eq_div_pow]
  omega

/-- The public predicate on the digest itself, not an assumed branch result. The
starting state here is exactly what the official writeHash returns for that answer. -/
theorem fts_digest_gate (s : MachineState) (d : BitVec 256) (pc0 : s.pc=9628#64) (cfg : FtsConstants s) :
    ∃ t, Steps verify (writeHash s d) (digestGateCost d) (digestGateCost d) t ∧
      t.pc=(if digestGateOK d then 9720#64 else 9696#64) ∧
      (∀ a, t.getMem a=(writeHash s d).getMem a) ∧ t.getReg .x10=s.getReg .x10 ∧
      t.getReg .x12=s.getReg .x12 ∧ t.getReg .x13=s.getReg .x13 ∧ t.getReg .x14=s.getReg .x14 := by
  have pos : (writeHash s d).pc=9632#64 := by change s.pc+4=9632#64; rw [pc0]; decide
  have cfg' : FtsConstants (writeHash s d) := ⟨cfg.response,cfg.threshold,cfg.leaf,cfg.codeA,cfg.codeB⟩
  obtain ⟨a,b,c,e⟩ := fts_digest_fields s d cfg
  obtain ⟨t,path,pc,mem,r10,r12,r13,r14⟩ := fts_gate (writeHash s d) pos cfg'
  refine ⟨t,?_,?_,mem,r10,r12,r13,r14⟩
  · simpa only [ftsGateCost,digestGateCost,a,b,c,e] using path
  · simpa only [ftsFieldsOK,digestGateOK,a,b,c,e] using pc

end ShrincsGolfCandidate.V3Window
