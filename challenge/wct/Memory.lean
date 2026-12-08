import ShrincsGolfCandidate.WctCompact.Bytes
import ShrincsGolfCandidate.WctCompact.Adapters
import ShrincsGolfCandidate.Wct5.Machine.Helpers

namespace ShrincsGolfCandidate.WctCompact
open RiscvZkvm.Rv64 ShrincsGolfCandidate.Wct5.Machine.Helpers

def packMem (s : MachineState) :=
  (s.setByte 3659#64 (packedPad (s.getByte 3659#64) (s.getByte 3663#64))).setByte 3663#64 (keep (s.getByte 3678#64))
def expandMem (s : MachineState) :=
  ((s.setByte 3678#64 (keep (s.getByte 3663#64))).setByte 3663#64 (highCounter (s.getByte 3659#64))).setByte 3659#64 (cleared (s.getByte 3659#64))

theorem sg_mem (s : MachineState) (a : Word) : (sg11 s).getMem a=(packMem s).getMem a := rfl
theorem vr_mem (s : MachineState) (a : Word) : (vr15 s).getMem a=(expandMem s).getMem a := rfl
theorem byte_store (s : MachineState) (a k : Word) (b : U8) :
    (s.setByte a b).getByte k = if k=a then b else s.getByte k := by
  by_cases h : k=a
  · subst k; rw [if_pos rfl,getByte_setByte_eq]
  · rw [if_neg h,getByte_setByte_ne _ _ _ _ h]

theorem sg_all_memory (s : MachineState) (a : Word) : (sg11 s).getByte a =
    if a=3663#64 then keep (s.getByte 3678#64) else
    if a=3659#64 then packedPad (s.getByte 3659#64) (s.getByte 3663#64) else s.getByte a := by
  have eq : (sg11 s).getByte a=(packMem s).getByte a := by
    unfold MachineState.getByte; rw [sg_mem]
  rw [eq,packMem,byte_store,byte_store]

theorem vr_all_memory (s : MachineState) (a : Word) : (vr15 s).getByte a =
    if a=3659#64 then cleared (s.getByte 3659#64) else
    if a=3663#64 then highCounter (s.getByte 3659#64) else
    if a=3678#64 then keep (s.getByte 3663#64) else s.getByte a := by
  have eq : (vr15 s).getByte a=(expandMem s).getByte a := by
    unfold MachineState.getByte; rw [vr_mem]
  rw [eq,expandMem,byte_store,byte_store,byte_store]

def addr (j : Nat) := BitVec.ofNat 64 (80+j)
theorem addr_inj {j k : Nat} (hj : j<3599) (hk : k<3599) : addr j=addr k ↔ j=k := by
  constructor
  · intro h; have he := congrArg BitVec.toNat h
    have ha : 80+j<2^64 := by omega
    have hb : 80+k<2^64 := by omega
    simp only [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at he
    omega
  · intro h; rw [h]

theorem sig_sg_bytes (s : MachineState) (y : BitVec B)
    (hin : ∀ j, j<3599 → s.getByte (addr j)=byteAt y j)
    (j : Nat) (hj : j<3598) : (sg11 s).getByte (addr j) = byteAt (pack y) j := by
  have h := sg_all_memory s (addr j)
  change (sg11 s).getByte (addr j) = (if addr j=addr 3583 then keep (s.getByte (addr 3598)) else if addr j=addr 3579 then packedPad (s.getByte (addr 3579)) (s.getByte (addr 3583)) else s.getByte (addr j)) at h
  have hj' : j<3599 := by omega
  rw [h,pack_byte y j hj]
  simp only [addr_inj (k:=3583) hj' (by decide),addr_inj (k:=3579) hj' (by decide),hin 3598 (by decide),hin 3579 (by decide),hin 3583 (by decide),hin j hj']
  unfold packByte
  by_cases ha : j=3579
  · subst j; simp
  · by_cases hb : j=3583 <;> simp [ha,hb]

theorem sig_vr_bytes (s : MachineState) (x : BitVec N)
    (hin : ∀ j, j<3598 → s.getByte (addr j)=byteAt x j)
    (j : Nat) (hj : j<3599) : (vr15 s).getByte (addr j) = byteAt (expand x) j := by
  have h := vr_all_memory s (addr j)
  change (vr15 s).getByte (addr j) = (if addr j=addr 3579 then cleared (s.getByte (addr 3579)) else if addr j=addr 3583 then highCounter (s.getByte (addr 3579)) else if addr j=addr 3598 then keep (s.getByte (addr 3583)) else s.getByte (addr j)) at h
  rw [h,expand_byte x j hj]
  simp only [addr_inj (k:=3579) hj (by decide),addr_inj (k:=3583) hj (by decide),addr_inj (k:=3598) hj (by decide),hin 3579 (by decide),hin 3583 (by decide),expandByte]
  by_cases hp : j=3579
  · rw [if_pos hp,if_pos hp]
  · rw [if_neg hp,if_neg hp]; by_cases ht : j=3583
    · rw [if_pos ht,if_pos ht]
    · rw [if_neg ht,if_neg ht]; by_cases he : j=3598
      · rw [if_pos he,if_pos he]
      · rw [if_neg he,if_neg he,hin j (by omega)]

end ShrincsGolfCandidate.WctCompact
