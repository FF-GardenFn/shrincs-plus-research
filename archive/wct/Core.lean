import ShrincsGolfCandidate.WctCompact.Adapters

namespace ShrincsGolfCandidate.WctCompact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Wct5.Machine.Images

/-- Positive old fetches only: extending a ROM may turn an old absent word into a real word. -/
def Common (old new : Image) (hole : Nat) : Prop :=
  ∀ (idx : Nat) (w : BitVec 32), idx≠hole → old.code[idx]?=some w → new.code[idx]?=some w

theorem from_splice (old new : Image) (hole : Nat) (r : BitVec 32) (tail : List (BitVec 32))
    (structure_eq : new.code=old.code.set hole r ++ tail) : Common old new hole := by
  intro i w hn hw
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hw
  rw [structure_eq,List.getElem?_append_left (by simpa only [List.length_set] using hi),
      List.getElem?_set_ne (Ne.symm hn)]
  exact hw

set_option maxRecDepth 16384 in
theorem sg_common : Common signImage sign 206 := from_splice _ _ _ 0x5d40006f#32 signTail rfl
set_option maxRecDepth 16384 in
theorem vr_common : Common verifyImage verify 0 := from_splice _ _ _ 0x7640006f#32 verifyTail rfl

/-- Any original symbolic-execution block disjoint from the splice keeps its CodeAt witness. -/
theorem common_codeAt {old new : Image} {hole : Nat} (com : Common old new hole)
    {pc : Word} {code : List (BitVec 32)} (h : CodeAt old pc code)
    (away : ∀ j, j<code.length → (pc.toNat-4096)/4+j≠hole) : CodeAt new pc code := by
  obtain ⟨lo,aligned,room,pre⟩ := h
  refine ⟨lo,aligned,room,List.prefix_iff_getElem?.mpr ?_⟩
  intro j hj
  have orig := List.prefix_iff_getElem?.mp pre j hj
  rw [List.getElem?_drop] at orig ⊢
  exact com _ _ (away j hj) orig

theorem vr_codeAt {pc : Word} {code : List (BitVec 32)} (h : CodeAt verifyImage pc code)
    (afterEntry : 4100≤pc.toNat) : CodeAt verify pc code :=
  common_codeAt vr_common h (fun j _ => by omega)

theorem sg_codeAt {pc : Word} {code : List (BitVec 32)} (h : CodeAt signImage pc code)
    (beforeOrAfter : (pc.toNat-4096)/4+code.length≤206 ∨ 206<(pc.toNat-4096)/4) :
    CodeAt sign pc code := common_codeAt sg_common h (fun j hj => by omega)

def ix (s : MachineState) := (s.pc.toNat-4096)/4

theorem fetch_alternative {old new : Image} {hole : Nat} {w : BitVec 32} {atHole i : Instruction}
    (h : Common old new hole) (hw : old.code[hole]?=some w) (hd : decodeInstruction w=some atHole)
    (s : MachineState) (hf : fetch old s=some i) :
    fetch new s=some i ∨ (ix s=hole ∧ i=atHole) := by
  unfold fetch at hf ⊢
  split at hf
  · rename_i ok
    rw [if_pos ok]
    by_cases hx : ix s=hole
    · right
      refine ⟨hx,?_⟩
      change (s.pc.toNat-4096)/4=hole at hx
      rw [hx,hw] at hf
      exact Option.some.inj (hf.symm.trans hd)
    · generalize hr : old.code[(s.pc.toNat-4096)/4]?=v at hf
      cases v with
      | none => cases hf
      | some a =>
        left
        rw [h ((s.pc.toNat-4096)/4) a hx hr]
        exact hf
  · cases hf

theorem sg_fetch {s : MachineState} {i : Instruction} (hf : fetch signImage s=some i) :
    fetch sign s=some i ∨ (ix s=206 ∧ i=.base .ECALL) :=
  fetch_alternative (w:=0x73#32) sg_common rfl rfl s hf

theorem vr_fetch {s : MachineState} {i : Instruction} (hf : fetch verifyImage s=some i) :
    fetch verify s=some i ∨ (ix s=0 ∧ i=.base (.LUI .x5 1#20)) :=
  fetch_alternative (w:=0x000012b7#32) vr_common rfl rfl s hf

/-- Every original ordinary signing block transfers for all states and lengths.
The single changed old word was an ECALL and cannot be taken by ordinaryStep. -/
theorem sg_core_steps {s t : MachineState} {n c : Nat} (h : Steps signImage s n c t) :
    Steps sign s n c t := by
  induction h with
  | refl => exact Steps.refl _
  | step hf ho _ ih =>
    rcases sg_fetch hf with hsame | ⟨_,hecall⟩
    · exact Steps.step hsame ho ih
    · rw [hecall] at ho
      cases ho

/-- Every original verifier HASH or HALT fetch transfers; its only changed old word was LUI. -/
theorem vr_core_ecall {s : MachineState} (h : fetch verifyImage s=some (.base .ECALL)) :
    fetch verify s=some (.base .ECALL) := by
  rcases vr_fetch h with hs | ⟨_,hbad⟩
  · exact hs
  · cases hbad

theorem sg_core_ecall {s : MachineState} (h : fetch signImage s=some (.base .ECALL)) (away : ix s≠206) :
    fetch sign s=some (.base .ECALL) := by
  rcases sg_fetch h with hs | ⟨hbad,_⟩
  · exact hs
  · exact False.elim (away hbad)

end ShrincsGolfCandidate.WctCompact
