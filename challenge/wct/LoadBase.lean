import ShrincsGolfCandidate.WctCompact.Submission
import ShrincsGolfCandidate.WctCompact.Handoff
namespace ShrincsGolfCandidate.WctCompact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Machine.Helpers
private def SP_INIT : Word := BitVec.ofNat 64 MEMORY_BYTES
theorem loader_toNat {n : Nat} (h : n<0x10000000) : (BitVec.ofNat 64 n).toNat=n := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
theorem load_eq (msg : Message) (pk : PublicKey) (sig : Bytes 3598) :
    initialState compactSubmission .verify (msg, pk, sig) =
      (((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).setReg .x2 SP_INIT := by
  unfold initialState compactSubmission inputBuffers
  change ((((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase verify)) verify.data).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (Riscv.dataBase verify)) = _
  have hdb : Riscv.dataBase verify = MEMORY_BYTES := by decide
  have hdata : verify.data = [] := rfl
  have hnil : ∀ (s : MachineState) (a : Word), s.writeBytesAsWords a [] = s := fun s a => by
    unfold MachineState.writeBytesAsWords; rfl
  rw [hdb, hdata, hnil]
  rfl
theorem load_pc (msg : Message) (pk : PublicKey) (sig : Bytes 3598) :
    (initialState compactSubmission .verify (msg, pk, sig)).pc = 0x1000#64 := by
  rw [load_eq]
  simp only [MachineState.setReg, MachineState.pc_writeBytesAsWords]
  rfl
theorem load_sp (msg : Message) (pk : PublicKey) (sig : Bytes 3598) :
    (initialState compactSubmission .verify (msg, pk, sig)).getReg .x2 = SP_INIT := by
  rw [load_eq, MachineState.getReg_setReg_eq (by decide)]
attribute [local irreducible] initialState bytes
private theorem byte_sp (s : MachineState) (a : Word) : (s.setReg .x2 SP_INIT).getByte a=s.getByte a := rfl
theorem load_sigBytes (msg : Message) (pk : PublicKey) (sig : Bytes 3598)
    (i : Nat) (hi : i < 3598) :
    (initialState compactSubmission .verify (msg, pk, sig)).getByte (BitVec.ofNat 64 (LAYOUT_SIG + i)) =
      sig.extractLsb' (8 * i) 8 := by
  rw [load_eq,byte_sp]
  rw [← bv_ofNat_add]
  exact getByte_writeBytesAsWords_bytes _ _ sig (by decide) (by decide) i hi
theorem load_pk (msg : Message) (pk : PublicKey) (sig : Bytes 3598)
    (k : Nat) (hk : k < 2) :
    (initialState compactSubmission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) =
      pk.extractLsb' (64 * k) 64 := by
  rw [load_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [← bv_ofNat_add]
    refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_PK) pk (by decide) (by decide) ?_ k (by omega)
    intro i hi
    exact getByte_writeBytesAsWords_bytes _ _ pk (by decide) (by decide) i hi
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [loader_toNat (by simp [LAYOUT_PK]; omega),
        loader_toNat (by simp [LAYOUT_SIG] at hj ⊢; omega)] at h1
    simp [LAYOUT_PK, LAYOUT_SIG] at h1; omega
theorem load_msg (msg : Message) (pk : PublicKey) (sig : Bytes 3598)
    (k : Nat) (hk : k < 4) :
    (initialState compactSubmission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) =
      msg.extractLsb' (64 * k) 64 := by
  rw [load_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [getMem_writeBytesAsWords_ne]
    · rw [← bv_ofNat_add]
      refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_MSG) msg (by decide) (by decide) ?_ k (by omega)
      intro i hi
      exact getByte_writeBytesAsWords_bytes _ _ msg (by decide) (by decide) i hi
    · intro j hj
      simp only [bytes, List.length_map, List.length_range] at hj
      rw [bv_ofNat_add]
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [loader_toNat (by simp [LAYOUT_MSG]; omega),
          loader_toNat (by simp [LAYOUT_PK]; omega)] at h1
      simp [LAYOUT_MSG, LAYOUT_PK] at h1; omega
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [loader_toNat (by simp [LAYOUT_MSG]; omega),
        loader_toNat (by simp [LAYOUT_SIG] at hj ⊢; omega)] at h1
    simp [LAYOUT_MSG, LAYOUT_SIG] at h1; omega

end ShrincsGolfCandidate.WctCompact
