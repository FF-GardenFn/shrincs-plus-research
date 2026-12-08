import ShrincsGolfCandidate.WctCompact.LoadBase
namespace ShrincsGolfCandidate.WctCompact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Machine.Helpers
attribute [local irreducible] initialState bytes vr15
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
    rw [vr_low_words _ _ (by rw [loader_toNat (by unfold LAYOUT_PK; omega)]; unfold LAYOUT_PK; omega)]
    exact load_pk msg pk x k hk
  · intro k hk
    rw [vr_low_words _ _ (by rw [loader_toNat (by unfold LAYOUT_MSG; omega)]; unfold LAYOUT_MSG; omega)]
    exact load_msg msg pk x k hk
end ShrincsGolfCandidate.WctCompact
