import ShrincsGolfCandidate.WctCompact.Memory

namespace ShrincsGolfCandidate.WctCompact
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Wct5.Machine.Rv
open ShrincsGolfCandidate.Wct5.Machine.Helpers

/-- Little-endian bytes in the signature ABI buffer, stated directly in terms of the machine RAM. -/
def ramBits (s : MachineState) (n : Nat) : Bytes n :=
  build fun i => (s.getByte (addr (i/8))).getLsbD (i%8)

theorem ramBits_byte (s : MachineState) (n j : Nat) (hj : j<n) :
    byteAt (ramBits s n) j = s.getByte (addr j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [byte_bit _ _ _ hi,ramBits,at_build _ (by omega)]
  rw [show (8*j+i)/8=j by omega, show (8*j+i)%8=i by omega]

theorem ramBits_ext {n : Nat} {x y : Bytes n} (h : ∀ j, j<n → byteAt x j=byteAt y j) : x=y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i/8<n := by omega
  have hb : i%8<8 := Nat.mod_lt _ (by decide)
  have e := congrArg (fun b : BitVec 8 => b.getLsbD (i%8)) (h (i/8) hj)
  simpa only [byte_bit _ _ _ hb,show 8*(i/8)+i%8=i by omega] using e

theorem sg_whole_buffer (s : MachineState) :
    ramBits (sg11 s) 3598 = pack (ramBits s 3599) := by
  apply ramBits_ext
  intro j hj
  rw [ramBits_byte _ _ _ hj]
  exact sig_sg_bytes s _ (fun i hi => (ramBits_byte s 3599 i hi).symm) j hj

theorem vr_whole_buffer (s : MachineState) :
    ramBits (vr15 s) 3599 = expand (ramBits s 3598) := by
  apply ramBits_ext
  intro j hj
  rw [ramBits_byte _ _ _ hj]
  exact sig_vr_bytes s _ (fun i hi => (ramBits_byte s 3598 i hi).symm) j hj

/-- One exact step joins the relocated prelude to the original straight-line pad check at word 2. -/
def vr16 (s : MachineState) : MachineState := ((vr15 s).setReg .x5 3659#64).setPC 4104#64

theorem vr_first_addi (s : MachineState) (pc : s.pc=4100#64) (hx : s.getReg .x5=4096#64) :
    Steps verify s 1 1 ((s.setReg .x5 3659#64).setPC 4104#64) := by
  have hf : fetch verify s=some (.base (.ADDI .x5 .x5 3659#12)) :=
    fetch_literal (a:=4100#64) (k:=1) (w:=0xe4b28293#32) pc (by decide) rfl (by decide) rfl
  have hs : ordinaryStep s (.base (.ADDI .x5 .x5 3659#12))=some ((s.setReg .x5 3659#64).setPC 4104#64) := by
    change some ((s.setReg .x5 (s.getReg .x5 + signExtend12 3659#12)).setPC (s.pc+4#64)) = _
    rw [hx,pc]
    rfl
  exact Steps.step hf hs (Steps.refl _)

theorem vr_word_one (s : MachineState) : Steps verify (vr15 s) 1 1 (vr16 s) :=
  vr_first_addi (vr15 s) (vr_handoff_pc s) rfl

theorem vr_from_entry (s : MachineState) (pc : s.pc=4096#64) :
    Steps verify s 15 15 (vr15 s) := by
  have step : vr0 s=s := by
    change s.setPC 4096#64=s
    rw [←pc]; cases s; rfl
  simpa only [step] using vr_path s

theorem sg_from_halt_pc (s : MachineState) (pc : s.pc=4920#64) :
    Steps sign s 11 11 (sg11 s) := by
  have step : sg0 s=s := by
    change s.setPC 4920#64=s
    rw [←pc]; cases s; rfl
  simpa only [step] using sg_path s

theorem vr_sixteen (s : MachineState) : Steps verify (vr0 s) 16 16 (vr16 s) :=
  Steps.trans (vr_path s) (vr_word_one s)

theorem vr_word_two_state (s : MachineState) :
    (vr16 s).pc=4104#64 ∧ (vr16 s).getReg .x5=3659#64 ∧
    ramBits (vr16 s) 3599=expand (ramBits s 3598) := ⟨rfl,rfl,vr_whole_buffer s⟩

/-- The original library proves this exact bit observation for its finite-sum ABI reader.
Keeping the reader explicit lets the native kernel check the transport separately. -/
theorem read_ram_eq (read : (s : MachineState) → (n : Nat) → Bytes n)
    (reads : ∀ s n i, i<8*n → (read s n).getLsbD i =
      (s.getByte (addr (i/8))).getLsbD (i%8)) (s : MachineState) (n : Nat) :
    read s n=ramBits s n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [ramBits,at_build _ hi,reads s n i hi]

/-- Original challenge readBuffer instantiation. -/
theorem official_read_eq (s : MachineState) (n : Nat) : readBuffer s 80 n=ramBits s n :=
  read_ram_eq (fun t k => readBuffer t 80 k)
    (fun t k i hi => readBuffer_getLsbD t 80 k i hi) s n

theorem sg_abi_read (s : MachineState) : readBuffer (sg11 s) 80 3598 = pack (readBuffer s 80 3599) := by
  rw [official_read_eq,official_read_eq,sg_whole_buffer]

theorem vr_abi_read (s : MachineState) : readBuffer (vr16 s) 80 3599 = expand (readBuffer s 80 3598) := by
  rw [official_read_eq,official_read_eq]
  exact (vr_word_two_state s).2.2

end ShrincsGolfCandidate.WctCompact
