import ShrincsGolfCandidate.V3Window.FtsGateAfterHash
import ShrincsGolfCandidate.V3Window.FtsRetry
import Init.Omega

namespace ShrincsGolfCandidate.V3Window
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv
set_option maxRecDepth 8192

theorem gate_chain {im : Image} {s t u : MachineState} {n c k d : Nat}
    (p : Steps im s n c t) (q : Steps im t k d u) : Steps im s (n+k) (c+d) u := by
  induction p with
  | refl => simpa only [Nat.zero_add] using q
  | step f h _ ih =>
    simpa only [Nat.succ_add,Nat.add_succ,Nat.add_assoc,Nat.add_zero] using Steps.step f h (ih q)

theorem fts_header_outside_answer (s : MachineState) (d : BitVec 256) (cfg : FtsConstants s) :
    (writeHash s d).getMem 8192#64=s.getMem 8192#64 := by
  unfold writeHash; rw [cfg.response]; rfl

/-- A non-final rejected digest returns to the literal HASH instruction with one
fewer try. Only the request header changes after the official answer is written. -/
theorem fts_miss_to_hash (s : MachineState) (d : BitVec 256) (pc0 : s.pc=9628#64)
    (cfg : FtsConstants s) (reject : ¬digestGateOK d) (more : fuelAfter s≠0#64)
    (base : s.getReg .x10=8192#64) (increment : s.getReg .x14=256#64) :
    ∃ u, Steps verify (writeHash s d) (digestGateCost d+6) (digestGateCost d+6) u ∧
      u.pc=9628#64 ∧ u.getReg .x13=fuelAfter s ∧
      u.getMem 8192#64=s.getMem 8192#64+256#64 ∧
      ∀ a, a≠8192#64 → u.getMem a=(writeHash s d).getMem a := by
  obtain ⟨t,path,pos,mem,r10,_,r13,r14⟩ := fts_digest_gate s d pc0 cfg
  rw [if_neg reject] at pos
  have fuels : fuelAfter t=fuelAfter s := by unfold fuelAfter; rw [r13]
  have tail := fts_retry t pos (r10.trans base) (by rw [fuels]; exact more)
  have hd := fts_next_header t (r14.trans increment)
  rw [mem,fts_header_outside_answer s d cfg] at hd
  exact ⟨ftsT6 t,gate_chain path tail,rfl,fuels,hd,fun a ne => (fts_frame t a ne).trans (mem a)⟩

/-- The last failed answer is retained. The parent still must check that answer
on its continuation; reaching the restore block is not a proof of final rejection. -/
theorem fts_last_to_restore (s : MachineState) (d : BitVec 256) (pc0 : s.pc=9628#64)
    (cfg : FtsConstants s) (reject : ¬digestGateOK d) (last : s.getReg .x13=1#64) :
    ∃ u, Steps verify (writeHash s d) (digestGateCost d+2) (digestGateCost d+2) u ∧
      u.pc=9720#64 ∧ u.getReg .x13=0#64 ∧ ∀ a, u.getMem a=(writeHash s d).getMem a := by
  obtain ⟨t,path,pos,mem,_,_,r13,_⟩ := fts_digest_gate s d pc0 cfg
  rw [if_neg reject] at pos
  have finalFuel := r13.trans last
  have tail := fts_exhausted t pos finalFuel
  have z : fuelAfter t=0#64 := by unfold fuelAfter; rw [finalFuel]; decide
  exact ⟨_,gate_chain path tail,rfl,z,mem⟩

end ShrincsGolfCandidate.V3Window
