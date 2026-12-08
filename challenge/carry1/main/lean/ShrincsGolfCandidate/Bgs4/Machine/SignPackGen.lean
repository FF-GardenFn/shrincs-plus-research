import ShrincsGolfCandidate.Bgs4.Machine.SignFinal

/-!
# `S = 2,874 B` signer: `pack_sig` halts on ANY wire nodes (`SignPackGen.lean`, SIGN-CAP, Carry1)

Derived from the accepted 2,881 B leader's `SignPackGen.lean` (the organizer's repository, Apache License 2.0).
`SigPack.packSig_spec` needs `Encodable p` because its Horner invariants track the exact `SMALL` value. The
lockstep simulation is pathwise, so the final phase must also be shown to halt (in the same number of steps) when
the `NARR` nodes are arbitrary 129-bit values. This file re-runs the `pack_sig` phases with control-flow-only
invariants: the limb vector stays `LimbsOK` because every Horner digit is `< 2^32` (node hi parts `NARR[i] >> 121/122`
are `< 2^8`, `node_split`'s `sq` of any two dwords is `< 2^32`, counters `< htMaxCtr ≤ 2^23`), and the raw-stream
walk, `gcpk2` and the final copy are value-independent. `final_halts` gives the halting `ecall` after exactly
`finalSteps x` steps (`x` = whatever node is in `NARR[179]`); with `Steps.det`, `final_spec` supplies the buffer
whenever `EncodableFull` holds.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignPackGen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Carry1
open ShrincsGolfCandidate.Bgs4.Machine.SigMem
open ShrincsGolfCandidate.Bgs4.Machine.SigCodec
open ShrincsGolfCandidate.Bgs4.Machine.SigPack
open ShrincsGolfCandidate.Bgs4.Machine.SignFinal
open ShrincsGolfCandidate.Bgs4.Security.WaveD

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 10000

/-! ### 0. Determinism of `Steps` -/

theorem Steps.det {image : Image} {s t t' : MachineState} {k c c' : Nat}
    (h : Steps image s k c t) (h' : Steps image s k c' t') : t = t' := by
  induction h generalizing c' t' with
  | refl s => cases h'; rfl
  | step hf hs tail ih =>
    cases h' with
    | step hf' hs' tail' =>
      rw [hf] at hf'; cases hf'
      rw [hs] at hs'; cases hs'
      exact ih tail'

/-! ### 1. Digit bounds without `Encodable` -/

/-- Counters in range (the only value fact the control flow needs). -/
def CtrsOK (p : ParsedSig) : Prop := ∀ l : Fin D_LAYERS, p.ctrsHt l < htMaxCtr l.val

theorem node_div_lt (x : Node) (k : Nat) (hk : 97 ≤ k) : x.toNat / 2 ^ k < 2 ^ 32 := by
  apply Nat.div_lt_of_lt_mul
  calc x.toNat < 2 ^ 129 := x.isLt
    _ ≤ 2 ^ k * 2 ^ 32 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The counter digits (`SMALL` digits `0..3`) are `< 2^32`. -/
theorem ctrDigits_lt32 (p : ParsedSig) (hc : CtrsOK p) {d : Nat} (hd : d < 4) :
    (smallDigits p).getD d 0 < 2 ^ 32 := by
  rw [smallDigits_getD_lo p hd]
  have := hc ⟨d, by unfold D_LAYERS; omega⟩; have := htMaxCtr_le d; dsimp only at *; omega

/-- One Horner step with any digit `c < 2^32` keeps the limb vector well-formed. -/
theorem horner_step_r {D : Nat} (hD : D ≤ 2 ^ 32) {ls : List Nat} (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) {c : Nat} (hc : c < 2 ^ 32) :
    (FracCodec.mulAddLimbs32 D ls c).1.length = N_LIMBS ∧ FracCodec.LimbsOK (FracCodec.mulAddLimbs32 D ls c).1 := by
  obtain ⟨hok', _⟩ := FracCodec.mulAddLimbs32_ok hD hok hc
  exact ⟨by rw [FracCodec.length_mulAddLimbs32, hlen], hok'⟩

theorem horner_step_c {d : Nat} (hd : d < 183) {ls : List Nat} (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) {c : Nat} (hc : c < 2 ^ 32) :
    (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls c).1.length = N_LIMBS ∧
    FracCodec.LimbsOK (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls c).1 :=
  horner_step_r (le_trans (smallRadices_getD_le hd) (by norm_num)) hlen hok hc

/-! ### 2. Phase 1 (Horner over the node hi digits), control only

The digit fed to `muladd_limbs` is the machine's `NARR[i] >> (64 + wireNb i)` of whatever node is in `NARR` for
`i ≤ 178`, and `node_split`'s `sq` of `NARR[179]`'s two low dwords for `i = 179`; no `SMALL`-digit identification. -/

def HorInvW (s0 : MachineState) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls) ∧
  WbufZero u ∧ PsFrame s0 u

theorem ps_hor_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig)
    (hnarr : NarrSigAt s0 p) (i : Nat) (hi : i ≤ 178) (u : MachineState) (hpc : u.pc = pcP 10)
    (hinv : HorInvW s0 i u) :
    ∃ v, Steps signImage u (hcost i) (hcostc i) v ∧ v.pc = (if 1 ≤ i then pcP 10 else pcP 30) ∧
      v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla⟩, hwz, hfr⟩ := hinv
  have hst0 := symRun_reloc psS10 psI10 (CodeAt.sub codeAt_ps 10 2 (by decide)) u hpc trivial
  set u0 := psS10.res.st.toState u (psS10.res.pc.eval u + (pcP 10 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved psP10 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM10 u _
  have hfr0 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hu0pc : u0.pc = (if i = 13 then pcP 28 else pcP 12) := by
    simp only [hu0, SymState.toState_pc, psS10.res, E.eval, CmpOp.eval, h9]
    by_cases h : i = 13
    · subst h; decide
    · have hne : BitVec.ofNat 64 i ≠ 13#64 := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 i := by rw [hr0 .x9 (by decide), h9]
  have htail : ∀ w : MachineState, w.pc = pcP 28 → w.getReg .x9 = BitVec.ofNat 64 i → PsFrame s0 w →
      ∃ v, Steps signImage w 2 2 v ∧ v.pc = (if 1 ≤ i then pcP 10 else pcP 30) ∧
        v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧ (∀ a, v.getMem a = w.getMem a) ∧
        PsFrame s0 v := by
    intro w hwpc hw9 hwfr
    have hst := symRun_reloc psS28 psI28 (CodeAt.sub codeAt_ps 28 2 (by decide)) w hwpc trivial
    set v := psS28.res.st.toState w (psS28.res.pc.eval w + (pcP 28 - 0x1000#64)) with hv
    have hr : RegsPreserved [.x9] w v := SymState.regsPreserved psP28 w _
    have hm : ∀ a, v.getMem a = w.getMem a := SymState.memEq_of_nil psM28 w _
    refine ⟨v, hst, ?_, ?_, hm, hwfr.step hsp (c := [.x9]) (by decide) (by decide) hr (fun a _ => hm a)⟩
    · simp only [hv, SymState.toState_pc, psS28.res, E.eval, CmpOp.eval, BinOp.eval, hw9]
      by_cases h1 : 1 ≤ i
      · rw [if_pos h1, show i = (i - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega),
          show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
        simp only [show ¬ (i - 1 < 0) by omega, decide_false, Bool.not_false, ↓reduceIte]; decide
      · rw [if_neg h1, show i = 0 by omega]; decide
    · simp only [hv, SymState.toState_getReg, psS28.res, RegFile.get, E.eval, BinOp.eval, hw9]
  by_cases hR : i = 13
  · rw [if_pos hR] at hu0pc
    obtain ⟨v, hs1, hpc1, hx9, hm1, hfr1⟩ := htail u0 hu0pc hu0x9 hfr0
    refine ⟨v, Steps.of_eq (hst0.trans hs1) (by rw [hR]; try rfl) (by rw [hR]; try rfl), hpc1, hx9,
      ⟨ls, hlen, hok, LimbsAt.of_getMem' (LimbsAt.of_getMem' hla hm0) hm1⟩,
      fun k hk => by rw [hm1, hm0]; exact hwz k hk, hfr1⟩
  · rw [if_neg hR] at hu0pc
    have hi' : i < 179 := by omega
    have hst1 := symRun_reloc psS12 psI12 (CodeAt.sub codeAt_ps 12 1 (by decide)) u0 hu0pc trivial
    set u1 := psS12.res.st.toState u0 (psS12.res.pc.eval u0 + (pcP 12 - 0x1000#64)) with hu1
    have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved psP12 u0 _
    have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM12 u0 _
    have hu1pc : u1.pc = pcP 13 := by simp only [hu1, SymState.toState_pc, psS12.res, E.eval]; decide
    have hfr1 := hfr0.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    obtain ⟨u2, hs2, hpc2, h14, h15, h16, hr2, hm2, hfr2⟩ := ps_call_rsn s0 hsp 13 0xf40ff0ef#32 0x1ff740#21 rfl rfl
      (by decide) (by norm_num) u1 hu1pc hfr1 i (by unfold N_NARR; omega)
      (by simp only [hu1, SymState.toState_getReg, psS12.res, RegFile.get, E.eval, hu0x9]) (narrNodeOf p i)
      (hfr1.narr hsp (by unfold N_NARR; omega) (hnarr i (by unfold N_NARR; omega)))
    have hst3 := symRun_reloc psS14 psI14 (CodeAt.sub codeAt_ps 14 13 (by decide)) u2 hpc2 trivial
    set u3 := psS14.res.st.toState u2 (psS14.res.pc.eval u2 + (pcP 14 - 0x1000#64)) with hu3
    have hr3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] u2 u3 := SymState.regsPreserved psP14 u2 _
    have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil psM14 u2 _
    have hu3pc : u3.pc = pcP 27 := by simp only [hu3, SymState.toState_pc, psS14.res, E.eval]; decide
    have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hu0x9]
    have hnb := wireNb_cases i
    have hsh1 : (BitVec.ofNat 64 (wireNb i)).toNat % 64 = wireNb i := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsub : (64#64 : Word) - BitVec.ofNat 64 (wireNb i) = BitVec.ofNat 64 (64 - wireNb i) := by
      rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl]; exact bv_ofNat_sub (by omega) (by norm_num)
    have hsh2 : (BitVec.ofNat 64 (64 - wireNb i)).toNat % 64 = 64 - wireNb i := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hdig : u3.getReg .x11 = BitVec.ofNat 64 ((narrNodeOf p i).toNat / 2 ^ (64 + wireNb i)) := by
      simp only [hu3, SymState.toState_getReg, psS14.res, RegFile.get, E.eval, hu2x9]
      rw [kindNb_eval i (by omega), h15, h16]
      simp only [BinOp.eval, hsh1, hsub, hsh2]
      rw [hiDigit_regs _ _ hnb]
    have hrad : u3.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD (4 + hcount i) 0) := by
      rw [smallRadix_node hi' hR]
      simp only [hu3, SymState.toState_getReg, psS14.res, RegFile.get, E.eval, hu2x9]
      rw [sltu13_eval i (by omega)]
      by_cases h13 : i < 13
      · simp only [h13, ↓reduceIte]; decide
      · simp only [h13, ↓reduceIte]; decide
    have hfr3 := hfr2.step hsp (c := [.x5, .x6, .x7, .x10, .x11, .x28]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
    have hhc := hcount_lt (show i < 180 by omega) hR
    have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := by rw [hr3 .x9 (by decide), hu2x9]
    obtain ⟨u4, hs4, hpc4, hla4, hr4, hm4, hfr4⟩ := ps_call_hdig s0 hsp u3 hu3pc hfr3 (i := i) (by omega) (by omega)
      hu3x9 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num)) (node_div_lt _ _ (by omega)) ls hlen hok
      (fun j hj => by rw [getWord32_congr hm3, getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]
                      exact hla j hj) hrad hdig
    have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 i := by rw [hr4 .x9 (by decide), hu3x9]
    obtain ⟨v, hs5, hpc5, hx9, hm5, hfr5⟩ := htail u4 hpc4 hu4x9 hfr4
    obtain ⟨hlen', hok'⟩ := horner_step_c (d := 4 + hcount i) (by omega) hlen hok
      (node_div_lt (narrNodeOf p i) (64 + wireNb i) (by omega))
    refine ⟨v, Steps.of_eq ((((((hst0.trans hst1).trans hs2).trans hst3).trans hs4).trans hs5))
      (by rw [show hcost i = 337 by simp [hcost, hR]]; try rfl)
      (by rw [show hcostc i = 454 by simp [hcostc, hR]]; try rfl), hpc5, hx9,
      ⟨_, hlen', hok', LimbsAt.of_getMem' hla4 hm5⟩, ?_, hfr5⟩
    intro k hk
    rw [hm5, hm4 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm3, hm2, hm1, hm0]; exact hwz k hk

set_option maxHeartbeats 1000000 in
/-- Horner iteration `179` (control only): `hdig` on whatever node is in `NARR[179]`. -/
theorem ps_hor_179_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (x : Node) (hxn : NarrAt s0 179 x)
    (u : MachineState) (hpc : u.pc = pcP 10) (hinv : HorInvW s0 179 u) :
    ∃ v, Steps signImage u (345 + nsCost (nodeLo0 x).toNat (nodeLo1 x).toNat)
        (480 + nsCost (nodeLo0 x).toNat (nodeLo1 x).toNat) v ∧ v.pc = pcP 10 ∧ HorInvW s0 178 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla⟩, hwz, hfr⟩ := hinv
  have hst0 := symRun_reloc psS10 psI10 (CodeAt.sub codeAt_ps 10 2 (by decide)) u hpc trivial
  set u0 := psS10.res.st.toState u (psS10.res.pc.eval u + (pcP 10 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved psP10 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM10 u _
  have hfr0 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hu0pc : u0.pc = pcP 12 := by
    simp only [hu0, SymState.toState_pc, psS10.res, E.eval, CmpOp.eval, h9]; decide
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 179 := by rw [hr0 .x9 (by decide), h9]
  have hst1 := symRun_reloc psS12 psI12 (CodeAt.sub codeAt_ps 12 1 (by decide)) u0 hu0pc trivial
  set u1 := psS12.res.st.toState u0 (psS12.res.pc.eval u0 + (pcP 12 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved psP12 u0 _
  have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM12 u0 _
  have hu1pc : u1.pc = pcP 13 := by simp only [hu1, SymState.toState_pc, psS12.res, E.eval]; decide
  have hfr1 := hfr0.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  obtain ⟨u2, hs2, hpc2, h14, h15, h16, hr2, hm2, hfr2⟩ := ps_call_rsn s0 hsp 13 0xf40ff0ef#32 0x1ff740#21 rfl rfl
    (by decide) (by norm_num) u1 hu1pc hfr1 179 (by unfold N_NARR; omega)
    (by simp only [hu1, SymState.toState_getReg, psS12.res, RegFile.get, E.eval, hu0x9]) x
    (hfr1.narr hsp (by unfold N_NARR; omega) hxn)
  have hst3 := symRun_reloc psS14 psI14 (CodeAt.sub codeAt_ps 14 13 (by decide)) u2 hpc2 trivial
  set u3 := psS14.res.st.toState u2 (psS14.res.pc.eval u2 + (pcP 14 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] u2 u3 := SymState.regsPreserved psP14 u2 _
  have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil psM14 u2 _
  have hu3pc : u3.pc = pcP 27 := by simp only [hu3, SymState.toState_pc, psS14.res, E.eval]; decide
  have hfr3 := hfr2.step hsp (c := [.x5, .x6, .x7, .x10, .x11, .x28]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 179 := by
    rw [hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hu0x9]
  have hu3x14 : u3.getReg .x14 = BitVec.ofNat 64 (nodeLo0 x).toNat := by
    rw [hr3 .x14 (by decide), h14, bv_ofNat_self]
  have hu3x15 : u3.getReg .x15 = BitVec.ofNat 64 (nodeLo1 x).toNat := by
    rw [hr3 .x15 (by decide), h15, bv_ofNat_self]
  obtain ⟨u4, hs4, hpc4, hla4, hr4, hm4, hfr4⟩ := ps_hdig_179 s0 hsp u3 hu3pc hfr3 hu3x9 (nodeLo0 x).toNat
    (nodeLo1 x).toNat (BitVec.isLt _) (BitVec.isLt _) hu3x14 hu3x15 ls hlen hok
    (fun j hj => by rw [getWord32_congr hm3, getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]
                    exact hla j hj)
  have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 179 := by rw [hr4 .x9 (by decide), hu3x9]
  have hst5 := symRun_reloc psS28 psI28 (CodeAt.sub codeAt_ps 28 2 (by decide)) u4 hpc4 trivial
  set v := psS28.res.st.toState u4 (psS28.res.pc.eval u4 + (pcP 28 - 0x1000#64)) with hv
  have hr5 : RegsPreserved [.x9] u4 v := SymState.regsPreserved psP28 u4 _
  have hm5 : ∀ a, v.getMem a = u4.getMem a := SymState.memEq_of_nil psM28 u4 _
  have hvpc : v.pc = pcP 10 := by
    simp only [hv, SymState.toState_pc, psS28.res, E.eval, CmpOp.eval, BinOp.eval, hu4x9]; decide
  have hvx9 : v.getReg .x9 = BitVec.ofNat 64 178 := by
    simp only [hv, SymState.toState_getReg, psS28.res, RegFile.get, E.eval, BinOp.eval, hu4x9] <;> try rfl
  obtain ⟨hlen', hok'⟩ := horner_step_r (D := 69) (by norm_num) hlen hok
    (nsOut_four_lt32 (nodeLo0 x).toNat (nodeLo1 x).toNat (BitVec.isLt _) (BitVec.isLt _))
  have hst0' : Steps signImage u 2 2 u0 := Steps.of_eq hst0 rfl rfl
  have hst1' : Steps signImage u0 1 1 u1 := Steps.of_eq hst1 rfl rfl
  have hst3' : Steps signImage u2 13 16 u3 := Steps.of_eq hst3 rfl rfl
  have hst5' : Steps signImage u4 2 2 v := Steps.of_eq hst5 rfl rfl
  refine ⟨v, Steps.of_eq (((((hst0'.trans hst1').trans hs2).trans hst3').trans hs4).trans hst5') (by omega)
    (by omega), hvpc, hvx9, ⟨_, hlen', hok', LimbsAt.of_getMem' hla4 hm5⟩, fun k hk => ?_,
    hfr4.step hsp (c := [.x9]) (by decide) (by decide) hr5 (fun a _ => hm5 a)⟩
  have hk' : (wbufW k).toNat = 0x5000 + 8 * k := wbufW_toNat (by omega)
  rw [hm5, hm4 _ (Or.inr (by rw [hk']; omega)) (Or.inr (by rw [hk']; omega))
    (by rw [hk']; have := hsp.2.1; omega), hm3, hm2, hm1, hm0]
  exact hwz k hk

theorem ps_hor_loop_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig)
    (hnarr : NarrSigAt s0 p) :
    ∀ i, i ≤ 178 → ∀ u : MachineState, u.pc = pcP 10 → HorInvW s0 i u →
      ∃ v, Steps signImage u (hsum i) (hsumc i) v ∧ v.pc = pcP 30 ∧
        (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
        WbufZero v ∧ PsFrame s0 v := by
  intro i
  induction i with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc1, _, hls, hwz, hfr⟩ := ps_hor_iter_w s0 hsp p hnarr 0 (by norm_num) u hpc hinv
    rw [if_neg (by norm_num)] at hpc1
    exact ⟨v, hs, hpc1, hls, hwz, hfr⟩
  | succ i ih =>
    intro hi u hpc hinv
    obtain ⟨w, hs, hpc1, hx9, hls, hwz, hfr⟩ := ps_hor_iter_w s0 hsp p hnarr (i + 1) hi u hpc hinv
    rw [if_pos (by omega)] at hpc1
    obtain ⟨v, hs2, hpc2, hres⟩ := ih (by omega) w hpc1 ⟨by rw [hx9, bv_ofNat_add_neg1 (by omega)], hls, hwz, hfr⟩
    exact ⟨v, hs.trans hs2, hpc2, hres⟩

theorem ps_q1_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig)
    (hnarr : NarrSigAt s0 p) (u : MachineState) (hpc : u.pc = pcP 9)
    (hz : ∀ j < 624, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u (60336 + psN (narrNodeOf p 179)) (81297 + psN (narrNodeOf p 179)) v ∧
      v.pc = pcP 30 ∧ (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS9 psI9 (CodeAt.sub codeAt_ps 9 1 (by decide)) u hpc trivial
  set u0 := psS9.res.st.toState u (psS9.res.pc.eval u + (pcP 9 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP9 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM9 u _
  have hu0pc : u0.pc = pcP 10 := by simp only [hu0, SymState.toState_pc, psS9.res, E.eval]; decide
  have hinv : HorInvW s0 179 u0 := by
    refine ⟨?_, ⟨List.replicate 38 0, by simp [N_LIMBS], fun l hl => ?_,
      LimbsAt.of_getMem' (limbsAt_zero hz) hm0⟩, fun k hk => ?_,
      hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS9.res, RegFile.get, E.eval] <;> try rfl
    · rw [List.eq_of_mem_replicate hl]; norm_num
    · rw [hm0, show wbufW k = BitVec.ofNat 64 (0x4800 + 8 * (256 + k)) by unfold wbufW; congr 1; omega]
      exact hz (256 + k) (by omega)
  obtain ⟨u1, hs1, hpc1, hinv1⟩ := ps_hor_179_w s0 hsp (narrNodeOf p 179) (hnarr 179 (by unfold N_NARR; omega))
    u0 hu0pc hinv
  obtain ⟨v, hs2, hpc2, hres⟩ := ps_hor_loop_w s0 hsp p hnarr 178 le_rfl u1 hpc1 hinv1
  rw [hsum_178.1, hsum_178.2] at hs2
  exact ⟨v, Steps.of_eq ((Steps.of_eq hst0 rfl rfl : Steps signImage u 1 1 u0).trans (hs1.trans hs2))
    (by unfold psN; omega) (by unfold psN; omega), hpc2, hres⟩

/-! ### 3. Phase 2 (Horner over the counters), control only -/

def CtrInvW (s0 : MachineState) (l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls) ∧
  WbufZero u ∧ PsFrame s0 u

theorem ps_ctr_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : CtrRadixAt s0)
    (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcP 31) (hinv : CtrInvW s0 l u) :
    ∃ v, Steps signImage u 322 436 v ∧ v.pc = (if 1 ≤ l then pcP 31 else pcP 40) ∧
      v.getReg .x9 = BitVec.ofNat 64 l + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla⟩, hwz, hfr⟩ := hinv
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  obtain ⟨ua, hsa, hpca, ha0a, hra, hma, hfra⟩ := ps_call_ctr s0 hsp ht u hpc hfr hl h9
  have hua9 : ua.getReg .x9 = BitVec.ofNat 64 l := by rw [hra .x9 (by decide), h9]
  have hobl : psS32.res.obligs ua := by
    simp only [Result.obligs, psS32.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hua9, h3]
    rw [ctr_addr]
    exact accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega) (by rw [ctrW_toNat hl]; omega)
  have hst0 := symRun_reloc psS32 psI32 (CodeAt.sub codeAt_ps 32 5 (by decide)) ua hpca hobl
  set u0 := psS32.res.st.toState ua (psS32.res.pc.eval ua + (pcP 32 - 0x1000#64)) with hu0
  have hr0' : RegsPreserved [.x5, .x6, .x11] ua u0 := SymState.regsPreserved psP32 ua _
  have hm0' : ∀ a, u0.getMem a = ua.getMem a := SymState.memEq_of_nil psM32 ua _
  have hr0 : RegsPreserved [.x1, .x5, .x6, .x10, .x11] u u0 := hra.trans hr0' (by decide) (by decide)
  have hm0 : ∀ a, u0.getMem a = u.getMem a := fun a => (hm0' a).trans (hma a)
  have hu0pc : u0.pc = pcP 37 := by simp only [hu0, SymState.toState_pc, psS32.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD l 0) := by
    rw [hr0' .x10 (by decide), ha0a, smallRadices_getD_lo hl, htWireRadix_eq]
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS32.res, RegFile.get, E.eval, BinOp.eval, hua9, h3]
    rw [ctr_addr, hma, hfr.keep hsp (Or.inl (by rw [ctrW_toNat hl]; omega)), hctrs ⟨l, by unfold D_LAYERS; omega⟩,
      smallDigits_getD_lo p hl]
  have hfr0 := hfra.step hsp (c := [.x5, .x6, .x11]) (by decide) (by decide) hr0' (fun a _ => hm0' a)
  obtain ⟨u1, hs1, hpc1, hla1, hr1, hm1, hfr1⟩ := ps_call_muladd s0 hsp 37 0xeedff0ef#32 0x1ffeec#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
    (ctrDigits_lt32 p hc hl) ls hlen hok
    (fun j hj => by rw [getWord32_congr hm0]; exact hla j hj) hu0a0 hu0a1
  have hst2 := symRun_reloc psS38 psI38 (CodeAt.sub codeAt_ps 38 2 (by decide)) u1 hpc1 trivial
  set v := psS38.res.st.toState u1 (psS38.res.pc.eval u1 + (pcP 38 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9] u1 v := SymState.regsPreserved psP38 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM38 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  obtain ⟨hlen', hok'⟩ := horner_step_c (d := l) (by omega) hlen hok (ctrDigits_lt32 p hc hl)
  refine ⟨v, Steps.of_eq (((hsa.trans hst0).trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ⟨_, hlen', hok', LimbsAt.of_getMem' hla1 hm2⟩, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, psS38.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
    by_cases h1 : 1 ≤ l
    · rw [if_pos h1, show l = (l - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega),
        show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
      simp only [show ¬ (l - 1 < 0) by omega, decide_false, Bool.not_false, ↓reduceIte]; decide
    · rw [if_neg h1, show l = 0 by omega]; decide
  · simp only [hv, SymState.toState_getReg, psS38.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
  · intro k hk
    rw [hm2, hm1 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm0]; exact hwz k hk
  · exact hfr1.step hsp (c := [.x9]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem ps_ctr_loop_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : CtrRadixAt s0) :
    ∀ l, l < 4 → ∀ u : MachineState, u.pc = pcP 31 → CtrInvW s0 l u →
      ∃ v, Steps signImage u (322 * (l + 1)) (436 * (l + 1)) v ∧ v.pc = pcP 40 ∧
        (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧ WbufZero v ∧
        PsFrame s0 v := by
  intro l
  induction l with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc1, _, hls, hwz, hfr⟩ := ps_ctr_iter_w s0 hsp p hc hctrs ht 0 (by norm_num) u hpc hinv
    rw [if_neg (by norm_num)] at hpc1
    exact ⟨v, by simpa using hs, hpc1, hls, hwz, hfr⟩
  | succ l ih =>
    intro hl u hpc hinv
    obtain ⟨w, hs, hpc1, hx9, hls, hwz, hfr⟩ := ps_ctr_iter_w s0 hsp p hc hctrs ht (l + 1) hl u hpc hinv
    rw [if_pos (by omega)] at hpc1
    obtain ⟨v, hs2, hpc2, hres⟩ := ih (by omega) w hpc1 ⟨by rw [hx9, bv_ofNat_add_neg1 (by omega)], hls, hwz, hfr⟩
    exact ⟨v, Steps.of_eq (hs.trans hs2) (by ring) (by ring), hpc2, hres⟩

theorem ps_q2_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hc : CtrsOK p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : CtrRadixAt s0)
    (u : MachineState) (hpc : u.pc = pcP 30)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls)
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 1289 1745 v ∧ v.pc = pcP 40 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls) ∧ WbufZero v ∧
      PsFrame s0 v := by
  have hst0 := symRun_reloc psS30 psI30 (CodeAt.sub codeAt_ps 30 1 (by decide)) u hpc trivial
  set u0 := psS30.res.st.toState u (psS30.res.pc.eval u + (pcP 30 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP30 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM30 u _
  have hu0pc : u0.pc = pcP 31 := by simp only [hu0, SymState.toState_pc, psS30.res, E.eval]; decide
  obtain ⟨ls, hl1, hl2, hl3⟩ := hls
  have hinv0 : CtrInvW s0 3 u0 := by
    refine ⟨?_, ⟨ls, hl1, hl2, LimbsAt.of_getMem' hl3 hm0⟩, fun k hk => by rw [hm0]; exact hwz k hk,
      hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    simp only [hu0, SymState.toState_getReg, psS30.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨v, hs1, hpc1, hres⟩ := ps_ctr_loop_w s0 hsp p hc hctrs ht 3 (by norm_num) u0 hu0pc hinv0
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hres⟩

/-! ### 4. Phase 3 (limb copy), control only -/

theorem ps_q3_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2))
    (u : MachineState) (hpc : u.pc = pcP 40) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (hla : LimbsAt u ls) (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 231 231 v ∧ v.pc = pcP 55 ∧ v.getReg .x9 = BitVec.ofNat 64 0 ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos 0) ∧ v.getReg .x19 = BitVec.ofNat 64 179 ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS40 psI40 (CodeAt.sub codeAt_ps 40 4 (by decide)) u hpc trivial
  set u0 := psS40.res.st.toState u (psS40.res.pc.eval u + (pcP 40 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved psP40 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM40 u _
  have hu0pc : u0.pc = pcP 44 := by simp only [hu0, SymState.toState_pc, psS40.res, E.eval]; decide
  have hinv0 : LcpInvP s0 ls 0 u0 := by
    refine ⟨?_, ?_, ?_, LimbsAt.of_getMem' hla hm0, fun b hb => ?_,
      hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS40.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS40.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS40.res, RegFile.get, E.eval] <;> try rfl
    · unfold WbufBit; rw [hm0, hwz (b / 64) (by omega)]; simp
  obtain ⟨u1, hs1, hpc1, h5, h6, _, hla1, hwb1, hfr1⟩ := ps_lcp_loop s0 hsp ls hok 37 0 rfl (by norm_num) u0 hu0pc hinv0
  obtain ⟨u2, hs2, hpc2, hr2, hla2, hwb2, hfr2⟩ := ps_limb_copy s0 hsp ls hok 37 (by omega) 50 rfl rfl u1 hpc1 h5 h6
    hla1 hwb1 hfr1
  have hst4 := symRun_reloc psS52 psI52 (CodeAt.sub codeAt_ps 52 3 (by decide)) u2 hpc2 trivial
  set v := psS52.res.st.toState u2 (psS52.res.pc.eval u2 + (pcP 52 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x9, .x18, .x19] u2 v := SymState.regsPreserved psP52 u2 _
  have hm4 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM52 u2 _
  refine ⟨v, Steps.of_eq (((hst0.trans hs1).trans hs2).trans hst4) rfl rfl, ?_, ?_, ?_, ?_,
    hfr2.step hsp (c := [.x9, .x18, .x19]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, psS52.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS52.res, RegFile.get, E.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, psS52.res, RegFile.get, E.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, psS52.res, RegFile.get, E.eval] <;> try rfl

/-! ### 5. Phase 4 (the raw-stream walk over nodes `0..178`, then `gcpk2`), control only -/

def PWalkInvW (s0 : MachineState) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 179 ∧ PsFrame s0 u

theorem ps_walk_pre_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAt s0 p)
    (i : Nat) (hi : i < 179) (u : MachineState) (hpc : u.pc = pcP 55) (hinv : PWalkInvW s0 i u) :
    ∃ v, Steps signImage u 35 35 v ∧ v.pc = (if i = 13 then pcP 73 else pcP 63) ∧
      v.getReg .x15 = nodeLo1 (narrNodeOf p i) ∧
      v.getReg .x9 = BitVec.ofNat 64 i ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
      v.getReg .x19 = BitVec.ofNat 64 179 ∧ PsFrame s0 v := by
  obtain ⟨h9, h18, h19, hfr⟩ := hinv
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hp1 := wirePos_succ (show i < 180 by omega)
  have hw : 97 ≤ wireW i := by unfold wireW wireNb; split_ifs <;> omega
  have hst0 := symRun_reloc psS55 psI55 (CodeAt.sub codeAt_ps 55 1 (by decide)) u hpc trivial
  set u0 := psS55.res.st.toState u (psS55.res.pc.eval u + (pcP 55 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved psP55 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM55 u _
  have hu0pc : u0.pc = pcP 56 := by simp only [hu0, SymState.toState_pc, psS55.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, h14, h15, h16, hr1, hm1, hfr1⟩ := ps_call_rsn s0 hsp 56 0xe94ff0ef#32 0x1ff694#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 i (by unfold N_NARR; omega)
    (by simp only [hu0, SymState.toState_getReg, psS55.res, RegFile.get, E.eval, h9]) (narrNodeOf p i)
    (hfr0.narr hsp (by unfold N_NARR; omega) (hnarr i (by unfold N_NARR; omega)))
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos i) := by
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  have hst2 := symRun_reloc psS57 psI57 (CodeAt.sub codeAt_ps 57 3 (by decide)) u1 hpc1 trivial
  set u2 := psS57.res.st.toState u1 (psS57.res.pc.eval u1 + (pcP 57 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11, .x12] u1 u2 := SymState.regsPreserved psP57 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM57 u1 _
  have hu2pc : u2.pc = pcP 60 := by simp only [hu2, SymState.toState_pc, psS57.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, hput, hr3, hfr3⟩ := ps_call_putbits s0 hsp 60 0xec1ff0ef#32 0x1ffec0#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 (wirePos i) 64 (nodeLo0 (narrNodeOf p i)) (by omega) (by norm_num) le_rfl
    (by simp only [hu2, SymState.toState_getReg, psS57.res, RegFile.get, E.eval, hu1x18])
    (by simp only [hu2, SymState.toState_getReg, psS57.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu2, SymState.toState_getReg, psS57.res, RegFile.get, E.eval, h14])
  have hst4 := symRun_reloc psS61 psI61 (CodeAt.sub codeAt_ps 61 2 (by decide)) u3 hpc3 trivial
  set v := psS61.res.st.toState u3 (psS61.res.pc.eval u3 + (pcP 61 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x5] u3 v := SymState.regsPreserved psP61 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil psM61 u3 _
  have hu3 : RegsPreserved [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] u1 u3 :=
    (RegsPreserved.sigCat hr2 hr3).mono (by decide)
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := by
    rw [hu3 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_, ?_, ?_,
    ?_, hfr3.step hsp (c := [.x5]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, psS61.res, E.eval, CmpOp.eval, hu3x9]
    by_cases h : i = 13
    · subst h; decide
    · have hne : BitVec.ofNat 64 i ≠ 13#64 := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  · rw [hr4 .x15 (by decide), hu3 .x15 (by decide), h15]
  · rw [hr4 .x9 (by decide), hu3x9]
  · rw [hr4 .x18 (by decide), hu3 .x18 (by decide), hu1x18]
  · rw [hr4 .x19 (by decide), hu3 .x19 (by decide), hr1 .x19 (by decide), hr0 .x19 (by decide), h19]

theorem ps_walk_lo_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (i : Nat) (hi : i < 179)
    (hR : i ≠ 13) (u : MachineState) (hpc : u.pc = pcP 63) (h9 : u.getReg .x9 = BitVec.ofNat 64 i)
    (h15 : u.getReg .x15 = nodeLo1 (narrNodeOf p i)) (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i))
    (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 30 30 v ∧ v.pc = pcP 78 ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x18, .x28, .x29] u v ∧ PsFrame s0 v := by
  have hw1 : wirePos (i + 1) = wirePos i + 64 + wireNb i := by
    rw [wirePos_succ (by omega), wireW_of_ne hR (by omega)]; omega
  have hnb := wireNb_cases i
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hst0 := symRun_reloc psS63 psI63 (CodeAt.sub codeAt_ps 63 6 (by decide)) u hpc trivial
  set u0 := psS63.res.st.toState u (psS63.res.pc.eval u + (pcP 63 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] u u0 := SymState.regsPreserved psP63 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM63 u _
  have hu0pc : u0.pc = pcP 69 := by simp only [hu0, SymState.toState_pc, psS63.res, E.eval]; decide
  have hu0x11 : u0.getReg .x11 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu0, SymState.toState_getReg, psS63.res, RegFile.get, E.eval, h9]; exact kindNb_eval i (by omega)
  obtain ⟨u1, hs1, hpc1, hput, hr1, hfr1⟩ := ps_call_putbits s0 hsp 69 0xe9dff0ef#32 0x1ffe9c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x5, .x6, .x10, .x11, .x12]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    (wirePos i + 64) (wireNb i) (nodeLo1 (narrNodeOf p i)) (by omega) (by omega) (by omega)
    (by simp only [hu0, SymState.toState_getReg, psS63.res, RegFile.get, E.eval, BinOp.eval, h18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    hu0x11
    (by simp only [hu0, SymState.toState_getReg, psS63.res, RegFile.get, E.eval, h15])
  have hst2 := symRun_reloc psS70 psI70 (CodeAt.sub codeAt_ps 70 3 (by decide)) u1 hpc1 trivial
  set v := psS70.res.st.toState u1 (psS70.res.pc.eval u1 + (pcP 70 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x18] u1 v := SymState.regsPreserved psP70 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM70 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide),
    hfr1.step hsp (c := [.x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, psS70.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS70.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18, hr1 .x11 (by decide), hu0x11, bv_ofNat_add,
      show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, hw1]
    congr 1; omega

theorem ps_walk_r_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (u : MachineState)
    (hpc : u.pc = pcP 73) (h15 : u.getReg .x15 = nodeLo1 (narrNodeOf p 13))
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos 13)) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 25 25 v ∧ v.pc = pcP 78 ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos (13 + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x18, .x28, .x29] u v ∧ PsFrame s0 v := by
  have hw13 : wirePos 13 = 2762 := rfl
  have hst0 := symRun_reloc psS73 psI73 (CodeAt.sub codeAt_ps 73 3 (by decide)) u hpc trivial
  set u0 := psS73.res.st.toState u (psS73.res.pc.eval u + (pcP 73 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11, .x12] u u0 := SymState.regsPreserved psP73 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM73 u _
  have hu0pc : u0.pc = pcP 76 := by simp only [hu0, SymState.toState_pc, psS73.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, hput, hr1, hfr1⟩ := ps_call_putbits s0 hsp 76 0xe81ff0ef#32 0x1ffe80#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    (wirePos 13 + 64) 33 (nodeLo1 (narrNodeOf p 13)) (by omega) (by norm_num) (by norm_num)
    (by simp only [hu0, SymState.toState_getReg, psS73.res, RegFile.get, E.eval, BinOp.eval, h18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    (by simp only [hu0, SymState.toState_getReg, psS73.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu0, SymState.toState_getReg, psS73.res, RegFile.get, E.eval, h15])
  have hst2 := symRun_reloc psS77 psI77 (CodeAt.sub codeAt_ps 77 1 (by decide)) u1 hpc1 trivial
  set v := psS77.res.st.toState u1 (psS77.res.pc.eval u1 + (pcP 77 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x18] u1 v := SymState.regsPreserved psP77 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM77 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide),
    hfr1.step hsp (c := [.x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, psS77.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS77.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18, show (97#64 : Word) = BitVec.ofNat 64 97 from rfl,
      bv_ofNat_add, show wirePos 13 + 97 = wirePos (13 + 1) from rfl]

theorem ps_walk_iter_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAt s0 p)
    (i : Nat) (hi : i < 179) (u : MachineState) (hpc : u.pc = pcP 55) (hinv : PWalkInvW s0 i u) :
    ∃ v, Steps signImage u (pwcost i) (pwcost i) v ∧ v.pc = (if i + 1 < 179 then pcP 55 else pcP 80) ∧
      PWalkInvW s0 (i + 1) v := by
  obtain ⟨u1, hs1, hpc1, h15, h9, h18, h19, hfr1⟩ := ps_walk_pre_w s0 hsp p hnarr i hi u hpc hinv
  have hmid : ∃ u2 k, Steps signImage u1 k k u2 ∧ k + 37 = pwcost i ∧ u2.pc = pcP 78 ∧
      u2.getReg .x9 = BitVec.ofNat 64 i ∧ u2.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
      u2.getReg .x19 = BitVec.ofNat 64 179 ∧ PsFrame s0 u2 := by
    by_cases hR : i = 13
    · subst hR
      rw [if_pos rfl] at hpc1
      obtain ⟨u2, hs2, hpc2, h18', hr2, hfr2⟩ := ps_walk_r_w s0 hsp p u1 hpc1 h15 h18 hfr1
      exact ⟨u2, 25, hs2, by simp [pwcost], hpc2, by rw [hr2 .x9 (by decide), h9], h18',
        by rw [hr2 .x19 (by decide), h19], hfr2⟩
    · rw [if_neg hR] at hpc1
      obtain ⟨u2, hs2, hpc2, h18', hr2, hfr2⟩ := ps_walk_lo_w s0 hsp p i hi hR u1 hpc1 h9 h15 h18 hfr1
      exact ⟨u2, 30, hs2, by simp [pwcost, hR], hpc2, by rw [hr2 .x9 (by decide), h9], h18',
        by rw [hr2 .x19 (by decide), h19], hfr2⟩
  obtain ⟨u2, k, hs2, hk, hpc2, h9', h18', h19', hfr2⟩ := hmid
  have hst3 := symRun_reloc psS78 psI78 (CodeAt.sub codeAt_ps 78 2 (by decide)) u2 hpc2 trivial
  set v := psS78.res.st.toState u2 (psS78.res.pc.eval u2 + (pcP 78 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x9] u2 v := SymState.regsPreserved psP78 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM78 u2 _
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) (by rw [← hk]; show 35 + k + 2 = k + 37; omega)
    (by rw [← hk]; show 35 + k + 2 = k + 37; omega), ?_, ?_, ?_, ?_,
    hfr2.step hsp (c := [.x9]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
  · simp only [hv, SymState.toState_pc, psS78.res, E.eval, CmpOp.eval, BinOp.eval, h9', h19']
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : i + 1 < 179
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, psS78.res, RegFile.get, E.eval, BinOp.eval, h9']
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · rw [hr3 .x18 (by decide), h18']
  · rw [hr3 .x19 (by decide), h19']

theorem ps_walk_loop_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAt s0 p) :
    ∀ m i, i + m = 179 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 55 → PWalkInvW s0 i u →
      ∃ v, Steps signImage u (pwsum i m) (pwsum i m) v ∧ v.pc = pcP 80 ∧ PWalkInvW s0 179 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro i him _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_walk_iter_w s0 hsp p hnarr i (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : i + 1 = 179 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa [pwsum] using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (i + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, hs1.trans hs2, hpc2, hinv2⟩

set_option maxHeartbeats 800000 in
/-- `j gcpk2` (word `80`) and `gcpk2` (control only): node `179` from whatever full node `x` is in `NARR[179]`, back
    at word `81` with `t0 = WBUF`. -/
theorem ps_f179_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (x : Node) (hxn : NarrAt s0 179 x)
    (u : MachineState) (hpc : u.pc = pcP 80) (hinv : PWalkInvW s0 179 u) :
    ∃ v, Steps signImage u 36 36 v ∧ v.pc = pcP 81 ∧ v.getReg .x5 = BitVec.ofNat 64 0x5000 ∧ PsFrame s0 v := by
  obtain ⟨h9, h18, h19, hfr⟩ := hinv
  have hp179 : wirePos 179 = 22949 := wirePos_179
  have hst0 := symRun_reloc psS80 psI80 (CodeAt.sub codeAt_ps 80 1 (by decide)) u hpc trivial
  set u0 := psS80.res.st.toState u (psS80.res.pc.eval u + (pcP 80 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [] u u0 := SymState.regsPreserved psP80 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM80 u _
  have hu0pc : u0.pc = pcG 0 := by simp only [hu0, SymState.toState_pc, psS80.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := []) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hst1 := symRun_reloc gpS0 gpI0 (CodeAt.sub codeAt_gp 0 1 (by decide)) u0 hu0pc trivial
  set u1 := gpS0.res.st.toState u0 (gpS0.res.pc.eval u0 + (pcG 0 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved gpP0 u0 _
  have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil gpM0 u0 _
  have hu1pc : u1.pc = pcG 1 := by simp only [hu1, SymState.toState_pc, gpS0.res, E.eval]; decide
  have hfr1 := hfr0.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  obtain ⟨u2, hs2, hpc2, h14, h15, h16, hr2, hm2, hfr2⟩ := gp_call_rsn s0 hsp 1 0xfc5fe0ef#32 0x1fefc4#21 rfl rfl
    (by decide) (by norm_num) u1 hu1pc hfr1 179 (by decide)
    (by simp only [hu1, SymState.toState_getReg, gpS0.res, RegFile.get, E.eval] <;> try rfl) x
    (hfr1.narr hsp (by decide) hxn)
  have hu2x18 : u2.getReg .x18 = BitVec.ofNat 64 (wirePos 179) := by
    rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  have hst3 := symRun_reloc gpS2 gpI2 (CodeAt.sub codeAt_gp 2 3 (by decide)) u2 hpc2 trivial
  set u3 := gpS2.res.st.toState u2 (gpS2.res.pc.eval u2 + (pcG 2 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x10, .x11, .x12] u2 u3 := SymState.regsPreserved gpP2 u2 _
  have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil gpM2 u2 _
  have hu3pc : u3.pc = pcG 5 := by simp only [hu3, SymState.toState_pc, gpS2.res, E.eval]; decide
  have hfr3 := hfr2.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  obtain ⟨u4, hs4, hpc4, _, hr4, hfr4⟩ := gp_call_putbits s0 hsp 5 0xff0ff0ef#32 0x1ff7f0#21 rfl rfl
    (by decide) (by norm_num) u3 hu3pc hfr3 (wirePos 179) 42 (nodeLo0 x >>> 16) (by rw [hp179]; norm_num)
    (by norm_num) (by norm_num)
    (by simp only [hu3, SymState.toState_getReg, gpS2.res, RegFile.get, E.eval, hu2x18])
    (by simp only [hu3, SymState.toState_getReg, gpS2.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu3, SymState.toState_getReg, gpS2.res, RegFile.get, E.eval, BinOp.eval, h14] <;> rfl)
  have hst7 := symRun_reloc gpS6 gpI6 (CodeAt.sub codeAt_gp 6 2 (by decide)) u4 hpc4 trivial
  set v := gpS6.res.st.toState u4 (gpS6.res.pc.eval u4 + (pcG 6 - 0x1000#64)) with hv
  have hr7 : RegsPreserved [.x5] u4 v := SymState.regsPreserved gpP6 u4 _
  have hm7 : ∀ a, v.getMem a = u4.getMem a := SymState.memEq_of_nil gpM6 u4 _
  exact ⟨v, Steps.of_eq (((((hst0.trans hst1).trans hs2).trans hst3).trans hs4).trans hst7) rfl rfl,
    by simp only [hv, SymState.toState_pc, gpS6.res, E.eval]; decide,
    by simp only [hv, SymState.toState_getReg, gpS6.res, RegFile.get, E.eval] <;> rfl,
    hfr4.step hsp (c := [.x5]) (by decide) (by decide) hr7 (fun a _ => hm7 a)⟩

/-! ### 6. Phase 5 (`WBUF → SIG` + epilogue), control only -/

theorem ps_q5_w (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState)
    (hpc : u.pc = pcP 81) (hx5 : u.getReg .x5 = BitVec.ofNat 64 0x5000) (hfr : PsFrame s0 u) :
    ∃ t, Steps signImage u 17250 17250 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 := by
  have h16 := spP_toNat hsp
  have hspl := hsp.2.1
  have hspa := hsp.1
  have hsph := hsp.2.2
  have hst0 := symRun_reloc psS81 psI81 (CodeAt.sub codeAt_ps 81 3 (by decide)) u hpc trivial
  set u0 := psS81.res.st.toState u (psS81.res.pc.eval u + (pcP 81 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6, .x7] u u0 := SymState.regsPreserved psP81 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM81 u _
  have hu0pc : u0.pc = pcP 84 := by simp only [hu0, SymState.toState_pc, psS81.res, E.eval]; decide
  have hinv0 : CpInv s0 u 0 u0 := by
    refine ⟨?_, ?_, ?_, fun j hj => by omega, fun a _ => hm0 a,
      hfr.step hsp (c := [.x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · rw [hr0 .x5 (by decide), hx5]
    · simp only [hu0, SymState.toState_getReg, psS81.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS81.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨u1, hs1, hpc1, ⟨_, _, _, hb1, _, hfr1⟩⟩ := ps_cp_loop s0 u hsp 2874 0 rfl (by norm_num) u0 hu0pc hinv0
  have hobl : psS90.res.obligs u1 := by
    simp only [Result.obligs, psS90.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    rw [hfr1.sp]; exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst2 := symRun_reloc psS90 psI90 (CodeAt.sub codeAt_ps 90 2 (by decide)) u1 hpc1 hobl
  set w := psS90.res.st.toState u1 (psS90.res.pc.eval u1 + (pcP 90 - 0x1000#64)) with hw
  have hwpc : w.pc = pcP 92 := by simp only [hw, SymState.toState_pc, psS90.res, E.eval]; decide
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by
    simp only [hw, SymState.toState_getReg, psS90.res, RegFile.get, E.eval]; rw [hfr1.sp, hfr1.ra]
  have hret := Steps.of_ret codeAt_ps 92 rfl w hwpc
  refine ⟨_, Steps.of_eq ((((hst0.trans hs1).trans hst2)).trans hret) rfl rfl, ?_⟩
  change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]

/-! ### 7. `pack_sig` and the final phase halt on any wire nodes -/

theorem packSig_halts (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_pack_sig) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAt s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : CtrRadixAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t, Steps signImage s (psSteps (narrNodeOf p 179)) (psCycles (narrNodeOf p 179)) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 := by
  obtain ⟨t0, hs0, hpc0, hz0, hfr0⟩ := ps_q0 s (by rw [hpc]; decide) hsp
  obtain ⟨t1, hs1, hpc1, hls1, hwz1, hfr1⟩ := ps_q1_w s hsp p hnarr t0 hpc0 hz0 hfr0
  obtain ⟨t2, hs2, hpc2, ⟨ls, hlen, hok, hla⟩, hwz, hfr2⟩ := ps_q2_w s hsp p hc hctrs ht t1 hpc1 hls1 hwz1 hfr1
  obtain ⟨t3, hs3, hpc3, h9, h18, h19, hfr3⟩ := ps_q3_w s hsp t2 hpc2 ls hlen hok hla hwz hfr2
  obtain ⟨t4, hs4, hpc4, hinv4⟩ := ps_walk_loop_w s hsp p hnarr 179 0 rfl (by norm_num) t3 hpc3
    ⟨h9, h18, h19, hfr3⟩
  rw [pwsum_walk] at hs4
  obtain ⟨t5, hs5, hpc5, hx5, hfr5⟩ := ps_f179_w s hsp _ (hnarr 179 (by unfold N_NARR; omega)) t4 hpc4 hinv4
  obtain ⟨t, hs6, hpc6⟩ := ps_q5_w s hsp t5 hpc5 hx5 hfr5
  exact ⟨t, Steps.of_eq (((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hs5 |>.trans hs6)
    (by unfold psSteps; omega) (by unfold psCycles; omega), hpc6⟩

/-- `call pack_sig` and the exit sequence reach the halting `ecall` from `0x14c0` for ANY wire nodes in
    `NARR` (counters in range), after exactly `finalSteps x` steps / `finalCycles x` cycles (`x` = `NARR[179]`). -/
theorem final_halts (s : MachineState) (hpc : s.pc = 0x14c0#64) (p : ParsedSig) (hc : CtrsOK p)
    (hnarr : NarrSigAt s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : CtrRadixAt s) (hsp : s.getReg .x2 = SEL_BASE) :
    ∃ t, Steps signImage s (finalSteps (narrNodeOf p 179)) (finalCycles (narrNodeOf p 179)) t ∧
      fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 := by
  have hj : Steps signImage s 1 1 ((s.setReg .x1 0x14c4#64).setPC AutoLayout.SG_PC_pack_sig) :=
    Steps.of_jal_ra_code codeAt_f304 0 _ _ rfl rfl _ _ rfl (by decide) s (by rw [hpc]; rfl)
  set s1 := (s.setReg .x1 0x14c4#64).setPC AutoLayout.SG_PC_pack_sig with hs1
  have hm1 : ∀ a, s1.getMem a = s.getMem a := fun a => by
    simp only [s1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsp1 : SpOK (s1.getReg .x2) := by
    have e : s1.getReg .x2 = s.getReg .x2 := by
      simp only [s1, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide)
    rw [e, hsp]; exact spOK_SEL_BASE
  have hnarr1 : NarrSigAt s1 p := fun i hi => by
    obtain ⟨e0, e8, e16⟩ := hnarr i hi
    exact ⟨(hm1 _).trans e0, (hm1 _).trans e8, (hm1 _).trans e16⟩
  have hctrs1 : ∀ l : Fin D_LAYERS, s1.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l) := fun l =>
    (hm1 _).trans (hctrs l)
  have ht1 : CtrRadixAt s1 := CtrRadixAt.of_getMem ht (fun a _ _ => hm1 a)
  obtain ⟨t1, hst1, hpc1⟩ := packSig_halts s1 rfl p hc hnarr1 hctrs1 ht1 hsp1
  have hpc1' : t1.pc = 0x14c4#64 := by
    rw [hpc1]; simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  obtain ⟨t, hst2, hf, h5, h10, -⟩ := halt_steps t1 hpc1'
  exact ⟨t, Steps.of_eq (hj.trans (hst1.trans hst2)) (by unfold finalSteps; omega)
      (by unfold finalCycles; omega), hf, h5, h10⟩

end ShrincsGolfCandidate.Bgs4.Machine.SignPackGen
