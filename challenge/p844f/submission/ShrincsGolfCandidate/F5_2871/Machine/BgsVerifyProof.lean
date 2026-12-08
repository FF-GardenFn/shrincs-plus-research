import ShrincsGolfCandidate.F5_2871.Machine.Base
import ShrincsGolfCandidate.F5_2871.Machine.CommonHelpers
import ShrincsGolfCandidate.F5_2871.Machine.DecodeHMsgProof
import ShrincsGolfCandidate.F5_2871.Machine.SigCodecHelpers

/-!
# F5_2871 RV64IM `bgs_verify` Refinement Proof (`BgsVerifyProof.lean`)

Proves exact query-for-query bisimulation between `VF_CODE_bgs_verify` (`0x1a60#64`, 304 insns)
and `bgsVerifyIdeal d sig`, establishing:
- `evalWithAnswerFn_bgsVerifyIdeal`: evaluates to `bgsVerifyF h d ...`
- `bgsVerifyIdeal_bounded`: `AllQueriesBounded (bgsVerifyIdeal d sig)`
- `bgsVerify_spec`: `SimRun verifyImage s (bgsVerifyIdeal d sig) ...` writing the 256-bit BGS
  root to `ADDR_CLAIM`, consuming exact `445` hash calls and `445` blocks, bounded steps/cycles
  (`steps ≤ 16000`, `cycles ≤ 84000`), preserving callee-saved registers (`bgsVerifyClob`) and
  memory outside `bgsVerifyMemRanges`.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.BgsVerifyProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
open ShrincsGolfCandidate.F5_2871.Machine.SigCodec

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

abbrev VF_BV_BASE : Word := 0x1a7c#64
abbrev BV_SP_FRAME : Word := 0xfffae0#64

def bgsVerifyClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

def bgsVerifyMemRanges : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1080, 0x10a0), (BV_SP_FRAME.toNat, DATA_BASE.toNat)]

/-! ### Section 1: Unified Round Accessors, Bitwise Word-0 Lemmas, & Monadic `bgsVerifyIdeal` -/

def bgsShape (ri : Fin 12) : Fin 4 :=
  if ri.val = 0 then ⟨0, by decide⟩
  else if ri.val = 5 then ⟨2, by decide⟩
  else if ri.val = 11 then ⟨3, by decide⟩
  else ⟨1, by decide⟩

def bgsEdgeBase (ri : Fin 12) : Nat :=
  if ri.val = 0 then 0
  else if ri.val = 5 then 21
  else if ri.val = 11 then 46
  else if ri.val < 5 then 4 * ri.val
  else 4 * ri.val + 1

def bgsRoundLf (d : HMsgDecoded) (ri : Fin 12) : Nat :=
  if h : ri.val < 11 then (d.edges11 ⟨ri.val, h⟩).val else d.edge11.val

def bgsRoundDig (d : HMsgDecoded) (ri : Fin 12) (j : Nat) : Nat :=
  if h0 : ri.val = 0 then
    if hj : j < 4 then r0Digit d.rk0 ⟨j, hj⟩ else 0
  else if h5 : ri.val = 5 then
    if hj : j < 5 then rgDigit d.rkG5 ⟨j, hj⟩ else 0
  else if h11 : ri.val = 11 then
    if hj : j < 4 then rlDigit d.rkL ⟨j, hj⟩ else 0
  else
    if hj : j < 4 then
      rglDigit (d.rkGL ⟨glRankIdx ri.val, by unfold glRankIdx; have := ri.isLt; split <;> omega⟩) ⟨j, hj⟩
    else 0

def bgsRoundEdge (sig : Sig) (ri : Fin 12) (j : Nat) : NodeC :=
  if h0 : ri.val = 0 then
    if hj : j < 4 then sig.bgs0 ⟨j, hj⟩ else zeroNodeC
  else if h5 : ri.val = 5 then
    if hj : j < 4 then sig.bgs5.edges ⟨j, hj⟩ else zeroNodeC
  else if h11 : ri.val = 11 then
    if hj : j < 3 then sig.bgsL.edges ⟨j, hj⟩ else zeroNodeC
  else if hlt5 : ri.val < 5 then
    if hj : j < 4 then sig.bgsHi ⟨ri.val - 1, by omega⟩ ⟨j, hj⟩ else zeroNodeC
  else
    if hj : j < 4 then sig.bgsLo ⟨ri.val - 6, by have := ri.isLt; omega⟩ ⟨j, hj⟩ else zeroNodeC

def bgsRoundGuard (sig : Sig) (ri : Fin 12) : NodeC :=
  if ri.val = 5 then sig.bgs5.guard else if ri.val = 11 then sig.bgsL.guard else zeroNodeC

def bgsRoundCalls (ri : Nat) : Nat :=
  if ri = 0 then 51
  else if ri = 5 then 41
  else if ri = 11 then 44
  else 43

def bgsRoundsSumCalls : Nat → Nat
  | 0 => 0
  | rem + 1 => bgsRoundCalls rem + bgsRoundsSumCalls rem

private theorem bgsRoundsSumCalls_12 : bgsRoundsSumCalls 12 = 523 := by decide

private theorem bgsRoundLf_lt (d : HMsgDecoded) (ri : Fin 12) : bgsRoundLf d ri < 16 := by
  unfold bgsRoundLf
  split
  · exact (d.edges11 _).isLt
  · exact Nat.lt_trans d.edge11.isLt (by decide)

private theorem shapeCapByte_eq_rowCap (ri : Fin 12) (j : Fin 5)
    (hj : j.val < if rowHasGuard ri.val then rowDepth ri.val + 1 else rowDepth ri.val) :
    shapeCapByte (bgsShape ri) j = rowCap ri.val j.val := by
  fin_cases ri <;> fin_cases j <;> simp [shapeCapByte, bgsShape, rowCap, rowHasGuard, rowDepth,
    r0Caps, rglCaps, rgCaps, rlCaps, capList0, capListGL, capListG, capListL] at hj ⊢

private theorem bgsRoundDig_0 (d : HMsgDecoded) (j : Nat) (hj : j < 4) :
    bgsRoundDig d ⟨0, by decide⟩ j = r0Digit d.rk0 ⟨j, hj⟩ := by
  unfold bgsRoundDig; rw [dif_pos rfl, dif_pos hj]

private theorem bgsRoundDig_5 (d : HMsgDecoded) (j : Nat) (hj : j < 5) :
    bgsRoundDig d ⟨5, by decide⟩ j = rgDigit d.rkG5 ⟨j, hj⟩ := by
  unfold bgsRoundDig; rw [dif_neg (by decide : (5 : Nat) ≠ 0), dif_pos rfl, dif_pos hj]

private theorem bgsRoundDig_11 (d : HMsgDecoded) (j : Nat) (hj : j < 4) :
    bgsRoundDig d ⟨11, by decide⟩ j = rlDigit d.rkL ⟨j, hj⟩ := by
  unfold bgsRoundDig; rw [dif_neg (by decide : (11 : Nat) ≠ 0), dif_neg (by decide : (11 : Nat) ≠ 5), dif_pos rfl, dif_pos hj]

private theorem bgsRoundDig_gl (d : HMsgDecoded) (ri : Fin 12) (h0 : ri.val ≠ 0) (h5 : ri.val ≠ 5) (h11 : ri.val ≠ 11)
    (j : Nat) (hj : j < 4) :
    bgsRoundDig d ri j = rglDigit (d.rkGL ⟨glRankIdx ri.val, by unfold glRankIdx; have := ri.isLt; split <;> omega⟩) ⟨j, hj⟩ := by
  unfold bgsRoundDig; rw [dif_neg h0, dif_neg h5, dif_neg h11, dif_pos hj]

private theorem bgsRoundEdge_0 (sig : Sig) (j : Nat) (hj : j < 4) :
    bgsRoundEdge sig ⟨0, by decide⟩ j = sig.bgs0 ⟨j, hj⟩ := by
  unfold bgsRoundEdge; rw [dif_pos rfl, dif_pos hj]

private theorem bgsRoundEdge_5 (sig : Sig) (j : Nat) (hj : j < 4) :
    bgsRoundEdge sig ⟨5, by decide⟩ j = sig.bgs5.edges ⟨j, hj⟩ := by
  unfold bgsRoundEdge; rw [dif_neg (by decide : (5 : Nat) ≠ 0), dif_pos rfl, dif_pos hj]

private theorem bgsRoundEdge_11 (sig : Sig) (j : Nat) (hj : j < 3) :
    bgsRoundEdge sig ⟨11, by decide⟩ j = sig.bgsL.edges ⟨j, hj⟩ := by
  unfold bgsRoundEdge; rw [dif_neg (by decide : (11 : Nat) ≠ 0), dif_neg (by decide : (11 : Nat) ≠ 5), dif_pos rfl, dif_pos hj]

private theorem bgsRoundEdge_hi (sig : Sig) (ri : Fin 12) (h1 : 1 ≤ ri.val) (h4 : ri.val < 5) (j : Nat) (hj : j < 4) :
    bgsRoundEdge sig ri j = sig.bgsHi ⟨ri.val - 1, by omega⟩ ⟨j, hj⟩ := by
  unfold bgsRoundEdge; rw [dif_neg (by omega : ri.val ≠ 0), dif_neg (by omega : ri.val ≠ 5),
    dif_neg (by omega : ri.val ≠ 11), dif_pos h4, dif_pos hj]

private theorem bgsRoundEdge_lo (sig : Sig) (ri : Fin 12) (h6 : 6 ≤ ri.val) (h10 : ri.val < 11) (j : Nat) (hj : j < 4) :
    bgsRoundEdge sig ri j = sig.bgsLo ⟨ri.val - 6, by omega⟩ ⟨j, hj⟩ := by
  unfold bgsRoundEdge; rw [dif_neg (by omega : ri.val ≠ 0), dif_neg (by omega : ri.val ≠ 5),
    dif_neg (by omega : ri.val ≠ 11), dif_neg (by omega : ¬ ri.val < 5), dif_pos hj]

private theorem bgsRoundDig_le (d : HMsgDecoded) (ri : Fin 12) (j : Nat)
    (hj : j < if rowHasGuard ri.val then rowDepth ri.val + 1 else rowDepth ri.val) :
    bgsRoundDig d ri j ≤ rowCap ri.val j := by
  have h0 : ∀ j : Fin 4, r0Digit d.rk0 j ≤ capList0 j.val := fun jf => by
    have h := r0Digit_le d.rk0 jf; fin_cases jf <;> exact h
  have hgl : ∀ (i : Fin 9) (j : Fin 4), rglDigit (d.rkGL i) j ≤ capListGL j.val := fun i jf => by
    have h := rglDigit_le (d.rkGL i) jf; fin_cases jf <;> exact h
  have hg : ∀ j : Fin 5, rgDigit d.rkG5 j ≤ capListG j.val := fun jf => by
    have h := rgDigit_le d.rkG5 jf; fin_cases jf <;> exact h
  have hl : ∀ j : Fin 4, rlDigit d.rkL j ≤ capListL j.val := fun jf => by
    have h := rlDigit_le d.rkL jf; fin_cases jf <;> exact h
  by_cases hr0 : ri.val = 0
  · have heq : ri = ⟨0, by decide⟩ := Fin.ext hr0; subst heq
    have hj4 : j < 4 := by simpa [rowHasGuard, rowDepth] using hj
    rw [bgsRoundDig_0 d j hj4]; simpa [rowCap] using h0 ⟨j, hj4⟩
  · by_cases hr5 : ri.val = 5
    · have heq : ri = ⟨5, by decide⟩ := Fin.ext hr5; subst heq
      have hj5 : j < 5 := by simpa [rowHasGuard, rowDepth] using hj
      rw [bgsRoundDig_5 d j hj5]; simpa [rowCap] using hg ⟨j, hj5⟩
    · by_cases hr11 : ri.val = 11
      · have heq : ri = ⟨11, by decide⟩ := Fin.ext hr11; subst heq
        have hj4 : j < 4 := by simpa [rowHasGuard, rowDepth] using hj
        rw [bgsRoundDig_11 d j hj4]; simpa [rowCap] using hl ⟨j, hj4⟩
      · have hj4 : j < 4 := by simp [rowHasGuard, rowDepth, hr5, hr11] at hj; exact hj
        rw [bgsRoundDig_gl d ri hr0 hr5 hr11 j hj4]
        simpa [rowCap, hr0, hr5, hr11] using hgl _ ⟨j, hj4⟩

private theorem rowCap_le_16 (ri : Fin 12) (j : Nat) : rowCap ri.val j ≤ 16 := by
  fin_cases ri <;>
    (rcases j with _ | _ | _ | _ | _ | j <;> simp [rowCap, capList0, capListGL, capListG, capListL])

private theorem bgsRound_total_calls (d : HMsgDecoded) (ri : Fin 12) :
    (if rowHasGuard ri.val then bgsRoundDig d ri (rowDepth ri.val) else 0) + 1 +
      (∑ k : Fin (rowDepth ri.val),
        (rowCap ri.val (rowDepth ri.val - 1 - k.val) + bgsRoundDig d ri (rowDepth ri.val - 1 - k.val) + 1)) =
      bgsRoundCalls ri.val := by
  have hsum4 : ∀ f : Fin 4 → Nat, (∑ k : Fin 4, f k) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := fun f => by
    simp only [Fin.sum_univ_four]; rfl
  have hsum5 : ∀ f : Fin 5 → Nat, (∑ k : Fin 5, f k) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩ := fun f => by
    simp only [Fin.sum_univ_five]; rfl
  have hsum3 : ∀ f : Fin 3 → Nat, (∑ k : Fin 3, f k) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := fun f => by
    simp only [Fin.sum_univ_three]; rfl
  by_cases hr0 : ri.val = 0
  · have heq : ri = ⟨0, by decide⟩ := Fin.ext hr0; subst heq
    have hs := r0Digit_sum d.rk0; rw [hsum4] at hs
    change 0 + 1 + (∑ k : Fin 4, (rowCap 0 (4 - 1 - k.val) + bgsRoundDig d ⟨0, by decide⟩ (4 - 1 - k.val) + 1)) = 51
    rw [hsum4]
    simp only [Nat.reduceSub, bgsRoundDig_0 d 3 (by decide), bgsRoundDig_0 d 2 (by decide),
      bgsRoundDig_0 d 1 (by decide), bgsRoundDig_0 d 0 (by decide),
      show rowCap 0 3 = 9 from rfl, show rowCap 0 2 = 10 from rfl,
      show rowCap 0 1 = 9 from rfl, show rowCap 0 0 = 6 from rfl]
    omega
  · by_cases hr5 : ri.val = 5
    · have heq : ri = ⟨5, by decide⟩ := Fin.ext hr5; subst heq
      have hs := rgDigit_sum d.rkG5; rw [hsum5] at hs
      change bgsRoundDig d ⟨5, by decide⟩ 4 + 1 +
        (∑ k : Fin 4, (rowCap 5 (4 - 1 - k.val) + bgsRoundDig d ⟨5, by decide⟩ (4 - 1 - k.val) + 1)) = 41
      rw [hsum4]
      simp only [Nat.reduceSub, bgsRoundDig_5 d 4 (by decide), bgsRoundDig_5 d 3 (by decide),
        bgsRoundDig_5 d 2 (by decide), bgsRoundDig_5 d 1 (by decide), bgsRoundDig_5 d 0 (by decide),
        show rowCap 5 3 = 6 from rfl, show rowCap 5 2 = 7 from rfl,
        show rowCap 5 1 = 6 from rfl, show rowCap 5 0 = 5 from rfl]
      omega
    · by_cases hr11 : ri.val = 11
      · have heq : ri = ⟨11, by decide⟩ := Fin.ext hr11; subst heq
        have hs := rlDigit_sum d.rkL; rw [hsum4] at hs
        change bgsRoundDig d ⟨11, by decide⟩ 3 + 1 +
          (∑ k : Fin 3, (rowCap 11 (3 - 1 - k.val) + bgsRoundDig d ⟨11, by decide⟩ (3 - 1 - k.val) + 1)) = 44
        rw [hsum3]
        simp only [Nat.reduceSub, bgsRoundDig_11 d 3 (by decide), bgsRoundDig_11 d 2 (by decide),
          bgsRoundDig_11 d 1 (by decide), bgsRoundDig_11 d 0 (by decide),
          show rowCap 11 2 = 11 from rfl, show rowCap 11 1 = 7 from rfl, show rowCap 11 0 = 5 from rfl]
        omega
      · have hs := rglDigit_sum (d.rkGL ⟨glRankIdx ri.val, by unfold glRankIdx; have := ri.isLt; split <;> omega⟩)
        rw [hsum4] at hs
        have hgF : rowHasGuard ri.val = false := by simp [rowHasGuard, hr5, hr11]
        have hd4 : rowDepth ri.val = 4 := by simp [rowDepth, hr11]
        have hrc : ∀ j, rowCap ri.val j = capListGL j := fun j => by simp [rowCap, hr0, hr5, hr11]
        have hbc : bgsRoundCalls ri.val = 43 := by simp [bgsRoundCalls, hr0, hr5, hr11]
        rw [hgF, hbc]; simp only [Bool.false_eq_true, ↓reduceIte]
        generalize hD : rowDepth ri.val = D
        have hD4 : D = 4 := hD.symm.trans hd4
        subst hD4
        rw [hsum4]
        simp only [Nat.reduceSub, hrc,
          bgsRoundDig_gl d ri hr0 hr5 hr11 3 (by decide), bgsRoundDig_gl d ri hr0 hr5 hr11 2 (by decide),
          bgsRoundDig_gl d ri hr0 hr5 hr11 1 (by decide), bgsRoundDig_gl d ri hr0 hr5 hr11 0 (by decide),
          show capListGL 3 = 4 from rfl, show capListGL 2 = 8 from rfl,
          show capListGL 1 = 8 from rfl, show capListGL 0 = 7 from rfl]
        omega

private theorem bgsRoundEdge_narr (s : MachineState) (sig : Sig) (hsig : SigInMem s sig)
    (ri : Fin 12) (j : Nat) (hj : j < rowDepth ri.val) :
    NarrNodeC s (bgsEdgeBase ri + j) (bgsRoundEdge sig ri j) := by
  have hlt : bgsEdgeBase ri + j < N_CHAIN := by
    fin_cases ri <;> simp [bgsEdgeBase, rowDepth, N_CHAIN] at hj ⊢ <;> omega
  have h1 := hsig.1 ⟨bgsEdgeBase ri + j, hlt⟩
  suffices h : sigChainNode sig ⟨bgsEdgeBase ri + j, hlt⟩ = bgsRoundEdge sig ri j by
    simpa [h] using h1
  fin_cases ri <;> simp [bgsEdgeBase, rowDepth, bgsRoundEdge, sigChainNode] at hj ⊢
  all_goals (
    have h4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> first | omega | rfl)

private theorem bgsRoundGuard_narr (s : MachineState) (sig : Sig) (hsig : SigInMem s sig)
    (ri : Fin 12) (hg : rowHasGuard ri.val = true) :
    NarrNodeC s (bgsEdgeBase ri - 1) (bgsRoundGuard sig ri) := by
  fin_cases ri <;> simp [rowHasGuard] at hg
  · exact hsig.1 ⟨20, by decide⟩
  · exact hsig.1 ⟨45, by decide⟩

private theorem bgsRoundDig_mem (s : MachineState) (d : HMsgDecoded) (hd : DecodedInMem s d)
    (ri : Fin 12) (j : Nat)
    (hj : j < if rowHasGuard ri.val then rowDepth ri.val + 1 else rowDepth ri.val) :
    s.getMem (ADDR_DIGS + BitVec.ofNat 64 (64 * ri.val + 8 * j)) = BitVec.ofNat 64 (bgsRoundDig d ri j) := by
  by_cases hr0 : ri.val = 0
  · have heq : ri = ⟨0, by decide⟩ := Fin.ext hr0; subst heq
    have hj4 : j < 4 := by simpa [rowHasGuard, rowDepth] using hj
    rw [bgsRoundDig_0 d j hj4]; simpa only [Nat.mul_zero, Nat.zero_add] using hd.2.2.2.2.2.1 ⟨j, hj4⟩
  · by_cases hr5 : ri.val = 5
    · have heq : ri = ⟨5, by decide⟩ := Fin.ext hr5; subst heq
      have hj5 : j < 5 := by simpa [rowHasGuard, rowDepth] using hj
      rw [bgsRoundDig_5 d j hj5]; exact hd.2.2.2.2.2.2.2.1 ⟨j, hj5⟩
    · by_cases hr11 : ri.val = 11
      · have heq : ri = ⟨11, by decide⟩ := Fin.ext hr11; subst heq
        have hj4 : j < 4 := by simpa [rowHasGuard, rowDepth] using hj
        rw [bgsRoundDig_11 d j hj4]; exact hd.2.2.2.2.2.2.2.2 ⟨j, hj4⟩
      · have hj4 : j < 4 := by simp [rowHasGuard, rowDepth, hr5, hr11] at hj; exact hj
        rw [bgsRoundDig_gl d ri hr0 hr5 hr11 j hj4]
        exact hd.2.2.2.2.2.2.1 ri hr0 hr5 hr11 ⟨j, hj4⟩

private theorem bgsRoundLf_mem (s : MachineState) (d : HMsgDecoded) (hd : DecodedInMem s d)
    (ri : Fin 12) :
    s.getMem (ADDR_EDGES + BitVec.ofNat 64 (8 * ri.val)) = BitVec.ofNat 64 (bgsRoundLf d ri) := by
  by_cases h11 : ri.val < 11
  · simp only [bgsRoundLf, h11, ↓reduceDIte]; exact hd.2.2.1 ⟨ri.val, h11⟩
  · have hri : ri.val = 11 := by have := ri.isLt; omega
    simp only [bgsRoundLf, h11, ↓reduceDIte, hri]
    exact hd.2.2.2.1

/-! ### Bitwise `w0` Assembly Equivalence Lemmas -/

private theorem bv_or_tag_shl8 (tag a : Nat) (htag : tag < 256) (ha : a < 16) :
    (BitVec.ofNat 64 a <<< 8) ||| BitVec.ofNat 64 tag = BitVec.ofNat 64 (tag + 2 ^ 8 * a) := by
  rw [BitVec.or_comm, bv_or_shift_eq_add (k := 8) (by omega) (by decide) (by omega), Nat.mul_comm a (2 ^ 8)]

private theorem w0BgsGuard_rv64 (ri ow lf : Nat) (hri : ri < 16) (how : ow < 256) (hlf : lf < 16) :
    (((BitVec.ofNat 64 ri <<< 8) ||| 4#64) ||| (BitVec.ofNat 64 ow <<< 12)) ||| (BitVec.ofNat 64 lf <<< 20) =
      w0BgsGuard ri ow lf 0 := by
  rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_or_tag_shl8 4 ri (by decide) hri,
    bv_or_shift_eq_add (k := 12) (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (k := 20) (by omega) (by decide) (by omega)]
  unfold w0BgsGuard; congr 1
  rw [Nat.mod_eq_of_lt hri, Nat.mod_eq_of_lt how, Nat.mod_eq_of_lt hlf]; ring

private theorem w0BgsLeaf_rv64 (ri ow lf : Nat) (hri : ri < 16) (how : ow < 256) (hlf : lf < 16) :
    (((BitVec.ofNat 64 ri <<< 8) ||| 8#64) ||| (BitVec.ofNat 64 ow <<< 12)) ||| (BitVec.ofNat 64 lf <<< 20) =
      w0BgsLeaf ri ow lf := by
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_or_tag_shl8 8 ri (by decide) hri,
    bv_or_shift_eq_add (k := 12) (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (k := 20) (by omega) (by decide) (by omega)]
  unfold w0BgsLeaf; congr 1
  rw [Nat.mod_eq_of_lt hri, Nat.mod_eq_of_lt how, Nat.mod_eq_of_lt hlf]; ring

private theorem w0BgsEdge_rv64 (ri ow d idx : Nat) (hri : ri < 16) (how : ow < 256) (hd : d < 8) (hidx : idx < 32) :
    ((((BitVec.ofNat 64 ri <<< 8) ||| 12#64) ||| (BitVec.ofNat 64 ow <<< 12)) ||| (BitVec.ofNat 64 d <<< 20)) |||
      (BitVec.ofNat 64 idx <<< 23) = w0BgsEdge ri ow d idx 0 := by
  rw [show (12#64 : Word) = BitVec.ofNat 64 12 from rfl, bv_or_tag_shl8 12 ri (by decide) hri,
    bv_or_shift_eq_add (k := 12) (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (k := 20) (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (k := 23) (by omega) (by decide) (by omega)]
  unfold w0BgsEdge; congr 1
  rw [Nat.mod_eq_of_lt hri, Nat.mod_eq_of_lt how, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hidx]; ring

private theorem w0BgsMerge_rv64 (ri ow d p : Nat) (hri : ri < 16) (how : ow < 256) (hd : d < 8) (hp : p < 16) :
    ((((BitVec.ofNat 64 ri <<< 8) ||| 16#64) ||| (BitVec.ofNat 64 ow <<< 12)) ||| (BitVec.ofNat 64 d <<< 20)) |||
      (BitVec.ofNat 64 p <<< 23) = w0BgsMerge ri ow d p := by
  rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_or_tag_shl8 16 ri (by decide) hri,
    bv_or_shift_eq_add (k := 12) (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (k := 20) (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (k := 23) (by omega) (by decide) (by omega)]
  unfold w0BgsMerge; congr 1
  rw [Nat.mod_eq_of_lt hri, Nat.mod_eq_of_lt how, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hp]; ring

private theorem w0BgsTopMerge5_rv64 (p : Nat) (hp : p < 64) :
    (BitVec.ofNat 64 p <<< 12) ||| 0x514#64 = w0BgsTopMerge 5 p := by
  rw [BitVec.or_comm, show (0x514#64 : Word) = BitVec.ofNat 64 (20 + 2 ^ 8 * 5) from rfl,
    bv_or_shift_eq_add (k := 12) (by decide) (by decide) (by omega)]
  unfold w0BgsTopMerge; congr 1; rw [Nat.mod_eq_of_lt hp]; ring

private theorem w0BgsTopMerge_rv64 (lvl p : Nat) (hlvl : lvl < 16) (hp : p < 64) :
    ((BitVec.ofNat 64 lvl <<< 8) ||| 20#64) ||| (BitVec.ofNat 64 p <<< 12) = w0BgsTopMerge lvl p := by
  rw [show (20#64 : Word) = BitVec.ofNat 64 20 from rfl, bv_or_tag_shl8 20 lvl (by decide) hlvl,
    bv_or_shift_eq_add (k := 12) (by omega) (by decide) (by omega)]
  unfold w0BgsTopMerge; congr 1; rw [Nat.mod_eq_of_lt hlvl, Nat.mod_eq_of_lt hp]; ring

private theorem bv_ofNat_xor1 (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n ^^^ 1#64 = BitVec.ofNat 64 (n ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt hn, show (1#64 : Word).toNat = 1 from rfl,
    bv_ofNat_toNat_of_lt (Nat.xor_lt_two_pow (n := 64) hn (by decide))]

private theorem bv_ofNat_and1_eq0 (n : Nat) (hn : n < 2 ^ 64) :
    ((BitVec.ofNat 64 n &&& 1#64) == 0#64) = decide (n % 2 = 0) := by
  have h1 : (BitVec.ofNat 64 n &&& 1#64).toNat = n % 2 := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl,
      bv_and_mask_toNat _ 1 (by decide), bv_ofNat_toNat_of_lt hn]; rfl
  by_cases h0 : n % 2 = 0
  · simp only [h0, decide_true, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq; rw [h1, h0]; rfl
  · simp only [h0, decide_false, beq_eq_false_iff_ne]
    intro heq; have := congrArg BitVec.toNat heq; rw [h1] at this; exact h0 this

private theorem bv_succ_add_neg1 (n : Nat) :
    BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := by
  rw [show BitVec.ofNat 64 (n + 1) = BitVec.ofNat 64 n + 1#64 from (bv_ofNat_add n 1).symm,
    BitVec.add_assoc, show (1#64 : Word) + 0xffffffffffffffff#64 = 0#64 from rfl, BitVec.add_zero]

private theorem bv_ofNat_not_slt_zero (n : Nat) (hn : n < 2 ^ 63) :
    (!((BitVec.ofNat 64 n).slt 0#64)) = true := by
  have hslt : (BitVec.ofNat 64 n).slt 0#64 = false := by
    rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond,
      bv_ofNat_toNat_of_lt (by omega), if_pos (by omega), show (0#64 : Word).toInt = 0 from rfl]
    omega
  rw [hslt]; rfl

/-! ### Monadic Ideal `bgsVerifyIdeal` -/

def bgsClimbStepIdeal (tIdx : Word) (ri ow lf d dig : Nat) (sibNode cur : NodeC) (k : Nat) :
    OracleComp HashSpec NodeC := do
  let myIdx := lf / 2 ^ k
  let sibIdx := myIdx ^^^ 1
  let myEnd ← chainIdealC (w0BgsEdge ri ow d myIdx 0) tIdx 28 0 cur (rowCap ri d)
  let sibEnd ← chainIdealC (w0BgsEdge ri ow d sibIdx 0) tIdx 28 (rowCap ri d - dig) sibNode dig
  let p := if myIdx % 2 = 0 then (myEnd, sibEnd) else (sibEnd, myEnd)
  let ans ← qQuery (reqBgsMerge ri ow d (myIdx / 2) tIdx p.1 p.2)
  pure (loNodeC ans)

def bgsClimbLoopIdeal (d : HMsgDecoded) (sig : Sig) (ri : Fin 12) :
    Nat → Nat → NodeC → OracleComp HashSpec NodeC
  | 0, _, cur => pure cur
  | rem + 1, k, cur => do
    let depth := rowDepth ri.val
    let dj := depth - 1 - k
    let nxt ← bgsClimbStepIdeal (BitVec.ofNat 64 d.pos.val) ri.val (bgsOwner d ri).addr
      (bgsRoundLf d ri) dj (bgsRoundDig d ri dj) (bgsRoundEdge sig ri dj) cur k
    bgsClimbLoopIdeal d sig ri rem (k + 1) nxt

def bgsRoundIdeal (d : HMsgDecoded) (sig : Sig) (ri : Fin 12) (childRoot : NodeC) :
    OracleComp HashSpec NodeC :=
  (if rowHasGuard ri.val then
      chainIdealC (w0BgsGuard ri.val (bgsOwner d ri).addr (bgsRoundLf d ri) 0) (BitVec.ofNat 64 d.pos.val) 24
        (rowCap ri.val (rowDepth ri.val) - bgsRoundDig d ri (rowDepth ri.val))
        (bgsRoundGuard sig ri) (bgsRoundDig d ri (rowDepth ri.val))
    else
      pure zeroNodeC) >>= fun gTop =>
  qQuery (reqBgsLeaf ri.val (bgsOwner d ri).addr (bgsRoundLf d ri) (BitVec.ofNat 64 d.pos.val) gTop childRoot) >>= fun leafAns =>
  bgsClimbLoopIdeal d sig ri (rowDepth ri.val) 0 (loNodeC leafAns)

def bgsRoundsIdeal (d : HMsgDecoded) (sig : Sig) :
    Nat → NodeC → OracleComp HashSpec NodeC
  | 0, cur => pure cur
  | rem + 1, cur => do
    if h : rem < 12 then
      let nxt ← bgsRoundIdeal d sig ⟨rem, h⟩ cur
      bgsRoundsIdeal d sig rem nxt
    else pure cur

def bgsTopLoopIdeal (tIdx : Word) (u : Nat) (uPath : Fin 4 → NodeM) :
    Nat → Nat → NodeM → OracleComp HashSpec (BitVec 256)
  | 0, _, _ => pure 0#256
  | 1, k, cur =>
    if hk : k < 4 then
      qQuery (reqBgsTopMerge (3 - k) ((u / 2 ^ (k + 1)) / 2) tIdx
        (if (u / 2 ^ (k + 1)) % 2 = 0 then (cur, uPath ⟨k, hk⟩) else (uPath ⟨k, hk⟩, cur)).1
        (if (u / 2 ^ (k + 1)) % 2 = 0 then (cur, uPath ⟨k, hk⟩) else (uPath ⟨k, hk⟩, cur)).2)
    else pure 0#256
  | rem + 2, k, cur =>
    if hk : k < 4 then
      qQuery (reqBgsTopMerge (3 - k) ((u / 2 ^ (k + 1)) / 2) tIdx
        (if (u / 2 ^ (k + 1)) % 2 = 0 then (cur, uPath ⟨k, hk⟩) else (uPath ⟨k, hk⟩, cur)).1
        (if (u / 2 ^ (k + 1)) % 2 = 0 then (cur, uPath ⟨k, hk⟩) else (uPath ⟨k, hk⟩, cur)).2) >>= fun ans =>
      bgsTopLoopIdeal tIdx u uPath (rem + 1) (k + 1) (loNodeM ans)
    else pure 0#256

def bgsVerifyIdeal (d : HMsgDecoded) (sig : Sig) : OracleComp HashSpec (BitVec 256) :=
  bgsRoundsIdeal d sig 12 zeroNodeC >>= fun leaf0 =>
  qQuery (reqBgsTopMerge5 (d.uInit.val / 2) (BitVec.ofNat 64 d.pos.val)
    (if d.uInit.val % 2 = 0 then (leaf0, sig.uPath0) else (sig.uPath0, leaf0)).1
    (if d.uInit.val % 2 = 0 then (leaf0, sig.uPath0) else (sig.uPath0, leaf0)).2) >>= fun ans5 =>
  bgsTopLoopIdeal (BitVec.ofNat 64 d.pos.val) d.uInit.val sig.uPath 4 0 (loNodeM ans5)

private def bvClimbStepF (h : Hash) (tIdx : Word) (ri ow lf d dig : Nat)
    (sibNode cur : NodeC) (k : Nat) : NodeC :=
  let myIdx := lf / 2 ^ k
  let sibIdx := myIdx ^^^ 1
  let myEnd := bgsEdgeChainF h ri ow d myIdx tIdx 0 cur (rowCap ri d)
  let sibEnd := bgsEdgeChainF h ri ow d sibIdx tIdx (rowCap ri d - dig) sibNode dig
  let p := if myIdx % 2 = 0 then (myEnd, sibEnd) else (sibEnd, myEnd)
  loNodeC (h (reqBgsMerge ri ow d (myIdx / 2) tIdx p.1 p.2))

private theorem bgsClimbGL4C_eq_bv (h : Hash) (tIdx : Word) (ri ow lf : Nat)
    (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (childRoot : NodeC) :
    bgsClimbGL4C h tIdx ri ow lf digs edges childRoot =
      bvClimbStepF h tIdx ri ow lf 0 (digs ⟨0, by decide⟩) (edges ⟨0, by decide⟩)
        (bvClimbStepF h tIdx ri ow lf 1 (digs ⟨1, by decide⟩) (edges ⟨1, by decide⟩)
          (bvClimbStepF h tIdx ri ow lf 2 (digs ⟨2, by decide⟩) (edges ⟨2, by decide⟩)
            (bvClimbStepF h tIdx ri ow lf 3 (digs ⟨3, by decide⟩) (edges ⟨3, by decide⟩)
              (loNodeC (h (reqBgsLeaf ri ow lf tIdx zeroNodeC childRoot))) 0) 1) 2) 3 := by
  unfold bgsClimbGL4C
  extract_lets cur0 cur1 cur2 cur3
  have h1 : cur1 = bvClimbStepF h tIdx ri ow lf 3 (digs ⟨3, by decide⟩) (edges ⟨3, by decide⟩) cur0 0 := rfl
  have h2 : cur2 = bvClimbStepF h tIdx ri ow lf 2 (digs ⟨2, by decide⟩) (edges ⟨2, by decide⟩) cur1 1 := rfl
  have h3 : cur3 = bvClimbStepF h tIdx ri ow lf 1 (digs ⟨1, by decide⟩) (edges ⟨1, by decide⟩) cur2 2 := rfl
  rw [← h1, ← h2, ← h3]; rfl

private theorem bgsClimbG4C_eq_bv (h : Hash) (tIdx : Word) (ow lf : Nat)
    (digs : Fin 5 → Nat) (sig : BgsRoundG4Sig) (childRoot : NodeC) :
    bgsClimbG4C h tIdx ow lf digs sig childRoot =
      bvClimbStepF h tIdx 5 ow lf 0 (digs ⟨0, by decide⟩) (sig.edges ⟨0, by decide⟩)
        (bvClimbStepF h tIdx 5 ow lf 1 (digs ⟨1, by decide⟩) (sig.edges ⟨1, by decide⟩)
          (bvClimbStepF h tIdx 5 ow lf 2 (digs ⟨2, by decide⟩) (sig.edges ⟨2, by decide⟩)
            (bvClimbStepF h tIdx 5 ow lf 3 (digs ⟨3, by decide⟩) (sig.edges ⟨3, by decide⟩)
              (loNodeC (h (reqBgsLeaf 5 ow lf tIdx
                (bgsGuardChainF h 5 ow lf tIdx (capListG 4 - digs ⟨4, by decide⟩) sig.guard (digs ⟨4, by decide⟩))
                childRoot))) 0) 1) 2) 3 := by
  unfold bgsClimbG4C
  extract_lets gTop cur0 cur1 cur2 cur3
  have h1 : cur1 = bvClimbStepF h tIdx 5 ow lf 3 (digs ⟨3, by decide⟩) (sig.edges ⟨3, by decide⟩) cur0 0 := rfl
  have h2 : cur2 = bvClimbStepF h tIdx 5 ow lf 2 (digs ⟨2, by decide⟩) (sig.edges ⟨2, by decide⟩) cur1 1 := rfl
  have h3 : cur3 = bvClimbStepF h tIdx 5 ow lf 1 (digs ⟨1, by decide⟩) (sig.edges ⟨1, by decide⟩) cur2 2 := rfl
  rw [← h1, ← h2, ← h3]; rfl

private theorem bgsClimbG3C_eq_bv (h : Hash) (tIdx : Word) (ow lf : Nat)
    (digs : Fin 4 → Nat) (sig : BgsRoundG3Sig) :
    bgsClimbG3C h tIdx ow lf digs sig =
      bvClimbStepF h tIdx 11 ow lf 0 (digs ⟨0, by decide⟩) (sig.edges ⟨0, by decide⟩)
        (bvClimbStepF h tIdx 11 ow lf 1 (digs ⟨1, by decide⟩) (sig.edges ⟨1, by decide⟩)
          (bvClimbStepF h tIdx 11 ow lf 2 (digs ⟨2, by decide⟩) (sig.edges ⟨2, by decide⟩)
            (loNodeC (h (reqBgsLeaf 11 ow lf tIdx
              (bgsGuardChainF h 11 ow lf tIdx (capListL 3 - digs ⟨3, by decide⟩) sig.guard (digs ⟨3, by decide⟩))
              zeroNodeC))) 0) 1) 2 := by
  unfold bgsClimbG3C
  extract_lets gTop cur0 cur1 cur2
  have h1 : cur1 = bvClimbStepF h tIdx 11 ow lf 2 (digs ⟨2, by decide⟩) (sig.edges ⟨2, by decide⟩) cur0 0 := rfl
  have h2 : cur2 = bvClimbStepF h tIdx 11 ow lf 1 (digs ⟨1, by decide⟩) (sig.edges ⟨1, by decide⟩) cur1 1 := rfl
  rw [← h1, ← h2]; rfl

theorem evalWithAnswerFn_bgsClimbStepIdeal (h : Hash) (tIdx : Word) (ri ow lf d dig : Nat)
    (hd : rowCap ri d ≤ 32) (hdig : dig ≤ rowCap ri d) (sibNode cur : NodeC) (k : Nat) :
    evalWithAnswerFn h (bgsClimbStepIdeal tIdx ri ow lf d dig sibNode cur k) =
      bvClimbStepF h tIdx ri ow lf d dig sibNode cur k := by
  unfold bgsClimbStepIdeal bvClimbStepF
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, evalWithAnswerFn_pure]
  rw [evalWithAnswerFn_chainIdealC_bgsEdge h ri ow d _ tIdx 0 (rowCap ri d) (by omega) cur,
    evalWithAnswerFn_chainIdealC_bgsEdge h ri ow d _ tIdx (rowCap ri d - dig) dig (by omega) sibNode]

private theorem evalWithAnswerFn_bgsClimbLoop4 (h : Hash) (d : HMsgDecoded) (sig : Sig)
    (ri : Fin 12) (hd4 : rowDepth ri.val = 4) (cur : NodeC) :
    evalWithAnswerFn h (bgsClimbLoopIdeal d sig ri 4 0 cur) =
      let tIdx := BitVec.ofNat 64 d.pos.val
      let ow := (bgsOwner d ri).addr
      let lf := bgsRoundLf d ri
      bvClimbStepF h tIdx ri.val ow lf 0 (bgsRoundDig d ri 0) (bgsRoundEdge sig ri 0)
        (bvClimbStepF h tIdx ri.val ow lf 1 (bgsRoundDig d ri 1) (bgsRoundEdge sig ri 1)
          (bvClimbStepF h tIdx ri.val ow lf 2 (bgsRoundDig d ri 2) (bgsRoundEdge sig ri 2)
            (bvClimbStepF h tIdx ri.val ow lf 3 (bgsRoundDig d ri 3) (bgsRoundEdge sig ri 3)
              cur 0) 1) 2) 3 := by
  have hstep := fun (j : Nat) (hj : j < 4) (c : NodeC) (k : Nat) =>
    evalWithAnswerFn_bgsClimbStepIdeal h (BitVec.ofNat 64 d.pos.val) ri.val (bgsOwner d ri).addr (bgsRoundLf d ri) j
      (bgsRoundDig d ri j) (by have := rowCap_le_16 ri j; omega)
      (bgsRoundDig_le d ri j (by rw [hd4]; split <;> omega)) (bgsRoundEdge sig ri j) c k
  simp only [bgsClimbLoopIdeal, evalWithAnswerFn_bind, evalWithAnswerFn_pure, hd4, Nat.reduceSub, Nat.reduceAdd,
    hstep 3 (by decide), hstep 2 (by decide), hstep 1 (by decide), hstep 0 (by decide)]

private theorem evalWithAnswerFn_bgsClimbLoop3 (h : Hash) (d : HMsgDecoded) (sig : Sig) (cur : NodeC) :
    evalWithAnswerFn h (bgsClimbLoopIdeal d sig ⟨11, by decide⟩ 3 0 cur) =
      let tIdx := BitVec.ofNat 64 d.pos.val
      let ow := (bgsOwner d ⟨11, by decide⟩).addr
      let lf := d.edge11.val
      bvClimbStepF h tIdx 11 ow lf 0 (bgsRoundDig d ⟨11, by decide⟩ 0) (bgsRoundEdge sig ⟨11, by decide⟩ 0)
        (bvClimbStepF h tIdx 11 ow lf 1 (bgsRoundDig d ⟨11, by decide⟩ 1) (bgsRoundEdge sig ⟨11, by decide⟩ 1)
          (bvClimbStepF h tIdx 11 ow lf 2 (bgsRoundDig d ⟨11, by decide⟩ 2) (bgsRoundEdge sig ⟨11, by decide⟩ 2)
            cur 0) 1) 2 := by
  have hstep := fun (j : Nat) (hj : j < 3) (c : NodeC) (k : Nat) =>
    evalWithAnswerFn_bgsClimbStepIdeal h (BitVec.ofNat 64 d.pos.val) 11 (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val j
      (bgsRoundDig d ⟨11, by decide⟩ j) (by have := rowCap_le_16 ⟨11, by decide⟩ j; dsimp only at this; omega)
      (bgsRoundDig_le d ⟨11, by decide⟩ j (by simp [rowHasGuard, rowDepth]; omega)) (bgsRoundEdge sig ⟨11, by decide⟩ j) c k
  simp only [bgsClimbLoopIdeal, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    show rowDepth 11 = 3 from rfl, show bgsRoundLf d ⟨11, by decide⟩ = d.edge11.val from rfl,
    Nat.reduceSub, Nat.reduceAdd,
    hstep 2 (by decide), hstep 1 (by decide), hstep 0 (by decide)]

private theorem evalWithAnswerFn_bgsRoundIdeal_0 (h : Hash) (d : HMsgDecoded) (sig : Sig) (cur : NodeC) :
    evalWithAnswerFn h (bgsRoundIdeal d sig ⟨0, by decide⟩ cur) =
      bgsClimbGL4C h (BitVec.ofNat 64 d.pos.val) 0 d.uInit.val (d.edges11 ⟨0, by decide⟩).val (r0Digit d.rk0) sig.bgs0 cur := by
  have how0 : (bgsOwner d ⟨0, by decide⟩).addr = d.uInit.val := by rw [bgsOwner_zero, initOwner_addr]
  have hlf0 : bgsRoundLf d ⟨0, by decide⟩ = (d.edges11 ⟨0, by decide⟩).val := rfl
  rw [bgsClimbGL4C_eq_bv]; unfold bgsRoundIdeal
  simp only [show rowHasGuard 0 = false from rfl, show rowDepth 0 = 4 from rfl,
    Bool.false_eq_true, ↓reduceIte,
    evalWithAnswerFn_bind, evalWithAnswerFn_pure, evalWithAnswerFn_qQuery,
    evalWithAnswerFn_bgsClimbLoop4 h d sig ⟨0, by decide⟩ rfl,
    bgsRoundDig_0 d 3 (by decide), bgsRoundDig_0 d 2 (by decide),
    bgsRoundDig_0 d 1 (by decide), bgsRoundDig_0 d 0 (by decide),
    bgsRoundEdge_0 sig 3 (by decide), bgsRoundEdge_0 sig 2 (by decide),
    bgsRoundEdge_0 sig 1 (by decide), bgsRoundEdge_0 sig 0 (by decide),
    hlf0, how0]

private theorem evalWithAnswerFn_bgsRoundIdeal_hi (h : Hash) (d : HMsgDecoded) (sig : Sig)
    (r : Fin 4) (cur : NodeC) :
    let ri : Fin 12 := ⟨r.val + 1, by omega⟩
    evalWithAnswerFn h (bgsRoundIdeal d sig ri cur) =
      bgsClimbGL4C h (BitVec.ofNat 64 d.pos.val) (r.val + 1) (bgsOwner d ri).addr (d.edges11 ⟨r.val + 1, by omega⟩).val
        (rglDigit (d.rkGL ⟨r.val, by omega⟩)) (sig.bgsHi r) cur := by
  intro ri
  have h0 : ri.val ≠ 0 := by dsimp [ri]; omega
  have h5 : ri.val ≠ 5 := by dsimp [ri]; omega
  have h11 : ri.val ≠ 11 := by dsimp [ri]; omega
  have hlt5 : ri.val < 5 := by dsimp [ri]; omega
  have hlt11 : ri.val < 11 := by dsimp [ri]; omega
  have hge1 : 1 ≤ ri.val := by dsimp [ri]; omega
  have hgF : rowHasGuard ri.val = false := by simp [rowHasGuard, h5, h11]
  have hd4 : rowDepth ri.val = 4 := by simp [rowDepth, h11]
  have hgl_idx : (⟨glRankIdx ri.val, by unfold glRankIdx; have := ri.isLt; split <;> omega⟩ : Fin 9) = ⟨r.val, by omega⟩ := by
    apply Fin.ext; simp [glRankIdx, hlt5, ri]
  have hr_eq : (⟨ri.val - 1, by omega⟩ : Fin 4) = r := by apply Fin.ext; simp [ri]
  have hlf : bgsRoundLf d ri = (d.edges11 ⟨r.val + 1, by omega⟩).val := by unfold bgsRoundLf; rw [dif_pos hlt11]
  rw [bgsClimbGL4C_eq_bv]; unfold bgsRoundIdeal
  simp only [hgF, hd4, Bool.false_eq_true, ↓reduceIte,
    evalWithAnswerFn_bind, evalWithAnswerFn_pure, evalWithAnswerFn_qQuery,
    evalWithAnswerFn_bgsClimbLoop4 h d sig ri hd4,
    bgsRoundDig_gl d ri h0 h5 h11 3 (by decide), bgsRoundDig_gl d ri h0 h5 h11 2 (by decide),
    bgsRoundDig_gl d ri h0 h5 h11 1 (by decide), bgsRoundDig_gl d ri h0 h5 h11 0 (by decide),
    hgl_idx,
    bgsRoundEdge_hi sig ri hge1 hlt5 3 (by decide), bgsRoundEdge_hi sig ri hge1 hlt5 2 (by decide),
    bgsRoundEdge_hi sig ri hge1 hlt5 1 (by decide), bgsRoundEdge_hi sig ri hge1 hlt5 0 (by decide),
    hr_eq, hlf]; rfl

private theorem evalWithAnswerFn_bgsRoundIdeal_5 (h : Hash) (d : HMsgDecoded) (sig : Sig) (cur : NodeC) :
    evalWithAnswerFn h (bgsRoundIdeal d sig ⟨5, by decide⟩ cur) =
      bgsClimbG4C h (BitVec.ofNat 64 d.pos.val) (bgsOwner d ⟨5, by decide⟩).addr (d.edges11 ⟨5, by decide⟩).val
        (rgDigit d.rkG5) sig.bgs5 cur := by
  have hg5 : rgDigit d.rkG5 ⟨4, by decide⟩ ≤ capListG 4 := by
    have := rgDigit_le d.rkG5 ⟨4, by decide⟩; simpa [capListG, rgCaps] using this
  have hcap5 : rowCap 5 4 = capListG 4 := rfl
  have hcap5_val : capListG 4 = 7 := rfl
  have hlf5 : bgsRoundLf d ⟨5, by decide⟩ = (d.edges11 ⟨5, by decide⟩).val := rfl
  have hgd5 : bgsRoundGuard sig ⟨5, by decide⟩ = sig.bgs5.guard := rfl
  rw [bgsClimbG4C_eq_bv]; unfold bgsRoundIdeal
  simp only [show rowHasGuard 5 = true from rfl, show rowDepth 5 = 4 from rfl, ↓reduceIte,
    evalWithAnswerFn_bind, evalWithAnswerFn_pure, evalWithAnswerFn_qQuery,
    bgsRoundDig_5 d 4 (by decide), hcap5, hlf5, hgd5,
    evalWithAnswerFn_chainIdealC_bgsGuard h 5 (bgsOwner d ⟨5, by decide⟩).addr (d.edges11 ⟨5, by decide⟩).val
      (BitVec.ofNat 64 d.pos.val) (capListG 4 - rgDigit d.rkG5 ⟨4, by decide⟩) (rgDigit d.rkG5 ⟨4, by decide⟩)
      (by omega) sig.bgs5.guard,
    evalWithAnswerFn_bgsClimbLoop4 h d sig ⟨5, by decide⟩ rfl,
    bgsRoundDig_5 d 3 (by decide), bgsRoundDig_5 d 2 (by decide),
    bgsRoundDig_5 d 1 (by decide), bgsRoundDig_5 d 0 (by decide),
    bgsRoundEdge_5 sig 3 (by decide), bgsRoundEdge_5 sig 2 (by decide),
    bgsRoundEdge_5 sig 1 (by decide), bgsRoundEdge_5 sig 0 (by decide)]

private theorem evalWithAnswerFn_bgsRoundIdeal_lo (h : Hash) (d : HMsgDecoded) (sig : Sig)
    (r : Fin 5) (cur : NodeC) :
    let ri : Fin 12 := ⟨r.val + 6, by omega⟩
    evalWithAnswerFn h (bgsRoundIdeal d sig ri cur) =
      bgsClimbGL4C h (BitVec.ofNat 64 d.pos.val) (r.val + 6) (bgsOwner d ri).addr (d.edges11 ⟨r.val + 6, by omega⟩).val
        (rglDigit (d.rkGL ⟨4 + r.val, by omega⟩)) (sig.bgsLo r) cur := by
  intro ri
  have h0 : ri.val ≠ 0 := by dsimp [ri]; omega
  have h5 : ri.val ≠ 5 := by dsimp [ri]; omega
  have h11 : ri.val ≠ 11 := by dsimp [ri]; omega
  have hge6 : 6 ≤ ri.val := by dsimp [ri]; omega
  have hlt11 : ri.val < 11 := by dsimp [ri]; omega
  have hnot5 : ¬ ri.val < 5 := by dsimp [ri]; omega
  have hgF : rowHasGuard ri.val = false := by simp [rowHasGuard, h5, h11]
  have hd4 : rowDepth ri.val = 4 := by simp [rowDepth, h11]
  have hgl_idx : (⟨glRankIdx ri.val, by unfold glRankIdx; have := ri.isLt; split <;> omega⟩ : Fin 9) = ⟨4 + r.val, by omega⟩ := by
    apply Fin.ext; simp [glRankIdx, hnot5, ri]; omega
  have hr_eq : (⟨ri.val - 6, by omega⟩ : Fin 5) = r := by apply Fin.ext; simp [ri]
  have hlf : bgsRoundLf d ri = (d.edges11 ⟨r.val + 6, by omega⟩).val := by unfold bgsRoundLf; rw [dif_pos hlt11]
  rw [bgsClimbGL4C_eq_bv]; unfold bgsRoundIdeal
  simp only [hgF, hd4, Bool.false_eq_true, ↓reduceIte,
    evalWithAnswerFn_bind, evalWithAnswerFn_pure, evalWithAnswerFn_qQuery,
    evalWithAnswerFn_bgsClimbLoop4 h d sig ri hd4,
    bgsRoundDig_gl d ri h0 h5 h11 3 (by decide), bgsRoundDig_gl d ri h0 h5 h11 2 (by decide),
    bgsRoundDig_gl d ri h0 h5 h11 1 (by decide), bgsRoundDig_gl d ri h0 h5 h11 0 (by decide),
    hgl_idx,
    bgsRoundEdge_lo sig ri hge6 hlt11 3 (by decide), bgsRoundEdge_lo sig ri hge6 hlt11 2 (by decide),
    bgsRoundEdge_lo sig ri hge6 hlt11 1 (by decide), bgsRoundEdge_lo sig ri hge6 hlt11 0 (by decide),
    hr_eq, hlf]; rfl

private theorem evalWithAnswerFn_bgsRoundIdeal_11 (h : Hash) (d : HMsgDecoded) (sig : Sig) :
    evalWithAnswerFn h (bgsRoundIdeal d sig ⟨11, by decide⟩ zeroNodeC) =
      bgsClimbG3C h (BitVec.ofNat 64 d.pos.val) (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val (rlDigit d.rkL) sig.bgsL := by
  have hg11 : rlDigit d.rkL ⟨3, by decide⟩ ≤ capListL 3 := by
    have := rlDigit_le d.rkL ⟨3, by decide⟩; simpa [capListL, rlCaps] using this
  have hcap11 : rowCap 11 3 = capListL 3 := rfl
  have hcap11_val : capListL 3 = 14 := rfl
  have hlf11 : bgsRoundLf d ⟨11, by decide⟩ = d.edge11.val := rfl
  have hgd11 : bgsRoundGuard sig ⟨11, by decide⟩ = sig.bgsL.guard := rfl
  rw [bgsClimbG3C_eq_bv]; unfold bgsRoundIdeal
  simp only [show rowHasGuard 11 = true from rfl, show rowDepth 11 = 3 from rfl, ↓reduceIte,
    evalWithAnswerFn_bind, evalWithAnswerFn_pure, evalWithAnswerFn_qQuery,
    bgsRoundDig_11 d 3 (by decide), hcap11, hlf11, hgd11,
    evalWithAnswerFn_chainIdealC_bgsGuard h 11 (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val
      (BitVec.ofNat 64 d.pos.val) (capListL 3 - rlDigit d.rkL ⟨3, by decide⟩) (rlDigit d.rkL ⟨3, by decide⟩)
      (by omega) sig.bgsL.guard,
    evalWithAnswerFn_bgsClimbLoop3 h d sig,
    bgsRoundDig_11 d 2 (by decide), bgsRoundDig_11 d 1 (by decide), bgsRoundDig_11 d 0 (by decide),
    bgsRoundEdge_11 sig 2 (by decide), bgsRoundEdge_11 sig 1 (by decide), bgsRoundEdge_11 sig 0 (by decide)]

private def bvTopStepF (h : Hash) (tIdx : Word) (u : Nat) (uPath : Fin 4 → NodeM)
    (k : Fin 3) (cur : NodeM) : NodeM :=
  let idx := u / 2 ^ (k.val + 1)
  let p := if idx % 2 = 0 then (cur, uPath ⟨k.val, by omega⟩) else (uPath ⟨k.val, by omega⟩, cur)
  loNodeM (h (reqBgsTopMerge (3 - k.val) (idx / 2) tIdx p.1 p.2))

theorem evalWithAnswerFn_bgsVerifyIdeal (h : Hash) (d : HMsgDecoded) (sig : Sig) :
    evalWithAnswerFn h (bgsVerifyIdeal d sig) =
      bgsVerifyF h d sig.uPath0 sig.uPath sig.bgs0 sig.bgsHi sig.bgs5 sig.bgsLo sig.bgsL := by
  have hstep : ∀ (rem : Nat) (hrem : rem < 12) (cur : NodeC),
      evalWithAnswerFn h (bgsRoundsIdeal d sig (rem + 1) cur) =
        evalWithAnswerFn h (bgsRoundsIdeal d sig rem (evalWithAnswerFn h (bgsRoundIdeal d sig ⟨rem, hrem⟩ cur))) := by
    intro rem hrem cur; conv_lhs => rw [bgsRoundsIdeal]
    rw [dif_pos hrem, evalWithAnswerFn_bind]
  have htopStep : ∀ (r k : Nat) (hk : k < 3) (cur : NodeM),
      evalWithAnswerFn h (bgsTopLoopIdeal (BitVec.ofNat 64 d.pos.val) d.uInit.val sig.uPath (r + 2) k cur) =
        evalWithAnswerFn h (bgsTopLoopIdeal (BitVec.ofNat 64 d.pos.val) d.uInit.val sig.uPath (r + 1) (k + 1)
          (bvTopStepF h (BitVec.ofNat 64 d.pos.val) d.uInit.val sig.uPath ⟨k, hk⟩ cur)) := by
    intro r k hk cur
    conv_lhs => rw [bgsTopLoopIdeal]
    rw [dif_pos (by omega : k < 4), evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
    rfl
  have htop : ∀ leaf0,
      evalWithAnswerFn h (
        qQuery (reqBgsTopMerge5 (d.uInit.val / 2) (BitVec.ofNat 64 d.pos.val)
          (if d.uInit.val % 2 = 0 then (leaf0, sig.uPath0) else (sig.uPath0, leaf0)).1
          (if d.uInit.val % 2 = 0 then (leaf0, sig.uPath0) else (sig.uPath0, leaf0)).2) >>= fun ans5 =>
        bgsTopLoopIdeal (BitVec.ofNat 64 d.pos.val) d.uInit.val sig.uPath 4 0 (loNodeM ans5)) =
      bgsVerifyTopClimbF h (BitVec.ofNat 64 d.pos.val) d.uInit.val sig.uPath0 sig.uPath leaf0 := by
    intro leaf0
    have hu32 : d.uInit.val / 16 / 2 = 0 := by have := d.uInit.isLt; unfold BGS_U at this; omega
    unfold bgsVerifyTopClimbF
    extract_lets p0 c0 step c1 c2 c3 idx4 p4
    have hc1 : c1 = bvTopStepF h (BitVec.ofNat 64 d.pos.val) d.uInit.val sig.uPath ⟨0, by decide⟩ c0 := rfl
    have hc2 : c2 = bvTopStepF h (BitVec.ofNat 64 d.pos.val) d.uInit.val sig.uPath ⟨1, by decide⟩ c1 := rfl
    have hc3 : c3 = bvTopStepF h (BitVec.ofNat 64 d.pos.val) d.uInit.val sig.uPath ⟨2, by decide⟩ c2 := rfl
    have hp4 : p4 = (if d.uInit.val / 2 ^ (3 + 1) % 2 = 0 then (c3, sig.uPath ⟨3, by decide⟩) else (sig.uPath ⟨3, by decide⟩, c3)) := rfl
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
    change evalWithAnswerFn h (bgsTopLoopIdeal (BitVec.ofNat 64 d.pos.val) d.uInit.val sig.uPath 4 0 c0) =
      h (reqBgsTopMerge 0 0 (BitVec.ofNat 64 d.pos.val) p4.1 p4.2)
    clear_value c0 c1 c2 c3 p4
    rw [htopStep 2 0 (by decide) c0, ← hc1,
      htopStep 1 1 (by decide) c1, ← hc2,
      htopStep 0 2 (by decide) c2, ← hc3]
    rw [bgsTopLoopIdeal, dif_pos (by decide : 3 < 4), evalWithAnswerFn_qQuery, ← hp4]
    change h (reqBgsTopMerge 0 (d.uInit.val / 16 / 2) (BitVec.ofNat 64 d.pos.val) p4.1 p4.2) = _
    exact congrArg (fun x => h (reqBgsTopMerge 0 x (BitVec.ofNat 64 d.pos.val) p4.1 p4.2)) hu32
  unfold bgsVerifyIdeal bgsVerifyF
  extract_lets tIdx c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 leaf0
  rw [evalWithAnswerFn_bind]
  have hr11 : evalWithAnswerFn h (bgsRoundIdeal d sig ⟨11, by decide⟩ zeroNodeC) = c11 :=
    evalWithAnswerFn_bgsRoundIdeal_11 h d sig
  have hr10 : evalWithAnswerFn h (bgsRoundIdeal d sig ⟨10, by decide⟩ c11) = c10 :=
    evalWithAnswerFn_bgsRoundIdeal_lo h d sig ⟨4, by decide⟩ c11
  have hr9 : evalWithAnswerFn h (bgsRoundIdeal d sig ⟨9, by decide⟩ c10) = c9 :=
    evalWithAnswerFn_bgsRoundIdeal_lo h d sig ⟨3, by decide⟩ c10
  have hr8 : evalWithAnswerFn h (bgsRoundIdeal d sig ⟨8, by decide⟩ c9) = c8 :=
    evalWithAnswerFn_bgsRoundIdeal_lo h d sig ⟨2, by decide⟩ c9
  have hr7 : evalWithAnswerFn h (bgsRoundIdeal d sig ⟨7, by decide⟩ c8) = c7 :=
    evalWithAnswerFn_bgsRoundIdeal_lo h d sig ⟨1, by decide⟩ c8
  have hr6 : evalWithAnswerFn h (bgsRoundIdeal d sig ⟨6, by decide⟩ c7) = c6 :=
    evalWithAnswerFn_bgsRoundIdeal_lo h d sig ⟨0, by decide⟩ c7
  have hr5 : evalWithAnswerFn h (bgsRoundIdeal d sig ⟨5, by decide⟩ c6) = c5 :=
    evalWithAnswerFn_bgsRoundIdeal_5 h d sig c6
  have hr4 : evalWithAnswerFn h (bgsRoundIdeal d sig ⟨4, by decide⟩ c5) = c4 :=
    evalWithAnswerFn_bgsRoundIdeal_hi h d sig ⟨3, by decide⟩ c5
  have hr3 : evalWithAnswerFn h (bgsRoundIdeal d sig ⟨3, by decide⟩ c4) = c3 :=
    evalWithAnswerFn_bgsRoundIdeal_hi h d sig ⟨2, by decide⟩ c4
  have hr2 : evalWithAnswerFn h (bgsRoundIdeal d sig ⟨2, by decide⟩ c3) = c2 :=
    evalWithAnswerFn_bgsRoundIdeal_hi h d sig ⟨1, by decide⟩ c3
  have hr1 : evalWithAnswerFn h (bgsRoundIdeal d sig ⟨1, by decide⟩ c2) = c1 :=
    evalWithAnswerFn_bgsRoundIdeal_hi h d sig ⟨0, by decide⟩ c2
  have hr0 : evalWithAnswerFn h (bgsRoundIdeal d sig ⟨0, by decide⟩ c1) = leaf0 :=
    evalWithAnswerFn_bgsRoundIdeal_0 h d sig c1
  clear_value c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 leaf0
  rw [hstep 11 (by decide), hr11, hstep 10 (by decide), hr10, hstep 9 (by decide), hr9,
    hstep 8 (by decide), hr8, hstep 7 (by decide), hr7, hstep 6 (by decide), hr6,
    hstep 5 (by decide), hr5, hstep 4 (by decide), hr4, hstep 3 (by decide), hr3,
    hstep 2 (by decide), hr2, hstep 1 (by decide), hr1, hstep 0 (by decide), hr0]
  simp only [bgsRoundsIdeal, evalWithAnswerFn_pure]
  exact htop leaf0

private theorem hashCalls_chainIdealC (h : Hash) (w0 ta : Word) (sh st : Nat) (node : NodeC) (steps : Nat) :
    Spec.hashCalls h (chainIdealC w0 ta sh st node steps) = steps := by
  induction steps generalizing st node with
  | zero => simp [chainIdealC]
  | succ k ih =>
    simp only [chainIdealC, hashCalls_bind, hashCalls_qQuery, ih]; omega

private theorem hashCalls_bgsClimbStep (h : Hash) (tIdx : Word) (ri ow lf d dig : Nat)
    (sibNode cur : NodeC) (k : Nat) :
    Spec.hashCalls h (bgsClimbStepIdeal tIdx ri ow lf d dig sibNode cur k) = rowCap ri d + dig + 1 := by
  unfold bgsClimbStepIdeal
  rw [hashCalls_bind, hashCalls_chainIdealC, hashCalls_bind, hashCalls_chainIdealC,
    hashCalls_bind, hashCalls_qQuery, hashCalls_pure]
  omega

private theorem hashCalls_bgsClimbLoop (h : Hash) (d : HMsgDecoded) (sig : Sig) (ri : Fin 12) :
    ∀ rem k cur, Spec.hashCalls h (bgsClimbLoopIdeal d sig ri rem k cur) =
      ∑ j : Fin rem, (rowCap ri.val (rowDepth ri.val - 1 - (k + j.val)) +
        bgsRoundDig d ri (rowDepth ri.val - 1 - (k + j.val)) + 1) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsClimbLoopIdeal]
  | succ r ih =>
    intro k cur
    rw [bgsClimbLoopIdeal, hashCalls_bind, hashCalls_bgsClimbStep, ih (k + 1) _, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    congr 1; apply Finset.sum_congr rfl; intro j _
    congr 2 <;> congr 1 <;> omega

private theorem hashCalls_bgsRound (h : Hash) (d : HMsgDecoded) (sig : Sig) (ri : Fin 12) (cur : NodeC) :
    Spec.hashCalls h (bgsRoundIdeal d sig ri cur) = bgsRoundCalls ri.val := by
  unfold bgsRoundIdeal
  rw [hashCalls_bind, hashCalls_bind, hashCalls_qQuery, hashCalls_bgsClimbLoop]
  have htot := bgsRound_total_calls d ri
  have hsum : (∑ j : Fin (rowDepth ri.val),
      (rowCap ri.val (rowDepth ri.val - 1 - (0 + j.val)) +
        bgsRoundDig d ri (rowDepth ri.val - 1 - (0 + j.val)) + 1)) =
      ∑ k : Fin (rowDepth ri.val),
        (rowCap ri.val (rowDepth ri.val - 1 - k.val) + bgsRoundDig d ri (rowDepth ri.val - 1 - k.val) + 1) := by
    simp only [Nat.zero_add]
  rw [hsum]
  by_cases hg : rowHasGuard ri.val = true
  · rw [if_pos hg, hashCalls_chainIdealC]; simp only [hg, ↓reduceIte] at htot; omega
  · rw [if_neg hg, hashCalls_pure]; simp only [hg, Bool.false_eq_true, ↓reduceIte] at htot; omega

private theorem hashCalls_bgsRounds (h : Hash) (d : HMsgDecoded) (sig : Sig) :
    ∀ rem (_hle : rem ≤ 12) cur, Spec.hashCalls h (bgsRoundsIdeal d sig rem cur) = bgsRoundsSumCalls rem := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsRoundsIdeal, bgsRoundsSumCalls]
  | succ r ih =>
    intro hle cur
    have hr12 : r < 12 := by omega
    rw [bgsRoundsIdeal, dif_pos hr12, hashCalls_bind, hashCalls_bgsRound, ih (by omega) _, bgsRoundsSumCalls]

private theorem hashCalls_bgsTopLoop (h : Hash) (tIdx : Word) (u : Nat) (uPath : Fin 4 → NodeM) :
    ∀ rem k (_hkr : k + rem = 4) (_hpos : 0 < rem) cur,
      Spec.hashCalls h (bgsTopLoopIdeal tIdx u uPath rem k cur) = rem := by
  intro rem
  induction rem with
  | zero => intro _ _ h0 _; omega
  | succ m ih =>
    intro k hkr _ cur
    have hk4 : k < 4 := by omega
    cases m with
    | zero => rw [bgsTopLoopIdeal, dif_pos hk4, hashCalls_qQuery]
    | succ m' => rw [bgsTopLoopIdeal, dif_pos hk4, hashCalls_bind, hashCalls_qQuery, ih (k + 1) (by omega) (by omega) _]; omega

theorem hashCalls_bgsVerifyIdeal (h : Hash) (d : HMsgDecoded) (sig : Sig) :
    Spec.hashCalls h (bgsVerifyIdeal d sig) = 528 := by
  unfold bgsVerifyIdeal
  rw [hashCalls_bind, hashCalls_bgsRounds h d sig 12 le_rfl zeroNodeC, bgsRoundsSumCalls_12,
    hashCalls_bind, hashCalls_qQuery, hashCalls_bgsTopLoop h _ _ _ 4 0 (by decide) (by decide) _]

private theorem allQueriesBounded_qQuery {q : Query} (hq : q.1 < 6) :
    AllQueriesBounded (qQuery q) := ⟨hq, fun _ => trivial⟩

private theorem bgsClimbStepIdeal_bounded (tIdx : Word) (ri ow lf d dig : Nat) (sibNode cur : NodeC) (k : Nat) :
    AllQueriesBounded (bgsClimbStepIdeal tIdx ri ow lf d dig sibNode cur k) := by
  unfold bgsClimbStepIdeal
  exact allQueriesBounded_bind (chainIdealC_bounded _ _ _ _ _ _) fun _ =>
    allQueriesBounded_bind (chainIdealC_bounded _ _ _ _ _ _) fun _ =>
      allQueriesBounded_bind (allQueriesBounded_qQuery (by simp [reqBgsMerge, qBlock1])) fun _ => trivial

private theorem bgsClimbLoopIdeal_bounded (d : HMsgDecoded) (sig : Sig) (ri : Fin 12) :
    ∀ rem k cur, AllQueriesBounded (bgsClimbLoopIdeal d sig ri rem k cur) := by
  intro rem
  induction rem with
  | zero => intro _ _; exact trivial
  | succ r ih =>
    intro k cur
    exact allQueriesBounded_bind (bgsClimbStepIdeal_bounded _ _ _ _ _ _ _ _ _) fun _ => ih (k + 1) _

private theorem bgsRoundsIdeal_bounded (d : HMsgDecoded) (sig : Sig) :
    ∀ rem cur, AllQueriesBounded (bgsRoundsIdeal d sig rem cur) := by
  intro rem
  induction rem with
  | zero => intro _; exact trivial
  | succ r ih =>
    intro cur
    rw [bgsRoundsIdeal]
    split
    · refine allQueriesBounded_bind ?_ (fun _ => ih _)
      unfold bgsRoundIdeal
      refine allQueriesBounded_bind ?_ (fun _ =>
        allQueriesBounded_bind (allQueriesBounded_qQuery (by simp [reqBgsLeaf, qBlock1])) fun _ =>
          bgsClimbLoopIdeal_bounded d sig _ _ 0 _)
      split
      · exact chainIdealC_bounded _ _ _ _ _ _
      · exact trivial
    · exact trivial

private theorem bgsTopLoopIdeal_bounded (tIdx : Word) (u : Nat) (uPath : Fin 4 → NodeM) :
    ∀ rem k cur, AllQueriesBounded (bgsTopLoopIdeal tIdx u uPath rem k cur) := by
  intro rem
  induction rem with
  | zero => intro _ _; exact trivial
  | succ r ih =>
    cases r with
    | zero =>
      intro k cur; rw [bgsTopLoopIdeal]
      split
      · exact allQueriesBounded_qQuery (by simp [reqBgsTopMerge, qBlock1])
      · exact trivial
    | succ r' =>
      intro k cur; rw [bgsTopLoopIdeal]
      split
      · exact allQueriesBounded_bind (allQueriesBounded_qQuery (by simp [reqBgsTopMerge, qBlock1])) fun _ => ih (k + 1) _
      · exact trivial

private theorem bgsRoundIdeal_eq (d : HMsgDecoded) (sig : Sig) (ri : Fin 12) (childRoot : NodeC) :
    bgsRoundIdeal d sig ri childRoot =
      ((if rowHasGuard ri.val = true then
          chainIdealC (w0BgsGuard ri.val (bgsOwner d ri).addr (bgsRoundLf d ri) 0)
            (BitVec.ofNat 64 d.pos.val) 24
            (rowCap ri.val (rowDepth ri.val) - bgsRoundDig d ri (rowDepth ri.val))
            (bgsRoundGuard sig ri) (bgsRoundDig d ri (rowDepth ri.val))
        else pure zeroNodeC) >>= fun gTop =>
      qQuery (reqBgsLeaf ri.val (bgsOwner d ri).addr (bgsRoundLf d ri) (BitVec.ofNat 64 d.pos.val) gTop childRoot) >>= fun leafAns =>
      bgsClimbLoopIdeal d sig ri (rowDepth ri.val) 0 (loNodeC leafAns)) := rfl

private theorem bgsVerifyIdeal_eq (d : HMsgDecoded) (sig : Sig) :
    bgsVerifyIdeal d sig =
      (bgsRoundsIdeal d sig 12 zeroNodeC >>= fun leaf0 =>
      qQuery (reqBgsTopMerge5 (d.uInit.val / 2) (BitVec.ofNat 64 d.pos.val)
        (if d.uInit.val % 2 = 0 then (leaf0, sig.uPath0) else (sig.uPath0, leaf0)).1
        (if d.uInit.val % 2 = 0 then (leaf0, sig.uPath0) else (sig.uPath0, leaf0)).2) >>= fun ans5 =>
      bgsTopLoopIdeal (BitVec.ofNat 64 d.pos.val) d.uInit.val sig.uPath 4 0 (loNodeM ans5)) := rfl

attribute [irreducible] bgsRoundIdeal bgsVerifyIdeal

private theorem bgsVerifyIdeal_bounded_aux (d : HMsgDecoded) (sig : Sig)
    (p : OracleComp HashSpec NodeC) (hp : AllQueriesBounded p) :
    AllQueriesBounded (p >>= fun leaf0 =>
      qQuery (reqBgsTopMerge5 (d.uInit.val / 2) (BitVec.ofNat 64 d.pos.val)
        (if d.uInit.val % 2 = 0 then (leaf0, sig.uPath0) else (sig.uPath0, leaf0)).1
        (if d.uInit.val % 2 = 0 then (leaf0, sig.uPath0) else (sig.uPath0, leaf0)).2) >>= fun ans5 =>
      bgsTopLoopIdeal (BitVec.ofNat 64 d.pos.val) d.uInit.val sig.uPath 4 0 (loNodeM ans5)) :=
  allQueriesBounded_bind hp fun leaf0 =>
    allQueriesBounded_bind (allQueriesBounded_qQuery (by unfold reqBgsTopMerge5 qBlock1; dsimp only; decide)) fun ans5 =>
      bgsTopLoopIdeal_bounded (BitVec.ofNat 64 d.pos.val) d.uInit.val sig.uPath 4 0 (loNodeM ans5)

private theorem allQ_cast {α : Type} {p q : OracleComp HashSpec α} (h : p = q) (hq : AllQueriesBounded q) :
    AllQueriesBounded p := h ▸ hq

theorem bgsVerifyIdeal_bounded (d : HMsgDecoded) (sig : Sig) :
    AllQueriesBounded (bgsVerifyIdeal d sig) :=
  allQ_cast (bgsVerifyIdeal_eq d sig)
    (bgsVerifyIdeal_bounded_aux d sig (bgsRoundsIdeal d sig 12 zeroNodeC) (bgsRoundsIdeal_bounded d sig 12 zeroNodeC))

private theorem SimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

private theorem SimRun.bind_pure {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (f : α → β) (h : SimRun image s ideal m P) :
    SimRun image s (ideal >>= fun a => pure (f a)) m (fun t b c => ∃ a, P t a c ∧ b = f a) := by
  simpa only [← map_eq_pure_bind] using h.map f

/-! ### Section 2: Symbolic Basic Blocks of `VF_CODE_bgs_verify` (`0x1a60#64`, 304 insns) -/

private theorem bvSub (off len : Nat) (blk : List (BitVec 32))
    (hblk : blk = (VF_CODE_bgs_verify.drop off).take len) (hlen : off + len ≤ VF_CODE_bgs_verify.length) :
    CodeAt verifyImage (VF_BV_BASE + BitVec.ofNat 64 (4 * off)) blk := by
  rw [hblk]; exact CodeAt.sub codeAt_VF_bgs_verify off len hlen

private def bvBlkProlSave : List (BitVec 32) := (VF_CODE_bgs_verify.drop 0).take 14
private def bvBlkProlInit : List (BitVec 32) := (VF_CODE_bgs_verify.drop 14).take 7
private def bvBlkRHdr : List (BitVec 32) := (VF_CODE_bgs_verify.drop 21).take 13
private def bvBlkR0 : List (BitVec 32) := (VF_CODE_bgs_verify.drop 34).take 3
private def bvBlkChk5 : List (BitVec 32) := (VF_CODE_bgs_verify.drop 37).take 2
private def bvBlkR5 : List (BitVec 32) := (VF_CODE_bgs_verify.drop 39).take 4
private def bvBlkChk11 : List (BitVec 32) := (VF_CODE_bgs_verify.drop 43).take 2
private def bvBlkR11 : List (BitVec 32) := (VF_CODE_bgs_verify.drop 45).take 5
private def bvBlkGL1 : List (BitVec 32) := (VF_CODE_bgs_verify.drop 50).take 3
private def bvBlkGL2 : List (BitVec 32) := (VF_CODE_bgs_verify.drop 53).take 1
private def bvBlkGBr : List (BitVec 32) := (VF_CODE_bgs_verify.drop 54).take 1
private def bvBlkGPre1 : List (BitVec 32) := (VF_CODE_bgs_verify.drop 55).take 12
private def bvBlkGPre2 : List (BitVec 32) := (VF_CODE_bgs_verify.drop 68).take 16
private def bvBlkGPost : List (BitVec 32) := (VF_CODE_bgs_verify.drop 85).take 4
private def bvBlkNoG : List (BitVec 32) := (VF_CODE_bgs_verify.drop 89).take 3
private def bvBlkLeafPre : List (BitVec 32) := (VF_CODE_bgs_verify.drop 92).take 10
private def bvBlkLeafPost : List (BitVec 32) := (VF_CODE_bgs_verify.drop 104).take 4
private def bvBlkCMy1 : List (BitVec 32) := (VF_CODE_bgs_verify.drop 108).take 8
private def bvBlkCMy2 : List (BitVec 32) := (VF_CODE_bgs_verify.drop 117).take 14
private def bvBlkCSib1 : List (BitVec 32) := (VF_CODE_bgs_verify.drop 132).take 15
private def bvBlkCSib2 : List (BitVec 32) := (VF_CODE_bgs_verify.drop 148).take 20
private def bvBlkCOrd : List (BitVec 32) := (VF_CODE_bgs_verify.drop 169).take 3
private def bvBlkCEven : List (BitVec 32) := (VF_CODE_bgs_verify.drop 172).take 7
private def bvBlkCOdd : List (BitVec 32) := (VF_CODE_bgs_verify.drop 179).take 6
private def bvBlkCMrg : List (BitVec 32) := (VF_CODE_bgs_verify.drop 185).take 10
private def bvBlkCPost : List (BitVec 32) := (VF_CODE_bgs_verify.drop 197).take 5
private def bvBlkRStep : List (BitVec 32) := (VF_CODE_bgs_verify.drop 202).take 2
private def bvBlkT5Pre : List (BitVec 32) := (VF_CODE_bgs_verify.drop 204).take 10
private def bvBlkT5Even : List (BitVec 32) := (VF_CODE_bgs_verify.drop 214).take 7
private def bvBlkT5Odd : List (BitVec 32) := (VF_CODE_bgs_verify.drop 221).take 6
private def bvBlkT5Hash : List (BitVec 32) := (VF_CODE_bgs_verify.drop 227).take 4
private def bvBlkT5Post : List (BitVec 32) := (VF_CODE_bgs_verify.drop 233).take 5
private def bvBlkTPre : List (BitVec 32) := (VF_CODE_bgs_verify.drop 238).take 9
private def bvBlkTEven : List (BitVec 32) := (VF_CODE_bgs_verify.drop 247).take 7
private def bvBlkTOdd : List (BitVec 32) := (VF_CODE_bgs_verify.drop 254).take 6
private def bvBlkTHash : List (BitVec 32) := (VF_CODE_bgs_verify.drop 260).take 8
private def bvBlkTBr : List (BitVec 32) := (VF_CODE_bgs_verify.drop 269).take 2
private def bvBlkTNext : List (BitVec 32) := (VF_CODE_bgs_verify.drop 272).take 5
private def bvBlkEpilClaim : List (BitVec 32) := (VF_CODE_bgs_verify.drop 277).take 12
private def bvBlkEpilRest : List (BitVec 32) := (VF_CODE_bgs_verify.drop 289).take 14

shrincs_block bvSymProlSave := symRun {} bvBlkProlSave 0x1000#64 18
shrincs_block bvSymProlInit := symRun {} bvBlkProlInit 0x1000#64 10
shrincs_block bvSymRHdr := symRun {} bvBlkRHdr 0x1000#64 16
shrincs_block bvSymR0 := symRun {} bvBlkR0 0x1000#64 4
shrincs_block bvSymChk5 := symRun {} bvBlkChk5 0x1000#64 4
shrincs_block bvSymR5 := symRun {} bvBlkR5 0x1000#64 6
shrincs_block bvSymChk11 := symRun {} bvBlkChk11 0x1000#64 4
shrincs_block bvSymR11 := symRun {} bvBlkR11 0x1000#64 8
shrincs_block bvSymGL1 := symRun {} bvBlkGL1 0x1000#64 4
shrincs_block bvSymGL2 := symRun {} bvBlkGL2 0x1000#64 4
shrincs_block bvSymGBr := symRun {} bvBlkGBr 0x1000#64 4
shrincs_block bvSymGPre1 := symRun {} bvBlkGPre1 0x1000#64 16
shrincs_block bvSymGPre2 := symRun {} bvBlkGPre2 0x1000#64 20
shrincs_block bvSymGPost := symRun {} bvBlkGPost 0x1000#64 6
shrincs_block bvSymNoG := symRun {} bvBlkNoG 0x1000#64 4
shrincs_block bvSymLeafPre := symRun {} bvBlkLeafPre 0x1000#64 12
shrincs_block bvSymLeafPost := symRun {} bvBlkLeafPost 0x1000#64 6
shrincs_block bvSymCMy1 := symRun {} bvBlkCMy1 0x1000#64 12
shrincs_block bvSymCMy2 := symRun {} bvBlkCMy2 0x1000#64 18
shrincs_block bvSymCSib1 := symRun {} bvBlkCSib1 0x1000#64 18
shrincs_block bvSymCSib2 := symRun {} bvBlkCSib2 0x1000#64 24
shrincs_block bvSymCOrd := symRun {} bvBlkCOrd 0x1000#64 4
shrincs_block bvSymCEven := symRun {} bvBlkCEven 0x1000#64 8
shrincs_block bvSymCOdd := symRun {} bvBlkCOdd 0x1000#64 8
shrincs_block bvSymCMrg := symRun {} bvBlkCMrg 0x1000#64 12
shrincs_block bvSymCPost := symRun {} bvBlkCPost 0x1000#64 8
shrincs_block bvSymRStep := symRun {} bvBlkRStep 0x1000#64 4
shrincs_block bvSymT5Pre := symRun {} bvBlkT5Pre 0x1000#64 12
shrincs_block bvSymT5Even := symRun {} bvBlkT5Even 0x1000#64 8
shrincs_block bvSymT5Odd := symRun {} bvBlkT5Odd 0x1000#64 8
shrincs_block bvSymT5Hash := symRun {} bvBlkT5Hash 0x1000#64 6
shrincs_block bvSymT5Post := symRun {} bvBlkT5Post 0x1000#64 8
shrincs_block bvSymTPre := symRun {} bvBlkTPre 0x1000#64 12
shrincs_block bvSymTEven := symRun {} bvBlkTEven 0x1000#64 8
shrincs_block bvSymTOdd := symRun {} bvBlkTOdd 0x1000#64 8
shrincs_block bvSymTHash := symRun {} bvBlkTHash 0x1000#64 10
shrincs_block bvSymTBr := symRun {} bvBlkTBr 0x1000#64 4
shrincs_block bvSymTNext := symRun {} bvBlkTNext 0x1000#64 8
shrincs_block bvSymEpilClaim := symRun {} bvBlkEpilClaim 0x1000#64 16
shrincs_block bvSymEpilRest := symRun {} bvBlkEpilRest 0x1000#64 18

private theorem bvIndepProlSave : allPcIndep bvBlkProlSave = true := rfl
private theorem bvIndepProlInit : allPcIndep bvBlkProlInit = true := rfl
private theorem bvIndepRHdr : allPcIndep bvBlkRHdr = true := rfl
private theorem bvIndepR0 : allPcIndep bvBlkR0 = true := rfl
private theorem bvIndepChk5 : allPcIndep bvBlkChk5 = true := rfl
private theorem bvIndepR5 : allPcIndep bvBlkR5 = true := rfl
private theorem bvIndepChk11 : allPcIndep bvBlkChk11 = true := rfl
private theorem bvIndepR11 : allPcIndep bvBlkR11 = true := rfl
private theorem bvIndepGL1 : allPcIndep bvBlkGL1 = true := rfl
private theorem bvIndepGL2 : allPcIndep bvBlkGL2 = true := rfl
private theorem bvIndepGBr : allPcIndep bvBlkGBr = true := rfl
private theorem bvIndepGPre1 : allPcIndep bvBlkGPre1 = true := rfl
private theorem bvIndepGPre2 : allPcIndep bvBlkGPre2 = true := rfl
private theorem bvIndepGPost : allPcIndep bvBlkGPost = true := rfl
private theorem bvIndepNoG : allPcIndep bvBlkNoG = true := rfl
private theorem bvIndepLeafPre : allPcIndep bvBlkLeafPre = true := rfl
private theorem bvIndepLeafPost : allPcIndep bvBlkLeafPost = true := rfl
private theorem bvIndepCMy1 : allPcIndep bvBlkCMy1 = true := rfl
private theorem bvIndepCMy2 : allPcIndep bvBlkCMy2 = true := rfl
private theorem bvIndepCSib1 : allPcIndep bvBlkCSib1 = true := rfl
private theorem bvIndepCSib2 : allPcIndep bvBlkCSib2 = true := rfl
private theorem bvIndepCOrd : allPcIndep bvBlkCOrd = true := rfl
private theorem bvIndepCEven : allPcIndep bvBlkCEven = true := rfl
private theorem bvIndepCOdd : allPcIndep bvBlkCOdd = true := rfl
private theorem bvIndepCMrg : allPcIndep bvBlkCMrg = true := rfl
private theorem bvIndepCPost : allPcIndep bvBlkCPost = true := rfl
private theorem bvIndepRStep : allPcIndep bvBlkRStep = true := rfl
private theorem bvIndepT5Pre : allPcIndep bvBlkT5Pre = true := rfl
private theorem bvIndepT5Even : allPcIndep bvBlkT5Even = true := rfl
private theorem bvIndepT5Odd : allPcIndep bvBlkT5Odd = true := rfl
private theorem bvIndepT5Hash : allPcIndep bvBlkT5Hash = true := rfl
private theorem bvIndepT5Post : allPcIndep bvBlkT5Post = true := rfl
private theorem bvIndepTPre : allPcIndep bvBlkTPre = true := rfl
private theorem bvIndepTEven : allPcIndep bvBlkTEven = true := rfl
private theorem bvIndepTOdd : allPcIndep bvBlkTOdd = true := rfl
private theorem bvIndepTHash : allPcIndep bvBlkTHash = true := rfl
private theorem bvIndepTBr : allPcIndep bvBlkTBr = true := rfl
private theorem bvIndepTNext : allPcIndep bvBlkTNext = true := rfl
private theorem bvIndepEpilClaim : allPcIndep bvBlkEpilClaim = true := rfl
private theorem bvIndepEpilRest : allPcIndep bvBlkEpilRest = true := rfl

private theorem bvMemNilProlInit : bvSymProlInit.res.st.mem = [] := rfl
private theorem bvMemNilEpilRest : bvSymEpilRest.res.st.mem = [] := rfl

private theorem bvMemNilRHdr : bvSymRHdr.res.st.mem = [] := rfl
private theorem bvMemNilR0 : bvSymR0.res.st.mem = [] := rfl
private theorem bvMemNilChk5 : bvSymChk5.res.st.mem = [] := rfl
private theorem bvMemNilR5 : bvSymR5.res.st.mem = [] := rfl
private theorem bvMemNilChk11 : bvSymChk11.res.st.mem = [] := rfl
private theorem bvMemNilR11 : bvSymR11.res.st.mem = [] := rfl
private theorem bvMemNilGL1 : bvSymGL1.res.st.mem = [] := rfl
private theorem bvMemNilGL2 : bvSymGL2.res.st.mem = [] := rfl
private theorem bvMemNilGBr : bvSymGBr.res.st.mem = [] := rfl
private theorem bvMemNilGPre1 : bvSymGPre1.res.st.mem = [] := rfl
private theorem bvMemNilGPre2 : bvSymGPre2.res.st.mem = [] := rfl
private theorem bvMemNilGPost : bvSymGPost.res.st.mem = [] := rfl
private theorem bvMemNilNoG : bvSymNoG.res.st.mem = [] := rfl
private theorem bvMemNilLeafPre : bvSymLeafPre.res.st.mem = [] := rfl
private theorem bvMemNilLeafPost : bvSymLeafPost.res.st.mem = [] := rfl
private theorem bvMemNilCMy1 : bvSymCMy1.res.st.mem = [] := rfl
private theorem bvMemNilCMy2 : bvSymCMy2.res.st.mem = [] := rfl
private theorem bvMemNilCSib1 : bvSymCSib1.res.st.mem = [] := rfl
private theorem bvMemNilCSib2 : bvSymCSib2.res.st.mem = [] := rfl
private theorem bvMemNilCOrd : bvSymCOrd.res.st.mem = [] := rfl
private theorem bvMemNilCEven : bvSymCEven.res.st.mem = [] := rfl
private theorem bvMemNilCOdd : bvSymCOdd.res.st.mem = [] := rfl
private theorem bvMemNilCMrg : bvSymCMrg.res.st.mem = [] := rfl
private theorem bvMemNilCPost : bvSymCPost.res.st.mem = [] := rfl
private theorem bvMemNilRStep : bvSymRStep.res.st.mem = [] := rfl
private theorem bvMemNilT5Pre : bvSymT5Pre.res.st.mem = [] := rfl
private theorem bvMemNilT5Even : bvSymT5Even.res.st.mem = [] := rfl
private theorem bvMemNilT5Odd : bvSymT5Odd.res.st.mem = [] := rfl
private theorem bvMemNilT5Hash : bvSymT5Hash.res.st.mem = [] := rfl
private theorem bvMemNilT5Post : bvSymT5Post.res.st.mem = [] := rfl
private theorem bvMemNilTPre : bvSymTPre.res.st.mem = [] := rfl
private theorem bvMemNilTEven : bvSymTEven.res.st.mem = [] := rfl
private theorem bvMemNilTOdd : bvSymTOdd.res.st.mem = [] := rfl
private theorem bvMemNilTHash : bvSymTHash.res.st.mem = [] := rfl
private theorem bvMemNilTBr : bvSymTBr.res.st.mem = [] := rfl
private theorem bvMemNilTNext : bvSymTNext.res.st.mem = [] := rfl

/-! ### Section 3: `bv_climb_loop`, `bv_round_loop`, `bv_top_loop`, and `bgsVerify_spec` -/

private def bvClimbPreClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x27, .x28, .x29, .x30, .x31]

private def bvClimbClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x26, .x27, .x28, .x29, .x30, .x31]

private def bvRoundBodyClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

private def bvRoundClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

private def bvTopClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x21, .x22, .x28, .x29, .x30, .x31]

private theorem bv_mem_preserves (s t : MachineState) (hm : MemEqOutside hashBufRange s t)
    (d : HMsgDecoded) (sig : Sig) (hro : RodataAt s) (hd : DecodedInMem s d) (hsig : SigInMem s sig) :
    RodataAt t ∧ DecodedInMem t d ∧ SigInMem t sig :=
  ⟨hro.of_memEqOutside hm (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; decide),
   hd.of_memEqOutside hm (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; decide),
   SigInMem.of_memEqOutside hsig hm (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; decide)⟩

private theorem bv_climb_step_spec (d : HMsgDecoded) (sig : Sig) (ri : Fin 12) (k : Nat)
    (hk : k < rowDepth ri.val) (cur : NodeC) (s : MachineState)
    (hpc : s.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 108))
    (hro : RodataAt s) (hd : DecodedInMem s d) (hsig : SigInMem s sig)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 ri.val)
    (h9 : s.getReg .x9 = cur.1) (h18 : s.getReg .x18 = cur.2.1.zeroExtend 64)
    (h19 : s.getReg .x19 = quint64 cur.2.2)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 d.pos.val)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (bgsOwner d ri).addr)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (bgsRoundLf d ri))
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (rowDepth ri.val))
    (h24 : s.getReg .x24 = BitVec.ofNat 64 (bgsShape ri).val)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 (bgsEdgeBase ri))
    (h26 : s.getReg .x26 = BitVec.ofNat 64 k) :
    let dj := rowDepth ri.val - 1 - k
    let dig := bgsRoundDig d ri dj
    let cap := rowCap ri.val dj
    SimRun verifyImage s
      (bgsClimbStepIdeal (BitVec.ofNat 64 d.pos.val) ri.val (bgsOwner d ri).addr (bgsRoundLf d ri)
        dj dig (bgsRoundEdge sig ri dj) cur k)
      (178 + 27 * (cap + dig))
      (fun t res c =>
        t.pc = (if k + 1 < rowDepth ri.val then VF_BV_BASE + BitVec.ofNat 64 (4 * 108)
                else VF_BV_BASE + BitVec.ofNat 64 (4 * 202)) ∧
        t.getReg .x9 = res.1 ∧
        t.getReg .x18 = res.2.1.zeroExtend 64 ∧
        t.getReg .x19 = quint64 res.2.2 ∧
        t.getReg .x26 = BitVec.ofNat 64 (k + 1) ∧
        RegsPreserved bvClimbClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ 178 + 27 * (cap + dig) ∧
        c.cycles ≤ 178 + (35 + ORACLE_QUERY_RISCV_CYCLES) * (cap + dig + 1) ∧
        c.blocks = cap + dig + 1 ∧
        c.calls = cap + dig + 1) := by
  intro dj dig cap
  have hri12 := ri.isLt
  have hdep_le : rowDepth ri.val ≤ 4 := by fin_cases ri <;> decide
  have hdj_lt : dj < rowDepth ri.val := by omega
  have hdj5 : dj < 5 := by omega
  have hlf16 := bgsRoundLf_lt d ri
  have how256 := (bgsOwner d ri).addr_lt
  have hcap_le := rowCap_le_16 ri dj
  have hdig_le : dig ≤ cap := bgsRoundDig_le d ri dj (by split <;> omega)
  have hsh_lt := (bgsShape ri).isLt
  have hmy_lt : bgsRoundLf d ri / 2 ^ k < 16 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlf16
  have hmy_eq : BitVec.ofNat 64 (bgsRoundLf d ri) >>> k = BitVec.ofNat 64 (bgsRoundLf d ri / 2 ^ k) := by
    apply BitVec.eq_of_toNat_eq; rw [bv_shr_ofNat_toNat _ _ (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have hsib_lt : (bgsRoundLf d ri / 2 ^ k) ^^^ 1 < 16 := Nat.xor_lt_two_pow (n := 4) hmy_lt (by decide)
  have hdj_bv : BitVec.ofNat 64 (rowDepth ri.val) + 0xffffffffffffffff#64 - BitVec.ofNat 64 k = BitVec.ofNat 64 dj := by
    have h1 : BitVec.ofNat 64 (rowDepth ri.val) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (rowDepth ri.val - 1) := by
      conv_lhs => rw [show rowDepth ri.val = (rowDepth ri.val - 1) + 1 by omega]
      exact bv_succ_add_neg1 _
    rw [h1]; exact bv_ofNat_sub (by omega) (by omega)
  have hcap_addr : (BitVec.ofNat 64 (bgsShape ri).val <<< 3) + 0xfffd70#64 + BitVec.ofNat 64 dj =
      DATA_BASE + BitVec.ofNat 64 (544 + 8 * (bgsShape ri).val + dj) := by
    have h1 : (BitVec.ofNat 64 (bgsShape ri).val <<< 3) + 0xfffd70#64 = DATA_BASE + BitVec.ofNat 64 (544 + 8 * (bgsShape ri).val) := by
      fin_cases ri <;> decide
    rw [h1, BitVec.add_assoc, bv_ofNat_add]
  have hcap_byte : (s.getByte (DATA_BASE + BitVec.ofNat 64 (544 + 8 * (bgsShape ri).val + dj))).zeroExtend 64 =
      BitVec.ofNat 64 cap := by
    rw [hro.shapeCap (bgsShape ri) ⟨dj, hdj5⟩, shapeCapByte_eq_rowCap ri ⟨dj, hdj5⟩ (by dsimp only; split <;> omega)]
    exact bv_ofNat_zext8 cap (by omega)
  -- Block 1: `bvSymCMy1` `[108..115]` + `LBU a7, 0(t1)` `[116]` + `bvSymCMy2` `[117..130]` + JAL `run_chain_c` `[131]`
  have hst1a := symRun_reloc bvSymCMy1 bvIndepCMy1 (bvSub 108 8 bvBlkCMy1 rfl (by decide)) s hpc
    (by simp [Result.obligs, bvSymCMy1.res, Oblig.all])
  set s1a := bvSymCMy1.res.st.toState s (bvSymCMy1.res.pc.eval s + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 108)) - 0x1000#64)) with hs1a
  have hs1a_pc : s1a.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 116) := by
    rw [hs1a, SymState.toState_pc]; simp only [bvSymCMy1.res, E.eval]; decide
  have hreg1a : RegsPreserved [.x5, .x6, .x7, .x27] s s1a := SymState.regsPreserved (by decide) s _
  have hmem1a : ∀ a, s1a.getMem a = s.getMem a := SymState.memEq_of_nil bvMemNilCMy1 s _
  have hs1a_5 : s1a.getReg .x5 = BitVec.ofNat 64 (bgsRoundLf d ri / 2 ^ k) := by
    rw [hs1a, SymState.toState_getReg]
    simp only [bvSymCMy1.res, RegFile.get, E.eval, BinOp.eval, h22, h26,
      show (BitVec.ofNat 64 k).toNat % 64 = k by rw [bv_ofNat_toNat_of_lt (by omega)]; omega, hmy_eq]
  have hs1a_6 : s1a.getReg .x6 = DATA_BASE + BitVec.ofNat 64 (544 + 8 * (bgsShape ri).val + dj) := by
    rw [hs1a, SymState.toState_getReg]
    simp only [bvSymCMy1.res, RegFile.get, E.eval, BinOp.eval, h23, h24, h26, hdj_bv,
      show (3#64 : Word).toNat % 64 = 3 from rfl,
      show (0x1000000#64 + 0xfffffffffffffd70#64 : Word) = 0xfffd70#64 from rfl]
    exact hcap_addr
  have hs1a_27 : s1a.getReg .x27 = BitVec.ofNat 64 dj := by
    rw [hs1a, SymState.toState_getReg]
    simp only [bvSymCMy1.res, RegFile.get, E.eval, BinOp.eval, h23, h26]; exact hdj_bv
  have hflbu1 : fetch verifyImage s1a = some (.base (.LBU .x17 .x6 0#12)) := by
    rw [CodeAt.fetch_at codeAt_VF_bgs_verify 116 0x00034883#32 rfl s1a hs1a_pc]; rfl
  have hv_lbu1 : accessValid (s1a.getReg .x6 + signExtend12 0#12) 1 = true := by
    rw [hs1a_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    apply accessValid_of_nat <;> (simp only [DATA_BASE, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hstLbu1 := Steps.of_lbu hflbu1 hv_lbu1
  set s1b := (s1a.setReg .x17 ((s1a.getByte (s1a.getReg .x6 + signExtend12 0#12)).zeroExtend 64)).setPC (s1a.pc + 4#64) with hs1b
  have hs1b_pc : s1b.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 117) := by
    change s1a.pc + 4#64 = _; rw [hs1a_pc]; decide
  have hs1b_17 : s1b.getReg .x17 = BitVec.ofNat 64 cap := by
    rw [hs1b, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      hs1a_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    simpa only [MachineState.getByte, hmem1a] using hcap_byte
  have hreg1b : RegsPreserved [.x17] s1a s1b := fun r hr => by
    rw [hs1b, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1a .x17 r _ (fun heq => hr (by subst heq; simp))]
  have hmem1b : ∀ a, s1b.getMem a = s1a.getMem a := fun _ => rfl
  have hst1c := symRun_reloc bvSymCMy2 bvIndepCMy2 (bvSub 117 14 bvBlkCMy2 rfl (by decide)) s1b hs1b_pc
    (by simp [Result.obligs, bvSymCMy2.res, Oblig.all])
  set s1 := bvSymCMy2.res.st.toState s1b (bvSymCMy2.res.pc.eval s1b + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 117)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 131) := by
    rw [hs1, SymState.toState_pc]; simp only [bvSymCMy2.res, E.eval]; decide
  have hreg1c : RegsPreserved [.x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s1b s1 := SymState.regsPreserved (by decide) s1b _
  have hreg1 : RegsPreserved bvClimbPreClob s s1 := fun r hr => by
    rw [hreg1c r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hreg1b r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hreg1a r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil bvMemNilCMy2 s1b _ a).trans (hmem1a a)
  have hs1_27 : s1.getReg .x27 = BitVec.ofNat 64 dj :=
    (hreg1c .x27 (by decide)).trans ((hreg1b .x27 (by decide)).trans hs1a_27)
  have hst1 := (hst1a.trans hstLbu1).trans hst1c
  have hfj1 : fetch verifyImage s1 = some (.base (.JAL .x1 (-2784#21))) := by
    rw [CodeAt.fetch_at codeAt_VF_bgs_verify 131 0xd20ff0ef#32 rfl s1 hs1_pc]; rfl
  have hstJ1 := Steps.of_jal_ra hfj1
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (-2784#21)) with hs2
  have hrunMy := runChainC_spec codeAt_VF_run_chain_c s2 (by change s1.pc + _ = _; rw [hs1_pc]; decide)
    (w0BgsEdge ri.val (bgsOwner d ri).addr dj (bgsRoundLf d ri / 2 ^ k) 0) (BitVec.ofNat 64 d.pos.val)
    28 0 cap (by decide) (by omega) cur
    (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [bvSymCMy2.res, RegFile.get, E.eval, hreg1b .x9 (by decide), hreg1a .x9 (by decide), h9])
    (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [bvSymCMy2.res, RegFile.get, E.eval, hreg1b .x18 (by decide), hreg1a .x18 (by decide), h18])
    (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [bvSymCMy2.res, RegFile.get, E.eval, hreg1b .x19 (by decide), hreg1a .x19 (by decide), h19])
    (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
        simp only [bvSymCMy2.res, RegFile.get, E.eval, BinOp.eval,
          hreg1b .x8 (by decide), hreg1a .x8 (by decide), h8,
          hreg1b .x21 (by decide), hreg1a .x21 (by decide), h21,
          hreg1b .x27 (by decide), hs1a_27, hreg1b .x5 (by decide), hs1a_5,
          show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
          show (20#64 : Word).toNat % 64 = 20 from rfl, show (23#64 : Word).toNat % 64 = 23 from rfl]
        exact w0BgsEdge_rv64 ri.val (bgsOwner d ri).addr dj (bgsRoundLf d ri / 2 ^ k) (by omega) how256 (by omega) (by omega))
    (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [bvSymCMy2.res, RegFile.get, E.eval, hreg1b .x20 (by decide), hreg1a .x20 (by decide), h20])
    (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [bvSymCMy2.res, RegFile.get, E.eval])
    (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [bvSymCMy2.res, RegFile.get, E.eval])
    (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [bvSymCMy2.res, RegFile.get, E.eval, hs1b_17])
  -- Bind `myEnd` → `sibEnd` → `hash_merge_c` directly matching `bgsClimbStepIdeal`
  have hstep1 := SimRun.steps_then (hst1.trans hstJ1) hrunMy
  refine (SimRun.bind_flat hstep1 (m₂ := 138 + 27 * dig) (fun s3 myEnd c1 hP1 _ => by
    obtain ⟨c1', ⟨hs3_pc, hs3_10, hs3_11, hs3_12, hregMy, hmemMy, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩, _, rfl⟩ := hP1
    have hs3_pc' : s3.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 132) := by
      rw [hs3_pc, hs2, jal_getReg_x1, hs1_pc]; decide
    have hreg03 : RegsPreserved bvClimbPreClob s s3 := fun r hr => by
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hregMy r (fun hm => hr (reg_mem_of_subset rfl hm)), hs2, jal_getReg_ne _ _ _ hr1, hreg1 r hr]
    have hmem03 : MemEqOutside hashBufRange s s3 := fun a ha => by
      rw [hmemMy a ha, hs2, jal_getMem, hmem1]
    obtain ⟨hro3, hd3, hsig3⟩ := bv_mem_preserves s s3 hmem03 d sig hro hd hsig
    have hs3_27 : s3.getReg .x27 = BitVec.ofNat 64 dj :=
      (hregMy .x27 (by decide)).trans ((jal_getReg_ne _ _ _ (by decide)).trans hs1_27)
    have hs3_8 := (hreg03 .x8 (by decide)).trans h8
    have hs3_20 := (hreg03 .x20 (by decide)).trans h20
    have hs3_21 := (hreg03 .x21 (by decide)).trans h21
    have hs3_22 := (hreg03 .x22 (by decide)).trans h22
    have hs3_23 := (hreg03 .x23 (by decide)).trans h23
    have hs3_24 := (hreg03 .x24 (by decide)).trans h24
    have hs3_25 := (hreg03 .x25 (by decide)).trans h25
    have hs3_26 := (hreg03 .x26 (by decide)).trans h26
    have hedge_lt : bgsEdgeBase ri + dj < N_CHAIN := by
      fin_cases ri <;> simp [bgsEdgeBase, rowDepth, N_CHAIN] at hdj_lt ⊢ <;> omega
    have hnarr_addr : ((BitVec.ofNat 64 (bgsEdgeBase ri) + BitVec.ofNat 64 dj) <<< 5) + 0x2000#64 =
        ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri + dj)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      unfold N_CHAIN at hedge_lt; omega
    have hnarr_addr8 : ((BitVec.ofNat 64 (bgsEdgeBase ri) + BitVec.ofNat 64 dj) <<< 5) + 0x2008#64 =
        ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri + dj) + 8) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      unfold N_CHAIN at hedge_lt; omega
    have hnarr_addr16 : ((BitVec.ofNat 64 (bgsEdgeBase ri) + BitVec.ofNat 64 dj) <<< 5) + 0x2010#64 =
        ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri + dj) + 16) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      unfold N_CHAIN at hedge_lt; omega
    have hdig_addr : (BitVec.ofNat 64 ri.val <<< 6) + (BitVec.ofNat 64 dj <<< 3) + 0x1200#64 =
        ADDR_DIGS + BitVec.ofNat 64 (64 * ri.val + 8 * dj) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_DIGS, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    -- `bvSymCSib1` `[132..146]` + `LBU t2, 0(t1)` `[147]` + `bvSymCSib2` `[148..167]` + JAL `run_chain_c` `[168]`
    have hoblS1 : bvSymCSib1.res.obligs s3 := by
      simp only [Result.obligs, bvSymCSib1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hs3_25, hs3_27, show (5#64 : Word).toNat % 64 = 5 from rfl, hnarr_addr, hnarr_addr8, hnarr_addr16, BitVec.add_zero]
      refine ⟨?_, ?_, ?_⟩ <;>
        (apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold N_CHAIN at hedge_lt; omega))
    have hstS1 := symRun_reloc bvSymCSib1 bvIndepCSib1 (bvSub 132 15 bvBlkCSib1 rfl (by decide)) s3 hs3_pc' hoblS1
    set s4a := bvSymCSib1.res.st.toState s3 (bvSymCSib1.res.pc.eval s3 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 132)) - 0x1000#64)) with hs4a
    have hs4a_pc : s4a.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 147) := by
      rw [hs4a, SymState.toState_pc]; simp only [bvSymCSib1.res, E.eval]; decide
    have hregS1 : RegsPreserved [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x18, .x19] s3 s4a := SymState.regsPreserved (by decide) s3 _
    have hmemS1 : ∀ a, s4a.getMem a = s3.getMem a := SymState.memEq_of_nil bvMemNilCSib1 s3 _
    have hedge3 := bgsRoundEdge_narr s3 sig hsig3 ri dj hdj_lt
    have hs4a_6 : s4a.getReg .x6 = DATA_BASE + BitVec.ofNat 64 (544 + 8 * (bgsShape ri).val + dj) := by
      rw [hs4a, SymState.toState_getReg]
      simp only [bvSymCSib1.res, RegFile.get, E.eval, BinOp.eval, hs3_24, hs3_27,
        show (3#64 : Word).toNat % 64 = 3 from rfl,
        show (0x1000000#64 + 0xfffffffffffffd70#64 : Word) = 0xfffd70#64 from rfl]
      exact hcap_addr
    have hs4a_9 : s4a.getReg .x9 = myEnd.1 := by rw [hs4a, SymState.toState_getReg]; simp [bvSymCSib1.res, RegFile.get, E.eval, hs3_10]
    have hs4a_18 : s4a.getReg .x18 = myEnd.2.1.zeroExtend 64 := by rw [hs4a, SymState.toState_getReg]; simp [bvSymCSib1.res, RegFile.get, E.eval, hs3_11]
    have hs4a_19 : s4a.getReg .x19 = quint64 myEnd.2.2 := by rw [hs4a, SymState.toState_getReg]; simp [bvSymCSib1.res, RegFile.get, E.eval, hs3_12]
    have hs4a_10 : s4a.getReg .x10 = (bgsRoundEdge sig ri dj).1 := by
      rw [hs4a, SymState.toState_getReg]
      simp only [bvSymCSib1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3_25, hs3_27,
        show (5#64 : Word).toNat % 64 = 5 from rfl, hnarr_addr, BitVec.add_zero]; exact hedge3.1
    have hs4a_11 : s4a.getReg .x11 = (bgsRoundEdge sig ri dj).2.1.zeroExtend 64 := by
      rw [hs4a, SymState.toState_getReg]
      simp only [bvSymCSib1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3_25, hs3_27,
        show (5#64 : Word).toNat % 64 = 5 from rfl, hnarr_addr8]; exact hedge3.2.1
    have hs4a_12 : s4a.getReg .x12 = quint64 (bgsRoundEdge sig ri dj).2.2 := by
      rw [hs4a, SymState.toState_getReg]
      simp only [bvSymCSib1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3_25, hs3_27,
        show (5#64 : Word).toNat % 64 = 5 from rfl, hnarr_addr16]; exact hedge3.2.2
    have hflbu2 : fetch verifyImage s4a = some (.base (.LBU .x7 .x6 0#12)) := by
      rw [CodeAt.fetch_at codeAt_VF_bgs_verify 147 0x00034383#32 rfl s4a hs4a_pc]; rfl
    have hv_lbu2 : accessValid (s4a.getReg .x6 + signExtend12 0#12) 1 = true := by
      rw [hs4a_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [DATA_BASE, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hstLbu2 := Steps.of_lbu hflbu2 hv_lbu2
    set s4b := (s4a.setReg .x7 ((s4a.getByte (s4a.getReg .x6 + signExtend12 0#12)).zeroExtend 64)).setPC (s4a.pc + 4#64) with hs4b
    have hs4b_pc : s4b.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 148) := by
      change s4a.pc + 4#64 = _; rw [hs4a_pc]; decide
    have hcap3 : (s3.getByte (DATA_BASE + BitVec.ofNat 64 (544 + 8 * (bgsShape ri).val + dj))).zeroExtend 64 =
        BitVec.ofNat 64 cap := by
      rw [hro3.shapeCap (bgsShape ri) ⟨dj, hdj5⟩, shapeCapByte_eq_rowCap ri ⟨dj, hdj5⟩ (by dsimp only; split <;> omega)]
      exact bv_ofNat_zext8 cap (by omega)
    have hs4b_7 : s4b.getReg .x7 = BitVec.ofNat 64 cap := by
      rw [hs4b, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        hs4a_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      simpa only [MachineState.getByte, hmemS1] using hcap3
    have hregS1b : RegsPreserved [.x7] s4a s4b := fun r hr => by
      rw [hs4b, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s4a .x7 r _ (fun heq => hr (by subst heq; simp))]
    have hmemS1b : ∀ a, s4b.getMem a = s3.getMem a := fun a => hmemS1 a
    have hoblS2 : bvSymCSib2.res.obligs s4b := by
      simp only [Result.obligs, bvSymCSib2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hregS1b .x8 (by decide), hregS1 .x8 (by decide), hs3_8,
        hregS1b .x27 (by decide), hregS1 .x27 (by decide), hs3_27,
        show (3#64 : Word).toNat % 64 = 3 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl,
        hdig_addr, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_DIGS, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hstS2 := symRun_reloc bvSymCSib2 bvIndepCSib2 (bvSub 148 20 bvBlkCSib2 rfl (by decide)) s4b hs4b_pc hoblS2
    set s4 := bvSymCSib2.res.st.toState s4b (bvSymCSib2.res.pc.eval s4b + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 148)) - 0x1000#64)) with hs4
    have hs4_pc : s4.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 168) := by
      rw [hs4, SymState.toState_pc]; simp only [bvSymCSib2.res, E.eval]; decide
    have hregS2 : RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17] s4b s4 := SymState.regsPreserved (by decide) s4b _
    have hregS : RegsPreserved bvClimbPreClob s3 s4 := fun r hr => by
      rw [hregS2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregS1b r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregS1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hmemS : ∀ a, s4.getMem a = s3.getMem a := fun a => (SymState.memEq_of_nil bvMemNilCSib2 s4b _ a).trans (hmemS1b a)
    have hstS := (hstS1.trans hstLbu2).trans hstS2
    have hfj2 : fetch verifyImage s4 = some (.base (.JAL .x1 (-2932#21))) := by
      rw [CodeAt.fetch_at codeAt_VF_bgs_verify 168 0xc8cff0ef#32 rfl s4 hs4_pc]; rfl
    have hstJ2 := Steps.of_jal_ra hfj2
    set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 (-2932#21)) with hs5
    have hmy_lt : bgsRoundLf d ri / 2 ^ k < 16 := lt_of_le_of_lt (Nat.div_le_self _ _) hlf16
    have hsib_lt : (bgsRoundLf d ri / 2 ^ k) ^^^ 1 < 16 := by
      have h1 : (bgsRoundLf d ri / 2 ^ k) ^^^ 1 < 2 ^ 4 := Nat.xor_lt_two_pow (n := 4) hmy_lt (by decide)
      omega
    have hdig3 := bgsRoundDig_mem s3 d hd3 ri dj (by split <;> omega)
    have hrunSib := runChainC_spec codeAt_VF_run_chain_c s5 (by change s4.pc + _ = _; rw [hs4_pc]; decide)
      (w0BgsEdge ri.val (bgsOwner d ri).addr dj ((bgsRoundLf d ri / 2 ^ k) ^^^ 1) 0) (BitVec.ofNat 64 d.pos.val)
      28 (cap - dig) dig (by decide) (by omega) (bgsRoundEdge sig ri dj)
      (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hregS2 .x10 (by decide), hregS1b .x10 (by decide)]; exact hs4a_10)
      (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hregS2 .x11 (by decide), hregS1b .x11 (by decide)]; exact hs4a_11)
      (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hregS2 .x12 (by decide), hregS1b .x12 (by decide)]; exact hs4a_12)
      (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
          simp only [bvSymCSib2.res, RegFile.get, E.eval, BinOp.eval,
            hregS1b .x8 (by decide), hregS1 .x8 (by decide), hs3_8,
            hregS1b .x21 (by decide), hregS1 .x21 (by decide), hs3_21,
            hregS1b .x22 (by decide), hregS1 .x22 (by decide), hs3_22,
            hregS1b .x26 (by decide), hregS1 .x26 (by decide), hs3_26,
            hregS1b .x27 (by decide), hregS1 .x27 (by decide), hs3_27,
            show (BitVec.ofNat 64 k).toNat % 64 = k by rw [bv_ofNat_toNat_of_lt (by omega)]; omega, hmy_eq,
            bv_ofNat_xor1 (bgsRoundLf d ri / 2 ^ k) (by omega),
            show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
            show (20#64 : Word).toNat % 64 = 20 from rfl, show (23#64 : Word).toNat % 64 = 23 from rfl]
          exact w0BgsEdge_rv64 ri.val (bgsOwner d ri).addr dj ((bgsRoundLf d ri / 2 ^ k) ^^^ 1) (by omega) how256 (by omega) (by omega))
      (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]; simp [bvSymCSib2.res, RegFile.get, E.eval, hregS1b .x20 (by decide), hregS1 .x20 (by decide), hs3_20])
      (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]; simp [bvSymCSib2.res, RegFile.get, E.eval])
      (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
          simp only [bvSymCSib2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
            hregS1b .x8 (by decide), hregS1 .x8 (by decide), hs3_8,
            hregS1b .x27 (by decide), hregS1 .x27 (by decide), hs3_27,
            show (3#64 : Word).toNat % 64 = 3 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl,
            hdig_addr, BitVec.add_zero, hmemS1b, hs4b_7, hdig3]
          exact bv_ofNat_sub hdig_le (by omega))
      (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
          simp only [bvSymCSib2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
            hregS1b .x8 (by decide), hregS1 .x8 (by decide), hs3_8,
            hregS1b .x27 (by decide), hregS1 .x27 (by decide), hs3_27,
            show (3#64 : Word).toNat % 64 = 3 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl,
            hdig_addr, BitVec.add_zero, hmemS1b]; exact hdig3)
    have hstep2 := SimRun.steps_then (hstS.trans hstJ2) hrunSib
    refine (SimRun.bind_flat hstep2 (m₂ := 86) (fun s6 sibEnd c2 hP2 _ => by
      obtain ⟨c2', ⟨hs6_pc, hs6_10, hs6_11, hs6_12, hregSib, hmemSib, hc2_st, hc2_cyc, hc2_blk, hc2_cal⟩, _, rfl⟩ := hP2
      have hs6_pc' : s6.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 169) := by
        rw [hs6_pc, hs5, jal_getReg_x1, hs4_pc]; decide
      have hs6_9 : s6.getReg .x9 = myEnd.1 :=
        (hregSib .x9 (by decide)).trans ((jal_getReg_ne _ _ _ (by decide)).trans ((hregS2 .x9 (by decide)).trans ((hregS1b .x9 (by decide)).trans hs4a_9)))
      have hs6_18 : s6.getReg .x18 = myEnd.2.1.zeroExtend 64 :=
        (hregSib .x18 (by decide)).trans ((jal_getReg_ne _ _ _ (by decide)).trans ((hregS2 .x18 (by decide)).trans ((hregS1b .x18 (by decide)).trans hs4a_18)))
      have hs6_19 : s6.getReg .x19 = quint64 myEnd.2.2 :=
        (hregSib .x19 (by decide)).trans ((jal_getReg_ne _ _ _ (by decide)).trans ((hregS2 .x19 (by decide)).trans ((hregS1b .x19 (by decide)).trans hs4a_19)))
      have hs6_27 : s6.getReg .x27 = BitVec.ofNat 64 dj :=
        (hregSib .x27 (by decide)).trans ((jal_getReg_ne _ _ _ (by decide)).trans ((hregS2 .x27 (by decide)).trans ((hregS1b .x27 (by decide)).trans ((hregS1 .x27 (by decide)).trans hs3_27))))
      have hreg06 : RegsPreserved bvClimbPreClob s s6 := fun r hr => by
        have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
        rw [hregSib r (fun hm => hr (reg_mem_of_subset rfl hm)), hs5, jal_getReg_ne _ _ _ hr1, hregS r hr, hreg03 r hr]
      have hmem06 : MemEqOutside hashBufRange s s6 := fun a ha => by
        rw [hmemSib a ha, hs5, jal_getMem, hmemS, hmem03 a ha]
      have hs6_8 := (hreg06 .x8 (by decide)).trans h8
      have hs6_20 := (hreg06 .x20 (by decide)).trans h20
      have hs6_21 := (hreg06 .x21 (by decide)).trans h21
      have hs6_22 := (hreg06 .x22 (by decide)).trans h22
      have hs6_23 := (hreg06 .x23 (by decide)).trans h23
      have hs6_26 := (hreg06 .x26 (by decide)).trans h26
      have hstO := symRun_reloc bvSymCOrd bvIndepCOrd (bvSub 169 3 bvBlkCOrd rfl (by decide)) s6 hs6_pc'
        (by simp [Result.obligs, bvSymCOrd.res, Oblig.all])
      set s7 := bvSymCOrd.res.st.toState s6 (bvSymCOrd.res.pc.eval s6 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 169)) - 0x1000#64)) with hs7
      have hmemO : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil bvMemNilCOrd s6 _
      have hs7_5 : s7.getReg .x5 = BitVec.ofNat 64 (bgsRoundLf d ri / 2 ^ k) := by
        rw [hs7, SymState.toState_getReg]
        simp only [bvSymCOrd.res, RegFile.get, E.eval, BinOp.eval, hs6_22, hs6_26,
          show (BitVec.ofNat 64 k).toNat % 64 = k by rw [bv_ofNat_toNat_of_lt (by omega)]; omega, hmy_eq]
      have hs7_r : ∀ r, r ∉ [.x5, .x6] → s7.getReg r = s6.getReg r := SymState.regsPreserved (by decide) s6 _
      set qpair := if (bgsRoundLf d ri / 2 ^ k) % 2 = 0 then (myEnd, sibEnd) else (sibEnd, myEnd)
      have hord : ∃ stO s8, stO ≤ 10 ∧ Steps verifyImage s6 stO stO s8 ∧
          s8.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 185) ∧
          s8.getReg .x5 = BitVec.ofNat 64 (bgsRoundLf d ri / 2 ^ k) ∧
          s8.getReg .x12 = qpair.1.1 ∧ s8.getReg .x13 = qpair.1.2.1.zeroExtend 64 ∧ s8.getReg .x14 = quint64 qpair.1.2.2 ∧
          s8.getReg .x15 = qpair.2.1 ∧ s8.getReg .x16 = qpair.2.2.1.zeroExtend 64 ∧ s8.getReg .x17 = quint64 qpair.2.2.2 ∧
          RegsPreserved [.x5, .x6, .x12, .x13, .x14, .x15, .x16, .x17] s6 s8 ∧ (∀ a, s8.getMem a = s6.getMem a) := by
        have hbr := bv_ofNat_and1_eq0 (bgsRoundLf d ri / 2 ^ k) (by omega)
        have hregO' : RegsPreserved [.x5, .x6, .x12, .x13, .x14, .x15, .x16, .x17] s6 s7 := SymState.regsPreserved (by decide) s6 _
        by_cases hev : (bgsRoundLf d ri / 2 ^ k) % 2 = 0
        · have hs7_pc : s7.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 172) := by
            rw [hs7, SymState.toState_pc]
            simp only [bvSymCOrd.res, E.eval, BinOp.eval, CmpOp.eval, bne, hs6_22, hs6_26,
              show (BitVec.ofNat 64 k).toNat % 64 = k by rw [bv_ofNat_toNat_of_lt (by omega)]; omega,
              hmy_eq, hbr, hev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
          have hstE := symRun_reloc bvSymCEven bvIndepCEven (bvSub 172 7 bvBlkCEven rfl (by decide)) s7 hs7_pc
            (by simp [Result.obligs, bvSymCEven.res, Oblig.all])
          set s8 := bvSymCEven.res.st.toState s7 (bvSymCEven.res.pc.eval s7 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 172)) - 0x1000#64)) with hs8
          refine ⟨_, s8, by simp [bvSymCOrd.res, bvSymCEven.res], hstO.trans hstE,
            by rw [hs8, SymState.toState_pc]; simp only [bvSymCEven.res, E.eval]; decide,
            by rw [hs8, SymState.toState_getReg]; simp [bvSymCEven.res, RegFile.get, E.eval, hs7_5],
            by rw [hs8, SymState.toState_getReg]; simp [bvSymCEven.res, RegFile.get, E.eval, hs7_r .x9 (by decide), hs6_9, qpair, hev],
            by rw [hs8, SymState.toState_getReg]; simp [bvSymCEven.res, RegFile.get, E.eval, hs7_r .x18 (by decide), hs6_18, qpair, hev],
            by rw [hs8, SymState.toState_getReg]; simp [bvSymCEven.res, RegFile.get, E.eval, hs7_r .x19 (by decide), hs6_19, qpair, hev],
            by rw [hs8, SymState.toState_getReg]; simp [bvSymCEven.res, RegFile.get, E.eval, hs7_r .x10 (by decide), hs6_10, qpair, hev],
            by rw [hs8, SymState.toState_getReg]; simp [bvSymCEven.res, RegFile.get, E.eval, hs7_r .x11 (by decide), hs6_11, qpair, hev],
            by rw [hs8, SymState.toState_getReg]; simp [bvSymCEven.res, RegFile.get, E.eval, hs7_r .x12 (by decide), hs6_12, qpair, hev],
            hregO'.trans (SymState.regsPreserved (by decide) s7 _) (fun _ h => h) (fun _ h => h),
            fun a => (SymState.memEq_of_nil bvMemNilCEven s7 _ a).trans (hmemO a)⟩
        · have hs7_pc : s7.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 179) := by
            rw [hs7, SymState.toState_pc]
            simp only [bvSymCOrd.res, E.eval, BinOp.eval, CmpOp.eval, bne, hs6_22, hs6_26,
              show (BitVec.ofNat 64 k).toNat % 64 = k by rw [bv_ofNat_toNat_of_lt (by omega)]; omega,
              hmy_eq, hbr, hev, decide_false, Bool.not_false, ↓reduceIte]; decide
          have hstD := symRun_reloc bvSymCOdd bvIndepCOdd (bvSub 179 6 bvBlkCOdd rfl (by decide)) s7 hs7_pc
            (by simp [Result.obligs, bvSymCOdd.res, Oblig.all])
          set s8 := bvSymCOdd.res.st.toState s7 (bvSymCOdd.res.pc.eval s7 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 179)) - 0x1000#64)) with hs8
          refine ⟨_, s8, by simp [bvSymCOrd.res, bvSymCOdd.res], hstO.trans hstD,
            by rw [hs8, SymState.toState_pc]; simp only [bvSymCOdd.res, E.eval]; decide,
            by rw [hs8, SymState.toState_getReg]; simp [bvSymCOdd.res, RegFile.get, E.eval, hs7_5],
            by rw [hs8, SymState.toState_getReg]; simp [bvSymCOdd.res, RegFile.get, E.eval, hs7_r .x10 (by decide), hs6_10, qpair, hev],
            by rw [hs8, SymState.toState_getReg]; simp [bvSymCOdd.res, RegFile.get, E.eval, hs7_r .x11 (by decide), hs6_11, qpair, hev],
            by rw [hs8, SymState.toState_getReg]; simp [bvSymCOdd.res, RegFile.get, E.eval, hs7_r .x12 (by decide), hs6_12, qpair, hev],
            by rw [hs8, SymState.toState_getReg]; simp [bvSymCOdd.res, RegFile.get, E.eval, hs7_r .x9 (by decide), hs6_9, qpair, hev],
            by rw [hs8, SymState.toState_getReg]; simp [bvSymCOdd.res, RegFile.get, E.eval, hs7_r .x18 (by decide), hs6_18, qpair, hev],
            by rw [hs8, SymState.toState_getReg]; simp [bvSymCOdd.res, RegFile.get, E.eval, hs7_r .x19 (by decide), hs6_19, qpair, hev],
            hregO'.trans (SymState.regsPreserved (by decide) s7 _) (fun _ h => h) (fun _ h => h),
            fun a => (SymState.memEq_of_nil bvMemNilCOdd s7 _ a).trans (hmemO a)⟩
      obtain ⟨stO, s8, hstO_le, hstOrd, hs8_pc, hs8_5, hs8_12, hs8_13, hs8_14, hs8_15, hs8_16, hs8_17, hreg8, hmem8⟩ := hord
      have hs8_27 : s8.getReg .x27 = BitVec.ofNat 64 dj := (hreg8 .x27 (by decide)).trans hs6_27
      have hstM := symRun_reloc bvSymCMrg bvIndepCMrg (bvSub 185 10 bvBlkCMrg rfl (by decide)) s8 hs8_pc
        (by simp [Result.obligs, bvSymCMrg.res, Oblig.all])
      set s9 := bvSymCMrg.res.st.toState s8 (bvSymCMrg.res.pc.eval s8 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 185)) - 0x1000#64)) with hs9
      have hs9_pc : s9.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 195) := by
        rw [hs9, SymState.toState_pc]; simp only [bvSymCMrg.res, E.eval]; decide
      have hregM : RegsPreserved bvClimbPreClob s8 s9 := SymState.regsPreserved (by decide) s8 _
      have hmemM : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil bvMemNilCMrg s8 _
      have hfj3 : fetch verifyImage s9 = some (.base (.JAL .x1 (-3184#21))) := by
        rw [CodeAt.fetch_at codeAt_VF_bgs_verify 195 0xb90ff0ef#32 rfl s9 hs9_pc]; rfl
      have hstJ3 := Steps.of_jal_ra hfj3
      set s10 := (s9.setReg .x1 (s9.pc + 4#64)).setPC (s9.pc + signExtend21 (-3184#21)) with hs10
      have hshr1 : BitVec.ofNat 64 (bgsRoundLf d ri / 2 ^ k) >>> 1 = BitVec.ofNat 64 (bgsRoundLf d ri / 2 ^ k / 2) := by
        apply BitVec.eq_of_toNat_eq; rw [bv_shr_ofNat_toNat _ 1 (by omega), bv_ofNat_toNat_of_lt (by omega)]; rfl
      have hhm := hashMergeC_spec codeAt_VF_hash_merge_c s10 (by change s9.pc + _ = _; rw [hs9_pc]; decide)
        (w0BgsMerge ri.val (bgsOwner d ri).addr dj (bgsRoundLf d ri / 2 ^ k / 2)) (BitVec.ofNat 64 d.pos.val) qpair.1 qpair.2
        (by rw [hs10, jal_getReg_ne _ _ _ (by decide), hs9, SymState.toState_getReg]
            simp only [bvSymCMrg.res, RegFile.get, E.eval, BinOp.eval, hs8_5, hs8_27,
              hreg8 .x8 (by decide), hreg8 .x21 (by decide), hs6_8, hs6_21,
              show (1#64 : Word).toNat % 64 = 1 from rfl, hshr1,
              show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
              show (20#64 : Word).toNat % 64 = 20 from rfl, show (23#64 : Word).toNat % 64 = 23 from rfl]
            exact w0BgsMerge_rv64 ri.val (bgsOwner d ri).addr dj (bgsRoundLf d ri / 2 ^ k / 2) (by omega) how256 (by omega) (by omega))
        (by rw [hs10, jal_getReg_ne _ _ _ (by decide), hs9, SymState.toState_getReg]
            simp [bvSymCMrg.res, RegFile.get, E.eval, hreg8 .x20 (by decide), hs6_20])
        (by rw [hs10, jal_getReg_ne _ _ _ (by decide), hs9, SymState.toState_getReg]; simp [bvSymCMrg.res, RegFile.get, E.eval, hs8_12])
        (by rw [hs10, jal_getReg_ne _ _ _ (by decide), hs9, SymState.toState_getReg]; simp [bvSymCMrg.res, RegFile.get, E.eval, hs8_13])
        (by rw [hs10, jal_getReg_ne _ _ _ (by decide), hs9, SymState.toState_getReg]; simp [bvSymCMrg.res, RegFile.get, E.eval, hs8_14])
        (by rw [hs10, jal_getReg_ne _ _ _ (by decide), hs9, SymState.toState_getReg]; simp [bvSymCMrg.res, RegFile.get, E.eval, hs8_15])
        (by rw [hs10, jal_getReg_ne _ _ _ (by decide), hs9, SymState.toState_getReg]; simp [bvSymCMrg.res, RegFile.get, E.eval, hs8_16])
        (by rw [hs10, jal_getReg_ne _ _ _ (by decide), hs9, SymState.toState_getReg]; simp [bvSymCMrg.res, RegFile.get, E.eval, hs8_17])
      have hpost := (SimRun.steps_then ((hstOrd.trans hstM).trans hstJ3) hhm).then_steps_var (M := 21)
        (Q := fun t ans c =>
          t.pc = (if k + 1 < rowDepth ri.val then VF_BV_BASE + BitVec.ofNat 64 (4 * 108)
                  else VF_BV_BASE + BitVec.ofNat 64 (4 * 202)) ∧
          t.getReg .x9 = (loNodeC ans).1 ∧
          t.getReg .x18 = (loNodeC ans).2.1.zeroExtend 64 ∧
          t.getReg .x19 = quint64 (loNodeC ans).2.2 ∧
          t.getReg .x26 = BitVec.ofNat 64 (k + 1) ∧
          RegsPreserved bvClimbClob s t ∧
          MemEqOutside hashBufRange s t ∧
          c.steps ≤ 61 ∧ c.cycles ≤ 71 + ORACLE_QUERY_RISCV_CYCLES ∧
          c.blocks = 1 ∧ c.calls = 1) (fun s11 ans cM hPM _ => by
        obtain ⟨cM', ⟨hs11_pc, hm0, hm8, hm16, hm24, hregHM, hmemHM, rfl⟩, _, rfl⟩ := hPM
        have hs11_pc' : s11.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 196) := by
          rw [hs11_pc, hs10, jal_getReg_x1, hs9_pc]; decide
        have hfj4 : fetch verifyImage s11 = some (.base (.JAL .x1 (-3308#21))) := by
          rw [CodeAt.fetch_at codeAt_VF_bgs_verify 196 0xb14ff0ef#32 rfl s11 hs11_pc']; rfl
        have hstJ4 := Steps.of_jal_ra hfj4
        set s12 := (s11.setReg .x1 (s11.pc + 4#64)).setPC (s11.pc + signExtend21 (-3308#21)) with hs12
        obtain ⟨s13, hstHNC, hs13_pc, hs13_10, hs13_11, hs13_12, hregHNC, hmemHNC⟩ :=
          houtNodeC_spec codeAt_VF_hout_nodec s12 (by change s11.pc + _ = _; rw [hs11_pc']; decide) ans
            (by rw [hs12, jal_getMem]; exact hm0) (by rw [hs12, jal_getMem]; exact hm8)
            (by rw [hs12, jal_getMem]; exact hm16) (by rw [hs12, jal_getMem]; exact hm24)
        have hs13_pc' : s13.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 197) := by
          rw [hs13_pc, hs12, jal_getReg_x1, hs11_pc']; decide
        have hstP := symRun_reloc bvSymCPost bvIndepCPost (bvSub 197 5 bvBlkCPost rfl (by decide)) s13 hs13_pc'
          (by simp [Result.obligs, bvSymCPost.res, Oblig.all])
        set s14 := bvSymCPost.res.st.toState s13 (bvSymCPost.res.pc.eval s13 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 197)) - 0x1000#64)) with hs14
        have hregP : RegsPreserved bvClimbClob s13 s14 := SymState.regsPreserved (by decide) s13 _
        have hmemP : ∀ a, s14.getMem a = s13.getMem a := SymState.memEq_of_nil bvMemNilCPost s13 _
        have hreg6_13 : RegsPreserved bvClimbPreClob s6 s13 := fun r hr => by
          have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
          rw [hregHNC r (fun hm => hr (reg_mem_of_subset rfl hm)), hs12, jal_getReg_ne _ _ _ hr1,
            hregHM r (fun hm => hr (reg_mem_of_subset rfl hm)), hs10, jal_getReg_ne _ _ _ hr1,
            hregM r hr, hreg8 r (fun hm => hr (reg_mem_of_subset rfl hm))]
        have hs13_23 : s13.getReg .x23 = BitVec.ofNat 64 (rowDepth ri.val) := (hreg6_13 .x23 (by decide)).trans hs6_23
        have hs13_26 : s13.getReg .x26 = BitVec.ofNat 64 k := (hreg6_13 .x26 (by decide)).trans hs6_26
        have hcmp : (BitVec.ofNat 64 k + 1#64).ult (BitVec.ofNat 64 (rowDepth ri.val)) = decide (k + 1 < rowDepth ri.val) := by
          rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
        refine ⟨21, 30, s14, le_rfl, Steps.of_eq ((hstJ4.trans hstHNC).trans hstP) (by simp [bvSymCPost.res]) (by simp [bvSymCPost.res]),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hs14, SymState.toState_pc]
          simp only [bvSymCPost.res, E.eval, BinOp.eval, CmpOp.eval, hs13_23, hs13_26, hcmp]
          by_cases hlt : k + 1 < rowDepth ri.val <;> (simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; decide)
        · rw [hs14, SymState.toState_getReg]; simp [bvSymCPost.res, RegFile.get, E.eval, hs13_10]
        · rw [hs14, SymState.toState_getReg]; simp [bvSymCPost.res, RegFile.get, E.eval, hs13_11]
        · rw [hs14, SymState.toState_getReg]; simp [bvSymCPost.res, RegFile.get, E.eval, hs13_12]
        · rw [hs14, SymState.toState_getReg]; simp only [bvSymCPost.res, RegFile.get, E.eval, BinOp.eval, hs13_26, bv_ofNat_add]
        · intro r hr
          rw [hregP r hr, hreg6_13 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg06 r (fun hm => hr (reg_mem_of_subset rfl hm))]
        · intro a ha; rw [hmemP, hmemHNC, hs12, jal_getMem, hmemHM a ha, hs10, jal_getMem, hmemM, hmem8, hmem06 a ha]
        · simp only [ExecCost.add, bvSymCMrg.res]; omega
        · simp only [ExecCost.add, bvSymCMrg.res]; omega
        · simp [ExecCost.add]
        · simp [ExecCost.add])
      have hMrg_s : bvSymCMrg.res.steps = 10 := rfl
      have hMy1_s : bvSymCMy1.res.steps = 8 := rfl
      have hMy2_s : bvSymCMy2.res.steps = 14 := rfl
      have hSib1_s : bvSymCSib1.res.steps = 15 := rfl
      have hSib2_s : bvSymCSib2.res.steps = 20 := rfl
      have hMy1_c : bvSymCMy1.res.cycles ≤ 12 := by decide
      have hMy2_c : bvSymCMy2.res.cycles ≤ 20 := by decide
      have hSib1_c : bvSymCSib1.res.cycles ≤ 22 := by decide
      have hSib2_c : bvSymCSib2.res.cycles ≤ 28 := by decide
      refine (SimRun.bind_pure loNodeC hpost).conseq (by rw [hMrg_s]; omega) ?_
      rintro t res' c3 ⟨ans, ⟨htpc, ht9, ht18, ht19, ht26, hregAll, hmemAll, hc3_st, hc3_cyc, hc3_blk, hc3_cal⟩, rfl⟩ _
      refine ⟨htpc, ht9, ht18, ht19, ht26, hregAll, hmemAll, ?_, ?_, ?_, ?_⟩
      · simp only [ExecCost.add, hMy1_s, hMy2_s, hSib1_s, hSib2_s] at hc1_st hc2_st hc3_st ⊢; omega
      · simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at hc1_cyc hc2_cyc hc3_cyc ⊢; omega
      · simp only [ExecCost.add, hc1_blk, hc2_blk, hc3_blk]; omega
      · simp only [ExecCost.add, hc1_cal, hc2_cal, hc3_cal]; omega)).conseq
      (by have hSib1_s : bvSymCSib1.res.steps = 15 := rfl; have hSib2_s : bvSymCSib2.res.steps = 20 := rfl; rw [hSib1_s, hSib2_s]; omega) (fun _ _ _ h _ => h))).conseq
    (by have hMy1_s : bvSymCMy1.res.steps = 8 := rfl; have hMy2_s : bvSymCMy2.res.steps = 14 := rfl; rw [hMy1_s, hMy2_s]; omega) (fun _ _ _ h _ => h)

private theorem bv_climb_loop_spec (d : HMsgDecoded) (sig : Sig) (ri : Fin 12) :
    ∀ (rem k : Nat) (_hkr : k + rem = rowDepth ri.val) (_hpos : 0 < rem) (cur : NodeC) (s : MachineState),
      s.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 108) →
      RodataAt s → DecodedInMem s d → SigInMem s sig →
      s.getReg .x8 = BitVec.ofNat 64 ri.val →
      s.getReg .x9 = cur.1 → s.getReg .x18 = cur.2.1.zeroExtend 64 → s.getReg .x19 = quint64 cur.2.2 →
      s.getReg .x20 = BitVec.ofNat 64 d.pos.val →
      s.getReg .x21 = BitVec.ofNat 64 (bgsOwner d ri).addr →
      s.getReg .x22 = BitVec.ofNat 64 (bgsRoundLf d ri) →
      s.getReg .x23 = BitVec.ofNat 64 (rowDepth ri.val) →
      s.getReg .x24 = BitVec.ofNat 64 (bgsShape ri).val →
      s.getReg .x25 = BitVec.ofNat 64 (bgsEdgeBase ri) →
      s.getReg .x26 = BitVec.ofNat 64 k →
      let sumC : Nat := ∑ j : Fin rem,
        (rowCap ri.val (rowDepth ri.val - 1 - (k + j.val)) + bgsRoundDig d ri (rowDepth ri.val - 1 - (k + j.val)) + 1)
      SimRun verifyImage s (bgsClimbLoopIdeal d sig ri rem k cur) (178 * rem + 27 * sumC)
        (fun t res c =>
          t.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 202) ∧
          t.getReg .x9 = res.1 ∧ t.getReg .x18 = res.2.1.zeroExtend 64 ∧ t.getReg .x19 = quint64 res.2.2 ∧
          RegsPreserved bvClimbClob s t ∧
          MemEqOutside hashBufRange s t ∧
          c.steps ≤ 178 * rem + 27 * sumC ∧
          c.cycles ≤ 178 * rem + (35 + ORACLE_QUERY_RISCV_CYCLES) * sumC ∧
          c.blocks = sumC ∧ c.calls = sumC) := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro k hkr _ cur s hpc hro hd hsig h8 h9 h18 h19 h20 h21 h22 h23 h24 h25 h26
    dsimp only
    have hstep := bv_climb_step_spec d sig ri k (by omega) cur s hpc hro hd hsig h8 h9 h18 h19 h20 h21 h22 h23 h24 h25 h26
    cases m with
    | zero =>
      rw [bgsClimbLoopIdeal]
      have h0eq : (fun res => bgsClimbLoopIdeal d sig ri 0 (k + 1) res) = pure := rfl
      rw [h0eq]
      refine (SimRun.bind_pure id hstep).conseq (by simp [Fin.sum_univ_one]) ?_
      rintro t res c ⟨res', ⟨htpc, ht9, ht18, ht19, _, hreg, hmem, hst, hcyc, hblk, hcal⟩, rfl⟩ _
      have hnot : ¬ (k + 1 < rowDepth ri.val) := by omega
      rw [if_neg hnot] at htpc
      refine ⟨htpc, ht9, ht18, ht19, hreg, hmem, by simp [Fin.sum_univ_one]; omega,
        by simp [Fin.sum_univ_one]; omega, by simp [Fin.sum_univ_one, hblk], by simp [Fin.sum_univ_one, hcal]⟩
    | succ m' =>
      set dj := rowDepth ri.val - 1 - k
      set cap := rowCap ri.val dj
      set dig := bgsRoundDig d ri dj
      set sumTail : Nat := ∑ j : Fin (m' + 1),
        (rowCap ri.val (rowDepth ri.val - 1 - (k + 1 + j.val)) + bgsRoundDig d ri (rowDepth ri.val - 1 - (k + 1 + j.val)) + 1)
      have hsum_eq : (∑ j : Fin (m' + 2),
          (rowCap ri.val (rowDepth ri.val - 1 - (k + j.val)) + bgsRoundDig d ri (rowDepth ri.val - 1 - (k + j.val)) + 1)) =
          (cap + dig + 1) + sumTail := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, cap, dig, dj, sumTail]
        congr 1; apply Finset.sum_congr rfl; intro j _
        rw [show k + (j.val + 1) = k + 1 + j.val by omega]
      rw [bgsClimbLoopIdeal]
      refine (SimRun.bind_flat hstep (m₂ := 178 * (m' + 1) + 27 * sumTail) (fun s1 nxt c1 hP1 _ => by
        obtain ⟨hs1_pc, hs1_9, hs1_18, hs1_19, hs1_26, hreg1, hmem1, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩ := hP1
        rw [if_pos (by omega : k + 1 < rowDepth ri.val)] at hs1_pc
        obtain ⟨hro1, hd1, hsig1⟩ := bv_mem_preserves s s1 hmem1 d sig hro hd hsig
        have htail := ih (k + 1) (by omega) (by omega) nxt s1 hs1_pc hro1 hd1 hsig1
          ((hreg1 .x8 (by decide)).trans h8) hs1_9 hs1_18 hs1_19
          ((hreg1 .x20 (by decide)).trans h20) ((hreg1 .x21 (by decide)).trans h21)
          ((hreg1 .x22 (by decide)).trans h22) ((hreg1 .x23 (by decide)).trans h23)
          ((hreg1 .x24 (by decide)).trans h24) ((hreg1 .x25 (by decide)).trans h25) hs1_26
        refine htail.conseq le_rfl ?_
        rintro t res c2 ⟨htpc, ht9, ht18, ht19, hreg2, hmem2, hc2_st, hc2_cyc, hc2_blk, hc2_cal⟩ _
        refine ⟨htpc, ht9, ht18, ht19, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), hmem1.trans hmem2,
          ?_, ?_, ?_, ?_⟩
        · simp only [ExecCost.add, hsum_eq]; omega
        · simp only [ExecCost.add, hsum_eq, ORACLE_QUERY_RISCV_CYCLES] at hc1_cyc hc2_cyc ⊢; omega
        · simp only [ExecCost.add, hc1_blk, hc2_blk, hsum_eq, cap, dig, dj, sumTail]
        · simp only [ExecCost.add, hc1_cal, hc2_cal, hsum_eq, cap, dig, dj, sumTail])).conseq (by rw [hsum_eq]; omega) (fun _ _ _ h _ => h)

private theorem bv_round_spec (d : HMsgDecoded) (sig : Sig) (ri : Fin 12) (cur : NodeC) (s : MachineState)
    (hpc : s.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 21))
    (hro : RodataAt s) (hd : DecodedInMem s d) (hsig : SigInMem s sig)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 ri.val)
    (h9 : s.getReg .x9 = cur.1) (h18 : s.getReg .x18 = cur.2.1.zeroExtend 64)
    (h19 : s.getReg .x19 = quint64 cur.2.2)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 d.pos.val) :
    SimRun verifyImage s (bgsRoundIdeal d sig ri cur) (850 + 27 * bgsRoundCalls ri.val)
      (fun t res c =>
        t.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 202) ∧
        t.getReg .x9 = res.1 ∧ t.getReg .x18 = res.2.1.zeroExtend 64 ∧ t.getReg .x19 = quint64 res.2.2 ∧
        RegsPreserved bvRoundBodyClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ 850 + 27 * bgsRoundCalls ri.val ∧
        c.cycles ≤ 880 + (35 + ORACLE_QUERY_RISCV_CYCLES) * bgsRoundCalls ri.val ∧
        c.blocks = bgsRoundCalls ri.val ∧ c.calls = bgsRoundCalls ri.val) := by
  have hri12 := ri.isLt
  have how256 := (bgsOwner d ri).addr_lt
  have hlf16 := bgsRoundLf_lt d ri
  have how_addr : (BitVec.ofNat 64 ri.val <<< 3) + 0x1170#64 = ADDR_OWNERS + BitVec.ofNat 64 (8 * ri.val) := by
    apply BitVec.eq_of_toNat_eq; simp only [ADDR_OWNERS, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hed_addr : (BitVec.ofNat 64 ri.val <<< 3) + 0x1110#64 = ADDR_EDGES + BitVec.ofNat 64 (8 * ri.val) := by
    apply BitVec.eq_of_toNat_eq; simp only [ADDR_EDGES, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hoblH : bvSymRHdr.res.obligs s := by
    simp only [Result.obligs, bvSymRHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h8,
      show (3#64 : Word).toNat % 64 = 3 from rfl, how_addr, hed_addr, BitVec.add_zero]
    refine ⟨?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_OWNERS, ADDR_EDGES, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  have hstH := symRun_reloc bvSymRHdr bvIndepRHdr (bvSub 21 13 bvBlkRHdr rfl (by decide)) s hpc hoblH
  set s1 := bvSymRHdr.res.st.toState s (bvSymRHdr.res.pc.eval s + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 21)) - 0x1000#64)) with hs1
  have hregH : RegsPreserved [.x5, .x6, .x21, .x22, .x23, .x24, .x31] s s1 := SymState.regsPreserved (by decide) s _
  have hmemH : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bvMemNilRHdr s _
  have hs1_21 : s1.getReg .x21 = BitVec.ofNat 64 (bgsOwner d ri).addr := by
    rw [hs1, SymState.toState_getReg]
    simp only [bvSymRHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8,
      show (3#64 : Word).toNat % 64 = 3 from rfl, how_addr, BitVec.add_zero]; exact hd.2.2.2.2.1 ri
  have hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 (bgsRoundLf d ri) := by
    rw [hs1, SymState.toState_getReg]
    simp only [bvSymRHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8,
      show (3#64 : Word).toNat % 64 = 3 from rfl, hed_addr, BitVec.add_zero]; exact bgsRoundLf_mem s d hd ri
  have hs1_23 : s1.getReg .x23 = 4#64 := by rw [hs1, SymState.toState_getReg]; simp [bvSymRHdr.res, RegFile.get, E.eval]
  have hs1_24 : s1.getReg .x24 = 1#64 := by rw [hs1, SymState.toState_getReg]; simp [bvSymRHdr.res, RegFile.get, E.eval]
  have hs1_31 : s1.getReg .x31 = 0#64 := by rw [hs1, SymState.toState_getReg]; simp [bvSymRHdr.res, RegFile.get, E.eval]
  -- Dispatch `[33..53]` -> `s2` at `[54]` with `(s7, s8, s9, t6) = (rowDepth, bgsShape, bgsEdgeBase, rowHasGuard)`
  have hdisp : ∃ stD s2, stD ≤ 25 ∧ Steps verifyImage s stD stD s2 ∧
      s2.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 54) ∧
      s2.getReg .x21 = BitVec.ofNat 64 (bgsOwner d ri).addr ∧
      s2.getReg .x22 = BitVec.ofNat 64 (bgsRoundLf d ri) ∧
      s2.getReg .x23 = BitVec.ofNat 64 (rowDepth ri.val) ∧
      s2.getReg .x24 = BitVec.ofNat 64 (bgsShape ri).val ∧
      s2.getReg .x25 = BitVec.ofNat 64 (bgsEdgeBase ri) ∧
      s2.getReg .x31 = (if rowHasGuard ri.val then 1#64 else 0#64) ∧
      RegsPreserved [.x5, .x6, .x21, .x22, .x23, .x24, .x25, .x31] s s2 ∧ (∀ a, s2.getMem a = s.getMem a) := by
    by_cases h0 : ri.val = 0
    · have hs1_pc : s1.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 34) := by
        rw [hs1, SymState.toState_pc]; simp only [bvSymRHdr.res, E.eval, CmpOp.eval, h8, h0]; decide
      have hst0 := symRun_reloc bvSymR0 bvIndepR0 (bvSub 34 3 bvBlkR0 rfl (by decide)) s1 hs1_pc
        (by simp [Result.obligs, bvSymR0.res, Oblig.all])
      set s2 := bvSymR0.res.st.toState s1 (bvSymR0.res.pc.eval s1 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 34)) - 0x1000#64)) with hs2
      have hreg2 : RegsPreserved [.x24, .x25] s1 s2 := SymState.regsPreserved (by decide) s1 _
      refine ⟨_, s2, by simp [bvSymRHdr.res, bvSymR0.res], hstH.trans hst0,
        by rw [hs2, SymState.toState_pc]; simp only [bvSymR0.res, E.eval]; decide,
        (hreg2 .x21 (by decide)).trans hs1_21, (hreg2 .x22 (by decide)).trans hs1_22,
        by rw [hreg2 .x23 (by decide), hs1_23, h0]; rfl,
        by rw [hs2, SymState.toState_getReg]; simp [bvSymR0.res, RegFile.get, E.eval, bgsShape, h0],
        by rw [hs2, SymState.toState_getReg]; simp [bvSymR0.res, RegFile.get, E.eval, bgsEdgeBase, h0],
        by rw [hreg2 .x31 (by decide), hs1_31, h0]; rfl,
        hregH.trans hreg2 (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm),
        fun a => (SymState.memEq_of_nil bvMemNilR0 s1 _ a).trans (hmemH a)⟩
    · have hne0 : (BitVec.ofNat 64 ri.val == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
      have hs1_pc : s1.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 37) := by
        rw [hs1, SymState.toState_pc]; simp only [bvSymRHdr.res, E.eval, CmpOp.eval, bne, h8, hne0, Bool.not_false, ↓reduceIte]; decide
      have hstC5 := symRun_reloc bvSymChk5 bvIndepChk5 (bvSub 37 2 bvBlkChk5 rfl (by decide)) s1 hs1_pc
        (by simp [Result.obligs, bvSymChk5.res, Oblig.all])
      set s1a := bvSymChk5.res.st.toState s1 (bvSymChk5.res.pc.eval s1 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 37)) - 0x1000#64)) with hs1a
      have hregC5 : RegsPreserved [.x5] s1 s1a := SymState.regsPreserved (by decide) s1 _
      have hmemC5 : ∀ a, s1a.getMem a = s1.getMem a := SymState.memEq_of_nil bvMemNilChk5 s1 _
      have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 ri.val := (hregH .x8 (by decide)).trans h8
      by_cases h5 : ri.val = 5
      · have hs1a_pc : s1a.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 39) := by
          rw [hs1a, SymState.toState_pc]; simp only [bvSymChk5.res, E.eval, CmpOp.eval, hs1_8, h5]; decide
        have hst5 := symRun_reloc bvSymR5 bvIndepR5 (bvSub 39 4 bvBlkR5 rfl (by decide)) s1a hs1a_pc
          (by simp [Result.obligs, bvSymR5.res, Oblig.all])
        set s2 := bvSymR5.res.st.toState s1a (bvSymR5.res.pc.eval s1a + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 39)) - 0x1000#64)) with hs2
        have hreg2 : RegsPreserved [.x24, .x25, .x31] s1a s2 := SymState.regsPreserved (by decide) s1a _
        refine ⟨_, s2, by simp [bvSymRHdr.res, bvSymChk5.res, bvSymR5.res], (hstH.trans hstC5).trans hst5,
          by rw [hs2, SymState.toState_pc]; simp only [bvSymR5.res, E.eval]; decide,
          (hreg2 .x21 (by decide)).trans ((hregC5 .x21 (by decide)).trans hs1_21),
          (hreg2 .x22 (by decide)).trans ((hregC5 .x22 (by decide)).trans hs1_22),
          by rw [hreg2 .x23 (by decide), hregC5 .x23 (by decide), hs1_23, h5]; rfl,
          by rw [hs2, SymState.toState_getReg]; simp [bvSymR5.res, RegFile.get, E.eval, bgsShape, h5],
          by rw [hs2, SymState.toState_getReg]; simp [bvSymR5.res, RegFile.get, E.eval, bgsEdgeBase, h5],
          by rw [hs2, SymState.toState_getReg]; simp [bvSymR5.res, RegFile.get, E.eval, rowHasGuard, h5],
          (hregH.trans hregC5 (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)).trans hreg2 (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm),
          fun a => ((SymState.memEq_of_nil bvMemNilR5 s1a _ a).trans (hmemC5 a)).trans (hmemH a)⟩
      · have hne5 : (BitVec.ofNat 64 ri.val == 5#64) = false := by
          simp only [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h5 this
        have hs1a_pc : s1a.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 43) := by
          rw [hs1a, SymState.toState_pc]; simp only [bvSymChk5.res, E.eval, CmpOp.eval, bne, hs1_8, hne5, Bool.not_false, ↓reduceIte]; decide
        have hstC11 := symRun_reloc bvSymChk11 bvIndepChk11 (bvSub 43 2 bvBlkChk11 rfl (by decide)) s1a hs1a_pc
          (by simp [Result.obligs, bvSymChk11.res, Oblig.all])
        set s1b := bvSymChk11.res.st.toState s1a (bvSymChk11.res.pc.eval s1a + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 43)) - 0x1000#64)) with hs1b
        have hregC11 : RegsPreserved [.x5] s1a s1b := SymState.regsPreserved (by decide) s1a _
        have hmemC11 : ∀ a, s1b.getMem a = s1a.getMem a := SymState.memEq_of_nil bvMemNilChk11 s1a _
        have hs1a_8 : s1a.getReg .x8 = BitVec.ofNat 64 ri.val := (hregC5 .x8 (by decide)).trans hs1_8
        by_cases h11 : ri.val = 11
        · have hs1b_pc : s1b.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 45) := by
            rw [hs1b, SymState.toState_pc]; simp only [bvSymChk11.res, E.eval, CmpOp.eval, hs1a_8, h11]; decide
          have hst11 := symRun_reloc bvSymR11 bvIndepR11 (bvSub 45 5 bvBlkR11 rfl (by decide)) s1b hs1b_pc
            (by simp [Result.obligs, bvSymR11.res, Oblig.all])
          set s2 := bvSymR11.res.st.toState s1b (bvSymR11.res.pc.eval s1b + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 45)) - 0x1000#64)) with hs2
          have hreg2 : RegsPreserved [.x23, .x24, .x25, .x31] s1b s2 := SymState.regsPreserved (by decide) s1b _
          refine ⟨_, s2, by simp [bvSymRHdr.res, bvSymChk5.res, bvSymChk11.res, bvSymR11.res], ((hstH.trans hstC5).trans hstC11).trans hst11,
            by rw [hs2, SymState.toState_pc]; simp only [bvSymR11.res, E.eval]; decide,
            (hreg2 .x21 (by decide)).trans ((hregC11 .x21 (by decide)).trans ((hregC5 .x21 (by decide)).trans hs1_21)),
            (hreg2 .x22 (by decide)).trans ((hregC11 .x22 (by decide)).trans ((hregC5 .x22 (by decide)).trans hs1_22)),
            by rw [hs2, SymState.toState_getReg]; simp [bvSymR11.res, RegFile.get, E.eval, rowDepth, h11],
            by rw [hs2, SymState.toState_getReg]; simp [bvSymR11.res, RegFile.get, E.eval, bgsShape, h11],
            by rw [hs2, SymState.toState_getReg]; simp [bvSymR11.res, RegFile.get, E.eval, bgsEdgeBase, h11],
            by rw [hs2, SymState.toState_getReg]; simp [bvSymR11.res, RegFile.get, E.eval, rowHasGuard, h11],
            ((hregH.trans hregC5 (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)).trans hregC11 (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm)).trans hreg2 (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm),
            fun a => (((SymState.memEq_of_nil bvMemNilR11 s1b _ a).trans (hmemC11 a)).trans (hmemC5 a)).trans (hmemH a)⟩
        · have hne11 : (BitVec.ofNat 64 ri.val == 11#64) = false := by
            simp only [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h11 this
          have hs1b_pc : s1b.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 50) := by
            rw [hs1b, SymState.toState_pc]; simp only [bvSymChk11.res, E.eval, CmpOp.eval, bne, hs1a_8, hne11, Bool.not_false, ↓reduceIte]; decide
          have hstG1 := symRun_reloc bvSymGL1 bvIndepGL1 (bvSub 50 3 bvBlkGL1 rfl (by decide)) s1b hs1b_pc
            (by simp [Result.obligs, bvSymGL1.res, Oblig.all])
          set s1c := bvSymGL1.res.st.toState s1b (bvSymGL1.res.pc.eval s1b + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 50)) - 0x1000#64)) with hs1c
          have hregG1 : RegsPreserved [.x5, .x25] s1b s1c := SymState.regsPreserved (by decide) s1b _
          have hmemG1 : ∀ a, s1c.getMem a = s1b.getMem a := SymState.memEq_of_nil bvMemNilGL1 s1b _
          have hs1b_8 : s1b.getReg .x8 = BitVec.ofNat 64 ri.val := (hregC11 .x8 (by decide)).trans hs1a_8
          have hsh2 : BitVec.ofNat 64 ri.val <<< 2 = BitVec.ofNat 64 (4 * ri.val) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
          have hs1c_25 : s1c.getReg .x25 = BitVec.ofNat 64 (4 * ri.val) := by
            rw [hs1c, SymState.toState_getReg]
            simp only [bvSymGL1.res, RegFile.get, E.eval, BinOp.eval, hs1b_8, show (2#64 : Word).toNat % 64 = 2 from rfl, hsh2]
          have hult5 : (BitVec.ofNat 64 ri.val).ult 5#64 = decide (ri.val < 5) := by
            rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]; rfl
          by_cases hlt5 : ri.val < 5
          · refine ⟨_, s1c, by simp [bvSymRHdr.res, bvSymChk5.res, bvSymChk11.res, bvSymGL1.res], ((hstH.trans hstC5).trans hstC11).trans hstG1,
              by rw [hs1c, SymState.toState_pc]; simp only [bvSymGL1.res, E.eval, CmpOp.eval, hs1b_8, hult5, hlt5, decide_true, ↓reduceIte]; decide,
              (hregG1 .x21 (by decide)).trans ((hregC11 .x21 (by decide)).trans ((hregC5 .x21 (by decide)).trans hs1_21)),
              (hregG1 .x22 (by decide)).trans ((hregC11 .x22 (by decide)).trans ((hregC5 .x22 (by decide)).trans hs1_22)),
              by rw [hregG1 .x23 (by decide), hregC11 .x23 (by decide), hregC5 .x23 (by decide), hs1_23]; simp [rowDepth, h11],
              by rw [hregG1 .x24 (by decide), hregC11 .x24 (by decide), hregC5 .x24 (by decide), hs1_24]; simp [bgsShape, h0, h5, h11],
              by rw [hs1c_25]; simp [bgsEdgeBase, h0, h5, h11, hlt5],
              by rw [hregG1 .x31 (by decide), hregC11 .x31 (by decide), hregC5 .x31 (by decide), hs1_31]; simp [rowHasGuard, h5, h11],
              ((hregH.trans hregC5 (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)).trans hregC11 (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm)).trans hregG1 (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm),
              fun a => ((hmemG1 a).trans (hmemC11 a)).trans ((hmemC5 a).trans (hmemH a))⟩
          · have hs1c_pc : s1c.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 53) := by
              rw [hs1c, SymState.toState_pc]; simp only [bvSymGL1.res, E.eval, CmpOp.eval, hs1b_8, hult5, hlt5, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
            have hstG2 := symRun_reloc bvSymGL2 bvIndepGL2 (bvSub 53 1 bvBlkGL2 rfl (by decide)) s1c hs1c_pc
              (by simp [Result.obligs, bvSymGL2.res, Oblig.all])
            set s2 := bvSymGL2.res.st.toState s1c (bvSymGL2.res.pc.eval s1c + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 53)) - 0x1000#64)) with hs2
            have hregG2 : RegsPreserved [.x25] s1c s2 := SymState.regsPreserved (by decide) s1c _
            refine ⟨_, s2, by simp [bvSymRHdr.res, bvSymChk5.res, bvSymChk11.res, bvSymGL1.res, bvSymGL2.res],
              (((hstH.trans hstC5).trans hstC11).trans hstG1).trans hstG2,
              by rw [hs2, SymState.toState_pc]; simp only [bvSymGL2.res, E.eval]; decide,
              (hregG2 .x21 (by decide)).trans ((hregG1 .x21 (by decide)).trans ((hregC11 .x21 (by decide)).trans ((hregC5 .x21 (by decide)).trans hs1_21))),
              (hregG2 .x22 (by decide)).trans ((hregG1 .x22 (by decide)).trans ((hregC11 .x22 (by decide)).trans ((hregC5 .x22 (by decide)).trans hs1_22))),
              by rw [hregG2 .x23 (by decide), hregG1 .x23 (by decide), hregC11 .x23 (by decide), hregC5 .x23 (by decide), hs1_23]; simp [rowDepth, h11],
              by rw [hregG2 .x24 (by decide), hregG1 .x24 (by decide), hregC11 .x24 (by decide), hregC5 .x24 (by decide), hs1_24]; simp [bgsShape, h0, h5, h11],
              by rw [hs2, SymState.toState_getReg]; simp only [bvSymGL2.res, RegFile.get, E.eval, BinOp.eval, hs1c_25, bv_ofNat_add]; simp [bgsEdgeBase, h0, h5, h11, hlt5],
              by rw [hregG2 .x31 (by decide), hregG1 .x31 (by decide), hregC11 .x31 (by decide), hregC5 .x31 (by decide), hs1_31]; simp [rowHasGuard, h5, h11],
              (((hregH.trans hregC5 (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)).trans hregC11 (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm)).trans hregG1 (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm)).trans hregG2 (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm),
              fun a => (((SymState.memEq_of_nil bvMemNilGL2 s1c _ a).trans (hmemG1 a)).trans (hmemC11 a)).trans ((hmemC5 a).trans (hmemH a))⟩
  obtain ⟨stD, s2, hstD_le, hstD, hs2_pc, hs2_21, hs2_22, hs2_23, hs2_24, hs2_25, hs2_31, hregD, hmemD⟩ := hdisp
  have hs2_8 := (hregD .x8 (by decide)).trans h8
  have hs2_20 := (hregD .x20 (by decide)).trans h20
  have hro2 : RodataAt s2 := hro.of_getMem_eq fun a _ => hmemD a
  have hd2 : DecodedInMem s2 d := hd.of_memEqOutside (ranges := []) (fun a _ => hmemD a) (fun _ h => by cases h)
  have hsig2 : SigInMem s2 sig := SigInMem.of_memEqOutside (ranges := []) hsig (fun a _ => hmemD a) (fun _ h => by cases h)
  -- Guard stage `[54..91]` -> `s5` at `[92]` with `(a2, a3, a4) = gTop`
  set gIdeal : OracleComp HashSpec NodeC :=
    if rowHasGuard ri.val then
      chainIdealC (w0BgsGuard ri.val (bgsOwner d ri).addr (bgsRoundLf d ri) 0) (BitVec.ofNat 64 d.pos.val)
        24 (rowCap ri.val (rowDepth ri.val) - bgsRoundDig d ri (rowDepth ri.val)) (bgsRoundGuard sig ri)
        (bgsRoundDig d ri (rowDepth ri.val))
    else pure zeroNodeC
  set gCalls : Nat := if rowHasGuard ri.val then bgsRoundDig d ri (rowDepth ri.val) else 0
  have hguard : SimRun verifyImage s2 gIdeal (50 + 27 * gCalls)
      (fun t gTop c =>
        t.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 92) ∧
        t.getReg .x12 = gTop.1 ∧ t.getReg .x13 = gTop.2.1.zeroExtend 64 ∧ t.getReg .x14 = quint64 gTop.2.2 ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s2 t ∧
        MemEqOutside hashBufRange s2 t ∧
        c.steps ≤ 50 + 27 * gCalls ∧
        c.cycles ≤ 50 + (35 + ORACLE_QUERY_RISCV_CYCLES) * gCalls ∧
        c.blocks = gCalls ∧ c.calls = gCalls) := by
    have hstGB := symRun_reloc bvSymGBr bvIndepGBr (bvSub 54 1 bvBlkGBr rfl (by decide)) s2 hs2_pc
      (by simp [Result.obligs, bvSymGBr.res, Oblig.all])
    set s2a := bvSymGBr.res.st.toState s2 (bvSymGBr.res.pc.eval s2 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 54)) - 0x1000#64)) with hs2a
    have hregGB : ∀ r, s2a.getReg r = s2.getReg r := fun r => by rw [hs2a, SymState.toState_getReg]; cases r <;> rfl
    have hmemGB : ∀ a, s2a.getMem a = s2.getMem a := SymState.memEq_of_nil bvMemNilGBr s2 _
    by_cases hg : rowHasGuard ri.val = true
    · have hs2a_pc : s2a.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 55) := by
        rw [hs2a, SymState.toState_pc]; simp only [bvSymGBr.res, E.eval, CmpOp.eval, hs2_31, hg, ↓reduceIte]; decide
      have hdep5 : rowDepth ri.val < 5 := by fin_cases ri <;> decide
      have hsh_lt := (bgsShape ri).isLt
      have hgcap_le := rowCap_le_16 ri (rowDepth ri.val)
      have hgdig_le : bgsRoundDig d ri (rowDepth ri.val) ≤ rowCap ri.val (rowDepth ri.val) :=
        bgsRoundDig_le d ri (rowDepth ri.val) (by simp [hg])
      have hgb_pos : 1 ≤ bgsEdgeBase ri ∧ bgsEdgeBase ri ≤ 46 := by fin_cases ri <;> simp [rowHasGuard] at hg <;> simp [bgsEdgeBase]
      have hgnarr_addr : ((BitVec.ofNat 64 (bgsEdgeBase ri) + 0xffffffffffffffff#64) <<< 5) + 0x2000#64 =
          ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri - 1)) := by
        apply BitVec.eq_of_toNat_eq
        have hsub : BitVec.ofNat 64 (bgsEdgeBase ri) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (bgsEdgeBase ri - 1) := by
          rw [show bgsEdgeBase ri = (bgsEdgeBase ri - 1) + 1 by omega]; exact bv_succ_add_neg1 _
        rw [hsub]; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
      have hgnarr_addr8 : ((BitVec.ofNat 64 (bgsEdgeBase ri) + 0xffffffffffffffff#64) <<< 5) + 0x2008#64 =
          ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri - 1) + 8) := by
        apply BitVec.eq_of_toNat_eq
        have hsub : BitVec.ofNat 64 (bgsEdgeBase ri) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (bgsEdgeBase ri - 1) := by
          rw [show bgsEdgeBase ri = (bgsEdgeBase ri - 1) + 1 by omega]; exact bv_succ_add_neg1 _
        rw [hsub]; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
      have hgnarr_addr16 : ((BitVec.ofNat 64 (bgsEdgeBase ri) + 0xffffffffffffffff#64) <<< 5) + 0x2010#64 =
          ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri - 1) + 16) := by
        apply BitVec.eq_of_toNat_eq
        have hsub : BitVec.ofNat 64 (bgsEdgeBase ri) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (bgsEdgeBase ri - 1) := by
          rw [show bgsEdgeBase ri = (bgsEdgeBase ri - 1) + 1 by omega]; exact bv_succ_add_neg1 _
        rw [hsub]; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
      have hgcap_addr : (BitVec.ofNat 64 (bgsShape ri).val <<< 3) + 0xfffd70#64 + BitVec.ofNat 64 (rowDepth ri.val) =
          DATA_BASE + BitVec.ofNat 64 (544 + 8 * (bgsShape ri).val + rowDepth ri.val) := by
        fin_cases ri <;> decide
      have hgdig_addr : (BitVec.ofNat 64 ri.val <<< 6) + (BitVec.ofNat 64 (rowDepth ri.val) <<< 3) + 0x1200#64 =
          ADDR_DIGS + BitVec.ofNat 64 (64 * ri.val + 8 * rowDepth ri.val) := by
        apply BitVec.eq_of_toNat_eq
        simp only [ADDR_DIGS, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
      -- `bvSymGPre1` `[55..66]` + `LBU t2, 0(t0)` `[67]` + `bvSymGPre2` `[68..83]` + JAL `run_chain_c` `[84]`
      have hoblGP1 : bvSymGPre1.res.obligs s2a := by
        simp only [Result.obligs, bvSymGPre1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hregGB, hs2_25, show (5#64 : Word).toNat % 64 = 5 from rfl, hgnarr_addr, hgnarr_addr8, hgnarr_addr16, BitVec.add_zero]
        refine ⟨?_, ?_, ?_⟩ <;>
          (apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
      have hstGP1 := symRun_reloc bvSymGPre1 bvIndepGPre1 (bvSub 55 12 bvBlkGPre1 rfl (by decide)) s2a hs2a_pc hoblGP1
      set s3a := bvSymGPre1.res.st.toState s2a (bvSymGPre1.res.pc.eval s2a + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 55)) - 0x1000#64)) with hs3a
      have hs3a_pc : s3a.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 67) := by
        rw [hs3a, SymState.toState_pc]; simp only [bvSymGPre1.res, E.eval]; decide
      have hregGP1 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s2a s3a := SymState.regsPreserved (by decide) s2a _
      have hmemGP1 : ∀ a, s3a.getMem a = s2a.getMem a := SymState.memEq_of_nil bvMemNilGPre1 s2a _
      have hgnarr := bgsRoundGuard_narr s2 sig hsig2 ri hg
      have hs3a_5 : s3a.getReg .x5 = DATA_BASE + BitVec.ofNat 64 (544 + 8 * (bgsShape ri).val + rowDepth ri.val) := by
        rw [hs3a, SymState.toState_getReg]
        simp only [bvSymGPre1.res, RegFile.get, E.eval, BinOp.eval, hregGB, hs2_23, hs2_24,
          show (3#64 : Word).toNat % 64 = 3 from rfl,
          show (0x1000000#64 + 0xfffffffffffffd70#64 : Word) = 0xfffd70#64 from rfl]
        exact hgcap_addr
      have hs3a_10 : s3a.getReg .x10 = (bgsRoundGuard sig ri).1 := by
        rw [hs3a, SymState.toState_getReg]
        simp only [bvSymGPre1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hregGB, hs2_25,
          show (5#64 : Word).toNat % 64 = 5 from rfl, hgnarr_addr, BitVec.add_zero, hmemGB]; exact hgnarr.1
      have hs3a_11 : s3a.getReg .x11 = (bgsRoundGuard sig ri).2.1.zeroExtend 64 := by
        rw [hs3a, SymState.toState_getReg]
        simp only [bvSymGPre1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hregGB, hs2_25,
          show (5#64 : Word).toNat % 64 = 5 from rfl, hgnarr_addr8, hmemGB]; exact hgnarr.2.1
      have hs3a_12 : s3a.getReg .x12 = quint64 (bgsRoundGuard sig ri).2.2 := by
        rw [hs3a, SymState.toState_getReg]
        simp only [bvSymGPre1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hregGB, hs2_25,
          show (5#64 : Word).toNat % 64 = 5 from rfl, hgnarr_addr16, hmemGB]; exact hgnarr.2.2
      have hflbuG : fetch verifyImage s3a = some (.base (.LBU .x7 .x5 0#12)) := by
        rw [CodeAt.fetch_at codeAt_VF_bgs_verify 67 0x0002c383#32 rfl s3a hs3a_pc]; rfl
      have hv_lbuG : accessValid (s3a.getReg .x5 + signExtend12 0#12) 1 = true := by
        rw [hs3a_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        apply accessValid_of_nat <;> (simp only [DATA_BASE, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      have hstLbuG := Steps.of_lbu hflbuG hv_lbuG
      set s3b := (s3a.setReg .x7 ((s3a.getByte (s3a.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s3a.pc + 4#64) with hs3b
      have hs3b_pc : s3b.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 68) := by
        change s3a.pc + 4#64 = _; rw [hs3a_pc]; decide
      have hgcap_b : (s2.getByte (DATA_BASE + BitVec.ofNat 64 (544 + 8 * (bgsShape ri).val + rowDepth ri.val))).zeroExtend 64 =
          BitVec.ofNat 64 (rowCap ri.val (rowDepth ri.val)) := by
        rw [hro2.shapeCap (bgsShape ri) ⟨rowDepth ri.val, hdep5⟩,
          shapeCapByte_eq_rowCap ri ⟨rowDepth ri.val, hdep5⟩ (by simp [hg])]
        exact bv_ofNat_zext8 _ (by dsimp only; omega)
      have hs3b_7 : s3b.getReg .x7 = BitVec.ofNat 64 (rowCap ri.val (rowDepth ri.val)) := by
        rw [hs3b, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
          hs3a_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        simpa only [MachineState.getByte, hmemGP1, hmemGB] using hgcap_b
      have hregGP1b : RegsPreserved [.x7] s3a s3b := fun r hr => by
        rw [hs3b, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3a .x7 r _ (fun heq => hr (by subst heq; simp))]
      have hmemGP1b : ∀ a, s3b.getMem a = s2.getMem a := fun a => (hmemGP1 a).trans (hmemGB a)
      have hoblGP2 : bvSymGPre2.res.obligs s3b := by
        simp only [Result.obligs, bvSymGPre2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hregGP1b .x8 (by decide), hregGP1 .x8 (by decide), hregGB .x8, hs2_8,
          hregGP1b .x23 (by decide), hregGP1 .x23 (by decide), hregGB .x23, hs2_23,
          show (3#64 : Word).toNat % 64 = 3 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl,
          hgdig_addr, BitVec.add_zero]
        apply accessValid_of_nat <;> (simp only [ADDR_DIGS, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      have hstGP2 := symRun_reloc bvSymGPre2 bvIndepGPre2 (bvSub 68 16 bvBlkGPre2 rfl (by decide)) s3b hs3b_pc hoblGP2
      set s3 := bvSymGPre2.res.st.toState s3b (bvSymGPre2.res.pc.eval s3b + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 68)) - 0x1000#64)) with hs3
      have hs3_pc : s3.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 84) := by
        rw [hs3, SymState.toState_pc]; simp only [bvSymGPre2.res, E.eval]; decide
      have hregGP2 : RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17] s3b s3 := SymState.regsPreserved (by decide) s3b _
      have hregGP : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s2a s3 := fun r hr => by
        rw [hregGP2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hregGP1b r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hregGP1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
      have hmemGP : ∀ a, s3.getMem a = s2a.getMem a := fun a => (SymState.memEq_of_nil bvMemNilGPre2 s3b _ a).trans (hmemGP1 a)
      have hstGP := (hstGP1.trans hstLbuG).trans hstGP2
      have hfjG : fetch verifyImage s3 = some (.base (.JAL .x1 (-2596#21))) := by
        rw [CodeAt.fetch_at codeAt_VF_bgs_verify 84 0xddcff0ef#32 rfl s3 hs3_pc]; rfl
      have hstJG := Steps.of_jal_ra hfjG
      set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 (-2596#21)) with hs4
      have hgdig_m := bgsRoundDig_mem s2 d hd2 ri (rowDepth ri.val) (by simp [hg])
      have hrunG := runChainC_spec codeAt_VF_run_chain_c s4 (by change s3.pc + _ = _; rw [hs3_pc]; decide)
        (w0BgsGuard ri.val (bgsOwner d ri).addr (bgsRoundLf d ri) 0) (BitVec.ofNat 64 d.pos.val)
        24 (rowCap ri.val (rowDepth ri.val) - bgsRoundDig d ri (rowDepth ri.val)) (bgsRoundDig d ri (rowDepth ri.val))
        (by decide) (by omega) (bgsRoundGuard sig ri)
        (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hregGP2 .x10 (by decide), hregGP1b .x10 (by decide)]; exact hs3a_10)
        (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hregGP2 .x11 (by decide), hregGP1b .x11 (by decide)]; exact hs3a_11)
        (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hregGP2 .x12 (by decide), hregGP1b .x12 (by decide)]; exact hs3a_12)
        (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg]
            simp only [bvSymGPre2.res, RegFile.get, E.eval, BinOp.eval,
              hregGP1b .x8 (by decide), hregGP1 .x8 (by decide), hregGB .x8, hs2_8,
              hregGP1b .x21 (by decide), hregGP1 .x21 (by decide), hregGB .x21, hs2_21,
              hregGP1b .x22 (by decide), hregGP1 .x22 (by decide), hregGB .x22, hs2_22,
              show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
              show (20#64 : Word).toNat % 64 = 20 from rfl]
            exact w0BgsGuard_rv64 ri.val (bgsOwner d ri).addr (bgsRoundLf d ri) (by omega) how256 hlf16)
        (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg]; simp [bvSymGPre2.res, RegFile.get, E.eval, hregGP1b .x20 (by decide), hregGP1 .x20 (by decide), hregGB .x20, hs2_20])
        (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg]; simp [bvSymGPre2.res, RegFile.get, E.eval])
        (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg]
            simp only [bvSymGPre2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
              hregGP1b .x8 (by decide), hregGP1 .x8 (by decide), hregGB .x8, hs2_8,
              hregGP1b .x23 (by decide), hregGP1 .x23 (by decide), hregGB .x23, hs2_23,
              show (3#64 : Word).toNat % 64 = 3 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl,
              hgdig_addr, BitVec.add_zero, hmemGP1b, hs3b_7, hgdig_m]
            exact bv_ofNat_sub hgdig_le (by omega))
        (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg]
            simp only [bvSymGPre2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
              hregGP1b .x8 (by decide), hregGP1 .x8 (by decide), hregGB .x8, hs2_8,
              hregGP1b .x23 (by decide), hregGP1 .x23 (by decide), hregGB .x23, hs2_23,
              show (3#64 : Word).toNat % 64 = 3 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl,
              hgdig_addr, BitVec.add_zero, hmemGP1b]; exact hgdig_m)
      have hgp := (SimRun.steps_then ((hstGB.trans hstGP).trans hstJG) hrunG).then_steps_var (M := 4)
        (Q := fun t gTop c =>
          t.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 92) ∧
          t.getReg .x12 = gTop.1 ∧ t.getReg .x13 = gTop.2.1.zeroExtend 64 ∧ t.getReg .x14 = quint64 gTop.2.2 ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s2 t ∧
          MemEqOutside hashBufRange s2 t ∧
          c.steps ≤ 50 + 27 * gCalls ∧
          c.cycles ≤ 50 + (35 + ORACLE_QUERY_RISCV_CYCLES) * gCalls ∧
          c.blocks = gCalls ∧ c.calls = gCalls) (fun s5 gTop cG hPG _ => by
        obtain ⟨cG', ⟨hs5_pc, hs5_10, hs5_11, hs5_12, hregG, hmemG, hcG_st, hcG_cyc, hcG_blk, hcG_cal⟩, _, rfl⟩ := hPG
        have hs5_pc' : s5.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 85) := by
          rw [hs5_pc, hs4, jal_getReg_x1, hs3_pc]; decide
        have hstPost := symRun_reloc bvSymGPost bvIndepGPost (bvSub 85 4 bvBlkGPost rfl (by decide)) s5 hs5_pc'
          (by simp [Result.obligs, bvSymGPost.res, Oblig.all])
        set s6 := bvSymGPost.res.st.toState s5 (bvSymGPost.res.pc.eval s5 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 85)) - 0x1000#64)) with hs6
        have hregPost : RegsPreserved [.x12, .x13, .x14] s5 s6 := SymState.regsPreserved (by decide) s5 _
        have hmemPost : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil bvMemNilGPost s5 _
        refine ⟨4, 4, s6, le_rfl, Steps.of_eq hstPost (by simp [bvSymGPost.res]) (by simp [bvSymGPost.res]),
          by rw [hs6, SymState.toState_pc]; simp only [bvSymGPost.res, E.eval]; decide,
          by rw [hs6, SymState.toState_getReg]; simp [bvSymGPost.res, RegFile.get, E.eval, hs5_10],
          by rw [hs6, SymState.toState_getReg]; simp [bvSymGPost.res, RegFile.get, E.eval, hs5_11],
          by rw [hs6, SymState.toState_getReg]; simp [bvSymGPost.res, RegFile.get, E.eval, hs5_12],
          fun r hr => by
            have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
            rw [hregPost r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregG r (fun hm => hr (reg_mem_of_subset rfl hm)), hs4, jal_getReg_ne _ _ _ hr1,
              hregGP r hr, hregGB r],
          fun a ha => by rw [hmemPost, hmemG a ha, hs4, jal_getMem, hmemGP, hmemGB],
          by simp only [ExecCost.add, bvSymGBr.res, bvSymGPre1.res, bvSymGPre2.res, gCalls, hg, ↓reduceIte] at hcG_st ⊢; omega,
          by simp only [ExecCost.add, bvSymGBr.res, bvSymGPre1.res, bvSymGPre2.res, gCalls, hg, ↓reduceIte] at hcG_cyc ⊢; omega,
          by simp [ExecCost.add, hcG_blk, gCalls, hg],
          by simp [ExecCost.add, hcG_cal, gCalls, hg]⟩)
      simpa only [gIdeal, hg, ↓reduceIte] using hgp.conseq (by simp [bvSymGBr.res, bvSymGPre1.res, bvSymGPre2.res, gCalls, hg]; omega) (fun _ _ _ h _ => h)
    · have hs2a_pc : s2a.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 89) := by
        rw [hs2a, SymState.toState_pc]; simp only [bvSymGBr.res, E.eval, CmpOp.eval, hs2_31, hg, ↓reduceIte]; decide
      have hstNG := symRun_reloc bvSymNoG bvIndepNoG (bvSub 89 3 bvBlkNoG rfl (by decide)) s2a hs2a_pc
        (by simp [Result.obligs, bvSymNoG.res, Oblig.all])
      set s3 := bvSymNoG.res.st.toState s2a (bvSymNoG.res.pc.eval s2a + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 89)) - 0x1000#64)) with hs3
      have hregNG : RegsPreserved [.x12, .x13, .x14] s2a s3 := SymState.regsPreserved (by decide) s2a _
      have hmemNG : ∀ a, s3.getMem a = s2a.getMem a := SymState.memEq_of_nil bvMemNilNoG s2a _
      change SimRun verifyImage s2 (if rowHasGuard ri.val then _ else pure zeroNodeC) _ _
      rw [if_neg hg]
      exact (SimRun.of_steps_val zeroNodeC (hstGB.trans hstNG)).conseq (by simp [bvSymGBr.res, bvSymNoG.res]; omega) (by
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          refine ⟨by rw [hs3, SymState.toState_pc]; simp only [bvSymNoG.res, E.eval]; decide,
            by rw [hs3, SymState.toState_getReg]; simp [bvSymNoG.res, RegFile.get, E.eval, zeroNodeC],
            by rw [hs3, SymState.toState_getReg]; simp [bvSymNoG.res, RegFile.get, E.eval, zeroNodeC],
            by rw [hs3, SymState.toState_getReg]; simp [bvSymNoG.res, RegFile.get, E.eval, zeroNodeC, quint64],
            fun r hr => (hregNG r (fun hm => hr (reg_mem_of_subset rfl hm))).trans (hregGB r),
            fun a _ => (hmemNG a).trans (hmemGB a),
            by simp [bvSymGBr.res, bvSymNoG.res]; omega, by simp [bvSymGBr.res, bvSymNoG.res]; omega,
            by simp [gCalls, hg], by simp [gCalls, hg]⟩)
  -- Compose `hstD` + `hguard` → leaf `[92..107]` → `bv_climb_loop_spec`!
  have hdep_pos : 0 < rowDepth ri.val := by fin_cases ri <;> decide
  have hdep_le : rowDepth ri.val ≤ 4 := by fin_cases ri <;> decide
  have htot := bgsRound_total_calls d ri
  set sumClimb : Nat := ∑ k : Fin (rowDepth ri.val),
    (rowCap ri.val (rowDepth ri.val - 1 - k.val) + bgsRoundDig d ri (rowDepth ri.val - 1 - k.val) + 1)
  have hsum_eq : gCalls + 1 + sumClimb = bgsRoundCalls ri.val := htot
  have h1 := SimRun.steps_then hstD hguard
  rw [bgsRoundIdeal_eq]
  refine (SimRun.bind_flat h1 (m₂ := 47 + 178 * rowDepth ri.val + 27 * sumClimb)
    (Q := fun t res c =>
      t.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 202) ∧
      t.getReg .x9 = res.1 ∧ t.getReg .x18 = res.2.1.zeroExtend 64 ∧ t.getReg .x19 = quint64 res.2.2 ∧
      RegsPreserved bvRoundBodyClob s t ∧
      MemEqOutside hashBufRange s t ∧
      c.steps ≤ 850 + 27 * bgsRoundCalls ri.val ∧
      c.cycles ≤ 880 + (35 + ORACLE_QUERY_RISCV_CYCLES) * bgsRoundCalls ri.val ∧
      c.blocks = bgsRoundCalls ri.val ∧ c.calls = bgsRoundCalls ri.val)
    (ideal₂ := fun gTop => do
      let leafAns ← qQuery (reqBgsLeaf ri.val (bgsOwner d ri).addr (bgsRoundLf d ri) (BitVec.ofNat 64 d.pos.val) gTop cur)
      bgsClimbLoopIdeal d sig ri (rowDepth ri.val) 0 (loNodeC leafAns))
    (fun s5 gTop c1 hP1 _ => by
      obtain ⟨c1', ⟨hs5_pc, hs5_12, hs5_13, hs5_14, hregG, hmemG, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩, _, hc1_eq⟩ := hP1
      have hreg05 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21, .x22, .x23, .x24, .x25, .x28, .x29, .x30, .x31] s s5 :=
        hregD.trans hregG (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)
      have hmem05 : MemEqOutside hashBufRange s s5 := fun a ha => (hmemG a ha).trans (hmemD a)
      obtain ⟨hro5, hd5, hsig5⟩ := bv_mem_preserves s s5 hmem05 d sig hro hd hsig
      have hs5_8 := (hreg05 .x8 (by decide)).trans h8
      have hs5_9 := (hreg05 .x9 (by decide)).trans h9
      have hs5_18 := (hreg05 .x18 (by decide)).trans h18
      have hs5_19 := (hreg05 .x19 (by decide)).trans h19
      have hs5_20 := (hreg05 .x20 (by decide)).trans h20
      have hs5_21 := (hregG .x21 (by decide)).trans hs2_21
      have hs5_22 := (hregG .x22 (by decide)).trans hs2_22
      have hs5_23 := (hregG .x23 (by decide)).trans hs2_23
      have hs5_24 := (hregG .x24 (by decide)).trans hs2_24
      have hs5_25 := (hregG .x25 (by decide)).trans hs2_25
      have hstLP := symRun_reloc bvSymLeafPre bvIndepLeafPre (bvSub 92 10 bvBlkLeafPre rfl (by decide)) s5 hs5_pc
        (by simp [Result.obligs, bvSymLeafPre.res, Oblig.all])
      set s6 := bvSymLeafPre.res.st.toState s5 (bvSymLeafPre.res.pc.eval s5 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 92)) - 0x1000#64)) with hs6
      have hs6_pc : s6.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 102) := by
        rw [hs6, SymState.toState_pc]; simp only [bvSymLeafPre.res, E.eval]; decide
      have hregLP : RegsPreserved [.x5, .x10, .x11, .x15, .x16, .x17] s5 s6 := SymState.regsPreserved (by decide) s5 _
      have hmemLP : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil bvMemNilLeafPre s5 _
      have hfjL : fetch verifyImage s6 = some (.base (.JAL .x1 (-2812#21))) := by
        rw [CodeAt.fetch_at codeAt_VF_bgs_verify 102 0xd04ff0ef#32 rfl s6 hs6_pc]; rfl
      have hstJL := Steps.of_jal_ra hfjL
      set s7 := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 (-2812#21)) with hs7
      have hhmL := hashMergeC_spec codeAt_VF_hash_merge_c s7 (by change s6.pc + _ = _; rw [hs6_pc]; decide)
        (w0BgsLeaf ri.val (bgsOwner d ri).addr (bgsRoundLf d ri)) (BitVec.ofNat 64 d.pos.val) gTop cur
        (by rw [hs7, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]
            simp only [bvSymLeafPre.res, RegFile.get, E.eval, BinOp.eval, hs5_8, hs5_21, hs5_22,
              show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
              show (20#64 : Word).toNat % 64 = 20 from rfl]
            exact w0BgsLeaf_rv64 ri.val (bgsOwner d ri).addr (bgsRoundLf d ri) (by omega) how256 hlf16)
        (by rw [hs7, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]; simp [bvSymLeafPre.res, RegFile.get, E.eval, hs5_20])
        (by rw [hs7, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]; simp [bvSymLeafPre.res, RegFile.get, E.eval, hs5_12])
        (by rw [hs7, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]; simp [bvSymLeafPre.res, RegFile.get, E.eval, hs5_13])
        (by rw [hs7, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]; simp [bvSymLeafPre.res, RegFile.get, E.eval, hs5_14])
        (by rw [hs7, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]; simp [bvSymLeafPre.res, RegFile.get, E.eval, hs5_9])
        (by rw [hs7, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]; simp [bvSymLeafPre.res, RegFile.get, E.eval, hs5_18])
        (by rw [hs7, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]; simp [bvSymLeafPre.res, RegFile.get, E.eval, hs5_19])
      refine (SimRun.bind_flat (SimRun.steps_then (hstLP.trans hstJL) hhmL) (m₂ := 20 + 178 * rowDepth ri.val + 27 * sumClimb)
        (Q := fun t res c2 =>
          t.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 202) ∧
          t.getReg .x9 = res.1 ∧ t.getReg .x18 = res.2.1.zeroExtend 64 ∧ t.getReg .x19 = quint64 res.2.2 ∧
          RegsPreserved bvRoundBodyClob s t ∧
          MemEqOutside hashBufRange s t ∧
          (c1.add c2).steps ≤ 850 + 27 * bgsRoundCalls ri.val ∧
          (c1.add c2).cycles ≤ 880 + (35 + ORACLE_QUERY_RISCV_CYCLES) * bgsRoundCalls ri.val ∧
          (c1.add c2).blocks = bgsRoundCalls ri.val ∧ (c1.add c2).calls = bgsRoundCalls ri.val)
        (fun s8 leafAns cL hPL _ => by
          obtain ⟨cL', ⟨hs8_pc, hm0, hm8, hm16, hm24, hregHM, hmemHM, rfl⟩, _, rfl⟩ := hPL
          have hs8_pc' : s8.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 103) := by
            rw [hs8_pc, hs7, jal_getReg_x1, hs6_pc]; decide
          have hfjH : fetch verifyImage s8 = some (.base (.JAL .x1 (-2936#21))) := by
            rw [CodeAt.fetch_at codeAt_VF_bgs_verify 103 0xc88ff0ef#32 rfl s8 hs8_pc']; rfl
          have hstJH := Steps.of_jal_ra hfjH
          set s9 := (s8.setReg .x1 (s8.pc + 4#64)).setPC (s8.pc + signExtend21 (-2936#21)) with hs9
          obtain ⟨s10, hstHNC, hs10_pc, hs10_10, hs10_11, hs10_12, hregHNC, hmemHNC⟩ :=
            houtNodeC_spec codeAt_VF_hout_nodec s9 (by change s8.pc + _ = _; rw [hs8_pc']; decide) leafAns
              (by rw [hs9, jal_getMem]; exact hm0) (by rw [hs9, jal_getMem]; exact hm8)
              (by rw [hs9, jal_getMem]; exact hm16) (by rw [hs9, jal_getMem]; exact hm24)
          have hs10_pc' : s10.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 104) := by
            rw [hs10_pc, hs9, jal_getReg_x1, hs8_pc']; decide
          have hstLPost := symRun_reloc bvSymLeafPost bvIndepLeafPost (bvSub 104 4 bvBlkLeafPost rfl (by decide)) s10 hs10_pc'
            (by simp [Result.obligs, bvSymLeafPost.res, Oblig.all])
          set s11 := bvSymLeafPost.res.st.toState s10 (bvSymLeafPost.res.pc.eval s10 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 104)) - 0x1000#64)) with hs11
          have hs11_pc : s11.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 108) := by
            rw [hs11, SymState.toState_pc]; simp only [bvSymLeafPost.res, E.eval]; decide
          have hregLPost : RegsPreserved [.x9, .x18, .x19, .x26] s10 s11 := SymState.regsPreserved (by decide) s10 _
          have hmemLPost : ∀ a, s11.getMem a = s10.getMem a := SymState.memEq_of_nil bvMemNilLeafPost s10 _
          have hreg5_11 : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x15, .x16, .x17, .x18, .x19, .x26] s5 s11 := fun r hr => by
            have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
            rw [hregLPost r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregHNC r (fun hm => hr (reg_mem_of_subset rfl hm)), hs9, jal_getReg_ne _ _ _ hr1,
              hregHM r (fun hm => hr (reg_mem_of_subset rfl hm)), hs7, jal_getReg_ne _ _ _ hr1,
              hregLP r (fun hm => hr (reg_mem_of_subset rfl hm))]
          have hmem5_11 : MemEqOutside hashBufRange s5 s11 := fun a ha => by
            rw [hmemLPost, hmemHNC, hs9, jal_getMem, hmemHM a ha, hs7, jal_getMem, hmemLP]
          obtain ⟨hro11, hd11, hsig11⟩ := bv_mem_preserves s5 s11 hmem5_11 d sig hro5 hd5 hsig5
          have hcl := bv_climb_loop_spec d sig ri (rowDepth ri.val) 0 (by omega) hdep_pos (loNodeC leafAns) s11 hs11_pc
            hro11 hd11 hsig11 ((hreg5_11 .x8 (by decide)).trans hs5_8)
            (by rw [hs11, SymState.toState_getReg]; simp [bvSymLeafPost.res, RegFile.get, E.eval, hs10_10])
            (by rw [hs11, SymState.toState_getReg]; simp [bvSymLeafPost.res, RegFile.get, E.eval, hs10_11])
            (by rw [hs11, SymState.toState_getReg]; simp [bvSymLeafPost.res, RegFile.get, E.eval, hs10_12])
            ((hreg5_11 .x20 (by decide)).trans hs5_20) ((hreg5_11 .x21 (by decide)).trans hs5_21)
            ((hreg5_11 .x22 (by decide)).trans hs5_22) ((hreg5_11 .x23 (by decide)).trans hs5_23)
            ((hreg5_11 .x24 (by decide)).trans hs5_24) ((hreg5_11 .x25 (by decide)).trans hs5_25)
            (by rw [hs11, SymState.toState_getReg]; simp [bvSymLeafPost.res, RegFile.get, E.eval])
          refine (SimRun.steps_then ((hstJH.trans hstHNC).trans hstLPost) hcl).conseq
            (by have hlp : bvSymLeafPost.res.steps = 4 := rfl; rw [hlp]; simp only [Nat.zero_add, sumClimb]; omega) ?_
          rintro t res cCl ⟨cCl', ⟨htpc, ht9, ht18, ht19, hregCl, hmemCl, hcCl_st, hcCl_cyc, hcCl_blk, hcCl_cal⟩, _, rfl⟩ _
          have hsum_z : (∑ j : Fin (rowDepth ri.val),
              (rowCap ri.val (rowDepth ri.val - 1 - (0 + j.val)) + bgsRoundDig d ri (rowDepth ri.val - 1 - (0 + j.val)) + 1)) = sumClimb := by
            simp only [Nat.zero_add, sumClimb]
          rw [hsum_z] at hcCl_st hcCl_cyc hcCl_blk hcCl_cal
          refine ⟨htpc, ht9, ht18, ht19, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro r hr
            rw [hregCl r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hreg5_11 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hreg05 r (fun hm => hr (reg_mem_of_subset rfl hm))]
          · intro a ha; rw [hmemCl a ha, hmem5_11 a ha, hmem05 a ha]
          · rw [hc1_eq]; simp only [ExecCost.add, bvSymLeafPre.res, bvSymLeafPost.res] at hc1_st hcCl_st ⊢; omega
          · rw [hc1_eq]; simp only [ExecCost.add, bvSymLeafPre.res, bvSymLeafPost.res, ORACLE_QUERY_RISCV_CYCLES] at hc1_cyc hcCl_cyc ⊢; omega
          · rw [hc1_eq]; simp only [ExecCost.add, hc1_blk, hcCl_blk, hsum_eq]; omega
          · rw [hc1_eq]; simp only [ExecCost.add, hc1_cal, hcCl_cal, hsum_eq]; omega)).conseq (by have hlp : bvSymLeafPre.res.steps = 10 := rfl; rw [hlp]; omega) (fun _ _ _ h _ => h))).conseq (by omega) (fun _ _ _ h _ => h)

private theorem bv_round_loop_spec (d : HMsgDecoded) (sig : Sig) :
    ∀ (rem : Nat) (_hpos : 0 < rem) (_hle : rem ≤ 12) (cur : NodeC) (s : MachineState),
      s.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 21) →
      RodataAt s → DecodedInMem s d → SigInMem s sig →
      s.getReg .x8 = BitVec.ofNat 64 (rem - 1) →
      s.getReg .x9 = cur.1 → s.getReg .x18 = cur.2.1.zeroExtend 64 → s.getReg .x19 = quint64 cur.2.2 →
      s.getReg .x20 = BitVec.ofNat 64 d.pos.val →
      SimRun verifyImage s (bgsRoundsIdeal d sig rem cur) (852 * rem + 27 * bgsRoundsSumCalls rem)
        (fun t res c =>
          t.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 204) ∧
          t.getReg .x9 = res.1 ∧ t.getReg .x18 = res.2.1.zeroExtend 64 ∧ t.getReg .x19 = quint64 res.2.2 ∧
          RegsPreserved bvRoundClob s t ∧
          MemEqOutside hashBufRange s t ∧
          c.steps ≤ 852 * rem + 27 * bgsRoundsSumCalls rem ∧
          c.cycles ≤ 882 * rem + (35 + ORACLE_QUERY_RISCV_CYCLES) * bgsRoundsSumCalls rem ∧
          c.blocks = bgsRoundsSumCalls rem ∧ c.calls = bgsRoundsSumCalls rem) := by
  intro rem
  induction rem with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ hle cur s hpc hro hd hsig h8 h9 h18 h19 h20
    have hm12 : m < 12 := by omega
    have hr := bv_round_spec d sig ⟨m, hm12⟩ cur s hpc hro hd hsig (by simpa using h8) h9 h18 h19 h20
    cases m with
    | zero =>
      have hrun := hr.then_steps_var (M := 2)
        (Q := fun t res c =>
          t.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 204) ∧
          t.getReg .x9 = res.1 ∧ t.getReg .x18 = res.2.1.zeroExtend 64 ∧ t.getReg .x19 = quint64 res.2.2 ∧
          RegsPreserved bvRoundClob s t ∧
          MemEqOutside hashBufRange s t ∧
          c.steps ≤ 852 * 1 + 27 * bgsRoundsSumCalls 1 ∧
          c.cycles ≤ 882 * 1 + (35 + ORACLE_QUERY_RISCV_CYCLES) * bgsRoundsSumCalls 1 ∧
          c.blocks = bgsRoundsSumCalls 1 ∧ c.calls = bgsRoundsSumCalls 1)
        (fun s1 res c1 hP1 _ => by
          obtain ⟨hs1_pc, hs1_9, hs1_18, hs1_19, hreg1, hmem1, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩ := hP1
          have hstS := symRun_reloc bvSymRStep bvIndepRStep (bvSub 202 2 bvBlkRStep rfl (by decide)) s1 hs1_pc
            (by simp [Result.obligs, bvSymRStep.res, Oblig.all])
          set s2 := bvSymRStep.res.st.toState s1 (bvSymRStep.res.pc.eval s1 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 202)) - 0x1000#64)) with hs2
          have hregS : RegsPreserved [.x8] s1 s2 := SymState.regsPreserved (by decide) s1 _
          have hmemS : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil bvMemNilRStep s1 _
          have hs1_8 : s1.getReg .x8 = 0#64 := (hreg1 .x8 (by decide)).trans (by simpa using h8)
          refine ⟨2, 2, s2, le_rfl, Steps.of_eq hstS (by simp [bvSymRStep.res]) (by simp [bvSymRStep.res]),
            by rw [hs2, SymState.toState_pc]; simp only [bvSymRStep.res, E.eval, BinOp.eval, CmpOp.eval, hs1_8]; decide,
            (hregS .x9 (by decide)).trans hs1_9, (hregS .x18 (by decide)).trans hs1_18, (hregS .x19 (by decide)).trans hs1_19,
            hreg1.trans hregS (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm),
            fun a ha => (hmemS a).trans (hmem1 a ha),
            by dsimp only at hc1_st; simp only [ExecCost.add, bgsRoundsSumCalls]; omega,
            by dsimp only at hc1_cyc; simp only [ExecCost.add, bgsRoundsSumCalls, ORACLE_QUERY_RISCV_CYCLES] at hc1_cyc ⊢; omega,
            by simp [ExecCost.add, hc1_blk, bgsRoundsSumCalls],
            by simp [ExecCost.add, hc1_cal, bgsRoundsSumCalls]⟩)
      rw [bgsRoundsIdeal, dif_pos hm12]
      have h0eq : (fun nxt => bgsRoundsIdeal d sig 0 nxt) = pure := rfl
      rw [h0eq, bind_pure]
      exact hrun.conseq (by simp [bgsRoundsSumCalls]; omega) (fun _ _ _ h _ => h)
    | succ m' =>
      rw [bgsRoundsIdeal, dif_pos hm12]
      refine (SimRun.bind_flat hr (m₂ := 2 + 852 * (m' + 1) + 27 * bgsRoundsSumCalls (m' + 1))
        (Q := fun t res c =>
          t.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 204) ∧
          t.getReg .x9 = res.1 ∧ t.getReg .x18 = res.2.1.zeroExtend 64 ∧ t.getReg .x19 = quint64 res.2.2 ∧
          RegsPreserved bvRoundClob s t ∧
          MemEqOutside hashBufRange s t ∧
          c.steps ≤ 852 * (m' + 2) + 27 * bgsRoundsSumCalls (m' + 2) ∧
          c.cycles ≤ 882 * (m' + 2) + (35 + ORACLE_QUERY_RISCV_CYCLES) * bgsRoundsSumCalls (m' + 2) ∧
          c.blocks = bgsRoundsSumCalls (m' + 2) ∧ c.calls = bgsRoundsSumCalls (m' + 2))
        (ideal₂ := fun nxt => bgsRoundsIdeal d sig (m' + 1) nxt)
        (fun s1 nxt c1 hP1 _ => by
          obtain ⟨hs1_pc, hs1_9, hs1_18, hs1_19, hreg1, hmem1, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩ := hP1
          have hstS := symRun_reloc bvSymRStep bvIndepRStep (bvSub 202 2 bvBlkRStep rfl (by decide)) s1 hs1_pc
            (by simp [Result.obligs, bvSymRStep.res, Oblig.all])
          set s2 := bvSymRStep.res.st.toState s1 (bvSymRStep.res.pc.eval s1 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 202)) - 0x1000#64)) with hs2
          have hregS : RegsPreserved [.x8] s1 s2 := SymState.regsPreserved (by decide) s1 _
          have hmemS : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil bvMemNilRStep s1 _
          have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 (m' + 1) := (hreg1 .x8 (by decide)).trans (by simpa using h8)
          have hge : (!((BitVec.ofNat 64 (m' + 1) + 0xffffffffffffffff#64).slt 0#64)) = true := by
            rw [bv_succ_add_neg1]; exact bv_ofNat_not_slt_zero m' (Nat.lt_trans (by omega : m' < 12) (by decide))
          have hs2_pc : s2.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 21) := by
            rw [hs2, SymState.toState_pc]; simp only [bvSymRStep.res, E.eval, BinOp.eval, CmpOp.eval, hs1_8, hge, ↓reduceIte]; decide
          have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 m' := by
            rw [hs2, SymState.toState_getReg]; simp only [bvSymRStep.res, RegFile.get, E.eval, BinOp.eval, hs1_8]; exact bv_succ_add_neg1 m'
          have hmem02 : MemEqOutside hashBufRange s s2 := fun a ha => (hmemS a).trans (hmem1 a ha)
          obtain ⟨hro2, hd2, hsig2⟩ := bv_mem_preserves s s2 hmem02 d sig hro hd hsig
          have htail := ih (by omega) (by omega) nxt s2 hs2_pc hro2 hd2 hsig2
            (by rw [show m' + 1 - 1 = m' by omega]; exact hs2_8)
            ((hregS .x9 (by decide)).trans hs1_9) ((hregS .x18 (by decide)).trans hs1_18)
            ((hregS .x19 (by decide)).trans hs1_19) ((hregS .x20 (by decide)).trans ((hreg1 .x20 (by decide)).trans h20))
          refine (SimRun.steps_then hstS htail).conseq (by simp only [bvSymRStep.res]; omega) ?_
          rintro t res c2 ⟨c2', ⟨htpc, ht9, ht18, ht19, hregT, hmemT, hc2_st, hc2_cyc, hc2_blk, hc2_cal⟩, _, rfl⟩ _
          refine ⟨htpc, ht9, ht18, ht19,
            (hreg1.trans hregS (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)).trans hregT (fun _ h => h) (fun _ h => h),
            hmem02.trans hmemT, ?_, ?_, ?_, ?_⟩
          · dsimp only at hc1_st; simp only [ExecCost.add, bvSymRStep.res, bgsRoundsSumCalls] at hc1_st hc2_st ⊢; omega
          · dsimp only at hc1_cyc; simp only [ExecCost.add, bvSymRStep.res, bgsRoundsSumCalls, ORACLE_QUERY_RISCV_CYCLES] at hc1_cyc hc2_cyc ⊢; omega
          · dsimp only at hc1_blk; simp only [ExecCost.add, hc1_blk, hc2_blk, bgsRoundsSumCalls]; omega
          · dsimp only at hc1_cal; simp only [ExecCost.add, hc1_cal, hc2_cal, bgsRoundsSumCalls]; omega)).conseq
        (by simp [bgsRoundsSumCalls]; omega) (fun _ _ _ h _ => h)

private theorem bv_top_loop_spec (d : HMsgDecoded) (sig : Sig) :
    ∀ (rem k : Nat) (_hkr : k + rem = 4) (_hpos : 0 < rem) (cur : NodeM) (s : MachineState),
      s.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 238) →
      SigInMem s sig →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = cur.1 → s.getReg .x18 = cur.2.1.zeroExtend 64 → s.getReg .x19 = quint64 cur.2.2 →
      s.getReg .x20 = BitVec.ofNat 64 d.pos.val →
      s.getReg .x21 = BitVec.ofNat 64 (d.uInit.val / 2 ^ (k + 1)) →
      s.getReg .x22 = 4#64 →
      SimRun verifyImage s (bgsTopLoopIdeal (BitVec.ofNat 64 d.pos.val) d.uInit.val sig.uPath rem k cur) (70 * rem)
        (fun t ans c =>
          t.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 277) ∧
          t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
          t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
          t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
          t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
          RegsPreserved bvTopClob s t ∧
          MemEqOutside hashBufRange s t ∧
          c.steps ≤ 70 * rem ∧
          c.cycles ≤ (80 + ORACLE_QUERY_RISCV_CYCLES) * rem ∧
          c.blocks = rem ∧ c.calls = rem) := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro k hkr _ cur s hpc hsig h8 h9 h18 h19 h20 h21 h22
    have hk4 : k < 4 := by omega
    have hu32 : d.uInit.val < 32 := d.uInit.isLt
    set idx := d.uInit.val / 2 ^ (k + 1)
    have hidx_lt : idx < 16 := by
      have h2 : 2 ≤ 2 ^ (k + 1) := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_pos k)
      exact Nat.div_lt_of_lt_mul (by omega)
    have hnarr_addr : ((BitVec.ofNat 64 k + 136#64) <<< 5) + 0x2000#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + k)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hnarr_addr8 : ((BitVec.ofNat 64 k + 136#64) <<< 5) + 0x2008#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + k) + 8) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hnarr_addr16 : ((BitVec.ofNat 64 k + 136#64) <<< 5) + 0x2010#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + k) + 16) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hoblP : bvSymTPre.res.obligs s := by
      simp only [Result.obligs, bvSymTPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        h8, show (5#64 : Word).toNat % 64 = 5 from rfl, hnarr_addr, hnarr_addr8, hnarr_addr16, BitVec.add_zero]
      refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
    have hstP := symRun_reloc bvSymTPre bvIndepTPre (bvSub 238 9 bvBlkTPre rfl (by decide)) s hpc hoblP
    set s1 := bvSymTPre.res.st.toState s (bvSymTPre.res.pc.eval s + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 238)) - 0x1000#64)) with hs1
    have hregP : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s s1 := SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bvMemNilTPre s _
    have hup := hsig.2.1 ⟨k, by unfold N_MERKLE; omega⟩
    have hup_eq : sigMerkleNode sig ⟨k, by unfold N_MERKLE; omega⟩ = sig.uPath ⟨k, hk4⟩ := by simp [sigMerkleNode, hk4]
    rw [hup_eq] at hup
    have hs1_7 : s1.getReg .x7 = (sig.uPath ⟨k, hk4⟩).1 := by
      rw [hs1, SymState.toState_getReg]
      simp only [bvSymTPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8,
        show (5#64 : Word).toNat % 64 = 5 from rfl, hnarr_addr, BitVec.add_zero]; exact hup.1
    have hs1_28 : s1.getReg .x28 = (sig.uPath ⟨k, hk4⟩).2.1.zeroExtend 64 := by
      rw [hs1, SymState.toState_getReg]
      simp only [bvSymTPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8,
        show (5#64 : Word).toNat % 64 = 5 from rfl, hnarr_addr8]; exact hup.2.1
    have hs1_29 : s1.getReg .x29 = quint64 (sig.uPath ⟨k, hk4⟩).2.2 := by
      rw [hs1, SymState.toState_getReg]
      simp only [bvSymTPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8,
        show (5#64 : Word).toNat % 64 = 5 from rfl, hnarr_addr16]; exact hup.2.2
    set p := if idx % 2 = 0 then (cur, sig.uPath ⟨k, hk4⟩) else (sig.uPath ⟨k, hk4⟩, cur)
    have hord : ∃ stO s2, stO ≤ 16 ∧ Steps verifyImage s stO stO s2 ∧
        s2.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 260) ∧
        s2.getReg .x12 = p.1.1 ∧ s2.getReg .x13 = p.1.2.1.zeroExtend 64 ∧ s2.getReg .x14 = quint64 p.1.2.2 ∧
        s2.getReg .x15 = p.2.1 ∧ s2.getReg .x16 = p.2.2.1.zeroExtend 64 ∧ s2.getReg .x17 = quint64 p.2.2.2 ∧
        RegsPreserved [.x5, .x6, .x7, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30] s s2 ∧
        (∀ a, s2.getMem a = s.getMem a) := by
      have hbr := bv_ofNat_and1_eq0 idx (by omega)
      by_cases hev : idx % 2 = 0
      · have hs1_pc : s1.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 247) := by
          rw [hs1, SymState.toState_pc]
          simp only [bvSymTPre.res, E.eval, BinOp.eval, CmpOp.eval, bne, h21, hbr, hev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
        have hstE := symRun_reloc bvSymTEven bvIndepTEven (bvSub 247 7 bvBlkTEven rfl (by decide)) s1 hs1_pc
          (by simp [Result.obligs, bvSymTEven.res, Oblig.all])
        set s2 := bvSymTEven.res.st.toState s1 (bvSymTEven.res.pc.eval s1 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 247)) - 0x1000#64)) with hs2
        refine ⟨_, s2, by simp [bvSymTPre.res, bvSymTEven.res], hstP.trans hstE,
          by rw [hs2, SymState.toState_pc]; simp only [bvSymTEven.res, E.eval]; decide,
          by rw [hs2, SymState.toState_getReg]; simp [bvSymTEven.res, RegFile.get, E.eval, hregP .x9 (by decide), h9, p, hev],
          by rw [hs2, SymState.toState_getReg]; simp [bvSymTEven.res, RegFile.get, E.eval, hregP .x18 (by decide), h18, p, hev],
          by rw [hs2, SymState.toState_getReg]; simp [bvSymTEven.res, RegFile.get, E.eval, hregP .x19 (by decide), h19, p, hev],
          by rw [hs2, SymState.toState_getReg]; simp [bvSymTEven.res, RegFile.get, E.eval, hs1_7, p, hev],
          by rw [hs2, SymState.toState_getReg]; simp [bvSymTEven.res, RegFile.get, E.eval, hs1_28, p, hev],
          by rw [hs2, SymState.toState_getReg]; simp [bvSymTEven.res, RegFile.get, E.eval, hs1_29, p, hev],
          hregP.trans (SymState.regsPreserved (by decide) s1 _) (fun _ hm => reg_mem_of_subset rfl hm) (fun _ h => h),
          fun a => (SymState.memEq_of_nil bvMemNilTEven s1 _ a).trans (hmemP a)⟩
      · have hs1_pc : s1.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 254) := by
          rw [hs1, SymState.toState_pc]
          simp only [bvSymTPre.res, E.eval, BinOp.eval, CmpOp.eval, bne, h21, hbr, hev, decide_false, Bool.not_false, ↓reduceIte]; decide
        have hstD := symRun_reloc bvSymTOdd bvIndepTOdd (bvSub 254 6 bvBlkTOdd rfl (by decide)) s1 hs1_pc
          (by simp [Result.obligs, bvSymTOdd.res, Oblig.all])
        set s2 := bvSymTOdd.res.st.toState s1 (bvSymTOdd.res.pc.eval s1 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 254)) - 0x1000#64)) with hs2
        refine ⟨_, s2, by simp [bvSymTPre.res, bvSymTOdd.res], hstP.trans hstD,
          by rw [hs2, SymState.toState_pc]; simp only [bvSymTOdd.res, E.eval]; decide,
          by rw [hs2, SymState.toState_getReg]; simp [bvSymTOdd.res, RegFile.get, E.eval, hs1_7, p, hev],
          by rw [hs2, SymState.toState_getReg]; simp [bvSymTOdd.res, RegFile.get, E.eval, hs1_28, p, hev],
          by rw [hs2, SymState.toState_getReg]; simp [bvSymTOdd.res, RegFile.get, E.eval, hs1_29, p, hev],
          by rw [hs2, SymState.toState_getReg]; simp [bvSymTOdd.res, RegFile.get, E.eval, hregP .x9 (by decide), h9, p, hev],
          by rw [hs2, SymState.toState_getReg]; simp [bvSymTOdd.res, RegFile.get, E.eval, hregP .x18 (by decide), h18, p, hev],
          by rw [hs2, SymState.toState_getReg]; simp [bvSymTOdd.res, RegFile.get, E.eval, hregP .x19 (by decide), h19, p, hev],
          hregP.trans (SymState.regsPreserved (by decide) s1 _) (fun _ hm => reg_mem_of_subset rfl hm) (fun _ h => h),
          fun a => (SymState.memEq_of_nil bvMemNilTOdd s1 _ a).trans (hmemP a)⟩
    obtain ⟨stO, s2, hstO_le, hstOrd, hs2_pc, hs2_12, hs2_13, hs2_14, hs2_15, hs2_16, hs2_17, hreg2, hmem2⟩ := hord
    have hstTH := symRun_reloc bvSymTHash bvIndepTHash (bvSub 260 8 bvBlkTHash rfl (by decide)) s2 hs2_pc
      (by simp [Result.obligs, bvSymTHash.res, Oblig.all])
    set s3 := bvSymTHash.res.st.toState s2 (bvSymTHash.res.pc.eval s2 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 260)) - 0x1000#64)) with hs3
    have hs3_pc : s3.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 268) := by
      rw [hs3, SymState.toState_pc]; simp only [bvSymTHash.res, E.eval]; decide
    have hregTH : RegsPreserved [.x5, .x6, .x10, .x11, .x21] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmemTH : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil bvMemNilTHash s2 _
    have hfjM : fetch verifyImage s3 = some (.base (.JAL .x1 (-3412#21))) := by
      rw [CodeAt.fetch_at codeAt_VF_bgs_verify 268 0xaacff0ef#32 rfl s3 hs3_pc]; rfl
    have hstJM := Steps.of_jal_ra hfjM
    set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 (-3412#21)) with hs4
    have hidx_shr : BitVec.ofNat 64 idx >>> 1 = BitVec.ofNat 64 (idx / 2) := by
      apply BitVec.eq_of_toNat_eq; rw [bv_shr_ofNat_toNat _ 1 (by omega), bv_ofNat_toNat_of_lt (by omega)]; rfl
    have hs3_21 : s3.getReg .x21 = BitVec.ofNat 64 (idx / 2) := by
      rw [hs3, SymState.toState_getReg]
      simp only [bvSymTHash.res, RegFile.get, E.eval, BinOp.eval, hreg2 .x21 (by decide), h21,
        show (1#64 : Word).toNat % 64 = 1 from rfl, hidx_shr]
    have h3sub : 3#64 - BitVec.ofNat 64 k = BitVec.ofNat 64 (3 - k) := bv_ofNat_sub (by omega) (by decide)
    have hhm := hashMergeM_spec codeAt_VF_hash_merge_m s4 (by change s3.pc + _ = _; rw [hs3_pc]; decide)
      (w0BgsTopMerge (3 - k) (idx / 2)) (BitVec.ofNat 64 d.pos.val) p.1 p.2
      (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg]
          simp only [bvSymTHash.res, RegFile.get, E.eval, BinOp.eval, hreg2 .x8 (by decide), h8,
            hreg2 .x21 (by decide), h21, show (1#64 : Word).toNat % 64 = 1 from rfl, hidx_shr, h3sub,
            show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl]
          exact w0BgsTopMerge_rv64 (3 - k) (idx / 2) (by omega) (by omega))
      (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg]; simp [bvSymTHash.res, RegFile.get, E.eval, hreg2 .x20 (by decide), h20])
      (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg]; simp [bvSymTHash.res, RegFile.get, E.eval, hs2_12])
      (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg]; simp [bvSymTHash.res, RegFile.get, E.eval, hs2_13])
      (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg]; simp [bvSymTHash.res, RegFile.get, E.eval, hs2_14])
      (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg]; simp [bvSymTHash.res, RegFile.get, E.eval, hs2_15])
      (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg]; simp [bvSymTHash.res, RegFile.get, E.eval, hs2_16])
      (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg]; simp [bvSymTHash.res, RegFile.get, E.eval, hs2_17])
    have hpre := SimRun.steps_then ((hstOrd.trans hstTH).trans hstJM) hhm
    cases m with
    | zero =>
      have hk3 : k = 3 := by omega
      have hfin := hpre.then_steps_var (M := 2)
        (Q := fun t ans c =>
          t.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 277) ∧
          t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
          t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
          t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
          t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
          RegsPreserved bvTopClob s t ∧
          MemEqOutside hashBufRange s t ∧
          c.steps ≤ 70 * 1 ∧ c.cycles ≤ (80 + ORACLE_QUERY_RISCV_CYCLES) * 1 ∧
          c.blocks = 1 ∧ c.calls = 1)
        (fun s5 ans cM hPM _ => by
          obtain ⟨cM', ⟨hs5_pc, hm0, hm8, hm16, hm24, hregHM, hmemHM, rfl⟩, _, rfl⟩ := hPM
          have hs5_pc' : s5.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 269) := by
            rw [hs5_pc, hs4, jal_getReg_x1, hs3_pc]; decide
          have hstB := symRun_reloc bvSymTBr bvIndepTBr (bvSub 269 2 bvBlkTBr rfl (by decide)) s5 hs5_pc'
            (by simp [Result.obligs, bvSymTBr.res, Oblig.all])
          set s6 := bvSymTBr.res.st.toState s5 (bvSymTBr.res.pc.eval s5 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 269)) - 0x1000#64)) with hs6
          have hregB : RegsPreserved [.x5] s5 s6 := SymState.regsPreserved (by decide) s5 _
          have hmemB : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil bvMemNilTBr s5 _
          have hs5_8 : s5.getReg .x8 = 3#64 := by
            rw [hregHM .x8 (by decide), hs4, jal_getReg_ne _ _ _ (by decide), hregTH .x8 (by decide), hreg2 .x8 (by decide), h8, hk3]
          refine ⟨2, 2, s6, le_rfl, Steps.of_eq hstB (by simp [bvSymTBr.res]) (by simp [bvSymTBr.res]),
            by rw [hs6, SymState.toState_pc]; simp only [bvSymTBr.res, E.eval, CmpOp.eval, hs5_8]; decide,
            by rw [hmemB]; exact hm0, by rw [hmemB]; exact hm8, by rw [hmemB]; exact hm16, by rw [hmemB]; exact hm24,
            fun r hr => by
              have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
              rw [hregB r (fun hm => hr (reg_mem_of_subset rfl hm)), hregHM r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hs4, jal_getReg_ne _ _ _ hr1, hregTH r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm))],
            fun a ha => by rw [hmemB, hmemHM a ha, hs4, jal_getMem, hmemTH, hmem2],
            by simp only [ExecCost.add, bvSymTHash.res]; omega,
            by simp only [ExecCost.add, bvSymTHash.res]; omega,
            by simp [ExecCost.add], by simp [ExecCost.add]⟩)
      rw [bgsTopLoopIdeal, dif_pos hk4]
      exact hfin.conseq (by simp [bvSymTHash.res]; omega) (fun _ _ _ h _ => h)
    | succ m' =>
      have hkne3 : k ≠ 3 := by omega
      have hne3 : (BitVec.ofNat 64 k == 3#64) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact hkne3 this
      rw [bgsTopLoopIdeal, dif_pos hk4]
      refine (SimRun.bind_flat hpre (m₂ := 23 + 70 * (m' + 1))
        (Q := fun t ans c =>
          t.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 277) ∧
          t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
          t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
          t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
          t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
          RegsPreserved bvTopClob s t ∧
          MemEqOutside hashBufRange s t ∧
          c.steps ≤ 70 * (m' + 2) ∧
          c.cycles ≤ (80 + ORACLE_QUERY_RISCV_CYCLES) * (m' + 2) ∧
          c.blocks = m' + 2 ∧ c.calls = m' + 2)
        (ideal₂ := fun ans => bgsTopLoopIdeal (BitVec.ofNat 64 d.pos.val) d.uInit.val sig.uPath (m' + 1) (k + 1) (loNodeM ans))
        (fun s5 ans cM hPM _ => by
          obtain ⟨cM', ⟨hs5_pc, hm0, hm8, hm16, hm24, hregHM, hmemHM, rfl⟩, _, rfl⟩ := hPM
          have hs5_pc' : s5.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 269) := by
            rw [hs5_pc, hs4, jal_getReg_x1, hs3_pc]; decide
          have hstB := symRun_reloc bvSymTBr bvIndepTBr (bvSub 269 2 bvBlkTBr rfl (by decide)) s5 hs5_pc'
            (by simp [Result.obligs, bvSymTBr.res, Oblig.all])
          set s6 := bvSymTBr.res.st.toState s5 (bvSymTBr.res.pc.eval s5 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 269)) - 0x1000#64)) with hs6
          have hregB : RegsPreserved [.x5] s5 s6 := SymState.regsPreserved (by decide) s5 _
          have hmemB : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil bvMemNilTBr s5 _
          have hs5_8 : s5.getReg .x8 = BitVec.ofNat 64 k := by
            rw [hregHM .x8 (by decide), hs4, jal_getReg_ne _ _ _ (by decide), hregTH .x8 (by decide), hreg2 .x8 (by decide), h8]
          have hs6_pc : s6.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 271) := by
            rw [hs6, SymState.toState_pc]; simp only [bvSymTBr.res, E.eval, CmpOp.eval, hs5_8, hne3, Bool.false_eq_true, ↓reduceIte]; decide
          have hfjH : fetch verifyImage s6 = some (.base (.JAL .x1 (-3548#21))) := by
            rw [CodeAt.fetch_at codeAt_VF_bgs_verify 271 0xa24ff0ef#32 rfl s6 hs6_pc]; rfl
          have hstJH := Steps.of_jal_ra hfjH
          set s7 := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 (-3548#21)) with hs7
          obtain ⟨s8, hstHNM, hs8_pc, hs8_10, hs8_11, hs8_12, hregHNM, hmemHNM⟩ :=
            houtNodeM_spec codeAt_VF_hout_nodem s7 (by change s6.pc + _ = _; rw [hs6_pc]; decide) ans
              (by rw [hs7, jal_getMem, hmemB]; exact hm0) (by rw [hs7, jal_getMem, hmemB]; exact hm8)
              (by rw [hs7, jal_getMem, hmemB]; exact hm16) (by rw [hs7, jal_getMem, hmemB]; exact hm24)
          have hs8_pc' : s8.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 272) := by
            rw [hs8_pc, hs7, jal_getReg_x1, hs6_pc]; decide
          have hstN := symRun_reloc bvSymTNext bvIndepTNext (bvSub 272 5 bvBlkTNext rfl (by decide)) s8 hs8_pc'
            (by simp [Result.obligs, bvSymTNext.res, Oblig.all])
          set s9 := bvSymTNext.res.st.toState s8 (bvSymTNext.res.pc.eval s8 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 272)) - 0x1000#64)) with hs9
          have hregN : RegsPreserved [.x8, .x9, .x18, .x19] s8 s9 := SymState.regsPreserved (by decide) s8 _
          have hmemN : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil bvMemNilTNext s8 _
          have hreg08 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21, .x28, .x29, .x30] s s8 := fun r hr => by
            have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
            rw [hregHNM r (fun hm => hr (reg_mem_of_subset rfl hm)), hs7, jal_getReg_ne _ _ _ hr1,
              hregB r (fun hm => hr (reg_mem_of_subset rfl hm)), hregHM r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hs4, jal_getReg_ne _ _ _ hr1, hregTH r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm))]
          have hs8_8 : s8.getReg .x8 = BitVec.ofNat 64 k := (hreg08 .x8 (by decide)).trans h8
          have hs8_22 : s8.getReg .x22 = 4#64 := (hreg08 .x22 (by decide)).trans h22
          have hult4 : (BitVec.ofNat 64 k + 1#64).ult 4#64 = true := by
            rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
            exact decide_eq_true (by simp only [BitVec.toNat_ofNat]; omega)
          have hs9_pc : s9.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 238) := by
            rw [hs9, SymState.toState_pc]; simp only [bvSymTNext.res, E.eval, BinOp.eval, CmpOp.eval, hs8_8, hs8_22, hult4, ↓reduceIte]; decide
          have hmem09 : MemEqOutside hashBufRange s s9 := fun a ha => by
            rw [hmemN, hmemHNM, hs7, jal_getMem, hmemB, hmemHM a ha, hs4, jal_getMem, hmemTH, hmem2]
          have hsig9 : SigInMem s9 sig := SigInMem.of_memEqOutside hsig hmem09
            (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; decide)
          have hdiv2 : idx / 2 = d.uInit.val / 2 ^ (k + 1 + 1) := by
            simp only [idx]; rw [Nat.div_div_eq_div_mul, ← pow_succ]
          have htail := ih (k + 1) (by omega) (by omega) (loNodeM ans) s9 hs9_pc hsig9
            (by rw [hs9, SymState.toState_getReg]; simp only [bvSymTNext.res, RegFile.get, E.eval, BinOp.eval, hs8_8, bv_ofNat_add])
            (by rw [hs9, SymState.toState_getReg]; simp [bvSymTNext.res, RegFile.get, E.eval, hs8_10])
            (by rw [hs9, SymState.toState_getReg]; simp [bvSymTNext.res, RegFile.get, E.eval, hs8_11])
            (by rw [hs9, SymState.toState_getReg]; simp [bvSymTNext.res, RegFile.get, E.eval, hs8_12])
            ((hregN .x20 (by decide)).trans ((hreg08 .x20 (by decide)).trans h20))
            (by rw [hregN .x21 (by decide), hregHNM .x21 (by decide), hs7, jal_getReg_ne _ _ _ (by decide),
                hregB .x21 (by decide), hregHM .x21 (by decide), hs4, jal_getReg_ne _ _ _ (by decide), hs3_21, hdiv2])
            ((hregN .x22 (by decide)).trans hs8_22)
          refine (SimRun.steps_then (((hstB.trans hstJH).trans hstHNM).trans hstN) htail).conseq (by simp only [bvSymTBr.res, bvSymTNext.res]; omega) ?_
          rintro t ans' cT ⟨cT', ⟨htpc, htm0, htm8, htm16, htm24, hregT, hmemT, hcT_st, hcT_cyc, hcT_blk, hcT_cal⟩, _, rfl⟩ _
          refine ⟨htpc, htm0, htm8, htm16, htm24,
            fun r hr => by rw [hregT r hr, hregN r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg08 r (fun hm => hr (reg_mem_of_subset rfl hm))],
            hmem09.trans hmemT, ?_, ?_, ?_, ?_⟩
          · simp only [ExecCost.add, bvSymTHash.res, bvSymTBr.res, bvSymTNext.res] at hcT_st ⊢; omega
          · simp only [ExecCost.add, bvSymTHash.res, bvSymTBr.res, bvSymTNext.res, ORACLE_QUERY_RISCV_CYCLES] at hcT_cyc ⊢; omega
          · simp only [ExecCost.add, hcT_blk]; omega
          · simp only [ExecCost.add, hcT_cal]; omega)).conseq (by simp only [bvSymTHash.res]; omega) (fun _ _ _ h _ => h)

/-- Full RV64IM refinement of `bgs_verify` (`VF_CODE_bgs_verify` at `0x1a7c#64`, `sp = DATA_BASE`). -/
theorem bgsVerify_spec (d : HMsgDecoded) (sig : Sig) (s : MachineState)
    (hpc : s.pc = VF_BV_BASE) (hsp : s.getReg .x2 = DATA_BASE)
    (hro : RodataAt s) (hd : DecodedInMem s d) (hsig : SigInMem s sig) :
    SimRun verifyImage s (bgsVerifyIdeal d sig) 26000
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_CLAIM = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_CLAIM + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_CLAIM + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_CLAIM + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved bgsVerifyClob s t ∧
        MemEqOutside bgsVerifyMemRanges s t ∧
        c.steps ≤ 26000 ∧
        c.cycles ≤ 100000 ∧
        c.blocks = 528 ∧ c.calls = 528) := by
  -- Prologue `[0..13]` (`bvSymProlSave`) + `[14..20]` (`bvSymProlInit`)
  have hoblPS : bvSymProlSave.res.obligs s := by
    simp only [Result.obligs, bvSymProlSave.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero]
    decide
  have hstPS := symRun_reloc bvSymProlSave bvIndepProlSave (bvSub 0 14 bvBlkProlSave rfl (by decide)) s hpc hoblPS
  set s0a := bvSymProlSave.res.st.toState s (bvSymProlSave.res.pc.eval s + (VF_BV_BASE - 0x1000#64)) with hs0a
  have hs0a_pc : s0a.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 14) := by
    rw [hs0a, SymState.toState_pc]; simp only [bvSymProlSave.res, E.eval]; decide
  have hregPS : RegsPreserved [.x2] s s0a := SymState.regsPreserved (by decide) s _
  have hmemPS : MemEqOutside [(BV_SP_FRAME.toNat, DATA_BASE.toNat)] s s0a := by
    rw [hs0a]; apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (BV_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    simp only [bvSymProlSave.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero] at heq;
       subst heq; simp only [BV_SP_FRAME, DATA_BASE] at h0; revert h0; decide)
  have hoblPI : bvSymProlInit.res.obligs s0a := by
    simp only [Result.obligs, bvSymProlInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
  have hstPI := symRun_reloc bvSymProlInit bvIndepProlInit (bvSub 14 7 bvBlkProlInit rfl (by decide)) s0a hs0a_pc hoblPI
  set s1 := bvSymProlInit.res.st.toState s0a (bvSymProlInit.res.pc.eval s0a + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 21) := by
    rw [hs1, SymState.toState_pc]; simp only [bvSymProlInit.res, E.eval]; decide
  have hregPI : RegsPreserved [.x5, .x8, .x9, .x18, .x19, .x20] s0a s1 := SymState.regsPreserved (by decide) s0a _
  have hmemPI : ∀ a, s1.getMem a = s0a.getMem a := SymState.memEq_of_nil bvMemNilProlInit s0a _
  have hregP : RegsPreserved [.x2, .x5, .x8, .x9, .x18, .x19, .x20] s s1 :=
    hregPS.trans hregPI (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)
  have hmemP : MemEqOutside [(BV_SP_FRAME.toNat, DATA_BASE.toNat)] s s1 := fun a ha => (hmemPI a).trans (hmemPS a ha)
  have hstP := hstPS.trans hstPI
  have hro1 : RodataAt s1 := hro.of_memEqOutside hmemP (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hd1 : DecodedInMem s1 d := hd.of_memEqOutside hmemP (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hsig1 : SigInMem s1 sig := SigInMem.of_memEqOutside hsig hmemP (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hs1_2 : s1.getReg .x2 = BV_SP_FRAME := by
    rw [hregPI .x2 (by decide), hs0a, SymState.toState_getReg]; simp only [bvSymProlSave.res, RegFile.get, E.eval, BinOp.eval, hsp, BV_SP_FRAME, DATA_BASE]; decide
  have hs1_sp : ∀ (off : Nat) (r : Reg),
      (off = 0 ∧ r = .x1) ∨ (off = 8 ∧ r = .x8) ∨ (off = 16 ∧ r = .x9) ∨ (off = 24 ∧ r = .x18) ∨
      (off = 32 ∧ r = .x19) ∨ (off = 40 ∧ r = .x20) ∨ (off = 48 ∧ r = .x21) ∨ (off = 56 ∧ r = .x22) ∨
      (off = 64 ∧ r = .x23) ∨ (off = 72 ∧ r = .x24) ∨ (off = 80 ∧ r = .x25) ∨ (off = 88 ∧ r = .x26) ∨
      (off = 96 ∧ r = .x27) →
      s1.getMem (BV_SP_FRAME + BitVec.ofNat 64 off) = s.getReg r := by
    intro off r hcase
    rw [hmemPI]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (rw [hs0a, SymState.toState_getMem]; simp [bvSymProlSave.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, BV_SP_FRAME, DATA_BASE])
  have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 d.pos.val := by
    rw [hs1, SymState.toState_getReg]; simp only [bvSymProlInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, BitVec.add_zero]
    rw [show (4352#64 : Word) = ADDR_POS from rfl, hmemPS _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)]
    exact hd.1
  -- 12 rounds loop `[21..203]`
  have hrounds := bv_round_loop_spec d sig 12 (by decide) (by decide) zeroNodeC s1 hs1_pc hro1 hd1 hsig1
    (by rw [hs1, SymState.toState_getReg]; simp [bvSymProlInit.res, RegFile.get, E.eval])
    (by rw [hs1, SymState.toState_getReg]; simp [bvSymProlInit.res, RegFile.get, E.eval, zeroNodeC])
    (by rw [hs1, SymState.toState_getReg]; simp [bvSymProlInit.res, RegFile.get, E.eval, zeroNodeC])
    (by rw [hs1, SymState.toState_getReg]; simp [bvSymProlInit.res, RegFile.get, E.eval, zeroNodeC, quint64])
    hs1_20
  -- Compose prologue + 12 rounds → top5 merge `[204..237]` → `bv_top_loop_spec` `[238..276]` → epilogue `[277..303]`
  have h1 := SimRun.steps_then hstP hrounds
  rw [bgsVerifyIdeal_eq]
  refine (SimRun.bind_flat h1 (m₂ := 450)
    (Q := fun t ans c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getMem ADDR_CLAIM = ans.extractLsb' 0 64 ∧
      t.getMem (ADDR_CLAIM + 8#64) = ans.extractLsb' 64 64 ∧
      t.getMem (ADDR_CLAIM + 16#64) = ans.extractLsb' 128 64 ∧
      t.getMem (ADDR_CLAIM + 24#64) = ans.extractLsb' 192 64 ∧
      RegsPreserved bgsVerifyClob s t ∧
      MemEqOutside bgsVerifyMemRanges s t ∧
      c.steps ≤ 26000 ∧
      c.cycles ≤ 100000 ∧
      c.blocks = 528 ∧ c.calls = 528)
    (ideal₂ := fun leaf0 =>
      qQuery (reqBgsTopMerge5 (d.uInit.val / 2) (BitVec.ofNat 64 d.pos.val)
        (if d.uInit.val % 2 = 0 then (leaf0, sig.uPath0) else (sig.uPath0, leaf0)).1
        (if d.uInit.val % 2 = 0 then (leaf0, sig.uPath0) else (sig.uPath0, leaf0)).2) >>= fun ans5 =>
      bgsTopLoopIdeal (BitVec.ofNat 64 d.pos.val) d.uInit.val sig.uPath 4 0 (loNodeM ans5))
    (fun s2 leaf0 cR hPR _ => by
      obtain ⟨cR', ⟨hs2_pc, hs2_9, hs2_18, hs2_19, hregR, hmemR, hcR_st, hcR_cyc, hcR_blk, hcR_cal⟩, _, rfl⟩ := hPR
      obtain ⟨hro2, hd2, hsig2⟩ := bv_mem_preserves s1 s2 hmemR d sig hro1 hd1 hsig1
      have hs2_20 : s2.getReg .x20 = BitVec.ofNat 64 d.pos.val := (hregR .x20 (by decide)).trans hs1_20
      have hs2_2 : s2.getReg .x2 = BV_SP_FRAME := (hregR .x2 (by decide)).trans hs1_2
      -- Top5 `[204..230]`
      have hoblT5 : bvSymT5Pre.res.obligs s2 := by
        simp only [Result.obligs, bvSymT5Pre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
      have hstT5P := symRun_reloc bvSymT5Pre bvIndepT5Pre (bvSub 204 10 bvBlkT5Pre rfl (by decide)) s2 hs2_pc hoblT5
      set s3 := bvSymT5Pre.res.st.toState s2 (bvSymT5Pre.res.pc.eval s2 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 204)) - 0x1000#64)) with hs3
      have hregT5P : RegsPreserved [.x5, .x6, .x7, .x21, .x28, .x29, .x30] s2 s3 := SymState.regsPreserved (by decide) s2 _
      have hmemT5P : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil bvMemNilT5Pre s2 _
      have hu32 : d.uInit.val < 32 := d.uInit.isLt
      have hs3_21 : s3.getReg .x21 = BitVec.ofNat 64 d.uInit.val := by
        rw [hs3, SymState.toState_getReg]
        simp only [bvSymT5Pre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, BitVec.add_zero]
        rw [show (4360#64 : Word) = ADDR_UINIT from rfl]; exact hd2.2.1
      have hup0 := hsig2.1 ⟨135, by decide⟩
      have hup0_eq : sigChainNode sig ⟨135, by decide⟩ = sig.uPath0 := rfl
      rw [hup0_eq] at hup0
      have hs3_7 : s3.getReg .x7 = sig.uPath0.1 := by
        rw [hs3, SymState.toState_getReg]; simp only [bvSymT5Pre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, BitVec.add_zero]
        rw [show (12512#64 : Word) = ADDR_NARR + BitVec.ofNat 64 (32 * 135) from rfl]; exact hup0.1
      have hs3_28 : s3.getReg .x28 = sig.uPath0.2.1.zeroExtend 64 := by
        rw [hs3, SymState.toState_getReg]; simp only [bvSymT5Pre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
        rw [show (12520#64 : Word) = ADDR_NARR + BitVec.ofNat 64 (32 * 135 + 8) from rfl]; exact hup0.2.1
      have hs3_29 : s3.getReg .x29 = quint64 sig.uPath0.2.2 := by
        rw [hs3, SymState.toState_getReg]; simp only [bvSymT5Pre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
        rw [show (12528#64 : Word) = ADDR_NARR + BitVec.ofNat 64 (32 * 135 + 16) from rfl]; exact hup0.2.2
      set p0 := if d.uInit.val % 2 = 0 then (leaf0, sig.uPath0) else (sig.uPath0, leaf0)
      have hord5 : ∃ stO s4, stO ≤ 17 ∧ Steps verifyImage s2 stO stO s4 ∧
          s4.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 227) ∧
          s4.getReg .x12 = p0.1.1 ∧ s4.getReg .x13 = p0.1.2.1.zeroExtend 64 ∧ s4.getReg .x14 = quint64 p0.1.2.2 ∧
          s4.getReg .x15 = p0.2.1 ∧ s4.getReg .x16 = p0.2.2.1.zeroExtend 64 ∧ s4.getReg .x17 = quint64 p0.2.2.2 ∧
          s4.getReg .x21 = BitVec.ofNat 64 d.uInit.val ∧
          RegsPreserved [.x5, .x6, .x7, .x12, .x13, .x14, .x15, .x16, .x17, .x21, .x28, .x29, .x30] s2 s4 ∧
          (∀ a, s4.getMem a = s2.getMem a) := by
        have hbr := bv_ofNat_and1_eq0 d.uInit.val (by omega)
        by_cases hev : d.uInit.val % 2 = 0
        · have hs3_pc : s3.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 214) := by
            rw [hs3, SymState.toState_pc]
            simp only [bvSymT5Pre.res, E.eval, BinOp.eval, CmpOp.eval, bne, Addr.eval, BitVec.add_zero,
              show (4360#64 : Word) = ADDR_UINIT from rfl, hd2.2.1, hbr, hev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
          have hstE := symRun_reloc bvSymT5Even bvIndepT5Even (bvSub 214 7 bvBlkT5Even rfl (by decide)) s3 hs3_pc
            (by simp [Result.obligs, bvSymT5Even.res, Oblig.all])
          set s4 := bvSymT5Even.res.st.toState s3 (bvSymT5Even.res.pc.eval s3 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 214)) - 0x1000#64)) with hs4
          have hregE : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] s3 s4 := SymState.regsPreserved (by decide) s3 _
          refine ⟨_, s4, by simp [bvSymT5Pre.res, bvSymT5Even.res], hstT5P.trans hstE,
            by rw [hs4, SymState.toState_pc]; simp only [bvSymT5Even.res, E.eval]; decide,
            by rw [hs4, SymState.toState_getReg]; simp [bvSymT5Even.res, RegFile.get, E.eval, hregT5P .x9 (by decide), hs2_9, p0, hev],
            by rw [hs4, SymState.toState_getReg]; simp [bvSymT5Even.res, RegFile.get, E.eval, hregT5P .x18 (by decide), hs2_18, p0, hev],
            by rw [hs4, SymState.toState_getReg]; simp [bvSymT5Even.res, RegFile.get, E.eval, hregT5P .x19 (by decide), hs2_19, p0, hev],
            by rw [hs4, SymState.toState_getReg]; simp [bvSymT5Even.res, RegFile.get, E.eval, hs3_7, p0, hev],
            by rw [hs4, SymState.toState_getReg]; simp [bvSymT5Even.res, RegFile.get, E.eval, hs3_28, p0, hev],
            by rw [hs4, SymState.toState_getReg]; simp [bvSymT5Even.res, RegFile.get, E.eval, hs3_29, p0, hev],
            (hregE .x21 (by decide)).trans hs3_21,
            hregT5P.trans hregE (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm),
            fun a => (SymState.memEq_of_nil bvMemNilT5Even s3 _ a).trans (hmemT5P a)⟩
        · have hs3_pc : s3.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 221) := by
            rw [hs3, SymState.toState_pc]
            simp only [bvSymT5Pre.res, E.eval, BinOp.eval, CmpOp.eval, bne, Addr.eval, BitVec.add_zero,
              show (4360#64 : Word) = ADDR_UINIT from rfl, hd2.2.1, hbr, hev, decide_false, Bool.not_false, ↓reduceIte]; decide
          have hstD := symRun_reloc bvSymT5Odd bvIndepT5Odd (bvSub 221 6 bvBlkT5Odd rfl (by decide)) s3 hs3_pc
            (by simp [Result.obligs, bvSymT5Odd.res, Oblig.all])
          set s4 := bvSymT5Odd.res.st.toState s3 (bvSymT5Odd.res.pc.eval s3 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 221)) - 0x1000#64)) with hs4
          have hregD : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] s3 s4 := SymState.regsPreserved (by decide) s3 _
          refine ⟨_, s4, by simp [bvSymT5Pre.res, bvSymT5Odd.res], hstT5P.trans hstD,
            by rw [hs4, SymState.toState_pc]; simp only [bvSymT5Odd.res, E.eval]; decide,
            by rw [hs4, SymState.toState_getReg]; simp [bvSymT5Odd.res, RegFile.get, E.eval, hs3_7, p0, hev],
            by rw [hs4, SymState.toState_getReg]; simp [bvSymT5Odd.res, RegFile.get, E.eval, hs3_28, p0, hev],
            by rw [hs4, SymState.toState_getReg]; simp [bvSymT5Odd.res, RegFile.get, E.eval, hs3_29, p0, hev],
            by rw [hs4, SymState.toState_getReg]; simp [bvSymT5Odd.res, RegFile.get, E.eval, hregT5P .x9 (by decide), hs2_9, p0, hev],
            by rw [hs4, SymState.toState_getReg]; simp [bvSymT5Odd.res, RegFile.get, E.eval, hregT5P .x18 (by decide), hs2_18, p0, hev],
            by rw [hs4, SymState.toState_getReg]; simp [bvSymT5Odd.res, RegFile.get, E.eval, hregT5P .x19 (by decide), hs2_19, p0, hev],
            (hregD .x21 (by decide)).trans hs3_21,
            hregT5P.trans hregD (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm),
            fun a => (SymState.memEq_of_nil bvMemNilT5Odd s3 _ a).trans (hmemT5P a)⟩
      obtain ⟨stO, s4, hstO_le, hstOrd5, hs4_pc, hs4_12, hs4_13, hs4_14, hs4_15, hs4_16, hs4_17, hs4_21, hreg4, hmem4⟩ := hord5
      have hstT5H := symRun_reloc bvSymT5Hash bvIndepT5Hash (bvSub 227 4 bvBlkT5Hash rfl (by decide)) s4 hs4_pc
        (by simp [Result.obligs, bvSymT5Hash.res, Oblig.all])
      set s5 := bvSymT5Hash.res.st.toState s4 (bvSymT5Hash.res.pc.eval s4 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 227)) - 0x1000#64)) with hs5
      have hs5_pc : s5.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 231) := by
        rw [hs5, SymState.toState_pc]; simp only [bvSymT5Hash.res, E.eval]; decide
      have hregT5H : RegsPreserved [.x10, .x11, .x21] s4 s5 := SymState.regsPreserved (by decide) s4 _
      have hmemT5H : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil bvMemNilT5Hash s4 _
      have hfj5 : fetch verifyImage s5 = some (.base (.JAL .x1 (-3328#21))) := by
        rw [CodeAt.fetch_at codeAt_VF_bgs_verify 231 0xb00ff0ef#32 rfl s5 hs5_pc]; rfl
      have hstJ5 := Steps.of_jal_ra hfj5
      set s6 := (s5.setReg .x1 (s5.pc + 4#64)).setPC (s5.pc + signExtend21 (-3328#21)) with hs6
      have hu_shr1 : BitVec.ofNat 64 d.uInit.val >>> 1 = BitVec.ofNat 64 (d.uInit.val / 2) := by
        apply BitVec.eq_of_toNat_eq; rw [bv_shr_ofNat_toNat _ 1 (by omega), bv_ofNat_toNat_of_lt (by omega)]; rfl
      have hs5_21 : s5.getReg .x21 = BitVec.ofNat 64 (d.uInit.val / 2) := by
        rw [hs5, SymState.toState_getReg]
        simp only [bvSymT5Hash.res, RegFile.get, E.eval, BinOp.eval, hs4_21, show (1#64 : Word).toNat % 64 = 1 from rfl, hu_shr1]
      have hhm5 := hashMergeC_spec codeAt_VF_hash_merge_c s6 (by change s5.pc + _ = _; rw [hs5_pc]; decide)
        (w0BgsTopMerge 5 (d.uInit.val / 2)) (BitVec.ofNat 64 d.pos.val) p0.1 p0.2
        (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5, SymState.toState_getReg]
            simp only [bvSymT5Hash.res, RegFile.get, E.eval, BinOp.eval, hs4_21,
              show (1#64 : Word).toNat % 64 = 1 from rfl, hu_shr1, show (12#64 : Word).toNat % 64 = 12 from rfl]
            exact w0BgsTopMerge5_rv64 (d.uInit.val / 2) (by omega))
        (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5, SymState.toState_getReg]; simp [bvSymT5Hash.res, RegFile.get, E.eval, hreg4 .x20 (by decide), hs2_20])
        (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5, SymState.toState_getReg]; simp [bvSymT5Hash.res, RegFile.get, E.eval, hs4_12])
        (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5, SymState.toState_getReg]; simp [bvSymT5Hash.res, RegFile.get, E.eval, hs4_13])
        (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5, SymState.toState_getReg]; simp [bvSymT5Hash.res, RegFile.get, E.eval, hs4_14])
        (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5, SymState.toState_getReg]; simp [bvSymT5Hash.res, RegFile.get, E.eval, hs4_15])
        (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5, SymState.toState_getReg]; simp [bvSymT5Hash.res, RegFile.get, E.eval, hs4_16])
        (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5, SymState.toState_getReg]; simp [bvSymT5Hash.res, RegFile.get, E.eval, hs4_17])
      -- Bind `ans5` → `hout_nodem` `[232]` + `[233..237]` → `bv_top_loop_spec` `[238..276]` → epilogue `[277..303]`
      have htop5 := SimRun.bind_flat (SimRun.steps_then ((hstOrd5.trans hstT5H).trans hstJ5) hhm5) (m₂ := 400)
        (Q := fun t (ans : BitVec 256) c =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          t.getMem ADDR_CLAIM = ans.extractLsb' 0 64 ∧
          t.getMem (ADDR_CLAIM + 8#64) = ans.extractLsb' 64 64 ∧
          t.getMem (ADDR_CLAIM + 16#64) = ans.extractLsb' 128 64 ∧
          t.getMem (ADDR_CLAIM + 24#64) = ans.extractLsb' 192 64 ∧
          RegsPreserved bgsVerifyClob s t ∧
          MemEqOutside bgsVerifyMemRanges s t ∧
          c.steps ≤ 450 ∧ c.cycles ≤ 1500 ∧ c.blocks = 5 ∧ c.calls = 5)
        (fun s7 ans5 c5 hP5 _ => by
          obtain ⟨c5', ⟨hs7_pc, hm0, hm8, hm16, hm24, hregHM5, hmemHM5, rfl⟩, _, hc5_eq⟩ := hP5
          have hs7_pc' : s7.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 232) := by
            rw [hs7_pc, hs6, jal_getReg_x1, hs5_pc]; decide
          have hfjH5 : fetch verifyImage s7 = some (.base (.JAL .x1 (-3392#21))) := by
            rw [CodeAt.fetch_at codeAt_VF_bgs_verify 232 0xac0ff0ef#32 rfl s7 hs7_pc']; rfl
          have hstJH5 := Steps.of_jal_ra hfjH5
          set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 (-3392#21)) with hs8
          obtain ⟨s9, hstHNM5, hs9_pc, hs9_10, hs9_11, hs9_12, hregHNM5, hmemHNM5⟩ :=
            houtNodeM_spec codeAt_VF_hout_nodem s8 (by change s7.pc + _ = _; rw [hs7_pc']; decide) ans5
              (by rw [hs8, jal_getMem]; exact hm0) (by rw [hs8, jal_getMem]; exact hm8)
              (by rw [hs8, jal_getMem]; exact hm16) (by rw [hs8, jal_getMem]; exact hm24)
          have hs9_pc' : s9.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 233) := by
            rw [hs9_pc, hs8, jal_getReg_x1, hs7_pc']; decide
          have hstT5Post := symRun_reloc bvSymT5Post bvIndepT5Post (bvSub 233 5 bvBlkT5Post rfl (by decide)) s9 hs9_pc'
            (by simp [Result.obligs, bvSymT5Post.res, Oblig.all])
          set s10 := bvSymT5Post.res.st.toState s9 (bvSymT5Post.res.pc.eval s9 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 233)) - 0x1000#64)) with hs10
          have hs10_pc : s10.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 238) := by
            rw [hs10, SymState.toState_pc]; simp only [bvSymT5Post.res, E.eval]; decide
          have hregT5Post : RegsPreserved [.x8, .x9, .x18, .x19, .x22] s9 s10 := SymState.regsPreserved (by decide) s9 _
          have hmemT5Post : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil bvMemNilT5Post s9 _
          have hreg2_10 : RegsPreserved bvTopClob s2 s10 := fun r hr => by
            have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
            rw [hregT5Post r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregHNM5 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs8, jal_getReg_ne _ _ _ hr1,
              hregHM5 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs6, jal_getReg_ne _ _ _ hr1,
              hregT5H r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg4 r (fun hm => hr (reg_mem_of_subset rfl hm))]
          have hmem2_10 : MemEqOutside hashBufRange s2 s10 := fun a ha => by
            rw [hmemT5Post, hmemHNM5, hs8, jal_getMem, hmemHM5 a ha, hs6, jal_getMem, hmemT5H, hmem4]
          have hsig10 : SigInMem s10 sig := SigInMem.of_memEqOutside hsig2 hmem2_10
            (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; decide)
          have hloop := bv_top_loop_spec d sig 4 0 (by decide) (by decide) (loNodeM ans5) s10 hs10_pc hsig10
            (by rw [hs10, SymState.toState_getReg]; simp [bvSymT5Post.res, RegFile.get, E.eval])
            (by rw [hs10, SymState.toState_getReg]; simp [bvSymT5Post.res, RegFile.get, E.eval, hs9_10])
            (by rw [hs10, SymState.toState_getReg]; simp [bvSymT5Post.res, RegFile.get, E.eval, hs9_11])
            (by rw [hs10, SymState.toState_getReg]; simp [bvSymT5Post.res, RegFile.get, E.eval, hs9_12])
            ((hreg2_10 .x20 (by decide)).trans hs2_20)
            (by rw [hregT5Post .x21 (by decide), hregHNM5 .x21 (by decide), hs8, jal_getReg_ne _ _ _ (by decide),
                hregHM5 .x21 (by decide), hs6, jal_getReg_ne _ _ _ (by decide), hs5_21]; rfl)
            (by rw [hs10, SymState.toState_getReg]; simp [bvSymT5Post.res, RegFile.get, E.eval])
          -- Epilogue `[277..303]`
          refine (SimRun.steps_then ((hstJH5.trans hstHNM5).trans hstT5Post) hloop).then_steps_var (M := 27)
            (Q := fun t ans c =>
              t.pc = s.getReg .x1 &&& ~~~1#64 ∧
              t.getMem ADDR_CLAIM = ans.extractLsb' 0 64 ∧
              t.getMem (ADDR_CLAIM + 8#64) = ans.extractLsb' 64 64 ∧
              t.getMem (ADDR_CLAIM + 16#64) = ans.extractLsb' 128 64 ∧
              t.getMem (ADDR_CLAIM + 24#64) = ans.extractLsb' 192 64 ∧
              RegsPreserved bgsVerifyClob s t ∧
              MemEqOutside bgsVerifyMemRanges s t ∧
              (c5.add c).steps ≤ 450 ∧ (c5.add c).cycles ≤ 1500 ∧ (c5.add c).blocks = 5 ∧ (c5.add c).calls = 5)
            (fun s11 ans cL hPL _ => by
              obtain ⟨cL', ⟨hs11_pc, htm0, htm8, htm16, htm24, hregL, hmemL, hcL_st, hcL_cyc, hcL_blk, hcL_cal⟩, _, rfl⟩ := hPL
              have hs11_2 : s11.getReg .x2 = BV_SP_FRAME := (hregL .x2 (by decide)).trans ((hreg2_10 .x2 (by decide)).trans hs2_2)
              -- Epilogue `[277..288]` (`bvSymEpilClaim`) + `[289..302]` (`bvSymEpilRest`) + `ret` `[303]`
              have hoblEC : bvSymEpilClaim.res.obligs s11 := by
                simp only [Result.obligs, bvSymEpilClaim.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
              have hstEC := symRun_reloc bvSymEpilClaim bvIndepEpilClaim (bvSub 277 12 bvBlkEpilClaim rfl (by decide)) s11 hs11_pc hoblEC
              set s11a := bvSymEpilClaim.res.st.toState s11 (bvSymEpilClaim.res.pc.eval s11 + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 277)) - 0x1000#64)) with hs11a
              have hs11a_pc : s11a.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 289) := by
                rw [hs11a, SymState.toState_pc]; simp only [bvSymEpilClaim.res, E.eval]; decide
              have hregEC : RegsPreserved [.x5, .x6, .x7] s11 s11a := SymState.regsPreserved (by decide) s11 _
              have hmemEC : MemEqOutside [(0x1080, 0x10a0)] s11 s11a := by
                rw [hs11a]; apply SymState.memEqOutside s11 _
                intro kv hkv a ha
                have h0 := ha (0x1080, 0x10a0) (by simp)
                simp only [bvSymEpilClaim.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
                rcases hkv with rfl | rfl | rfl | rfl <;>
                  (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, BitVec.add_zero] at heq;
                   have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at h0 this; omega)
              have hs11a_2 : s11a.getReg .x2 = BV_SP_FRAME := (hregEC .x2 (by decide)).trans hs11_2
              have hoblER : bvSymEpilRest.res.obligs s11a := by
                simp only [Result.obligs, bvSymEpilRest.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs11a_2, BitVec.add_zero]; decide
              have hstER := symRun_reloc bvSymEpilRest bvIndepEpilRest (bvSub 289 14 bvBlkEpilRest rfl (by decide)) s11a hs11a_pc hoblER
              set s12 := bvSymEpilRest.res.st.toState s11a (bvSymEpilRest.res.pc.eval s11a + ((VF_BV_BASE + BitVec.ofNat 64 (4 * 289)) - 0x1000#64)) with hs12
              have hs12_pc : s12.pc = VF_BV_BASE + BitVec.ofNat 64 (4 * 303) := by
                rw [hs12, SymState.toState_pc]; simp only [bvSymEpilRest.res, E.eval]; decide
              have hregER : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] s11a s12 :=
                SymState.regsPreserved (by decide) s11a _
              have hmemER : ∀ a, s12.getMem a = s11a.getMem a := SymState.memEq_of_nil bvMemNilEpilRest s11a _
              have hregE : RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] s11 s12 :=
                hregEC.trans hregER (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)
              have hmemE : MemEqOutside [(0x1080, 0x10a0)] s11 s12 := fun a ha => (hmemER a).trans (hmemEC a ha)
              have hret := Steps.of_ret codeAt_VF_bgs_verify 303 rfl s12 hs12_pc
              set t := s12.setPC (s12.getReg .x1 &&& ~~~1#64) with ht
              have hmem1_11 : MemEqOutside hashBufRange s1 s11 := (hmemR.trans hmem2_10).trans hmemL
              have hsp_eq : ∀ off, off ≤ 96 → s11a.getMem (BV_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (BV_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff => by
                rw [hmemEC _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [BV_SP_FRAME, BitVec.toNat_add]; omega)]
                exact hmem1_11 _ (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; right; simp [BV_SP_FRAME, BitVec.toNat_add]; omega)
              have hs12_1 : s12.getReg .x1 = s.getReg .x1 := by
                rw [hs12, SymState.toState_getReg]
                simp only [bvSymEpilRest.res, RegFile.get, E.eval, Addr.eval, hs11a_2, BitVec.add_zero]
                have h0 := hsp_eq 0 (by decide); simp only [BitVec.add_zero] at h0
                rw [h0]; simpa only [BitVec.add_zero] using hs1_sp 0 .x1 (Or.inl ⟨rfl, rfl⟩)
              refine ⟨27, 27, t, le_rfl, Steps.of_eq ((hstEC.trans hstER).trans hret) (by simp [bvSymEpilClaim.res, bvSymEpilRest.res]) (by simp [bvSymEpilClaim.res, bvSymEpilRest.res]),
                by change s12.getReg .x1 &&& ~~~1#64 = _; rw [hs12_1],
                by rw [ht, MachineState.getMem_setPC, hmemER, hs11a, SymState.toState_getMem]; simp [bvSymEpilClaim.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_CLAIM, show (4160#64 : Word) = ADDR_HOUT from rfl, htm0],
                by rw [ht, MachineState.getMem_setPC, hmemER, hs11a, SymState.toState_getMem]; simp [bvSymEpilClaim.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_CLAIM, show (4168#64 : Word) = ADDR_HOUT + 8#64 from rfl, htm8],
                by rw [ht, MachineState.getMem_setPC, hmemER, hs11a, SymState.toState_getMem]; simp [bvSymEpilClaim.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_CLAIM, show (4176#64 : Word) = ADDR_HOUT + 16#64 from rfl, htm16],
                by rw [ht, MachineState.getMem_setPC, hmemER, hs11a, SymState.toState_getMem]; simp [bvSymEpilClaim.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_CLAIM, show (4184#64 : Word) = ADDR_HOUT + 24#64 from rfl, htm24],
                ?_, ?_, ?_, ?_, ?_, ?_⟩
              · -- `RegsPreserved bgsVerifyClob s t`
                intro reg hreg
                rw [ht, MachineState.getReg_setPC]
                by_cases h1 : reg = .x1
                · subst h1; exact hs12_1
                by_cases h2 : reg = .x2
                · subst h2; rw [hs12, SymState.toState_getReg]; simp [bvSymEpilRest.res, RegFile.get, E.eval, BinOp.eval, hs11a_2, BV_SP_FRAME, hsp]
                by_cases h8 : reg = .x8
                · subst h8; rw [hs12, SymState.toState_getReg]; simp [bvSymEpilRest.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs11a_2, hsp_eq 8 (by decide), hs1_sp 8 .x8 (by simp)]
                by_cases h9 : reg = .x9
                · subst h9; rw [hs12, SymState.toState_getReg]; simp [bvSymEpilRest.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs11a_2, hsp_eq 16 (by decide), hs1_sp 16 .x9 (by simp)]
                by_cases h18 : reg = .x18
                · subst h18; rw [hs12, SymState.toState_getReg]; simp [bvSymEpilRest.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs11a_2, hsp_eq 24 (by decide), hs1_sp 24 .x18 (by simp)]
                by_cases h19 : reg = .x19
                · subst h19; rw [hs12, SymState.toState_getReg]; simp [bvSymEpilRest.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs11a_2, hsp_eq 32 (by decide), hs1_sp 32 .x19 (by simp)]
                by_cases h20 : reg = .x20
                · subst h20; rw [hs12, SymState.toState_getReg]; simp [bvSymEpilRest.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs11a_2, hsp_eq 40 (by decide), hs1_sp 40 .x20 (by simp)]
                by_cases h21 : reg = .x21
                · subst h21; rw [hs12, SymState.toState_getReg]; simp [bvSymEpilRest.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs11a_2, hsp_eq 48 (by decide), hs1_sp 48 .x21 (by simp)]
                by_cases h22 : reg = .x22
                · subst h22; rw [hs12, SymState.toState_getReg]; simp [bvSymEpilRest.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs11a_2, hsp_eq 56 (by decide), hs1_sp 56 .x22 (by simp)]
                by_cases h23 : reg = .x23
                · subst h23; rw [hs12, SymState.toState_getReg]; simp [bvSymEpilRest.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs11a_2, hsp_eq 64 (by decide), hs1_sp 64 .x23 (by simp)]
                by_cases h24 : reg = .x24
                · subst h24; rw [hs12, SymState.toState_getReg]; simp [bvSymEpilRest.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs11a_2, hsp_eq 72 (by decide), hs1_sp 72 .x24 (by simp)]
                by_cases h25 : reg = .x25
                · subst h25; rw [hs12, SymState.toState_getReg]; simp [bvSymEpilRest.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs11a_2, hsp_eq 80 (by decide), hs1_sp 80 .x25 (by simp)]
                by_cases h26 : reg = .x26
                · subst h26; rw [hs12, SymState.toState_getReg]; simp [bvSymEpilRest.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs11a_2, hsp_eq 88 (by decide), hs1_sp 88 .x26 (by simp)]
                by_cases h27 : reg = .x27
                · subst h27; rw [hs12, SymState.toState_getReg]; simp [bvSymEpilRest.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs11a_2, hsp_eq 96 (by decide), hs1_sp 96 .x27 (by simp)]
                -- Only `.x0`, `.x3`, `.x4` remain!
                have hreg_only : reg = .x0 ∨ reg = .x3 ∨ reg = .x4 := by
                  cases reg <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
                    exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h8 | exact absurd rfl h9 |
                    exact absurd rfl h18 | exact absurd rfl h19 | exact absurd rfl h20 | exact absurd rfl h21 |
                    exact absurd rfl h22 | exact absurd rfl h23 | exact absurd rfl h24 | exact absurd rfl h25 |
                    exact absurd rfl h26 | exact absurd rfl h27 | exact absurd (by decide) hreg
                rcases hreg_only with rfl | rfl | rfl <;>
                  rw [hregE _ (by decide), hregL _ (by decide), hreg2_10 _ (by decide), hregR _ (by decide), hregP _ (by decide)]
              · -- `MemEqOutside bgsVerifyMemRanges s t`
                intro a ha
                have h0 := ha (0x1000, 0x1060) (by simp [bgsVerifyMemRanges])
                have h1 := ha (0x1080, 0x10a0) (by simp [bgsVerifyMemRanges])
                have h2 := ha (BV_SP_FRAME.toNat, DATA_BASE.toNat) (by simp [bgsVerifyMemRanges])
                rw [ht, MachineState.getMem_setPC,
                  hmemE a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
                  hmem1_11 a (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; exact h0),
                  hmemP a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h2)]
              · rw [hc5_eq]; simp only [ExecCost.add, bvSymT5Hash.res, bvSymT5Post.res] at hcL_st ⊢; omega
              · rw [hc5_eq]; simp only [ExecCost.add, bvSymT5Hash.res, bvSymT5Post.res, ORACLE_QUERY_RISCV_CYCLES] at hcL_cyc ⊢; omega
              · rw [hc5_eq]; simp only [ExecCost.add, hcL_blk]
              · rw [hc5_eq]; simp only [ExecCost.add, hcL_cal])
          |>.conseq (by simp only [bvSymT5Post.res]; omega) (fun _ _ _ h _ => h))
      refine htop5.conseq (by simp only [bvSymT5Hash.res]; omega) ?_
      rintro t ans cTop ⟨htpc, hc0, hc8, hc16, hc24, hregAll, hmemAll, hcT_st, hcT_cyc, hcT_blk, hcT_cal⟩ _
      refine ⟨htpc, hc0, hc8, hc16, hc24, hregAll, hmemAll, ?_, ?_, ?_, ?_⟩
      · simp only [ExecCost.add, bvSymProlSave.res, bvSymProlInit.res, bgsRoundsSumCalls_12] at hcR_st ⊢; omega
      · simp only [ExecCost.add, bvSymProlSave.res, bvSymProlInit.res, bgsRoundsSumCalls_12, ORACLE_QUERY_RISCV_CYCLES] at hcR_cyc ⊢; omega
      · simp only [ExecCost.add, hcR_blk, hcT_blk, bgsRoundsSumCalls_12]
      · simp only [ExecCost.add, hcR_cal, hcT_cal, bgsRoundsSumCalls_12])).conseq (by simp only [bvSymProlSave.res, bvSymProlInit.res, bgsRoundsSumCalls_12]; omega) (fun _ _ _ h _ => h)

end ShrincsGolfCandidate.F5_2871.Machine.BgsVerifyProof
