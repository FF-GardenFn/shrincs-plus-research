-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.Machine.VfUnrankCwProof
import ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
import ShrincsGolfCandidate.M167_2832.Scheme

/-!
# `M167_2832` BGS-CC Verification Helpers (`VfBgsVerifyHelpers.lean`)

Shape, digit, header-packing, guard-chain equivalence, and `SimRun.bind_to` helpers
shared across `VfBgsVerifyClimb`, `VfBgsVerifyRounds`, and `VfBgsVerifyProof`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open scoped BigOperators
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankCwProof

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def sliceCode (code : List (BitVec 32)) (off len : Nat) : List (BitVec 32) :=
  (code.drop off).take len

theorem SimRun.bind_to {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁) (k2 : Nat)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) k2 (fun u b c₂ => Q u b (c₁.add c₂)))
    (hm : m₁ + k2 ≤ m) :
    SimRun image s (ideal₁ >>= ideal₂) m Q :=
  (SimRun.bind_flat h₁ h₂).conseq hm (fun _ _ _ h _ => h)

theorem bv_sub_ofNat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64 := by omega) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega)]
  have h1 : 2 ^ 64 - b + a = (a - b) + 2 ^ 64 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem accessValid_rodata (off : Nat) (hoff : off < 1040) :
    accessValid (DATA_BASE + BitVec.ofNat 64 off) 1 = true :=
  accessValid_of_nat _ 1
    (by rw [rodata_addr_toNat off hoff]; unfold RODATA_LO MEMORY_BYTES; omega)
    (by omega)

theorem bv_and_not1_of_mod4 {w : Word} (hw : w.toNat % 4 = 0) : w &&& ~~~1#64 = w :=
  bv_and_not_one_of_even (by omega)

theorem bv_insn_38 : CODE_bgs_verify[38]? = some 0xa6cff0ef#32 := by decide
theorem bv_insn_67 : CODE_bgs_verify[67]? = some 0x898ff0ef#32 := by decide
theorem bv_insn_84 : CODE_bgs_verify[84]? = some 0x804ff0ef#32 := by decide
theorem bv_insn_86 : CODE_bgs_verify[86]? = some 0xf99fe0ef#32 := by decide
theorem bv_insn_99 : CODE_bgs_verify[99]? = some 0x0002cd83#32 := by decide
theorem bv_insn_114 : CODE_bgs_verify[114]? = some 0xfddfe0ef#32 := by decide
theorem bv_insn_143 : CODE_bgs_verify[143]? = some 0xf69fe0ef#32 := by decide
theorem bv_insn_168 : CODE_bgs_verify[168]? = some 0xeb5fe0ef#32 := by decide
theorem bv_insn_171 : CODE_bgs_verify[171]? = some 0xe75fe0ef#32 := by decide
theorem bv_insn_174 : CODE_bgs_verify[174]? = some 0xe39fe0ef#32 := by decide
theorem bv_insn_213 : CODE_bgs_verify[213]? = some 0xe01fe0ef#32 := by decide
theorem bv_insn_214 : CODE_bgs_verify[214]? = some 0xdc9fe0ef#32 := by decide
theorem bv_insn_252 : CODE_bgs_verify[252]? = some 0x00008067#32 := by decide

/-! ### BGS Shape, Digit, Header, and Chain Equivalence Helpers -/

def bgsSh (ri : Nat) : Nat :=
  if ri = 0 then 0 else if ri = 11 then 2 else 1

theorem bgsSh_lt3 (ri : Nat) : bgsSh ri < 3 := by
  unfold bgsSh; split_ifs <;> decide

theorem bgsShapeOf_m_eq (ri : Nat) :
    (bgsShapeOf (bgsSh ri)).m = if ri = 11 then 3 else 4 := by
  unfold bgsSh; split_ifs <;> first | omega | rfl

theorem bgsRoundL_le_shape_m (ri : Nat) : bgsRoundL ri ≤ (bgsShapeOf (bgsSh ri)).m := by
  unfold bgsRoundL bgsSh; split_ifs <;> first | omega | decide

theorem bgsRoundCap_eq_shape (ri d : Nat) (hd : d < bgsRoundL ri) :
    (bgsShapeOf (bgsSh ri)).caps ⟨d, lt_of_lt_of_le hd (bgsRoundL_le_shape_m ri)⟩ = bgsRoundCap ri d := by
  by_cases h0 : ri = 0
  · subst h0; rfl
  · by_cases h11 : ri = 11
    · subst h11; rfl
    · have hsh : bgsSh ri = 1 := by simp [bgsSh, h0, h11]
      have hcap : bgsRoundCap ri d = capM d := by simp [bgsRoundCap, h0, h11]
      rw [hcap]; generalize_proofs hp; revert hp; rw [hsh]; intro _; rfl

theorem bgsRoundCap_le_16 (ri d : Nat) (hd : d < bgsRoundL ri) : bgsRoundCap ri d ≤ 16 := by
  by_cases h0 : ri = 0
  · subst h0; simp only [bgsRoundL, show (0 : Nat) ≠ 11 by decide, ↓reduceIte] at hd
    simp only [bgsRoundCap, ↓reduceIte]
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  · by_cases h11 : ri = 11
    · subst h11; simp only [bgsRoundL, ↓reduceIte] at hd
      simp only [bgsRoundCap, h0, ↓reduceIte]
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> decide
    · simp only [bgsRoundL, h11, ↓reduceIte] at hd
      simp only [bgsRoundCap, h0, h11, ↓reduceIte]
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

theorem bgsRoundDigits_eq_unrank (gd : GoodDigest) (ri : Nat) (hri : ri < 12) :
    gd.roundDigits ri = unrankRec (bgsShapeOf (bgsSh ri)) 0 (bgsShapeOf (bgsSh ri)).E (gd.rank ri) := by
  unfold GoodDigest.roundDigits GoodDigest.rank bgsSh
  by_cases h0 : ri = 0
  · subst h0; rfl
  · by_cases h11 : ri = 11
    · subst h11; rfl
    · have hsub : ri - 1 < 10 := by omega
      simp [h0, h11, hsub, bgsShapeOf, shapeM, unrankM]

theorem gd_rank_lt (gd : GoodDigest) (ri : Nat) (hri : ri < 12) :
    gd.rank ri < (bgsShapeOf (bgsSh ri)).N := by
  unfold GoodDigest.rank bgsSh
  by_cases h0 : ri = 0
  · subst h0; exact gd.rk0.isLt
  · by_cases h11 : ri = 11
    · subst h11; exact gd.rk11.isLt
    · have hsub : ri - 1 < 10 := by omega
      simp only [h0, h11, hsub, ↓reduceIte, ↓reduceDIte, bgsShapeOf, shapeM]
      exact (gd.rkM ⟨ri - 1, hsub⟩).isLt

theorem gd_pos_lt (gd : GoodDigest) : gd.posNat < 2 ^ 40 :=
  lt_trans (htPosToNat_lt gd.htPos) (by decide)

theorem gd_owner_lt (gd : GoodDigest) (ri : Nat) : gd.owner ri < 256 :=
  bgsOwnerOf_lt_256 gd.uInit gd.leaves0 ri

theorem gd_leaf_lt (gd : GoodDigest) (ri : Nat) : gd.leaf ri < 16 := by
  unfold GoodDigest.leaf
  by_cases h11 : ri < 11
  · rw [dif_pos h11]; exact (gd.leaves0 ⟨ri, h11⟩).isLt
  · rw [dif_neg h11]; split_ifs
    · exact lt_trans gd.leaf11.isLt (by decide)
    · decide

theorem gd_roundDigits_le_cap (gd : GoodDigest) (ri d : Nat) (hri : ri < 12) (hd : d < bgsRoundL ri) :
    (gd.roundDigits ri).getD d 0 ≤ bgsRoundCap ri d := by
  unfold GoodDigest.roundDigits bgsRoundCap bgsRoundL at *
  by_cases h0 : ri = 0
  · subst h0; simp only [↓reduceIte] at hd ⊢
    exact r0Digit_le gd.rk0 ⟨d, hd⟩
  · by_cases h11 : ri = 11
    · subst h11; simp only [show (11 : Nat) ≠ 0 by decide, ↓reduceIte] at hd ⊢
      exact rLDigit_le gd.rk11 ⟨d, by omega⟩
    · have hsub : ri - 1 < 10 := by omega
      simp only [h0, h11, hsub, ↓reduceIte, ↓reduceDIte] at hd ⊢
      exact rMDigit_le (gd.rkM ⟨ri - 1, hsub⟩) ⟨d, hd⟩

theorem gd_round11_d2_le (gd : GoodDigest) :
    (gd.roundDigits 11).getD 2 0 ≤ capL 2 :=
  rLDigit_le gd.rk11 ⟨2, by decide⟩

theorem bgsRoundEdgeOff_eq (ri : Nat) (hri : ri < 12) : bgsRoundEdgeOff ri = 4 * ri := by
  unfold bgsRoundEdgeOff; split_ifs <;> omega

theorem sliceChains_bgs_getD (p : ParsedSig) (ri d : Nat) (hri : ri < 12) (hd : d < bgsRoundL ri) :
    (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)).getD d 0 =
      p.chains ⟨4 * ri + d, by unfold bgsRoundL at hd; unfold N_CHAINS; split_ifs at hd <;> omega⟩ := by
  unfold sliceChains
  rw [bgsRoundEdgeOff_eq ri hri, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hd, Option.map_some, Option.getD_some]
  rw [dif_pos (by unfold bgsRoundL at hd; unfold N_CHAINS; split_ifs at hd <;> omega)]

theorem bgsWord1_rv64 (pos ow : Nat) (hpos : pos < 2 ^ 40) (how : ow < 2 ^ 16) :
    BitVec.ofNat 64 pos ||| (BitVec.ofNat 64 ow <<< 48) =
      BitVec.ofNat 64 (bgsWord1 pos 0 ow) := by
  have h1 : pos < 2 ^ 48 := lt_trans hpos (by decide)
  have h2 : ow * 2 ^ 48 < 2 ^ 64 := by
    have : 2 ^ 16 * 2 ^ 48 = 2 ^ 64 := by decide
    have := Nat.mul_lt_mul_of_pos_right how (by decide : 0 < 2 ^ 48)
    omega
  rw [bv_or_shift_eq_add h1 (by decide) h2]
  unfold bgsWord1
  rw [Nat.mod_eq_of_lt hpos, Nat.mod_eq_of_lt how]
  simp

theorem packHdr0_bgsGuard11_rv64 (lf : Nat) (hlf : lf < 4096) :
    (0x2000b300#64 : Word) ||| (BitVec.ofNat 64 lf <<< 16) =
      packHdr0 0 KIND_BGS_GUARD 11 lf 2 0 0 := by
  have h := packHdr0_or_fields 0 KIND_BGS_GUARD 11 lf 2 0 (by decide) (by decide) (by decide) hlf (by decide) (by decide)
  rw [← h]; simp only [KIND_BGS_GUARD, BitVec.or_zero, BitVec.zero_or, show (0#64 <<< 40 : Word) = 0#64 from rfl]
  have h1 : (((3#64 <<< 8 : Word) ||| (11#64 <<< 12)) ||| (BitVec.ofNat 64 lf <<< 16)) ||| (2#64 <<< 28) =
      (((3#64 <<< 8 : Word) ||| (11#64 <<< 12)) ||| (2#64 <<< 28)) ||| (BitVec.ofNat 64 lf <<< 16) := by
    rw [BitVec.or_assoc, BitVec.or_comm (BitVec.ofNat 64 lf <<< 16), ← BitVec.or_assoc]
  rw [h1]; rfl

theorem packHdr0_bgsLeafGL_rv64 (ri lf : Nat) (hri : ri < 16) (hlf : lf < 4096) :
    ((0x400#64 : Word) ||| (BitVec.ofNat 64 ri <<< 12)) ||| (BitVec.ofNat 64 lf <<< 16) =
      packHdr0 0 KIND_BGS_LEAF ri lf 0 0 0 := by
  have h := packHdr0_or_fields 0 KIND_BGS_LEAF ri lf 0 0 (by decide) (by decide) hri hlf (by decide) (by decide)
  simpa [KIND_BGS_LEAF, show (4#64 <<< 8 : Word) = 0x400#64 from rfl] using h

theorem packHdr0_bgsGuard_rv64 (ri idx d : Nat) (hri : ri < 16) (hidx : idx < 4096) (hd : d < 32) :
    (((0x300#64 : Word) ||| (BitVec.ofNat 64 ri <<< 12)) ||| (BitVec.ofNat 64 idx <<< 16)) |||
      (BitVec.ofNat 64 d <<< 28) = packHdr0 0 KIND_BGS_GUARD ri idx d 0 0 := by
  have h := packHdr0_or_fields 0 KIND_BGS_GUARD ri idx d 0 (by decide) (by decide) hri hidx hd (by decide)
  simpa [KIND_BGS_GUARD, show (3#64 <<< 8 : Word) = 0x300#64 from rfl] using h

theorem packHdr0_bgsNode_rv64 (ri idx d : Nat) (hri : ri < 16) (hidx : idx < 4096) (hd : d < 32) :
    (((0x500#64 : Word) ||| (BitVec.ofNat 64 ri <<< 12)) ||| (BitVec.ofNat 64 idx <<< 16)) |||
      (BitVec.ofNat 64 d <<< 28) = packHdr0 0 KIND_BGS_NODE ri idx d 0 0 := by
  have h := packHdr0_or_fields 0 KIND_BGS_NODE ri idx d 0 (by decide) (by decide) hri hidx hd (by decide)
  simpa [KIND_BGS_NODE, show (5#64 <<< 8 : Word) = 0x500#64 from rfl] using h

theorem packHdr0_bgsMerkle_rv64 (idx k : Nat) (hidx : idx < 4096) (hk : k < 32) :
    ((0x600#64 : Word) ||| (BitVec.ofNat 64 idx <<< 16)) ||| (BitVec.ofNat 64 k <<< 28) =
      packHdr0 0 KIND_BGS_MERKLE 0 idx k 0 0 := by
  have h := packHdr0_or_fields 0 KIND_BGS_MERKLE 0 idx k 0 (by decide) (by decide) (by decide) hidx hk (by decide)
  simpa [KIND_BGS_MERKLE, show (6#64 <<< 8 : Word) = 0x600#64 from rfl] using h

theorem chainIdeal_eq_bgsGuardChainM_11 (pos ow lf : Nat) :
    ∀ steps start nd,
      chainIdeal KIND_BGS_GUARD 11 lf 2 (bgsWord1 pos 0 ow) true start steps nd =
        bgsGuardChainM pos 11 ow 2 lf start steps nd := by
  intro steps; induction steps with
  | zero => intro _ _; rfl
  | succ steps ih =>
    intro start nd
    simp only [chainIdeal, bgsGuardChainM, wireBgsGuard, bgsGuardRed, true_and]
    congr 1; funext ans; exact ih (start + 1) _

theorem chainIdeal_eq_bgsGuardChainM_noStep1 (pos ri ow d idx : Nat) (hne : ¬(ri = 11 ∧ d = 2)) :
    ∀ steps start nd,
      chainIdeal KIND_BGS_GUARD ri idx d (bgsWord1 pos 0 ow) false start steps nd =
        bgsGuardChainM pos ri ow d idx start steps nd := by
  intro steps; induction steps with
  | zero => intro _ _; rfl
  | succ steps ih =>
    intro start nd
    simp only [chainIdeal, bgsGuardChainM, wireBgsGuard, bgsGuardRed, Bool.false_eq_true,
      false_and, ↓reduceIte]
    have hne' : ¬(ri = 11 ∧ d = 2 ∧ start = 0) := fun h => hne ⟨h.1, h.2.1⟩
    congr 1; funext ans; rw [if_neg hne']; exact ih (start + 1) _

theorem bv_ofNat_xor1 (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n ^^^ 1#64 = BitVec.ofNat 64 (n ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt hn, show (1#64 : Word).toNat = 1 from rfl,
    bv_ofNat_toNat_of_lt (Nat.xor_lt_two_pow (n := 64) hn (by decide))]

theorem bv_ofNat_and1_eq0 (n : Nat) (hn : n < 2 ^ 64) :
    ((BitVec.ofNat 64 n &&& 1#64) == 0#64) = decide (n % 2 = 0) := by
  have h1 : (BitVec.ofNat 64 n &&& 1#64).toNat = n % 2 := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl,
      bv_and_mask_toNat _ 1 (by decide), bv_ofNat_toNat_of_lt hn]; rfl
  by_cases h0 : n % 2 = 0
  · simp only [h0, decide_true, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq; rw [h1, h0]; rfl
  · simp only [h0, decide_false, beq_eq_false_iff_ne]
    intro heq; have := congrArg BitVec.toNat heq; rw [h1] at this; exact h0 this

theorem bv_or_eq_zero_iff (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ((BitVec.ofNat 64 a ||| BitVec.ofNat 64 b) == 0#64) = decide (a = 0 ∧ b = 0) := by
  by_cases h : a = 0 ∧ b = 0
  · rcases h with ⟨rfl, rfl⟩; rfl
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have h0 : (BitVec.ofNat 64 a ||| BitVec.ofNat 64 b).toNat = 0 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h0
    have h1 := Nat.eq_of_testBit_eq (x := a) (y := 0) (fun k => by
      have hk := congrArg (fun x => x.testBit k) h0
      rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hk
      rw [Nat.zero_testBit]; exact hk.1)
    have h2 := Nat.eq_of_testBit_eq (x := b) (y := 0) (fun k => by
      have hk := congrArg (fun x => x.testBit k) h0
      rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hk
      rw [Nat.zero_testBit]; exact hk.2)
    exact h ⟨h1, h2⟩

theorem bgs_climb_blocks_sum (ri : Nat) (ds : List Nat) (L : Nat) :
    ∀ rem k,
      ∑ j ∈ Finset.range (rem + 1), (bgsRoundCap ri (L - 1 - (k + j)) + ds.getD (L - 1 - (k + j)) 0 + 1) =
        (bgsRoundCap ri (L - 1 - k) + ds.getD (L - 1 - k) 0 + 1) +
        ∑ j ∈ Finset.range rem, (bgsRoundCap ri (L - 1 - ((k + 1) + j)) + ds.getD (L - 1 - ((k + 1) + j)) 0 + 1) := by
  intro rem k
  rw [Finset.sum_range_succ']
  simp only [Nat.add_zero]
  rw [Nat.add_comm]
  congr 1; apply Finset.sum_congr rfl; intro j _
  rw [show k + (j + 1) = k + 1 + j by omega]

theorem bgs_round_blocks_11 (gd : GoodDigest) :
    (gd.roundDigits 11).getD 2 0 +
      ∑ j ∈ Finset.range (bgsRoundL 11),
        (bgsRoundCap 11 (bgsRoundL 11 - 1 - (0 + j)) + (gd.roundDigits 11).getD (bgsRoundL 11 - 1 - (0 + j)) 0 + 1) = 49 := by
  have hsum := BgsCode.rLDigit_sum gd.rk11
  rw [Fin.sum_univ_three] at hsum
  have hds : gd.roundDigits 11 = BgsCode.unrankL gd.rk11.val := rfl
  simp only [bgsRoundL, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add,
    Nat.reduceSub, bgsRoundCap, show (11 : Nat) ≠ 0 by decide, capL, BGS_EL, hds] at hsum ⊢
  change (unrankL gd.rk11.val).getD 2 0 + (16 + (unrankL gd.rk11.val).getD 1 0 + 1 +
    (10 + (unrankL gd.rk11.val).getD 0 0 + 1)) = 49
  change (unrankL gd.rk11.val).getD 0 0 + (unrankL gd.rk11.val).getD 1 0 +
    (unrankL gd.rk11.val).getD 2 0 = 21 at hsum
  omega

theorem bgs_round_blocks_mid (gd : GoodDigest) {ri : Nat} (h1 : 1 ≤ ri) (h10 : ri ≤ 10) :
    1 + ∑ j ∈ Finset.range (bgsRoundL ri),
      (bgsRoundCap ri (bgsRoundL ri - 1 - (0 + j)) + (gd.roundDigits ri).getD (bgsRoundL ri - 1 - (0 + j)) 0 + 1) = 42 := by
  have hr0 : ri ≠ 0 := by omega
  have hr11 : ri ≠ 11 := by omega
  have hsub : ri - 1 < 10 := by omega
  have hsum := BgsCode.rMDigit_sum (gd.rkM ⟨ri - 1, hsub⟩)
  rw [Fin.sum_univ_four] at hsum
  have hds : gd.roundDigits ri = BgsCode.unrankM (gd.rkM ⟨ri - 1, hsub⟩).val := by
    unfold GoodDigest.roundDigits; simp [hr0, hr11, hsub]
  simp only [bgsRoundL, hr11, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add,
    Nat.reduceSub, bgsRoundCap, hr0, capM, BGS_EM, hds] at hsum ⊢
  change 1 + (4 + (unrankM (gd.rkM ⟨ri - 1, hsub⟩).val).getD 3 0 + 1 +
    (8 + (unrankM (gd.rkM ⟨ri - 1, hsub⟩).val).getD 2 0 + 1) +
    (8 + (unrankM (gd.rkM ⟨ri - 1, hsub⟩).val).getD 1 0 + 1) +
    (7 + (unrankM (gd.rkM ⟨ri - 1, hsub⟩).val).getD 0 0 + 1)) = 42
  change (unrankM (gd.rkM ⟨ri - 1, hsub⟩).val).getD 0 0 + (unrankM (gd.rkM ⟨ri - 1, hsub⟩).val).getD 1 0 +
    (unrankM (gd.rkM ⟨ri - 1, hsub⟩).val).getD 2 0 + (unrankM (gd.rkM ⟨ri - 1, hsub⟩).val).getD 3 0 = 10 at hsum
  omega

theorem bgs_round_blocks_0 (gd : GoodDigest) :
    1 + ∑ j ∈ Finset.range (bgsRoundL 0),
      (bgsRoundCap 0 (bgsRoundL 0 - 1 - (0 + j)) + (gd.roundDigits 0).getD (bgsRoundL 0 - 1 - (0 + j)) 0 + 1) = 53 := by
  have hsum := BgsCode.r0Digit_sum gd.rk0
  rw [Fin.sum_univ_four] at hsum
  have hds : gd.roundDigits 0 = BgsCode.unrank0 gd.rk0.val := rfl
  simp only [bgsRoundL, show (0 : Nat) ≠ 11 by decide, ↓reduceIte, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.zero_add, Nat.reduceSub, bgsRoundCap, cap0, BGS_E0, hds] at hsum ⊢
  change 1 + (10 + (unrank0 gd.rk0.val).getD 3 0 + 1 +
    (10 + (unrank0 gd.rk0.val).getD 2 0 + 1) +
    (9 + (unrank0 gd.rk0.val).getD 1 0 + 1) +
    (7 + (unrank0 gd.rk0.val).getD 0 0 + 1)) = 53
  change (unrank0 gd.rk0.val).getD 0 0 + (unrank0 gd.rk0.val).getD 1 0 +
    (unrank0 gd.rk0.val).getD 2 0 + (unrank0 gd.rk0.val).getD 3 0 = 12 at hsum
  omega

def bgsRoundBlocks (ri : Nat) : Nat :=
  if ri = 0 then 53 else if ri = 11 then 49 else 42


end ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers
