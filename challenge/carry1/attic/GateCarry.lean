import ShrincsGolfCandidate.Bgs4.Codebook

/-!
# Carry1, package A: the message-digest gate carry

This file follows the gate-carry algebra of the public contest entries it derives from (the gate carry of
submission c681a42f as ported onto the 2,881-byte frame in the organizer's repository, pull request 425,
`Bgs4/GateCarry.lean` and `Bgs4/GateDecPos.lean`; the repository is under the Apache License 2.0),
adapted to the namespace `ShrincsGolfCandidate.Carry1` and to the unchanged leader's decoder
(`ShrincsGolfCandidate.Bgs4.Codebook`).

The leader accepts an `H_msg` answer only when `gate40 a < T_GATE`, and `T_GATE = 15,460,000 < 2^24`, so
the top `16` bits of the gate, `gateC16 a = gate40 a / 2^24` (answer bits `24..27` and `115..128`), are
forced to zero. Here those bits carry a digit instead.

* `gateXor t` xors the 16-bit value `t` into exactly those answer bits. It is an involution and leaves every
  other decoded field unchanged: the position, the owner index, the leaves, the unused bits, both rank words
  and the low `24` gate bits.
* Signer side: `decodeHMsgTarget t a = decodeHMsg (gateXor t a)` accepts only the digit `t`.
* Verifier side: `decodeHMsgLo a = decodeHMsg (gateXor (gateC16 a) a)` reads the digit `gateC16 a` and tests
  only `gate40 a mod 2^24 < T_GATE`.
* For `t < 2^16`: `decodeHMsgTarget t a = some gd ↔ gateC16 a = t ∧ decodeHMsgLo a = some gd`
  (`decodeHMsgTarget_eq_some_iff`).
* The position-dependent relabeling `gateRelabel tgt a = gateXor (tgt (extractPos a)) a` is an involution of
  `BitVec 256`; it carries signer acceptance at the targets `tgt` onto the leader's plain acceptance, so every
  count of accepted answers is unchanged (`card_decT`, `card_decPosT`).
-/

namespace ShrincsGolfCandidate.Carry1

open ShrincsGolf ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Codebook

/-! ## The carry bits and the relabeling -/

/-- The `16` carried bits of an `H_msg` answer: the gate's top bits, `gate40 a / 2^24`. -/
def gateC16 (a : BitVec 256) : Nat := gate40 a / 2 ^ 24

/-- Bit `i` of the mask for the digit `t`: `t`'s bits `0..3` at answer bits `24..27`, bits `3..16` at
    `115..128`. -/
def gateMaskBit (t i : Nat) : Bool :=
  if 24 ≤ i ∧ i < 27 then t.testBit (i - 24)
  else if 115 ≤ i ∧ i < 128 then t.testBit (i - 112)
  else false

@[irreducible] def gateMask (t : Nat) : BitVec 256 := bitVecOfFn 256 (gateMaskBit t)

/-- Xor the digit `t` into the carried bits. -/
def gateXor (t : Nat) (a : BitVec 256) : BitVec 256 := a ^^^ gateMask t

theorem gateXor_gateXor (t : Nat) (a : BitVec 256) : gateXor t (gateXor t a) = a := by
  unfold gateXor
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem gateXor_involutive (t : Nat) : Function.Involutive (gateXor t) :=
  gateXor_gateXor t

theorem getLsbD_gateXor (t : Nat) (a : BitVec 256) (i : Nat) (hi : i < 256) :
    (gateXor t a).getLsbD i = (a.getLsbD i ^^ gateMaskBit t i) := by
  unfold gateXor gateMask
  rw [BitVec.getLsbD_xor, getLsbD_bitVecOfFn 256 _ i hi]

theorem gateMaskBit_zero (i : Nat) : gateMaskBit 0 i = false := by
  unfold gateMaskBit
  simp only [Nat.zero_testBit, ite_self]

/-- The digit `0` is the leader's own gate: `gateXor 0` is the identity. -/
theorem gateXor_zero (a : BitVec 256) : gateXor 0 a = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_gateXor 0 a i hi, gateMaskBit_zero, Bool.xor_false]

/-- `gateXor` leaves every bit field outside the carried bits unchanged. -/
theorem extractLsb'_gateXor (t s n : Nat) (a : BitVec 256) (hsn : s + n ≤ 256)
    (hdis : ∀ i, s ≤ i → i < s + n → gateMaskBit t i = false) :
    (gateXor t a).extractLsb' s n = a.extractLsb' s n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and,
    Bool.true_and, getLsbD_gateXor t a (s + i) (by omega), hdis (s + i) (by omega) (by omega),
    Bool.xor_false]

theorem gateMaskBit_off (t i : Nat) (h : i < 24 ∨ (27 ≤ i ∧ i < 115) ∨ 128 ≤ i) :
    gateMaskBit t i = false := by
  unfold gateMaskBit
  rw [if_neg (by omega), if_neg (by omega)]

theorem hMsgW2_gateXor (t : Nat) (a : BitVec 256) : hMsgW2 (gateXor t a) = hMsgW2 a :=
  extractLsb'_gateXor t 128 64 a (by omega) (fun i h1 _ => gateMaskBit_off t i (by omega))

theorem hMsgW3_gateXor (t : Nat) (a : BitVec 256) : hMsgW3 (gateXor t a) = hMsgW3 a :=
  extractLsb'_gateXor t 192 64 a (by omega) (fun i h1 _ => gateMaskBit_off t i (by omega))

theorem extractPos_gateXor (t : Nat) (a : BitVec 256) : extractPos (gateXor t a) = extractPos a :=
  extractLsb'_gateXor t 27 37 a (by omega) (fun i h1 h2 => gateMaskBit_off t i (by omega))

theorem extractUIdx_gateXor (t : Nat) (a : BitVec 256) :
    extractUIdx (gateXor t a) = extractUIdx a := by
  apply Fin.ext
  show (BitVec.extractLsb' 64 4 (gateXor t a)).toNat = (BitVec.extractLsb' 64 4 a).toNat
  rw [extractLsb'_gateXor t 64 4 a (by omega) (fun i h1 h2 => gateMaskBit_off t i (by omega))]

theorem extractLeaf_gateXor (t : Nat) (a : BitVec 256) :
    extractLeaf (gateXor t a) = extractLeaf a := by
  funext s
  have hs := s.isLt
  unfold BGS_R at hs
  apply Fin.ext
  show (BitVec.extractLsb' (68 + 5 * s.val) 5 (gateXor t a)).toNat =
    (BitVec.extractLsb' (68 + 5 * s.val) 5 a).toNat
  rw [extractLsb'_gateXor t (68 + 5 * s.val) 5 a (by omega)
    (fun i h1 h2 => gateMaskBit_off t i (by omega))]

theorem extractUnused2_gateXor (t : Nat) (a : BitVec 256) :
    extractUnused2 (gateXor t a) = extractUnused2 a := by
  apply Fin.ext
  show (BitVec.extractLsb' 113 2 (gateXor t a)).toNat = (BitVec.extractLsb' 113 2 a).toNat
  rw [extractLsb'_gateXor t 113 2 a (by omega) (fun i h1 h2 => gateMaskBit_off t i (by omega))]

theorem extractRank_gateXor (t : Nat) (a : BitVec 256) :
    extractRank (gateXor t a) = extractRank a := by
  funext s
  apply Fin.ext
  unfold extractRank
  split_ifs
  · simp only [hMsgW2_gateXor]
  · simp only [hMsgW3_gateXor]

/-- Bit `j` of `gateC16 x`: answer bit `24 + j` (`j < 3`) or `112 + j` (`3 ≤ j < 16`). -/
theorem testBit_gateC16 (x : BitVec 256) (j : Nat) :
    (gateC16 x).testBit j = (decide (j < 16) && x.getLsbD (if j < 3 then 24 + j else 112 + j)) := by
  unfold gateC16 gate40 extractGateHi
  rw [Nat.testBit_div_two_pow, Nat.add_comm (x.extractLsb' 0 27).toNat,
    Nat.testBit_two_pow_mul_add _ (BitVec.isLt _)]
  by_cases hj3 : j < 3
  · rw [if_pos (show j + 24 < 27 by omega), if_pos hj3, BitVec.testBit_toNat,
      BitVec.getLsbD_extractLsb', decide_eq_true (show j + 24 < 27 by omega),
      decide_eq_true (show j < 16 by omega), Bool.true_and, Bool.true_and, Nat.zero_add,
      Nat.add_comm j 24]
  · rw [if_neg (show ¬ j + 24 < 27 by omega), if_neg hj3, BitVec.testBit_toNat,
      BitVec.getLsbD_extractLsb']
    by_cases hj : j < 16
    · rw [decide_eq_true (show j + 24 - 27 < 13 by omega), decide_eq_true hj, Bool.true_and,
        Bool.true_and, show 115 + (j + 24 - 27) = 112 + j by omega]
    · rw [decide_eq_false (show ¬ j + 24 - 27 < 13 by omega), decide_eq_false hj, Bool.false_and,
        Bool.false_and]

theorem gate40_lt (x : BitVec 256) : gate40 x < 2 ^ 40 := by
  unfold gate40 extractGateHi
  have h1 := (x.extractLsb' 0 27).isLt
  have h2 := (x.extractLsb' 115 13).isLt
  omega

theorem gateC16_lt (x : BitVec 256) : gateC16 x < 2 ^ 16 := by
  unfold gateC16
  have h := gate40_lt x
  omega

/-- `gateXor t` xors `t mod 2^16` into the carried bits. -/
theorem gateC16_gateXor (t : Nat) (a : BitVec 256) :
    gateC16 (gateXor t a) = gateC16 a ^^^ (t % 2 ^ 16) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_gateC16, Nat.testBit_xor, testBit_gateC16, Nat.testBit_mod_two_pow]
  by_cases hj : j < 16
  · simp only [decide_eq_true hj, Bool.true_and]
    have hidx : (if j < 3 then 24 + j else 112 + j) < 256 := by split_ifs <;> omega
    rw [getLsbD_gateXor t a _ hidx]
    congr 1
    unfold gateMaskBit
    by_cases hj3 : j < 3
    · rw [if_pos hj3, if_pos (show 24 ≤ 24 + j ∧ 24 + j < 27 by omega),
        show 24 + j - 24 = j by omega]
    · rw [if_neg hj3, if_neg (show ¬ (24 ≤ 112 + j ∧ 112 + j < 27) by omega),
        if_pos (show 115 ≤ 112 + j ∧ 112 + j < 128 by omega), show 112 + j - 112 = j by omega]
  · simp only [decide_eq_false hj, Bool.false_and, Bool.xor_false]

theorem gate40_mod_eq (x : BitVec 256) : gate40 x % 2 ^ 24 = (x.extractLsb' 0 24).toNat := by
  unfold gate40
  rw [show (2 : Nat) ^ 27 = 2 ^ 24 * 8 by norm_num, Nat.mul_assoc, Nat.add_mul_mod_self_left,
    BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))

/-- The low `24` gate bits are untouched by `gateXor`. -/
theorem gate40_mod_gateXor (t : Nat) (a : BitVec 256) :
    gate40 (gateXor t a) % 2 ^ 24 = gate40 a % 2 ^ 24 := by
  rw [gate40_mod_eq, gate40_mod_eq,
    extractLsb'_gateXor t 0 24 a (by omega) (fun i _ h2 => gateMaskBit_off t i (by omega))]

/-- The leader's gate test is "carried bits zero and low `24` bits below `T_GATE`". -/
theorem gate40_lt_iff (x : BitVec 256) :
    gate40 x < T_GATE ↔ gateC16 x = 0 ∧ gate40 x % 2 ^ 24 < T_GATE := by
  have hd := Nat.div_add_mod (gate40 x) (2 ^ 24)
  unfold gateC16
  unfold T_GATE
  constructor
  · intro h
    exact ⟨Nat.div_eq_of_lt (by omega), by omega⟩
  · rintro ⟨h0, h1⟩
    rw [h0] at hd
    omega

/-- `decodeHMsg` reads only the gate test, both rank words, the position, the owner index and the leaves. -/
theorem decodeHMsg_congr {x y : BitVec 256} (hg : gate40 x < T_GATE ↔ gate40 y < T_GATE)
    (h2 : hMsgW2 x = hMsgW2 y) (h3 : hMsgW3 x = hMsgW3 y) (hp : extractPos x = extractPos y)
    (hu : extractUIdx x = extractUIdx y) (hl : extractLeaf x = extractLeaf y)
    (hr : extractRank x = extractRank y) : decodeHMsg x = decodeHMsg y := by
  unfold decodeHMsg
  by_cases hc : gate40 y < T_GATE ∧ (hMsgW2 y).toNat < BGS_LIM5 ∧ (hMsgW3 y).toNat < BGS_LIM4 ∧
      (extractPos y).toNat < POS_LIMIT
  · have hc' : gate40 x < T_GATE ∧ (hMsgW2 x).toNat < BGS_LIM5 ∧ (hMsgW3 x).toNat < BGS_LIM4 ∧
        (extractPos x).toNat < POS_LIMIT := by
      rw [hg, h2, h3, hp]
      exact hc
    rw [dif_pos hc', dif_pos hc]
    congr 1
    exact GoodDigest.ext' hp hu hl hr
  · have hc' : ¬ (gate40 x < T_GATE ∧ (hMsgW2 x).toNat < BGS_LIM5 ∧ (hMsgW3 x).toNat < BGS_LIM4 ∧
        (extractPos x).toNat < POS_LIMIT) := by
      rw [hg, h2, h3, hp]
      exact hc
    rw [dif_neg hc', dif_neg hc]

theorem nat_eq_of_xor_eq_zero {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h' := congrArg (fun n => n.testBit i) h
  simp only [Nat.testBit_xor, Nat.zero_testBit] at h'
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

/-! ## Signer and verifier decoders -/

/-- Signer side: accept the answer only when its carried bits equal the digit `t`. -/
def decodeHMsgTarget (t : Nat) (a : BitVec 256) : Option GoodDigest := decodeHMsg (gateXor t a)

/-- Verifier side: the carried bits are read (the digit is `gateC16 a`), not tested. -/
def decodeHMsgLo (a : BitVec 256) : Option GoodDigest := decodeHMsg (gateXor (gateC16 a) a)

theorem decodeHMsgLo_eq_target (a : BitVec 256) : decodeHMsgLo a = decodeHMsgTarget (gateC16 a) a :=
  rfl

/-- The leader's decoder is the digit-`0` signer decoder. -/
theorem decodeHMsgTarget_zero (a : BitVec 256) : decodeHMsgTarget 0 a = decodeHMsg a := by
  unfold decodeHMsgTarget
  rw [gateXor_zero]

/-- Signer acceptance in terms of the verifier decode. -/
theorem decodeHMsgTarget_eq (t : Nat) (a : BitVec 256) :
    decodeHMsgTarget t a = if gateC16 a = t % 2 ^ 16 then decodeHMsgLo a else none := by
  unfold decodeHMsgTarget decodeHMsgLo
  have hlt := gateC16_lt a
  by_cases ht : gateC16 a = t % 2 ^ 16
  · rw [if_pos ht]
    refine decodeHMsg_congr ?_ (by simp only [hMsgW2_gateXor]) (by simp only [hMsgW3_gateXor])
      (by simp only [extractPos_gateXor]) (by simp only [extractUIdx_gateXor])
      (by simp only [extractLeaf_gateXor]) (by simp only [extractRank_gateXor])
    rw [gate40_lt_iff, gate40_lt_iff, gateC16_gateXor, gateC16_gateXor, gate40_mod_gateXor,
      gate40_mod_gateXor, ← ht, Nat.mod_eq_of_lt hlt, Nat.xor_self]
  · rw [if_neg ht]
    unfold decodeHMsg
    rw [dif_neg]
    rintro ⟨hg, -⟩
    rw [gate40_lt_iff, gateC16_gateXor] at hg
    exact ht (nat_eq_of_xor_eq_zero hg.1)

/-- Package A, item 2: for a digit `t < 2^16`, the signer accepts at `t` exactly when the carried bits are `t`
    and the verifier decodes the same digest. -/
theorem decodeHMsgTarget_eq_some_iff {t : Nat} (ht : t < 2 ^ 16) (a : BitVec 256) (gd : GoodDigest) :
    decodeHMsgTarget t a = some gd ↔ gateC16 a = t ∧ decodeHMsgLo a = some gd := by
  rw [decodeHMsgTarget_eq, Nat.mod_eq_of_lt ht]
  by_cases hc : gateC16 a = t
  · rw [if_pos hc]
    exact ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩
  · rw [if_neg hc]
    exact ⟨fun h => (by cases h), fun h => absurd h.1 hc⟩

/-- Honest acceptance at a digit `t < 2^16` hands the verifier the same digest and the digit `t`. -/
theorem decodeHMsgLo_of_target {t : Nat} {a : BitVec 256} {gd : GoodDigest} (ht : t < 2 ^ 16)
    (h : decodeHMsgTarget t a = some gd) : decodeHMsgLo a = some gd ∧ gateC16 a = t :=
  let h' := (decodeHMsgTarget_eq_some_iff ht a gd).mp h
  ⟨h'.2, h'.1⟩

theorem gateC16_self (x : BitVec 256) : gateC16 (gateXor (gateC16 x) x) = 0 := by
  rw [gateC16_gateXor, Nat.mod_eq_of_lt (gateC16_lt x), Nat.xor_self]

theorem gate40_lo_lt_iff (x : BitVec 256) :
    gate40 (gateXor (gateC16 x) x) < T_GATE ↔ gate40 x % 2 ^ 24 < T_GATE := by
  rw [gate40_lt_iff, gateC16_self, gate40_mod_gateXor]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- The verifier decode is invariant under every relabeling of the carried bits. -/
theorem decodeHMsgLo_gateXor (t : Nat) (a : BitVec 256) :
    decodeHMsgLo (gateXor t a) = decodeHMsgLo a := by
  unfold decodeHMsgLo
  refine decodeHMsg_congr ?_ (by simp only [hMsgW2_gateXor]) (by simp only [hMsgW3_gateXor])
    (by simp only [extractPos_gateXor]) (by simp only [extractUIdx_gateXor])
    (by simp only [extractLeaf_gateXor]) (by simp only [extractRank_gateXor])
  rw [gate40_lo_lt_iff, gate40_lo_lt_iff, gate40_mod_gateXor]

/-- A digest decoded by the leader sits at the answer's position field. -/
theorem decodeHMsg_pos {a : BitVec 256} {gd : GoodDigest} (h : decodeHMsg a = some gd) :
    gd.pos = extractPos a := by
  unfold decodeHMsg at h
  split at h
  · cases h
    rfl
  · cases h

/-- Package A, item 2: the decoded position of `gateXor t a` is that of `a`. -/
theorem decodeHMsgTarget_pos {t : Nat} {a : BitVec 256} {gd : GoodDigest}
    (h : decodeHMsgTarget t a = some gd) : gd.pos = extractPos a := by
  have h' : decodeHMsg (gateXor t a) = some gd := h
  rw [decodeHMsg_pos h', extractPos_gateXor]

theorem decodeHMsgLo_pos {a : BitVec 256} {gd : GoodDigest} (h : decodeHMsgLo a = some gd) :
    gd.pos = extractPos a :=
  decodeHMsgTarget_pos (t := gateC16 a) h

/-! ## The position-dependent relabeling -/

/-- Relabel the carried bits by a digit that may depend on the answer's position field. -/
def gateRelabel (tgt : BitVec 37 → Nat) (a : BitVec 256) : BitVec 256 :=
  gateXor (tgt (extractPos a)) a

theorem extractPos_gateRelabel (tgt : BitVec 37 → Nat) (a : BitVec 256) :
    extractPos (gateRelabel tgt a) = extractPos a :=
  extractPos_gateXor _ a

theorem gateRelabel_gateRelabel (tgt : BitVec 37 → Nat) (a : BitVec 256) :
    gateRelabel tgt (gateRelabel tgt a) = a := by
  show gateXor (tgt (extractPos (gateRelabel tgt a))) (gateRelabel tgt a) = a
  rw [extractPos_gateRelabel]
  exact gateXor_gateXor _ a

theorem gateRelabel_involutive (tgt : BitVec 37 → Nat) : Function.Involutive (gateRelabel tgt) :=
  gateRelabel_gateRelabel tgt

theorem gateRelabel_bijective (tgt : BitVec 37 → Nat) : Function.Bijective (gateRelabel tgt) :=
  (gateRelabel_involutive tgt).bijective

/-- The relabeling as a permutation of `BitVec 256` (its own inverse). -/
def gateRelabelPerm (tgt : BitVec 37 → Nat) : Equiv.Perm (BitVec 256) :=
  Function.Involutive.toPerm (gateRelabel tgt) (gateRelabel_involutive tgt)

/-- Package A, item 3: the plain decode of the relabeled answer is the signer decode at the position's
    target. -/
theorem decodeHMsg_gateRelabel (tgt : BitVec 37 → Nat) (a : BitVec 256) :
    decodeHMsg (gateRelabel tgt a) = decodeHMsgTarget (tgt (extractPos a)) a :=
  rfl

/-- The relabeled answer decodes, at its position's target, exactly as `a` decodes in the leader's
    coordinates. -/
theorem decodeHMsgTarget_gateRelabel (tgt : BitVec 37 → Nat) (a : BitVec 256) :
    decodeHMsgTarget (tgt (extractPos (gateRelabel tgt a))) (gateRelabel tgt a) = decodeHMsg a := by
  show decodeHMsg (gateRelabel tgt (gateRelabel tgt a)) = decodeHMsg a
  rw [gateRelabel_gateRelabel]

/-! ## Counting transfer -/

/-- The relabeling as an equivalence between any predicate equivalent to signer acceptance at the targets
    `tgt` (with digest predicate `P`) and any predicate equivalent to the leader's acceptance with `P`. -/
def decTEquiv (tgt : BitVec 37 → Nat) (P : GoodDigest → Prop) (R Q : BitVec 256 → Prop)
    (hR : ∀ u, R u ↔ ∃ gd, decodeHMsgTarget (tgt (extractPos u)) u = some gd ∧ P gd)
    (hQ : ∀ u, Q u ↔ ∃ gd, decodeHMsg u = some gd ∧ P gd) :
    {u : BitVec 256 // R u} ≃ {u : BitVec 256 // Q u} where
  toFun x := ⟨gateRelabel tgt x.1, (hQ _).mpr ((hR _).mp x.2)⟩
  invFun y := ⟨gateRelabel tgt y.1, (hR _).mpr (by
    rw [decodeHMsgTarget_gateRelabel tgt]
    exact (hQ _).mp y.2)⟩
  left_inv x := Subtype.ext (gateRelabel_gateRelabel tgt x.1)
  right_inv y := Subtype.ext (gateRelabel_gateRelabel tgt y.1)

/-- Counting form for any predicates `R`, `Q` equivalent to the two acceptance events (any `Fintype`
    instances). -/
theorem card_decT_eq (tgt : BitVec 37 → Nat) (P : GoodDigest → Prop) (R Q : BitVec 256 → Prop)
    (hR : ∀ u, R u ↔ ∃ gd, decodeHMsgTarget (tgt (extractPos u)) u = some gd ∧ P gd)
    (hQ : ∀ u, Q u ↔ ∃ gd, decodeHMsg u = some gd ∧ P gd)
    [Fintype {u : BitVec 256 // R u}] [Fintype {u : BitVec 256 // Q u}] :
    Fintype.card {u : BitVec 256 // R u} = Fintype.card {u : BitVec 256 // Q u} :=
  Fintype.card_congr (decTEquiv tgt P R Q hR hQ)

/-- `u` decodes, at the target of its position, to a digest whose position satisfies `P` (the position form
    the downstream budget files count). -/
def DecPosT (tgt : BitVec 37 → Nat) (P : Nat → Prop) (u : BitVec 256) : Prop :=
  ∃ gd, decodeHMsgTarget (tgt (extractPos u)) u = some gd ∧ P gd.pos.toNat

theorem decPosT_iff (tgt : BitVec 37 → Nat) (P : Nat → Prop) (u : BitVec 256) :
    DecPosT tgt P u ↔ ∃ gd, decodeHMsg (gateRelabel tgt u) = some gd ∧ P gd.pos.toNat :=
  Iff.rfl

theorem decPosT_gateRelabel (tgt : BitVec 37 → Nat) (P : Nat → Prop) (u : BitVec 256) :
    DecPosT tgt P (gateRelabel tgt u) ↔ ∃ gd, decodeHMsg u = some gd ∧ P gd.pos.toNat := by
  unfold DecPosT
  rw [decodeHMsgTarget_gateRelabel tgt]

theorem DecPosT.mono {tgt : BitVec 37 → Nat} {P Q : Nat → Prop} {u : BitVec 256}
    (h : DecPosT tgt P u) (hPQ : ∀ n, P n → Q n) : DecPosT tgt Q u := by
  obtain ⟨gd, hd, hp⟩ := h
  exact ⟨gd, hd, hPQ _ hp⟩

/-- Position form for any predicate `Q` equivalent to the leader's `DecPos P` (any `Fintype` instances). -/
theorem card_decPosT_eq (tgt : BitVec 37 → Nat) (P : Nat → Prop) (Q : BitVec 256 → Prop)
    (hQ : ∀ u, Q u ↔ ∃ gd, decodeHMsg u = some gd ∧ P gd.pos.toNat)
    [Fintype {u : BitVec 256 // DecPosT tgt P u}] [Fintype {u : BitVec 256 // Q u}] :
    Fintype.card {u : BitVec 256 // DecPosT tgt P u} = Fintype.card {u : BitVec 256 // Q u} :=
  Fintype.card_congr
    (decTEquiv tgt (fun gd => P gd.pos.toNat) (DecPosT tgt P) Q (fun _ => Iff.rfl) hQ)

open Classical

/-- Package A, item 4: for every digest predicate `P` and every target function, the answers the signer
    accepts at the targets are exactly as many as the answers the leader accepts. -/
theorem card_decT (tgt : BitVec 37 → Nat) (P : GoodDigest → Prop) :
    Fintype.card {u : BitVec 256 // ∃ gd, decodeHMsgTarget (tgt (extractPos u)) u = some gd ∧ P gd} =
      Fintype.card {u : BitVec 256 // ∃ gd, decodeHMsg u = some gd ∧ P gd} :=
  Fintype.card_congr (decTEquiv tgt P _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl))

/-- Package A, item 4, position form: `card {u // DecPosT tgt P u} = card {u // DecPos P u}` (the right-hand
    side is the leader's `DecPos P` unfolded). -/
theorem card_decPosT (tgt : BitVec 37 → Nat) (P : Nat → Prop) :
    Fintype.card {u : BitVec 256 // DecPosT tgt P u} =
      Fintype.card {u : BitVec 256 // ∃ gd, decodeHMsg u = some gd ∧ P gd.pos.toNat} :=
  card_decPosT_eq tgt P _ (fun _ => Iff.rfl)

#print axioms gateXor_gateXor
#print axioms decodeHMsgTarget_eq_some_iff
#print axioms decodeHMsgTarget_pos
#print axioms gateRelabel_gateRelabel
#print axioms gateRelabel_bijective
#print axioms decodeHMsg_gateRelabel
#print axioms decodeHMsgTarget_gateRelabel
#print axioms card_decT
#print axioms card_decPosT

end ShrincsGolfCandidate.Carry1
