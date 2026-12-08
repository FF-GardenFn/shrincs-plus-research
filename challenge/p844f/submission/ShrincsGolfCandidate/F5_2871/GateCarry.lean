import ShrincsGolfCandidate.F5_2871.BgsCode

/-!
# F5_2871 Gate Carry: the 16 Forced-Zero `H_MSG` Gate Bits

The gate of `hmsgAcceptWords` accepts `w0` only when `w0 >>> 37 < 1209 < 2^11`, so answer bits
`48..63` (`w0 >>> 48`) of every accepted answer are zero, and `decodeHMsg` never reads them
(`pos = w0 % 2^37`). This module relabels exactly those 16 bits.

- `gcXor t x` flips answer bits `48..63` by `t % 2^16`; it is an involution (`gcXor_gcXor`) and leaves
  every other bit unchanged.
- `decodeHMsg_gcXor`: the decoded tuple is unchanged.
- `hmsgAccept_gcXor`: `gcXor t x` passes the gate exactly when the low gate passes (`hmsgAcceptLo x`,
  bits `37..47` of `w0` plus the `w2` / `w3` limits) and `hmsgC16 x = t % 2^16`.
- `hmsgAcceptT tgt x`: the signer's gate for a target function `tgt` of the decoded position.
- `card_hmsgAcceptT`: for every `tgt` and every predicate on the decoded tuple, the relabeled gate
  accepts exactly as many answers as the unrelabeled gate (the relabeling is an involution that keeps
  the decoded tuple).
-/

namespace ShrincsGolfCandidate.F5_2871.BgsCode

open ShrincsGolfCandidate.F5_2871.Requests

/-- Width of the gate carry (answer bits `48..63`, i.e. `w0 >>> 48`). -/
abbrev GC_BITS : Nat := 16

/-- The 16 gate-carry bits of an `H_MSG` answer: `w0 >>> 48`. -/
def hmsgC16 (x : BitVec 256) : Nat := (x.extractLsb' 48 16).toNat

/-- Mask placing `t % 2^16` at answer bits `48..63`. -/
def gcMask (t : Nat) : BitVec 256 := BitVec.ofNat 256 ((t % 2 ^ GC_BITS) * 2 ^ 48)

/-- Relabel the 16 gate-carry bits of an answer by `t`. -/
def gcXor (t : Nat) (x : BitVec 256) : BitVec 256 := x ^^^ gcMask t

/-- Verifier's gate: the gate on the answer with its carry bits cleared, i.e.
`((w0 >>> 37) &&& 2047) < 1209 && w2 < LIM2 && w3 < LIM3`. -/
def hmsgAcceptLo (x : BitVec 256) : Bool := hmsgAccept (gcXor (hmsgC16 x) x)

/-- Signer's gate for a target function `tgt`: the gate on the answer relabeled by the target of its
decoded position. -/
def hmsgAcceptT (tgt : Nat → Nat) (x : BitVec 256) : Bool :=
  hmsgAccept (gcXor (tgt (decodeHMsg x).pos.val) x)

theorem hmsgC16_lt (x : BitVec 256) : hmsgC16 x < 2 ^ GC_BITS := (x.extractLsb' 48 16).isLt

theorem getLsbD_gcMask (t i : Nat) :
    (gcMask t).getLsbD i =
      (decide (48 ≤ i) && decide (i < 64) && (t % 2 ^ GC_BITS).testBit (i - 48)) := by
  unfold gcMask
  rw [BitVec.getLsbD_ofNat, Nat.testBit_mul_two_pow]
  by_cases h1 : 48 ≤ i
  · by_cases h2 : i < 64
    · simp [h1, h2, show i < 256 by omega]
    · have hlt : t % 2 ^ GC_BITS < 2 ^ (i - 48) :=
        lt_of_lt_of_le (Nat.mod_lt _ (by decide))
          (Nat.pow_le_pow_right (by decide) (by unfold GC_BITS; omega))
      simp [h1, h2, Nat.testBit_lt_two_pow hlt]
  · simp [h1]

theorem gcXor_gcXor (t : Nat) (x : BitVec 256) : gcXor t (gcXor t x) = x := by
  unfold gcXor
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem getLsbD_gcXor (t : Nat) (x : BitVec 256) (i : Nat) :
    (gcXor t x).getLsbD i =
      (x.getLsbD i ^^ (decide (48 ≤ i) && decide (i < 64) && (t % 2 ^ GC_BITS).testBit (i - 48))) := by
  unfold gcXor
  rw [BitVec.getLsbD_xor, getLsbD_gcMask]

theorem getLsbD_gcXor_of_lt (t : Nat) (x : BitVec 256) {i : Nat} (hi : i < 48) :
    (gcXor t x).getLsbD i = x.getLsbD i := by
  rw [getLsbD_gcXor]
  simp [show ¬ 48 ≤ i by omega]

theorem getLsbD_gcXor_of_ge (t : Nat) (x : BitVec 256) {i : Nat} (hi : 64 ≤ i) :
    (gcXor t x).getLsbD i = x.getLsbD i := by
  rw [getLsbD_gcXor]
  simp [show ¬ i < 64 by omega]

theorem extractLsb_gcXor_hi (t : Nat) (x : BitVec 256) (s n : Nat) (hs : 64 ≤ s) :
    (gcXor t x).extractLsb' s n = x.extractLsb' s n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact getLsbD_gcXor_of_ge t x (by omega)

theorem extractLsb_gcXor_lo (t : Nat) (x : BitVec 256) (s n : Nat) (hsn : s + n ≤ 48) :
    (gcXor t x).extractLsb' s n = x.extractLsb' s n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact getLsbD_gcXor_of_lt t x (by omega)

theorem extractLsb_gcXor_c16 (t : Nat) (x : BitVec 256) :
    (gcXor t x).extractLsb' 48 16 = x.extractLsb' 48 16 ^^^ BitVec.ofNat 16 (t % 2 ^ GC_BITS) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_xor,
    getLsbD_gcXor, BitVec.getLsbD_ofNat]
  simp [show 48 ≤ 48 + i by omega, show 48 + i < 64 by omega, hi]

theorem hmsgC16_gcXor (t : Nat) (x : BitVec 256) :
    hmsgC16 (gcXor t x) = hmsgC16 x ^^^ (t % 2 ^ GC_BITS) := by
  unfold hmsgC16
  rw [extractLsb_gcXor_c16, BitVec.toNat_xor, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show t % 2 ^ GC_BITS < 2 ^ 16 from Nat.mod_lt _ (by decide))]

theorem hmsgC16_gcXor_self (x : BitVec 256) : hmsgC16 (gcXor (hmsgC16 x) x) = 0 := by
  rw [hmsgC16_gcXor, Nat.mod_eq_of_lt (hmsgC16_lt x), Nat.xor_self]

theorem w0_mod_gcXor (t : Nat) (x : BitVec 256) :
    ((gcXor t x).extractLsb' 0 64).toNat % BGS_POS = (x.extractLsb' 0 64).toNat % BGS_POS := by
  have h := congrArg BitVec.toNat (extractLsb_gcXor_lo t x 0 37 (by decide))
  simp only [BitVec.extractLsb'_toNat] at h ⊢
  unfold BGS_POS
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 37 ∣ 2 ^ 64),
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 37 ∣ 2 ^ 64)]
  exact h

/-- The relabeling keeps the decoded tuple. -/
theorem decodeHMsg_gcXor (t : Nat) (x : BitVec 256) : decodeHMsg (gcXor t x) = decodeHMsg x := by
  unfold decodeHMsg decodeHMsgWords
  rw [extractLsb_gcXor_hi t x 64 64 (le_refl _), extractLsb_gcXor_hi t x 128 64 (by decide),
    extractLsb_gcXor_hi t x 192 64 (by decide)]
  have hw := w0_mod_gcXor t x
  dsimp only
  congr 1
  exact Fin.ext hw

/-- The gate on one word: `w >>> 37 < 1209` iff bits `48..63` are zero and bits `37..47` are `< 1209`. -/
theorem gate_word_iff (w : BitVec 64) :
    (w >>> BGS_GATE_SHIFT).toNat < BGS_GATE_LIM ↔
      (w.extractLsb' 48 16).toNat = 0 ∧ (w.extractLsb' 37 11).toNat < BGS_GATE_LIM := by
  simp only [BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  unfold BGS_GATE_SHIFT BGS_GATE_LIM
  have h48 : w.toNat / 2 ^ 48 = w.toNat / 2 ^ 37 / 2 ^ 11 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  have h16 : w.toNat / 2 ^ 48 < 2 ^ 16 := by
    apply Nat.div_lt_of_lt_mul
    calc w.toNat < 2 ^ 64 := hw
      _ = 2 ^ 48 * 2 ^ 16 := by norm_num
  rw [Nat.mod_eq_of_lt h16, h48]
  have hdm := Nat.div_add_mod (w.toNat / 2 ^ 37) (2 ^ 11)
  constructor
  · intro h
    have h1 : w.toNat / 2 ^ 37 / 2 ^ 11 = 0 := Nat.div_eq_of_lt (by omega)
    refine ⟨h1, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    exact h
  · rintro ⟨h1, h2⟩
    rw [h1] at hdm
    omega

theorem extract_extract_w0 (x : BitVec 256) (s n : Nat) (hsn : s + n ≤ 64) :
    (x.extractLsb' 0 64).extractLsb' s n = x.extractLsb' s n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
    show s + i < 64 by omega]

/-- Field form of the gate: carry bits zero, low gate, and the `w2` / `w3` limits. -/
theorem hmsgAccept_iff (x : BitVec 256) :
    hmsgAccept x = (decide (hmsgC16 x = 0) &&
      decide ((x.extractLsb' 37 11).toNat < BGS_GATE_LIM) &&
      decide ((x.extractLsb' 128 64).toNat < BGS_LIM2) &&
      decide ((x.extractLsb' 192 64).toNat < BGS_LIM3)) := by
  have hg := gate_word_iff (x.extractLsb' 0 64)
  rw [extract_extract_w0 x 48 16 (by decide), extract_extract_w0 x 37 11 (by decide)] at hg
  unfold hmsgAccept hmsgAcceptWords hmsgC16
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [hg]

/-- The low gate in field form. -/
theorem hmsgAcceptLo_iff (x : BitVec 256) :
    hmsgAcceptLo x = (decide ((x.extractLsb' 37 11).toNat < BGS_GATE_LIM) &&
      decide ((x.extractLsb' 128 64).toNat < BGS_LIM2) &&
      decide ((x.extractLsb' 192 64).toNat < BGS_LIM3)) := by
  unfold hmsgAcceptLo
  rw [hmsgAccept_iff, hmsgC16_gcXor_self, extractLsb_gcXor_lo _ x 37 11 (by decide),
    extractLsb_gcXor_hi _ x 128 64 (by decide), extractLsb_gcXor_hi _ x 192 64 (by decide)]
  simp

theorem nat_xor_eq_zero_iff (a b : Nat) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a ^^^ (b ^^^ b) := by rw [Nat.xor_self, Nat.xor_zero]
      _ = (a ^^^ b) ^^^ b := by rw [Nat.xor_assoc]
      _ = b := by rw [h, Nat.zero_xor]
  · intro h
    rw [h, Nat.xor_self]

/-- The relabeled gate: `gcXor t x` passes exactly when `x` carries `t % 2^16` and passes the low
gate. -/
theorem hmsgAccept_gcXor (t : Nat) (x : BitVec 256) :
    hmsgAccept (gcXor t x) = (decide (hmsgC16 x = t % 2 ^ GC_BITS) && hmsgAcceptLo x) := by
  rw [hmsgAccept_iff, hmsgAcceptLo_iff, hmsgC16_gcXor, extractLsb_gcXor_lo t x 37 11 (by decide),
    extractLsb_gcXor_hi t x 128 64 (by decide), extractLsb_gcXor_hi t x 192 64 (by decide)]
  have hxz : (hmsgC16 x ^^^ t % 2 ^ GC_BITS = 0) ↔ hmsgC16 x = t % 2 ^ GC_BITS :=
    nat_xor_eq_zero_iff _ _
  by_cases h : hmsgC16 x = t % 2 ^ GC_BITS
  · simp [h]
  · have h' : ¬ (hmsgC16 x ^^^ t % 2 ^ GC_BITS = 0) := fun e => h (hxz.mp e)
    simp [h, h']

theorem hmsgAccept_gcXor_iff (t : Nat) (x : BitVec 256) :
    hmsgAccept (gcXor t x) = true ↔ hmsgAcceptLo x = true ∧ hmsgC16 x = t % 2 ^ GC_BITS := by
  rw [hmsgAccept_gcXor]
  simp [and_comm]

/-- An answer that passes the unrelabeled gate passes the low gate and carries zero. -/
theorem hmsgAccept_iff_lo (x : BitVec 256) :
    hmsgAccept x = true ↔ hmsgAcceptLo x = true ∧ hmsgC16 x = 0 := by
  have h := hmsgAccept_gcXor_iff 0 x
  have h0 : gcXor 0 x = x := by
    unfold gcXor gcMask
    simp
  rw [h0] at h
  simpa using h

theorem hmsgAcceptT_iff (tgt : Nat → Nat) (x : BitVec 256) :
    hmsgAcceptT tgt x = true ↔
      hmsgAcceptLo x = true ∧ hmsgC16 x = tgt (decodeHMsg x).pos.val % 2 ^ GC_BITS := by
  unfold hmsgAcceptT
  exact hmsgAccept_gcXor_iff _ x

/-- The signer's relabeling `x ↦ gcXor (tgt pos(x)) x` is an involution. -/
theorem gcRelabel_invol (tgt : Nat → Nat) :
    Function.Involutive (fun x : BitVec 256 => gcXor (tgt (decodeHMsg x).pos.val) x) := by
  intro x
  simp only [decodeHMsg_gcXor, gcXor_gcXor]

/-- For every target function and every predicate on the decoded tuple, the relabeled gate accepts as
many answers as the unrelabeled gate. -/
theorem card_hmsgAcceptT (tgt : Nat → Nat) (P : HMsgDecoded → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun x : BitVec 256 => hmsgAcceptT tgt x = true ∧ P (decodeHMsg x))).card =
      (Finset.univ.filter (fun x : BitVec 256 => hmsgAccept x = true ∧ P (decodeHMsg x))).card := by
  refine Finset.card_bij (fun x _ => gcXor (tgt (decodeHMsg x).pos.val) x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [decodeHMsg_gcXor]
    exact hx
  · intro a _ b _ hab
    have := congrArg (fun x : BitVec 256 => gcXor (tgt (decodeHMsg x).pos.val) x) hab
    simpa only [decodeHMsg_gcXor, gcXor_gcXor] using this
  · intro y hy
    refine ⟨gcXor (tgt (decodeHMsg y).pos.val) y, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      unfold hmsgAcceptT
      rw [decodeHMsg_gcXor, gcXor_gcXor]
      exact hy
    · simp only [decodeHMsg_gcXor, gcXor_gcXor]

/-- The relabeled gate accepts as many answers as the unrelabeled gate. -/
theorem card_hmsgAcceptT_eq (tgt : Nat → Nat) :
    (Finset.univ.filter (fun x : BitVec 256 => hmsgAcceptT tgt x = true)).card =
      (Finset.univ.filter (fun x : BitVec 256 => hmsgAccept x = true)).card := by
  have h := card_hmsgAcceptT tgt (fun _ => True)
  simpa only [and_true] using h

/-- Every relabeled decoded fibre has the constant size `HMSG_FIBER_SIZE`. -/
theorem card_hmsgAcceptT_fiber (tgt : Nat → Nat) (d : HMsgDecoded) :
    (Finset.univ.filter (fun x : BitVec 256 => hmsgAcceptT tgt x = true ∧ decodeHMsg x = d)).card =
      HMSG_FIBER_SIZE :=
  (card_hmsgAcceptT tgt (fun e => e = d)).trans (card_hmsgAccept_fiber d)

/-! ### Word forms used by the RV64IM refinement -/

/-- Word 0 of a relabeled answer: `w0 ^^^ ((t % 2^16) <<< 48)`. -/
theorem w0_gcXor (t : Nat) (x : BitVec 256) :
    (gcXor t x).extractLsb' 0 64 =
      x.extractLsb' 0 64 ^^^ BitVec.ofNat 64 ((t % 2 ^ GC_BITS) * 2 ^ 48) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
    BitVec.getLsbD_xor, getLsbD_gcXor, BitVec.getLsbD_ofNat, Nat.testBit_mul_two_pow]
  by_cases h1 : 48 ≤ i
  · simp [h1]
  · simp [h1]

/-- Word 0 after clearing the carry bits: `w0 &&& (2^48 - 1)`. -/
theorem w0_gcXor_self (x : BitVec 256) :
    (gcXor (hmsgC16 x) x).extractLsb' 0 64 = x.extractLsb' 0 64 &&& BitVec.ofNat 64 (2 ^ 48 - 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
    getLsbD_gcXor, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h1 : 48 ≤ i
  · have hc : (hmsgC16 x % 2 ^ GC_BITS).testBit (i - 48) = x.getLsbD i := by
      rw [Nat.mod_eq_of_lt (hmsgC16_lt x)]
      unfold hmsgC16
      rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
      simp [show i - 48 < 16 by omega, show 48 + (i - 48) = i by omega]
    simp [h1, hc, show ¬ i < 48 by omega]
  · simp [h1, show i < 48 by omega]

/-- `w0 >>> 48` is the carried value. -/
theorem hmsgC16_eq_w0 (x : BitVec 256) : hmsgC16 x = ((x.extractLsb' 0 64) >>> 48).toNat := by
  unfold hmsgC16
  rw [← extract_extract_w0 x 48 16 (by decide)]
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]
  have hw := (x.extractLsb' 0 64).isLt
  have h16 : (x.extractLsb' 0 64).toNat >>> 48 < 2 ^ 16 := by
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    calc (x.extractLsb' 0 64).toNat < 2 ^ 64 := hw
      _ = 2 ^ 48 * 2 ^ 16 := by norm_num
  exact Nat.mod_eq_of_lt h16

end ShrincsGolfCandidate.F5_2871.BgsCode
