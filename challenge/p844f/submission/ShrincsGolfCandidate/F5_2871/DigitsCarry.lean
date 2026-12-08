import ShrincsGolfCandidate.F5_2871.Digits
import ShrincsGolfCandidate.F5_2871.Requests
import ShrincsGolfCandidate.F5d.DenseGate
import ShrincsGolfCandidate.F5d.DenseFiber
import ShrincsGolfCandidate.F5d.DenseRank

/-!
# F5_2871 One-Pass WOTS+C Digest Carry on Dense Layer Labels (Radix-35 Merkle Form)

Derived from submission ecf9306b's file of the same name (Apache 2.0), with FF-GardenFn's dense layer labels
(submissions 8e750bc8 and c25fe452, Apache 2.0). Changed for the dense layer labels: the rectangle decoder (`htR`,
`htQ1`, `htLHiC`, `htLimHiC`, `carryDigit`, `carryPrefix` and their lemmas) is replaced by the ranking decoder of
`F5d.DenseFiber` and `F5d.DenseRank`; `htP` widens from `[13, 13, 13, 11]` to `[15, 15, 15, 15]`
(`= F5d.denseP`); `acceptC_inj` is restated over all `extractDigitC` coordinates; `htP_le_14` becomes
`htP_le_16`. Every other public name keeps its type and, where still true, its statement. The 256-bit fiber part
(`card_loNodeM_eq` to `card_wotsAcceptAns_le`) is unchanged.

The digest words `(lo, hi) = merkleWords ans` (`lo = w0`, `hi = (w1 & (2^58-1)) + quintOf(ans)*2^58`) are
read as one number `X = F5d.flat (lo, hi) = lo + 2^64 * hi < 35 * 2^122`. With `T = 2^P` labels and
`C = layerCount l` tuples (the arithmetic is `F5d.DenseFiber`'s, the ranking `F5d.DenseRank`'s):
- valid iff `1 ≤ X ≤ T * C` (`F5d.denseValid`; `X = 0` is invalid on purpose: the all-zero answer stays invalid);
- the carried payload (label) is `t = (X - 1) % T` (`F5d.denseLabel`), the rank `r = (X - 1) / T < C`
  (`F5d.denseRank`);
- the digits are `F5d.unrank l r`, the `r`-th tuple of `(Fin w)^L` with sum `S` in the frozen rank order.

For EVERY target `t < 2^P` the accepted `(lo, hi)` are exactly the `C` words `X = 1 + t + T * r`, `r < C`:
exact cardinality `layerCount l`, hence between `layerCount l * (64 * QUINT_PAIR_NZ)` and
`layerCount l * (64 * QUINT_PAIR_0)` accepting 256-bit oracle answers (the two bounds of the original file).
-/

namespace ShrincsGolfCandidate.F5_2871.Digits

open BigOperators Requests

set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

/-- Payload bits carried into `auth[l][0].lo`: `[15, 15, 15, 15]` (60 bits total), equal to `F5d.denseP`. -/
def htP : Fin 4 → Nat
  | ⟨0, _⟩ => 15
  | ⟨1, _⟩ => 15
  | ⟨2, _⟩ => 15
  | _ => 15

theorem htP_eq_denseP (l : Fin 4) : htP l = F5d.denseP l := by
  fin_cases l <;> decide

theorem denseT_eq_pow (l : Fin 4) : F5d.denseT l = 2 ^ htP l := by
  rw [htP_eq_denseP]; rfl

theorem htP_le_16 (l : Fin 4) : htP l ≤ 16 := by fin_cases l <;> decide

/-! ### The ranking decoder (on `F5d.flat`, `F5d.denseValid`, `F5d.denseLabel`, `F5d.denseRank`) -/

/-- The carried payload (label): `(X - 1) % T` with `X = F5d.flat (lo, hi)`. -/
def payloadC (l : Fin 4) (lo hi : BitVec 64) : Nat :=
  F5d.denseLabel l (lo, hi)

/-- Structural validity: `1 ≤ X ≤ T * C`. -/
def wotsValidC (l : Fin 4) (lo hi : BitVec 64) : Bool :=
  F5d.denseValid l (lo, hi)

/-- All `L` digits: the tuple of rank `(X - 1) / T` on valid input, `0` on invalid input. -/
def extractDigitC (l : Fin 4) (lo hi : BitVec 64) (c : Fin (htL l)) : Nat :=
  if wotsValidC l lo hi then F5d.unrank l (F5d.denseRank l (lo, hi)) c else 0

/-- Signer-side acceptance for a target payload `t`. -/
def wotsAcceptC (l : Fin 4) (lo hi : BitVec 64) (t : Nat) : Bool :=
  wotsValidC l lo hi && decide (payloadC l lo hi = t)

/-- Answer-level validity directly on a 256-bit oracle reply (`merkleWords ans`). -/
def wotsValidAns (l : Fin 4) (ans : BitVec 256) : Bool :=
  let w := merkleWords ans
  wotsValidC l w.1 w.2

/-- Answer-level acceptance directly on a 256-bit oracle reply for target `t`. -/
def wotsAcceptAns (l : Fin 4) (ans : BitVec 256) (t : Nat) : Bool :=
  let w := merkleWords ans
  wotsAcceptC l w.1 w.2 t

theorem wotsValidC_iff (l : Fin 4) (lo hi : BitVec 64) :
    wotsValidC l lo hi = true ↔
      1 ≤ F5d.flat (lo, hi) ∧ F5d.flat (lo, hi) ≤ F5d.denseT l * layerCount l :=
  F5d.denseValid_iff l (lo, hi)

theorem wotsAcceptC_iff (l : Fin 4) (lo hi : BitVec 64) (t : Nat) :
    wotsAcceptC l lo hi t = true ↔ wotsValidC l lo hi = true ∧ payloadC l lo hi = t := by
  simp only [wotsAcceptC, Bool.and_eq_true, decide_eq_true_eq]

/-- `wotsAcceptC` is `F5d.denseAccept` on the pair. -/
theorem wotsAcceptC_eq_denseAccept (l : Fin 4) (lo hi : BitVec 64) (t : Nat) :
    wotsAcceptC l lo hi t = F5d.denseAccept l (lo, hi) t := rfl

/-- The all-zero pair is invalid (`X = 0`). -/
theorem wotsValidC_zero (l : Fin 4) : wotsValidC l 0#64 0#64 = false :=
  F5d.denseValid_zero l

theorem payloadC_lt (l : Fin 4) (lo hi : BitVec 64) : payloadC l lo hi < 2 ^ htP l := by
  unfold payloadC
  rw [← denseT_eq_pow]
  exact F5d.denseLabel_lt l (lo, hi)

theorem validC_payload_lt (l : Fin 4) (lo hi : BitVec 64) (_valid : wotsValidC l lo hi = true) :
    payloadC l lo hi < 2 ^ htP l :=
  payloadC_lt l lo hi

theorem validC_rank_lt (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true) :
    F5d.denseRank l (lo, hi) < layerCount l :=
  F5d.denseRank_lt l (lo, hi) valid

theorem validC_hi_lt (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true) :
    hi.toNat < 35 * 2 ^ 58 := by
  have hX : F5d.flat (lo, hi) < 2 ^ 64 * (35 * 2 ^ 58) :=
    calc F5d.flat (lo, hi) < 35 * 2 ^ 122 := F5d.flat_lt_of_valid l (lo, hi) valid
      _ = 2 ^ 64 * (35 * 2 ^ 58) := by norm_num
  have hdiv : F5d.flat (lo, hi) / 2 ^ 64 = hi.toNat := F5d.flat_div (lo, hi)
  rw [← hdiv]
  exact Nat.div_lt_of_lt_mul hX

theorem extractDigitC_of_valid (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true)
    (c : Fin (htL l)) : extractDigitC l lo hi c = F5d.unrank l (F5d.denseRank l (lo, hi)) c :=
  if_pos valid

theorem extractDigitC_of_invalid (l : Fin 4) (lo hi : BitVec 64) (invalid : wotsValidC l lo hi = false)
    (c : Fin (htL l)) : extractDigitC l lo hi c = 0 := by
  simp [extractDigitC, invalid]

/-! ### Carried target, clear and splice (unchanged definitions; `htP ≤ 16`) -/

/-- Low `htP l` bits of a `NodeM` (the carried target extracted from `auth[l][0]`). -/
def carryTarget (l : Fin 4) (n : NodeM) : Nat :=
  n.1.toNat % 2 ^ htP l

theorem carryTarget_lt (l : Fin 4) (n : NodeM) : carryTarget l n < 2 ^ htP l :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

/-- Clear the low `htP l` bits of a `NodeM` for canonical wire encoding. -/
def carryClear (l : Fin 4) (n : NodeM) : NodeM :=
  (n.1 &&& ~~~(BitVec.ofNat 64 (2 ^ htP l - 1)), n.2.1, n.2.2)

/-- Splice a `htP l`-bit payload `t` back into a cleared `NodeM`. -/
def carrySplice (l : Fin 4) (n : NodeM) (t : Nat) : NodeM :=
  (n.1 ||| BitVec.ofNat 64 (t % 2 ^ htP l), n.2.1, n.2.2)

theorem carryTarget_carryClear (l : Fin 4) (n : NodeM) :
    carryTarget l (carryClear l n) = 0 := by
  have hP := htP_le_16 l
  have hlt : 2 ^ htP l - 1 < 2 ^ 64 := by
    have : 2 ^ htP l ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hP
    omega
  unfold carryTarget carryClear
  have hzero : ∀ i < htP l, (n.1 &&& ~~~BitVec.ofNat 64 (2 ^ htP l - 1)).getLsbD i = false := by
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
      show i < 64 by omega, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one, hi,
      Bool.not_true, Bool.and_false]
  have hdvd : 2 ^ htP l ∣ (n.1 &&& ~~~BitVec.ofNat 64 (2 ^ htP l - 1)).toNat := by
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hne
    have hpos : 0 < (n.1 &&& ~~~BitVec.ofNat 64 (2 ^ htP l - 1)).toNat % 2 ^ htP l :=
      Nat.pos_of_ne_zero hne
    have hlt2 : (n.1 &&& ~~~BitVec.ofNat 64 (2 ^ htP l - 1)).toNat % 2 ^ htP l < 2 ^ htP l :=
      Nat.mod_lt _ (Nat.pow_pos (by decide))
    -- find a set bit < htP l
    have hex : ∃ i < htP l, ((n.1 &&& ~~~BitVec.ofNat 64 (2 ^ htP l - 1)).toNat % 2 ^ htP l).testBit i = true := by
      by_contra hall; push Not at hall
      have h0 : (n.1 &&& ~~~BitVec.ofNat 64 (2 ^ htP l - 1)).toNat % 2 ^ htP l = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.zero_testBit]
        by_cases hi : i < htP l
        · exact Bool.eq_false_iff.mpr (hall i hi)
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by decide) (by omega)))
      omega
    obtain ⟨i, hi, hbit⟩ := hex
    rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and] at hbit
    have hz := hzero i hi
    rw [BitVec.getLsbD] at hz
    rw [hz] at hbit
    exact Bool.false_ne_true hbit
  exact Nat.mod_eq_zero_of_dvd hdvd

theorem carrySplice_carryClear (l : Fin 4) (n : NodeM) :
    carrySplice l (carryClear l n) (carryTarget l n) = n := by
  have hP := htP_le_16 l
  rcases n with ⟨lo, hi, q⟩
  refine Prod.ext ?_ rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  simp only [carrySplice, carryClear, carryTarget, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi64, decide_true, Bool.true_and,
    Nat.testBit_two_pow_sub_one, Nat.mod_mod]
  by_cases hiP : i < htP l
  · simp only [hiP, decide_true, Bool.not_true, Bool.and_false, Bool.false_or,
      Nat.testBit_mod_two_pow, Bool.true_and]
    rfl
  · simp only [hiP, decide_false, Bool.not_false, Bool.and_true,
      Nat.testBit_mod_two_pow, Bool.false_and, Bool.or_false]

theorem carryClear_carrySplice (l : Fin 4) (n : NodeM) (t : Nat) :
    carryClear l (carrySplice l n t) = carryClear l n := by
  have hP := htP_le_16 l
  rcases n with ⟨lo, hi, q⟩
  refine Prod.ext ?_ rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  simp only [carryClear, carrySplice, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
    BitVec.getLsbD_ofNat, hi64, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
  by_cases hiP : i < htP l
  · simp [hiP]
  · simp [hiP, Nat.testBit_mod_two_pow]

theorem carryTarget_carrySplice (l : Fin 4) (n : NodeM) (t : Nat)
    (hclear : carryTarget l n = 0) (ht : t < 2 ^ htP l) :
    carryTarget l (carrySplice l n t) = t := by
  have hP := htP_le_16 l
  unfold carryTarget carrySplice
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hiP : i < htP l
  · simp only [hiP, decide_true, Bool.true_and]
    have hi64 : i < 64 := by omega
    have hbit : (n.1 ||| BitVec.ofNat 64 (t % 2 ^ htP l)).getLsbD i =
        (n.1.getLsbD i || (BitVec.ofNat 64 (t % 2 ^ htP l)).getLsbD i) := BitVec.getLsbD_or
    change (n.1 ||| BitVec.ofNat 64 (t % 2 ^ htP l)).getLsbD i = t.testBit i
    rw [hbit, BitVec.getLsbD_ofNat]
    simp only [hi64, decide_true, Bool.true_and, Nat.mod_eq_of_lt ht]
    have h0 : n.1.getLsbD i = false := by
      have := Nat.testBit_mod_two_pow n.1.toNat (htP l) i
      rw [show n.1.toNat % 2 ^ htP l = 0 from hclear, Nat.zero_testBit,
        decide_eq_true hiP, Bool.true_and] at this
      exact this.symm
    rw [h0, Bool.false_or]
  · simp only [hiP, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-! ### Digits on valid input -/

theorem extractDigitC_lt (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true)
    (c : Fin (htL l)) : extractDigitC l lo hi c < htW l := by
  rw [extractDigitC_of_valid l lo hi valid]
  exact F5d.unrank_lt l (validC_rank_lt l lo hi valid) c

theorem extractDigitC_le_max (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true)
    (c : Fin (htL l)) : extractDigitC l lo hi c ≤ htW l - 1 := by
  have := extractDigitC_lt l lo hi valid c
  have := htW_pos l
  omega

theorem extractDigitC_sum (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true) :
    ∑ c : Fin (htL l), extractDigitC l lo hi c = htTargetSum l := by
  simp only [extractDigitC_of_valid l lo hi valid]
  exact F5d.unrank_sum l (validC_rank_lt l lo hi valid)

/-! ### Exact Bijection: Accepted `(lo, hi)` Pairs for Any Target `t < 2^P` ↔ Valid WOTS Digit Tuples -/

/-- Two pairs accepted for the same target with equal digits in every coordinate are equal
    (the rank inverse gives equal ranks, the label is the target, and `X` determines the pair). -/
theorem acceptC_inj (l : Fin 4) (t : Nat) {p q : BitVec 64 × BitVec 64}
    (hp : wotsAcceptC l p.1 p.2 t = true) (hq : wotsAcceptC l q.1 q.2 t = true)
    (hd : ∀ c : Fin (htL l), extractDigitC l p.1 p.2 c = extractDigitC l q.1 q.2 c) : p = q := by
  obtain ⟨vp, tp⟩ := (wotsAcceptC_iff l p.1 p.2 t).mp hp
  obtain ⟨vq, tq⟩ := (wotsAcceptC_iff l q.1 q.2 t).mp hq
  have hu : F5d.unrank l (F5d.denseRank l (p.1, p.2)) = F5d.unrank l (F5d.denseRank l (q.1, q.2)) := by
    funext c
    rw [← extractDigitC_of_valid l _ _ vp, ← extractDigitC_of_valid l _ _ vq]
    exact hd c
  have hr : F5d.denseRank l (p.1, p.2) = F5d.denseRank l (q.1, q.2) :=
    calc F5d.denseRank l (p.1, p.2) = F5d.rankOf l (F5d.unrank l (F5d.denseRank l (p.1, p.2))) :=
          (F5d.rankOf_unrank l (validC_rank_lt l _ _ vp)).symm
      _ = F5d.rankOf l (F5d.unrank l (F5d.denseRank l (q.1, q.2))) := by rw [hu]
      _ = F5d.denseRank l (q.1, q.2) := F5d.rankOf_unrank l (validC_rank_lt l _ _ vq)
  have hpq : ((p.1, p.2) : Node) = (q.1, q.2) :=
    F5d.dense_eq_of_label_rank (p := (p.1, p.2)) (q := (q.1, q.2)) vp vq (tp.trans tq.symm) hr
  exact Prod.ext (congrArg Prod.fst hpq) (congrArg Prod.snd hpq)

/-- Exact acceptance count in `(BitVec 64 × BitVec 64)` for ANY target `t < 2^P`: `layerCount l`
    (the accepted words are `X = 1 + t + T * r`, `r < C`: `F5d.card_denseAccept_eq_layerCount`). -/
theorem card_wotsAcceptC_eq_layerCount (l : Fin 4) (t : Nat) (ht : t < 2 ^ htP l) :
    (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 => wotsAcceptC l p.1 p.2 t = true)).card =
      layerCount l := by
  have htT : t < F5d.denseT l := by rw [denseT_eq_pow]; exact ht
  exact F5d.card_denseAccept_eq_layerCount l t htT

/-! ### Exact 256-Bit Fiber Bounds Over `merkleWords : BitVec 256 → Node` (unchanged) -/

private def splitMerkle256 :
    BitVec 256 ≃ ((BitVec 64 × BitVec 58) × BitVec 6) × (BitVec 64 × BitVec 64) where
  toFun y := (((y.extractLsb' 0 64, y.extractLsb' 64 58), y.extractLsb' 122 6),
    (y.extractLsb' 128 64, y.extractLsb' 192 64))
  invFun p := (p.2.2 ++ p.2.1) ++ ((p.1.2 ++ p.1.1.2) ++ p.1.1.1)
  left_inv y := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_append]
    by_cases h1 : i < 128
    · rw [if_pos h1, BitVec.getLsbD_append]
      by_cases h2 : i < 64
      · rw [if_pos h2, BitVec.getLsbD_extractLsb']; simp [h2]
      · rw [if_neg h2, BitVec.getLsbD_append]
        by_cases h3 : i - 64 < 58
        · rw [if_pos h3, BitVec.getLsbD_extractLsb']
          have h4 : 64 + (i - 64) = i := by omega
          simp [h3, h4]
        · rw [if_neg h3, BitVec.getLsbD_extractLsb']
          have h4 : i - 64 - 58 < 6 := by omega
          have h5 : 122 + (i - 64 - 58) = i := by omega
          simp [h4, h5]
    · rw [if_neg h1, BitVec.getLsbD_append]
      by_cases h2 : i - 128 < 64
      · rw [if_pos h2, BitVec.getLsbD_extractLsb']
        have h4 : 128 + (i - 128) = i := by omega
        simp [h2, h4]
      · rw [if_neg h2, BitVec.getLsbD_extractLsb']
        have h3 : i - 128 - 64 < 64 := by omega
        have h4 : 192 + (i - 128 - 64) = i := by omega
        simp [h3, h4]
  right_inv p := by
    rcases p with ⟨⟨⟨a, b⟩, pad⟩, ⟨c, d⟩⟩
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) (Prod.ext ?_ ?_)
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
      rw [BitVec.getLsbD_append, if_pos (by omega : i < 128), BitVec.getLsbD_append, if_pos hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, if_pos (by omega : 64 + i < 128),
        BitVec.getLsbD_append, if_neg (by omega : ¬ (64 + i < 64)), Nat.add_sub_cancel_left,
        BitVec.getLsbD_append, if_pos hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, if_pos (by omega : 122 + i < 128),
        BitVec.getLsbD_append, if_neg (by omega : ¬ (122 + i < 64)),
        BitVec.getLsbD_append, if_neg (by omega : ¬ (122 + i - 64 < 58))]
      have : 122 + i - 64 - 58 = i := by omega
      rw [this]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (128 + i < 128)),
        Nat.add_sub_cancel_left, BitVec.getLsbD_append, if_pos hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (192 + i < 128)),
        BitVec.getLsbD_append, if_neg (by omega : ¬ (192 + i - 128 < 64))]
      have : 192 + i - 128 - 64 = i := by omega
      rw [this]

/-- Exact fiber size of `loNodeM : BitVec 256 → NodeM` at `target`. -/
theorem card_loNodeM_eq (target : NodeM) :
    (Finset.univ.filter (fun x : BitVec 256 => loNodeM x = target)).card =
      64 * (if target.2.2.val < 11 then QUINT_PAIR_0 else QUINT_PAIR_NZ) := by
  have hbij :
      (Finset.univ.filter (fun y : BitVec 256 => loNodeM y = target)).card =
      ((Finset.univ.filter (fun p : (BitVec 64 × BitVec 58) × BitVec 6 => p.1 = (target.1, target.2.1))) ×ˢ
       (Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
         (q.1.toNat % 35 + 16 * (q.2.toNat % 35)) % 35 = target.2.2.val))).card := by
    refine Finset.card_bij (fun y _ => splitMerkle256 y)
      (fun y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          loNodeM, quintOf, splitMerkle256, Prod.ext_iff, Fin.ext_iff] at hy ⊢
        exact ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩)
      (fun _ _ _ _ h => splitMerkle256.injective h)
      (fun z hz => ⟨splitMerkle256.symm z, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hz ⊢
        have hs := splitMerkle256.apply_symm_apply z
        have h1 : (splitMerkle256.symm z).extractLsb' 0 64 = z.1.1.1 := congrArg (fun u => u.1.1.1) hs
        have h2 : (splitMerkle256.symm z).extractLsb' 64 58 = z.1.1.2 := congrArg (fun u => u.1.1.2) hs
        have h3 : (splitMerkle256.symm z).extractLsb' 128 64 = z.2.1 := congrArg (fun u => u.2.1) hs
        have h4 : (splitMerkle256.symm z).extractLsb' 192 64 = z.2.2 := congrArg (fun u => u.2.2) hs
        simp only [loNodeM, quintOf, h1, h2, h3, h4, Prod.ext_iff, Fin.ext_iff] at hz ⊢
        exact ⟨hz.1.1, hz.1.2, hz.2⟩, splitMerkle256.apply_symm_apply z⟩)
  rw [hbij, Finset.card_product, card_bv64_pair_quint target.2.2]
  have hlow : (Finset.univ.filter (fun p : (BitVec 64 × BitVec 58) × BitVec 6 => p.1 = (target.1, target.2.1))).card = 64 := by
    rw [show Finset.univ.filter (fun p : (BitVec 64 × BitVec 58) × BitVec 6 => p.1 = (target.1, target.2.1)) =
        ({(target.1, target.2.1)} : Finset (BitVec 64 × BitVec 58)) ×ˢ (Finset.univ : Finset (BitVec 6)) by
      ext ⟨a, b⟩; simp [eq_comm]]
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    let e : BitVec 6 ≃ Fin (2 ^ 6) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
    rw [Finset.card_univ, Fintype.card_congr e, Fintype.card_fin]
    decide
  rw [hlow]

/-- Unpack any Merkle-form `p : Node` with `p.2.toNat < 35 * 2^58` back to its unique `NodeM`. -/
def unpackNodeM (p : Node) (h : p.2.toNat < 35 * 2 ^ 58) : NodeM :=
  (p.1, p.2.extractLsb' 0 58, ⟨p.2.toNat / 2 ^ 58, by omega⟩)

theorem packNodeM_unpackNodeM (p : Node) (h : p.2.toNat < 35 * 2 ^ 58) :
    packNodeM (unpackNodeM p h) = p := by
  unfold packNodeM unpackNodeM
  refine Prod.ext rfl ?_
  apply BitVec.eq_of_toNat_eq
  have h1 := packNodeM_snd_toNat (p.1, p.2.extractLsb' 0 58, ⟨p.2.toNat / 2 ^ 58, by omega⟩)
  unfold packNodeM at h1
  dsimp only at h1 ⊢
  rw [h1, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mul_comm, add_comm]
  exact Nat.div_add_mod p.2.toNat (2 ^ 58)

private theorem card_wotsAcceptAns_eq_sum (l : Fin 4) (t : Nat) :
    (Finset.univ.filter (fun x : BitVec 256 => wotsAcceptAns l x t = true)).card =
      ∑ p ∈ Finset.univ.filter (fun p : Node => wotsAcceptC l p.1 p.2 t = true),
        (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)).card := by
  have hmaps : Set.MapsTo merkleWords
      (↑(Finset.univ.filter (fun x : BitVec 256 => wotsAcceptAns l x t = true)))
      (↑(Finset.univ.filter (fun p : Node => wotsAcceptC l p.1 p.2 t = true))) := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    unfold wotsAcceptAns at hx
    exact hx
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_filter] at hp
  have hacc : wotsAcceptC l p.1 p.2 t = true := hp.2
  apply congrArg Finset.card
  ext x
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  constructor
  · intro h; exact ⟨Finset.mem_univ _, h.2⟩
  · intro h
    refine ⟨⟨Finset.mem_univ _, ?_⟩, h.2⟩
    unfold wotsAcceptAns; rw [h.2]; exact hacc

private theorem card_merkleWords_fiber (l : Fin 4) (p : Node) (hvalid : wotsValidC l p.1 p.2 = true) :
    (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)).card =
      if (unpackNodeM p (validC_hi_lt l p.1 p.2 hvalid)).2.2.val < 11 then
        64 * QUINT_PAIR_0 else 64 * QUINT_PAIR_NZ := by
  let hlt35 := validC_hi_lt l p.1 p.2 hvalid
  let m : NodeM := unpackNodeM p hlt35
  have heq : (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)) =
      Finset.univ.filter (fun x : BitVec 256 => loNodeM x = m) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    unfold merkleWords
    constructor
    · intro h; exact packNodeM_injective (h.trans (packNodeM_unpackNodeM p hlt35).symm)
    · intro h; rw [h]; exact packNodeM_unpackNodeM p hlt35
  rw [heq, card_loNodeM_eq m]
  split_ifs <;> rfl

set_option linter.constructorNameAsVariable false in
/-- Lower bound on 256-bit oracle replies accepting for ANY target `t < 2^P`:
    at least `layerCount l * (64 * QUINT_PAIR_NZ)` (within `2^-128` of `layerCount l / (35 * 2^122)`). -/
theorem card_wotsAcceptAns_ge (l : Fin 4) (t : Nat) (ht : t < 2 ^ htP l) :
    layerCount l * (64 * QUINT_PAIR_NZ) ≤
      (Finset.univ.filter (fun x : BitVec 256 => wotsAcceptAns l x t = true)).card := by
  let S := Finset.univ.filter (fun p : Node => wotsAcceptC l p.1 p.2 t = true)
  have hS : S.card = layerCount l := card_wotsAcceptC_eq_layerCount l t ht
  rw [card_wotsAcceptAns_eq_sum l t]
  calc layerCount l * (64 * QUINT_PAIR_NZ)
      = ∑ _p ∈ S, (64 * QUINT_PAIR_NZ) := by rw [Finset.sum_const, smul_eq_mul, hS]
    _ ≤ ∑ p ∈ S, (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)).card := by
        refine Finset.sum_le_sum fun p hp => ?_
        dsimp only [S] at hp
        rw [Finset.mem_filter] at hp
        have hvalid : wotsValidC l p.1 p.2 = true := (Bool.and_eq_true _ _ |>.mp hp.2).1
        rw [card_merkleWords_fiber l p hvalid]
        split_ifs
        · exact Nat.mul_le_mul_left 64 (by unfold QUINT_PAIR_0 QUINT_PAIR_NZ; omega)
        · exact le_rfl

set_option linter.constructorNameAsVariable false in
/-- Upper bound on 256-bit oracle replies accepting for ANY target `t < 2^P`:
    at most `layerCount l * (64 * QUINT_PAIR_0)`. -/
theorem card_wotsAcceptAns_le (l : Fin 4) (t : Nat) (ht : t < 2 ^ htP l) :
    (Finset.univ.filter (fun x : BitVec 256 => wotsAcceptAns l x t = true)).card ≤
      layerCount l * (64 * QUINT_PAIR_0) := by
  let S := Finset.univ.filter (fun p : Node => wotsAcceptC l p.1 p.2 t = true)
  have hS : S.card = layerCount l := card_wotsAcceptC_eq_layerCount l t ht
  rw [card_wotsAcceptAns_eq_sum l t]
  calc ∑ p ∈ S, (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)).card
      ≤ ∑ _p ∈ S, (64 * QUINT_PAIR_0) := by
        refine Finset.sum_le_sum fun p hp => ?_
        dsimp only [S] at hp
        rw [Finset.mem_filter] at hp
        have hvalid : wotsValidC l p.1 p.2 = true := (Bool.and_eq_true _ _ |>.mp hp.2).1
        rw [card_merkleWords_fiber l p hvalid]
        split_ifs
        · exact le_rfl
        · exact Nat.mul_le_mul_left 64 (by unfold QUINT_PAIR_0 QUINT_PAIR_NZ; omega)
    _ = layerCount l * (64 * QUINT_PAIR_0) := by rw [Finset.sum_const, smul_eq_mul, hS]

end ShrincsGolfCandidate.F5_2871.Digits

#print axioms ShrincsGolfCandidate.F5_2871.Digits.acceptC_inj
#print axioms ShrincsGolfCandidate.F5_2871.Digits.card_wotsAcceptC_eq_layerCount
#print axioms ShrincsGolfCandidate.F5_2871.Digits.card_wotsAcceptAns_ge
#print axioms ShrincsGolfCandidate.F5_2871.Digits.card_wotsAcceptAns_le
