import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Carry1.WotsRank
import ShrincsGolfCandidate.Carry1.TopNode

/-!
# Carry1 · the concrete dense layer-digest decoders (no security imports)

New file of the carry entry built on the accepted 2,881-byte leader (Apache License 2.0 repository); the
decoder arithmetic is the earlier accepted family's dense decoder (its `Codebook.lean`, the pair decoder
`decodeHWotsCarry`), re-instantiated with the leader's accepted words.

`Carry1/HWots.lean` states the decoders generically in a rank bijection, but it imports security modules that
import `Bgs4.Scheme`; the scheme itself therefore uses the concrete decoders defined here, which import only
`Bgs4.Codebook` and the executable ranking `Carry1/WotsRank.lean`. `Carry1/Ranking.lean` proves that these are
`HWots.decodePair` / `HWots.decodeTarget` at the ranking `wotsRanking := unrankWotsEquiv`.

With `x = ans[0 .. 136)` (`hwX`):
* `decodePairC l ans = some (unrankWots l (x mod N_l), (x / N_l) mod T_l)` iff `x < 474 · T_l · N_l` (`hwCap l`);
* `decodeTargetC l c ans` keeps the word iff the digit is `c`.
-/

namespace ShrincsGolfCandidate.Carry1

open ShrincsGolf ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Codebook

/-! ### The radices against the codeword counts -/

theorem N_HTX_of_three_le' {l : Nat} (hl : 3 ≤ l) : N_HTX l = N_HTX 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 3 := ⟨l - 3, by omega⟩
  simp [N_HTX]

/-- `T_l = ⌊2^136 / (474 · N_HTX l)⌋`. -/
theorem htDigitRadix_eq (l : Nat) : htDigitRadix l = 2 ^ 136 / (WOTS_HIT_K * N_HTX l) := by
  match l with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k + 3 =>
    rw [htDigitRadix_of_three_le (by omega), N_HTX_of_three_le' (by omega)]
    decide

theorem nHtx_pos (l : Nat) : 0 < N_HTX l := by
  match l with
  | 0 | 1 | 2 => decide
  | k + 3 => rw [N_HTX_of_three_le' (by omega)]; decide

/-- Accepted slab of layer `l`: `474 · T_l · N_l`. -/
def hwCap (l : Nat) : Nat := WOTS_HIT_K * htDigitRadix l * N_HTX l

/-- The slab fits strictly in 136 bits. -/
theorem hwCap_lt (l : Nat) : hwCap l < 2 ^ 136 := by
  unfold hwCap
  match l with
  | 0 | 1 | 2 => decide
  | k + 3 =>
    rw [htDigitRadix_of_three_le (by omega), N_HTX_of_three_le' (by omega)]
    decide

/-! ### The decoders -/

/-- Low 136 bits of an `H_wots` answer. -/
def hwX (ans : BitVec 256) : Nat := (ans.extractLsb' 0 136).toNat

theorem hwX_lt (ans : BitVec 256) : hwX ans < 2 ^ 136 := (ans.extractLsb' 0 136).isLt

/-- Dense pair decoder: accept iff `x < 474 · T_l · N_l`; the word of rank `x mod N_l` and the digit
    `(x / N_l) mod T_l`. -/
def decodePairC (l : Nat) (ans : BitVec 256) : Option (WotsDigits × Nat) :=
  if hwX ans < hwCap l then
    some (unrankWots l (hwX ans % N_HTX l), hwX ans / N_HTX l % htDigitRadix l)
  else none

/-- Target decoder: the word when the pair decodes with digit `c`. -/
def decodeTargetC (l c : Nat) (ans : BitVec 256) : Option WotsDigits :=
  match decodePairC l ans with
  | some (v, d) => if d = c then some v else none
  | none => none

theorem decodePairC_eq_some_iff (l : Nat) (ans : BitVec 256) (v : WotsDigits) (d : Nat) :
    decodePairC l ans = some (v, d) ↔
      hwX ans < hwCap l ∧ unrankWots l (hwX ans % N_HTX l) = v ∧ hwX ans / N_HTX l % htDigitRadix l = d := by
  unfold decodePairC
  by_cases h : hwX ans < hwCap l
  · simp only [h, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
  · simp only [h, ↓reduceIte, false_and, iff_false]
    exact fun h' => by cases h'

theorem decodePairC_eq_none_iff (l : Nat) (ans : BitVec 256) :
    decodePairC l ans = none ↔ ¬ hwX ans < hwCap l := by
  unfold decodePairC
  by_cases h : hwX ans < hwCap l
  · simp only [h, ↓reduceIte, not_true_eq_false, iff_false]
    exact fun h' => by cases h'
  · simp only [h, ↓reduceIte, not_false_eq_true]

theorem decodePairC_validX {l : Nat} {ans : BitVec 256} {v : WotsDigits} {d : Nat}
    (h : decodePairC l ans = some (v, d)) : wotsValidX l v := by
  obtain ⟨_, hv, _⟩ := (decodePairC_eq_some_iff l ans v d).mp h
  rw [← hv]
  exact unrankWots_validX (Nat.mod_lt _ (nHtx_pos l))

theorem decodePairC_valid {l : Nat} {ans : BitVec 256} {v : WotsDigits} {d : Nat}
    (h : decodePairC l ans = some (v, d)) : wotsValid l v :=
  (decodePairC_validX h).1

theorem decodePairC_digit_lt {l : Nat} {ans : BitVec 256} {v : WotsDigits} {d : Nat}
    (h : decodePairC l ans = some (v, d)) : d < htDigitRadix l := by
  obtain ⟨_, _, hd⟩ := (decodePairC_eq_some_iff l ans v d).mp h
  rw [← hd]
  exact Nat.mod_lt _ (htDigitRadix_pos l)

theorem decodeTargetC_some_iff (l c : Nat) (ans : BitVec 256) (v : WotsDigits) :
    decodeTargetC l c ans = some v ↔ decodePairC l ans = some (v, c) := by
  unfold decodeTargetC
  cases h : decodePairC l ans with
  | none => simp
  | some p =>
    rcases p with ⟨v', c'⟩
    simp only [Option.some.injEq, Prod.mk.injEq]
    by_cases hc : c' = c
    · subst hc; simp
    · simp [hc]

theorem decodeTargetC_of_pair {l c : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodePairC l ans = some (v, c)) : decodeTargetC l c ans = some v :=
  (decodeTargetC_some_iff l c ans v).mpr h

theorem decodeTargetC_validX {l c : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeTargetC l c ans = some v) : wotsValidX l v :=
  decodePairC_validX ((decodeTargetC_some_iff l c ans v).mp h)

theorem decodeTargetC_valid {l c : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeTargetC l c ans = some v) : wotsValid l v :=
  (decodeTargetC_validX h).1

/-! ### The all-ones answer is rejected (off-trace dummy) -/

theorem hwX_allOnes : hwX (BitVec.allOnes 256) = 2 ^ 136 - 1 := by
  unfold hwX
  have : (BitVec.allOnes 256).extractLsb' 0 136 = BitVec.allOnes 136 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [this, BitVec.toNat_allOnes]

theorem decodePairC_allOnes (l : Nat) : decodePairC l (BitVec.allOnes 256) = none := by
  rw [decodePairC_eq_none_iff, hwX_allOnes]
  have := hwCap_lt l
  omega

theorem decodeTargetC_allOnes (l c : Nat) : decodeTargetC l c (BitVec.allOnes 256) = none := by
  unfold decodeTargetC; rw [decodePairC_allOnes]

end ShrincsGolfCandidate.Carry1

#print axioms ShrincsGolfCandidate.Carry1.htDigitRadix_eq
#print axioms ShrincsGolfCandidate.Carry1.decodePairC_validX
#print axioms ShrincsGolfCandidate.Carry1.decodeTargetC_some_iff
#print axioms ShrincsGolfCandidate.Carry1.decodePairC_allOnes
