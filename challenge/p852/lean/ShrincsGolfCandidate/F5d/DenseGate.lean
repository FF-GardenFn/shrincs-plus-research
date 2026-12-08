import ShrincsGolfCandidate.F5_2871.Digits

/-!
# F5d · dense layer labels: the width gate

Our own file (Apache 2.0) for the parameters of the accepted 2,854-byte leader (organizer master
`895cd3c650af`, tree `F5_2871`), target 2,852 bytes; ported from our file on the 2,871-byte leader
(`de9b7034946b`), where the widths were `[15, 16, 15, 14]`. It imports the leader's `Digits` and changes
nothing in it; the target sums are whatever that `Digits` states (508, 508, 622, 834 in this entry).

The dense decoder reads a layer digest pair as one number `X` and accepts `1 ≤ X ≤ T * C`, where
`C = layerCount l` is the leader's exact count of digit tuples and `T = 2^P` is the number of labels.
This file fixes the widths `P = [15, 15, 15, 15]` and proves the gate the decoder's design
requires: for every layer `2^125 < T * C < 5 * 2^125`. The lower inequality makes every label
reach the light Merkle words `X ≥ 2^125`; the upper one keeps every accepted `X` below the range of
`merkleWords` (`< 5 * 2^125`).
-/

namespace ShrincsGolfCandidate.F5d

open ShrincsGolfCandidate.F5_2871.Digits

/-- Dense payload width per layer (bits of the sibling leaf that are not sent). -/
def denseP : Fin 4 → Nat
  | ⟨0, _⟩ => 15
  | ⟨1, _⟩ => 15
  | ⟨2, _⟩ => 15
  | ⟨3, _⟩ => 15

/-- Number of labels per layer, `2 ^ denseP l`. -/
def denseT (l : Fin 4) : Nat := 2 ^ denseP l

/-- The width gate: `2^125 < T * C < 5 * 2^125` on every layer. -/
theorem dense_gate (l : Fin 4) :
    2 ^ 125 < denseT l * layerCount l ∧ denseT l * layerCount l < 5 * 2 ^ 125 := by
  fin_cases l <;> decide

theorem denseP_values :
    denseP ⟨0, by decide⟩ = 15 ∧ denseP ⟨1, by decide⟩ = 15 ∧
    denseP ⟨2, by decide⟩ = 15 ∧ denseP ⟨3, by decide⟩ = 15 := ⟨rfl, rfl, rfl, rfl⟩

theorem denseP_le_16 (l : Fin 4) : denseP l ≤ 16 := by
  fin_cases l <;> decide

theorem denseP_ge_14 (l : Fin 4) : 14 ≤ denseP l := by
  fin_cases l <;> decide

theorem denseP_eq (l : Fin 4) : denseP l = 15 := by
  fin_cases l <;> rfl

theorem denseT_eq (l : Fin 4) : denseT l = 2 ^ 15 := by
  unfold denseT; rw [denseP_eq l]

theorem denseP_le_125 (l : Fin 4) : denseP l ≤ 125 :=
  le_trans (denseP_le_16 l) (by decide)

theorem denseT_pos (l : Fin 4) : 0 < denseT l :=
  Nat.pow_pos (by decide)

theorem denseT_le (l : Fin 4) : denseT l ≤ 2 ^ 16 :=
  Nat.pow_le_pow_right (by decide) (denseP_le_16 l)

theorem dense_layerCount_pos (l : Fin 4) : 0 < layerCount l := by
  fin_cases l <;> decide

/-- `T` times the number of labels' blocks below `2^125` is `2^125`. -/
theorem denseT_mul_quot (l : Fin 4) : denseT l * 2 ^ (125 - denseP l) = 2 ^ 125 := by
  unfold denseT
  rw [← pow_add, Nat.add_sub_cancel' (denseP_le_125 l)]

theorem denseT_dvd (l : Fin 4) : denseT l ∣ 2 ^ 125 :=
  ⟨2 ^ (125 - denseP l), (denseT_mul_quot l).symm⟩

theorem dense_quot_pos (l : Fin 4) : 0 < 2 ^ (125 - denseP l) :=
  Nat.pow_pos (by decide)

/-- Fewer whole label blocks lie below `2^125` than there are ranks: `2^(125-P) < C`. -/
theorem dense_quot_lt_layerCount (l : Fin 4) : 2 ^ (125 - denseP l) < layerCount l := by
  rcases Nat.lt_or_ge (2 ^ (125 - denseP l)) (layerCount l) with h | h
  · exact h
  · exfalso
    have h1 : denseT l * layerCount l ≤ denseT l * 2 ^ (125 - denseP l) :=
      Nat.mul_le_mul_left _ h
    rw [denseT_mul_quot l] at h1
    exact absurd (dense_gate l).1 (Nat.not_lt.mpr h1)

theorem denseTC_pos (l : Fin 4) : 0 < denseT l * layerCount l :=
  Nat.mul_pos (denseT_pos l) (dense_layerCount_pos l)

theorem denseTC_lt_pow128 (l : Fin 4) : denseT l * layerCount l < 2 ^ 128 :=
  lt_of_lt_of_le (dense_gate l).2 (by decide)

end ShrincsGolfCandidate.F5d

#print axioms ShrincsGolfCandidate.F5d.dense_gate
#print axioms ShrincsGolfCandidate.F5d.denseT_dvd
#print axioms ShrincsGolfCandidate.F5d.dense_quot_lt_layerCount
#print axioms ShrincsGolfCandidate.F5d.denseTC_lt_pow128
