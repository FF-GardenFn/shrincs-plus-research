import ShrincsGolfCandidate.F5_2871.Digits

/-!
# F5d · dense layer labels: the width gate

Part of the dense layer labels on submission ecf9306b (F5_2871 tree). Apache 2.0. It imports the base's
`Digits` and changes nothing in it.

The base's layer digest is the pair `merkleWords x = packNodeM (loNodeM x)`, read here as one number
`X = lo + 2^64 * hi < 35 * 2^122` (`hi < 35 * 2^58`: the 58 low bits of the answer's second word and the radix-35
symbol at bit 58). The dense decoder accepts `1 ≤ X ≤ T * C`, where `C = layerCount l` is the base's exact count
of digit tuples and `T = 2^P` is the number of labels. The widths `P` are one definition, `denseP`
(14, 15, 15, 14); every statement below that is not about their values holds for any widths with `P ≤ 16` and
`T * C < 35 * 2^122`:
* `dense_gate_hi`: `T * C < 35 * 2^122`, so every accepted word lies in the digest domain;
* `denseT_mul_K`: `T * K = 11 * 2^122` with `K = 11 * 2^(122 - P)`, so `T` divides the boundary `11 * 2^122`
  of the heavy words (the words with `64 * QUINT_PAIR_0` preimages).
`T * C` is not required to exceed the heavy boundary: on layer 0 it does not (all its accepted words are heavy),
and the counting in `DenseFiber` covers both cases.
-/

namespace ShrincsGolfCandidate.F5d

open ShrincsGolfCandidate.F5_2871.Digits

/-- Dense payload width per layer (bits of the sibling leaf that are not sent). -/
def denseP : Fin 4 → Nat
  | ⟨0, _⟩ => 14
  | ⟨1, _⟩ => 15
  | ⟨2, _⟩ => 15
  | ⟨3, _⟩ => 14

/-- Number of labels per layer, `2 ^ denseP l`. -/
def denseT (l : Fin 4) : Nat := 2 ^ denseP l

/-- Number of whole label blocks below the heavy boundary: `11 * 2^(122 - P)`. -/
def denseK (l : Fin 4) : Nat := 11 * 2 ^ (122 - denseP l)

/-- The upper gate: every accepted word lies below `35 * 2^122`. -/
theorem dense_gate_hi (l : Fin 4) : denseT l * layerCount l < 35 * 2 ^ 122 := by
  fin_cases l <;> decide

theorem denseP_values :
    denseP ⟨0, by decide⟩ = 14 ∧ denseP ⟨1, by decide⟩ = 15 ∧
    denseP ⟨2, by decide⟩ = 15 ∧ denseP ⟨3, by decide⟩ = 14 := ⟨rfl, rfl, rfl, rfl⟩

theorem denseP_le_16 (l : Fin 4) : denseP l ≤ 16 := by
  fin_cases l <;> decide

theorem denseP_ge_14 (l : Fin 4) : 14 ≤ denseP l := by
  fin_cases l <;> decide

theorem denseP_le_122 (l : Fin 4) : denseP l ≤ 122 :=
  le_trans (denseP_le_16 l) (by decide)

theorem denseT_pos (l : Fin 4) : 0 < denseT l :=
  Nat.pow_pos (by decide)

theorem denseT_le (l : Fin 4) : denseT l ≤ 2 ^ 16 :=
  Nat.pow_le_pow_right (by decide) (denseP_le_16 l)

theorem dense_layerCount_pos (l : Fin 4) : 0 < layerCount l := by
  fin_cases l <;> decide

theorem denseT_mul_pow122 (l : Fin 4) : denseT l * 2 ^ (122 - denseP l) = 2 ^ 122 := by
  unfold denseT
  rw [← pow_add, Nat.add_sub_cancel' (denseP_le_122 l)]

/-- `T` times the number of label blocks below the heavy boundary is the boundary. -/
theorem denseT_mul_K (l : Fin 4) : denseT l * denseK l = 11 * 2 ^ 122 := by
  unfold denseK
  rw [Nat.mul_left_comm, denseT_mul_pow122]

theorem denseT_dvd (l : Fin 4) : denseT l ∣ 11 * 2 ^ 122 :=
  ⟨denseK l, (denseT_mul_K l).symm⟩

theorem denseK_pos (l : Fin 4) : 0 < denseK l := by
  unfold denseK
  exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem denseTC_pos (l : Fin 4) : 0 < denseT l * layerCount l :=
  Nat.mul_pos (denseT_pos l) (dense_layerCount_pos l)

theorem denseTC_lt_pow128 (l : Fin 4) : denseT l * layerCount l < 2 ^ 128 :=
  lt_of_lt_of_le (dense_gate_hi l) (by decide)

end ShrincsGolfCandidate.F5d

#print axioms ShrincsGolfCandidate.F5d.dense_gate_hi
#print axioms ShrincsGolfCandidate.F5d.denseT_mul_K
#print axioms ShrincsGolfCandidate.F5d.denseTC_lt_pow128
