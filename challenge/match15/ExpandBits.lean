import Init

namespace ShrincsGolfCandidate.Enum15.Full.Match15.ByteCopy15

abbrev Bits := Nat → Bool

def put (s : Bits) (j : Nat) (v : Bool) : Bits :=
  fun i => if i = j then v else s i

def zeroByte (s : Bits) (b : Nat) : Bits :=
  fun i => if i / 8 = b then false else s i

def zap (s : Bits) : Bits := zeroByte (zeroByte s 2886) 2887

theorem zap_out (s : Bits) (i : Nat) (h : i < 23088 ∨ 23103 < i) :
    zap s i = s i := by
  have h6 : i / 8 ≠ 2886 := by cases h <;> omega
  have h7 : i / 8 ≠ 2887 := by cases h <;> omega
  simp only [zap, zeroByte, if_neg h7, if_neg h6]

-- State after k copies. The source is read from the current state a.
def moveBits (s : Bits) : Nat → Bits
  | 0 => s
  | k + 1 =>
    let a := moveBits s k
    let j := 23103 - (k + 1)
    put a j (a (j - 15))

theorem move_inv (s : Bits) (k : Nat) :
    k ≤ 75 → ∀ i : Nat, moveBits s k i =
      (if 23103 - k ≤ i ∧ i < 23103 then s (i - 15) else s i) := by
  induction k with
  | zero =>
    intro _ i
    have h : ¬ (23103 - 0 ≤ i ∧ i < 23103) := by omega
    simp only [moveBits, if_neg h]
  | succ k ih =>
    intro hk i
    let j := 23103 - (k + 1)
    have hk' : k ≤ 75 := by omega
    have oldRead : moveBits s k (j - 15) = s (j - 15) := by
      have h : ¬ (23103 - k ≤ j - 15 ∧ j - 15 < 23103) := by
        dsimp only [j]
        omega
      rw [ih hk' (j - 15), if_neg h]
    change put (moveBits s k) j (moveBits s k (j - 15)) i =
      (if j ≤ i ∧ i < 23103 then s (i - 15) else s i)
    by_cases e : i = j
    · subst i
      have hit : j ≤ j ∧ j < 23103 :=
        ⟨Nat.le_refl _, by dsimp only [j]; omega⟩
      rw [if_pos hit]
      show (if j = j then moveBits s k (j - 15) else moveBits s k j) = s (j - 15)
      rw [if_pos rfl, oldRead]
    · have same : (23103 - k ≤ i) ↔ (j ≤ i) := by
        dsimp only [j] at e ⊢
        constructor <;> intro h <;> omega
      simp only [put, if_neg e, ih hk' i, propext same]

def clearBits (s : Bits) : Nat → Bits
  | 0 => s
  | k + 1 => put (clearBits s k) (23013 + k) false

theorem clear_inv (s : Bits) (k i : Nat) :
    clearBits s k i =
      (if 23013 ≤ i ∧ i < 23013 + k then false else s i) := by
  induction k with
  | zero =>
    have h : ¬ (23013 ≤ i ∧ i < 23013 + 0) := by omega
    simp only [clearBits, if_neg h]
  | succ k ih =>
    change (if i = 23013 + k then false else clearBits s k i) =
      (if 23013 ≤ i ∧ i < 23013 + (k + 1) then false else s i)
    by_cases e : i = 23013 + k
    · have hit : 23013 ≤ i ∧ i < 23013 + (k + 1) := ⟨by omega, by omega⟩
      simp only [if_pos e, if_pos hit]
    · have same : (i < 23013 + k) ↔ (i < 23013 + (k + 1)) := by
        constructor <;> intro h <;> omega
      simp only [if_neg e, ih, propext same]

def run (s : Bits) : Bits := clearBits (moveBits (zap s) 75) 15

-- The final "else" covers both the unchanged prefix and everything
-- beyond the two extra bytes. No assumption is made on their old bits.
theorem result (s : Bits) (i : Nat) :
    run s i =
      (if 23013 ≤ i ∧ i < 23028 then false else
       if 23028 ≤ i ∧ i < 23103 then s (i - 15) else
       if i = 23103 then false else s i) := by
  have C : run s i =
      (if 23013 ≤ i ∧ i < 23028 then false else moveBits (zap s) 75 i) :=
    clear_inv (moveBits (zap s) 75) 15 i
  have M : moveBits (zap s) 75 i =
      (if 23028 ≤ i ∧ i < 23103 then zap s (i - 15) else zap s i) :=
    move_inv (zap s) 75 (by decide) i
  rw [C, M]
  by_cases c : 23013 ≤ i ∧ i < 23028
  · simp only [if_pos c]
  · by_cases m : 23028 ≤ i ∧ i < 23103
    · simp only [if_neg c, if_pos m]
      exact zap_out s (i - 15) (Or.inl (by omega))
    · simp only [if_neg c, if_neg m]
      by_cases t : i = 23103
      · subst i; rfl
      · rw [if_neg t]
        exact zap_out s i (by omega)

-- An old bit is copied successfully even though its own slot is overwritten.
theorem overlap (s : Bits) :
    run s 23087 = s 23072 ∧ run s 23095 = s 23080 ∧
    run s 23102 = s 23087 ∧ run s 23103 = false :=
  ⟨result s 23087, result s 23095, result s 23102, result s 23103⟩

def addr (i : Nat) : Nat := 80 + i / 8

theorem move_extent (k : Nat) (hk : k < 75) :
    let j := 23103 - (k + 1)
    23028 ≤ j ∧ j ≤ 23102 ∧
    j + (k + 1) = 23103 ∧ (j - 15) + 15 = j ∧ (j - 1) + 1 = j ∧
    2956 ≤ addr (j - 15) ∧ addr (j - 15) ≤ 2965 ∧
    2958 ≤ addr j ∧ addr j ≤ 2967 := by
  dsimp only [addr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem clear_extent (k : Nat) (hk : k < 15) :
    23013 ≤ 23013 + k ∧ 23013 + k ≤ 23027 ∧
    2956 ≤ addr (23013 + k) ∧ addr (23013 + k) ≤ 2958 := by
  dsimp only [addr]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end ShrincsGolfCandidate.Enum15.Full.Match15.ByteCopy15
