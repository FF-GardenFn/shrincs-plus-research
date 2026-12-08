import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.Security.WaveD.SiteMass2899
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.Patch

/-!
# Carry1, package B (abstract half): carry-returning layer digest decoders on the 2,883 B leader

Derived from the digest-carry definitions of the earlier accepted contest entry (Apache 2.0 repository),
re-instantiated for the 2,883-byte leader: the leader's accepted words `wotsValidX l` and counts `N_HTX l`,
the leader's hit multiplicity `WOTS_HIT_K = 474`, and the radices `T_l = ⌊2^136 / (474 · N_HTX l)⌋`
(`58099, 58099, 54666, 54666`).

The decoders are generic in the rank bijection `E : WotsRanking` (any `Fin (N_HTX l) ≃ {v // wotsValidX l v}`
at every layer); `wotsRankingOfCard` is one such bijection, from the leader's count `card_validWotsX`.

With `x = ans[0..136)` (`hWotsX136`, low 136 bits as in the earlier entry):
* `decodePair E l ans = some (wordOf E l x, (x / N_l) % T_l)` iff `x < 474 · T_l · N_l`, where
  `wordOf E l x = E l ⟨x % N_l, _⟩` (the word of rank `x mod N_l`); the accepted `x` are exactly
  `r + (d + T_l · j) · N_l` with rank `r < N_l`, digit `d < T_l` and hit index `j < 474`;
* `decodeTarget E l c` keeps the word iff the digit is `c`; `decodeRef E l = decodeTarget E l 0`;
* exactly `474 · 2^120` answers decode to a fixed pair `(v, c)`, exactly `474 · N_l · 2^120` to digit `c`;
* `carryShift l c` (independent of `E`) adds `c` to the digit modulo `T_l` inside the accepted slab, keeps the
  rank, the hit index and the top 120 bits, and fixes every answer outside the slab.
-/

namespace ShrincsGolfCandidate.Carry1

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Security.WaveD
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel ShrincsGolfCandidate.Bgs4.Security.WaveD.SiteMass
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899 (firstSome inSearchPrefix)
open scoped BigOperators ENNReal

/-! ### 1. Radices -/

/-- Digit radix of layer `l`: `T_l = ⌊2^136 / (474 · N_HTX l)⌋`. -/
def carryT (l : Nat) : Nat := 2 ^ 136 / (WOTS_HIT_K * N_HTX l)

theorem carryT_zero : carryT 0 = 58099 := by decide
theorem carryT_one : carryT 1 = 58099 := by decide
theorem carryT_two : carryT 2 = 54666 := by decide
theorem carryT_three : carryT 3 = 54666 := by decide

theorem N_HTX_of_three_le {l : Nat} (hl : 3 ≤ l) : N_HTX l = N_HTX 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 3 := ⟨l - 3, by omega⟩
  simp [N_HTX]

theorem carryT_of_three_le {l : Nat} (hl : 3 ≤ l) : carryT l = carryT 3 := by
  unfold carryT; rw [N_HTX_of_three_le hl]

theorem carryT_pos (l : Nat) : 0 < carryT l := by
  match l with
  | 0 => have := carryT_zero; omega
  | 1 => have := carryT_one; omega
  | 2 => have := carryT_two; omega
  | k + 3 =>
    have h1 := carryT_of_three_le (show 3 ≤ k + 3 by omega)
    have h2 := carryT_three
    omega

/-- `N_HTX l > 0` (otherwise `T_l = 2^136 / 0 = 0`). -/
theorem carry_nHtx_pos (l : Nat) : 0 < N_HTX l := by
  rcases Nat.eq_zero_or_pos (N_HTX l) with h | h
  · have hT := carryT_pos l
    unfold carryT at hT
    rw [h, Nat.mul_zero, Nat.div_zero] at hT
    exact absurd hT (Nat.lt_irrefl 0)
  · exact h

/-- The accepted slab fits in 136 bits: `474 · T_l · N_l ≤ 2^136` (generic in `l`). -/
theorem carry_cap_le (l : Nat) : WOTS_HIT_K * carryT l * N_HTX l ≤ 2 ^ 136 := by
  have h := Nat.div_mul_le_self (2 ^ 136) (WOTS_HIT_K * N_HTX l)
  calc WOTS_HIT_K * carryT l * N_HTX l = carryT l * (WOTS_HIT_K * N_HTX l) := by ring
    _ ≤ 2 ^ 136 := h

/-- Strictly: `3 ∣ 474` divides the slab size and not `2^136`. -/
theorem carry_cap_lt (l : Nat) : WOTS_HIT_K * carryT l * N_HTX l < 2 ^ 136 := by
  have hle := carry_cap_le l
  have h3 : 3 ∣ WOTS_HIT_K * carryT l * N_HTX l :=
    Dvd.dvd.mul_right (Dvd.dvd.mul_right (by decide : 3 ∣ WOTS_HIT_K) _) _
  have hn : ¬ 3 ∣ 2 ^ 136 := by decide
  rcases Nat.lt_or_eq_of_le hle with h | h
  · exact h
  · rw [h] at h3; exact absurd h3 hn

/-! ### 2. Slab coordinates `x = r + (d + T_l · j) · N_l` -/

section Slab

variable {l : Nat}

theorem slab_mod {r d j : Nat} (hr : r < N_HTX l) :
    (r + (d + carryT l * j) * N_HTX l) % N_HTX l = r := by
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem slab_div {r d j : Nat} (hr : r < N_HTX l) :
    (r + (d + carryT l * j) * N_HTX l) / N_HTX l = d + carryT l * j := by
  rw [Nat.add_mul_div_right _ _ (carry_nHtx_pos l), Nat.div_eq_of_lt hr, Nat.zero_add]

theorem slab_digit {d j : Nat} (hd : d < carryT l) : (d + carryT l * j) % carryT l = d := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

theorem slab_hit {d j : Nat} (hd : d < carryT l) : (d + carryT l * j) / carryT l = j := by
  rw [Nat.add_mul_div_left _ _ (carryT_pos l), Nat.div_eq_of_lt hd, Nat.zero_add]

theorem slab_lt {r d j : Nat} (hr : r < N_HTX l) (hd : d < carryT l) (hj : j < WOTS_HIT_K) :
    r + (d + carryT l * j) * N_HTX l < WOTS_HIT_K * carryT l * N_HTX l := by
  have hq : d + carryT l * j < WOTS_HIT_K * carryT l := by
    have : carryT l * j + carryT l ≤ carryT l * WOTS_HIT_K := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    rw [Nat.mul_comm WOTS_HIT_K]; omega
  have : (d + carryT l * j) * N_HTX l + N_HTX l ≤ (WOTS_HIT_K * carryT l) * N_HTX l := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
  omega

theorem slab_hit_lt {x : Nat} (hx : x < WOTS_HIT_K * carryT l * N_HTX l) :
    (x / N_HTX l) / carryT l < WOTS_HIT_K := by
  rw [Nat.div_lt_iff_lt_mul (carryT_pos l), Nat.div_lt_iff_lt_mul (carry_nHtx_pos l)]
  exact hx

theorem slab_eta (x : Nat) :
    x % N_HTX l + ((x / N_HTX l) % carryT l + carryT l * ((x / N_HTX l) / carryT l)) * N_HTX l = x := by
  rw [Nat.mod_add_div (x / N_HTX l) (carryT l), Nat.mul_comm, Nat.mod_add_div]

end Slab

/-! ### 3. Low 136 bits of an answer (the earlier entry's convention) -/

/-- Low 136 bits of a 256-bit `H_wots` answer. -/
def hWotsX136 (ans : BitVec 256) : Nat := (ans.extractLsb' 0 136).toNat

theorem hWotsX136_lt (ans : BitVec 256) : hWotsX136 ans < 2 ^ 136 := (ans.extractLsb' 0 136).isLt

/-- Assemble a 256-bit answer from top `120` bits and low `136`-bit word `x`. -/
def hwBuild136 (hi : BitVec 120) (x : Nat) : BitVec 256 := hi ++ BitVec.ofNat 136 x

theorem hWotsX136_hwBuild136 (hi : BitVec 120) (x : Nat) :
    hWotsX136 (hwBuild136 hi x) = x % 2 ^ 136 := by
  have : (hwBuild136 hi x).extractLsb' 0 136 = BitVec.ofNat 136 x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [hwBuild136, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]
    simp [hi']
  unfold hWotsX136; rw [this, BitVec.toNat_ofNat]

theorem hi_hwBuild136 (hi : BitVec 120) (x : Nat) :
    (hwBuild136 hi x).extractLsb' 136 120 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hwBuild136, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi', show ¬ (136 + i < 136) by omega, show 136 + i - 136 = i by omega]

theorem hwBuild136_eta (a : BitVec 256) :
    hwBuild136 (a.extractLsb' 136 120) (hWotsX136 a) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hwBuild136, hWotsX136, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 136
  · simp [h1]
  · simp [h1, show i - 136 < 120 by omega, show 136 + (i - 136) = i by omega]

theorem hWotsX136_allOnes : hWotsX136 (BitVec.allOnes 256) = 2 ^ 136 - 1 := by
  unfold hWotsX136
  have : (BitVec.allOnes 256).extractLsb' 0 136 = BitVec.allOnes 136 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [this, BitVec.toNat_allOnes]

/-! ### 4. Rank bijections -/

/-- Any rank bijection between `[0, N_HTX l)` and the leader's accepted words, at every layer. -/
abbrev WotsRanking : Type := ∀ l : Nat, Fin (N_HTX l) ≃ {v : WotsDigits // wotsValidX l v}

/-- One ranking, from the leader's count `card_validWotsX` (noncomputable; shows the hypothesis is
    satisfiable). The executable ranking is supplied separately. -/
noncomputable def wotsRankingOfCard : WotsRanking := fun l =>
  (Fintype.equivFinOfCardEq (α := {v : WotsDigits // wotsValidX l v}) (n := N_HTX l)
    (by rw [Fintype.card_subtype, card_validWotsX])).symm

section Ranked

variable (E : WotsRanking)

/-- The accepted word of rank `r mod N_HTX l` under `E`. -/
def wordOf (l r : Nat) : WotsDigits := (E l ⟨r % N_HTX l, Nat.mod_lt _ (carry_nHtx_pos l)⟩).val

/-- Rank of a word under `E` (`0` for a word that is not accepted). -/
def rankOf (l : Nat) (v : WotsDigits) : Nat :=
  if hv : wotsValidX l v then ((E l).symm ⟨v, hv⟩).val else 0

theorem wordOf_validX (l r : Nat) : wotsValidX l (wordOf E l r) :=
  (E l ⟨r % N_HTX l, Nat.mod_lt _ (carry_nHtx_pos l)⟩).property

theorem rankOf_lt (l : Nat) (v : WotsDigits) : rankOf E l v < N_HTX l := by
  unfold rankOf
  split_ifs
  · exact Fin.isLt _
  · exact carry_nHtx_pos l

theorem wordOf_congr {l r r' : Nat} (h : r % N_HTX l = r' % N_HTX l) : wordOf E l r = wordOf E l r' := by
  have hfin : (⟨r % N_HTX l, Nat.mod_lt _ (carry_nHtx_pos l)⟩ : Fin (N_HTX l)) =
      ⟨r' % N_HTX l, Nat.mod_lt _ (carry_nHtx_pos l)⟩ := Fin.ext h
  unfold wordOf
  rw [hfin]

theorem wordOf_rankOf {l : Nat} {v : WotsDigits} (hv : wotsValidX l v) {r : Nat}
    (hr : r % N_HTX l = rankOf E l v) : wordOf E l r = v := by
  have hfin : (⟨r % N_HTX l, Nat.mod_lt _ (carry_nHtx_pos l)⟩ : Fin (N_HTX l)) = (E l).symm ⟨v, hv⟩ := by
    apply Fin.ext
    show r % N_HTX l = ((E l).symm ⟨v, hv⟩).val
    rw [hr, rankOf, dif_pos hv]
  unfold wordOf
  rw [hfin]
  exact congrArg Subtype.val ((E l).apply_symm_apply ⟨v, hv⟩)

theorem rankOf_wordOf (l r : Nat) : rankOf E l (wordOf E l r) = r % N_HTX l := by
  unfold rankOf
  rw [dif_pos (wordOf_validX E l r)]
  have h : (⟨wordOf E l r, wordOf_validX E l r⟩ : {v : WotsDigits // wotsValidX l v}) =
      E l ⟨r % N_HTX l, Nat.mod_lt _ (carry_nHtx_pos l)⟩ := Subtype.ext rfl
  rw [h]
  exact congrArg Fin.val ((E l).symm_apply_apply _)

theorem wordOf_eq_iff (l r : Nat) (v : WotsDigits) :
    wordOf E l r = v ↔ wotsValidX l v ∧ r % N_HTX l = rankOf E l v := by
  constructor
  · rintro rfl
    exact ⟨wordOf_validX E l r, (rankOf_wordOf E l r).symm⟩
  · rintro ⟨hv, hr⟩
    exact wordOf_rankOf E hv hr

/-! ### 5. The decoders -/

/-- Carry-returning layer digest decoder (`x = ans[0..136)`): accept iff `x < 474 · T_l · N_l`, returning
    `(word of rank x mod N_l, (x / N_l) mod T_l)`. -/
def decodePair (l : Nat) (ans : BitVec 256) : Option (WotsDigits × Nat) :=
  if hWotsX136 ans < WOTS_HIT_K * carryT l * N_HTX l then
    some ((E l ⟨hWotsX136 ans % N_HTX l, Nat.mod_lt _ (carry_nHtx_pos l)⟩).val,
      (hWotsX136 ans / N_HTX l) % carryT l)
  else none

/-- Target-digit decoder: the word when the pair decodes with digit `c`. -/
def decodeTarget (l c : Nat) (ans : BitVec 256) : Option WotsDigits :=
  match decodePair E l ans with
  | some (v, c') => if c' = c then some v else none
  | none => none

/-- Reference decoder: target digit `0`. -/
def decodeRef (l : Nat) : BitVec 256 → Option WotsDigits := decodeTarget E l 0

theorem decodeRef_apply (l : Nat) (ans : BitVec 256) : decodeRef E l ans = decodeTarget E l 0 ans := rfl

theorem decodePair_eq (l : Nat) (ans : BitVec 256) :
    decodePair E l ans =
      if hWotsX136 ans < WOTS_HIT_K * carryT l * N_HTX l then
        some (wordOf E l (hWotsX136 ans), (hWotsX136 ans / N_HTX l) % carryT l)
      else none := rfl

theorem decodePair_some_iff (l : Nat) (ans : BitVec 256) (v : WotsDigits) (c : Nat) :
    decodePair E l ans = some (v, c) ↔
      wotsValidX l v ∧ c < carryT l ∧
      hWotsX136 ans < WOTS_HIT_K * carryT l * N_HTX l ∧
      hWotsX136 ans % N_HTX l = rankOf E l v ∧
      (hWotsX136 ans / N_HTX l) % carryT l = c := by
  rw [decodePair_eq]
  by_cases hlt : hWotsX136 ans < WOTS_HIT_K * carryT l * N_HTX l
  · rw [if_pos hlt]
    constructor
    · intro h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨wordOf_validX E l _, Nat.mod_lt _ (carryT_pos l), hlt, (rankOf_wordOf E l _).symm, rfl⟩
    · rintro ⟨hv, _, _, hmod, hcy⟩
      rw [wordOf_rankOf E hv hmod, hcy]
  · rw [if_neg hlt]
    constructor
    · intro h; cases h
    · rintro ⟨_, _, h, _⟩; exact absurd h hlt

theorem decodePair_eq_none_iff (l : Nat) (ans : BitVec 256) :
    decodePair E l ans = none ↔ ¬ hWotsX136 ans < WOTS_HIT_K * carryT l * N_HTX l := by
  rw [decodePair_eq]
  by_cases h : hWotsX136 ans < WOTS_HIT_K * carryT l * N_HTX l
  · rw [if_pos h]; exact ⟨fun h' => (by cases h'), fun h' => absurd h h'⟩
  · rw [if_neg h]; exact ⟨fun _ => h, fun _ => rfl⟩

theorem decodePair_validX {l : Nat} {ans : BitVec 256} {v : WotsDigits} {c : Nat}
    (h : decodePair E l ans = some (v, c)) : wotsValidX l v :=
  ((decodePair_some_iff E l ans v c).mp h).1

theorem decodePair_valid {l : Nat} {ans : BitVec 256} {v : WotsDigits} {c : Nat}
    (h : decodePair E l ans = some (v, c)) : wotsValid l v :=
  (decodePair_validX E h).1

theorem decodePair_digit_lt {l : Nat} {ans : BitVec 256} {v : WotsDigits} {c : Nat}
    (h : decodePair E l ans = some (v, c)) : c < carryT l :=
  ((decodePair_some_iff E l ans v c).mp h).2.1

theorem decodeTarget_of_some {l c : Nat} {ans : BitVec 256} {v : WotsDigits} {d : Nat}
    (h : decodePair E l ans = some (v, d)) : decodeTarget E l c ans = if d = c then some v else none := by
  simp only [decodeTarget, h]

theorem decodeTarget_of_none {l c : Nat} {ans : BitVec 256} (h : decodePair E l ans = none) :
    decodeTarget E l c ans = none := by
  simp only [decodeTarget, h]

theorem decodeTarget_some_iff (l c : Nat) (ans : BitVec 256) (v : WotsDigits) :
    decodeTarget E l c ans = some v ↔ decodePair E l ans = some (v, c) := by
  unfold decodeTarget
  cases h : decodePair E l ans with
  | none => simp
  | some p =>
    rcases p with ⟨v', c'⟩
    simp only [Option.some.injEq, Prod.mk.injEq]
    by_cases hc : c' = c
    · subst hc; simp
    · simp [hc]

theorem decodeTarget_validX {l c : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeTarget E l c ans = some v) : wotsValidX l v :=
  decodePair_validX E ((decodeTarget_some_iff E l c ans v).mp h)

theorem decodeTarget_valid {l c : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeTarget E l c ans = some v) : wotsValid l v :=
  (decodeTarget_validX E h).1

/-! #### The rejecting sentinel -/

theorem decodePair_allOnes (l : Nat) : decodePair E l (BitVec.allOnes 256) = none := by
  have hn : ¬ (2 ^ 136 - 1 < WOTS_HIT_K * carryT l * N_HTX l) := by
    have := carry_cap_lt l; omega
  rw [decodePair_eq, hWotsX136_allOnes, if_neg hn]

theorem decodeTarget_allOnes (l c : Nat) : decodeTarget E l c (BitVec.allOnes 256) = none :=
  decodeTarget_of_none E (decodePair_allOnes E l)

theorem decodeRef_allOnes (l : Nat) : decodeRef E l (BitVec.allOnes 256) = none :=
  decodeTarget_allOnes E l 0

/-! #### Accepted answers built from (rank, digit, hit index, top bits) -/

theorem decodePair_hwBuild136 (l : Nat) (hi : BitVec 120) {r c j : Nat}
    (hr : r < N_HTX l) (hc : c < carryT l) (hj : j < WOTS_HIT_K) :
    decodePair E l (hwBuild136 hi (r + (c + carryT l * j) * N_HTX l)) = some (wordOf E l r, c) := by
  have hlt := slab_lt hr hc hj
  have hlt136 : r + (c + carryT l * j) * N_HTX l < 2 ^ 136 := lt_of_lt_of_le hlt (carry_cap_le l)
  rw [decodePair_eq, hWotsX136_hwBuild136, Nat.mod_eq_of_lt hlt136, if_pos hlt, slab_div hr,
    slab_digit hc, wordOf_congr E (Nat.add_mul_mod_self_right r (c + carryT l * j) (N_HTX l))]

theorem decodeTarget_hwBuild136 (l : Nat) (hi : BitVec 120) {r c j : Nat}
    (hr : r < N_HTX l) (hc : c < carryT l) (hj : j < WOTS_HIT_K) :
    decodeTarget E l c (hwBuild136 hi (r + (c + carryT l * j) * N_HTX l)) = some (wordOf E l r) := by
  rw [decodeTarget_some_iff]
  exact decodePair_hwBuild136 E l hi hr hc hj

/-! ### 6. Counts -/

/-- For a fixed digit `c < T_l` and a fixed accepted word `v`, exactly `474 · 2^120` of the `2^256` answers
    decode to `(v, c)`. -/
theorem card_decodePair_eq_some (l c : Nat) (hc : c < carryT l) (v : WotsDigits) (hv : wotsValidX l v) :
    (Finset.univ.filter (fun a : BitVec 256 => decodePair E l a = some (v, c))).card =
      WOTS_HIT_K * 2 ^ 120 := by
  rw [← Fintype.card_subtype]
  have hr : rankOf E l v < N_HTX l := rankOf_lt E l v
  have hspec : ∀ a, decodePair E l a = some (v, c) →
      hWotsX136 a < WOTS_HIT_K * carryT l * N_HTX l ∧ hWotsX136 a % N_HTX l = rankOf E l v ∧
        (hWotsX136 a / N_HTX l) % carryT l = c := fun a ha => by
    obtain ⟨_, _, h1, h2, h3⟩ := (decodePair_some_iff E l a v c).mp ha
    exact ⟨h1, h2, h3⟩
  have hbuild : ∀ (j : Fin WOTS_HIT_K) (hi : BitVec 120),
      decodePair E l (hwBuild136 hi (rankOf E l v + (c + carryT l * j.val) * N_HTX l)) = some (v, c) := by
    intro j hi
    rw [decodePair_hwBuild136 E l hi hr hc j.isLt, wordOf_rankOf E hv (Nat.mod_eq_of_lt hr)]
  let e : {a : BitVec 256 // decodePair E l a = some (v, c)} ≃ Fin WOTS_HIT_K × BitVec 120 := {
    toFun := fun ⟨a, ha⟩ =>
      (⟨(hWotsX136 a / N_HTX l) / carryT l, slab_hit_lt (hspec a ha).1⟩, a.extractLsb' 136 120)
    invFun := fun ⟨j, hi⟩ =>
      ⟨hwBuild136 hi (rankOf E l v + (c + carryT l * j.val) * N_HTX l), hbuild j hi⟩
    left_inv := fun ⟨a, ha⟩ => by
      apply Subtype.ext; dsimp only
      obtain ⟨_, hmod, hcy⟩ := hspec a ha
      have hrec : rankOf E l v + (c + carryT l * ((hWotsX136 a / N_HTX l) / carryT l)) * N_HTX l =
          hWotsX136 a := by
        rw [← hmod, ← hcy, slab_eta]
      rw [hrec, hwBuild136_eta]
    right_inv := fun ⟨j, hi⟩ => by
      have hlt136 : rankOf E l v + (c + carryT l * j.val) * N_HTX l < 2 ^ 136 :=
        lt_of_lt_of_le (slab_lt hr hc j.isLt) (carry_cap_le l)
      dsimp only
      refine Prod.ext ?_ ?_
      · apply Fin.ext; dsimp only
        rw [hWotsX136_hwBuild136, Nat.mod_eq_of_lt hlt136, slab_div hr, slab_hit hc]
      · exact hi_hwBuild136 hi _
  }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, card_bitVec_any]

/-- The same count for the target decoder. -/
theorem card_decodeTarget_eq_some (l c : Nat) (hc : c < carryT l) (v : WotsDigits) (hv : wotsValidX l v) :
    (Finset.univ.filter (fun a : BitVec 256 => decodeTarget E l c a = some v)).card =
      WOTS_HIT_K * 2 ^ 120 := by
  rw [← card_decodePair_eq_some E l c hc v hv]
  apply congrArg Finset.card; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decodeTarget_some_iff]

/-- For every digit `c < T_l`, exactly `474 · N_l · 2^120` of the `2^256` answers are accepted by
    `decodeTarget E l c`. -/
theorem card_decodeTarget_some (l c : Nat) (hc : c < carryT l) :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeTarget E l c a).isSome)).card =
      WOTS_HIT_K * N_HTX l * 2 ^ 120 := by
  rw [← Fintype.card_subtype]
  have hN := carry_nHtx_pos l
  have hspec : ∀ a (ha : (decodeTarget E l c a).isSome = true),
      hWotsX136 a < WOTS_HIT_K * carryT l * N_HTX l ∧ (hWotsX136 a / N_HTX l) % carryT l = c := by
    intro a ha
    have h1 := ((decodePair_some_iff E l a _ c).mp
      ((decodeTarget_some_iff E l c a _).mp (Option.some_get ha).symm))
    exact ⟨h1.2.2.1, h1.2.2.2.2⟩
  let e : {a : BitVec 256 // (decodeTarget E l c a).isSome = true} ≃
      Fin (N_HTX l) × Fin WOTS_HIT_K × BitVec 120 := {
    toFun := fun ⟨a, ha⟩ =>
      (⟨hWotsX136 a % N_HTX l, Nat.mod_lt _ hN⟩,
       ⟨(hWotsX136 a / N_HTX l) / carryT l, slab_hit_lt (hspec a ha).1⟩,
       a.extractLsb' 136 120)
    invFun := fun ⟨r, j, hi⟩ =>
      ⟨hwBuild136 hi (r.val + (c + carryT l * j.val) * N_HTX l), by
        rw [decodeTarget_hwBuild136 E l hi r.isLt hc j.isLt]; rfl⟩
    left_inv := fun ⟨a, ha⟩ => by
      apply Subtype.ext; dsimp only
      have hcy := (hspec a ha).2
      have hrec : hWotsX136 a % N_HTX l +
          (c + carryT l * ((hWotsX136 a / N_HTX l) / carryT l)) * N_HTX l = hWotsX136 a := by
        rw [← hcy, slab_eta]
      rw [hrec, hwBuild136_eta]
    right_inv := fun ⟨r, j, hi⟩ => by
      have hlt136 : r.val + (c + carryT l * j.val) * N_HTX l < 2 ^ 136 :=
        lt_of_lt_of_le (slab_lt r.isLt hc j.isLt) (carry_cap_le l)
      dsimp only
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · apply Fin.ext; dsimp only
        rw [hWotsX136_hwBuild136, Nat.mod_eq_of_lt hlt136, slab_mod r.isLt]
      · apply Fin.ext; dsimp only
        rw [hWotsX136_hwBuild136, Nat.mod_eq_of_lt hlt136, slab_div r.isLt, slab_hit hc]
      · exact hi_hwBuild136 hi _
  }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, card_bitVec_any]
  ring

theorem card_decodeRef_some (l : Nat) :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeRef E l a).isSome)).card =
      WOTS_HIT_K * N_HTX l * 2 ^ 120 :=
  card_decodeTarget_some E l 0 (carryT_pos l)

/-- Total accepted answers over all digits: `474 · T_l · N_l · 2^120`. -/
theorem card_decodePair_some (l : Nat) :
    (Finset.univ.filter (fun a : BitVec 256 => (decodePair E l a).isSome)).card =
      WOTS_HIT_K * carryT l * N_HTX l * 2 ^ 120 := by
  have hmaps : ∀ a ∈ Finset.univ.filter (fun a : BitVec 256 => (decodePair E l a).isSome),
      (hWotsX136 a / N_HTX l) % carryT l ∈ Finset.range (carryT l) :=
    fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (carryT_pos l))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ c ∈ Finset.range (carryT l),
      (Finset.filter (fun a => (hWotsX136 a / N_HTX l) % carryT l = c)
        (Finset.univ.filter (fun a : BitVec 256 => (decodePair E l a).isSome))).card =
      WOTS_HIT_K * N_HTX l * 2 ^ 120 := by
    intro c hc
    have hclt : c < carryT l := Finset.mem_range.mp hc
    rw [← card_decodeTarget_some E l c hclt]
    apply congrArg Finset.card; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨⟨v, c'⟩, hvc⟩, hmod⟩
      have hc' : c' = c := (((decodePair_some_iff E l a v c').mp hvc).2.2.2.2).symm.trans hmod
      exact ⟨v, (decodeTarget_some_iff E l c a v).mpr (hc' ▸ hvc)⟩
    · rintro ⟨v, hv⟩
      have hvc := (decodeTarget_some_iff E l c a v).mp hv
      exact ⟨⟨(v, c), hvc⟩, ((decodePair_some_iff E l a v c).mp hvc).2.2.2.2⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- **Fixed pair hit** (`474/2¹³⁶`): `decodeTarget E l c x = some v` w.p. `≤ 474/2¹³⁶` for uniform `x`. -/
theorem probEvent_uniform_decodeTarget_le (l c : Nat) (v : WotsDigits) :
    Pr[fun x : BitVec 256 => decodeTarget E l c x = some v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      fr WOTS_HIT_K (2 ^ 136) := by
  let M : Nat := carryT l * N_HTX l
  let r : Nat := rankOf E l v + c * N_HTX l
  have hM_pos : 0 < M := Nat.mul_pos (carryT_pos l) (carry_nHtx_pos l)
  have hcap : WOTS_HIT_K * M ≤ 2 ^ 136 := by
    have h := carry_cap_le l
    dsimp only [M]; rw [← Nat.mul_assoc]; exact h
  refine (probEvent_uniform_toNat_le 256
    (fun n => n % 2 ^ 136 < WOTS_HIT_K * M ∧ n % 2 ^ 136 % M = r) _ ?_).trans ?_
  · intro x hx
    obtain ⟨hv, hc, hlt, hmod, hcy⟩ :=
      (decodePair_some_iff E l x v c).mp ((decodeTarget_some_iff E l c x v).mp hx)
    have hx136 : hWotsX136 x = x.toNat % 2 ^ 136 := by
      simp [hWotsX136]
    rw [hx136] at hlt hmod hcy
    refine ⟨by simpa [M, Nat.mul_assoc] using hlt, ?_⟩
    set y := x.toNat % 2 ^ 136
    have hdiv_mod : y = M * ((y / N_HTX l) / carryT l) +
        (y % N_HTX l + ((y / N_HTX l) % carryT l) * N_HTX l) := by
      have h1' := (Nat.div_add_mod y (N_HTX l)).symm
      have h2' := (Nat.div_add_mod (y / N_HTX l) (carryT l)).symm
      dsimp only [M]
      calc y = N_HTX l * (y / N_HTX l) + y % N_HTX l := h1'
        _ = N_HTX l * (carryT l * ((y / N_HTX l) / carryT l) + (y / N_HTX l) % carryT l) +
              y % N_HTX l := by rw [← h2']
        _ = carryT l * N_HTX l * ((y / N_HTX l) / carryT l) +
              (y % N_HTX l + ((y / N_HTX l) % carryT l) * N_HTX l) := by ring
    have hltM : y % N_HTX l + ((y / N_HTX l) % carryT l) * N_HTX l < M := by
      have ha : y % N_HTX l < N_HTX l := Nat.mod_lt _ (carry_nHtx_pos l)
      have hb : (y / N_HTX l) % carryT l < carryT l := Nat.mod_lt _ (carryT_pos l)
      have hm : N_HTX l + ((y / N_HTX l) % carryT l) * N_HTX l ≤ M := by
        dsimp only [M]
        calc N_HTX l + ((y / N_HTX l) % carryT l) * N_HTX l
            = (((y / N_HTX l) % carryT l) + 1) * N_HTX l := by ring
          _ ≤ carryT l * N_HTX l := Nat.mul_le_mul_right _ hb
      omega
    conv_lhs => rw [hdiv_mod]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hltM, hmod, hcy]
  · have h256 : (2 : Nat) ^ 256 = 2 ^ 136 * 2 ^ 120 := by rw [← pow_add]
    have hc := card_range_mul_filter (2 ^ 136) (fun y => y < WOTS_HIT_K * M ∧ y % M = r)
      (fun _ => True) (2 ^ 120)
    rw [← h256, card_true] at hc
    have hwin : ((Finset.range (2 ^ 136)).filter
        (fun y => y < WOTS_HIT_K * M ∧ y % M = r)).card ≤ WOTS_HIT_K := by
      by_cases hb : r < M
      · exact (HitMult.card_mod_window hb hcap).le
      · have : (Finset.range (2 ^ 136)).filter
            (fun y => y < WOTS_HIT_K * M ∧ y % M = r) = ∅ := by
          apply Finset.filter_false_of_mem
          intro y _ ⟨_, hy⟩
          exact hb (hy ▸ Nat.mod_lt _ hM_pos)
        rw [this]; exact Nat.zero_le _
    have hcard : ((Finset.range (2 ^ 256)).filter
        (fun n => n % 2 ^ 136 < WOTS_HIT_K * M ∧ n % 2 ^ 136 % M = r)).card ≤
        WOTS_HIT_K * 2 ^ 120 := by
      have heq : ((Finset.range (2 ^ 256)).filter
          (fun n => n % 2 ^ 136 < WOTS_HIT_K * M ∧ n % 2 ^ 136 % M = r)).card =
          ((Finset.range (2 ^ 136)).filter
            (fun y => y < WOTS_HIT_K * M ∧ y % M = r)).card * 2 ^ 120 := by
        simpa only [and_true] using hc
      rw [heq]; exact Nat.mul_le_mul_right _ hwin
    refine (fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right (2 ^ 256) hcard)).trans ?_
    apply fr_le_fr (by positivity) (by positivity)
    rw [h256]; ring_nf; exact le_rfl

end Ranked

/-! ### 7. The digit shift (independent of the ranking) -/

/-- On the slab, `r + (d + T·j)·N ↦ r + ((d + δ) mod T + T·j)·N`; the identity elsewhere. -/
def carryShiftX (l δ x : Nat) : Nat :=
  if x < WOTS_HIT_K * carryT l * N_HTX l then
    x % N_HTX l + (((x / N_HTX l) % carryT l + δ) % carryT l + carryT l * ((x / N_HTX l) / carryT l)) * N_HTX l
  else x

theorem carryShiftX_of_lt {l δ x : Nat} (hx : x < WOTS_HIT_K * carryT l * N_HTX l) :
    carryShiftX l δ x = x % N_HTX l +
      (((x / N_HTX l) % carryT l + δ) % carryT l + carryT l * ((x / N_HTX l) / carryT l)) * N_HTX l := by
  rw [carryShiftX, if_pos hx]

theorem carryShiftX_of_not_lt {l δ x : Nat} (hx : ¬ x < WOTS_HIT_K * carryT l * N_HTX l) :
    carryShiftX l δ x = x := by
  rw [carryShiftX, if_neg hx]

theorem carryShiftX_lt_cap {l δ x : Nat} (hx : x < WOTS_HIT_K * carryT l * N_HTX l) :
    carryShiftX l δ x < WOTS_HIT_K * carryT l * N_HTX l := by
  rw [carryShiftX_of_lt hx]
  exact slab_lt (Nat.mod_lt _ (carry_nHtx_pos l)) (Nat.mod_lt _ (carryT_pos l)) (slab_hit_lt hx)

theorem carryShiftX_lt_cap_iff {l δ x : Nat} :
    carryShiftX l δ x < WOTS_HIT_K * carryT l * N_HTX l ↔ x < WOTS_HIT_K * carryT l * N_HTX l := by
  constructor
  · intro h
    by_contra hx
    rw [carryShiftX_of_not_lt hx] at h
    exact hx h
  · exact carryShiftX_lt_cap

theorem carryShiftX_lt136 {l δ x : Nat} (hx : x < 2 ^ 136) : carryShiftX l δ x < 2 ^ 136 := by
  by_cases hc : x < WOTS_HIT_K * carryT l * N_HTX l
  · exact lt_of_lt_of_le (carryShiftX_lt_cap hc) (carry_cap_le l)
  · rw [carryShiftX_of_not_lt hc]; exact hx

theorem carryShiftX_mod {l δ x : Nat} (hx : x < WOTS_HIT_K * carryT l * N_HTX l) :
    carryShiftX l δ x % N_HTX l = x % N_HTX l := by
  rw [carryShiftX_of_lt hx, slab_mod (Nat.mod_lt _ (carry_nHtx_pos l))]

theorem carryShiftX_div {l δ x : Nat} (hx : x < WOTS_HIT_K * carryT l * N_HTX l) :
    carryShiftX l δ x / N_HTX l =
      ((x / N_HTX l) % carryT l + δ) % carryT l + carryT l * ((x / N_HTX l) / carryT l) := by
  rw [carryShiftX_of_lt hx, slab_div (Nat.mod_lt _ (carry_nHtx_pos l))]

theorem carryShiftX_digit {l δ x : Nat} (hx : x < WOTS_HIT_K * carryT l * N_HTX l) :
    (carryShiftX l δ x / N_HTX l) % carryT l = ((x / N_HTX l) % carryT l + δ) % carryT l := by
  rw [carryShiftX_div hx, slab_digit (Nat.mod_lt _ (carryT_pos l))]

theorem carryShiftX_hit {l δ x : Nat} (hx : x < WOTS_HIT_K * carryT l * N_HTX l) :
    (carryShiftX l δ x / N_HTX l) / carryT l = (x / N_HTX l) / carryT l := by
  rw [carryShiftX_div hx, slab_hit (Nat.mod_lt _ (carryT_pos l))]

theorem digit_comp {T a d e : Nat} (ha : a < T) (hde : (d + e) % T = 0) : ((a + d) % T + e) % T = a := by
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, hde, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ha]

theorem shift_inv_dvd {T d : Nat} (hT : 0 < T) : (d + (T - d % T)) % T = 0 := by
  have hdlt : d % T < T := Nat.mod_lt _ hT
  have hdm := Nat.div_add_mod d T
  have heq : d + (T - d % T) = T * (d / T + 1) := by
    have : T * (d / T + 1) = T * (d / T) + T := by ring
    omega
  rw [heq, Nat.mul_mod_right]

theorem carryShiftX_comp {l d e x : Nat} (hde : (d + e) % carryT l = 0) :
    carryShiftX l e (carryShiftX l d x) = x := by
  by_cases hx : x < WOTS_HIT_K * carryT l * N_HTX l
  · have hx' := carryShiftX_lt_cap (δ := d) hx
    rw [carryShiftX_of_lt hx', carryShiftX_mod hx, carryShiftX_digit hx, carryShiftX_hit hx,
      digit_comp (Nat.mod_lt _ (carryT_pos l)) hde]
    exact slab_eta x
  · rw [carryShiftX_of_not_lt hx, carryShiftX_of_not_lt hx]

def carryShiftFn (l δ : Nat) (y : BitVec 256) : BitVec 256 :=
  hwBuild136 (y.extractLsb' 136 120) (carryShiftX l δ (hWotsX136 y))

theorem carryShiftFn_comp {l d e : Nat} (hde : (d + e) % carryT l = 0) (y : BitVec 256) :
    carryShiftFn l e (carryShiftFn l d y) = y := by
  unfold carryShiftFn
  rw [hi_hwBuild136, hWotsX136_hwBuild136, Nat.mod_eq_of_lt (carryShiftX_lt136 (hWotsX136_lt y)),
    carryShiftX_comp hde, hwBuild136_eta]

/-- Bijection of `BitVec 256` adding `c` to the digit (mod `T_l`) inside the accepted slab, keeping the rank,
    the hit index and the top 120 bits, and fixing every answer outside the slab. -/
def carryShift (l c : Nat) : BitVec 256 ≃ BitVec 256 where
  toFun := carryShiftFn l c
  invFun := carryShiftFn l (carryT l - c % carryT l)
  left_inv y := carryShiftFn_comp (shift_inv_dvd (carryT_pos l)) y
  right_inv y := carryShiftFn_comp (d := carryT l - c % carryT l) (e := c)
    (by rw [Nat.add_comm]; exact shift_inv_dvd (carryT_pos l)) y

theorem carryShift_apply (l c : Nat) (y : BitVec 256) : carryShift l c y = carryShiftFn l c y := rfl

theorem carryShift_symm_apply (l c : Nat) (y : BitVec 256) :
    (carryShift l c).symm y = carryShiftFn l (carryT l - c % carryT l) y := rfl

theorem hWotsX136_carryShift (l c : Nat) (y : BitVec 256) :
    hWotsX136 (carryShift l c y) = carryShiftX l c (hWotsX136 y) := by
  rw [carryShift_apply, carryShiftFn, hWotsX136_hwBuild136,
    Nat.mod_eq_of_lt (carryShiftX_lt136 (hWotsX136_lt y))]

/-- The shift keeps the top 120 bits. -/
theorem carryShift_hi (l c : Nat) (y : BitVec 256) :
    (carryShift l c y).extractLsb' 136 120 = y.extractLsb' 136 120 := by
  rw [carryShift_apply, carryShiftFn, hi_hwBuild136]

/-- Outside the accepted slab the shift is the identity. -/
theorem carryShift_of_not_lt {l c : Nat} {y : BitVec 256}
    (hy : ¬ hWotsX136 y < WOTS_HIT_K * carryT l * N_HTX l) : carryShift l c y = y := by
  rw [carryShift_apply, carryShiftFn, carryShiftX_of_not_lt hy, hwBuild136_eta]

/-- Inside the slab the shift keeps the rank `x mod N_l` and the hit index `(x / N_l) / T_l` and adds `c` to
    the digit `(x / N_l) mod T_l` modulo `T_l`; it maps the slab to itself. -/
theorem carryShift_coords {l c : Nat} {y : BitVec 256}
    (hy : hWotsX136 y < WOTS_HIT_K * carryT l * N_HTX l) :
    hWotsX136 (carryShift l c y) < WOTS_HIT_K * carryT l * N_HTX l ∧
    hWotsX136 (carryShift l c y) % N_HTX l = hWotsX136 y % N_HTX l ∧
    (hWotsX136 (carryShift l c y) / N_HTX l) % carryT l =
      ((hWotsX136 y / N_HTX l) % carryT l + c) % carryT l ∧
    (hWotsX136 (carryShift l c y) / N_HTX l) / carryT l = (hWotsX136 y / N_HTX l) / carryT l := by
  rw [hWotsX136_carryShift]
  exact ⟨carryShiftX_lt_cap hy, carryShiftX_mod hy, carryShiftX_digit hy, carryShiftX_hit hy⟩

section RankedShift

variable (E : WotsRanking)

theorem decodePair_carryShift_some {l c : Nat} {y : BitVec 256} {v : WotsDigits} {d : Nat}
    (h : decodePair E l y = some (v, d)) :
    decodePair E l (carryShift l c y) = some (v, (d + c) % carryT l) := by
  obtain ⟨hv, _, hlt, hmod, hcy⟩ := (decodePair_some_iff E l y v d).mp h
  rw [decodePair_some_iff, hWotsX136_carryShift]
  refine ⟨hv, Nat.mod_lt _ (carryT_pos l), carryShiftX_lt_cap hlt, ?_, ?_⟩
  · rw [carryShiftX_mod hlt, hmod]
  · rw [carryShiftX_digit hlt, hcy]

/-- Rejection is preserved in both directions. -/
theorem decodePair_carryShift_eq_none_iff (l c : Nat) (y : BitVec 256) :
    decodePair E l (carryShift l c y) = none ↔ decodePair E l y = none := by
  rw [decodePair_eq_none_iff, decodePair_eq_none_iff, hWotsX136_carryShift]
  exact not_congr carryShiftX_lt_cap_iff

/-- The shift keeps the decoded word and adds `c` to the decoded digit modulo `T_l`. -/
theorem decodePair_carryShift (l c : Nat) (y : BitVec 256) :
    decodePair E l (carryShift l c y) =
      (decodePair E l y).map (fun p => (p.1, (p.2 + c) % carryT l)) := by
  cases h : decodePair E l y with
  | none => exact (decodePair_carryShift_eq_none_iff E l c y).mpr h
  | some p =>
    obtain ⟨v, d⟩ := p
    exact decodePair_carryShift_some E h

/-- **Simulation**: the target-`c` decoder on the shifted answer is the reference decoder on the answer. -/
theorem decodeTarget_carryShift {l c : Nat} (hc : c < carryT l) (y : BitVec 256) :
    decodeTarget E l c (carryShift l c y) = decodeRef E l y := by
  rw [decodeRef_apply]
  cases h : decodePair E l y with
  | none =>
    rw [decodeTarget_of_none E ((decodePair_carryShift_eq_none_iff E l c y).mpr h),
      decodeTarget_of_none E h]
  | some p =>
    obtain ⟨v, d⟩ := p
    have hd : d < carryT l := decodePair_digit_lt E h
    rw [decodeTarget_of_some E (decodePair_carryShift_some E (c := c) h), decodeTarget_of_some E h]
    have hiff : (d + c) % carryT l = c ↔ d = 0 := by
      constructor
      · intro h1
        by_cases hsum : d + c < carryT l
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · rw [show d + c = (d + c - carryT l) + carryT l by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show d + c - carryT l < carryT l by omega)] at h1
          omega
      · intro h0; rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hc]
    by_cases h0 : d = 0
    · rw [if_pos (hiff.mpr h0), if_pos h0]
    · rw [if_neg (fun h1 => h0 (hiff.mp h1)), if_neg h0]

/-- Rejection by the target-`c` test on the shifted answer is rejection by the reference test. -/
theorem decodeTarget_carryShift_eq_none_iff {l c : Nat} (hc : c < carryT l) (y : BitVec 256) :
    decodeTarget E l c (carryShift l c y) = none ↔ decodeRef E l y = none := by
  rw [decodeTarget_carryShift E hc]

theorem decodeRef_carryShift_symm {l c : Nat} (hc : c < carryT l) (z : BitVec 256) :
    decodeRef E l ((carryShift l c).symm z) = decodeTarget E l c z := by
  rw [← decodeTarget_carryShift E hc, Equiv.apply_symm_apply]

/-- **First success under the shift**: a search with the target-`c` decoder over shifted answers returns what
    the reference search over the original answers returns (same counter, same word). -/
theorem firstSome_carryShift {l c : Nat} (hc : c < carryT l) :
    ∀ (k : Nat) (raw : Fin k → BitVec 256),
      firstSome (decodeTarget E l c) k (fun i => carryShift l c (raw i)) =
        firstSome (decodeRef E l) k raw := by
  intro k
  induction k with
  | zero => intro raw; simp [firstSome]
  | succ k ih =>
    intro raw
    simp only [firstSome, decodeTarget_carryShift E hc]
    cases decodeRef E l (raw 0) with
    | some v => rfl
    | none => rw [ih (fun i => raw i.succ)]

theorem inSearchPrefix_carryShift {l c : Nat} (hc : c < carryT l) (k : Nat)
    (raw : Fin k → BitVec 256) (j : Nat) :
    inSearchPrefix (decodeTarget E l c) k (fun i => carryShift l c (raw i)) j ↔
      inSearchPrefix (decodeRef E l) k raw j := by
  unfold inSearchPrefix
  simp only [decodeTarget_carryShift E hc]

end RankedShift

end ShrincsGolfCandidate.Carry1

open ShrincsGolfCandidate.Carry1 in
#print axioms carryT_zero
open ShrincsGolfCandidate.Carry1 in
#print axioms carryT_one
open ShrincsGolfCandidate.Carry1 in
#print axioms carryT_two
open ShrincsGolfCandidate.Carry1 in
#print axioms carryT_three
open ShrincsGolfCandidate.Carry1 in
#print axioms carry_cap_le
open ShrincsGolfCandidate.Carry1 in
#print axioms wotsRankingOfCard
open ShrincsGolfCandidate.Carry1 in
#print axioms decodePair_some_iff
open ShrincsGolfCandidate.Carry1 in
#print axioms decodePair_allOnes
open ShrincsGolfCandidate.Carry1 in
#print axioms card_decodePair_eq_some
open ShrincsGolfCandidate.Carry1 in
#print axioms card_decodeTarget_eq_some
open ShrincsGolfCandidate.Carry1 in
#print axioms card_decodeTarget_some
open ShrincsGolfCandidate.Carry1 in
#print axioms card_decodePair_some
open ShrincsGolfCandidate.Carry1 in
#print axioms probEvent_uniform_decodeTarget_le
open ShrincsGolfCandidate.Carry1 in
#print axioms carryShift_of_not_lt
open ShrincsGolfCandidate.Carry1 in
#print axioms carryShift_coords
open ShrincsGolfCandidate.Carry1 in
#print axioms decodePair_carryShift
open ShrincsGolfCandidate.Carry1 in
#print axioms decodeTarget_carryShift
open ShrincsGolfCandidate.Carry1 in
#print axioms decodeTarget_carryShift_eq_none_iff
open ShrincsGolfCandidate.Carry1 in
#print axioms firstSome_carryShift
open ShrincsGolfCandidate.Carry1 in
#print axioms inSearchPrefix_carryShift
