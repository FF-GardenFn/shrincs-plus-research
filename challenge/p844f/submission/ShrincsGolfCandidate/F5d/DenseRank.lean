import ShrincsGolfCandidate.F5_2871.Digits

/-!
# F5d · dense layer labels: ranking of fixed-sum digit tuples

Derived from submission ecd2db1d's file of the same name (Apache 2.0), which is FF-GardenFn's file (submissions
8e750bc8 and c25fe452) ported to the tree of submission ecf9306b.

For a layer `l` the valid digit tuples are the `d : Fin L → Nat` with every `d c < w` and `∑ d = s`
(`L = htL l`, `w = htW l`, `s = htTargetSum l`); there are `layerCount l` of them
(`card_tuples_sum_eq_layerCount`). This file ranks them in one fixed order: with `a = L / 2`, `b = L - a`,
tuples are sorted by the key `(d[0] + … + d[a-1], d[0], …, d[L-1])` (the left-half sum first, then the left
half and the right half in lexicographic order).

* `cnt w i j`: the number of tuples in `(Fin w)^i` with sum `j`, computed row by row (`cntRow`);
  `cnt_zero`, `cnt_succ` give its recursion `n (i+1) j = Σ_{d < w, d ≤ j} n i (j - d)`, `cnt_eq_card` the
  counting theorem.
* `splitPrefix l u` (`H u`): the number of valid tuples whose left-half sum is at most `u`;
  `splitPrefix_hi` ties `H u₁` to `layerCount` through `card_tuples_sum_eq_layerCount`.
  `splitBefore l u` is `H (u - 1)` with the convention `H (u₀ - 1) = 0`.
* `unrank l r`, `rankOf l d`: the unranking algorithm (split search, division, digit-by-digit halves with
  the last digit of a half equal to its remaining sum) and its inverse.

Everything is proved generically in `(w, a, b, s)`; the four layers are instances. No tuple is enumerated
and no table is evaluated by the kernel.

Changed from submission ecd2db1d: prove count reflection by complementing each digit in the fixed-sum fiber.
-/

namespace ShrincsGolfCandidate.F5d

open BigOperators
open ShrincsGolfCandidate.F5_2871.Digits

/-! ### The count table -/

/-- Entry `j` of an array of counts, `0` outside the array. -/
def rowGet (row : Array Nat) (j : Nat) : Nat :=
  if h : j < row.size then row[j] else 0

/-- Row `i` of the count table for digits `< w`: entries `j = 0 .. i * (w - 1)` (one array per row,
so that evaluation is linear in the table). -/
def cntRow (w : Nat) : Nat → Array Nat
  | 0 => #[1]
  | i + 1 =>
    let prev := cntRow w i
    Array.ofFn (n := (i + 1) * (w - 1) + 1) fun j =>
      ∑ d ∈ Finset.range w, if d ≤ j.val then rowGet prev (j.val - d) else 0

/-- `cnt w i j`: the number of tuples in `(Fin w)^i` with sum `j` (`cnt_eq_card`); `n i j` above. -/
def cnt (w i j : Nat) : Nat := rowGet (cntRow w i) j

/-! ### Prefix sums and the linear search -/

/-- `psum f n = f 0 + … + f (n - 1)`. -/
def psum (f : Nat → Nat) (n : Nat) : Nat :=
  ∑ e ∈ Finset.range n, f e

/-- Linear search from index `d` (fuel `k`): subtract `f d` from the rank until the rank is below it;
returns the index reached and the remaining rank. -/
def scan (f : Nat → Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, d, r => (d, r)
  | k + 1, d, r => if r < f d then (d, r) else scan f k (d + 1) (r - f d)

/-! ### One half: lexicographic order among tuples of a given length and sum

The algorithm is written over a count function `N` (`N m t` = number of tuples of length `m` and sum
`t`); the theorems take `N = cnt w`. -/

/-- The number of completions when the next digit is `e`: `N m (t - e)` if `e ≤ t`, else `0`. -/
def digitTerm (N : Nat → Nat → Nat) (m t e : Nat) : Nat :=
  if e ≤ t then N m (t - e) else 0

/-- Unrank `r` among the tuples of length `m`, digits `< w`, sum `t`, in lexicographic order with the
first digit most significant. Digits are tried in ascending order (`scan`); the last digit is the
remaining sum. -/
def halfUnrank (N : Nat → Nat → Nat) (w : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | 1, t, _ => [t]
  | m + 2, t, r =>
    let p := scan (digitTerm N (m + 1) t) w 0 r
    p.1 :: halfUnrank N w (m + 1) (t - p.1) p.2

/-- Lexicographic rank of a tuple among the tuples of its length and sum. -/
def halfRank (N : Nat → Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: rest => psum (digitTerm N rest.length (x + rest.sum)) x + halfRank N rest

/-! ### Two halves: the split by the left-half sum -/

/-- Number of tuples (left half of length `a`, right half of length `b`, total sum `s`) whose left-half
sum is exactly `j`. -/
def splitTerm (N : Nat → Nat → Nat) (a b s j : Nat) : Nat :=
  if j ≤ s then N a j * N b (s - j) else 0

/-- The tuple at rank `r` inside the block of left-half sum `u`: the left rank is `r / N b (s - u)`,
the right rank `r % N b (s - u)`. -/
def unrankAt (N : Nat → Nat → Nat) (w a b s u r : Nat) : List Nat :=
  halfUnrank N w a u (r / N b (s - u)) ++ halfUnrank N w b (s - u) (r % N b (s - u))

/-- The unranking: the first left sum `u ≥ u₀ = s - b (w - 1)` whose block contains `r`
(`scan` from `u₀`), then `unrankAt` with the rank inside the block. -/
def unrankWith (N : Nat → Nat → Nat) (w a b s r : Nat) : List Nat :=
  let p := scan (splitTerm N a b s) (s + 1 - (s - b * (w - 1))) (s - b * (w - 1)) r
  unrankAt N w a b s p.1 p.2

/-- The inverse: block start, then left rank times the right count, plus the right rank. -/
def rankWith (N : Nat → Nat → Nat) (a b s : Nat) (ds : List Nat) : Nat :=
  psum (splitTerm N a b s) (ds.take a).sum +
    (halfRank N (ds.take a) * N b (s - (ds.take a).sum) + halfRank N (ds.drop a))

/-! ### The four layers -/

/-- Left-half length `a = L / 2` (11, 11, 10, 10). -/
def denseA (l : Fin 4) : Nat := htL l / 2

/-- Right-half length `b = L - a` (12, 11, 11, 10). -/
def denseB (l : Fin 4) : Nat := htL l - denseA l

/-- `u₀ = max 0 (s - b (w - 1))`, the least feasible left-half sum (depends on the target sum; values in
`DenseRankSteps.splitLo_values`). -/
def splitLo (l : Fin 4) : Nat := htTargetSum l - denseB l * (htW l - 1)

/-- `u₁ = min s (a (w - 1))`, the greatest feasible left-half sum (385, 462, 510, 680). -/
def splitHi (l : Fin 4) : Nat := min (htTargetSum l) (denseA l * (htW l - 1))

/-- `H (u - 1)`, with `H (u₀ - 1) = 0`: the number of valid tuples of layer `l` whose
left-half sum is below `u`. -/
def splitBefore (l : Fin 4) (u : Nat) : Nat :=
  psum (splitTerm (cnt (htW l)) (denseA l) (denseB l) (htTargetSum l)) u

/-- `H u`: the number of valid tuples of layer `l` whose left-half sum is at most `u`. -/
def splitPrefix (l : Fin 4) (u : Nat) : Nat :=
  psum (splitTerm (cnt (htW l)) (denseA l) (denseB l) (htTargetSum l)) (u + 1)

/-- The digits of rank `r` of layer `l`, as a list of length `htL l` (meaningful for `r < layerCount l`). -/
def unrankList (l : Fin 4) (r : Nat) : List Nat :=
  unrankWith (cnt (htW l)) (htW l) (denseA l) (denseB l) (htTargetSum l) r

/-- The digit tuple of rank `r` of layer `l`; chain `c` receives `d[c]`. Total; meaningful for
`r < layerCount l`. -/
def unrank (l : Fin 4) (r : Nat) : Fin (htL l) → Nat :=
  fun c => (unrankList l r).getD c.val 0

/-- The rank of a digit tuple of layer `l` (meaningful for valid tuples). -/
def rankOf (l : Fin 4) (d : Fin (htL l) → Nat) : Nat :=
  rankWith (cnt (htW l)) (denseA l) (denseB l) (htTargetSum l) (List.ofFn d)

/-! ### Values of the layer constants -/

theorem denseA_values :
    denseA ⟨0, by decide⟩ = 11 ∧ denseA ⟨1, by decide⟩ = 11 ∧
    denseA ⟨2, by decide⟩ = 10 ∧ denseA ⟨3, by decide⟩ = 10 := by decide

theorem denseB_values :
    denseB ⟨0, by decide⟩ = 12 ∧ denseB ⟨1, by decide⟩ = 11 ∧
    denseB ⟨2, by decide⟩ = 11 ∧ denseB ⟨3, by decide⟩ = 10 := by decide

theorem splitHi_values :
    splitHi ⟨0, by decide⟩ = 385 ∧ splitHi ⟨1, by decide⟩ = 462 ∧
    splitHi ⟨2, by decide⟩ = 510 ∧ splitHi ⟨3, by decide⟩ = 680 := by decide

theorem denseA_add_denseB (l : Fin 4) : denseA l + denseB l = htL l := by
  unfold denseB denseA; omega

theorem denseA_le_denseB (l : Fin 4) : denseA l ≤ denseB l := by
  unfold denseB denseA; omega

/-! ### The count table: shape, recursion, counting theorem -/

theorem rowGet_ofFn {n : Nat} (f : Fin n → Nat) {j : Nat} (hj : j < n) :
    rowGet (Array.ofFn f) j = f ⟨j, hj⟩ := by
  unfold rowGet
  rw [dif_pos (by rw [Array.size_ofFn]; exact hj), Array.getElem_ofFn]

theorem cntRow_size (w i : Nat) : (cntRow w i).size = i * (w - 1) + 1 := by
  rcases i with _ | i <;> simp [cntRow]

/-- Counts vanish above the largest possible sum `i * (w - 1)`. -/
theorem cnt_eq_zero_of_lt {w i j : Nat} (h : i * (w - 1) < j) : cnt w i j = 0 := by
  unfold cnt rowGet
  rw [dif_neg (by rw [cntRow_size]; omega)]

theorem cnt_zero (w j : Nat) : cnt w 0 j = if j = 0 then 1 else 0 := by
  rcases j with _ | j <;> simp [cnt, rowGet, cntRow]

/-- The recursion: `n (i+1) j = Σ_{d < w, d ≤ j} n i (j - d)`. -/
theorem cnt_succ (w i j : Nat) :
    cnt w (i + 1) j = ∑ d ∈ Finset.range w, if d ≤ j then cnt w i (j - d) else 0 := by
  by_cases hj : j < (i + 1) * (w - 1) + 1
  · exact rowGet_ofFn (n := (i + 1) * (w - 1) + 1) (fun j =>
      ∑ d ∈ Finset.range w, if d ≤ j.val then rowGet (cntRow w i) (j.val - d) else 0) hj
  · rw [cnt_eq_zero_of_lt (w := w) (i := i + 1) (j := j) (by omega)]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    have hdw : d < w := Finset.mem_range.mp hd
    split
    · have hmul : (i + 1) * (w - 1) = i * (w - 1) + (w - 1) := Nat.succ_mul i (w - 1)
      exact cnt_eq_zero_of_lt (w := w) (i := i) (j := j - d) (by omega)
    · rfl

theorem cnt_one (w t : Nat) : cnt w 1 t = if t < w then 1 else 0 := by
  rw [cnt_succ]
  have h : ∀ d ∈ Finset.range w, (if d ≤ t then cnt w 0 (t - d) else 0) = if d = t then 1 else 0 := by
    intro d _
    rw [cnt_zero]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  by_cases ht : t < w
  · rw [if_pos (Finset.mem_range.mpr ht), if_pos ht]
  · rw [if_neg (fun hm => ht (Finset.mem_range.mp hm)), if_neg ht]

/-- The counting theorem: `cnt w k s` is the number of tuples in `(Fin w)^k` with sum `s`. -/
theorem cnt_eq_card (w : Nat) : ∀ (k s : Nat),
    cnt w k s = (Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) = s)).card
  | 0, s => by
    rw [cnt_zero]
    by_cases hs : s = 0
    · subst hs
      rw [if_pos rfl]
      simp
    · rw [if_neg hs]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _
      rw [Fin.sum_univ_zero]
      exact fun h => hs h.symm
  | k + 1, s => by
    -- decomposition by the last coordinate (as in `ShrincsGolfCandidate.F5_2871.Digits`, `polyUnitZ_pow_coeff`)
    have hbi :
        (Finset.univ.filter (fun f : Fin (k + 1) → Fin w => (∑ i : Fin (k + 1), (f i).val) = s)).card =
        ∑ d : Fin w,
          (Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) + d.val = s)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun f _ => ⟨f (Fin.last k), fun i => f i.castSucc⟩)
        (fun f hf => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hf ⊢
          simpa [Fin.sum_univ_castSucc] using hf)
        (fun f₁ _ f₂ _ h => by
          have hlast : f₁ (Fin.last k) = f₂ (Fin.last k) := congrArg Sigma.fst h
          have hinit : (fun i : Fin k => f₁ i.castSucc) = (fun i : Fin k => f₂ i.castSucc) :=
            eq_of_heq (Sigma.mk.inj h).2
          funext i
          refine Fin.lastCases hlast (fun j => congrFun hinit j) i)
        (fun p hp => by
          refine ⟨Fin.snoc p.2 p.1, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp ⊢
            simpa [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using hp
          · refine Sigma.ext (by simp [Fin.snoc_last]) (heq_of_eq (funext fun i => by simp [Fin.snoc_castSucc])))
    rw [hbi, cnt_succ, ← Fin.sum_univ_eq_sum_range (fun d => if d ≤ s then cnt w k (s - d) else 0) w]
    apply Finset.sum_congr rfl
    intro d _
    show (if d.val ≤ s then cnt w k (s - d.val) else 0) = _
    by_cases hds : d.val ≤ s
    · rw [if_pos hds, cnt_eq_card w k (s - d.val)]
      congr 1
      apply Finset.filter_congr
      intro f _
      omega
    · rw [if_neg hds]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _
      omega

/-- Reflecting every digit about the top digit reverses the sum within its support. -/
theorem cnt_reflect (w i j : Nat) (hj : j ≤ i * (w - 1)) :
    cnt w i j = cnt w i (i * (w - 1) - j) := by
  let flip (f : Fin i → Fin w) (k : Fin i) : Fin w :=
    ⟨w - 1 - (f k).val, by have := (f k).isLt; omega⟩
  have inv (f : Fin i → Fin w) : flip (flip f) = f := by
    funext k
    apply Fin.ext
    change w - 1 - (w - 1 - (f k).val) = (f k).val
    have := (f k).isLt
    omega
  have total (f : Fin i → Fin w) :
      (∑ k, (flip f k).val) + (∑ k, (f k).val) = i * (w - 1) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _k : Fin i, (w - 1) := by
        apply Finset.sum_congr rfl
        intro k _
        change w - 1 - (f k).val + (f k).val = w - 1
        have := (f k).isLt
        omega
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [cnt_eq_card]
  apply Finset.card_bij (fun f _ => flip f)
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    have := total f
    omega
  · intro f _ g _ he
    exact (inv f).symm.trans ((congrArg flip he).trans (inv g))
  · intro g hg
    refine ⟨flip g, ?_, inv g⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    have := total g
    omega

/-- Convolution: splitting a tuple into lengths `a` and `b`. -/
theorem cnt_add (w a : Nat) : ∀ b s,
    cnt w (a + b) s = ∑ j ∈ Finset.range (s + 1), cnt w a j * cnt w b (s - j) := by
  intro b
  induction b with
  | zero =>
    intro s
    rw [Nat.add_zero, Finset.sum_eq_single s]
    · rw [Nat.sub_self, cnt_zero, if_pos rfl, Nat.mul_one]
    · intro x hx hne
      have hxs : x < s + 1 := Finset.mem_range.mp hx
      rw [cnt_zero, if_neg (by omega), Nat.mul_zero]
    · intro h
      exact absurd (Finset.self_mem_range_succ s) h
  | succ b ih =>
    intro s
    rw [← Nat.add_assoc, cnt_succ]
    have h1 : ∀ d ∈ Finset.range w,
        (if d ≤ s then cnt w (a + b) (s - d) else 0) =
        ∑ j ∈ Finset.range (s + 1), cnt w a j * (if d ≤ s - j then cnt w b (s - j - d) else 0) := by
      intro d _
      by_cases hds : d ≤ s
      · rw [if_pos hds, ih (s - d)]
        conv_rhs => rw [show s + 1 = (s - d + 1) + d by omega, Finset.sum_range_add]
        have hzero : ∑ x ∈ Finset.range d, cnt w a (s - d + 1 + x) *
            (if d ≤ s - (s - d + 1 + x) then cnt w b (s - (s - d + 1 + x) - d) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hxd : x < d := Finset.mem_range.mp hx
          rw [if_neg (by omega), Nat.mul_zero]
        rw [hzero, Nat.add_zero]
        apply Finset.sum_congr rfl
        intro j hj
        have hjle : j < s - d + 1 := Finset.mem_range.mp hj
        rw [if_pos (by omega), show s - j - d = s - d - j by omega]
      · rw [if_neg hds]
        symm
        apply Finset.sum_eq_zero
        intro j _
        rw [if_neg (by omega), Nat.mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [cnt_succ, Finset.mul_sum]

/-- `cnt w i j ≤ w ^ i`. -/
theorem cnt_le_pow (w : Nat) : ∀ i j, cnt w i j ≤ w ^ i
  | 0, j => by
    rw [cnt_zero, Nat.pow_zero]
    split <;> omega
  | i + 1, j => by
    rw [cnt_succ, Nat.pow_succ]
    calc ∑ d ∈ Finset.range w, (if d ≤ j then cnt w i (j - d) else 0)
        ≤ ∑ _d ∈ Finset.range w, w ^ i := by
          apply Finset.sum_le_sum
          intro d _
          split
          · exact cnt_le_pow w i (j - d)
          · exact Nat.zero_le _
      _ = w ^ i * w := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]

/-- `cnt w (k + 1) s ≤ w ^ k`: the last digit is fixed by the others and the sum. -/
theorem cnt_succ_le_pow (w k s : Nat) : cnt w (k + 1) s ≤ w ^ k := by
  rw [cnt_eq_card]
  calc (Finset.univ.filter (fun f : Fin (k + 1) → Fin w => (∑ i : Fin (k + 1), (f i).val) = s)).card
      ≤ (Finset.univ : Finset (Fin k → Fin w)).card := by
        apply Finset.card_le_card_of_injOn
          (fun (f : Fin (k + 1) → Fin w) (i : Fin k) => f i.castSucc)
        · intro f _
          simp
        · intro f₁ hf₁ f₂ hf₂ h
          have hs₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).2
          have hs₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)).2
          have hinit : ∀ i : Fin k, f₁ i.castSucc = f₂ i.castSucc := fun i => congrFun h i
          rw [Fin.sum_univ_castSucc] at hs₁ hs₂
          have hsum : (∑ i : Fin k, (f₁ i.castSucc).val) = ∑ i : Fin k, (f₂ i.castSucc).val :=
            Finset.sum_congr rfl (fun i _ => by rw [hinit i])
          have hlast : f₁ (Fin.last k) = f₂ (Fin.last k) := Fin.ext (by omega)
          funext i
          exact Fin.lastCases hlast (fun j => hinit j) i
    _ = w ^ k := by simp

/-! ### Prefix sums and the search -/

theorem psum_zero (f : Nat → Nat) : psum f 0 = 0 := Finset.sum_range_zero f

theorem psum_succ (f : Nat → Nat) (d : Nat) : psum f (d + 1) = psum f d + f d :=
  Finset.sum_range_succ f d

theorem psum_mono (f : Nat → Nat) {d d' : Nat} (h : d ≤ d') : psum f d ≤ psum f d' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold psum
  rw [Finset.sum_range_add]
  exact Nat.le_add_right _ _

/-- A prefix sum is constant across a stretch where `f` vanishes. -/
theorem psum_eq_of_zero (f : Nat → Nat) {d D : Nat} (hdD : d ≤ D)
    (hz : ∀ e, d ≤ e → e < D → f e = 0) : psum f D = psum f d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdD
  have hz' : ∑ x ∈ Finset.range k, f (d + x) = 0 :=
    Finset.sum_eq_zero (fun x hx => hz (d + x) (Nat.le_add_right d x)
      (by have := Finset.mem_range.mp hx; omega))
  unfold psum
  rw [Finset.sum_range_add, hz', Nat.add_zero]

/-- The bracket `psum f i ≤ R < psum f (i + 1)` determines `i` (and the rank inside it). -/
theorem psum_unique (f : Nat → Nat) {i j r₁ r₂ : Nat} (h₁ : r₁ < f i) (h₂ : r₂ < f j)
    (h : psum f i + r₁ = psum f j + r₂) : i = j ∧ r₁ = r₂ := by
  have key : ∀ {i j r₁ r₂ : Nat}, r₁ < f i → psum f i + r₁ = psum f j + r₂ → ¬ i < j := by
    intro i j r₁ r₂ h₁ h hij
    have hs := psum_succ f i
    have hm := psum_mono f (show i + 1 ≤ j by omega)
    omega
  have hij : i = j := by
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hlt (key h₁ h)
    · exact heq
    · exact absurd hgt (key h₂ h.symm)
  subst hij
  exact ⟨rfl, by omega⟩

theorem scan_zero (f : Nat → Nat) (d r : Nat) : scan f 0 d r = (d, r) := rfl

/-- One probe of the search. -/
theorem scan_succ (f : Nat → Nat) (k d r : Nat) :
    scan f (k + 1) d r = if r < f d then (d, r) else scan f k (d + 1) (r - f d) := rfl

/-- The search from `d` with fuel `k = D - d` ends at the bracket of `psum f d + r`. -/
theorem scan_spec (f : Nat → Nat) (D : Nat) : ∀ k d r, d + k = D → psum f d + r < psum f D →
    d ≤ (scan f k d r).1 ∧ (scan f k d r).1 < D ∧ (scan f k d r).2 < f (scan f k d r).1 ∧
    psum f (scan f k d r).1 + (scan f k d r).2 = psum f d + r := by
  intro k
  induction k with
  | zero =>
    intro d r hdk hr
    have hdD : d = D := by omega
    subst hdD
    omega
  | succ k ih =>
    intro d r hdk hr
    by_cases hc : r < f d
    · rw [scan_succ, if_pos hc]
      exact ⟨Nat.le_refl d, show d < D by omega, hc, rfl⟩
    · rw [scan_succ, if_neg hc]
      have hstep : psum f (d + 1) + (r - f d) = psum f d + r := by rw [psum_succ]; omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (d + 1) (r - f d) (by omega) (by omega)
      exact ⟨by omega, h2, h3, by omega⟩

/-- The search result from a start where the prefix is `0`, given the bracket of `r`. -/
theorem scan_eq_of_bracket (f : Nat → Nat) {D k d₀ d r : Nat} (hk : d₀ + k = D)
    (h0 : psum f d₀ = 0) (hd : d < D) (h1 : psum f d ≤ r) (h2 : r < psum f (d + 1)) :
    scan f k d₀ r = (d, r - psum f d) := by
  have hmono := psum_mono f (show d + 1 ≤ D by omega)
  obtain ⟨_, _, hc, heq⟩ := scan_spec f D k d₀ r hk (by omega)
  rw [h0, Nat.zero_add] at heq
  have hs := psum_succ f d
  obtain ⟨h1', h2'⟩ := psum_unique f hc (show r - psum f d < f d by omega)
    (show psum f (scan f k d₀ r).1 + (scan f k d₀ r).2 = psum f d + (r - psum f d) by omega)
  exact Prod.ext h1' h2'

/-! ### One half -/

theorem digitTerm_of_le (N : Nat → Nat → Nat) {m t e : Nat} (h : e ≤ t) :
    digitTerm N m t e = N m (t - e) := if_pos h

/-- All completions: `Σ_{e < w} digitTerm = cnt w (m + 1) t`. -/
theorem digit_psum_full (w m t : Nat) : psum (digitTerm (cnt w) m t) w = cnt w (m + 1) t := by
  rw [cnt_succ]
  rfl

theorem digit_psum_zero_len (w t : Nat) : psum (digitTerm (cnt w) 0 t) t = 0 := by
  unfold psum
  apply Finset.sum_eq_zero
  intro e he
  have het : e < t := Finset.mem_range.mp he
  unfold digitTerm
  rw [if_pos (by omega), cnt_zero, if_neg (by omega)]

theorem halfUnrank_zero (N : Nat → Nat → Nat) (w t r : Nat) : halfUnrank N w 0 t r = [] := rfl

/-- The last digit of a half is its remaining sum. -/
theorem halfUnrank_one (N : Nat → Nat → Nat) (w t r : Nat) : halfUnrank N w 1 t r = [t] := rfl

/-- One digit of a half: search the digit, then continue with the remaining length, sum and rank. -/
theorem halfUnrank_succ_succ (N : Nat → Nat → Nat) (w m t r : Nat) :
    halfUnrank N w (m + 2) t r =
      (scan (digitTerm N (m + 1) t) w 0 r).1 ::
        halfUnrank N w (m + 1) (t - (scan (digitTerm N (m + 1) t) w 0 r).1)
          (scan (digitTerm N (m + 1) t) w 0 r).2 := rfl

theorem halfRank_nil (N : Nat → Nat → Nat) : halfRank N [] = 0 := rfl

theorem halfRank_cons (N : Nat → Nat → Nat) (x : Nat) (rest : List Nat) :
    halfRank N (x :: rest) = psum (digitTerm N rest.length (x + rest.sum)) x + halfRank N rest := rfl

theorem halfRank_singleton (N : Nat → Nat → Nat) (x : Nat) :
    halfRank N [x] = psum (digitTerm N 0 x) x := by
  simp [halfRank]

/-- A probe inside a half that still has rank to place is a digit `< w` and `≤` the remaining sum. -/
theorem digit_probe (w m t d r : Nat) (h : psum (digitTerm (cnt w) m t) d + r < cnt w (m + 1) t) :
    d < w ∧ d ≤ t := by
  rw [← digit_psum_full] at h
  constructor
  · by_contra hdw
    have := psum_mono (digitTerm (cnt w) m t) (show w ≤ d by omega)
    omega
  · by_contra hdt
    have hz : psum (digitTerm (cnt w) m t) (max d w) = psum (digitTerm (cnt w) m t) d :=
      psum_eq_of_zero _ (Nat.le_max_left d w) (fun e he _ => by
        unfold digitTerm
        rw [if_neg (by omega)])
    have := psum_mono (digitTerm (cnt w) m t) (Nat.le_max_right d w)
    omega

/-- One digit step, as an equation: the digit `d` with `psum d ≤ r < psum (d + 1)`. -/
theorem digit_scan_eq (w m t : Nat) {d r : Nat} (hd : d < w)
    (h1 : psum (digitTerm (cnt w) m t) d ≤ r) (h2 : r < psum (digitTerm (cnt w) m t) (d + 1)) :
    scan (digitTerm (cnt w) m t) w 0 r = (d, r - psum (digitTerm (cnt w) m t) d) :=
  scan_eq_of_bracket _ (Nat.zero_add w) (psum_zero _) hd h1 h2

theorem halfUnrank_step (w m t : Nat) {d r : Nat} (hd : d < w)
    (h1 : psum (digitTerm (cnt w) (m + 1) t) d ≤ r)
    (h2 : r < psum (digitTerm (cnt w) (m + 1) t) (d + 1)) :
    halfUnrank (cnt w) w (m + 2) t r =
      d :: halfUnrank (cnt w) w (m + 1) (t - d) (r - psum (digitTerm (cnt w) (m + 1) t) d) := by
  rw [halfUnrank_succ_succ, digit_scan_eq w (m + 1) t hd h1 h2]

/-- Unranking a half: a tuple of the right length, sum and digit range, whose rank is `r`. -/
theorem halfUnrank_spec (w : Nat) : ∀ m t r, r < cnt w m t →
    (halfUnrank (cnt w) w m t r).length = m ∧ (halfUnrank (cnt w) w m t r).sum = t ∧
    (∀ x ∈ halfUnrank (cnt w) w m t r, x < w) ∧ halfRank (cnt w) (halfUnrank (cnt w) w m t r) = r
  | 0, t, r, hr => by
    rw [cnt_zero] at hr
    have ht : t = 0 := by
      by_contra h
      rw [if_neg h] at hr
      omega
    subst ht
    rw [if_pos rfl] at hr
    have hr0 : r = 0 := by omega
    subst hr0
    refine ⟨rfl, rfl, ?_, rfl⟩
    intro x hx
    simp [halfUnrank] at hx
  | 1, t, r, hr => by
    rw [cnt_one] at hr
    have ht : t < w := by
      by_contra h
      rw [if_neg h] at hr
      omega
    rw [if_pos ht] at hr
    have hr0 : r = 0 := by omega
    subst hr0
    rw [halfUnrank_one]
    refine ⟨rfl, List.sum_singleton, ?_, ?_⟩
    · intro x hx
      rw [List.mem_singleton] at hx
      omega
    · rw [halfRank_singleton]
      exact digit_psum_zero_len w t
  | m + 2, t, r, hr => by
    have hr' : psum (digitTerm (cnt w) (m + 1) t) 0 + r < psum (digitTerm (cnt w) (m + 1) t) w := by
      rw [psum_zero, Nat.zero_add, digit_psum_full]
      exact hr
    have hspec := scan_spec (digitTerm (cnt w) (m + 1) t) w w 0 r (Nat.zero_add w) hr'
    rw [psum_zero, Nat.zero_add] at hspec
    rw [halfUnrank_succ_succ]
    rcases hp : scan (digitTerm (cnt w) (m + 1) t) w 0 r with ⟨d, r'⟩
    rw [hp] at hspec
    obtain ⟨_, hdw, hc, heq⟩ := hspec
    dsimp only at hdw hc heq ⊢
    have hdt : d ≤ t := by
      by_contra h
      unfold digitTerm at hc
      rw [if_neg h] at hc
      omega
    have hc' : r' < cnt w (m + 1) (t - d) := by
      rw [digitTerm_of_le _ hdt] at hc
      exact hc
    obtain ⟨hlen, hs, hlt, hrk⟩ := halfUnrank_spec w (m + 1) (t - d) r' hc'
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · rw [List.sum_cons, hs]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hdw
      · exact hlt x hx
    · rw [halfRank_cons, hlen, hs, hrk, show d + (t - d) = t by omega]
      exact heq

/-- Ranking a half: the rank is below the count, and unranking it gives the tuple back. -/
theorem halfRank_spec (w : Nat) : ∀ (n : Nat) (u : List Nat), u.length = n → (∀ x ∈ u, x < w) →
    halfRank (cnt w) u < cnt w n u.sum ∧ halfUnrank (cnt w) w n u.sum (halfRank (cnt w) u) = u
  | 0, [], _, _ => ⟨by simp [cnt_zero, halfRank], rfl⟩
  | 0, _ :: _, hlen, _ => absurd hlen (by rw [List.length_cons]; omega)
  | 1, [], hlen, _ => absurd hlen (by rw [List.length_nil]; omega)
  | 1, [x], _, hx => by
    have hxw : x < w := hx x (List.mem_singleton.mpr rfl)
    rw [halfRank_singleton, digit_psum_zero_len, List.sum_singleton, cnt_one, if_pos hxw]
    exact ⟨Nat.one_pos, rfl⟩
  | 1, _ :: _ :: _, hlen, _ => absurd hlen (by rw [List.length_cons, List.length_cons]; omega)
  | n + 2, [], hlen, _ => absurd hlen (by rw [List.length_nil]; omega)
  | n + 2, x :: v, hlen, hx => by
    have hvlen : v.length = n + 1 := by
      rw [List.length_cons] at hlen
      omega
    have hxw : x < w := hx x (List.mem_cons_self ..)
    have hv : ∀ z ∈ v, z < w := fun z hz => hx z (List.mem_cons_of_mem _ hz)
    obtain ⟨ihlt, ihinv⟩ := halfRank_spec w (n + 1) v hvlen hv
    rw [List.sum_cons, halfRank_cons, hvlen]
    have hterm : digitTerm (cnt w) (n + 1) (x + v.sum) x = cnt w (n + 1) v.sum := by
      rw [digitTerm_of_le _ (Nat.le_add_right x v.sum), Nat.add_sub_cancel_left]
    have hsucc := psum_succ (digitTerm (cnt w) (n + 1) (x + v.sum)) x
    have hmono := psum_mono (digitTerm (cnt w) (n + 1) (x + v.sum)) (show x + 1 ≤ w by omega)
    have hfull : psum (digitTerm (cnt w) (n + 1) (x + v.sum)) w = cnt w (n + 2) (x + v.sum) :=
      digit_psum_full w (n + 1) (x + v.sum)
    refine ⟨by omega, ?_⟩
    have hb2 : psum (digitTerm (cnt w) (n + 1) (x + v.sum)) x + halfRank (cnt w) v <
        psum (digitTerm (cnt w) (n + 1) (x + v.sum)) (x + 1) := by omega
    rw [halfUnrank_step w n (x + v.sum) hxw (Nat.le_add_right _ _) hb2, Nat.add_sub_cancel_left,
      Nat.add_sub_cancel_left, ihinv]

/-! ### Two halves -/

theorem splitTerm_of_le (N : Nat → Nat → Nat) {a b s j : Nat} (h : j ≤ s) :
    splitTerm N a b s j = N a j * N b (s - j) := if_pos h

theorem splitTerm_of_gt (N : Nat → Nat → Nat) {a b s j : Nat} (h : s < j) :
    splitTerm N a b s j = 0 := if_neg (by omega)

theorem unrankAt_def (N : Nat → Nat → Nat) (w a b s u r : Nat) :
    unrankAt N w a b s u r =
      halfUnrank N w a u (r / N b (s - u)) ++ halfUnrank N w b (s - u) (r % N b (s - u)) := rfl

theorem unrankWith_eq (N : Nat → Nat → Nat) (w a b s r : Nat) :
    unrankWith N w a b s r =
      unrankAt N w a b s (scan (splitTerm N a b s) (s + 1 - (s - b * (w - 1))) (s - b * (w - 1)) r).1
        (scan (splitTerm N a b s) (s + 1 - (s - b * (w - 1))) (s - b * (w - 1)) r).2 := rfl

/-- No valid tuple has left-half sum below `u₀ = s - b (w - 1)`. -/
theorem split_psum_lo (w a b s : Nat) : psum (splitTerm (cnt w) a b s) (s - b * (w - 1)) = 0 := by
  unfold psum
  apply Finset.sum_eq_zero
  intro j hj
  have hj' : j < s - b * (w - 1) := Finset.mem_range.mp hj
  rw [splitTerm_of_le _ (by omega), cnt_eq_zero_of_lt (w := w) (i := b) (j := s - j) (by omega),
    Nat.mul_zero]

/-- The split blocks partition all tuples of length `a + b` and sum `s`. -/
theorem split_psum_top (w a b s : Nat) : psum (splitTerm (cnt w) a b s) (s + 1) = cnt w (a + b) s := by
  rw [cnt_add]
  unfold psum
  apply Finset.sum_congr rfl
  intro j hj
  rw [splitTerm_of_le _ (by have := Finset.mem_range.mp hj; omega)]

theorem split_psum_le_top (N : Nat → Nat → Nat) (a b s u : Nat) :
    psum (splitTerm N a b s) u ≤ psum (splitTerm N a b s) (s + 1) := by
  rcases Nat.le_total u (s + 1) with h | h
  · exact psum_mono _ h
  · exact (psum_eq_of_zero _ h (fun e he _ => splitTerm_of_gt N (by omega))).le

theorem rankWith_append (N : Nat → Nat → Nat) (a b s : Nat) (A B : List Nat) (hA : A.length = a) :
    rankWith N a b s (A ++ B) =
      psum (splitTerm N a b s) A.sum + (halfRank N A * N b (s - A.sum) + halfRank N B) := by
  subst hA
  simp [rankWith]

/-- Inside the block of left-half sum `u`: the tuple at block rank `r` is valid and ranks back. -/
theorem unrankAt_spec (w a b s u r : Nat) (hu : u ≤ s) (hr : r < cnt w a u * cnt w b (s - u)) :
    (unrankAt (cnt w) w a b s u r).length = a + b ∧ (unrankAt (cnt w) w a b s u r).sum = s ∧
    (∀ x ∈ unrankAt (cnt w) w a b s u r, x < w) ∧
    rankWith (cnt w) a b s (unrankAt (cnt w) w a b s u r) = psum (splitTerm (cnt w) a b s) u + r := by
  have hnb : 0 < cnt w b (s - u) := by
    rcases Nat.eq_zero_or_pos (cnt w b (s - u)) with h | h
    · rw [h, Nat.mul_zero] at hr
      omega
    · exact h
  have hql : r / cnt w b (s - u) < cnt w a u := (Nat.div_lt_iff_lt_mul hnb).mpr hr
  have hrl : r % cnt w b (s - u) < cnt w b (s - u) := Nat.mod_lt r hnb
  obtain ⟨hlA, hsA, hmA, hrA⟩ := halfUnrank_spec w a u _ hql
  obtain ⟨hlB, hsB, hmB, hrB⟩ := halfUnrank_spec w b (s - u) _ hrl
  rw [unrankAt_def]
  refine ⟨by rw [List.length_append, hlA, hlB], by rw [List.sum_append, hsA, hsB]; omega, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hmA x hx
    · exact hmB x hx
  · rw [rankWith_append _ _ _ _ _ _ hlA, hsA, hrA, hrB, Nat.mul_comm (r / cnt w b (s - u)),
      Nat.div_add_mod]

/-- Ranking a pair of halves: the block of the left sum, the rank inside it, and the inverse. -/
theorem rankWith_bracket (w a b s : Nat) (A B : List Nat) (hlA : A.length = a) (hlB : B.length = b)
    (hmA : ∀ x ∈ A, x < w) (hmB : ∀ x ∈ B, x < w) (hsum : A.sum + B.sum = s) :
    A.sum ≤ s ∧ psum (splitTerm (cnt w) a b s) A.sum ≤ rankWith (cnt w) a b s (A ++ B) ∧
    rankWith (cnt w) a b s (A ++ B) < psum (splitTerm (cnt w) a b s) (A.sum + 1) ∧
    unrankAt (cnt w) w a b s A.sum
      (rankWith (cnt w) a b s (A ++ B) - psum (splitTerm (cnt w) a b s) A.sum) = A ++ B := by
  obtain ⟨hrA, hinvA⟩ := halfRank_spec w a A hlA hmA
  obtain ⟨hrB, hinvB⟩ := halfRank_spec w b B hlB hmB
  have hBs : B.sum = s - A.sum := by omega
  rw [hBs] at hrB hinvB
  rw [rankWith_append _ _ _ _ A B hlA]
  have hnb : 0 < cnt w b (s - A.sum) := by omega
  have hmul : (halfRank (cnt w) A + 1) * cnt w b (s - A.sum) ≤ cnt w a A.sum * cnt w b (s - A.sum) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hrA)
  have hexp : (halfRank (cnt w) A + 1) * cnt w b (s - A.sum) =
      halfRank (cnt w) A * cnt w b (s - A.sum) + cnt w b (s - A.sum) := Nat.succ_mul _ _
  have hterm : psum (splitTerm (cnt w) a b s) (A.sum + 1) =
      psum (splitTerm (cnt w) a b s) A.sum + cnt w a A.sum * cnt w b (s - A.sum) := by
    rw [psum_succ, splitTerm_of_le _ (by omega)]
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [Nat.add_sub_cancel_left, unrankAt_def]
  have hdiv : (halfRank (cnt w) A * cnt w b (s - A.sum) + halfRank (cnt w) B) / cnt w b (s - A.sum) =
      halfRank (cnt w) A := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnb, Nat.div_eq_of_lt hrB, Nat.zero_add]
  have hmod : (halfRank (cnt w) A * cnt w b (s - A.sum) + halfRank (cnt w) B) % cnt w b (s - A.sum) =
      halfRank (cnt w) B := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrB]
  rw [hdiv, hmod, hinvA, hinvB]

/-- The split search, as an equation: the block `u` with `psum u ≤ r < psum (u + 1)`, then the division. -/
theorem unrankWith_eq_of_bracket (w a b s r u : Nat)
    (h1 : psum (splitTerm (cnt w) a b s) u ≤ r) (h2 : r < psum (splitTerm (cnt w) a b s) (u + 1)) :
    u ≤ s ∧ unrankWith (cnt w) w a b s r =
      unrankAt (cnt w) w a b s u (r - psum (splitTerm (cnt w) a b s) u) := by
  have hus : u ≤ s := by
    by_contra hgt
    rw [psum_succ, splitTerm_of_gt _ (by omega)] at h2
    omega
  refine ⟨hus, ?_⟩
  rw [unrankWith_eq, scan_eq_of_bracket (splitTerm (cnt w) a b s) (D := s + 1)
    (k := s + 1 - (s - b * (w - 1))) (d₀ := s - b * (w - 1)) (d := u) (r := r) (by omega)
    (split_psum_lo w a b s) (by omega) h1 h2]

theorem unrankWith_spec (w a b s r : Nat) (hr : r < cnt w (a + b) s) :
    (unrankWith (cnt w) w a b s r).length = a + b ∧ (unrankWith (cnt w) w a b s r).sum = s ∧
    (∀ x ∈ unrankWith (cnt w) w a b s r, x < w) ∧
    rankWith (cnt w) a b s (unrankWith (cnt w) w a b s r) = r := by
  have h0 := split_psum_lo w a b s
  have htop := split_psum_top w a b s
  have hspec := scan_spec (splitTerm (cnt w) a b s) (s + 1) (s + 1 - (s - b * (w - 1)))
    (s - b * (w - 1)) r (by omega) (by omega)
  rw [h0, Nat.zero_add] at hspec
  rw [unrankWith_eq]
  rcases hp : scan (splitTerm (cnt w) a b s) (s + 1 - (s - b * (w - 1))) (s - b * (w - 1)) r with
    ⟨u, r'⟩
  rw [hp] at hspec
  obtain ⟨_, hus, hc, heq⟩ := hspec
  dsimp only at hus hc heq ⊢
  have hus' : u ≤ s := by omega
  rw [splitTerm_of_le _ hus'] at hc
  obtain ⟨hl, hs, hm, hrk⟩ := unrankAt_spec w a b s u r' hus' hc
  exact ⟨hl, hs, hm, hrk.trans heq⟩

theorem rankWith_lt (w a b s : Nat) {ds : List Nat} (hlen : ds.length = a + b)
    (hlt : ∀ x ∈ ds, x < w) (hsum : ds.sum = s) : rankWith (cnt w) a b s ds < cnt w (a + b) s := by
  have hb := rankWith_bracket w a b s (ds.take a) (ds.drop a)
    (by rw [List.length_take]; omega) (by rw [List.length_drop]; omega)
    (fun x hx => hlt x (List.mem_of_mem_take hx)) (fun x hx => hlt x (List.mem_of_mem_drop hx))
    (by rw [← List.sum_append, List.take_append_drop, hsum])
  rw [List.take_append_drop] at hb
  obtain ⟨hAs, _, h2, _⟩ := hb
  have hmono := psum_mono (splitTerm (cnt w) a b s) (show (ds.take a).sum + 1 ≤ s + 1 by omega)
  have htop := split_psum_top w a b s
  omega

theorem unrankWith_rankWith (w a b s : Nat) {ds : List Nat} (hlen : ds.length = a + b)
    (hlt : ∀ x ∈ ds, x < w) (hsum : ds.sum = s) :
    unrankWith (cnt w) w a b s (rankWith (cnt w) a b s ds) = ds := by
  have hb := rankWith_bracket w a b s (ds.take a) (ds.drop a)
    (by rw [List.length_take]; omega) (by rw [List.length_drop]; omega)
    (fun x hx => hlt x (List.mem_of_mem_take hx)) (fun x hx => hlt x (List.mem_of_mem_drop hx))
    (by rw [← List.sum_append, List.take_append_drop, hsum])
  rw [List.take_append_drop] at hb
  obtain ⟨_, h1, h2, hinv⟩ := hb
  rw [(unrankWith_eq_of_bracket w a b s _ _ h1 h2).2, hinv]

/-! ### The four layers: totals -/

theorem cnt_layer (l : Fin 4) : cnt (htW l) (denseA l + denseB l) (htTargetSum l) = layerCount l := by
  rw [denseA_add_denseB]
  exact (cnt_eq_card _ _ _).trans (card_tuples_sum_eq_layerCount l)

/-- `H s = C`. -/
theorem splitPrefix_top (l : Fin 4) : splitPrefix l (htTargetSum l) = layerCount l := by
  unfold splitPrefix
  rw [split_psum_top, cnt_layer]

/-- `H u₁ = C`, tied to `layerCount` through `card_tuples_sum_eq_layerCount`. -/
theorem splitPrefix_hi (l : Fin 4) : splitPrefix l (splitHi l) = layerCount l := by
  rw [← splitPrefix_top]
  unfold splitPrefix
  have hle : splitHi l + 1 ≤ htTargetSum l + 1 := by unfold splitHi; omega
  refine (psum_eq_of_zero _ hle ?_).symm
  intro e he1 he2
  unfold splitHi at he1
  rw [splitTerm_of_le _ (show e ≤ htTargetSum l by omega),
    cnt_eq_zero_of_lt (w := htW l) (i := denseA l) (j := e) (by omega), Nat.zero_mul]

theorem splitPrefix_eq_splitBefore (l : Fin 4) (u : Nat) : splitPrefix l u = splitBefore l (u + 1) :=
  rfl

theorem splitBefore_eq_splitPrefix (l : Fin 4) {u : Nat} (hu : 0 < u) :
    splitBefore l u = splitPrefix l (u - 1) := by
  unfold splitBefore splitPrefix
  have h : u - 1 + 1 = u := by omega
  rw [h]

/-- `H (u₀ - 1) = 0`. -/
theorem splitBefore_lo (l : Fin 4) : splitBefore l (splitLo l) = 0 :=
  split_psum_lo _ _ _ _

/-- `H u = H (u - 1) + n a u * n b (s - u)` for `u ≤ s`. -/
theorem splitPrefix_eq_add (l : Fin 4) {u : Nat} (hu : u ≤ htTargetSum l) :
    splitPrefix l u = splitBefore l u +
      cnt (htW l) (denseA l) u * cnt (htW l) (denseB l) (htTargetSum l - u) := by
  unfold splitPrefix splitBefore
  rw [psum_succ, splitTerm_of_le _ hu]

theorem splitPrefix_mono (l : Fin 4) {u u' : Nat} (h : u ≤ u') : splitPrefix l u ≤ splitPrefix l u' :=
  psum_mono _ (by omega)

theorem splitPrefix_le_layerCount (l : Fin 4) (u : Nat) : splitPrefix l u ≤ layerCount l := by
  rw [← splitPrefix_top]
  exact split_psum_le_top _ _ _ _ _

theorem splitBefore_le_splitPrefix (l : Fin 4) (u : Nat) : splitBefore l u ≤ splitPrefix l u :=
  psum_mono _ (Nat.le_succ u)

/-! ### The four layers: the split search and the division (step lemmas for the machine) -/

/-- The bracket `H (u - 1) ≤ r < H u` determines `u`. -/
theorem split_bracket_unique (l : Fin 4) {r u u' : Nat}
    (h1 : splitBefore l u ≤ r) (h2 : r < splitPrefix l u)
    (h1' : splitBefore l u' ≤ r) (h2' : r < splitPrefix l u') : u = u' := by
  unfold splitBefore at h1 h1'
  unfold splitPrefix at h2 h2'
  rw [psum_succ] at h2 h2'
  have hu : r - psum (splitTerm (cnt (htW l)) (denseA l) (denseB l) (htTargetSum l)) u <
      splitTerm (cnt (htW l)) (denseA l) (denseB l) (htTargetSum l) u := by omega
  have hu' : r - psum (splitTerm (cnt (htW l)) (denseA l) (denseB l) (htTargetSum l)) u' <
      splitTerm (cnt (htW l)) (denseA l) (denseB l) (htTargetSum l) u' := by omega
  exact (psum_unique _ hu hu' (by omega)).1

/-- Every rank below `C` has its bracket, with `u₀ ≤ u ≤ u₁`. -/
theorem split_bracket_exists (l : Fin 4) {r : Nat} (hr : r < layerCount l) :
    ∃ u, splitLo l ≤ u ∧ u ≤ splitHi l ∧ splitBefore l u ≤ r ∧ r < splitPrefix l u := by
  rw [← cnt_layer] at hr
  have h0 : psum (splitTerm (cnt (htW l)) (denseA l) (denseB l) (htTargetSum l)) (splitLo l) = 0 :=
    split_psum_lo (htW l) (denseA l) (denseB l) (htTargetSum l)
  have htop := split_psum_top (htW l) (denseA l) (denseB l) (htTargetSum l)
  have hlo_le : splitLo l ≤ htTargetSum l := by unfold splitLo; omega
  have hspec := scan_spec (splitTerm (cnt (htW l)) (denseA l) (denseB l) (htTargetSum l))
    (htTargetSum l + 1) (htTargetSum l + 1 - splitLo l) (splitLo l) r (by omega) (by omega)
  rcases hp : scan (splitTerm (cnt (htW l)) (denseA l) (denseB l) (htTargetSum l))
    (htTargetSum l + 1 - splitLo l) (splitLo l) r with ⟨u, r'⟩
  rw [hp] at hspec
  obtain ⟨hlo, hle, hc, heq⟩ := hspec
  dsimp only at hlo hle hc heq
  have hus : u ≤ htTargetSum l := by omega
  rw [splitTerm_of_le _ hus] at hc
  have ha : u ≤ denseA l * (htW l - 1) := by
    by_contra h
    rw [cnt_eq_zero_of_lt (w := htW l) (i := denseA l) (j := u) (by omega), Nat.zero_mul] at hc
    omega
  refine ⟨u, hlo, by unfold splitHi; omega, ?_, ?_⟩
  · unfold splitBefore
    omega
  · unfold splitPrefix
    rw [psum_succ, splitTerm_of_le _ hus]
    omega

/-- The machine's split and division, as one equation: if `H (u - 1) ≤ r < H u` then `u ≤ s` and the
tuple is the left half of rank `(r - H (u - 1)) / n b (s - u)` among sum `u`, then the right half of
rank `(r - H (u - 1)) % n b (s - u)` among sum `s - u` (`unrankAt_def`). -/
theorem unrankList_of_bracket (l : Fin 4) {r u : Nat} (h1 : splitBefore l u ≤ r)
    (h2 : r < splitPrefix l u) :
    u ≤ htTargetSum l ∧ unrankList l r =
      unrankAt (cnt (htW l)) (htW l) (denseA l) (denseB l) (htTargetSum l) u (r - splitBefore l u) :=
  unrankWith_eq_of_bracket _ _ _ _ _ _ h1 h2

/-! ### The four layers: word sizes -/

theorem htW_pow_pred_denseB_lt (l : Fin 4) : htW l ^ (denseB l - 1) < 2 ^ 63 := by
  fin_cases l <;> decide

/-- Every count used inside a half (`i ≤ b`) is below `2^63`, so fits in one 64-bit word. -/
theorem cnt_lt_pow63 (l : Fin 4) {i : Nat} (hi : i ≤ denseB l) (j : Nat) :
    cnt (htW l) i j < 2 ^ 63 := by
  rcases i with _ | k
  · rw [cnt_zero]
    split <;> decide
  · exact Nat.lt_of_le_of_lt (Nat.le_trans (cnt_succ_le_pow _ _ _)
      (Nat.pow_le_pow_right (htW_pos l) (by omega))) (htW_pow_pred_denseB_lt l)

theorem cnt_lt_pow64 (l : Fin 4) {i : Nat} (hi : i ≤ denseB l) (j : Nat) :
    cnt (htW l) i j < 2 ^ 64 :=
  Nat.lt_trans (cnt_lt_pow63 l hi j) (by decide)

theorem layerCount_lt_pow128 (l : Fin 4) : layerCount l < 2 ^ 128 := by
  fin_cases l <;> decide

/-- Every split prefix fits in two 64-bit words. -/
theorem splitPrefix_lt_pow128 (l : Fin 4) (u : Nat) : splitPrefix l u < 2 ^ 128 :=
  Nat.lt_of_le_of_lt (splitPrefix_le_layerCount l u) (layerCount_lt_pow128 l)

/-! ### The four layers: the ranking theorems -/

theorem ofFn_getD (U : List Nat) {n : Nat} (h : U.length = n) :
    List.ofFn (fun c : Fin n => U.getD c.val 0) = U := by
  apply List.ext_getElem
  · rw [List.length_ofFn, h]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    show U.getD i 0 = U[i]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

theorem getD_ofFn {n : Nat} (d : Fin n → Nat) (c : Fin n) : (List.ofFn d).getD c.val 0 = d c := by
  have hc : c.val < (List.ofFn d).length := by rw [List.length_ofFn]; exact c.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  simp

theorem unrankList_spec (l : Fin 4) {r : Nat} (hr : r < layerCount l) :
    (unrankList l r).length = htL l ∧ (unrankList l r).sum = htTargetSum l ∧
    (∀ x ∈ unrankList l r, x < htW l) ∧
    rankWith (cnt (htW l)) (denseA l) (denseB l) (htTargetSum l) (unrankList l r) = r := by
  rw [← cnt_layer] at hr
  obtain ⟨h1, h2, h3, h4⟩ := unrankWith_spec (htW l) (denseA l) (denseB l) (htTargetSum l) r hr
  exact ⟨h1.trans (denseA_add_denseB l), h2, h3, h4⟩

theorem ofFn_valid (l : Fin 4) {d : Fin (htL l) → Nat} (hd : ∀ c, d c < htW l)
    (hs : ∑ c, d c = htTargetSum l) :
    (List.ofFn d).length = denseA l + denseB l ∧ (∀ x ∈ List.ofFn d, x < htW l) ∧
      (List.ofFn d).sum = htTargetSum l := by
  refine ⟨by rw [List.length_ofFn, denseA_add_denseB], ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_ofFn]
    exact hd _
  · have h : (List.ofFn d).sum = ∑ c, d c := List.sum_ofFn
    rw [h, hs]

theorem unrank_lt (l : Fin 4) {r : Nat} (hr : r < layerCount l) (c : Fin (htL l)) :
    unrank l r c < htW l := by
  obtain ⟨hlen, _, hlt, _⟩ := unrankList_spec l hr
  have hc : c.val < (unrankList l r).length := by rw [hlen]; exact c.isLt
  unfold unrank
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  exact hlt _ (List.getElem_mem hc)

theorem unrank_sum (l : Fin 4) {r : Nat} (hr : r < layerCount l) :
    ∑ c, unrank l r c = htTargetSum l := by
  obtain ⟨hlen, hsum, _, _⟩ := unrankList_spec l hr
  have h : (List.ofFn (unrank l r)).sum = ∑ c, unrank l r c := List.sum_ofFn
  rw [← h]
  unfold unrank
  rw [ofFn_getD _ hlen, hsum]

theorem rankOf_lt (l : Fin 4) {d : Fin (htL l) → Nat} (hd : ∀ c, d c < htW l)
    (hs : ∑ c, d c = htTargetSum l) : rankOf l d < layerCount l := by
  obtain ⟨hlen, hlt, hsum⟩ := ofFn_valid l hd hs
  rw [← cnt_layer]
  exact rankWith_lt (htW l) _ _ _ hlen hlt hsum

theorem rankOf_unrank (l : Fin 4) {r : Nat} (hr : r < layerCount l) :
    rankOf l (unrank l r) = r := by
  obtain ⟨hlen, _, _, hrk⟩ := unrankList_spec l hr
  unfold rankOf unrank
  rw [ofFn_getD _ hlen]
  exact hrk

theorem unrank_rankOf (l : Fin 4) {d : Fin (htL l) → Nat} (hd : ∀ c, d c < htW l)
    (hs : ∑ c, d c = htTargetSum l) : unrank l (rankOf l d) = d := by
  obtain ⟨hlen, hlt, hsum⟩ := ofFn_valid l hd hs
  funext c
  unfold unrank unrankList rankOf
  rw [unrankWith_rankWith (htW l) _ _ _ hlen hlt hsum, getD_ofFn]

end ShrincsGolfCandidate.F5d

#print axioms ShrincsGolfCandidate.F5d.cnt_eq_card
#print axioms ShrincsGolfCandidate.F5d.splitPrefix_hi
#print axioms ShrincsGolfCandidate.F5d.unrank_lt
#print axioms ShrincsGolfCandidate.F5d.unrank_sum
#print axioms ShrincsGolfCandidate.F5d.rankOf_lt
#print axioms ShrincsGolfCandidate.F5d.rankOf_unrank
#print axioms ShrincsGolfCandidate.F5d.unrank_rankOf
#print axioms ShrincsGolfCandidate.F5d.unrankList_of_bracket
#print axioms ShrincsGolfCandidate.F5d.cnt_lt_pow64
#print axioms ShrincsGolfCandidate.F5d.splitPrefix_lt_pow128
