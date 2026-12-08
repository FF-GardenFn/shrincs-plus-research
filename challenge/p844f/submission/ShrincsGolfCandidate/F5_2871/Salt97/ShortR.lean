import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
-- Ported verbatim (namespace only) from 0dd17b80 `Bgs4/Security/WaveD/ShortR.lean` for SALT97.

/-!
# Wave D: short randomizer with the folded forest counter (`ShortR.lean`)

`POST_2937_REPORT.md` §2. The signer draws `R₀ = PRF_msg(skPrf, msg)` uniformly in a finite group `G`
(`ZMod 2⁹⁶`), tries `R₀ + off 0, R₀ + off 1, …, R₀ + off (T−1)` (counter mode: `off i = i`) and outputs
the first accepted point (`firstAccepted`). Acceptance of a point is the random-oracle event
"`H_msg(R, msg)` is a good digest", i.e. a random predicate `A : G → Bool`.

Proven here, for ANY offset sequence, ANY trial cap `T` and ANY translation-invariant law of `A`
(in particular IID acceptance with any `p`, `bern_shift`):

* `hits_shift`, `weighted_hits_shift`: the joint law of `(A, firstAccepted A R₀)` is translation
  invariant, so `Pr[honest point = r]` does not depend on `r`;
* `weighted_hits_le` / `iid_hit_prob_le`: hence for every FIXED query `r`,
  `Pr_{A, R₀}[firstAccepted A R₀ = some r] ≤ 1/|G|` (`= 2⁻⁹⁶`). The `p · (1/p)` cancellation of the
  report is exact, for every `p`, with no independence or window argument.
* `cov_le_union`: the tape-extension step. A monotone coverage functional of the final tape is at most
  its value on (honest digests) ∪ (digests the adversary learned early).

**Adaptivity is NOT free** (`adaptive_counterexample`): an adversary that picks the next `r` of a
message after seeing earlier `H_msg` answers OF THE SAME MESSAGE can beat `|S|/|G|`. On `G = Fin 4`,
`p = 1/2`, the strategy "query 0, and query 1 only if 0 was rejected" hits the honest point in 26 of the
64 (pattern, `R₀`) cases while querying 24/16 points on average (`24 < 26`). The stop-at-first-accepted
strategy reaches `(2 − p)·E|S|/|G|` in general, so the tape-extension load is
`Bin(Q, ≤ 2·2⁻⁹⁶)`, not `Bin(Q, 2⁻⁹⁶)`, unless the hop restricts adaptivity. The non-adaptive bound
covers any query that is the adversary's FIRST `H_msg` query on its message.
-/

namespace ShrincsGolfCandidate.F5_2871.Salt97.ShortR

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## The counter-mode signer -/

/-- The signer's output: the first accepted point among `R₀ + off 0, …, R₀ + off (T−1)`. -/
def firstAccepted (off : ℕ → G) (T : ℕ) (A : G → Bool) (R₀ : G) : Option G :=
  ((List.range T).find? (fun i => A (R₀ + off i))).map (fun i => R₀ + off i)

/-- Translate an acceptance pattern by `k`. -/
def shiftA (k : G) (A : G → Bool) : G → Bool := fun x => A (x - k)

/-- `shiftA k` as an equivalence of patterns. -/
def shiftEquiv (k : G) : (G → Bool) ≃ (G → Bool) where
  toFun := shiftA k
  invFun := shiftA (-k)
  left_inv A := funext fun x => by simp [shiftA]
  right_inv A := funext fun x => by simp [shiftA]

omit [Fintype G] [DecidableEq G] in
/-- Translating the pattern and `R₀` together translates the output. -/
theorem firstAccepted_shift (off : ℕ → G) (T : ℕ) (A : G → Bool) (R₀ k : G) :
    firstAccepted off T (shiftA k A) (R₀ + k) = (firstAccepted off T A R₀).map (· + k) := by
  unfold firstAccepted
  have hp : (fun i => shiftA k A (R₀ + k + off i)) = (fun i => A (R₀ + off i)) := by
    funext i; simp only [shiftA]; congr 1; abel
  rw [hp, Option.map_map]
  congr 1
  funext i; simp only [Function.comp]; abel

/-- Number of `R₀` whose honest output is `r`. -/
def hits (off : ℕ → G) (T : ℕ) (A : G → Bool) (r : G) : ℕ :=
  (Finset.univ.filter (fun R₀ => firstAccepted off T A R₀ = some r)).card

theorem hits_shift (off : ℕ → G) (T : ℕ) (A : G → Bool) (r k : G) :
    hits off T (shiftA k A) (r + k) = hits off T A r := by
  unfold hits
  symm
  refine Finset.card_nbij' (· + k) (· - k) ?_ ?_ ?_ ?_
  · intro R₀ hR
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hR ⊢
    rw [firstAccepted_shift, hR]; rfl
  · intro R₀ hR
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hR ⊢
    have h := firstAccepted_shift off T A (R₀ - k) k
    rw [sub_add_cancel, hR] at h
    cases hf : firstAccepted off T A (R₀ - k) with
    | none => rw [hf] at h; simp at h
    | some r' =>
      rw [hf] at h
      simp only [Option.map_some, Option.some.injEq, add_left_inj] at h
      exact congrArg some h.symm
  · intro R₀ _; simp
  · intro R₀ _; simp

/-- Every `R₀` has at most one output, so the hit counts of one pattern sum to `≤ |G|`. -/
theorem sum_hits_le (off : ℕ → G) (T : ℕ) (A : G → Bool) :
    ∑ r, hits off T A r ≤ Fintype.card G := by
  unfold hits
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ R₀ : G, ∑ r : G, (if firstAccepted off T A R₀ = some r then 1 else 0)
      ≤ ∑ _R₀ : G, 1 := Finset.sum_le_sum fun R₀ _ => by
        cases firstAccepted off T A R₀ with
        | none => simp
        | some r₀ => simp
    _ = Fintype.card G := by simp

/-! ## Translation-invariant laws of the acceptance pattern -/

variable (off : ℕ → G) (T : ℕ) (wt : (G → Bool) → ℝ)

/-- `Σ_A wt(A)·#{R₀ : out = r}`; `Pr[out = r] = this / |G|`. -/
def weightedHits (r : G) : ℝ := ∑ A, wt A * (hits off T A r : ℝ)

theorem weighted_hits_shift (hwt : ∀ k A, wt (shiftA k A) = wt A) (r k : G) :
    weightedHits off T wt (r + k) = weightedHits off T wt r := by
  unfold weightedHits
  rw [← Fintype.sum_equiv (shiftEquiv k) (fun A => wt (shiftA k A) * (hits off T (shiftA k A) (r + k) : ℝ))
    (fun A => wt A * (hits off T A (r + k) : ℝ)) (fun _ => rfl)]
  exact Finset.sum_congr rfl fun A _ => by rw [hwt, hits_shift]

/-- **Per-query hit bound** (non-adaptive query): `Pr[honest output = r] ≤ (Σ wt) / |G|`, i.e.
    `|G|·Pr ≤ Σ wt`; with a probability law this is `Pr ≤ 1/|G| = 2⁻⁹⁶`. -/
theorem weighted_hits_le (hwt : ∀ k A, wt (shiftA k A) = wt A) (hnn : ∀ A, 0 ≤ wt A) (r : G) :
    weightedHits off T wt r ≤ ∑ A, wt A := by
  have hall : ∀ r', weightedHits off T wt r' = weightedHits off T wt r := fun r' => by
    have := weighted_hits_shift off T wt hwt r (r' - r)
    rwa [add_sub_cancel] at this
  have hsum : ∑ r', weightedHits off T wt r' = (Fintype.card G : ℝ) * weightedHits off T wt r := by
    simp [hall]
  have hle : ∑ r', weightedHits off T wt r' ≤ (Fintype.card G : ℝ) * ∑ A, wt A := by
    unfold weightedHits
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun A _ => ?_
    rw [← Finset.mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hnn A)
    exact_mod_cast sum_hits_le off T A
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [hsum] at hle
  exact le_of_mul_le_mul_left hle hG

/-! ## IID acceptance -/

/-- IID acceptance with probability `p` at every point. -/
def bern (p : ℝ) (A : G → Bool) : ℝ := ∏ x, if A x then p else 1 - p

omit [DecidableEq G] in
theorem bern_shift (p : ℝ) (k : G) (A : G → Bool) : bern p (shiftA k A) = bern p A := by
  unfold bern shiftA
  exact Fintype.prod_equiv (Equiv.subRight k) _ _ (fun _ => rfl)

omit [AddCommGroup G] [DecidableEq G] in
theorem bern_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (A : G → Bool) : 0 ≤ bern p A :=
  Finset.prod_nonneg fun x _ => by split_ifs <;> linarith

omit [AddCommGroup G] in
theorem bern_sum (p : ℝ) : ∑ A : G → Bool, bern p A = 1 := by
  unfold bern
  rw [← Fintype.prod_sum (fun (_ : G) (b : Bool) => if b then p else 1 - p)]
  simp

/-- **IID corollary**: for every fixed query point `r`, `|G| · Pr[honest output = r] ≤ 1`, i.e. the
    query hits the signer's accepted `R` with probability at most `2⁻⁹⁶` when `G = ZMod 2⁹⁶`,
    whatever the acceptance probability `p`, the offsets and the trial cap. -/
theorem iid_hit_prob_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (r : G) :
    weightedHits off T (bern p) r ≤ 1 := by
  have := weighted_hits_le off T (bern p) (fun k A => bern_shift p k A) (bern_nonneg h0 h1) r
  rwa [bern_sum] at this

/-! ## Tape extension by monotonicity -/

/-- If coverage is monotone in the digest set and the final tape is contained in
    honest ∪ early-learned digests, the final coverage is at most that of the union. -/
theorem cov_le_union {D : Type*} [DecidableEq D] (cov : Finset D → ℝ) (hmono : Monotone cov)
    {final honest learned : Finset D} (h : final ⊆ honest ∪ learned) :
    cov final ≤ cov (honest ∪ learned) :=
  hmono h

/-! ## Adaptive counterexample -/

/-- Pattern number `m < 16` on `Fin 4`: point `x` is accepted iff bit `x` of `m` is set. -/
def patt (m : ℕ) : Fin 4 → Bool := fun x => m.testBit x.val

/-- Counter mode on `Fin 4`: offset `i ↦ i mod 4`. -/
def ctr4 (i : ℕ) : Fin 4 := ⟨i % 4, Nat.mod_lt _ (by decide)⟩

/-- Adaptive adversary: query `0`; query `1` only if `0` was rejected. -/
def advQ (A : Fin 4 → Bool) (r : Fin 4) : Bool := r == 0 || (!A 0 && r == 1)

/-- `R₀` values (out of 4) for which the adversary's query set contains the honest output. -/
def advHits (m : ℕ) : ℕ :=
  ((List.finRange 4).filter (fun R₀ =>
    match firstAccepted ctr4 4 (patt m) R₀ with
    | some r => advQ (patt m) r
    | none => false)).length

/-- Number of points the adversary queries on pattern `m`. -/
def advQueries (m : ℕ) : ℕ := ((List.finRange 4).filter (advQ (patt m))).length

/-- Over the 16 equally likely patterns (`p = 1/2`) and 4 values of `R₀`, the adaptive adversary
    hits the honest output 26 times out of 64, while `E|S|/|G| · 64 = 24`: the per-query `1/|G|`
    bound fails for adaptive queries on one message. -/
theorem adaptive_counterexample :
    ((List.range 16).map advHits).sum = 26 ∧ ((List.range 16).map advQueries).sum = 24 ∧
      ((List.range 16).map advQueries).sum < ((List.range 16).map advHits).sum := by
  decide

end ShrincsGolfCandidate.F5_2871.Salt97.ShortR
