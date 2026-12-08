import ShrincsGolfCandidate.F5_2871.Salt97.ShortRAdaptive
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.Exponential
-- Ported verbatim (namespace only) from 0dd17b80 `Bgs4/Ext2899/AdaptivePoissonDom.lean` for SALT97.

/-!
# EXT-2: adaptive early hits against counter-mode short `R` are Poisson dominated (`AdaptivePoissonDom.lean`)

RT3 Part A (`wave_e_redteam/REDTEAM_VERDICT.md` §RT3). Setting (all finite, no measure theory):

* `M` messages. Message `m` has its own random-oracle answer pattern `a m : G → Ω` (`H_msg(R, m)` for every
  `R ∈ G`, IID with law `ν`) and its own unobserved PRF start `R₀ m`, uniform on the finite group `G`
  (`ZMod 2⁹⁷` in the design, counter mode `R_i = R₀ + i • d`, `d = 1`). The pair `(a m, R₀ m)` is `Smp G Ω`.
* The adversary is an arbitrary adaptive game tree `t : GTree M G Ω`: it queries `H_msg(x, m)` and branches on
  the whole answer, or asks for the signature of `m` and branches on the signer's output `(R_acc(m), H_msg)`.
  Interleaving across messages, repeated queries and re-signing are all allowed. (Extra digest bits that are
  independent of acceptance, label and `R₀`, other oracles and the adversary's coins make the adversary a mixture
  of such trees; every bound below is linear in the law of the tree, so it covers mixtures.)
* An **early hit** for `m` is: when `m` is signed (first time), the signer's accepted point `R_acc(m)` was already
  queried on `m` (and, for the per-instance count, its digest carries an instance label in a set `L`).
  `Kc … t …` counts the early hits on a path.

**Main results** (with `μ = (2 − p)·Q·|L| / (|G|·n)`, `Q ≥` the number of `H_msg` queries on every path):

* `factorial_moment_le`: `E[C(K, j)] ≤ C(Q, j)·((2 − p)|L|/(n|G|))^j` for EVERY `j` — the factorial moments of
  the adaptive early-hit count are dominated by those of `Bin(Q, (2 − p)|L|/(n|G|))`. This is EXACT: there is no
  `(1 + ε)` and no concentration step for the number of accepted queries.
* `tail_le`: `Pr[K ≥ j] ≤ C(Q, j)·(…)^j ≤ μ^j / j!`.
* `mgf_le`, `mgf_le_exp`: `E[z^K] ≤ (1 + (z − 1)(2 − p)|L|/(n|G|))^Q ≤ exp((z − 1)·μ)` for all `z ≥ 1`
  (the RT3 Poisson-MGF domination, with `ε = 0`).
* `L = univ` is the total count (`μ = (2 − p)Q/|G|`); `L = {X}` is the per-instance count `L_X`
  (`μ = (2 − p)Q/(|G|·n)`): **per-instance thinning holds even though the adversary sees every label**.

**Proof.** A first-order polynomial supermartingale. Work in `ℝ[X]` with the coefficientwise order `PLe`.
For a potential `Φ` with (i) `Pr[hit | history] ≤ E[Φ | history]` at the sign step (`PotHyp.leaf`) and
(ii) `E[Φ(S ∪ {x}) − Φ(S)] ≤ c` for a fresh query (`PotHyp.step`), induction on the tree (`domination`) gives

  `E[(1 + X)^K] ≼ (1 + cX)^Q · ∏_m E_m[1 + Φ_m X]`.

Only first moments of `Φ` enter, because a message contributes `(1 + X)^{H_m}` with `H_m ∈ {0, 1}` and the
messages are independent (product weights). Reading off the `X^j` coefficient gives the factorial moments.

The potential (`Wc`): `W_L(S, a) = #{y : the first accepted point r at or after y has a label in L and
(y ∈ S or r ∈ S)}`. Pathwise `hits ≤ W_L` (the leaf step is trivial), and a fresh query `x` raises
`E[W_L]` by at most `|L|/n` (`y = x`: the first accepted point after `x`, if unqueried, has a fresh uniform label,
`label_symm`) plus `(1 − p)|L|/n` (the unqueried rejected run behind an accepted `x`, the geometric window bound
`ShortRAdaptive.sum_window_geom_le`). Total `(2 − p)|L|/n` per query.
-/

namespace ShrincsGolfCandidate.F5_2871.Salt97.AdaptivePoissonDom

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Polynomial
open ShrincsGolfCandidate.F5_2871.Salt97.ShortR (firstAccepted)
open ShrincsGolfCandidate.F5_2871.Salt97.ShortRAdaptive
  (off window Uset firstAccepted_spec sum_window_geom_le bw)

/-! ## 1. The coefficientwise order on `ℝ[X]` -/

/-- Coefficientwise `≤`. -/
def PLe (P R : ℝ[X]) : Prop := ∀ k, P.coeff k ≤ R.coeff k

/-- All coefficients are nonnegative. -/
def PNN (P : ℝ[X]) : Prop := ∀ k, 0 ≤ P.coeff k

theorem PLe.refl (P : ℝ[X]) : PLe P P := fun _ => le_rfl

theorem PLe.of_eq {P R : ℝ[X]} (h : P = R) : PLe P R := h ▸ PLe.refl P

theorem PLe.trans {P Q R : ℝ[X]} (h1 : PLe P Q) (h2 : PLe Q R) : PLe P R := fun k => (h1 k).trans (h2 k)

theorem PLe.add {P Q R S : ℝ[X]} (h1 : PLe P Q) (h2 : PLe R S) : PLe (P + R) (Q + S) := fun k => by
  simp only [coeff_add]; exact add_le_add (h1 k) (h2 k)

theorem PLe.sum {ι : Type*} (s : Finset ι) {f g : ι → ℝ[X]} (h : ∀ i ∈ s, PLe (f i) (g i)) :
    PLe (∑ i ∈ s, f i) (∑ i ∈ s, g i) := fun k => by
  simp only [finsetSum_coeff]; exact sum_le_sum fun i hi => h i hi k

theorem PLe.mul_right {P Q R : ℝ[X]} (h : PLe P Q) (hR : PNN R) : PLe (P * R) (Q * R) := fun k => by
  simp only [coeff_mul]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x.1) (hR x.2)

theorem PLe.mul_left {P Q R : ℝ[X]} (h : PLe P Q) (hR : PNN R) : PLe (R * P) (R * Q) := by
  rw [mul_comm R P, mul_comm R Q]; exact h.mul_right hR

theorem PLe.mul {P Q R S : ℝ[X]} (h1 : PLe P Q) (h2 : PLe R S) (hP : PNN P) (hS : PNN S) :
    PLe (P * R) (Q * S) := (h2.mul_left hP).trans (h1.mul_right hS)

theorem pnn_C {c : ℝ} (hc : 0 ≤ c) : PNN (C c) := fun k => by
  rw [coeff_C]; split_ifs <;> simp [hc]

theorem pnn_one : PNN 1 := by rw [← C_1]; exact pnn_C zero_le_one

theorem pnn_X : PNN (X : ℝ[X]) := fun k => by rw [coeff_X]; split_ifs <;> norm_num

theorem PNN.add {P Q : ℝ[X]} (hP : PNN P) (hQ : PNN Q) : PNN (P + Q) := fun k => by
  rw [coeff_add]; exact add_nonneg (hP k) (hQ k)

theorem PNN.mul {P Q : ℝ[X]} (hP : PNN P) (hQ : PNN Q) : PNN (P * Q) := fun k => by
  rw [coeff_mul]; exact sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)

theorem PNN.pow {P : ℝ[X]} (hP : PNN P) (j : ℕ) : PNN (P ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact pnn_one
  | succ j ih => rw [pow_succ]; exact ih.mul hP

theorem PNN.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ[X]} (h : ∀ i ∈ s, PNN (f i)) :
    PNN (∑ i ∈ s, f i) := fun k => by
  rw [finsetSum_coeff]; exact sum_nonneg fun i hi => h i hi k

theorem PNN.prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ[X]} (h : ∀ i ∈ s, PNN (f i)) :
    PNN (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact pnn_one
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem PLe.prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ[X]}
    (h : ∀ i ∈ s, PLe (f i) (g i)) (hf : ∀ i ∈ s, PNN (f i)) (hg : ∀ i ∈ s, PNN (g i)) :
    PLe (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => exact PLe.refl _
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact PLe.mul (h a (mem_insert_self a s))
      (ih (fun i hi => h i (mem_insert_of_mem hi)) (fun i hi => hf i (mem_insert_of_mem hi))
        (fun i hi => hg i (mem_insert_of_mem hi)))
      (hf a (mem_insert_self a s)) (PNN.prod s fun i hi => hg i (mem_insert_of_mem hi))

theorem ple_self_add (P : ℝ[X]) {Q : ℝ[X]} (hQ : PNN Q) : PLe P (P + Q) := fun k => by
  rw [coeff_add]; linarith [hQ k]

theorem pnn_lin {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : PNN (C a + C b * X) :=
  (pnn_C ha).add ((pnn_C hb).mul pnn_X)

theorem ple_lin {a b b' : ℝ} (h : b ≤ b') : PLe (C a + C b * X) (C a + C b' * X) := fun k => by
  simp only [coeff_add, coeff_C_mul_X]
  split_ifs <;> linarith

/-- `1 ≼ (1 + cX)^j`. -/
theorem one_ple_pow {c : ℝ} (hc : 0 ≤ c) (j : ℕ) : PLe 1 ((1 + C c * X) ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact PLe.refl 1
  | succ j ih =>
    have hP : PNN ((1 + C c * X) ^ j) := (pnn_one.add ((pnn_C hc).mul pnn_X)).pow j
    rw [pow_succ, mul_add, mul_one]
    exact ih.trans (ple_self_add _ (hP.mul ((pnn_C hc).mul pnn_X)))

theorem pnn_lin_pow {c : ℝ} (hc : 0 ≤ c) (j : ℕ) : PNN ((1 + C c * X) ^ j) :=
  (pnn_one.add ((pnn_C hc).mul pnn_X)).pow j

theorem ple_pow_mono {c : ℝ} (hc : 0 ≤ c) {i j : ℕ} (hij : i ≤ j) :
    PLe ((1 + C c * X) ^ i) ((1 + C c * X) ^ j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add]
  have := (one_ple_pow hc k).mul_left (pnn_lin_pow hc i)
  rwa [mul_one] at this

/-- The `X^j` coefficient of `(1 + cX)^Q` is `C(Q, j)·c^j`. -/
theorem coeff_lin_pow (c : ℝ) (Q j : ℕ) : ((1 + C c * X) ^ Q).coeff j = (Q.choose j : ℝ) * c ^ j := by
  induction Q generalizing j with
  | zero => cases j <;> simp [coeff_one]
  | succ Q ih =>
    rw [pow_succ, mul_add, mul_one, coeff_add, ← mul_assoc, mul_comm _ (C c), mul_assoc, coeff_C_mul]
    cases j with
    | zero => simp [ih]
    | succ j =>
      rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
      ring

/-- Evaluation at `t ≥ 0` is monotone for `≼`. -/
theorem PLe.eval_le {P R : ℝ[X]} (h : PLe P R) {t : ℝ} (ht : 0 ≤ t) : P.eval t ≤ R.eval t := by
  set N := max P.natDegree R.natDegree + 1
  rw [eval_eq_sum_range' (n := N) (by omega) t, eval_eq_sum_range' (n := N) (by omega) t]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (pow_nonneg ht i)

/-! ## 2. Product weights over answer patterns -/

section Weights

variable {G : Type*} [Fintype G] [DecidableEq G] {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Product weight `∏ₓ w x (a x)`. -/
def mu (w : G → Ω → ℝ) (a : G → Ω) : ℝ := ∏ x, w x (a x)

theorem mu_nonneg {w : G → Ω → ℝ} (hw : ∀ y b, 0 ≤ w y b) (a : G → Ω) : 0 ≤ mu w a :=
  prod_nonneg fun y _ => hw y (a y)

/-- Restrict the weight at `x` to the answer `b`. -/
def restrictW (w : G → Ω → ℝ) (x : G) (b : Ω) : G → Ω → ℝ :=
  fun y c => if y = x then (if c = b then w y c else 0) else w y c

theorem restrictW_nonneg {w : G → Ω → ℝ} (hw : ∀ y b, 0 ≤ w y b) (x : G) (b : Ω) :
    ∀ y c, 0 ≤ restrictW w x b y c := by
  intro y c; unfold restrictW; split_ifs <;> first | exact hw y c | exact le_rfl

theorem mu_restrictW (w : G → Ω → ℝ) (x : G) (b : Ω) (a : G → Ω) :
    mu (restrictW w x b) a = mu w a * (if a x = b then 1 else 0) := by
  unfold mu restrictW
  by_cases h : a x = b
  · rw [if_pos h, mul_one]
    refine prod_congr rfl fun y _ => ?_
    by_cases hy : y = x
    · subst hy; simp [h]
    · simp [hy]
  · rw [if_neg h, mul_zero]
    exact prod_eq_zero (mem_univ x) (by simp [h])

/-- Sum over patterns of a product weight times a product multiplier. -/
theorem sum_mu_mul (w c : G → Ω → ℝ) :
    ∑ a, mu w a * ∏ x, c x (a x) = ∏ x, ∑ b, w x b * c x b := by
  unfold mu
  simp_rw [← prod_mul_distrib]
  exact (Fintype.prod_sum (fun x b => w x b * c x b)).symm

theorem sum_mu (w : G → Ω → ℝ) : ∑ a, mu w a = ∏ x, ∑ b, w x b := by
  have := sum_mu_mul w (fun _ _ => 1)
  simpa using this

end Weights

/-! ## 3. The multi-message adaptive game and the generic domination theorem -/

/-- Per-message sample: the answer pattern of `H_msg(·, m)` and the unobserved PRF start `R₀(m)`. -/
abbrev Smp (G Ω : Type*) := (G → Ω) × G

/-- An adaptive adversary: query `H_msg(x, m)` and branch on the answer, ask for the signature of `m` and branch on
    the signer's output `(R_acc, H_msg(R_acc, m))` (`none` if no point in the window was accepted), or stop. -/
inductive GTree (M G Ω : Type*) where
  | leaf : GTree M G Ω
  | query (m : M) (x : G) (k : Ω → GTree M G Ω) : GTree M G Ω
  | sign (m : M) (k : Option (G × Ω) → GTree M G Ω) : GTree M G Ω

section Game

variable {M : Type*} [Fintype M] [DecidableEq M]
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable (acc : Ω → Bool) (d : G) (T : ℕ)

/-- The counter-mode signer: the first accepted point among `R₀, R₀ + d, …, R₀ + (T − 1)•d`. -/
def fA (a : G → Ω) (R₀ : G) : Option G := firstAccepted (off d) T (fun z => acc (a z)) R₀

/-- The signature's randomizer and digest. -/
def sigOut (s : Smp G Ω) : Option (G × Ω) := (fA acc d T s.1 s.2).map fun r => (r, s.1 r)

variable (hitP : Finset G → Option (G × Ω) → Bool)

/-- Early-hit indicator of a signature query on `m` with output `v` (`0` if `m` was signed before). -/
def hitN (S : M → Finset G) (D : Finset M) (m : M) (v : Option (G × Ω)) : ℕ :=
  if m ∈ D then 0 else if hitP (S m) v then 1 else 0

/-- Number of early hits along the path of `ξ` (`S m` = points queried on `m`, `D` = signed messages). -/
def Kc : GTree M G Ω → (M → Finset G) → Finset M → (M → Smp G Ω) → ℕ
  | .leaf, _, _, _ => 0
  | .query m x k, S, D, ξ => Kc (k ((ξ m).1 x)) (Function.update S m (insert x (S m))) D ξ
  | .sign m k, S, D, ξ =>
      hitN hitP S D m (sigOut acc d T (ξ m)) + Kc (k (sigOut acc d T (ξ m))) S (insert m D) ξ

/-- Maximal number of `H_msg` queries on a path. -/
def qb : GTree M G Ω → ℕ
  | .leaf => 0
  | .query _ _ k => 1 + univ.sup fun b => qb (k b)
  | .sign _ k => univ.sup fun o => qb (k o)

/-- Weighted sum `Σ_ξ (∏_m ω m (ξ m)) • F ξ` (the expectation when `ω m` are probability laws). -/
def Ex (ω : M → Smp G Ω → ℝ) (F : (M → Smp G Ω) → ℝ[X]) : ℝ[X] :=
  ∑ ξ, C (∏ m, ω m (ξ m)) * F ξ

variable (Φ : Finset G → Smp G Ω → ℝ)

/-- Per-message multiplier of the potential: `1` once signed, `1 + Φ·X` before. -/
def gf (S : M → Finset G) (D : Finset M) (m : M) (s : Smp G Ω) : ℝ[X] :=
  if m ∈ D then 1 else 1 + C (Φ (S m) s) * X

/-- `E_m[gf m]`. -/
def fac (ω : M → Smp G Ω → ℝ) (S : M → Finset G) (D : Finset M) (m : M) : ℝ[X] :=
  ∑ s, C (ω m s) * gf Φ S D m s

/-- Admissible weights: nonnegative, and for every unsigned message a product weight that is `ν` off the queried
    set (arbitrary on it: the adversary's information) times the uniform law of `R₀`. -/
def Adm (ν : Ω → ℝ) (ω : M → Smp G Ω → ℝ) (S : M → Finset G) (D : Finset M) : Prop :=
  (∀ m s, 0 ≤ ω m s) ∧ ∀ m, m ∉ D → ∃ w : G → Ω → ℝ, (∀ y b, 0 ≤ w y b) ∧ (∀ y, y ∉ S m → w y = ν) ∧
    ∀ s, ω m s = mu w s.1 / Fintype.card G

/-- Hypotheses on a potential `Φ` (per message, a function of the queried set and the full sample). -/
structure PotHyp (ν : Ω → ℝ) (c : ℝ) : Prop where
  c_nonneg : 0 ≤ c
  nonneg : ∀ S s, 0 ≤ Φ S s
  leaf : ∀ (S : Finset G) (w : G → Ω → ℝ), (∀ y b, 0 ≤ w y b) → (∀ y, y ∉ S → w y = ν) →
    ∑ s : Smp G Ω, mu w s.1 / Fintype.card G * (if hitP S (sigOut acc d T s) then 1 else 0) ≤
      ∑ s : Smp G Ω, mu w s.1 / Fintype.card G * Φ S s
  step : ∀ (S : Finset G) (w : G → Ω → ℝ) (x : G), (∀ y b, 0 ≤ w y b) → (∀ y, y ∉ S → w y = ν) → x ∉ S →
    ∑ s : Smp G Ω, mu w s.1 / Fintype.card G * Φ (insert x S) s ≤
      ∑ s : Smp G Ω, mu w s.1 / Fintype.card G * Φ S s + c * ∑ s : Smp G Ω, mu w s.1 / Fintype.card G

/-! ### Bookkeeping lemmas -/

omit [AddCommGroup G] in
theorem ex_prod (ω : M → Smp G Ω → ℝ) (g : M → Smp G Ω → ℝ[X]) :
    Ex ω (fun ξ => ∏ m, g m (ξ m)) = ∏ m, ∑ s, C (ω m s) * g m s := by
  unfold Ex
  rw [Fintype.prod_sum (fun m s => C (ω m s) * g m s)]
  refine sum_congr rfl fun ξ _ => ?_
  rw [map_prod, ← prod_mul_distrib]

omit [AddCommGroup G] in
theorem ex_mul_left (ω : M → Smp G Ω → ℝ) (P : ℝ[X]) (F : (M → Smp G Ω) → ℝ[X]) :
    Ex ω (fun ξ => P * F ξ) = P * Ex ω F := by
  unfold Ex; rw [mul_sum]; exact sum_congr rfl fun ξ _ => by ring

/-- Split the weight of message `m` according to an observable `o` of its sample. -/
def splitW {β : Type*} [DecidableEq β] (ω : M → Smp G Ω → ℝ) (m : M) (o : Smp G Ω → β) (b : β) :
    M → Smp G Ω → ℝ :=
  fun m' s => if m' = m then ω m' s * (if o s = b then 1 else 0) else ω m' s

omit [Fintype M] [AddCommGroup G] in
theorem splitW_ne {β : Type*} [DecidableEq β] (ω : M → Smp G Ω → ℝ) {m m' : M} (o : Smp G Ω → β) (b : β)
    (h : m' ≠ m) : splitW ω m o b m' = ω m' := by
  funext s; simp [splitW, h]

theorem splitW_nonneg {β : Type*} [DecidableEq β] {ω : M → Smp G Ω → ℝ} (hω : ∀ m s, 0 ≤ ω m s) (m : M)
    (o : Smp G Ω → β) (b : β) : ∀ m' s, 0 ≤ splitW ω m o b m' s := by
  intro m' s; unfold splitW; split_ifs <;> simp [hω]

omit [AddCommGroup G] in
theorem prod_splitW {β : Type*} [DecidableEq β] (ω : M → Smp G Ω → ℝ) (m : M) (o : Smp G Ω → β) (b : β)
    (ξ : M → Smp G Ω) :
    ∏ m', splitW ω m o b m' (ξ m') = (∏ m', ω m' (ξ m')) * (if o (ξ m) = b then 1 else 0) := by
  have h : ∀ m', splitW ω m o b m' (ξ m') =
      ω m' (ξ m') * (if m' = m then (if o (ξ m') = b then (1 : ℝ) else 0) else 1) := by
    intro m'; unfold splitW; by_cases hm : m' = m <;> simp [hm]
  simp_rw [h, prod_mul_distrib, prod_ite_eq' univ m (fun m' => if o (ξ m') = b then (1 : ℝ) else 0),
    if_pos (mem_univ m)]

omit [AddCommGroup G] in
theorem ex_split {β : Type*} [Fintype β] [DecidableEq β] (ω : M → Smp G Ω → ℝ) (m : M) (o : Smp G Ω → β)
    (F : (M → Smp G Ω) → ℝ[X]) : Ex ω F = ∑ b, Ex (splitW ω m o b) F := by
  unfold Ex
  rw [sum_comm]
  refine sum_congr rfl fun ξ _ => ?_
  simp_rw [prod_splitW, map_mul, mul_assoc, ← mul_sum, ← sum_mul, ← map_sum,
    sum_ite_eq univ (o (ξ m)) (fun _ => (1 : ℝ)), if_pos (mem_univ _), map_one, one_mul]

omit [AddCommGroup G] in
theorem ex_splitW_congr {β : Type*} [DecidableEq β] (ω : M → Smp G Ω → ℝ) (m : M) (o : Smp G Ω → β) (b : β)
    {F F' : (M → Smp G Ω) → ℝ[X]} (h : ∀ ξ, o (ξ m) = b → F ξ = F' ξ) :
    Ex (splitW ω m o b) F = Ex (splitW ω m o b) F' := by
  unfold Ex
  refine sum_congr rfl fun ξ _ => ?_
  rw [prod_splitW]
  by_cases hb : o (ξ m) = b
  · rw [h ξ hb]
  · simp [hb]

theorem fac_eq_ex (ω : M → Smp G Ω → ℝ) (S : M → Finset G) (D : Finset M) :
    ∏ m, fac Φ ω S D m = Ex ω (fun ξ => ∏ m, gf Φ S D m (ξ m)) := by
  rw [ex_prod]; rfl

theorem pnn_gf (hΦ : ∀ S s, 0 ≤ Φ S s) (S : M → Finset G) (D : Finset M) (m : M) (s : Smp G Ω) :
    PNN (gf Φ S D m s) := by
  unfold gf; split_ifs
  · exact pnn_one
  · exact pnn_one.add ((pnn_C (hΦ _ _)).mul pnn_X)

theorem pnn_fac (hΦ : ∀ S s, 0 ≤ Φ S s) {ω : M → Smp G Ω → ℝ} (hω : ∀ m s, 0 ≤ ω m s)
    (S : M → Finset G) (D : Finset M) (m : M) : PNN (fac Φ ω S D m) :=
  PNN.sum _ fun s _ => (pnn_C (hω m s)).mul (pnn_gf Φ hΦ S D m s)

theorem pnn_prod_fac (hΦ : ∀ S s, 0 ≤ Φ S s) {ω : M → Smp G Ω → ℝ} (hω : ∀ m s, 0 ≤ ω m s)
    (S : M → Finset G) (D : Finset M) : PNN (∏ m, fac Φ ω S D m) :=
  PNN.prod _ fun m _ => pnn_fac Φ hΦ hω S D m

/-- `Σ_s C(a s)·(1 + C(b s)·X) = C(Σ a) + C(Σ a·b)·X`. -/
theorem sum_lin (a b : Smp G Ω → ℝ) :
    ∑ s, C (a s) * (1 + C (b s) * X) = C (∑ s, a s) + C (∑ s, a s * b s) * X := by
  simp only [mul_add, mul_one, sum_add_distrib, map_sum, map_mul, sum_mul]
  congr 1
  exact sum_congr rfl fun s _ => by ring

/-- Replace one factor of a product over messages. -/
theorem prod_replace {f g : M → ℝ[X]} (m : M) (hfg : ∀ m', m' ≠ m → f m' = g m') :
    ∏ m', f m' = f m * ∏ m' ∈ univ.erase m, g m' := by
  rw [← mul_prod_erase univ f (mem_univ m)]
  congr 1
  exact prod_congr rfl fun m' hm' => hfg m' (ne_of_mem_erase hm')

/-! ### The domination theorem -/

variable {acc d T hitP Φ}

theorem domination {ν : Ω → ℝ} {c : ℝ} (hP : PotHyp acc d T hitP Φ ν c) (t : GTree M G Ω) :
    ∀ (S : M → Finset G) (D : Finset M) (ω : M → Smp G Ω → ℝ), Adm ν ω S D →
      PLe (Ex ω fun ξ => (1 + X) ^ Kc acc d T hitP t S D ξ)
        ((1 + C c * X) ^ qb t * ∏ m, fac Φ ω S D m) := by
  have hc := hP.c_nonneg
  have hΦ := hP.nonneg
  induction t with
  | leaf =>
    intro S D ω hadm
    simp only [Kc, pow_zero, qb, one_mul]
    have h1 : Ex ω (fun _ => (1 : ℝ[X])) = ∏ m, ∑ s, C (ω m s) * 1 := by
      rw [← ex_prod]; simp
    rw [h1]
    refine PLe.prod _ (fun m _ => PLe.sum _ fun s _ => ?_) (fun m _ => PNN.sum _ fun s _ =>
      (pnn_C (hadm.1 m s)).mul pnn_one) (fun m _ => pnn_fac Φ hΦ hadm.1 S D m)
    refine PLe.mul_left ?_ (pnn_C (hadm.1 m s))
    unfold gf; split_ifs
    · exact PLe.refl 1
    · exact ple_self_add 1 ((pnn_C (hΦ _ _)).mul pnn_X)
  | query m x k ih =>
    intro S D ω hadm
    set S' := Function.update S m (insert x (S m)) with hS'
    set U := univ.sup fun b => qb (k b)
    -- 1. split on the answer at `x`
    have hsplit : (Ex ω fun ξ => (1 + X) ^ Kc acc d T hitP (.query m x k) S D ξ) =
        ∑ b, Ex (splitW ω m (fun s => s.1 x) b) (fun ξ => (1 + X) ^ Kc acc d T hitP (k b) S' D ξ) := by
      rw [ex_split ω m (fun s => s.1 x)]
      refine sum_congr rfl fun b _ => ex_splitW_congr _ _ _ _ fun ξ hb => ?_
      simp only [Kc]; rw [hb]
    rw [hsplit]
    -- 2. induction hypothesis on every branch
    have hadm' : ∀ b, Adm ν (splitW ω m (fun s => s.1 x) b) S' D := by
      intro b
      refine ⟨splitW_nonneg hadm.1 m _ b, fun m' hm' => ?_⟩
      · obtain ⟨w, hw0, hwν, hwω⟩ := hadm.2 m' hm'
        by_cases hmm : m' = m
        · subst hmm
          refine ⟨restrictW w x b, restrictW_nonneg hw0 x b, fun y hy => ?_, fun s => ?_⟩
          · have hy' : y ∉ insert x (S m') := by simpa [hS'] using hy
            have hyx : y ≠ x := fun h => hy' (by rw [h]; exact mem_insert_self x _)
            funext c'; simp [restrictW, hyx, hwν y (fun h => hy' (mem_insert_of_mem h))]
          · simp only [splitW, hwω, mu_restrictW, ↓reduceIte]; ring
        · refine ⟨w, hw0, fun y hy => hwν y (by simpa [hS', hmm] using hy), fun s => ?_⟩
          rw [splitW_ne _ _ _ hmm]; exact hwω s
    have hb : ∀ b, PLe (Ex (splitW ω m (fun s => s.1 x) b) fun ξ => (1 + X) ^ Kc acc d T hitP (k b) S' D ξ)
        ((1 + C c * X) ^ U * ∏ m', fac Φ (splitW ω m (fun s => s.1 x) b) S' D m') := by
      intro b
      refine (ih b S' D _ (hadm' b)).trans (PLe.mul_right (ple_pow_mono hc ?_)
        (pnn_prod_fac Φ hΦ (hadm' b).1 S' D))
      exact le_sup (f := fun b => qb (k b)) (mem_univ b)
    refine (PLe.sum _ fun b _ => hb b).trans ?_
    -- 3. recombine the branches
    have hrec : ∑ b, (1 + C c * X) ^ U * ∏ m', fac Φ (splitW ω m (fun s => s.1 x) b) S' D m' =
        (1 + C c * X) ^ U * ∏ m', fac Φ ω S' D m' := by
      rw [← mul_sum]; congr 1
      simp_rw [fac_eq_ex]
      exact (ex_split ω m (fun s => s.1 x) _).symm
    rw [hrec]
    -- 4. the potential step on message `m`
    have hother : ∀ m', m' ≠ m → fac Φ ω S' D m' = fac Φ ω S D m' := by
      intro m' hm'; simp [fac, gf, hS', hm']
    have hstepm : PLe (fac Φ ω S' D m) ((1 + C c * X) * fac Φ ω S D m) := by
      have hfacP : PNN (fac Φ ω S D m) := pnn_fac Φ hΦ hadm.1 S D m
      have hgrow : PLe (fac Φ ω S D m) ((1 + C c * X) * fac Φ ω S D m) := by
        rw [add_mul, one_mul]; exact ple_self_add _ (((pnn_C hc).mul pnn_X).mul hfacP)
      by_cases hmD : m ∈ D
      · have : fac Φ ω S' D m = fac Φ ω S D m := by simp [fac, gf, hmD]
        rw [this]; exact hgrow
      by_cases hxS : x ∈ S m
      · have : fac Φ ω S' D m = fac Φ ω S D m := by
          simp [fac, gf, hS', insert_eq_of_mem hxS]
        rw [this]; exact hgrow
      obtain ⟨w, hw0, hwν, hwω⟩ := hadm.2 m hmD
      have hstep := hP.step (S m) w x hw0 hwν hxS
      simp only [fac, gf, if_neg hmD, hS', Function.update_self]
      rw [sum_lin, sum_lin]
      simp_rw [hwω]
      set Z := ∑ s : Smp G Ω, mu w s.1 / Fintype.card G
      set P := ∑ s : Smp G Ω, mu w s.1 / Fintype.card G * Φ (S m) s
      have hPnn : 0 ≤ P := sum_nonneg fun s _ =>
        mul_nonneg (div_nonneg (mu_nonneg hw0 _) (Nat.cast_nonneg _)) (hΦ _ _)
      have hexp : (1 + C c * X) * (C Z + C P * X) = (C Z + C (P + c * Z) * X) + C (c * P) * X ^ 2 := by
        simp only [map_add, map_mul]; ring
      rw [hexp]
      exact (ple_lin hstep).trans (ple_self_add _ ((pnn_C (mul_nonneg hc hPnn)).mul (pnn_X.pow 2)))
    have hprod : PLe (∏ m', fac Φ ω S' D m') ((1 + C c * X) * ∏ m', fac Φ ω S D m') := by
      rw [prod_replace m hother, ← mul_prod_erase univ (fac Φ ω S D) (mem_univ m), ← mul_assoc]
      exact hstepm.mul_right (PNN.prod _ fun m' _ => pnn_fac Φ hΦ hadm.1 S D m')
    have := hprod.mul_left (pnn_lin_pow hc U)
    refine this.trans (PLe.of_eq ?_)
    simp only [qb]; rw [pow_add, pow_one]; ring
  | sign m k ih =>
    intro S D ω hadm
    set o : Smp G Ω → Option (G × Ω) := sigOut acc d T
    set U := univ.sup fun v => qb (k v)
    set D' := insert m D
    have hsplit : (Ex ω fun ξ => (1 + X) ^ Kc acc d T hitP (.sign m k) S D ξ) =
        ∑ v, (1 + X) ^ hitN hitP S D m v * Ex (splitW ω m o v) (fun ξ => (1 + X) ^ Kc acc d T hitP (k v) S D' ξ) := by
      rw [ex_split ω m o]
      refine sum_congr rfl fun v _ => ?_
      rw [← ex_mul_left]
      refine ex_splitW_congr _ _ _ _ fun ξ hv => ?_
      simp only [Kc]; rw [pow_add]; simp only [o] at hv; rw [hv]
    rw [hsplit]
    have hadm' : ∀ v, Adm ν (splitW ω m o v) S D' := by
      intro v
      refine ⟨splitW_nonneg hadm.1 m o v, fun m' hm' => ?_⟩
      · have hne : m' ≠ m := fun h' => hm' (h' ▸ mem_insert_self m D)
        obtain ⟨w, hw0, hwν, hwω⟩ := hadm.2 m' (fun h' => hm' (mem_insert_of_mem h'))
        exact ⟨w, hw0, hwν, fun s => by rw [splitW_ne _ _ _ hne]; exact hwω s⟩
    have hv : ∀ v, PLe ((1 + X) ^ hitN hitP S D m v * Ex (splitW ω m o v) fun ξ => (1 + X) ^ Kc acc d T hitP (k v) S D' ξ)
        ((1 + X) ^ hitN hitP S D m v * ((1 + C c * X) ^ U * ∏ m', fac Φ (splitW ω m o v) S D' m')) := by
      intro v
      refine PLe.mul_left ((ih v S D' _ (hadm' v)).trans (PLe.mul_right (ple_pow_mono hc ?_)
        (pnn_prod_fac Φ hΦ (hadm' v).1 S D'))) ((pnn_one.add pnn_X).pow _)
      exact le_sup (f := fun v => qb (k v)) (mem_univ v)
    refine (PLe.sum _ fun v _ => hv v).trans ?_
    -- recombine: the `m`-factor becomes `E_m[(1 + X)^{hit}]`
    have hrec : ∑ v, (1 + X) ^ hitN hitP S D m v * ((1 + C c * X) ^ U * ∏ m', fac Φ (splitW ω m o v) S D' m') =
        (1 + C c * X) ^ U * ∏ m', ∑ s, C (ω m' s) *
          (if m' = m then (1 + X) ^ hitN hitP S D m (o s) else gf Φ S D m' s) := by
      have e1 : ∀ v, (1 + X) ^ hitN hitP S D m v * ((1 + C c * X) ^ U * ∏ m', fac Φ (splitW ω m o v) S D' m') =
          (1 + C c * X) ^ U * Ex (splitW ω m o v) (fun ξ => (1 + X) ^ hitN hitP S D m (o (ξ m)) *
            ∏ m', gf Φ S D' m' (ξ m')) := by
        intro v
        calc (1 + X) ^ hitN hitP S D m v * ((1 + C c * X) ^ U * ∏ m', fac Φ (splitW ω m o v) S D' m')
            = (1 + C c * X) ^ U * ((1 + X) ^ hitN hitP S D m v *
                Ex (splitW ω m o v) (fun ξ => ∏ m', gf Φ S D' m' (ξ m'))) := by rw [fac_eq_ex]; ring
          _ = (1 + C c * X) ^ U * Ex (splitW ω m o v)
                (fun ξ => (1 + X) ^ hitN hitP S D m v * ∏ m', gf Φ S D' m' (ξ m')) := by rw [ex_mul_left]
          _ = _ := by
                rw [ex_splitW_congr _ _ _ v (F' := fun ξ => (1 + X) ^ hitN hitP S D m (o (ξ m)) *
                  ∏ m', gf Φ S D' m' (ξ m')) (fun ξ hv' => by rw [hv'])]
      simp_rw [e1]
      rw [← mul_sum, ← ex_split ω m o,
        ← ex_prod ω (fun m' s => if m' = m then (1 + X) ^ hitN hitP S D m (o s) else gf Φ S D m' s)]
      congr 1
      unfold Ex
      refine sum_congr rfl fun ξ _ => ?_
      congr 1
      have : ∀ m', (if m' = m then (1 + X) ^ hitN hitP S D m (o (ξ m')) else gf Φ S D m' (ξ m')) =
          gf Φ S D' m' (ξ m') * (if m' = m then (1 + X) ^ hitN hitP S D m (o (ξ m')) else 1) := by
        intro m'
        by_cases hm : m' = m
        · subst hm; simp [gf, D']
        · simp [gf, D', hm]
      simp_rw [this, prod_mul_distrib, prod_ite_eq' univ m (fun m' => (1 + X) ^ hitN hitP S D m (o (ξ m'))),
        if_pos (mem_univ m)]
      ring
    rw [hrec]
    refine PLe.mul_left ?_ (pnn_lin_pow hc U)
    refine PLe.prod _ (fun m' _ => ?_) (fun m' _ => PNN.sum _ fun s _ => (pnn_C (hadm.1 m' s)).mul ?_)
      (fun m' _ => pnn_fac Φ hΦ hadm.1 S D m')
    · by_cases hm : m' = m
      · subst hm
        simp only [↓reduceIte]
        by_cases hmD : m' ∈ D
        · refine PLe.of_eq (sum_congr rfl fun s _ => ?_)
          simp [hitN, gf, hmD]
        obtain ⟨w, hw0, hwν, hwω⟩ := hadm.2 m' hmD
        have hleaf := hP.leaf (S m') w hw0 hwν
        simp only [fac, gf, if_neg hmD]
        have hpow : ∀ s, (1 + X : ℝ[X]) ^ hitN hitP S D m' (o s) =
            1 + C (if hitP (S m') (sigOut acc d T s) then 1 else 0) * X := by
          intro s
          simp only [hitN, if_neg hmD, o]
          split_ifs <;> simp
        simp_rw [hpow]
        rw [sum_lin, sum_lin]
        simp_rw [hwω]
        exact ple_lin hleaf
      · simp only [if_neg hm]; exact PLe.refl _
    · by_cases hm : m' = m
      · simp only [if_pos hm]; exact (pnn_one.add pnn_X).pow _
      · simp only [if_neg hm]; exact pnn_gf Φ hΦ S D m' s

/-! ### From the generating polynomial to factorial moments, tails and the MGF -/

/-- The honest law of the whole sample: every pattern IID `ν`, every `R₀` uniform. -/
def P0 (ν : Ω → ℝ) (ξ : M → Smp G Ω) : ℝ := ∏ m, mu (fun _ => ν) (ξ m).1 / Fintype.card G

/-- Number of early hits of the adversary `t` (started with nothing queried and nothing signed). -/
def earlyHits (acc : Ω → Bool) (d : G) (T : ℕ) (hitP : Finset G → Option (G × Ω) → Bool) (t : GTree M G Ω)
    (ξ : M → Smp G Ω) : ℕ :=
  Kc acc d T hitP t (fun _ => ∅) ∅ ξ

omit [AddCommGroup G] in
theorem P0_nonneg {ν : Ω → ℝ} (hν0 : ∀ b, 0 ≤ ν b) (ξ : M → Smp G Ω) : 0 ≤ P0 ν ξ :=
  prod_nonneg fun m _ => div_nonneg (mu_nonneg (fun _ b => hν0 b) _) (Nat.cast_nonneg _)

theorem sum_smp_one {ν : Ω → ℝ} (hν : ∑ b, ν b = 1) :
    ∑ s : Smp G Ω, mu (fun _ => ν) s.1 / Fintype.card G = 1 := by
  have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have h1 : ∀ a : G → Ω, (Fintype.card G : ℝ) * (mu (fun _ => ν) a / Fintype.card G) = mu (fun _ => ν) a :=
    fun a => by field_simp
  simp_rw [h1, sum_mu]
  simp [hν]

theorem P0_sum {ν : Ω → ℝ} (hν : ∑ b, ν b = 1) : ∑ ξ : M → Smp G Ω, P0 ν ξ = 1 := by
  unfold P0
  have h := Fintype.prod_sum (fun (_ : M) (s : Smp G Ω) => mu (fun _ => ν) s.1 / Fintype.card G)
  rw [← h]
  simp [sum_smp_one hν]

/-- **Generating-polynomial domination** from the honest initial state. -/
theorem domination_init {ν : Ω → ℝ} {c : ℝ} (hP : PotHyp acc d T hitP Φ ν c) (hν : ∑ b, ν b = 1)
    (hν0 : ∀ b, 0 ≤ ν b) (hΦ0 : ∀ s, Φ ∅ s = 0) (t : GTree M G Ω) :
    PLe (∑ ξ, C (P0 ν ξ) * (1 + X) ^ earlyHits acc d T hitP t ξ) ((1 + C c * X) ^ qb t) := by
  set ω₀ : M → Smp G Ω → ℝ := fun _ s => mu (fun _ => ν) s.1 / Fintype.card G
  have hadm : Adm ν ω₀ (fun _ => ∅) ∅ :=
    ⟨fun _ _ => div_nonneg (mu_nonneg (fun _ b => hν0 b) _) (Nat.cast_nonneg _),
     fun _ _ => ⟨fun _ => ν, fun _ b => hν0 b, fun _ _ => rfl, fun _ => rfl⟩⟩
  have h := domination hP t (fun _ => ∅) ∅ ω₀ hadm
  have hfac : ∀ m, fac Φ ω₀ (fun _ => ∅) ∅ m = 1 := by
    intro m
    simp only [fac, gf, Finset.notMem_empty, if_false, hΦ0, map_zero, zero_mul, add_zero, mul_one]
    rw [← map_sum]
    simp only [ω₀]
    rw [sum_smp_one hν, map_one]
  simp only [hfac, prod_const_one, mul_one] at h
  exact h

/-- **Factorial moments**: `E[C(K, j)] ≤ C(Q, j)·c^j`. -/
theorem factorial_moment_le {ν : Ω → ℝ} {c : ℝ} (hP : PotHyp acc d T hitP Φ ν c) (hν : ∑ b, ν b = 1)
    (hν0 : ∀ b, 0 ≤ ν b) (hΦ0 : ∀ s, Φ ∅ s = 0) (t : GTree M G Ω) {Q : ℕ} (hQ : qb t ≤ Q) (j : ℕ) :
    ∑ ξ, P0 ν ξ * ((earlyHits acc d T hitP t ξ).choose j : ℝ) ≤ (Q.choose j : ℝ) * c ^ j := by
  have h := domination_init hP hν hν0 hΦ0 t j
  simp only [finsetSum_coeff, coeff_C_mul, coeff_one_add_X_pow, coeff_lin_pow] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hP.c_nonneg j))
  exact_mod_cast Nat.choose_le_choose j hQ

/-- **Tail bound**: `Pr[K ≥ j] ≤ C(Q, j)·c^j ≤ (Q·c)^j / j!`. -/
theorem tail_le {ν : Ω → ℝ} {c : ℝ} (hP : PotHyp acc d T hitP Φ ν c) (hν : ∑ b, ν b = 1)
    (hν0 : ∀ b, 0 ≤ ν b) (hΦ0 : ∀ s, Φ ∅ s = 0) (t : GTree M G Ω) {Q : ℕ} (hQ : qb t ≤ Q) (j : ℕ) :
    ∑ ξ, P0 ν ξ * (if j ≤ earlyHits acc d T hitP t ξ then (1 : ℝ) else 0) ≤ (Q.choose j : ℝ) * c ^ j ∧
      (Q.choose j : ℝ) * c ^ j ≤ ((Q : ℝ) * c) ^ j / j.factorial := by
  constructor
  · refine le_trans (sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left ?_ (P0_nonneg hν0 ξ))
      (factorial_moment_le hP hν hν0 hΦ0 t hQ j)
    split_ifs with hj
    · exact_mod_cast Nat.choose_pos hj
    · exact Nat.cast_nonneg _
  · rw [mul_pow, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div j Q) (pow_nonneg hP.c_nonneg j)

/-- **Poisson-MGF domination**: `E[z^K] ≤ (1 + (z − 1)c)^Q ≤ exp((z − 1)·c·Q)` for every `z ≥ 1`. -/
theorem mgf_le {ν : Ω → ℝ} {c : ℝ} (hP : PotHyp acc d T hitP Φ ν c) (hν : ∑ b, ν b = 1)
    (hν0 : ∀ b, 0 ≤ ν b) (hΦ0 : ∀ s, Φ ∅ s = 0) (t : GTree M G Ω) {Q : ℕ} (hQ : qb t ≤ Q) {z : ℝ}
    (hz : 1 ≤ z) :
    ∑ ξ, P0 ν ξ * z ^ earlyHits acc d T hitP t ξ ≤ (1 + (z - 1) * c) ^ Q ∧
      (1 + (z - 1) * c) ^ Q ≤ Real.exp ((z - 1) * c * Q) := by
  have hc := hP.c_nonneg
  have hz1 : 0 ≤ z - 1 := by linarith
  have h := (domination_init hP hν hν0 hΦ0 t).eval_le hz1
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X] at h
  have hbase : 1 ≤ 1 + (z - 1) * c := by nlinarith
  constructor
  · calc ∑ ξ, P0 ν ξ * z ^ earlyHits acc d T hitP t ξ
          = ∑ ξ, P0 ν ξ * (1 + (z - 1)) ^ earlyHits acc d T hitP t ξ := by
            refine sum_congr rfl fun ξ _ => ?_; congr 2; ring
        _ ≤ (1 + c * (z - 1)) ^ qb t := h
        _ = (1 + (z - 1) * c) ^ qb t := by ring
        _ ≤ (1 + (z - 1) * c) ^ Q := pow_le_pow_right₀ hbase hQ
  · calc (1 + (z - 1) * c) ^ Q ≤ Real.exp ((z - 1) * c) ^ Q := by
          refine pow_le_pow_left₀ (by linarith) ?_ Q
          linarith [Real.add_one_le_exp ((z - 1) * c)]
      _ = Real.exp ((z - 1) * c * Q) := by rw [← Real.exp_nat_mul]; ring_nf

end Game

/-! ## 4. The per-instance potential `W_L` and the RT3 instance -/

/-- RO answer: acceptance bit and instance label (digest index) in `Fin n`. -/
abbrev Ans (n : ℕ) := Bool × Fin n

section Instance

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (d : G) (T : ℕ)
variable {n : ℕ} (L : Finset (Fin n))

/-- Acceptance of an answer. -/
def accA : Ans n → Bool := Prod.fst

/-- The answer law: accepted w.p. `p`, label uniform on `Fin n` and independent of acceptance. -/
def νA (p : ℝ) (n : ℕ) : Ans n → ℝ := fun ω => bw p ω.1 / n

/-- Early hit with label in `L`: the signer's accepted point was queried and its label is in `L`. -/
def hitL (S : Finset G) : Option (G × Ans n) → Bool
  | some (r, ω) => decide (r ∈ S ∧ ω.2 ∈ L)
  | none => false

open Classical in
/-- The pathwise potential: `#{y : firstAccepted(y) = r, label(r) ∈ L, y ∈ S ∨ r ∈ S}`. -/
def Wc (S : Finset G) (a : G → Ans n) : ℕ :=
  (univ.filter fun y => ∃ r, fA accA d T a y = some r ∧ (a r).2 ∈ L ∧ (y ∈ S ∨ r ∈ S)).card

/-- The potential in probability units (`R₀` uniform on `G`). -/
def ΦL (S : Finset G) (s : Smp G (Ans n)) : ℝ := (Wc d T L S s.1 : ℝ) / Fintype.card G

theorem Wc_empty (a : G → Ans n) : Wc d T L ∅ a = 0 := by
  classical
  unfold Wc; rw [card_eq_zero, filter_eq_empty_iff]; simp

/-! ### Sums over one answer -/

variable {p : ℝ}

theorem sum_νA (hn : 0 < n) : ∑ ω : Ans n, νA p n ω = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [Fintype.sum_prod_type, νA, bw, Fintype.sum_bool, sum_const, card_univ, Fintype.card_fin, hn']
  field_simp; ring

theorem sum_νA_rej (hn : 0 < n) : ∑ ω : Ans n, νA p n ω * (if ω.1 = false then 1 else 0) = 1 - p := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [Fintype.sum_prod_type, νA, bw, sum_const, card_univ, Fintype.card_fin]
  field_simp

theorem sum_νA_accL (hn : 0 < n) :
    ∑ ω : Ans n, νA p n ω * (if ω.1 = true ∧ ω.2 ∈ L then 1 else 0) = p * L.card / n := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [νA, bw, true_and, if_true, Bool.false_eq_true, false_and, if_false, mul_zero, sum_const_zero,
    add_zero]
  rw [← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  ring

/-! ### Label symmetry at an unqueried point -/

/-- Relabel the answer at `r` by the transposition `(ℓ ℓ')`. -/
def relab (r : G) (ℓ ℓ' : Fin n) (a : G → Ans n) : G → Ans n :=
  Function.update a r ((a r).1, Equiv.swap ℓ ℓ' (a r).2)

theorem relab_invol (r : G) (ℓ ℓ' : Fin n) : Function.Involutive (relab r ℓ ℓ') := by
  intro a; funext z
  by_cases hz : z = r
  · subst hz; simp [relab]
  · simp [relab, hz]

theorem label_symm (hn : 0 < n) {w : G → Ans n → ℝ} {r : G} (hr : w r = νA p n) (F : (G → Bool) → ℝ)
    (ℓ : Fin n) :
    ∑ a, mu w a * F (fun z => (a z).1) * (if (a r).2 = ℓ then 1 else 0) =
      (1 / n) * ∑ a, mu w a * F (fun z => (a z).1) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set g : Fin n → ℝ := fun ℓ => ∑ a, mu w a * F (fun z => (a z).1) * (if (a r).2 = ℓ then 1 else 0)
  have key : ∀ ℓ ℓ', g ℓ = g ℓ' := by
    intro ℓ ℓ'
    refine Fintype.sum_equiv (relab_invol r ℓ ℓ').toPerm _ _ fun a => ?_
    simp only [Function.Involutive.coe_toPerm]
    have hmu : mu w (relab r ℓ ℓ' a) = mu w a := by
      unfold mu
      refine prod_congr rfl fun z _ => ?_
      by_cases hz : z = r
      · subst hz; simp [relab, hr, νA]
      · simp [relab, hz]
    have hF : (fun z => (relab r ℓ ℓ' a z).1) = fun z => (a z).1 := by
      funext z; by_cases hz : z = r
      · subst hz; simp [relab]
      · simp [relab, hz]
    have hl : (relab r ℓ ℓ' a r).2 = Equiv.swap ℓ ℓ' (a r).2 := by simp [relab]
    simp only [hmu, hF, hl]
    congr 1
    by_cases h1 : (a r).2 = ℓ
    · simp [h1]
    · have : Equiv.swap ℓ ℓ' (a r).2 ≠ ℓ' := by
        rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]; exact h1
      simp [h1, this]
  have htot : ∑ ℓ', g ℓ' = ∑ a, mu w a * F (fun z => (a z).1) := by
    simp only [g]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum, sum_ite_eq univ (a r).2 (fun _ => (1 : ℝ)), if_pos (mem_univ _), mul_one]
  have hconst : ∑ ℓ', g ℓ' = n * g ℓ := by
    rw [sum_congr rfl fun ℓ' _ => key ℓ' ℓ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  show g ℓ = _
  rw [← htot, hconst]; field_simp

/-! ### The pathwise step -/

open Classical in
theorem Wc_insert_le (S : Finset G) (a : G → Ans n) {x : G} :
    (Wc d T L (insert x S) a : ℝ) ≤ Wc d T L S a +
      ∑ r, (if r ∉ S ∧ fA accA d T a x = some r ∧ (a r).2 ∈ L then (1 : ℝ) else 0) +
      (if (a x).1 = true ∧ (a x).2 ∈ L then ((Uset d T S (fun z => (a z).1) x).card : ℝ) else 0) := by
  set P : Finset G → G → Prop := fun S' y => ∃ r, fA accA d T a y = some r ∧ (a r).2 ∈ L ∧ (y ∈ S' ∨ r ∈ S')
  set A1 : Finset G := (univ.filter fun r => r ∉ S ∧ fA accA d T a x = some r ∧ (a r).2 ∈ L).image fun _ => x
  set A2 : Finset G := if (a x).1 = true ∧ (a x).2 ∈ L then
    (Uset d T S (fun z => (a z).1) x).image (fun j => x - j • d) else ∅
  have hsub : univ.filter (P (insert x S)) ⊆ (univ.filter (P S) ∪ A1) ∪ A2 := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    obtain ⟨r, hfr, hrL, hins⟩ := hy
    by_cases hPS : P S y
    · exact mem_union_left _ (mem_union_left _ (by simpa using hPS))
    have hyS : y ∉ S := fun h => hPS ⟨r, hfr, hrL, Or.inl h⟩
    have hrS : r ∉ S := fun h => hPS ⟨r, hfr, hrL, Or.inr h⟩
    by_cases hyx : y = x
    · subst hyx
      refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨r, ?_, rfl⟩))
      simp [hrS, hfr, hrL]
    have hrx : r = x := by
      rcases hins with h | h
      · exact absurd ((mem_insert.mp h).resolve_right hyS) hyx
      · exact (mem_insert.mp h).resolve_right hrS
    subst hrx
    refine mem_union_right _ ?_
    obtain ⟨i, hiT, hAi, hprev, hreq⟩ := firstAccepted_spec d T hfr
    have hi0 : i ≠ 0 := by rintro rfl; apply hyx; rw [hreq]; simp
    have hacc : (a r).1 = true := by rw [hreq]; exact hAi
    simp only [A2, hacc, hrL, and_self, if_true]
    refine mem_image.mpr ⟨i, ?_, by rw [hreq]; abel⟩
    simp only [Uset, mem_filter, mem_Ico]
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr hi0, hiT⟩, by rw [hreq, add_sub_cancel_right]; exact hyS, ?_⟩
    intro i' hi'
    rw [mem_Icc] at hi'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi'.2
    have : r - i' • d = y + k • d := by rw [hreq, add_nsmul]; abel
    rw [this]
    exact hprev k (by omega)
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have h1 : A1.card ≤ (univ.filter fun r => r ∉ S ∧ fA accA d T a x = some r ∧ (a r).2 ∈ L).card := card_image_le
  have h2 : (A2.card : ℝ) ≤ if (a x).1 = true ∧ (a x).2 ∈ L then
      ((Uset d T S (fun z => (a z).1) x).card : ℝ) else 0 := by
    simp only [A2]; split_ifs
    · exact_mod_cast card_image_le
    · simp
  have hW : ∀ S', (Wc d T L S' a) = (univ.filter (P S')).card := fun S' => rfl
  rw [hW, hW]
  have hsum : ((univ.filter fun r => r ∉ S ∧ fA accA d T a x = some r ∧ (a r).2 ∈ L).card : ℝ) =
      ∑ r, (if r ∉ S ∧ fA accA d T a x = some r ∧ (a r).2 ∈ L then (1 : ℝ) else 0) := by
    rw [card_filter]; push_cast; rfl
  have hc : ((univ.filter (P (insert x S))).card : ℝ) ≤
      (univ.filter (P S)).card + A1.card + A2.card := by exact_mod_cast hcard
  rw [← hsum]
  have h1' : (A1.card : ℝ) ≤ (univ.filter fun r => r ∉ S ∧ fA accA d T a x = some r ∧ (a r).2 ∈ L).card := by
    exact_mod_cast h1
  linarith

/-! ### The two expectation bounds -/

theorem E1_le (hn : 0 < n) {S : Finset G} {w : G → Ans n → ℝ} (hw0 : ∀ y b, 0 ≤ w y b)
    (hν : ∀ y, y ∉ S → w y = νA p n) (x : G) :
    ∑ a, mu w a * ∑ r, (if r ∉ S ∧ fA accA d T a x = some r ∧ (a r).2 ∈ L then (1 : ℝ) else 0) ≤
      (L.card / n) * ∑ a, mu w a := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hswap : ∑ a, mu w a * ∑ r, (if r ∉ S ∧ fA accA d T a x = some r ∧ (a r).2 ∈ L then (1 : ℝ) else 0) =
      ∑ r, ∑ a, mu w a * (if r ∉ S ∧ fA accA d T a x = some r ∧ (a r).2 ∈ L then (1 : ℝ) else 0) := by
    simp_rw [mul_sum]; rw [sum_comm]
  rw [hswap]
  -- per `r`
  have hr : ∀ r, ∑ a, mu w a * (if r ∉ S ∧ fA accA d T a x = some r ∧ (a r).2 ∈ L then (1 : ℝ) else 0) =
      (if r ∉ S then (L.card / n) * ∑ a, mu w a * (if fA accA d T a x = some r then 1 else 0) else 0) := by
    intro r
    by_cases hrS : r ∈ S
    · simp [hrS]
    rw [if_pos hrS]
    have hsplit : ∀ a, mu w a * (if r ∉ S ∧ fA accA d T a x = some r ∧ (a r).2 ∈ L then (1 : ℝ) else 0) =
        ∑ ℓ ∈ L, mu w a * (if firstAccepted (off d) T (fun z => (a z).1) x = some r then 1 else 0) *
          (if (a r).2 = ℓ then 1 else 0) := by
      intro a
      rw [← mul_sum, sum_ite_eq L (a r).2 (fun _ => (1 : ℝ))]
      unfold fA accA
      by_cases h1 : firstAccepted (off d) T (fun z => (a z).1) x = some r <;>
        by_cases h2 : (a r).2 ∈ L <;> simp [h1, h2, hrS]
    simp_rw [hsplit]
    rw [sum_comm]
    simp_rw [label_symm hn (hν r hrS) (fun A => if firstAccepted (off d) T A x = some r then (1 : ℝ) else 0)]
    rw [sum_const, nsmul_eq_mul]
    unfold fA accA
    field_simp
  simp_rw [hr]
  have hone : ∀ a : G → Ans n, ∑ r, (if fA accA d T a x = some r then (1 : ℝ) else 0) ≤ 1 := by
    intro a
    rcases fA accA d T a x with _ | r0
    · simp
    · simp
  have hK : (0 : ℝ) ≤ L.card / n := by positivity
  calc ∑ r, (if r ∉ S then (L.card / n : ℝ) * ∑ a, mu w a * (if fA accA d T a x = some r then (1 : ℝ) else 0)
        else 0)
      ≤ ∑ r, (L.card / n : ℝ) * ∑ a, mu w a * (if fA accA d T a x = some r then (1 : ℝ) else 0) := by
        refine sum_le_sum fun r _ => ?_
        by_cases hrS : r ∉ S
        · rw [if_pos hrS]
        · rw [if_neg hrS]
          refine mul_nonneg hK (Finset.sum_nonneg (s := univ) fun a _ => mul_nonneg (mu_nonneg hw0 a) ?_)
          split_ifs <;> norm_num
    _ = (L.card / n : ℝ) * ∑ a, mu w a * ∑ r, (if fA accA d T a x = some r then (1 : ℝ) else 0) := by
        rw [← mul_sum]; congr 1; rw [sum_comm]; simp_rw [mul_sum]
    _ ≤ (L.card / n : ℝ) * ∑ a, mu w a := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) hK
        calc mu w a * _ ≤ mu w a * 1 := mul_le_mul_of_nonneg_left (hone a) (mu_nonneg hw0 a)
          _ = mu w a := mul_one _

/-- The geometric window bound for an accepted fresh point with label in `L`. -/
theorem sum_mu_window_le' (hn : 0 < n) (hp1 : p ≤ 1) {S : Finset G} {w : G → Ans n → ℝ}
    (hw0 : ∀ y b, 0 ≤ w y b) (hν : ∀ y, y ∉ S → w y = νA p n) {x : G} (hx : x ∉ S) (W : Finset G) :
    ∑ a, mu w a * ((if (a x).1 = true ∧ (a x).2 ∈ L then (1 : ℝ) else 0) *
        (if ∀ y ∈ W, (a y).1 = false then 1 else 0)) ≤
      (if x ∈ W then 0 else (1 - p) ^ (W \ S).card) * (p * L.card / n) * ∑ a, mu w a := by
  set c : G → Ans n → ℝ := fun y ω =>
    (if y = x then (if ω.1 = true ∧ ω.2 ∈ L then 1 else 0) else 1) *
      (if y ∈ W then (if ω.1 = false then 1 else 0) else 1) with hc
  have hL : ∑ a, mu w a * ((if (a x).1 = true ∧ (a x).2 ∈ L then (1 : ℝ) else 0) *
      (if ∀ y ∈ W, (a y).1 = false then 1 else 0)) = ∏ y, ∑ ω, w y ω * c y ω := by
    rw [← sum_mu_mul]
    refine sum_congr rfl fun a _ => ?_
    congr 1
    simp only [hc, prod_mul_distrib]
    rw [prod_ite_eq' univ x (fun y => if (a y).1 = true ∧ (a y).2 ∈ L then (1 : ℝ) else 0),
      if_pos (mem_univ x), prod_ite_mem univ W (fun y => if (a y).1 = false then (1 : ℝ) else 0),
      univ_inter, prod_boole]
    by_cases hW : ∀ y ∈ W, (a y).1 = false <;> simp [hW]
  rw [hL, sum_mu]
  have hνx := hν x hx
  by_cases hxW : x ∈ W
  · rw [if_pos hxW, zero_mul, zero_mul]
    refine le_of_eq (prod_eq_zero (mem_univ x) (sum_eq_zero fun ω _ => ?_))
    simp only [hc, if_pos rfl, if_pos hxW]
    cases ω.1 <;> simp
  rw [if_neg hxW]
  have hα : (1 - p) ^ (W \ S).card * (p * L.card / n) =
      ∏ y, ((if y = x then p * L.card / n else 1) * (if y ∈ W \ S then 1 - p else 1)) := by
    rw [prod_mul_distrib, prod_ite_eq' univ x (fun _ => p * L.card / n), if_pos (mem_univ x),
      prod_ite_mem univ (W \ S), univ_inter, prod_const]
    ring
  rw [hα, ← prod_mul_distrib]
  refine prod_le_prod (fun y _ => sum_nonneg fun ω _ => mul_nonneg (hw0 y ω) ?_) (fun y _ => ?_)
  · simp only [hc]; split_ifs <;> norm_num
  by_cases hyx : y = x
  · subst hyx
    simp only [hc, if_true, if_neg hxW, mul_one, hνx, sum_νA_accL L hn, sum_νA hn]
    have : y ∉ W \ S := fun h => hxW (mem_sdiff.mp h).1
    simp [this]
  by_cases hyW : y ∈ W
  · by_cases hyS : y ∈ S
    · have : y ∉ W \ S := fun h => (mem_sdiff.mp h).2 hyS
      simp only [hc, if_neg hyx, if_pos hyW, one_mul, if_neg this, mul_one]
      refine sum_le_sum fun ω _ => ?_
      have := hw0 y ω
      split_ifs <;> linarith
    · have hmem : y ∈ W \ S := mem_sdiff.mpr ⟨hyW, hyS⟩
      simp only [hc, if_neg hyx, if_pos hyW, one_mul, if_pos hmem, hν y hyS, sum_νA_rej hn, sum_νA hn,
        mul_one]
      exact le_rfl
  · have : y ∉ W \ S := fun h => hyW (mem_sdiff.mp h).1
    simp only [hc, if_neg hyx, if_neg hyW, mul_one, one_mul, if_neg this]
    exact le_rfl

theorem E2_le (hn : 0 < n) (hp0 : 0 < p) (hp1 : p ≤ 1) {S : Finset G} {w : G → Ans n → ℝ}
    (hw0 : ∀ y b, 0 ≤ w y b) (hν : ∀ y, y ∉ S → w y = νA p n) {x : G} (hx : x ∉ S) :
    ∑ a, mu w a * (if (a x).1 = true ∧ (a x).2 ∈ L then ((Uset d T S (fun z => (a z).1) x).card : ℝ) else 0) ≤
      (1 - p) * (L.card / n) * ∑ a, mu w a := by
  classical
  have hexp : ∀ a, mu w a *
      (if (a x).1 = true ∧ (a x).2 ∈ L then ((Uset d T S (fun z => (a z).1) x).card : ℝ) else 0) =
      ∑ j ∈ Ico 1 T, (if x - j • d ∉ S then (1 : ℝ) else 0) *
        (mu w a * ((if (a x).1 = true ∧ (a x).2 ∈ L then (1 : ℝ) else 0) *
          (if ∀ y ∈ window d x j, (a y).1 = false then 1 else 0))) := by
    intro a
    rw [Uset, card_filter]
    push_cast
    split_ifs with hgood
    · rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have hiff : (∀ y ∈ window d x j, (a y).1 = false) ↔ ∀ i ∈ Icc 1 j, (a (x - i • d)).1 = false := by
        unfold window
        constructor
        · intro h i hi; exact h _ (mem_image.mpr ⟨i, hi, rfl⟩)
        · intro h y hy; obtain ⟨i, hi, rfl⟩ := mem_image.mp hy; exact h i hi
      by_cases h1 : x - j • d ∈ S <;> by_cases h2 : ∀ i ∈ Icc 1 j, (a (x - i • d)).1 = false <;>
        simp [h1, h2, hiff]
    · simp
  simp_rw [hexp]
  rw [sum_comm]
  have hnn : 0 ≤ ∑ a, mu w a := sum_nonneg fun a _ => mu_nonneg hw0 a
  calc ∑ j ∈ Ico 1 T, ∑ a, (if x - j • d ∉ S then (1 : ℝ) else 0) *
        (mu w a * ((if (a x).1 = true ∧ (a x).2 ∈ L then (1 : ℝ) else 0) *
          (if ∀ y ∈ window d x j, (a y).1 = false then 1 else 0)))
      = ∑ j ∈ Ico 1 T, (if x - j • d ∉ S then (1 : ℝ) else 0) *
          ∑ a, mu w a * ((if (a x).1 = true ∧ (a x).2 ∈ L then (1 : ℝ) else 0) *
            (if ∀ y ∈ window d x j, (a y).1 = false then 1 else 0)) := by
        simp_rw [← mul_sum]
    _ ≤ ∑ j ∈ Ico 1 T, (if x - j • d ∉ S then (1 : ℝ) else 0) *
          ((if x ∈ window d x j then 0 else (1 - p) ^ (window d x j \ S).card) *
            (p * L.card / n) * ∑ a, mu w a) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (sum_mu_window_le' L hn hp1 hw0 hν hx _) (by split_ifs <;> norm_num)
    _ = (∑ j ∈ Ico 1 T, (if x - j • d ∉ S then (1 : ℝ) else 0) *
          (if x ∈ window d x j then 0 else (1 - p) ^ (window d x j \ S).card)) *
            ((p * L.card / n) * ∑ a, mu w a) := by
        rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
    _ ≤ (1 - p) / p * ((p * L.card / n) * ∑ a, mu w a) :=
        mul_le_mul_of_nonneg_right (sum_window_geom_le d T hp0 hp1 S x) (by positivity)
    _ = (1 - p) * (L.card / n) * ∑ a, mu w a := by field_simp

/-! ### The potential hypotheses for `W_L` -/

theorem sum_smp_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (w : G → Ω → ℝ) (f : (G → Ω) → ℝ) :
    ∑ s : Smp G Ω, mu w s.1 / Fintype.card G * f s.1 = ∑ a, mu w a * f a := by
  have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem potHyp_L (hn : 0 < n) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    PotHyp accA d T (hitL L) (ΦL d T L) (νA p n) ((2 - p) * L.card / (n * Fintype.card G)) := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, fun S s => ?_, ?_, ?_⟩
  · have : 0 ≤ 2 - p := by linarith
    positivity
  · unfold ΦL; positivity
  · -- leaf: `#{R₀ : early hit} ≤ W_L(S, a)` pathwise
    intro S w hw0 hν
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_le_sum fun a _ => ?_
    have hcnt : ∑ R₀ : G, (if hitL L S (sigOut accA d T (a, R₀)) then (1 : ℝ) else 0) ≤ Wc d T L S a := by
      classical
      have hcf : (∑ R₀ : G, (if hitL L S (sigOut accA d T (a, R₀)) then (1 : ℝ) else 0)) =
          ((univ.filter fun R₀ => hitL L S (sigOut accA d T (a, R₀)) = true).card : ℝ) := by
        rw [card_filter]; push_cast; rfl
      rw [hcf]
      refine Nat.cast_le.mpr (card_le_card fun R₀ hR => ?_)
      simp only [mem_filter, mem_univ, true_and] at hR ⊢
      unfold sigOut at hR
      rcases h : fA accA d T a R₀ with _ | r
      · simp [h, hitL] at hR
      · simp only [h, Option.map_some, hitL, decide_eq_true_eq] at hR
        exact ⟨r, rfl, hR.2, Or.inr hR.1⟩
    have hmu : 0 ≤ mu w a / Fintype.card G := div_nonneg (mu_nonneg hw0 a) hG.le
    calc ∑ R₀ : G, mu w (a, R₀).1 / Fintype.card G * (if hitL L S (sigOut accA d T (a, R₀)) then 1 else 0)
        = mu w a / Fintype.card G * ∑ R₀ : G, (if hitL L S (sigOut accA d T (a, R₀)) then (1 : ℝ) else 0) := by
          rw [mul_sum]
      _ ≤ mu w a / Fintype.card G * Wc d T L S a := mul_le_mul_of_nonneg_left hcnt hmu
      _ = ∑ R₀ : G, mu w (a, R₀).1 / Fintype.card G * ΦL d T L S (a, R₀) := by
          simp only [ΦL, sum_const, card_univ, nsmul_eq_mul]; field_simp
  · -- step: a fresh query raises `E[W_L]` by at most `(2 − p)|L|/n`
    intro S w x hw0 hν hx
    have e1 := sum_smp_eq w (fun a => (Wc d T L (insert x S) a : ℝ) / Fintype.card G)
    have e2 := sum_smp_eq w (fun a => (Wc d T L S a : ℝ) / Fintype.card G)
    have e3 := sum_smp_eq w (fun _ => (1 : ℝ))
    simp only [mul_one] at e3
    simp only [ΦL]
    rw [e1, e2, e3]
    have hpt : ∀ a, mu w a * ((Wc d T L (insert x S) a : ℝ)) ≤ mu w a * (Wc d T L S a : ℝ) +
        (mu w a * ∑ r, (if r ∉ S ∧ fA accA d T a x = some r ∧ (a r).2 ∈ L then (1 : ℝ) else 0) +
          mu w a * (if (a x).1 = true ∧ (a x).2 ∈ L then
            ((Uset d T S (fun z => (a z).1) x).card : ℝ) else 0)) := by
      intro a
      have := mul_le_mul_of_nonneg_left (Wc_insert_le d T L S a (x := x)) (mu_nonneg hw0 a)
      linarith
    have hsum := sum_le_sum fun a (_ : a ∈ univ) => hpt a
    rw [sum_add_distrib, sum_add_distrib] at hsum
    have hE1 := E1_le d T L hn hw0 hν x
    have hE2 := E2_le d T L hn hp0 hp1 hw0 hν hx
    have hmain : ∑ a, mu w a * (Wc d T L (insert x S) a : ℝ) ≤
        ∑ a, mu w a * (Wc d T L S a : ℝ) + (2 - p) * (L.card / n) * ∑ a, mu w a := by
      nlinarith
    have hdiv : ∀ (f : (G → Ans n) → ℝ), ∑ a, mu w a * (f a / Fintype.card G) =
        (∑ a, mu w a * f a) / Fintype.card G := by
      intro f; rw [eq_div_iff hG.ne', sum_mul]; exact sum_congr rfl fun a _ => by field_simp
    rw [hdiv, hdiv]
    have : (2 - p) * L.card / (n * Fintype.card G) * ∑ a, mu w a =
        ((2 - p) * (L.card / n) * ∑ a, mu w a) / Fintype.card G := by field_simp
    rw [this, ← add_div]
    exact div_le_div_of_nonneg_right hmain hG.le

/-! ## 5. Main theorems (RT3 Part A) -/

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- Early hits with a label in `L` of the adversary `t`. -/
abbrev earlyHitsL (t : GTree M G (Ans n)) (ξ : M → Smp G (Ans n)) : ℕ :=
  earlyHits accA d T (hitL L) t ξ

theorem ΦL_empty (s : Smp G (Ans n)) : ΦL d T L ∅ s = 0 := by simp [ΦL, Wc_empty]

/-- **RT3-A, factorial moments.** For every adaptive adversary making at most `Q` `H_msg` queries,
    `E[C(K_L, j)] ≤ C(Q, j)·((2 − p)|L|/(n|G|))^j`. -/
theorem early_hits_factorial_moment (hn : 0 < n) (hp0 : 0 < p) (hp1 : p ≤ 1) (t : GTree M G (Ans n))
    {Q : ℕ} (hQ : qb t ≤ Q) (j : ℕ) :
    ∑ ξ, P0 (νA p n) ξ * ((earlyHitsL d T L t ξ).choose j : ℝ) ≤
      (Q.choose j : ℝ) * ((2 - p) * L.card / (n * Fintype.card G)) ^ j :=
  factorial_moment_le (potHyp_L d T L hn hp0 hp1) (sum_νA hn)
    (fun ω => div_nonneg (by unfold bw; split_ifs <;> linarith) (Nat.cast_nonneg _)) (ΦL_empty d T L) t hQ j

/-- **RT3-A, tails.** `Pr[K_L ≥ j] ≤ C(Q, j)·q^j ≤ (Q·q)^j / j!`, `q = (2 − p)|L|/(n|G|)`. -/
theorem early_hits_tail (hn : 0 < n) (hp0 : 0 < p) (hp1 : p ≤ 1) (t : GTree M G (Ans n))
    {Q : ℕ} (hQ : qb t ≤ Q) (j : ℕ) :
    ∑ ξ, P0 (νA p n) ξ * (if j ≤ earlyHitsL d T L t ξ then (1 : ℝ) else 0) ≤
      ((Q : ℝ) * ((2 - p) * L.card / (n * Fintype.card G))) ^ j / j.factorial := by
  obtain ⟨h1, h2⟩ := tail_le (potHyp_L d T L hn hp0 hp1) (sum_νA hn)
    (fun ω => div_nonneg (by unfold bw; split_ifs <;> linarith) (Nat.cast_nonneg _)) (ΦL_empty d T L) t hQ j
  exact h1.trans h2

/-- **RT3-A, Poisson-MGF domination** (`ε = 0`): for every `z ≥ 1`,
    `E[z^{K_L}] ≤ exp((z − 1)·(2 − p)·Q·|L| / (|G|·n))`. -/
theorem early_hits_mgf (hn : 0 < n) (hp0 : 0 < p) (hp1 : p ≤ 1) (t : GTree M G (Ans n))
    {Q : ℕ} (hQ : qb t ≤ Q) {z : ℝ} (hz : 1 ≤ z) :
    ∑ ξ, P0 (νA p n) ξ * z ^ earlyHitsL d T L t ξ ≤
      Real.exp ((z - 1) * ((2 - p) * Q * L.card / (Fintype.card G * n))) := by
  obtain ⟨h1, h2⟩ := mgf_le (potHyp_L d T L hn hp0 hp1) (sum_νA hn)
    (fun ω => div_nonneg (by unfold bw; split_ifs <;> linarith) (Nat.cast_nonneg _)) (ΦL_empty d T L) t hQ hz
  refine (h1.trans h2).trans (le_of_eq ?_)
  congr 1; field_simp

/-- `Q·q ≤ 2^31 / n` for the design: `Q ≤ 2^127` `H_msg` queries, `|G| = 2^97`, `q = (2 − p)|L|/(n|G|)`, `|L| = 1`. -/
theorem Qq_le_design {Q : ℕ} (hQ : Q ≤ 2 ^ 127) (hp0 : 0 < p) (hn : 0 < n) (hG : Fintype.card G = 2 ^ 97)
    (hL : L.card = 1) :
    (Q : ℝ) * ((2 - p) * L.card / (n * Fintype.card G)) ≤ 2 ^ 31 / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hQR : (Q : ℝ) ≤ 2 ^ 127 := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hG' : (Fintype.card G : ℝ) = 2 ^ 97 := by rw [hG]; push_cast; ring
  have hL' : (L.card : ℝ) = 1 := by rw [hL]; simp
  rw [hG', hL', le_div_iff₀ hnR]
  calc (Q : ℝ) * ((2 - p) * 1 / (n * 2 ^ 97)) * n = Q * (2 - p) / 2 ^ 97 := by field_simp
    _ ≤ 2 ^ 31 := by rw [div_le_iff₀ (by positivity)]; nlinarith

end Instance

/-! ## 6. Interface for EXT-3 (`VariableTapeCoupling` / `BlindBoundMaxForm`) -/

/-- **Interface.** Under the finite law `π`, the factorial moments of the count `K` are dominated by those of
    `Bin(Q, q)`: `E[C(K, j)] ≤ C(Q, j)·q^j` for every `j`. This is exactly what `early_hits_factorial_moment`
    proves for the adaptive early-hit count (`adaptiveEarlyHitBound_game`); it yields the Poisson tail
    `Pr[K ≥ j] ≤ (Q·q)^j / j!` (`tail_le`) consumed by `ConvolvedOccupancy97`. A convex combination of laws that
    satisfy the bound satisfies it (`mix`), so the bound survives conditioning on any side information that the
    adversary may use (fix it, apply the bound to the resulting tree, average). -/
structure AdaptiveEarlyHitBound {Ξ : Type*} [Fintype Ξ] (π : Ξ → ℝ) (K : Ξ → ℕ) (Q : ℕ) (q : ℝ) : Prop where
  prob_nonneg : ∀ ξ, 0 ≤ π ξ
  prob_sum : ∑ ξ, π ξ = 1
  q_nonneg : 0 ≤ q
  factorial_moment : ∀ j, ∑ ξ, π ξ * ((K ξ).choose j : ℝ) ≤ (Q.choose j : ℝ) * q ^ j

namespace AdaptiveEarlyHitBound

variable {Ξ : Type*} [Fintype Ξ] {π : Ξ → ℝ} {K : Ξ → ℕ} {Q : ℕ} {q : ℝ}

/-- **Tail**: `Pr[K ≥ j] ≤ C(Q, j)·q^j ≤ (Q·q)^j / j!`. -/
theorem tail_le (h : AdaptiveEarlyHitBound π K Q q) (j : ℕ) :
    ∑ ξ, π ξ * (if j ≤ K ξ then (1 : ℝ) else 0) ≤ ((Q : ℝ) * q) ^ j / j.factorial := by
  refine le_trans (sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left ?_ (h.prob_nonneg ξ))
    ((h.factorial_moment j).trans ?_)
  · split_ifs with hj
    · exact_mod_cast Nat.choose_pos hj
    · exact Nat.cast_nonneg _
  · rw [mul_pow, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div j Q) (pow_nonneg h.q_nonneg j)

/-- **Mixtures**: if every law `π i` satisfies the bound, so does `Σ_i λ_i π_i` (`λ ≥ 0`, `Σ λ = 1`). -/
theorem mix {ι : Type*} [Fintype ι] {πs : ι → Ξ → ℝ} (lam : ι → ℝ) (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam1 : ∑ i, lam i = 1) (h : ∀ i, AdaptiveEarlyHitBound (πs i) K Q q) (hq : 0 ≤ q) :
    AdaptiveEarlyHitBound (fun ξ => ∑ i, lam i * πs i ξ) K Q q := by
  refine ⟨fun ξ => sum_nonneg fun i _ => mul_nonneg (hlam0 i) ((h i).prob_nonneg ξ), ?_, hq, fun j => ?_⟩
  · rw [sum_comm]; simp_rw [← mul_sum, fun i => (h i).prob_sum, mul_one]; exact hlam1
  · calc ∑ ξ, (∑ i, lam i * πs i ξ) * ((K ξ).choose j : ℝ)
        = ∑ i, lam i * ∑ ξ, πs i ξ * ((K ξ).choose j : ℝ) := by
          simp_rw [sum_mul, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl
            fun ξ _ => by ring
      _ ≤ ∑ i, lam i * ((Q.choose j : ℝ) * q ^ j) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((h i).factorial_moment j) (hlam0 i)
      _ = (Q.choose j : ℝ) * q ^ j := by rw [← sum_mul, hlam1, one_mul]

end AdaptiveEarlyHitBound

/-- **RT3-A as the EXT-3 interface**: the adaptive early-hit count with labels in `L` satisfies
    `AdaptiveEarlyHitBound` with `q = (2 − p)|L|/(n|G|)`. -/
theorem adaptiveEarlyHitBound_game {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (d : G) (T : ℕ)
    {n : ℕ} (L : Finset (Fin n)) {M : Type*} [Fintype M] [DecidableEq M] {p : ℝ} (hn : 0 < n) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (t : GTree M G (Ans n)) {Q : ℕ} (hQ : qb t ≤ Q) :
    AdaptiveEarlyHitBound (P0 (νA p n)) (earlyHitsL d T L t) Q ((2 - p) * L.card / (n * Fintype.card G)) := by
  have hν0 : ∀ ω : Ans n, 0 ≤ νA p n ω := fun ω =>
    div_nonneg (by unfold bw; split_ifs <;> linarith) (Nat.cast_nonneg _)
  exact ⟨P0_nonneg hν0, P0_sum (sum_νA hn), (potHyp_L d T L hn hp0 hp1).c_nonneg,
    early_hits_factorial_moment d T L hn hp0 hp1 t hQ⟩

end

end ShrincsGolfCandidate.F5_2871.Salt97.AdaptivePoissonDom
