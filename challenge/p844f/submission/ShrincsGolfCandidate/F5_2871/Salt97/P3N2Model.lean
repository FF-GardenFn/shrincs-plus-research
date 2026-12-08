import ShrincsGolfCandidate.F5_2871.Salt97.Laws
import VCVio.EvalDist.Expectation

/-! P3 sub-lemma `n2_model` (N2 model core). Defs + statement byte-identical to the frozen
statement. Helpers prefixed `n2_`.

Route: push the uniform table forward to acceptance-bit patterns (`n2_push_ev`, product weights `n2_w`), the weights are
`Salt97.AdaptivePoissonDom.νA p 1` off `S` (`n2_wcount`), apply `AdaptivePoissonDom.potHyp_L … |>.step` with `sum_smp_eq` (`n2_stepL`), and come
back with `ENNReal.ofReal`. Kernel rule: every generic lemma is instantiated with constants / partial applications only. -/

namespace ShrincsGolfCandidate.F5_2871.SecFinish.Salt97P3

open ShrincsGolf Requests BgsCode OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871 Salt97.FlagStep Salt97.Sign97 Salt97.Program97
open scoped ENNReal
open Polynomial

noncomputable def Ef (g : (Salt → BitVec 256) → ℝ≥0∞) : ℝ≥0∞ := expectedValue ($ᵗ (Salt → BitVec 256)) g
noncomputable def agree (e : Salt → BitVec 256) (S : Finset Salt) (y : Salt → BitVec 256) : ℝ≥0∞ :=
  ∏ z ∈ S, if e z = y z then 1 else 0
noncomputable def bitsOf (tgt : Nat → Nat) (v : BitVec 256) : Salt97.AdaptivePoissonDom.Ans 1 := (hmsgAcceptT tgt v, 0)
noncomputable def Wt (tgt : Nat → Nat) (SW : Finset Salt) (e : Salt → BitVec 256) : ℕ :=
  Salt97.AdaptivePoissonDom.Wc (1 : Salt) Salt97.WALK Finset.univ SW (fun z => bitsOf tgt (e z))

/-! ### Generic lemmas (abstract finite types) -/

section n2Generic

/-- Fiber decomposition of a product-weighted sum over `G → V` along the coordinatewise map `β`. -/
theorem n2_push {G V Ω : Type} [Fintype G] [DecidableEq G] [Fintype V] [Fintype Ω] [DecidableEq Ω]
    (β : V → Ω) (c : G → V → ℝ) (w : G → Ω → ℝ) (hw : ∀ z b, w z b = ∑ v, c z v * (if β v = b then 1 else 0))
    (F : (G → Ω) → ℝ) :
    ∑ e : G → V, (∏ z, c z (e z)) * F (fun z => β (e z)) = ∑ a : G → Ω, Salt97.AdaptivePoissonDom.mu w a * F a := by
  classical
  have h1 : ∀ e : G → V, (∏ z, c z (e z)) * F (fun z => β (e z)) =
      ∑ a : G → Ω, (∏ z, c z (e z) * (if β (e z) = a z then 1 else 0)) * F a := by
    intro e
    rw [Finset.sum_eq_single (fun z => β (e z))]
    · simp
    · intro a _ ha
      have hz : ∃ z, β (e z) ≠ a z := by
        by_contra hne
        push Not at hne
        exact ha (funext fun z => (hne z).symm)
      obtain ⟨z, hz⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ z) (by simp [hz]), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  unfold Salt97.AdaptivePoissonDom.mu
  simp only [hw]
  exact (Fintype.prod_sum (fun z v => c z v * (if β v = a z then (1 : ℝ) else 0))).symm

/-- The pushforward in expectation form, with an abstract expectation operator. -/
theorem n2_push_ev {G V Ω : Type} [Fintype G] [DecidableEq G] [Fintype V] [Fintype Ω] [DecidableEq Ω]
    [SampleableType (G → V)] (EV : ((G → V) → ℝ≥0∞) → ℝ≥0∞)
    (hEV : ∀ g, EV g = expectedValue ($ᵗ (G → V)) g)
    (β : V → Ω) (c : G → V → ℝ) (hc : ∀ z v, 0 ≤ c z v) (w : G → Ω → ℝ)
    (hw : ∀ z b, w z b = ∑ v, c z v * (if β v = b then 1 else 0))
    (A : (G → V) → ℝ≥0∞) (hA : ∀ e, (Fintype.card (G → V) : ℝ≥0∞)⁻¹ * A e = ENNReal.ofReal (∏ z, c z (e z)))
    (F : (G → Ω) → ℝ) (hF : ∀ a, 0 ≤ F a)
    (g : (G → V) → ℝ≥0∞) (hg : ∀ e, g e = A e * ENNReal.ofReal (F (fun z => β (e z)))) :
    EV g = ENNReal.ofReal (∑ a : G → Ω, Salt97.AdaptivePoissonDom.mu w a * F a) := by
  rw [hEV, ← n2_push β c w hw F, expectedValue, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun e _ => mul_nonneg (Finset.prod_nonneg fun z _ => hc z (e z)) (hF _))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [probOutput_uniformSample, hg, ← mul_assoc, hA,
    ENNReal.ofReal_mul (Finset.prod_nonneg fun z _ => hc z (e z))]

/-- The uniform density times the agreement indicator, as a product of per-coordinate weights. -/
theorem n2_density {G V : Type} [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Nonempty V]
    (S : Finset G) (y : G → V) (c : G → V → ℝ)
    (hc : ∀ z v, c z v = (if z ∈ S then (if v = y z then (1 : ℝ) else 0) else 1) * (Fintype.card V : ℝ)⁻¹)
    (e : G → V) :
    (Fintype.card (G → V) : ℝ≥0∞)⁻¹ * (∏ z ∈ S, if e z = y z then (1 : ℝ≥0∞) else 0) =
      ENNReal.ofReal (∏ z, c z (e z)) := by
  classical
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  simp only [hc]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_ite_mem, Finset.univ_inter,
    ENNReal.ofReal_mul (Finset.prod_nonneg fun z _ => by split_ifs <;> norm_num),
    ENNReal.ofReal_prod_of_nonneg (fun z _ => by split_ifs <;> norm_num),
    ENNReal.ofReal_pow (inv_nonneg.mpr hV.le), ENNReal.ofReal_inv_of_pos hV, ENNReal.ofReal_natCast,
    Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun z _ => ?_
  split_ifs <;> simp

/-- The bit-pattern weight of an unconstrained coordinate is `Salt97.AdaptivePoissonDom.νA p 1`. -/
theorem n2_wcount {V : Type} [Fintype V] [Nonempty V] (β : V → Salt97.AdaptivePoissonDom.Ans 1) (P : V → Bool) (hβ : ∀ v, β v = (P v, 0))
    (c : V → ℝ) (hc : ∀ v, c v = (Fintype.card V : ℝ)⁻¹) (p : ℝ)
    (hp : p = (Fintype.card {v // P v = true} : ℝ) / Fintype.card V) (b : Salt97.AdaptivePoissonDom.Ans 1) :
    ∑ v, c v * (if β v = b then 1 else 0) = Salt97.AdaptivePoissonDom.νA p 1 b := by
  classical
  obtain ⟨acc, i⟩ := b
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have hcard : (Fintype.card {v // P v = true} : ℝ) = ∑ v, (if P v = true then (1 : ℝ) else 0) := by
    rw [Fintype.card_subtype, Finset.sum_boole]
  simp only [hc, hβ, Salt97.AdaptivePoissonDom.νA, Salt97.ShortRAdaptive.bw, Nat.cast_one, div_one]
  cases acc with
  | true =>
    simp only [if_true, Prod.mk.injEq, and_true]
    rw [hp, hcard, ← Finset.mul_sum, div_eq_inv_mul]
  | false =>
    simp only [Bool.false_eq_true, if_false, Prod.mk.injEq, and_true]
    have hsplit : ∀ v, (if P v = false then (1 : ℝ) else 0) = 1 - (if P v = true then (1 : ℝ) else 0) := by
      intro v; cases P v <;> simp
    simp only [hsplit, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hp, hcard, ← Finset.mul_sum, div_eq_inv_mul]
    have hV0 : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [mul_inv_cancel₀ hV0]

theorem n2_sum_nonneg {G Ω : Type} [Fintype G] [DecidableEq G] [Fintype Ω] [DecidableEq Ω] (w : G → Ω → ℝ) (hw0 : ∀ z b, 0 ≤ w z b)
    (F : (G → Ω) → ℝ) (hF : ∀ a, 0 ≤ F a) : 0 ≤ ∑ a, Salt97.AdaptivePoissonDom.mu w a * F a :=
  Finset.sum_nonneg fun a _ => mul_nonneg (Salt97.AdaptivePoissonDom.mu_nonneg hw0 a) (hF a)

/-- The potential `W_L` (`L = univ`, `n = 1`) in probability units. -/
noncomputable def n2_Fg {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (d : G) (T : ℕ) (SW : Finset G)
    (a : G → Salt97.AdaptivePoissonDom.Ans 1) : ℝ :=
  (Salt97.AdaptivePoissonDom.Wc d T Finset.univ SW a : ℝ) / Fintype.card G

noncomputable def n2_one {G : Type} (_a : G → Salt97.AdaptivePoissonDom.Ans 1) : ℝ := 1

theorem n2_Fg_nonneg {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (d : G) (T : ℕ) (SW : Finset G)
    (a : G → Salt97.AdaptivePoissonDom.Ans 1) : 0 ≤ n2_Fg d T SW a := by
  unfold n2_Fg; positivity

theorem n2_one_nonneg {G : Type} (a : G → Salt97.AdaptivePoissonDom.Ans 1) : 0 ≤ n2_one a := by unfold n2_one; norm_num

/-- **The potential step** (`AdaptivePoissonDom.potHyp_L … |>.step` with `sum_smp_eq`), `L = univ`, `n = 1`. -/
theorem n2_stepL {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (d : G) (T : ℕ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (S : Finset G) (w : G → Salt97.AdaptivePoissonDom.Ans 1 → ℝ) (x : G)
    (hw0 : ∀ z b, 0 ≤ w z b) (hν : ∀ z, z ∉ S → w z = Salt97.AdaptivePoissonDom.νA p 1) (hx : x ∉ S) :
    ∑ a, Salt97.AdaptivePoissonDom.mu w a * n2_Fg d T (insert x S) a ≤
      ∑ a, Salt97.AdaptivePoissonDom.mu w a * n2_Fg d T S a + (2 - p) / Fintype.card G * ∑ a, Salt97.AdaptivePoissonDom.mu w a * n2_one a := by
  have h := (Salt97.AdaptivePoissonDom.potHyp_L d T (Finset.univ : Finset (Fin 1)) one_pos hp0 hp1).step
    S w x hw0 hν hx
  have e1 := Salt97.AdaptivePoissonDom.sum_smp_eq w (n2_Fg d T (insert x S))
  have e2 := Salt97.AdaptivePoissonDom.sum_smp_eq w (n2_Fg d T S)
  have e3 := Salt97.AdaptivePoissonDom.sum_smp_eq w (n2_one (G := G))
  have e4 : ∑ s : Salt97.AdaptivePoissonDom.Smp G (Salt97.AdaptivePoissonDom.Ans 1), Salt97.AdaptivePoissonDom.mu w s.1 / Fintype.card G =
      ∑ s : Salt97.AdaptivePoissonDom.Smp G (Salt97.AdaptivePoissonDom.Ans 1), Salt97.AdaptivePoissonDom.mu w s.1 / Fintype.card G * n2_one s.1 := by
    simp [n2_one]
  change ∑ s : Salt97.AdaptivePoissonDom.Smp G (Salt97.AdaptivePoissonDom.Ans 1), Salt97.AdaptivePoissonDom.mu w s.1 / Fintype.card G * n2_Fg d T (insert x S) s.1 ≤
    ∑ s : Salt97.AdaptivePoissonDom.Smp G (Salt97.AdaptivePoissonDom.Ans 1), Salt97.AdaptivePoissonDom.mu w s.1 / Fintype.card G * n2_Fg d T S s.1 +
      (2 - p) * ((Finset.univ : Finset (Fin 1)).card : ℝ) / (((1 : ℕ) : ℝ) * Fintype.card G) *
        ∑ s : Salt97.AdaptivePoissonDom.Smp G (Salt97.AdaptivePoissonDom.Ans 1), Salt97.AdaptivePoissonDom.mu w s.1 / Fintype.card G at h
  rw [e1, e2, e4, e3] at h
  have hc : (2 - p) * ((Finset.univ : Finset (Fin 1)).card : ℝ) / (((1 : ℕ) : ℝ) * Fintype.card G) =
      (2 - p) / Fintype.card G := by
    simp
  rw [hc] at h
  exact h

end n2Generic

/-! ### The instance: `G = Salt`, `V = BitVec 256`, bits `bitsOf tgt` -/

section n2Inst

theorem n2_card_bv (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
  let e : BitVec n ≃ Fin (2 ^ n) := ⟨BitVec.toFin, BitVec.ofFin, fun x => rfl, fun x => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- The acceptance probability of the keyed gate (as in `qHit`). -/
noncomputable def n2_p (tgt : Nat → Nat) : ℝ :=
  (Fintype.card {a : BitVec 256 // hmsgAcceptT tgt a = true} : ℝ) / 2 ^ 256

/-- Per-coordinate density of `agree` under the uniform table. -/
noncomputable def n2_c (S : Finset Salt) (y : Salt → BitVec 256) (z : Salt) (v : BitVec 256) : ℝ :=
  (if z ∈ S then (if v = y z then (1 : ℝ) else 0) else 1) * (Fintype.card (BitVec 256) : ℝ)⁻¹

/-- The bit-pattern weights. -/
noncomputable def n2_w (tgt : Nat → Nat) (S : Finset Salt) (y : Salt → BitVec 256) (z : Salt) (b : Salt97.AdaptivePoissonDom.Ans 1) : ℝ :=
  ∑ v, n2_c S y z v * (if bitsOf tgt v = b then 1 else 0)

noncomputable def n2_agree (S : Finset Salt) (y : Salt → BitVec 256) (e : Salt → BitVec 256) : ℝ≥0∞ := agree e S y

noncomputable def n2_gW (tgt : Nat → Nat) (S : Finset Salt) (y : Salt → BitVec 256) (SW : Finset Salt)
    (e : Salt → BitVec 256) : ℝ≥0∞ :=
  agree e S y * ((Wt tgt SW e : ℝ≥0∞) / 2 ^ 97)

noncomputable def n2_ga (S : Finset Salt) (y : Salt → BitVec 256) (e : Salt → BitVec 256) : ℝ≥0∞ := agree e S y

theorem n2_c_nonneg (S : Finset Salt) (y : Salt → BitVec 256) (z : Salt) (v : BitVec 256) : 0 ≤ n2_c S y z v := by
  unfold n2_c
  have : (0 : ℝ) ≤ (Fintype.card (BitVec 256) : ℝ)⁻¹ := by positivity
  split_ifs <;> simp

theorem n2_w_nonneg (tgt : Nat → Nat) (S : Finset Salt) (y : Salt → BitVec 256) (z : Salt) (b : Salt97.AdaptivePoissonDom.Ans 1) :
    0 ≤ n2_w tgt S y z b := by
  unfold n2_w
  exact Finset.sum_nonneg fun v _ => mul_nonneg (n2_c_nonneg S y z v) (by split_ifs <;> norm_num)

theorem n2_hA (S : Finset Salt) (y : Salt → BitVec 256) (e : Salt → BitVec 256) :
    (Fintype.card (Salt → BitVec 256) : ℝ≥0∞)⁻¹ * n2_agree S y e = ENNReal.ofReal (∏ z, n2_c S y z (e z)) :=
  n2_density S y (n2_c S y) (fun _ _ => rfl) e

theorem n2_hν (tgt : Nat → Nat) (S : Finset Salt) (y : Salt → BitVec 256) (z : Salt) (hz : z ∉ S) :
    n2_w tgt S y z = Salt97.AdaptivePoissonDom.νA (n2_p tgt) 1 := by
  funext b
  refine n2_wcount (bitsOf tgt) (hmsgAcceptT tgt) (fun _ => rfl) (n2_c S y z) (fun v => ?_) (n2_p tgt) ?_ b
  · unfold n2_c; rw [if_neg hz, one_mul]
  · unfold n2_p; rw [n2_card_bv, Nat.cast_pow, Nat.cast_ofNat]

theorem n2_p_pos (tgt : Nat → Nat) : 0 < n2_p tgt := by
  unfold n2_p
  have h1 : Fintype.card {a : BitVec 256 // hmsgAcceptT tgt a = true} = HMSG_ACCEPT_COUNT := Salt97Laws.card_good
  have h2 : 0 < HMSG_ACCEPT_COUNT := by decide
  rw [h1]
  positivity

theorem n2_p_le (tgt : Nat → Nat) : n2_p tgt ≤ 1 := by
  unfold n2_p
  have h1 : Fintype.card {a : BitVec 256 // hmsgAcceptT tgt a = true} ≤ 2 ^ 256 :=
    (Fintype.card_subtype_le _).trans (n2_card_bv 256).le
  rw [div_le_one (by positivity)]
  exact_mod_cast h1

theorem n2_gW_eq (tgt : Nat → Nat) (S : Finset Salt) (y : Salt → BitVec 256) (SW : Finset Salt)
    (e : Salt → BitVec 256) :
    n2_gW tgt S y SW e = n2_agree S y e * ENNReal.ofReal (n2_Fg (1 : Salt) Salt97.WALK SW (fun z => bitsOf tgt (e z))) := by
  unfold n2_gW n2_agree n2_Fg Wt
  congr 1
  rw [n2_card_bv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

theorem n2_ga_eq (tgt : Nat → Nat) (S : Finset Salt) (y : Salt → BitVec 256) (e : Salt → BitVec 256) :
    n2_ga S y e = n2_agree S y e * ENNReal.ofReal (n2_one (fun z => bitsOf tgt (e z))) := by
  unfold n2_ga n2_agree n2_one
  rw [ENNReal.ofReal_one, mul_one]

theorem n2_EgW (tgt : Nat → Nat) (S : Finset Salt) (y : Salt → BitVec 256) (SW : Finset Salt) :
    Ef (n2_gW tgt S y SW) = ENNReal.ofReal (∑ a, Salt97.AdaptivePoissonDom.mu (n2_w tgt S y) a * n2_Fg (1 : Salt) Salt97.WALK SW a) :=
  n2_push_ev Ef (fun _ => rfl) (bitsOf tgt) (n2_c S y) (n2_c_nonneg S y) (n2_w tgt S y) (fun _ _ => rfl)
    (n2_agree S y) (n2_hA S y) (n2_Fg (1 : Salt) Salt97.WALK SW) (n2_Fg_nonneg (1 : Salt) Salt97.WALK SW)
    (n2_gW tgt S y SW) (n2_gW_eq tgt S y SW)

theorem n2_Ega (tgt : Nat → Nat) (S : Finset Salt) (y : Salt → BitVec 256) :
    Ef (n2_ga S y) = ENNReal.ofReal (∑ a, Salt97.AdaptivePoissonDom.mu (n2_w tgt S y) a * n2_one a) :=
  n2_push_ev Ef (fun _ => rfl) (bitsOf tgt) (n2_c S y) (n2_c_nonneg S y) (n2_w tgt S y) (fun _ _ => rfl)
    (n2_agree S y) (n2_hA S y) n2_one n2_one_nonneg (n2_ga S y) (n2_ga_eq tgt S y)

theorem n2_qHit_eq (tgt : Nat → Nat) :
    Salt97Laws.qHit tgt = ENNReal.ofReal ((2 - n2_p tgt) / Fintype.card Salt) := by
  unfold Salt97Laws.qHit n2_p
  rw [n2_card_bv, Nat.cast_pow, Nat.cast_ofNat]

end n2Inst

/-- Route: push the uniform table forward to bit patterns (product weights w z b = Σ_{v : bitsOf v = b} 2^-256·[z∈S → v = y z]),
w z = νA p 1 off S, then `AdaptivePoissonDom.potHyp_L … |>.step` with `sum_smp_eq`, and ENNReal.ofReal back. -/
theorem n2_model (tgt : Nat → Nat) {S : Finset Salt} {x : Salt} (hx : x ∉ S) (y : Salt → BitVec 256) :
    Ef (fun e => agree e S y * ((Wt tgt (insert x S) e : ℝ≥0∞) / 2 ^ 97)) ≤
      Ef (fun e => agree e S y * ((Wt tgt S e : ℝ≥0∞) / 2 ^ 97)) + Salt97Laws.qHit tgt * Ef (fun e => agree e S y) := by
  show Ef (n2_gW tgt S y (insert x S)) ≤ Ef (n2_gW tgt S y S) + Salt97Laws.qHit tgt * Ef (n2_ga S y)
  rw [n2_EgW tgt S y (insert x S), n2_EgW tgt S y S, n2_Ega tgt S y, n2_qHit_eq tgt]
  have hstep := n2_stepL (1 : Salt) Salt97.WALK (n2_p_pos tgt) (n2_p_le tgt) S (n2_w tgt S y) x
    (n2_w_nonneg tgt S y) (n2_hν tgt S y) hx
  have h1 := n2_sum_nonneg (n2_w tgt S y) (n2_w_nonneg tgt S y) (n2_Fg (1 : Salt) Salt97.WALK S)
    (n2_Fg_nonneg (1 : Salt) Salt97.WALK S)
  have h2 := n2_sum_nonneg (n2_w tgt S y) (n2_w_nonneg tgt S y) (n2_one (G := Salt)) n2_one_nonneg
  have h3 : (0 : ℝ) ≤ (2 - n2_p tgt) / Fintype.card Salt := by
    have h4 := n2_p_le tgt
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  calc ENNReal.ofReal (∑ a, Salt97.AdaptivePoissonDom.mu (n2_w tgt S y) a * n2_Fg (1 : Salt) Salt97.WALK (insert x S) a)
      ≤ ENNReal.ofReal (∑ a, Salt97.AdaptivePoissonDom.mu (n2_w tgt S y) a * n2_Fg (1 : Salt) Salt97.WALK S a +
          (2 - n2_p tgt) / Fintype.card Salt * ∑ a, Salt97.AdaptivePoissonDom.mu (n2_w tgt S y) a * n2_one a) :=
        ENNReal.ofReal_le_ofReal hstep
    _ = ENNReal.ofReal (∑ a, Salt97.AdaptivePoissonDom.mu (n2_w tgt S y) a * n2_Fg (1 : Salt) Salt97.WALK S a) +
          ENNReal.ofReal ((2 - n2_p tgt) / Fintype.card Salt) *
            ENNReal.ofReal (∑ a, Salt97.AdaptivePoissonDom.mu (n2_w tgt S y) a * n2_one a) := by
        rw [ENNReal.ofReal_add h1 (mul_nonneg h3 h2), ENNReal.ofReal_mul h3]

end ShrincsGolfCandidate.F5_2871.SecFinish.Salt97P3
