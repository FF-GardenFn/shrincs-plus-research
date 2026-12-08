import ShrincsGolfCandidate.F5_2871.Salt97Gate

/-!
# SALT97: the cap-set coverage certificate with a `2^-50` margin

The flagged-coverage loss C3 is billed against the coverage term, as
`Pr[coverF] ≤ Q · 2^-50 · E[density(capHistory)]`. That fits if the per-call coverage rate leaves a `2^-50` margin
below `Rates.rLo`. On the ecf9306b tree, GateA's slack at gate `1209` and load `L97` is about `835/2^20 ≈ 2^-10.3`, so the kernel
re-checks the Gate A certificate with the factor `(2^50 + 1)/2^50` (`priced97_margin`, kaan's `OccDP` arrays and
pricing `HMSG_ACCEPT_COUNT · grand ≤ rLoWeight35 · unit`). The rest of the chain is `Cover97`'s:
* `coverage97_base_le`: `Cover97.coverage97_base` with the final constant generalised (verbatim proof);
* `coverage97_margin`: `Cover97.coverage97` (same binders) at the margin rate `rLoM = 2^50/(2^50+1) · rLo`;
* `rLoM_add`: `rLoM + 2^-50 · rLoM = rLo`;
* `hc_margin`: the coverage bullet with the flagged-coverage loss folded in,
  `Pr[hit ∨ coverF] ≤ Q · rLo` from `Pr[hit] ≤ Q · rLoM`, `Pr[coverF] ≤ Q · 2^-50 · D` and `D ≤ rLoM`.

Base-specific: `priced97_margin` is a kernel certificate on kaan's tables (`accL`, `grandL`, `unit`, `rLoWeight35`);
`rLoMq` / `ofReal_rLo_q` use kaan's rate `Rates.rLo = rLoWeight · 2^-256`. Nothing else here depends on the base.

This is a separate file because `Cover97` sits upstream of `Salt97Gate` and `FlagStep`: editing it would rebuild the
whole frozen lane.
-/

namespace ShrincsGolfCandidate.F5_2871.Salt97.Cover97

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871
open OccOwner BgsCode OccNumeric OccLocal OccFirewall OccComplete OccDP Rates BgsCover
open ShrincsGolfCandidate.F5_2871.Salt97.GateA
open scoped ENNReal BigOperators
open Classical

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-! ## 1. Gate A with a `2^-50` margin (kernel) -/

/-- **Gate A with margin:** at `GATE_LIM = 1209` and the cap-set load, the Gate A certificate holds with the factor
`(2^50 + 1)/2^50` (GateA's slack is about `2^-10.3`). -/
theorem priced97_margin :
    (2 ^ 50 + 1) * (accL GATE97 * grandL L97) ≤ 2 ^ 50 * (rLoWeight35 * unit) := by
  decide +kernel

/-- The margin rate, as a rational: `2^50/(2^50+1) · rLoWeight/2^256`. -/
def rLoMq : ℚ := (2 ^ 50 : ℚ) / (2 ^ 50 + 1) * (((Rates.rLoWeight : Nat) : ℚ) / (2 ^ 256 : ℚ))

theorem rLoWeight35_eq : (rLoWeight35 : Nat) = Rates.rLoWeight := by decide

/-- `Cover97.f5_coverage_gate97_le` at the margin rate (from `priced97_margin`). -/
theorem f5_coverage_gate97_le_margin (gl : Nat) (hgl : gl ≤ GATE97) (pos : Position) :
    ((accL gl : ℚ) / (2 ^ 256 : ℚ)) * f5PhysicalCoverage97 pos ≤ rLoMq := by
  calc
    _ ≤ ((accL gl : ℚ) / (2 ^ 256 : ℚ)) * interp (grandL L97) :=
      mul_le_mul_of_nonneg_left (f5_physicalCoverage97_le pos) (by positivity)
    _ ≤ _ := by
      unfold interp rLoMq
      have hp : (((2 ^ 50 + 1) * (accL gl * grandL L97) : Nat) : ℚ) ≤
          ((2 ^ 50 * (Rates.rLoWeight * unit) : Nat) : ℚ) := by
        have hmono : (2 ^ 50 + 1) * (accL gl * grandL L97) ≤
            (2 ^ 50 + 1) * (accL GATE97 * grandL L97) := by
          unfold accL; gcongr
        rw [← rLoWeight35_eq]
        exact_mod_cast hmono.trans priced97_margin
      have hp' : ((2 : ℚ) ^ 50 + 1) * ((accL gl : ℚ) * (grandL L97 : ℚ)) ≤
          (2 : ℚ) ^ 50 * (((Rates.rLoWeight : Nat) : ℚ) * (unit : ℚ)) := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hp
      have hu : (0 : ℚ) < unit := unit_pos
      have h256 : (0 : ℚ) < 2 ^ 256 := by positivity
      rw [div_mul_div_comm, div_mul_div_comm,
        div_le_div_iff₀ (mul_pos h256 hu) (mul_pos (by positivity) h256)]
      calc (accL gl : ℚ) * (grandL L97 : ℚ) * ((2 ^ 50 + 1) * 2 ^ 256)
          = 2 ^ 256 * (((2 : ℚ) ^ 50 + 1) * ((accL gl : ℚ) * (grandL L97 : ℚ))) := by ring
        _ ≤ 2 ^ 256 * ((2 : ℚ) ^ 50 * (((Rates.rLoWeight : Nat) : ℚ) * (unit : ℚ))) :=
          mul_le_mul_of_nonneg_left hp' h256.le
        _ = 2 ^ 50 * ((Rates.rLoWeight : Nat) : ℚ) * (2 ^ 256 * (unit : ℚ)) := by ring

/-! ## 2. `coverage97_base` with a general final constant -/

private theorem umean_def_eq' {A : Type*} [Fintype A] (f : A → ℚ) :
    umean A f = (∑ a : A, f a) / (Fintype.card A : ℚ) := rfl

attribute [local irreducible] umean

/-- `Cover97.coverage97_base` with the final constant generalised: any per-position bound `B` on the gate-weighted
physical coverage bounds the coverage probability by `B` (verbatim proof, last step generalised). -/
theorem coverage97_base_le (gl : Nat) (hgl : gl ≤ GATE97) (n : Nat) (hn : n ≤ L97) (B : ℚ)
    (hB : ∀ pos : Position, ((accL gl : ℚ) / (2 ^ 256 : ℚ)) * f5PhysicalCoverage97 pos ≤ B) :
    Pr[fun p : List HMsgDecoded × BitVec 256 =>
        hmsgAcceptGL gl p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
      do
        let hist ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))
        let x ← $ᵗ BitVec 256
        pure (hist, x)] ≤ ENNReal.ofReal ((B : ℚ) : ℝ) := by
  have hstep1 :
      Pr[fun p : List HMsgDecoded × BitVec 256 =>
          hmsgAcceptGL gl p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
        do
          let hist ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))
          let x ← $ᵗ BitVec 256
          pure (hist, x)] ≤
      Pr[fun p : List HMsgDecoded × BitVec 256 =>
          hmsgAcceptGL gl p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
        do
          let hist ← List.ofFn <$> ($ᵗ (Fin L97 → HMsgDecoded))
          let x ← $ᵗ BitVec 256
          pure (hist, x)] := by
    have hlife : n ≤ L97 := hn
    let eSplit : (Fin L97 → HMsgDecoded) ≃ (Fin n → HMsgDecoded) × (Fin (L97 - n) → HMsgDecoded) :=
      { toFun := fun f => (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlife⟩,
                           fun j => f ⟨n + j.val, by omega⟩)
        invFun := fun p i => if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - n, by omega⟩
        left_inv := fun f => by
          funext i; by_cases h : i.val < n <;> simp [h]
          congr 1; apply Fin.ext; dsimp; omega
        right_inv := fun p => by
          apply Prod.ext
          · funext i; simp [i.isLt]
          · funext j
            have hnot : ¬ (n + j.val < n) := by omega
            simp only [hnot, ↓reduceDIte]
            apply congrArg p.2; apply Fin.ext; dsimp; omega }
    have hlaw :
        𝒮[(fun f : Fin L97 → HMsgDecoded => fun i : Fin n => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlife⟩) <$>
            ($ᵗ (Fin L97 → HMsgDecoded))] =
        𝒮[$ᵗ (Fin n → HMsgDecoded)] := by
      have he := evalSPMF_map_bijective_uniform_cross (Fin L97 → HMsgDecoded) eSplit eSplit.bijective
      have hp := congrArg (fun d => Prod.fst <$> d) he
      calc
        _ = 𝒮[Prod.fst <$> (eSplit <$> ($ᵗ (Fin L97 → HMsgDecoded)))] := by
          simp only [Functor.map_map, eSplit, Equiv.coe_fn_mk]
        _ = 𝒮[Prod.fst <$> ($ᵗ ((Fin n → HMsgDecoded) × (Fin (L97 - n) → HMsgDecoded)))] := by
          simpa only [evalSPMF_map] using hp
        _ = _ := evalSPMF_map_fst_uniformSample_prod
    have hbind :
        (do let hist ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded)); let x ← $ᵗ BitVec 256; pure (hist, x)) =
        (($ᵗ (Fin n → HMsgDecoded)) >>= fun f => (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)) := by
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
    have hbindL :
        (do let hist ← List.ofFn <$> ($ᵗ (Fin L97 → HMsgDecoded)); let x ← $ᵗ BitVec 256; pure (hist, x)) =
        (($ᵗ (Fin L97 → HMsgDecoded)) >>= fun f => (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)) := by
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
    have hlaw_bind :
        𝒮[(($ᵗ (Fin n → HMsgDecoded)) >>= fun f => (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256))] =
        𝒮[(($ᵗ (Fin L97 → HMsgDecoded)) >>= fun f =>
          (fun x => (List.ofFn (fun i : Fin n => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlife⟩), x)) <$>
            ($ᵗ BitVec 256))] := by
      rw [evalSPMF_bind, ← hlaw, ← evalSPMF_bind, bind_map_left]
    rw [hbind, hbindL]
    have hpeq :
        Pr[fun p : List HMsgDecoded × BitVec 256 =>
            hmsgAcceptGL gl p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
          ($ᵗ (Fin n → HMsgDecoded)) >>= fun f => (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)] =
        Pr[fun p : List HMsgDecoded × BitVec 256 =>
            hmsgAcceptGL gl p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
          ($ᵗ (Fin L97 → HMsgDecoded)) >>= fun f =>
            (fun x => (List.ofFn (fun i : Fin n => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlife⟩), x)) <$>
              ($ᵗ BitVec 256)] := by
      simp only [probEvent_def, hlaw_bind]
    rw [hpeq, probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
    apply expectedValue_mono; intro f
    rw [probEvent_map, probEvent_map]
    apply probEvent_mono; intro x _ ⟨ha, hc⟩
    refine ⟨ha, bgsCoveredList_mono ?_ hc⟩
    intro d hd
    rw [List.mem_ofFn] at hd ⊢
    obtain ⟨i, rfl⟩ := hd
    exact ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hlife⟩, rfl⟩
  refine hstep1.trans ?_
  have hbindL :
      (do let hist ← List.ofFn <$> ($ᵗ (Fin L97 → HMsgDecoded)); let x ← $ᵗ BitVec 256; pure (hist, x)) =
      (($ᵗ (Fin L97 → HMsgDecoded)) >>= fun f => (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)) := by
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
  rw [hbindL, probEvent_bind_eq_expectedValue]
  have hper (f : Fin L97 → HMsgDecoded) :
      Pr[fun p : List HMsgDecoded × BitVec 256 =>
          hmsgAcceptGL gl p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
          (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)] =
      ENNReal.ofReal ((((accL gl : ℚ) / (2 ^ 256 : ℚ)) *
        umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0) : ℚ) : ℝ) := by
    rw [probEvent_map]
    dsimp only [Function.comp_def]
    exact prob_hmsgAcceptGL_pred gl (le_trans hgl (by decide)) (fun d => bgsCoveredList (List.ofFn f) d)
  have havg :
      expectedValue ($ᵗ (Fin L97 → HMsgDecoded)) (fun f =>
        Pr[fun p : List HMsgDecoded × BitVec 256 =>
            hmsgAcceptGL gl p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
            (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)]) =
      ENNReal.ofReal ((((accL gl : ℚ) / (2 ^ 256 : ℚ)) *
        umean (Fin L97 → HMsgDecoded) (fun f =>
          umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0)) : ℚ) : ℝ) := by
    rw [expectedValue, tsum_fintype]
    have hterm : ∀ f : Fin L97 → HMsgDecoded,
        Pr[= f | ($ᵗ (Fin L97 → HMsgDecoded))] *
          Pr[fun p : List HMsgDecoded × BitVec 256 =>
              hmsgAcceptGL gl p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
            (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)] =
        (Fintype.card (Fin L97 → HMsgDecoded) : ENNReal)⁻¹ *
          ENNReal.ofReal ((((accL gl : ℚ) / (2 ^ 256 : ℚ)) *
            umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0) : ℚ) : ℝ) := by
      intro f; rw [probOutput_uniformSample, hper f]
    rw [Finset.sum_congr rfl (fun f _ => hterm f), ← Finset.mul_sum]
    have hnn (f : Fin L97 → HMsgDecoded) :
        0 ≤ ((((accL gl : ℚ) / (2 ^ 256 : ℚ)) *
          umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0) : ℚ) : ℝ) := by
      exact_mod_cast mul_nonneg (by positivity)
        (umean_nonneg fun d => by split_ifs <;> norm_num)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun f _ => hnn f)]
    have hcard_pos : 0 < Fintype.card (Fin L97 → HMsgDecoded) := Fintype.card_pos
    rw [show ((Fintype.card (Fin L97 → HMsgDecoded) : ENNReal)⁻¹) =
        ENNReal.ofReal ((Fintype.card (Fin L97 → HMsgDecoded) : ℝ)⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hcard_pos), ENNReal.ofReal_natCast]]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply congrArg ENNReal.ofReal
    have hrat :
        ((Fintype.card (Fin L97 → HMsgDecoded) : ℚ)⁻¹ *
          ∑ f : Fin L97 → HMsgDecoded,
            ((accL gl : ℚ) / (2 ^ 256 : ℚ)) *
              umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0)) =
        ((accL gl : ℚ) / (2 ^ 256 : ℚ)) *
          umean (Fin L97 → HMsgDecoded) (fun f =>
            umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0)) := by
      rw [← Finset.mul_sum, umean_def_eq']
      ring
    have hratR := congrArg (fun q : ℚ => (q : ℝ)) hrat
    simpa only [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_sum] using hratR
  rw [havg, umean_L97_covered_eq]
  apply ENNReal.ofReal_le_ofReal
  have hgate : ((accL gl : ℚ) / (2 ^ 256 : ℚ)) * umean Position f5PhysicalCoverage97 ≤ B := by
    rw [← umean_mul_left]
    calc umean Position (fun pos => ((accL gl : ℚ) / (2 ^ 256 : ℚ)) * f5PhysicalCoverage97 pos)
        ≤ umean Position (fun _ => B) := umean_mono hB
      _ = B := umean_const Position _
  exact_mod_cast hgate


/-! ## 3. The margin rate and the coverage certificate at it -/

/-- `Cover97`'s private `ofReal_rLo_rat'` (verbatim, kaan's rate). -/
theorem ofReal_rLo_q :
    ENNReal.ofReal ((((Rates.rLoWeight : Nat) : ℚ) / (2 ^ 256 : ℚ) : ℚ) : ℝ) = Rates.rLo := by
  unfold Rates.rLo Rates.baseUnit
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, div_eq_mul_inv]

/-- **The margin rate** `rLoM = 2^50/(2^50+1) · rLo`: the per-call coverage rate that leaves room for C3. -/
noncomputable def rLoM : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ 50 / (2 ^ 50 + 1)) * Rates.rLo

theorem ofReal_rLoMq : ENNReal.ofReal ((rLoMq : ℚ) : ℝ) = rLoM := by
  have ha : (0 : ℝ) ≤ (((2 ^ 50 : ℚ) / (2 ^ 50 + 1) : ℚ) : ℝ) := by
    rw [Rat.cast_nonneg]; positivity
  unfold rLoMq rLoM
  rw [Rat.cast_mul, ENNReal.ofReal_mul ha, ofReal_rLo_q]
  congr 2
  push_cast
  ring

/-- **The margin closes:** `rLoM + 2^-50 · rLoM = rLo`. -/
theorem rLoM_add : rLoM + ((2 : ℝ≥0∞) ^ 50)⁻¹ * rLoM = Rates.rLo := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ 50 := by positivity
  have hi : ((2 : ℝ≥0∞) ^ 50)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ 50)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos h2pos, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have ha : (0 : ℝ) ≤ (2 : ℝ) ^ 50 / (2 ^ 50 + 1) := by positivity
  have hi0 : (0 : ℝ) ≤ ((2 : ℝ) ^ 50)⁻¹ := by positivity
  have key : ENNReal.ofReal ((2 : ℝ) ^ 50 / (2 ^ 50 + 1)) +
      ((2 : ℝ≥0∞) ^ 50)⁻¹ * ENNReal.ofReal ((2 : ℝ) ^ 50 / (2 ^ 50 + 1)) = 1 := by
    rw [hi, ← ENNReal.ofReal_mul hi0, ← ENNReal.ofReal_add ha (mul_nonneg hi0 ha), ← ENNReal.ofReal_one]
    congr 1
    field_simp
  unfold rLoM
  calc ENNReal.ofReal ((2 : ℝ) ^ 50 / (2 ^ 50 + 1)) * Rates.rLo +
        ((2 : ℝ≥0∞) ^ 50)⁻¹ * (ENNReal.ofReal ((2 : ℝ) ^ 50 / (2 ^ 50 + 1)) * Rates.rLo)
      = (ENNReal.ofReal ((2 : ℝ) ^ 50 / (2 ^ 50 + 1)) +
          ((2 : ℝ≥0∞) ^ 50)⁻¹ * ENNReal.ofReal ((2 : ℝ) ^ 50 / (2 ^ 50 + 1))) * Rates.rLo := by ring
    _ = Rates.rLo := by rw [key, one_mul]

theorem rLoM_le : rLoM ≤ Rates.rLo := by
  rw [← rLoM_add]; exact le_self_add

/-- `Cover97.coverage97_base` at the margin rate. -/
theorem coverage97_base_margin (gl : Nat) (hgl : gl ≤ GATE97) (n : Nat) (hn : n ≤ L97) :
    Pr[fun p : List HMsgDecoded × BitVec 256 =>
        hmsgAcceptGL gl p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
      do
        let hist ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))
        let x ← $ᵗ BitVec 256
        pure (hist, x)] ≤ rLoM := by
  rw [← ofReal_rLoMq]
  exact coverage97_base_le gl hgl n hn rLoMq (f5_coverage_gate97_le_margin gl hgl)

/-- **`coverage97_margin`**: `Cover97.coverage97` (same binders) at the margin rate `rLoM`. -/
theorem coverage97_margin (gl : Nat) (hgl : gl ≤ GATE97) (tgt : Nat → Nat) (n : Nat) (hn : n ≤ L97) :
    Pr[fun p : List HMsgDecoded × BitVec 256 =>
        hmsgAcceptTGL gl tgt p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
      do
        let hist ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))
        let x ← $ᵗ BitVec 256
        pure (hist, x)] ≤ rLoM := by
  refine le_trans (le_of_eq ?_) (coverage97_base_margin gl hgl n hn)
  rw [probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
  congr 1
  funext hist
  simp only [bind_pure_comp, probEvent_map, Function.comp_def]
  exact keyed_point97 gl tgt hist

/-- `Salt97Gate.coverage97` at the margin rate. -/
theorem coverageBound97_margin (tgt : Nat → Nat) : CoverageBound97 tgt rLoM := by
  intro n hn
  exact coverage97_margin GATE_LIM97 le_rfl tgt n (le_of_le_of_eq hn (by decide))

/-! ## 4. The coverage bullet with C3 folded in -/

/-- **The `hc` bullet with the flagged-coverage loss**: coverage at the margin rate plus the C3 budget
(the shape of `Salt97Laws.flaggedCover97`) fit `Q · rLo`. -/
theorem hc_margin {α : Type} (p : ProbComp α) (hit coverF : α → Prop) (Q : ℕ) (D : ℝ≥0∞)
    (hhit : Pr[hit | p] ≤ (Q : ℝ≥0∞) * rLoM)
    (hflag : Pr[coverF | p] ≤ (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 50)⁻¹ * D) (hD : D ≤ rLoM) :
    Pr[fun z => hit z ∨ coverF z | p] ≤ (Q : ℝ≥0∞) * Rates.rLo := by
  calc Pr[fun z => hit z ∨ coverF z | p] ≤ Pr[hit | p] + Pr[coverF | p] := probEvent_or_le _ _ _
    _ ≤ (Q : ℝ≥0∞) * rLoM + (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 50)⁻¹ * rLoM :=
        add_le_add hhit (hflag.trans (mul_le_mul' le_rfl hD))
    _ = (Q : ℝ≥0∞) * (rLoM + ((2 : ℝ≥0∞) ^ 50)⁻¹ * rLoM) := by ring
    _ = (Q : ℝ≥0∞) * Rates.rLo := by rw [rLoM_add]

#print axioms priced97_margin
#print axioms coverage97_margin
#print axioms coverageBound97_margin
#print axioms rLoM_add
#print axioms hc_margin

end ShrincsGolfCandidate.F5_2871.Salt97.Cover97
