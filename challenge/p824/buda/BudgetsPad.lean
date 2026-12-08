import ShrincsGolfCandidate.M167_2832.BudgetWitnesses
import ShrincsGolfCandidate.M167_2832.WotsCode
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic

/-!
# Stopped-search arithmetic for the 2,822-byte row

This module uses the WOTS fibre count and the public parameters. No definition
depends on a search result, an oracle cache or a signing program. `PadRow` holds
the numeric side of the later `BudgetsSign` recursion.
-/

namespace ShrincsGolfCandidate.M167_2832

-- DEF headers (SPEC §§1,8). Move these declarations to Params when merging DEF.
def searchedLayers : List Nat := [0,1,3]
def padEnabled (l : Nat) : Bool := searchedLayers.contains l
abbrev PAD_TRIALS : Nat := 32768
def padBase (l : Nat) : Nat := if l = 3 then 6 else 5
def padJoins (l : Nat) : Nat := htHeight l - 1 - padBase l
def padMod (l : Nat) : Nat := if l = 3 then 161 else 256

namespace Budgets

open ShrincsGolf BudgetWitnesses
open scoped ENNReal

set_option maxHeartbeats 800000
set_option exponentiation.threshold 2048

noncomputable def padAtom : ℝ := 1 / (MERKLE_RADIX : ℝ) + 1 / (2 : ℝ)^184

/-- Lower bound for a nonzero candidate. The quotient of low-word counts is Nat division. -/
noncomputable def padHit (c m : Nat) : ℝ :=
  (1 - ((c - 1 : Nat) : ℝ) * ((PAD_TRIALS + 1 : Nat) : ℝ) * padAtom) *
    (((2^LO_A / m : Nat) : ℝ) / (2 : ℝ)^LO_A)

noncomputable def padFactor (p z : ℝ) (c : Nat) : ℝ :=
  p * z^c / (1 - (1-p) * z^c)

def reachableEnabledTrees (l : Nat) : Nat :=
  if padEnabled l then
    match l with
    | 0 => htN 1 * htN 2 * htN 3
    | 1 => htN 2 * htN 3
    | 2 => htN 3
    | 3 => 1
    | _ => 0
  else 0

/-- One top tree; one lower tree for each reachable tuple of leaves above an enabled layer. -/
noncomputable def epsPad : ℝ :=
  (reachableEnabledTrees 3 : ℝ) * (1 - padHit 2 161)^(PAD_TRIALS-1) +
    ((reachableEnabledTrees 0 + reachableEnabledTrees 1 : Nat) : ℝ) *
      (1 - padHit 4 256)^(PAD_TRIALS-1)

noncomputable def zKeygen : ENNReal :=
  (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_KEYGEN)

namespace PadRow

/-- Definitionally the live zrR, and likewise for the ENNReal base zSign. -/
noncomputable def Z : ℝ := (ZR_NUM : ℝ) / ZR_DEN
noncomputable def Zk : ℝ := (ZK_NUM : ℝ) / ZK_DEN
noncomputable def signBase : ENNReal :=
  (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN)

def fracQ (a b : Nat) : ℚ := (a : ℚ) / b
def gridQ (sn sd ip : Nat) : ℚ := fracQ sn sd * 2^ip

@[simp] theorem cast_fracQ (a b : Nat) : (fracQ a b : ℝ) = (a : ℝ) / b := by
  simp only [fracQ, Rat.cast_div, Rat.cast_natCast]

@[simp] theorem cast_gridQ (a b i : Nat) :
    (gridQ a b i : ℝ) = (a : ℝ) / b * 2^i := by
  simp [gridQ]

end PadRow

open PadRow

theorem padAtom_eq : padAtom = (ATOM_NUM : ℝ) / ATOM_DEN := by
  norm_num [padAtom, MERKLE_RADIX, HI_A, LO_A, ATOM_NUM, ATOM_DEN]

theorem padHit_top_eq : padHit 2 161 = (TOP_HIT_NUM : ℝ) / TOP_HIT_DEN := by
  rw [padHit, padAtom_eq]
  norm_num [PAD_TRIALS, LO_A, ATOM_NUM, ATOM_DEN, TOP_HIT_NUM, TOP_HIT_DEN]

theorem padHit_lower_eq : padHit 4 256 = (LOWER_HIT_NUM : ℝ) / LOWER_HIT_DEN := by
  rw [padHit, padAtom_eq]
  norm_num [PAD_TRIALS, LO_A, ATOM_NUM, ATOM_DEN, LOWER_HIT_NUM, LOWER_HIT_DEN]

theorem padHit_top_bounds : (1 : ℝ)/162 < padHit 2 161 ∧ padHit 2 161 < 1/161 := by
  rw [padHit_top_eq]; norm_num [TOP_HIT_NUM, TOP_HIT_DEN]

theorem padHit_lower_bounds : (1 : ℝ)/257 < padHit 4 256 ∧ padHit 4 256 < 1/256 := by
  rw [padHit_lower_eq]; norm_num [LOWER_HIT_NUM, LOWER_HIT_DEN]

theorem pad_sites :
    (padJoins 3, padMod 3) = (2,161) ∧ (padJoins 0, padMod 0) = (4,256) ∧
    (padJoins 1, padMod 1) = (4,256) := by decide

theorem padFactor_top_denom_pos : 0 < 1 - (1-padHit 2 161)*Z^2 := by
  rw [padHit_top_eq]; norm_num [Z, ZR_NUM, ZR_DEN, TOP_HIT_NUM, TOP_HIT_DEN]

theorem padFactor_lower_denom_pos : 0 < 1 - (1-padHit 4 256)*Z^4 := by
  rw [padHit_lower_eq]; norm_num [Z, ZR_NUM, ZR_DEN, LOWER_HIT_NUM, LOWER_HIT_DEN]

theorem padFactor_key_denom_pos : 0 < 1 - (1-padHit 2 161)*Zk^2 := by
  rw [padHit_top_eq]; norm_num [Zk, ZK_NUM, ZK_DEN, TOP_HIT_NUM, TOP_HIT_DEN]

/-- At the fixed point: pay for the first nonzero trial even when trial zero could win. -/
theorem padFactor_step {p z : ℝ} {c : Nat} (hd : 0 < 1 - (1-p)*z^c) :
    z^c * (p + (1-p)*padFactor p z c) = padFactor p z c := by
  have hG : padFactor p z c * (1 - (1-p)*z^c) = p * z^c := by
    unfold padFactor
    exact div_mul_cancel₀ _ hd.ne'
  linear_combination (-1 : ℝ) * hG

theorem padFactor_top_eq : padFactor (padHit 2 161) Z 2 = (TOP_G_NUM : ℝ)/TOP_G_DEN := by
  rw [padFactor, padHit_top_eq]
  norm_num [Z, ZR_NUM, ZR_DEN, TOP_HIT_NUM, TOP_HIT_DEN, TOP_G_NUM, TOP_G_DEN]

theorem padFactor_lower_eq :
    padFactor (padHit 4 256) Z 4 = (LOWER_G_NUM : ℝ)/LOWER_G_DEN := by
  rw [padFactor, padHit_lower_eq]
  norm_num [Z, ZR_NUM, ZR_DEN, LOWER_HIT_NUM, LOWER_HIT_DEN, LOWER_G_NUM, LOWER_G_DEN]

theorem padFactor_key_eq : padFactor (padHit 2 161) Zk 2 = (KEY_G_NUM : ℝ)/KEY_G_DEN := by
  rw [padFactor, padHit_top_eq]
  norm_num [Zk, ZK_NUM, ZK_DEN, TOP_HIT_NUM, TOP_HIT_DEN, KEY_G_NUM, KEY_G_DEN]

theorem padFactor_top_bounds :
    1 ≤ padFactor (padHit 2 161) Z 2 ∧ padFactor (padHit 2 161) Z 2 ≤ 1000954476722/10^12 := by
  rw [padFactor_top_eq]; norm_num [TOP_G_NUM, TOP_G_DEN]

theorem padFactor_lower_bounds :
    1 ≤ padFactor (padHit 4 256) Z 4 ∧ padFactor (padHit 4 256) Z 4 ≤ 1003041674880/10^12 := by
  rw [padFactor_lower_eq]; norm_num [LOWER_G_NUM, LOWER_G_DEN]

theorem one_le_padFactor_key : 1 ≤ padFactor (padHit 2 161) Zk 2 := by
  rw [padFactor_key_eq]; norm_num [KEY_G_NUM, KEY_G_DEN]

namespace PadRow

/-! Directed binary powering (the pilot BudgetsInfra argument). Each square is
followed by a division back to a fixed grid. The proof is by induction on the
number of bits, before any concrete exponent is supplied. -/
private noncomputable def fpVal (n : Nat) : ℝ := (n : ℝ) / fpUnit

private theorem div_round (a d : Nat) (hd : 0 < d) :
    ((a / d : Nat) : ℝ) ≤ (a : ℝ) / d ∧ (a : ℝ) / d ≤ ((a / d + 1 : Nat) : ℝ) := by
  have h : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ h).2
    exact_mod_cast Nat.div_mul_le_self a d
  · apply (div_le_iff₀ h).2
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (a / d))).le

private theorem fp_round (x b : Nat) :
    fpVal (x*x*b / (fpUnit*fpUnit)) ≤ fpVal x ^ 2 * fpVal b ∧
    fpVal x ^ 2 * fpVal b ≤ fpVal (x*x*b / (fpUnit*fpUnit) + 1) := by
  obtain ⟨hl, hu⟩ := div_round (x*x*b) (fpUnit*fpUnit) (by decide)
  have hd : (0:ℝ) < fpUnit := by norm_num [fpUnit]
  have he : fpVal x ^ 2 * fpVal b =
      (((x*x*b : Nat) : ℝ) / ((fpUnit*fpUnit : Nat) : ℝ)) / fpUnit := by
    unfold fpVal; push_cast; field_simp [hd.ne'] <;> ring
  rw [he]
  exact ⟨div_le_div_of_nonneg_right hl hd.le, div_le_div_of_nonneg_right hu hd.le⟩

private theorem roundedPow_bounds (a : Nat) : ∀ k n, n < 2^k →
    fpVal (roundedPow false a k n) ≤ fpVal a ^ n ∧
    fpVal a ^ n ≤ fpVal (roundedPow true a k n) := by
  intro k; induction k with
  | zero =>
    intro n hn; have : n = 0 := by simpa using hn
    subst n; simp [roundedPow, fpVal, fpUnit]
  | succ k ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst n; simp [roundedPow, fpVal, fpUnit]
    rw [pow_succ] at hn
    obtain ⟨hl, hu⟩ := ih (n/2) (by omega)
    let b := if n % 2 = 0 then fpUnit else a
    have hb : 0 ≤ fpVal b := by unfold fpVal; positivity
    have he : fpVal a ^ n = (fpVal a ^ (n/2))^2 * fpVal b := by
      by_cases hh : n % 2 = 0
      · conv_lhs => rw [show n = n/2 * 2 by omega, pow_mul]
        simp [b, hh, fpVal, fpUnit]
      · conv_lhs => rw [show n = n/2 * 2 + 1 by omega, pow_succ, pow_mul]
        simp [b, hh]
    rw [he]
    simp only [roundedPow, h0, if_false, Bool.false_eq_true, Nat.add_zero, ↓reduceIte]
    exact ⟨(fp_round _ b).1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by unfold fpVal; positivity) hl 2) hb),
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold fpVal; positivity) hu 2) hb).trans
        (fp_round _ b).2⟩

private theorem base_of_check (b k a : Nat) (hb : 0 < b) (hk : b < 2^k)
    (hc : fpUnit * 2^16 ≤ roundedPow false a k b) :
    (2 : ENNReal)^((16 : ℝ)/b) ≤ ENNReal.ofReal (fpVal a) := by
  have hd : (0 : ℝ) < fpUnit := by norm_num [fpUnit]
  have hl : (2 : ℝ)^16 ≤ fpVal (roundedPow false a k b) := by
    apply (le_div_iff₀ hd).2
    rw [mul_comm]; exact_mod_cast hc
  have hu := (roundedPow_bounds a k b hk).1
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hr : (2 : ℝ)^((16 : ℝ)/b) ≤ fpVal a := by
    rw [← pow_le_pow_iff_left₀ (by positivity : 0 ≤ (2 : ℝ)^((16 : ℝ)/b))
      (by unfold fpVal; positivity : 0 ≤ fpVal a) hb.ne',
      ← Real.rpow_natCast ((2 : ℝ)^((16 : ℝ)/b)) b, ← Real.rpow_mul (by norm_num),
      div_mul_cancel₀ _ hb', show (2 : ℝ)^(16 : ℝ) = (2 : ℝ)^(16 : Nat) by norm_num]
    exact hl.trans hu
  have he : (2 : ENNReal)^((16 : ℝ)/b) = ENNReal.ofReal ((2 : ℝ)^((16 : ℝ)/b)) := by
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp
  rw [he]
  exact ENNReal.ofReal_le_ofReal hr

private theorem upper_of_check {k n a v d : Nat} (hn : n < 2^k) (hd : 0 < d)
    (hc : roundedPow true a k n * d ≤ v * fpUnit) :
    fpVal a ^ n ≤ (v : ℝ)/d := by
  refine (roundedPow_bounds a k n hn).2.trans ?_
  unfold fpVal
  apply (div_le_div_iff₀ (by norm_num [fpUnit]) (by exact_mod_cast hd)).2
  exact_mod_cast hc

private theorem zk_fp : fpVal ZK_FP = Zk := by
  norm_num [fpVal, ZK_FP, fpUnit, Zk, ZK_NUM, ZK_DEN]

private theorem zs_fp : fpVal ZR_FP = Z := by
  norm_num [fpVal, ZR_FP, fpUnit, Z, ZR_NUM, ZR_DEN]

theorem signBase_le : signBase ≤ ENNReal.ofReal Z := by
  rw [← zs_fp]
  exact base_of_check BUDGET_SIGN_CERT 22 ZR_FP (by decide) (by decide) signBase_ok

end PadRow

theorem zKeygen_le : zKeygen ≤ ENNReal.ofReal Zk := by
  rw [← PadRow.zk_fp]
  exact PadRow.base_of_check BUDGET_KEYGEN_CERT 19 ZK_FP (by decide) (by decide) keyBase_ok

theorem one_le_zKeygen : 1 ≤ zKeygen := by
  change (1 : ENNReal) ≤ (2 : ENNReal)^((16 : ℝ)/395263)
  calc _ = (2 : ENNReal)^(0 : ℝ) := by simp
       _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

/-- Charge the ordinary build and at most the final pk block; valid even on exhaustion. -/
theorem key_fixed_price : zKeygen^392639 ≤ ENNReal.ofReal ((KEY_FIXED_NUM : ℝ)/KEY_FIXED_DEN) := by
  have h := PadRow.upper_of_check (k := 19) (n := KEYGEN_COMPS_CERT)
    (a := ZK_FP) (by decide) (by decide : 0 < KEY_FIXED_DEN) keyFixed_ok
  rw [PadRow.zk_fp] at h
  refine (pow_le_pow_left' zKeygen_le 392639).trans ?_
  rw [← ENNReal.ofReal_pow (by unfold Zk; positivity)]
  exact ENNReal.ofReal_le_ofReal h

private theorem top_miss_nonneg : 0 ≤ 1 - padHit 2 161 := by linarith [padHit_top_bounds.2]
private theorem lower_miss_nonneg : 0 ≤ 1 - padHit 4 256 := by linarith [padHit_lower_bounds.2]

theorem padTail_top_le :
    (1 - padHit 2 161)^(PAD_TRIALS-1) ≤ (TOP_FAIL_NUM : ℝ)/TOP_FAIL_DEN := by
  have h : 1 - padHit 2 161 ≤ PadRow.fpVal TOP_MISS_FP := by
    rw [padHit_top_eq]
    norm_num [PadRow.fpVal, TOP_MISS_FP, TOP_HIT_NUM, TOP_HIT_DEN, fpUnit]
  exact (pow_le_pow_left₀ top_miss_nonneg h (PAD_TRIALS-1)).trans
    (PadRow.upper_of_check (k := 15) (by decide) (by decide) topTail_ok)

theorem padTail_lower_le :
    (1 - padHit 4 256)^(PAD_TRIALS-1) ≤ (LOWER_FAIL_NUM : ℝ)/LOWER_FAIL_DEN := by
  have h : 1 - padHit 4 256 ≤ PadRow.fpVal LOWER_MISS_FP := by
    rw [padHit_lower_eq]
    norm_num [PadRow.fpVal, LOWER_MISS_FP, LOWER_HIT_NUM, LOWER_HIT_DEN, fpUnit]
  exact (pow_le_pow_left₀ lower_miss_nonneg h (PAD_TRIALS-1)).trans
    (PadRow.upper_of_check (k := 15) (by decide) (by decide) lowerTail_ok)

theorem padTail_top_lt : (1 - padHit 2 161)^(PAD_TRIALS-1) < (1/2 : ℝ)^294 :=
  padTail_top_le.trans_lt (by norm_num [TOP_FAIL_NUM, TOP_FAIL_DEN])

theorem reachable_lower_trees :
    htN 1 * htN 2 * htN 3 = TREES_L0 ∧ htN 2 * htN 3 = TREES_L1 := by decide

theorem epsPad_primary_eq :
    epsPad = (1 - padHit 2 161)^(PAD_TRIALS-1) +
      ((TREES_L0 + TREES_L1 : Nat) : ℝ) * (1 - padHit 4 256)^(PAD_TRIALS-1) := by
  unfold epsPad
  rw [show reachableEnabledTrees 3 = 1 by decide, Nat.cast_one, one_mul,
    show reachableEnabledTrees 0 = TREES_L0 by decide,
    show reachableEnabledTrees 1 = TREES_L1 by decide]

theorem epsPad_nonneg : 0 ≤ epsPad := by
  rw [epsPad_primary_eq]
  exact add_nonneg (pow_nonneg top_miss_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg lower_miss_nonneg _))

theorem epsPad_le_json : epsPad ≤ (PAD_UNION_NUM : ℝ)/PAD_UNION_DEN := by
  rw [epsPad_primary_eq]
  refine (add_le_add padTail_top_le
    (mul_le_mul_of_nonneg_left padTail_lower_le (Nat.cast_nonneg (TREES_L0 + TREES_L1)))).trans ?_
  norm_num [TREES_L0, TREES_L1, TOP_FAIL_NUM, TOP_FAIL_DEN, LOWER_FAIL_NUM, LOWER_FAIL_DEN,
    PAD_UNION_NUM, PAD_UNION_DEN]

theorem epsPad_lt : epsPad < (776553/1000000 : ℝ)*(1/2 : ℝ)^157 :=
  epsPad_le_json.trans_lt (by norm_num [PAD_UNION_NUM, PAD_UNION_DEN])

theorem epsPad_lt_pow : epsPad < (1/2 : ℝ)^157 := epsPad_lt.trans (by norm_num)

theorem completeness_le_json :
    epsPad + 4*(1/2 : ℝ)^299 + (1/2 : ℝ)^150 + (1/2 : ℝ)^146 ≤
      (COMPLETE_NUM : ℝ)/COMPLETE_DEN := by
  calc _ ≤ (PAD_UNION_NUM : ℝ)/PAD_UNION_DEN + 4*(1/2 : ℝ)^299 + (1/2 : ℝ)^150 +
          (1/2 : ℝ)^146 := by
            exact add_le_add (add_le_add (add_le_add epsPad_le_json le_rfl) le_rfl) le_rfl
       _ = _ := by norm_num [PAD_UNION_NUM, PAD_UNION_DEN, COMPLETE_NUM, COMPLETE_DEN]

theorem completeness_union_lt_scaled :
    epsPad + 4*(1/2 : ℝ)^299 + (1/2 : ℝ)^150 + (1/2 : ℝ)^146 <
      (531440/1000000 : ℝ)*(1/2 : ℝ)^145 :=
  completeness_le_json.trans_lt (by norm_num [COMPLETE_NUM, COMPLETE_DEN])

theorem completeness_union_lt :
    epsPad + 4*(1/2 : ℝ)^299 + (1/2 : ℝ)^150 + (1/2 : ℝ)^146 < (1/2 : ℝ)^145 :=
  completeness_union_lt_scaled.trans (by norm_num)

namespace PadRow

/-! The live 1024th-root comparison. Kept independent of Scheme so BUD-A can
build before BudgetsInfra; its base is definitionally Budgets.zSign. -/
theorem signBase_eq_ofReal : signBase = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN)) := by
  unfold signBase COMPRESSION_TAIL_PARAMETER
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp

theorem sign_grid_le (n ip fa : Nat) (sn sd : Nat) (hsd : 0 < sd)
    (hexp : 16 * n * 1024 ≤ (1024 * ip + fa) * BUDGET_SIGN)
    (hroot : 2 ^ fa * sd ^ 1024 ≤ sn ^ 1024) :
    signBase ^ n ≤ ENNReal.ofReal (((sn : ℝ) / (sd : ℝ)) * 2 ^ ip) := by
  have hsdR : (0 : ℝ) < sd := by exact_mod_cast hsd
  have hs0 : (0 : ℝ) ≤ (sn : ℝ) / (sd : ℝ) := by positivity
  have h1 : signBase ^ n = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN * n)) := by
    rw [signBase_eq_ofReal, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
  rw [h1]
  apply ENNReal.ofReal_le_ofReal
  have hrootR : (2 : ℝ) ^ fa ≤ ((sn : ℝ) / (sd : ℝ)) ^ 1024 := by
    rw [div_pow, le_div_iff₀ (pow_pos hsdR 1024)]
    exact_mod_cast hroot
  have hfrac : (2 : ℝ) ^ ((fa : ℝ) / 1024) ≤ (sn : ℝ) / (sd : ℝ) := by
    have hx : 0 ≤ (2 : ℝ) ^ ((fa : ℝ) / 1024) := by positivity
    rw [← pow_le_pow_iff_left₀ hx hs0 (by norm_num : (1024 : ℕ) ≠ 0),
      ← Real.rpow_natCast ((2 : ℝ) ^ ((fa : ℝ) / 1024)) 1024, ← Real.rpow_mul (by norm_num),
      show (fa : ℝ) / 1024 * ((1024 : ℕ) : ℝ) = (fa : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact hrootR
  calc (2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN * n) ≤ (2 : ℝ) ^ ((ip : ℝ) + (fa : ℝ) / 1024) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hc : ((16 * n * 1024 : ℕ) : ℝ) ≤ (((1024 * ip + fa) * BUDGET_SIGN : ℕ) : ℝ) := by
          exact_mod_cast hexp
        unfold BUDGET_SIGN at hc ⊢
        push_cast at hc ⊢
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
        linarith
    _ = (2 : ℝ) ^ ip * (2 : ℝ) ^ ((fa : ℝ) / 1024) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ip * ((sn : ℝ) / (sd : ℝ)) := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = ((sn : ℝ) / (sd : ℝ)) * 2 ^ ip := mul_comm _ _

def dirtyQ : ℚ := gridQ zDirty_SN zDirty_SD zDirty_IP

theorem dirty_blocks : padJoins 0 * (PAD_TRIALS-1) = 131068 := by decide

theorem dirty_price_eq : (dirtyQ : ℝ) = 1474828167/1000000000 := by
  norm_num [dirtyQ, zDirty_SN, zDirty_SD, zDirty_IP]

theorem dirty_price_le :
    signBase^(padJoins 0 * (PAD_TRIALS-1)) ≤ ENNReal.ofReal (dirtyQ : ℝ) := by
  rw [dirty_blocks, dirtyQ, cast_gridQ]
  exact sign_grid_le zDirty_N zDirty_IP zDirty_FA zDirty_SN zDirty_SD (by decide)
    zDirty_pow_ok.1 zDirty_pow_ok.2

theorem one_le_signBase : 1 ≤ signBase := by
  change (1 : ENNReal) ≤ 2^((16 : ℝ)/3744996)
  calc _ = (2 : ENNReal)^(0 : ℝ) := by simp
       _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

/-- Stop at the actual nonzero count. This inequality is the replacement on a layer-0 replay. -/
theorem dirty_price_of_le {t : Nat} (ht : t ≤ PAD_TRIALS-1) :
    signBase^(padJoins 0 * t) ≤ ENNReal.ofReal (dirtyQ : ℝ) :=
  (pow_le_pow_right₀ one_le_signBase (Nat.mul_le_mul_left (padJoins 0) ht)).trans dirty_price_le

/-! WOTS prices and the four-layer affine maps. Only successful builds pay g.
In particular, in the danger branch layer 1 has a dirty WOTS counter but a
fresh pad search. The top search is outside both maps. -/

def wotsHitQ (l : Nat) : ℚ := fracQ (K_HIT_144 * N_HTX l) (2^144)
def srQ : Nat → ℚ
  | 0 => fracQ SR0_NUM SR0_DEN
  | 1 => fracQ SR1_NUM SR1_DEN
  | 2 => fracQ SR2_NUM SR2_DEN
  | _ => fracQ SR3_NUM SR3_DEN

def zTrQ : Nat → ℚ
  | 0 => gridQ zTr0_SN zTr0_SD zTr0_IP
  | 1 => gridQ zTr1_SN zTr1_SD zTr1_IP
  | 2 => gridQ zTr2_SN zTr2_SD zTr2_IP
  | _ => gridQ zTr3_SN zTr3_SD zTr3_IP

def zRrQ : Nat → ℚ
  | 0 => gridQ zRr0_SN zRr0_SD zRr0_IP
  | 1 => gridQ zRr1_SN zRr1_SD zRr1_IP
  | 2 => gridQ zRr2_SN zRr2_SD zRr2_IP
  | _ => gridQ zRr3_SN zRr3_SD zRr3_IP

def sibQ (l : Nat) : ℚ := if l < 3 then gridQ zSib_SN zSib_SD zSib_IP else 1

/-- Section 4: the tree is charged on a WOTS hit; a sibling is charged on every visit. -/
def leafBlocks (l : Nat) : Nat := (htL l + 1)/2 + htL l * (htW l-1) + WOTS_LEAF_BLOCKS
def sibBlocks (l : Nat) : Nat := if l < 3 then leafBlocks l else 0
def treeBlocks (l : Nat) : Nat :=
  if l < 3 then (htN l-1)*leafBlocks l + (2^htHeight l - htN l)*7 + 2^htHeight l - 2
  else (htL l + 1)/2 + htL l * (htW l-1) - htV l

theorem sib_price_le {l : Nat} (hl : l < 4) : signBase^(sibBlocks l) ≤ ENNReal.ofReal (sibQ l : ℝ) := by
  by_cases h : l < 3
  · have hn : sibBlocks l ≤ zSib_N := by interval_cases l <;> decide
    simp only [sibQ, if_pos h, cast_gridQ]
    exact (pow_le_pow_right₀ one_le_signBase hn).trans (sign_grid_le zSib_N zSib_IP zSib_FA
      zSib_SN zSib_SD (by decide) zSib_pow_ok.1 zSib_pow_ok.2)
  · simp [sibQ, sibBlocks, h]

theorem tree_price_le {l : Nat} (hl : l < 4) :
    signBase^(sibBlocks l + treeBlocks l) ≤ ENNReal.ofReal (zTrQ l : ℝ) := by
  have cases4 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases cases4 with rfl | rfl | rfl | rfl <;> simp only [zTrQ, cast_gridQ]
  · exact sign_grid_le zTr0_N zTr0_IP zTr0_FA zTr0_SN zTr0_SD (by decide)
      zTr0_pow_ok.1 zTr0_pow_ok.2
  · exact sign_grid_le zTr1_N zTr1_IP zTr1_FA zTr1_SN zTr1_SD (by decide)
      zTr1_pow_ok.1 zTr1_pow_ok.2
  · exact sign_grid_le zTr2_N zTr2_IP zTr2_FA zTr2_SN zTr2_SD (by decide)
      zTr2_pow_ok.1 zTr2_pow_ok.2
  · exact sign_grid_le zTr3_N zTr3_IP zTr3_FA zTr3_SN zTr3_SD (by decide)
      zTr3_pow_ok.1 zTr3_pow_ok.2

theorem wotsHit_of_fibre (l c : Nat) (hc : c < htCarryT l) :
    fracQ ((Finset.univ.filter (fun a : BitVec 256 => (WotsCode.decodeHWotsTarget l c a).isSome)).card)
      (2^256) = wotsHitQ l := by
  rw [WotsCode.card_decodeHWotsTarget_some l c hc]
  norm_num [wotsHitQ, fracQ, Nat.cast_mul] <;> ring

theorem wots_geo_step {l : Nat} (hl : l < 4) :
    fracQ ZR_NUM ZR_DEN * (wotsHitQ l + (1-wotsHitQ l)*srQ l) ≤ srQ l := by
  interval_cases l <;> decide +kernel

theorem wots_cap_exp {l : Nat} (hl : l < 4) :
    let n := K_HIT_144 * N_HTX l
    let d := 2^144
    2 * htPrBits l * 6931471808 * d * d ≤
      (2*n*d + n*n) * htMaxCtr l * 10000000000 := by
  interval_cases l <;> decide +kernel

theorem counter_price_le {l : Nat} (hl : l < 4) :
    signBase^(htMaxCtr l) ≤ ENNReal.ofReal (zRrQ l : ℝ) := by
  have cases4 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases cases4 with rfl | rfl | rfl | rfl <;> simp only [zRrQ, cast_gridQ]
  · exact sign_grid_le zRr0_N zRr0_IP zRr0_FA zRr0_SN zRr0_SD (by decide)
      zRr0_pow_ok.1 zRr0_pow_ok.2
  · exact sign_grid_le zRr1_N zRr1_IP zRr1_FA zRr1_SN zRr1_SD (by decide)
      zRr1_pow_ok.1 zRr1_pow_ok.2
  · exact sign_grid_le zRr2_N zRr2_IP zRr2_FA zRr2_SN zRr2_SD (by decide)
      zRr2_pow_ok.1 zRr2_pow_ok.2
  · exact sign_grid_le zRr3_N zRr3_IP zRr3_FA zRr3_SN zRr3_SD (by decide)
      zRr3_pow_ok.1 zRr3_pow_ok.2

def counterQ (h l : Nat) : ℚ := if h ≤ l then srQ l else zRrQ l
def missQ (h l : Nat) : ℚ :=
  sibQ l * zRrQ l * (if h ≤ l then (1/2 : ℚ)^(htPrBits l) else 1)

noncomputable def g (h l : Nat) : ℝ :=
  if l < 3 ∧ padEnabled l = true then
    if h = 2 ∧ l = 0 then (dirtyQ : ℝ) else padFactor (padHit 4 256) Z 4
  else 1

def gQ (h l : Nat) : ℚ :=
  if l < 3 ∧ padEnabled l = true then
    if h = 2 ∧ l = 0 then dirtyQ else fracQ LOWER_G_NUM LOWER_G_DEN
  else 1

theorem cast_gQ (h l : Nat) : (gQ h l : ℝ) = g h l := by
  unfold gQ g
  by_cases hl : l < 3 ∧ padEnabled l = true
  · simp only [if_pos hl]
    by_cases hd : h = 2 ∧ l = 0
    · simp only [if_pos hd]
    · simpa only [if_neg hd] using
        (cast_fracQ LOWER_G_NUM LOWER_G_DEN).trans padFactor_lower_eq.symm
  · simp only [if_neg hl, Rat.cast_one]

theorem danger_pad_prices :
    g 2 0 = (dirtyQ : ℝ) ∧ g 2 1 = padFactor (padHit 4 256) Z 4 := by
  have h0 : padEnabled 0 = true := by decide
  have h1 : padEnabled 1 = true := by decide
  constructor <;> simp [g, h0, h1]

noncomputable def hbRec (h l : Nat) (next x : ℝ) : ℝ :=
  (counterQ h l : ℝ) * (zTrQ l : ℝ) * g h l * next + (missQ h l : ℝ)*x

theorem hbRec_fresh {h l : Nat} (hl : h ≤ l) (next x : ℝ) :
    hbRec h l next x = (srQ l : ℝ) * (zTrQ l : ℝ) * g h l * next +
      (sibQ l : ℝ) * (zRrQ l : ℝ) * (1/2 : ℝ)^(htPrBits l) * x := by
  simp [hbRec, counterQ, missQ, hl]

theorem hbRec_dirty {h l : Nat} (hl : ¬ h ≤ l) (next x : ℝ) :
    hbRec h l next x = (zRrQ l : ℝ) * (zTrQ l : ℝ) * g h l * next +
      (sibQ l : ℝ) * (zRrQ l : ℝ) * x := by
  simp [hbRec, counterQ, missQ, hl]

noncomputable def hb4 (h : Nat) (x : ℝ) : ℝ :=
  hbRec h 0 (hbRec h 1 (hbRec h 2 (hbRec h 3 1 x) x) x) x

/-- Applying one layer to a+bX gives gain*a + (gain*b+miss)X. -/
def affStep (h l : Nat) (ab : ℚ × ℚ) : ℚ × ℚ :=
  let gain := counterQ h l * zTrQ l * gQ h l
  (gain * ab.1, gain * ab.2 + missQ h l)

def affineQ (h : Nat) : ℚ × ℚ :=
  affStep h 0 (affStep h 1 (affStep h 2 (affStep h 3 (1,0))))

noncomputable def atX (ab : ℚ × ℚ) (x : ℝ) : ℝ := (ab.1 : ℝ) + (ab.2 : ℝ)*x

private theorem atX_step (h l : Nat) (ab : ℚ × ℚ) (x : ℝ) :
    atX (affStep h l ab) x = hbRec h l (atX ab x) x := by
  simp only [affStep, atX, hbRec, Rat.cast_add, Rat.cast_mul, cast_gQ]
  ring

theorem hb4_eq (h : Nat) (x : ℝ) : hb4 h x = atX (affineQ h) x := by
  unfold hb4 affineQ
  simp only [atX_step]
  simp [atX]

theorem affine_fresh_exact :
    (affineQ 0).1 = fracQ A0_EXACT_NUM A0_EXACT_DEN ∧
    (affineQ 0).2 = fracQ B0_EXACT_NUM B0_EXACT_DEN :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem affine_danger_exact :
    (affineQ 2).1 = fracQ A2_EXACT_NUM A2_EXACT_DEN ∧
    (affineQ 2).2 = fracQ B2_EXACT_NUM B2_EXACT_DEN :=
  ⟨by decide +kernel, by decide +kernel⟩

noncomputable def a0R : ℝ := (A0_NUM : ℝ)/A0_DEN
noncomputable def b0R : ℝ := (B0_NUM : ℝ)/B0_DEN
noncomputable def a2R : ℝ := A2_NUM
noncomputable def b2R : ℝ := B2_NUM

private theorem frac_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a*d ≤ c*b) :
    (a : ℝ)/b ≤ (c : ℝ)/d := by
  apply (div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)).2
  exact_mod_cast h

theorem hb4_0_le {X : ℝ} (hX : 0 ≤ X) : hb4 0 X ≤ a0R + b0R*X := by
  rw [hb4_eq, atX, affine_fresh_exact.1, affine_fresh_exact.2, cast_fracQ, cast_fracQ]
  have ha := frac_le (by decide) (by decide) hbR0_a0_le
  have hb := frac_le (by decide) (by decide) hbR0_b0_le
  exact add_le_add (ha.trans (frac_le (by decide) (by decide) hbR0_a0_round_ok))
    (mul_le_mul_of_nonneg_right (hb.trans (frac_le (by decide) (by decide) hbR0_b0_round_ok)) hX)

theorem hb4_2_le {X : ℝ} (hX : 0 ≤ X) : hb4 2 X ≤ a2R + b2R*X := by
  rw [hb4_eq, atX, affine_danger_exact.1, affine_danger_exact.2, cast_fracQ, cast_fracQ]
  have ha := frac_le (by decide) (by decide) hbR2_a2_le
  have hb := frac_le (by decide) (by decide) hbR2_b2_le
  simp only [A2_DEN, B2_DEN, Nat.cast_one, div_one] at ha hb
  exact add_le_add ha (mul_le_mul_of_nonneg_right hb hX)

/-! Retry check in the argument order used by BudgetsSign.levelOK_real. -/
noncomputable def zFr : ℝ := (zFr_SN : ℝ)/zFr_SD * 2^zFr_IP
noncomputable def fmMsgR : ℝ :=
  ((HMSG_DEN_174_CERT - HMSG_PASS_174_CERT : Nat) : ℝ) / HMSG_DEN_174_CERT
noncomputable def pAccR : ℝ := (HMSG_PASS_174_CERT : ℝ)/HMSG_DEN_174_CERT

theorem fmMsgR_eq : fmMsgR = 1 - pAccR := by
  norm_num [fmMsgR, pAccR, HMSG_PASS_174_CERT, HMSG_DEN_174_CERT]

theorem one_le_Ujt (j : Nat) : 1 ≤ Ujt j := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first | decide | exact le_rfl

noncomputable def retryExpr (j : Nat) (u v : ℝ) : ℝ :=
  Z * (fmMsgR*u + pAccR * ((j:ℝ)/416*u +
    zFr*(a0R + b0R*v) + (j:ℝ)/(416*512*992)*(zFr*(a2R + b2R*v))))

noncomputable def retry (j : Nat) (v : ℝ) : ℝ := retryExpr j (Ujt j : ℝ) v

/-- Clear the denominators once, with symbolic j, current u and successor v. -/
private theorem retry_clear (j u v : Nat) :
    retryExpr j (u : ℝ) (v : ℝ) = (retryNum j u v : ℝ)/(retryDen : ℝ) := by
  unfold retryExpr retryNum retryDen Z zFr fmMsgR pAccR a0R b0R a2R b2R
  norm_num [A0_SCALED, B0_SCALED, AFFINE_DEN, A0_NUM, B0_NUM, A0_DEN, B0_DEN,
    A2_NUM, B2_NUM, HMSG_DEN_174_CERT, HMSG_PASS_174_CERT, ZR_NUM, ZR_DEN,
    zFr_SN, zFr_SD, zFr_IP, Nat.cast_add, Nat.cast_mul] <;> ring

theorem retry_le_Ujt {j : Nat} (hj : j < 20) : retry j (Ujt (j+1) : ℝ) ≤ (Ujt j : ℝ) := by
  have hc := List.all_eq_true.mp levelCheckNat_all j (List.mem_range.mpr hj)
  have hn : retryNum j (Ujt j) (Ujt (j+1)) ≤ retryDen * Ujt j := of_decide_eq_true hc
  have hd : (0 : ℝ) < (retryDen : ℝ) := by exact_mod_cast (show 0 < retryDen by decide)
  rw [retry, retry_clear, div_le_iff₀ hd, mul_comm (Ujt j : ℝ)]
  exact_mod_cast hn

theorem levelOK_real {j : Nat} (hj : j < 20) :
    Z * (fmMsgR * (Ujt j : ℝ) + pAccR * (
      ((j : ℝ)/416) * (Ujt j : ℝ) +
      zFr * (a0R + b0R * (Ujt (j+1) : ℝ)) +
      ((j : ℝ)/(416*512*992)) * (zFr * (a2R + b2R * (Ujt (j+1) : ℝ))))) ≤ (Ujt j : ℝ) :=
  retry_le_Ujt hj

theorem Ujt_terminal : Ujt 20 = 1 := rfl

/-! Products outside the retry loop. There is one salt block and one top search. -/
noncomputable def zL3r : ℝ := ((zL3Pre_SN : ℝ)/zL3Pre_SD * 2^zL3Pre_IP) * Z

theorem sign_prefix_price_le : signBase^(392638+1) ≤ ENNReal.ofReal zL3r := by
  rw [pow_succ, zL3r, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (sign_grid_le zL3Pre_N zL3Pre_IP zL3Pre_FA zL3Pre_SN zL3Pre_SD
    (by decide) zL3Pre_pow_ok.1 zL3Pre_pow_ok.2) signBase_le

theorem bgs_price_le : signBase^573214 ≤ ENNReal.ofReal zFr :=
  sign_grid_le zFr_N zFr_IP zFr_FA zFr_SN zFr_SD (by decide) zFr_pow_ok.1 zFr_pow_ok.2

theorem sign_prefix_eq : zL3r = (SIGN_PREFIX_NUM : ℝ)/SIGN_PREFIX_DEN := by
  norm_num [zL3r, Z, ZR_NUM, ZR_DEN, zL3Pre_SN, zL3Pre_SD, zL3Pre_IP,
    SIGN_PREFIX_NUM, SIGN_PREFIX_DEN]

theorem sign_product_eq :
    zL3r * padFactor (padHit 2 161) Z 2 * (Ujt 0 : ℝ) = (SIGN_TOTAL_NUM : ℝ)/SIGN_TOTAL_DEN := by
  rw [sign_prefix_eq, padFactor_top_eq]
  norm_num [Ujt, SIGN_PREFIX_NUM, SIGN_PREFIX_DEN, TOP_G_NUM, TOP_G_DEN, SIGN_TOTAL_NUM, SIGN_TOTAL_DEN]

theorem sign_product_le :
    zL3r * padFactor (padHit 2 161) Z 2 * (Ujt 0 : ℝ) ≤ 65189516609/1000000 := by
  rw [sign_product_eq]
  simpa only [SIGN_MILLIONTHS, Nat.cast_ofNat,
    show (10^6 : Nat) = 1000000 by decide] using
    frac_le (by decide) (by decide) sign_millionths_ok.1

theorem sign_product_lt :
    zL3r * padFactor (padHit 2 161) Z 2 * (Ujt 0 : ℝ) < 65536 :=
  sign_product_le.trans_lt (by norm_num)

theorem key_product_eq :
    ((KEY_FIXED_NUM : ℝ)/KEY_FIXED_DEN) * padFactor (padHit 2 161) Zk 2 =
      (KEY_TOTAL_NUM : ℝ)/KEY_TOTAL_DEN := by
  rw [padFactor_key_eq]
  norm_num [KEY_FIXED_NUM, KEY_FIXED_DEN, KEY_G_NUM, KEY_G_DEN, KEY_TOTAL_NUM, KEY_TOTAL_DEN]

theorem key_product_le :
    ((KEY_FIXED_NUM : ℝ)/KEY_FIXED_DEN) * padFactor (padHit 2 161) Zk 2 ≤ 61439350445/1000000 := by
  rw [key_product_eq]
  simpa only [KEY_MILLIONTHS, Nat.cast_ofNat,
    show (10^6 : Nat) = 1000000 by decide] using
    frac_le (by decide) (by decide) key_millionths_ok.1

theorem key_product_lt :
    ((KEY_FIXED_NUM : ℝ)/KEY_FIXED_DEN) * padFactor (padHit 2 161) Zk 2 < 65536 :=
  key_product_le.trans_lt (by norm_num)

/-- ENNReal wrappers with the left association of the live V_bind_le proof. -/
theorem sign_prefix_factor_U0_le :
    signBase^(392638+1) * ENNReal.ofReal (padFactor (padHit 2 161) Z 2) *
      ENNReal.ofReal (Ujt 0 : ℝ) ≤ (2 : ENNReal)^16 := by
  have h0 : 0 ≤ zL3r := by unfold zL3r Z; positivity
  have hg : 0 ≤ padFactor (padHit 2 161) Z 2 := zero_le_one.trans padFactor_top_bounds.1
  refine (mul_le_mul' (mul_le_mul' sign_prefix_price_le le_rfl) le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (mul_nonneg h0 hg)]
  calc _ ≤ ENNReal.ofReal (65536 : ℝ) := ENNReal.ofReal_le_ofReal sign_product_lt.le
       _ = _ := by norm_num

theorem key_fixed_factor_le :
    zKeygen^392639 * ENNReal.ofReal (padFactor (padHit 2 161) Zk 2) ≤ (2 : ENNReal)^16 := by
  refine (mul_le_mul' key_fixed_price le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (KEY_FIXED_NUM : ℝ)/KEY_FIXED_DEN)]
  calc _ ≤ ENNReal.ofReal (65536 : ℝ) := ENNReal.ofReal_le_ofReal key_product_lt.le
       _ = _ := by norm_num

/-- The compact header uses the high digit of the shortened quotient. Compute it
from the semantic radix while Params still contains the wide header. -/
theorem compact_top_radix :
    (MERKLE_RADIX-1) / (HMSG_T_MSG * padMod 3 * 2^96) + 1 = 111 := by decide

theorem small_product_params :
    htMaxCtr 0 * htMaxCtr 1 * htMaxCtr 2 * htMaxCtr 3 *
      ((MERKLE_RADIX-1) / (HMSG_T_MSG * padMod 3 * 2^96) + 1) *
      htAuth0HiRadix 0 * htAuth0HiRadix 1 * htAuth0HiRadix 2 * htAuth0HiRadix 3 *
      64 * HI_1^5 * HI_A^166 = SMALL_PROD_CERT := by decide +kernel

end PadRow
end Budgets
end ShrincsGolfCandidate.M167_2832
