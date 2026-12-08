-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.BudgetsQueries

/-!
# `M167_2832` SIGN Compression Moment Budget (`BudgetsSign.lean`)

Proves `V_signIdeal_le : ∀ sk msg, V zSign (signIdeal sk msg) ∅ ≤ 2 ^ 16`, i.e.,
`E_RO[2^(16 · N_sign / BUDGET_SIGN)] ≤ 2^16` for `signIdeal` (`MemoPR` on `badL3`, `badL2`
with `REJ_CAP = 19`).

<<<<<<< ours
The top search (two joins per nonzero trial) is paid once, before the salt.
The backward potential ends at U₂₀ = 1; the checked pilot product is below 61,640.
||||||| base
Because `REJ_CAP = 19` terminates the loop after at most 20 rejections (`Ujt 20 = 1`),
the contracting integer potential `Ujt : Nat → Nat` (`Ujt 0 = 19,418`, ..., `Ujt 19 = 20,668`,
`Ujt 20 = 1`) closes all 20 levels by a single `decide +kernel` check with ZERO growing regime,
giving `zSign^(392638 + 1) · Ujt 0 ≤ 62,208 < 65,536 = 2^16`.
=======
Because `REJ_CAP = 19` terminates the loop after at most 20 rejections (`Ujt 20 = 1`),
the contracting integer potential `Ujt : Nat → Nat` (`Ujt 0 = 20,130`, ..., `Ujt 19 = 21,729`,
`Ujt 20 = 1`) closes all 20 levels by a single `decide +kernel` check with ZERO growing regime,
giving `zSign^(392638 + 1) · Ujt 0 ≤ 64,402 < 65,536 = 2^16`.
>>>>>>> theirs
-/

namespace ShrincsGolfCandidate.M167_2832.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.BudgetWitnesses
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
-- the 1/1024-bit `zSign_pow_le` witnesses carry exponents up to 1024 (Nat literal folding during unification)
set_option exponentiation.threshold 2048
set_option linter.constructorNameAsVariable false

/-! ### 1. Numeric Rational Upper Bounds from `BudgetWitnesses` -/

<<<<<<< ours
noncomputable def zL3r : ℝ := priceR (signPriceN 392639)
noncomputable def zFr : ℝ := priceR (signPriceN BGS_SIGN_BLOCKS)
noncomputable def zSibR (l : Nat) : ℝ := priceR (signPriceN (htSibCost l))
noncomputable def zTr (l : Nat) : ℝ := priceR (signPriceN (htSibCost l + htTreeCost l))
noncomputable def zRr (l : Nat) : ℝ := priceR (signPriceN (htMaxCtr l))
noncomputable def Sr (l : Nat) : ℝ := priceR (if l = 2 then pilotSf2 else pilotSf0)
||||||| base
noncomputable def zL3r : ℝ := ((zL3Pre_SN : ℝ) / zL3Pre_SD * 2 ^ zL3Pre_IP) * zrR
noncomputable def zFr : ℝ := (zFr_SN : ℝ) / zFr_SD * 2 ^ zFr_IP

noncomputable def zSibR (l : Nat) : ℝ := if l < 3 then (1006 : ℝ) / 1000 else 1

noncomputable def zTr : Nat → ℝ
  | 0 => (zTr0_SN : ℝ) / zTr0_SD * 2 ^ zTr0_IP
  | 1 => (zTr1_SN : ℝ) / zTr1_SD * 2 ^ zTr1_IP
  | 2 => (zTr2_SN : ℝ) / zTr2_SD * 2 ^ zTr2_IP
  | _ => (zTr3_SN : ℝ) / zTr3_SD * 2 ^ zTr3_IP

noncomputable def zRr : Nat → ℝ
  | 0 => (zRr0_SN : ℝ) / zRr0_SD * 2 ^ zRr0_IP
  | 1 => (zRr1_SN : ℝ) / zRr1_SD * 2 ^ zRr1_IP
  | 2 => (zRr2_SN : ℝ) / zRr2_SD * 2 ^ zRr2_IP
  | _ => (zRr3_SN : ℝ) / zRr3_SD * 2 ^ zRr3_IP

noncomputable def Sr : Nat → ℝ
  | 2 => (SR2_NUM : ℝ) / SR2_DEN
  | _ => (SR0_NUM : ℝ) / SR0_DEN

=======
noncomputable def zL3r : ℝ := ((zL3Pre_SN : ℝ) / zL3Pre_SD * 2 ^ zL3Pre_IP) * zrR
noncomputable def zFr : ℝ := (zFr_SN : ℝ) / zFr_SD * 2 ^ zFr_IP

noncomputable def zSibR (l : Nat) : ℝ := if l < 3 then (5017 : ℝ) / 5000 else 1

noncomputable def zTr : Nat → ℝ
  | 0 => (zTr0_SN : ℝ) / zTr0_SD * 2 ^ zTr0_IP
  | 1 => (zTr1_SN : ℝ) / zTr1_SD * 2 ^ zTr1_IP
  | 2 => (zTr2_SN : ℝ) / zTr2_SD * 2 ^ zTr2_IP
  | _ => (zTr3_SN : ℝ) / zTr3_SD * 2 ^ zTr3_IP

noncomputable def zRr : Nat → ℝ
  | 0 => (zRr0_SN : ℝ) / zRr0_SD * 2 ^ zRr0_IP
  | 1 => (zRr1_SN : ℝ) / zRr1_SD * 2 ^ zRr1_IP
  | 2 => (zRr2_SN : ℝ) / zRr2_SD * 2 ^ zRr2_IP
  | _ => (zRr3_SN : ℝ) / zRr3_SD * 2 ^ zRr3_IP

noncomputable def Sr : Nat → ℝ
  | 2 => (SR2_NUM : ℝ) / SR2_DEN
  | _ => (SR0_NUM : ℝ) / SR0_DEN

>>>>>>> theirs
noncomputable def htSf (l : Nat) : ENNReal := ENNReal.ofReal (Sr l)

theorem zL3r_nonneg : 0 ≤ zL3r := by unfold zL3r priceR; positivity
theorem zFr_nonneg : 0 ≤ zFr := by unfold zFr priceR; positivity
theorem zSibR_nonneg (l : Nat) : 0 ≤ zSibR l := by unfold zSibR priceR; positivity
theorem zTr_nonneg (l : Nat) : 0 ≤ zTr l := by unfold zTr priceR; positivity
theorem zRr_nonneg (l : Nat) : 0 ≤ zRr l := by unfold zRr priceR; positivity
theorem Sr_nonneg (l : Nat) : 0 ≤ Sr l := by unfold Sr priceR; positivity

theorem zL3_le : zSign ^ (392638 + 1) ≤ ENNReal.ofReal zL3r :=
  sign_price (n := 392639) (by decide) (by decide)
theorem zF_le : zSign ^ BGS_SIGN_BLOCKS ≤ ENNReal.ofReal zFr :=
  sign_price (n := BGS_SIGN_BLOCKS) (by decide) (by decide)

theorem zSib_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htSibCost l ≤ ENNReal.ofReal (zSibR l) := by
<<<<<<< ours
  unfold D_LAYERS at hl; interval_cases l <;> exact sign_price (by decide) (by decide)
||||||| base
  have h1130 : 16 * 1130 * 256 ≤ (256 * 0 + 2) * BUDGET_SIGN ∧ 2 ^ 2 * 1000 ^ 256 ≤ 1006 ^ 256 := by
    decide +kernel
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have hle : zSign ^ htSibCost 0 ≤ zSign ^ 1130 := pow_le_pow_right₀ one_le_zSign (by decide)
    exact hle.trans (by simpa [zSibR] using zSign_pow_le 1130 0 2 1006 1000 (by decide) h1130.1 h1130.2)
  · have hle : zSign ^ htSibCost 1 ≤ zSign ^ 1130 := pow_le_pow_right₀ one_le_zSign (by decide)
    exact hle.trans (by simpa [zSibR] using zSign_pow_le 1130 0 2 1006 1000 (by decide) h1130.1 h1130.2)
  · simpa [htSibCost, zSibR] using zSign_pow_le 1130 0 2 1006 1000 (by decide) h1130.1 h1130.2
  · simp [htSibCost, zSibR]
=======
  have h1109 : 16 * 1109 * 1024 ≤ (1024 * 0 + 5) * BUDGET_SIGN ∧ 2 ^ 5 * 5000 ^ 1024 ≤ 5017 ^ 1024 := by
    decide +kernel
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have hle : zSign ^ htSibCost 0 ≤ zSign ^ 1109 := pow_le_pow_right₀ one_le_zSign (by decide)
    exact hle.trans (by simpa [zSibR] using zSign_pow_le 1109 0 5 5017 5000 (by decide) h1109.1 h1109.2)
  · have hle : zSign ^ htSibCost 1 ≤ zSign ^ 1109 := pow_le_pow_right₀ one_le_zSign (by decide)
    exact hle.trans (by simpa [zSibR] using zSign_pow_le 1109 0 5 5017 5000 (by decide) h1109.1 h1109.2)
  · have hle : zSign ^ htSibCost 2 ≤ zSign ^ 1109 := pow_le_pow_right₀ one_le_zSign (by decide)
    exact hle.trans (by simpa [zSibR] using zSign_pow_le 1109 0 5 5017 5000 (by decide) h1109.1 h1109.2)
  · simp [htSibCost, zSibR]
>>>>>>> theirs

theorem zSibTree_le {l : Nat} (hl : l < D_LAYERS) :
    zSign ^ (htSibCost l + htTreeCost l) ≤ ENNReal.ofReal (zTr l) := by
  unfold D_LAYERS at hl; interval_cases l <;> exact sign_price (by decide) (by decide)

theorem zR_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htMaxCtr l ≤ ENNReal.ofReal (zRr l) := by
  unfold D_LAYERS at hl; interval_cases l <;> exact sign_price (by decide) (by decide)

noncomputable def fmR (l : Nat) : ℝ := ((2 ^ 144 - N_ACC l : Nat) : ℝ) / 2 ^ 144

theorem fmR_nonneg (l : Nat) : 0 ≤ fmR l := by unfold fmR; positivity

theorem failMass_decodeHWotsTarget_eq (l : Nat) :
    failMass (decodeHWotsTarget l 0) = ENNReal.ofReal (fmR l) := by
  rw [failMass_decodeHWotsTarget_zero, fmR, ENNReal.ofReal_div_of_pos (by positivity)]
  simp

theorem htSf_step {l : Nat} (hl : l < D_LAYERS) :
    zSign * ((1 - failMass (decodeHWotsTarget l 0)) + failMass (decodeHWotsTarget l 0) * htSf l) ≤ htSf l := by
  have hle := N_ACC_le l
  have h1 : 1 - failMass (decodeHWotsTarget l 0) = ENNReal.ofReal ((N_ACC l : ℝ) / 2 ^ 144) := by
    rw [failMass_decodeHWotsTarget_eq]
    symm
    refine ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ?_
    rw [← ENNReal.ofReal_add (by positivity) (fmR_nonneg l)]
    have hsum : (N_ACC l : ℝ) / 2 ^ 144 + fmR l = 1 := by
      unfold fmR
      rw [Nat.cast_sub hle]
      push_cast
      ring
    rw [hsum, ENNReal.ofReal_one]
  rw [h1, failMass_decodeHWotsTarget_eq, htSf]
  refine (mul_le_mul' zSign_base_le le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul (fmR_nonneg l), ← ENNReal.ofReal_add (by positivity) (mul_nonneg (fmR_nonneg l) (Sr_nonneg l)),
    ← ENNReal.ofReal_mul (by unfold baseR; positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold D_LAYERS at hl
  interval_cases l <;> norm_num [baseR, signBaseN, baseDen, fmR, Sr, priceR, pilotSf2, pilotSf0,
    priceDen, N_ACC, K_HIT_144, N_HTX, N_HTX_0, N_HTX_2]

theorem Fl_le {l : Nat} (hl : l < D_LAYERS) :
    zSign ^ htSibCost l * (zSign * failMass (decodeHWotsTarget l 0)) ^ htMaxCtr l ≤
      ENNReal.ofReal (zSibR l * zRr l * (1 / 2) ^ htPrBits l) := by
  rw [mul_pow, ENNReal.ofReal_mul (mul_nonneg (zSibR_nonneg l) (zRr_nonneg l)),
    ENNReal.ofReal_mul (zSibR_nonneg l), failMass_decodeHWotsTarget_eq,
    ← ENNReal.ofReal_pow (fmR_nonneg l), ← mul_assoc]
  exact mul_le_mul' (mul_le_mul' (zSib_le hl) (zR_le hl)) (ENNReal.ofReal_le_ofReal (ht_range_fail l hl))

/-! ### 2. Affine Attempt Bounds (`HB0`, `HB2`) & 21-Entry Contracting Potential `Ujt` -/

<<<<<<< ours
noncomputable def a0R : ℝ := priceR pilotA0
noncomputable def b0R : ℝ := priceR pilotB0
noncomputable def a2R : ℝ := priceR pilotA2
noncomputable def b2R : ℝ := priceR pilotB2
||||||| base
noncomputable def a0R : ℝ := (2667708183 : ℝ) / 1000000
noncomputable def b0R : ℝ := (128383 : ℝ) / 4000000000
noncomputable def a2R : ℝ := 268609
noncomputable def b2R : ℝ := 2278
=======
noncomputable def a0R : ℝ := (2282912911 : ℝ) / 1000000
noncomputable def b0R : ℝ := (78236 : ℝ) / 4000000000
noncomputable def a2R : ℝ := 93832
noncomputable def b2R : ℝ := 866
>>>>>>> theirs

noncomputable def fmMsgR : ℝ := ((HMSG_DEN_174 - HMSG_PASS_174 : Nat) : ℝ) / (HMSG_DEN_174 : ℝ)
noncomputable def pAccR : ℝ := (HMSG_PASS_174 : ℝ) / (HMSG_DEN_174 : ℝ)

theorem a0R_nonneg : 0 ≤ a0R := by unfold a0R priceR; positivity
theorem b0R_nonneg : 0 ≤ b0R := by unfold b0R priceR; positivity
theorem a2R_nonneg : 0 ≤ a2R := by unfold a2R priceR; positivity
theorem b2R_nonneg : 0 ≤ b2R := by unfold b2R priceR; positivity
theorem fmMsgR_nonneg : 0 ≤ fmMsgR := by unfold fmMsgR; positivity
theorem pAccR_nonneg : 0 ≤ pAccR := by unfold pAccR; positivity

/-- Exact 4-layer affine recurrence `hbRec L0 l (next, X)` with failure continuation `X`. -/
noncomputable def hbRec (L0 l : Nat) (next X : ℝ) : ℝ :=
  if L0 ≤ l then Sr l * zTr l * next + zSibR l * zRr l * (1 / 2) ^ htPrBits l * X
  else zRr l * (zTr l * next + zSibR l * X)

noncomputable def hb4 (L0 : Nat) (X : ℝ) : ℝ :=
  hbRec L0 0 (hbRec L0 1 (hbRec L0 2 (hbRec L0 3 1 X) X) X) X

theorem hb4_0_le {X : ℝ} (hX : 0 ≤ X) : hb4 0 X ≤ a0R + b0R * X := by
  norm_num [hb4, hbRec, Sr, zTr, zSibR, zRr, a0R, b0R, htTreeCost, htSibCost,
    htMaxCtr, htPrBits, priceR, signPriceN, priceDen, pilotA0, pilotB0, pilotSf0, pilotSf2] <;> linarith

theorem hb4_2_le {X : ℝ} (hX : 0 ≤ X) : hb4 2 X ≤ a2R + b2R * X := by
<<<<<<< ours
  norm_num [hb4, hbRec, Sr, zTr, zSibR, zRr, a2R, b2R, htTreeCost, htSibCost,
    htMaxCtr, htPrBits, priceR, signPriceN, priceDen, pilotA2, pilotB2, pilotSf0, pilotSf2] <;> linarith
||||||| base
  have hlin : hb4 2 X =
      (zRr 0 * zTr 0 * (zRr 1 * zTr 1 * (Sr 2 * zTr 2 * (Sr 3 * zTr 3)))) +
      (zRr 0 * (zTr 0 * (zRr 1 * (zTr 1 * (Sr 2 * zTr 2 * (zSibR 3 * zRr 3 * (1 / 2) ^ htPrBits 3) +
        zSibR 2 * zRr 2 * (1 / 2) ^ htPrBits 2) + zSibR 1)) + zSibR 0)) * X := by
    unfold hb4 hbRec
    simp only [show ¬ ((2 : Nat) ≤ 0) by decide, show ¬ ((2 : Nat) ≤ 1) by decide,
      show (2 : Nat) ≤ 2 by decide, show (2 : Nat) ≤ 3 by decide, ↓reduceIte]
    ring
  rw [hlin]
  have ha : zRr 0 * zTr 0 * (zRr 1 * zTr 1 * (Sr 2 * zTr 2 * (Sr 3 * zTr 3))) ≤ a2R := by
    unfold a2R Sr zTr zRr SR0_NUM SR0_DEN SR2_NUM SR2_DEN
      zTr0_SN zTr0_SD zTr0_IP zTr1_SN zTr1_SD zTr1_IP zTr2_SN zTr2_SD zTr2_IP zTr3_SN zTr3_SD zTr3_IP
      zRr0_SN zRr0_SD zRr0_IP zRr1_SN zRr1_SD zRr1_IP
    norm_num
  have hb3 : zSibR 3 * zRr 3 * (1 / 2) ^ htPrBits 3 ≤ (1 : ℝ) / 10 ^ 20 := by
    unfold zSibR zRr htPrBits zRr3_SN zRr3_SD zRr3_IP; norm_num
  have hb : zRr 0 * (zTr 0 * (zRr 1 * (zTr 1 * (Sr 2 * zTr 2 * (zSibR 3 * zRr 3 * (1 / 2) ^ htPrBits 3) +
      zSibR 2 * zRr 2 * (1 / 2) ^ htPrBits 2) + zSibR 1)) + zSibR 0) ≤ b2R := by
    have hstep : zRr 0 * (zTr 0 * (zRr 1 * (zTr 1 * (Sr 2 * zTr 2 * (zSibR 3 * zRr 3 * (1 / 2) ^ htPrBits 3) +
        zSibR 2 * zRr 2 * (1 / 2) ^ htPrBits 2) + zSibR 1)) + zSibR 0) ≤
        zRr 0 * (zTr 0 * (zRr 1 * (zTr 1 * (Sr 2 * zTr 2 * ((1 : ℝ) / 10 ^ 20) +
        zSibR 2 * zRr 2 * (1 / 2) ^ htPrBits 2) + zSibR 1)) + zSibR 0) := by
      have := zRr_nonneg 0; have := zTr_nonneg 0; have := zRr_nonneg 1; have := zTr_nonneg 1
      have := Sr_nonneg 2; have := zTr_nonneg 2
      gcongr
    refine hstep.trans ?_
    unfold b2R Sr zTr zSibR zRr htPrBits SR2_NUM SR2_DEN
      zTr0_SN zTr0_SD zTr0_IP zTr1_SN zTr1_SD zTr1_IP zTr2_SN zTr2_SD zTr2_IP
      zRr0_SN zRr0_SD zRr0_IP zRr1_SN zRr1_SD zRr1_IP zRr2_SN zRr2_SD zRr2_IP
    norm_num
  exact add_le_add ha (mul_le_mul_of_nonneg_right hb hX)

/-- Contracting integer potential `Ujt j` (`j = 0..20`), capped at `REJ_CAP = 19` (`Ujt 20 = 1`). -/
def Ujt : Nat → Nat
  | 0 => 19418
  | 1 => 19482
  | 2 => 19546
  | 3 => 19611
  | 4 => 19676
  | 5 => 19741
  | 6 => 19807
  | 7 => 19874
  | 8 => 19940
  | 9 => 20008
  | 10 => 20075
  | 11 => 20144
  | 12 => 20212
  | 13 => 20281
  | 14 => 20351
  | 15 => 20421
  | 16 => 20492
  | 17 => 20563
  | 18 => 20634
  | 19 => 20668
  | _ => 1
=======
  have hlin : hb4 2 X =
      (zRr 0 * zTr 0 * (zRr 1 * zTr 1 * (Sr 2 * zTr 2 * (Sr 3 * zTr 3)))) +
      (zRr 0 * (zTr 0 * (zRr 1 * (zTr 1 * (Sr 2 * zTr 2 * (zSibR 3 * zRr 3 * (1 / 2) ^ htPrBits 3) +
        zSibR 2 * zRr 2 * (1 / 2) ^ htPrBits 2) + zSibR 1)) + zSibR 0)) * X := by
    unfold hb4 hbRec
    simp only [show ¬ ((2 : Nat) ≤ 0) by decide, show ¬ ((2 : Nat) ≤ 1) by decide,
      show (2 : Nat) ≤ 2 by decide, show (2 : Nat) ≤ 3 by decide, ↓reduceIte]
    ring
  rw [hlin]
  have ha : zRr 0 * zTr 0 * (zRr 1 * zTr 1 * (Sr 2 * zTr 2 * (Sr 3 * zTr 3))) ≤ a2R := by
    unfold a2R Sr zTr zRr SR0_NUM SR0_DEN SR2_NUM SR2_DEN
      zTr0_SN zTr0_SD zTr0_IP zTr1_SN zTr1_SD zTr1_IP zTr2_SN zTr2_SD zTr2_IP zTr3_SN zTr3_SD zTr3_IP
      zRr0_SN zRr0_SD zRr0_IP zRr1_SN zRr1_SD zRr1_IP
    norm_num
  have hb3 : zSibR 3 * zRr 3 * (1 / 2) ^ htPrBits 3 ≤ (1 : ℝ) / 10 ^ 20 := by
    unfold zSibR zRr htPrBits zRr3_SN zRr3_SD zRr3_IP; norm_num
  have hb : zRr 0 * (zTr 0 * (zRr 1 * (zTr 1 * (Sr 2 * zTr 2 * (zSibR 3 * zRr 3 * (1 / 2) ^ htPrBits 3) +
      zSibR 2 * zRr 2 * (1 / 2) ^ htPrBits 2) + zSibR 1)) + zSibR 0) ≤ b2R := by
    have hstep : zRr 0 * (zTr 0 * (zRr 1 * (zTr 1 * (Sr 2 * zTr 2 * (zSibR 3 * zRr 3 * (1 / 2) ^ htPrBits 3) +
        zSibR 2 * zRr 2 * (1 / 2) ^ htPrBits 2) + zSibR 1)) + zSibR 0) ≤
        zRr 0 * (zTr 0 * (zRr 1 * (zTr 1 * (Sr 2 * zTr 2 * ((1 : ℝ) / 10 ^ 20) +
        zSibR 2 * zRr 2 * (1 / 2) ^ htPrBits 2) + zSibR 1)) + zSibR 0) := by
      have := zRr_nonneg 0; have := zTr_nonneg 0; have := zRr_nonneg 1; have := zTr_nonneg 1
      have := Sr_nonneg 2; have := zTr_nonneg 2
      gcongr
    refine hstep.trans ?_
    unfold b2R Sr zTr zSibR zRr htPrBits SR2_NUM SR2_DEN
      zTr0_SN zTr0_SD zTr0_IP zTr1_SN zTr1_SD zTr1_IP zTr2_SN zTr2_SD zTr2_IP
      zRr0_SN zRr0_SD zRr0_IP zRr1_SN zRr1_SD zRr1_IP zRr2_SN zRr2_SD zRr2_IP
    norm_num
  exact add_le_add ha (mul_le_mul_of_nonneg_right hb hX)

/-- Contracting integer potential `Ujt j` (`j = 0..20`), capped at `REJ_CAP = 19` (`Ujt 20 = 1`). -/
def Ujt : Nat → Nat
  | 0 => 20130
  | 1 => 20209
  | 2 => 20289
  | 3 => 20370
  | 4 => 20451
  | 5 => 20532
  | 6 => 20615
  | 7 => 20698
  | 8 => 20782
  | 9 => 20866
  | 10 => 20951
  | 11 => 21037
  | 12 => 21123
  | 13 => 21210
  | 14 => 21298
  | 15 => 21387
  | 16 => 21476
  | 17 => 21567
  | 18 => 21657
  | 19 => 21729
  | _ => 1
>>>>>>> theirs

noncomputable def Ujt (j : Nat) : ℝ := (potN j : ℝ) / potDen
theorem Ujt_nonneg (j : Nat) : 0 ≤ Ujt j := by unfold Ujt; positivity
theorem one_le_Ujt (j : Nat) : 1 ≤ Ujt j := by
<<<<<<< ours
  have h : potDen ≤ potN j := by
    first
    | (unfold potN; split <;> decide)
    | (rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
       all_goals first | decide | exact le_refl potDen)
  apply (le_div_iff₀ (by norm_num [potDen] : (0 : ℝ) < potDen)).2
  simpa using (show (potDen : ℝ) ≤ potN j by exact_mod_cast h)

private def levelL (j : Nat) : Nat :=
  let m := 416*512*992
  let u := potN j
  let v := potN (j+1)
  let fr := signPriceN BGS_SIGN_BLOCKS
  signBaseN * (((HMSG_DEN_174-HMSG_PASS_174)*m + HMSG_PASS_174*j*(512*992))*u*priceDen^2 +
    HMSG_PASS_174*fr*(m*(pilotA0*potDen+pilotB0*v) + j*(pilotA2*potDen+pilotB2*v)))

private def levelR (j : Nat) : Nat :=
  baseDen * HMSG_DEN_174 * (416*512*992) * priceDen^2 * potN j

def levelCheckNat (j : Nat) : Bool := decide (levelL j ≤ levelR j)
||||||| base
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp [Ujt]

/-- Exact cross-multiplied `Nat` check for all `j < 20`:
    `zrR · (fmMsgR · U_j + pAccR · (j/416 · U_j + zFr · (a0R + b0R · U_{j+1}) + j/(416·512·992) · zFr · (a2R + b2R · U_{j+1}))) ≤ U_j`. -/
def levelCheckNat (j : Nat) : Bool :=
  let uj := Ujt j
  let ujn := Ujt (j + 1)
  -- Common denominator: D = ZR_DEN * HMSG_DEN_174 * (416 * 512 * 992) * zFr_SD * 4000000000
  -- Scale zFr = (zFr_SN * 4) / zFr_SD, a0R = (2667708183 * 4000) / 4000000000, b0R = 128383 / 4000000000
  let M_L1 := 416 * 512 * 992
  let ZFN := zFr_SN * 4
  let ZFD := zFr_SD
  let B0D := 4000000000
  let hb0N := 2667708183 * 4000 + 128383 * ujn
  let hb2N := (268609 + 2278 * ujn) * B0D
  let lhs := ZR_NUM * (
    (HMSG_DEN_174 - HMSG_PASS_174) * uj * M_L1 * ZFD * B0D +
    HMSG_PASS_174 * (
      j * (512 * 992) * uj * ZFD * B0D +
      M_L1 * ZFN * hb0N +
      j * ZFN * hb2N))
  let rhs := ZR_DEN * HMSG_DEN_174 * M_L1 * ZFD * B0D * uj
  decide (lhs ≤ rhs)
=======
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp [Ujt]

/-- Exact cross-multiplied `Nat` check for all `j < 20`:
    `zrR · (fmMsgR · U_j + pAccR · (j/416 · U_j + zFr · (a0R + b0R · U_{j+1}) + j/(416·512·992) · zFr · (a2R + b2R · U_{j+1}))) ≤ U_j`. -/
def levelCheckNat (j : Nat) : Bool :=
  let uj := Ujt j
  let ujn := Ujt (j + 1)
  -- Common denominator: D = ZR_DEN * HMSG_DEN_174 * (416 * 512 * 992) * zFr_SD * 4000000000
  -- Scale zFr = (zFr_SN * 4) / zFr_SD, a0R = (2282912911 * 4000) / 4000000000, b0R = 78236 / 4000000000
  let M_L1 := 416 * 512 * 992
  let ZFN := zFr_SN * 4
  let ZFD := zFr_SD
  let B0D := 4000000000
  let hb0N := 2282912911 * 4000 + 78236 * ujn
  let hb2N := (93832 + 866 * ujn) * B0D
  let lhs := ZR_NUM * (
    (HMSG_DEN_174 - HMSG_PASS_174) * uj * M_L1 * ZFD * B0D +
    HMSG_PASS_174 * (
      j * (512 * 992) * uj * ZFD * B0D +
      M_L1 * ZFN * hb0N +
      j * ZFN * hb2N))
  let rhs := ZR_DEN * HMSG_DEN_174 * M_L1 * ZFD * B0D * uj
  decide (lhs ≤ rhs)
>>>>>>> theirs

theorem levelCheckNat_all : ((List.range 20).all levelCheckNat) = true := by decide +kernel

theorem levelOK_real {j : Nat} (hj : j < 20) :
<<<<<<< ours
    baseR signBaseN * (fmMsgR * Ujt j + pAccR * (
      ((j : ℝ) / 416) * Ujt j + zFr * (a0R + b0R * Ujt (j+1)) +
      ((j : ℝ) / (416*512*992)) * (zFr * (a2R + b2R * Ujt (j+1))))) ≤ Ujt j := by
  have hn : levelL j ≤ levelR j :=
    of_decide_eq_true (List.all_eq_true.mp levelCheckNat_all j (List.mem_range.mpr hj))
  have h : (levelL j : ℝ) ≤ levelR j := by exact_mod_cast hn
  unfold levelL levelR at h
  norm_num [Ujt, baseR, signBaseN, baseDen, fmMsgR, pAccR, zFr, a0R, b0R, a2R, b2R,
    signPriceN, BGS_SIGN_BLOCKS, HMSG_DEN_174, HMSG_PASS_174, priceR, priceDen, potDen,
    pilotA0, pilotB0, pilotA2, pilotB2, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at h ⊢
  nlinarith only [h]
||||||| base
    zrR * (fmMsgR * (Ujt j : ℝ) + pAccR * (
      ((j : ℝ) / 416) * (Ujt j : ℝ) +
      zFr * (a0R + b0R * (Ujt (j + 1) : ℝ)) +
      ((j : ℝ) / (416 * 512 * 992)) * (zFr * (a2R + b2R * (Ujt (j + 1) : ℝ))))) ≤ (Ujt j : ℝ) := by
  have hchk : levelCheckNat j = true :=
    List.all_eq_true.mp levelCheckNat_all j (List.mem_range.mpr hj)
  unfold levelCheckNat at hchk
  have hnat := of_decide_eq_true hchk
  have hR : ((ZR_NUM * (
      (HMSG_DEN_174 - HMSG_PASS_174) * Ujt j * (416 * 512 * 992) * zFr_SD * 4000000000 +
      HMSG_PASS_174 * (
        j * (512 * 992) * Ujt j * zFr_SD * 4000000000 +
        (416 * 512 * 992) * (zFr_SN * 4) * (2667708183 * 4000 + 128383 * Ujt (j + 1)) +
        j * (zFr_SN * 4) * ((268609 + 2278 * Ujt (j + 1)) * 4000000000))) : Nat) : ℝ) ≤
      ((ZR_DEN * HMSG_DEN_174 * (416 * 512 * 992) * zFr_SD * 4000000000 * Ujt j : Nat) : ℝ) := by
    exact_mod_cast hnat
  set D : ℝ := (ZR_DEN : ℝ) * (HMSG_DEN_174 : ℝ) * (416 * 512 * 992 : ℝ) * (zFr_SD : ℝ) * (4000000000 : ℝ)
  have hDpos : 0 < D := by unfold D ZR_DEN HMSG_DEN_174 zFr_SD; positivity
  rw [← mul_le_mul_iff_left₀ hDpos]
  have hident :
      zrR * (fmMsgR * (Ujt j : ℝ) + pAccR * (
        ((j : ℝ) / 416) * (Ujt j : ℝ) +
        zFr * (a0R + b0R * (Ujt (j + 1) : ℝ)) +
        ((j : ℝ) / (416 * 512 * 992)) * (zFr * (a2R + b2R * (Ujt (j + 1) : ℝ))))) * D =
      ((ZR_NUM * (
        (HMSG_DEN_174 - HMSG_PASS_174) * Ujt j * (416 * 512 * 992) * zFr_SD * 4000000000 +
        HMSG_PASS_174 * (
          j * (512 * 992) * Ujt j * zFr_SD * 4000000000 +
          (416 * 512 * 992) * (zFr_SN * 4) * (2667708183 * 4000 + 128383 * Ujt (j + 1)) +
          j * (zFr_SN * 4) * ((268609 + 2278 * Ujt (j + 1)) * 4000000000))) : Nat) : ℝ) := by
    unfold D zrR fmMsgR pAccR zFr a0R b0R a2R b2R zFr_IP
    have h1 : (ZR_DEN : ℝ) ≠ 0 := by unfold ZR_DEN; positivity
    have h2 : (HMSG_DEN_174 : ℝ) ≠ 0 := by unfold HMSG_DEN_174; positivity
    have h3 : (zFr_SD : ℝ) ≠ 0 := by unfold zFr_SD; positivity
    push_cast; field_simp; ring
  have hrhs : (Ujt j : ℝ) * D =
      ((ZR_DEN * HMSG_DEN_174 * (416 * 512 * 992) * zFr_SD * 4000000000 * Ujt j : Nat) : ℝ) := by
    unfold D; push_cast; ring
  rw [hident, hrhs]
  exact hR

theorem zL3_U0_le : zL3r * (Ujt 0 : ℝ) ≤ (2 : ℝ) ^ 16 := by
  unfold zL3r zrR Ujt zL3Pre_SN zL3Pre_SD zL3Pre_IP ZR_NUM ZR_DEN
  norm_num
=======
    zrR * (fmMsgR * (Ujt j : ℝ) + pAccR * (
      ((j : ℝ) / 416) * (Ujt j : ℝ) +
      zFr * (a0R + b0R * (Ujt (j + 1) : ℝ)) +
      ((j : ℝ) / (416 * 512 * 992)) * (zFr * (a2R + b2R * (Ujt (j + 1) : ℝ))))) ≤ (Ujt j : ℝ) := by
  have hchk : levelCheckNat j = true :=
    List.all_eq_true.mp levelCheckNat_all j (List.mem_range.mpr hj)
  unfold levelCheckNat at hchk
  have hnat := of_decide_eq_true hchk
  have hR : ((ZR_NUM * (
      (HMSG_DEN_174 - HMSG_PASS_174) * Ujt j * (416 * 512 * 992) * zFr_SD * 4000000000 +
      HMSG_PASS_174 * (
        j * (512 * 992) * Ujt j * zFr_SD * 4000000000 +
        (416 * 512 * 992) * (zFr_SN * 4) * (2282912911 * 4000 + 78236 * Ujt (j + 1)) +
        j * (zFr_SN * 4) * ((93832 + 866 * Ujt (j + 1)) * 4000000000))) : Nat) : ℝ) ≤
      ((ZR_DEN * HMSG_DEN_174 * (416 * 512 * 992) * zFr_SD * 4000000000 * Ujt j : Nat) : ℝ) := by
    exact_mod_cast hnat
  set D : ℝ := (ZR_DEN : ℝ) * (HMSG_DEN_174 : ℝ) * (416 * 512 * 992 : ℝ) * (zFr_SD : ℝ) * (4000000000 : ℝ)
  have hDpos : 0 < D := by unfold D ZR_DEN HMSG_DEN_174 zFr_SD; positivity
  rw [← mul_le_mul_iff_left₀ hDpos]
  have hident :
      zrR * (fmMsgR * (Ujt j : ℝ) + pAccR * (
        ((j : ℝ) / 416) * (Ujt j : ℝ) +
        zFr * (a0R + b0R * (Ujt (j + 1) : ℝ)) +
        ((j : ℝ) / (416 * 512 * 992)) * (zFr * (a2R + b2R * (Ujt (j + 1) : ℝ))))) * D =
      ((ZR_NUM * (
        (HMSG_DEN_174 - HMSG_PASS_174) * Ujt j * (416 * 512 * 992) * zFr_SD * 4000000000 +
        HMSG_PASS_174 * (
          j * (512 * 992) * Ujt j * zFr_SD * 4000000000 +
          (416 * 512 * 992) * (zFr_SN * 4) * (2282912911 * 4000 + 78236 * Ujt (j + 1)) +
          j * (zFr_SN * 4) * ((93832 + 866 * Ujt (j + 1)) * 4000000000))) : Nat) : ℝ) := by
    unfold D zrR fmMsgR pAccR zFr a0R b0R a2R b2R zFr_IP
    have h1 : (ZR_DEN : ℝ) ≠ 0 := by unfold ZR_DEN; positivity
    have h2 : (HMSG_DEN_174 : ℝ) ≠ 0 := by unfold HMSG_DEN_174; positivity
    have h3 : (zFr_SD : ℝ) ≠ 0 := by unfold zFr_SD; positivity
    push_cast; field_simp; ring
  have hrhs : (Ujt j : ℝ) * D =
      ((ZR_DEN * HMSG_DEN_174 * (416 * 512 * 992) * zFr_SD * 4000000000 * Ujt j : Nat) : ℝ) := by
    unfold D; push_cast; ring
  rw [hident, hrhs]
  exact hR

theorem zL3_U0_le : zL3r * (Ujt 0 : ℝ) ≤ (2 : ℝ) ^ 16 := by
  unfold zL3r zrR Ujt zL3Pre_SN zL3Pre_SD zL3Pre_IP ZR_NUM ZR_DEN
  norm_num
>>>>>>> theirs

/-! ### 3. Single-Layer & 4-Layer Attempt Moment Bounds -/

attribute [local irreducible] searchLoop htSubtreeM htLeafSkipM bgsSignFtsM signHtLayerM

/-- Cache growth during one signing attempt at `pos` up to layer `L`: only `tag < 2` or `covL l' pos` (`l' < L`). -/
def Sub (c0 : RCache) (pos L : Nat) (c : RCache) : Prop :=
  ∀ q, c0 q = none → ¬ (queryTag q < 2 ∨ ∃ l', l' < L ∧ covL l' pos q) → c q = none

theorem Sub_refl (c0 : RCache) (pos L : Nat) : Sub c0 pos L c0 := fun _ h _ => h

theorem Sub_mono {c0 : RCache} {pos L L' : Nat} {c : RCache} (hLL : L ≤ L') (hs : Sub c0 pos L c) :
    Sub c0 pos L' c := by
  intro q h0 hn
  refine hs q h0 fun hh => hn ?_
  rcases hh with h | ⟨l', hl', hc⟩
  · exact Or.inl h
  · exact Or.inr ⟨l', by omega, hc⟩

theorem Sub_run {α : Type} {P : Query → Prop} {oa : OracleComp HashSpec α} (hoa : OnlyQueries P oa)
    {c0 : RCache} {pos L : Nat} (hP : ∀ q, P q → queryTag q < 2 ∨ ∃ l', l' < L ∧ covL l' pos q)
    {c : RCache} (hs : Sub c0 pos L c) : ∀ x ∈ support (roRun oa c), Sub c0 pos L x.2 :=
  fun x hx q h0 hn => roRun_preserves_fresh hoa (fun hq => hn (hP q hq)) c (hs q h0 hn) x hx

theorem Sub_cache {c0 : RCache} {pos L : Nat} {c : RCache} (hs : Sub c0 pos L c) {q0 : Query}
    (hq0 : queryTag q0 < 2 ∨ ∃ l', l' < L ∧ covL l' pos q0) (u : BitVec 256) :
    Sub c0 pos L (c.cacheQuery q0 u) := by
  intro q h0 hn
  rw [QueryCache.cacheQuery_of_ne]
  · exact hs q h0 hn
  · intro heq; subst heq; exact hn hq0

private theorem gd_posNat_lt_pow38 (gd : GoodDigest) : gd.posNat < 2 ^ 38 := by
  have h0 := gd.lf0.isLt; have h1 := gd.lf1.isLt; have h2 := gd.lf2.isLt; have h3 := gd.lf3.isLt
  simp only [GoodDigest.posNat, GoodDigest.htPos, htPosToNat, htN] at h0 h1 h2 h3 ⊢
  omega

private theorem gd_htLeafAt_lt' (gd : GoodDigest) {ly : Nat} (hly : ly < 4) :
    gd.htLeafAt ly < htN ly := by
  have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact gd.lf0.isLt
  · exact gd.lf1.isLt
  · exact gd.lf2.isLt
  · exact gd.lf3.isLt

private theorem gd_sib_lt_htN (gd : GoodDigest) {ly : Nat} (hly : ly < 4) :
    gd.htLeafAt ly ^^^ 1 < htN ly := by
  have hlt := gd_htLeafAt_lt' gd hly
  have hev : htN ly % 2 = 0 := by
    have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have hnat : ∀ n k, n % 2 = 0 → k < n → k ^^^ 1 < n := by
    intro n k hn hk
    by_cases hpar : k % 2 = 0
    · have hx : k ^^^ 1 = k + 1 := by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero => simp [Nat.testBit_zero]; omega
        | succ i =>
          have h1 : (1 : Nat).testBit (i + 1) = false := by simp [Nat.testBit_succ]
          have h2 : (k + 1).testBit (i + 1) = k.testBit (i + 1) := by
            rw [Nat.testBit_succ, Nat.testBit_succ, show (k + 1) / 2 = k / 2 by omega]
          rw [Nat.testBit_xor, h1, Bool.xor_false, h2]
      omega
    · have hx : k ^^^ 1 = k - 1 := by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero => simp [Nat.testBit_zero]; omega
        | succ i =>
          have h1 : (1 : Nat).testBit (i + 1) = false := by simp [Nat.testBit_succ]
          have h2 : (k - 1).testBit (i + 1) = k.testBit (i + 1) := by
            rw [Nat.testBit_succ, Nat.testBit_succ, show (k - 1) / 2 = k / 2 by omega]
          rw [Nat.testBit_xor, h1, Bool.xor_false, h2]
      omega
  exact hnat _ _ hev hlt

/-- One-layer `V` bound for `signHtLayerM` followed by a continuation `k`. -/
theorem V_signHtLayerM_cont (skSeed : BitVec 128) (l3Heap : L3Heap) (gd : GoodDigest)
    (ly : Nat) (hly : ly < D_LAYERS) (curL curR : Node) (c0 : RCache) (L0 : Nat)
    (hfr : L0 ≤ ly → ∀ q, covL ly gd.posNat q → c0 q = none)
    {γ : Type} (k : Option (Nat × Nat × Node × List Node × List Node × Node × Node) → OracleComp HashSpec γ)
    (Xs Xf : ℝ) (hXs0 : 0 ≤ Xs) (hXf0 : 0 ≤ Xf)
    (hks : ∀ res c, Sub c0 gd.posNat (ly + 1) c → V zSign (k (some res)) c ≤ ENNReal.ofReal Xs)
    (hkf : ∀ c, Sub c0 gd.posNat (ly + 1) c → V zSign (k none) c ≤ ENNReal.ofReal Xf)
    (c : RCache) (hsub : Sub c0 gd.posNat ly c) :
    V zSign (signHtLayerM skSeed l3Heap gd ly curL curR >>= k) c ≤
      ENNReal.ofReal (hbRec L0 ly Xs Xf) := by
  let tree := htTree ly gd.posNat
  let lf := gd.htLeafAt ly
  have hlfEq : lf = htLeaf ly gd.posNat := (gd.htLeaf_posNat hly).symm
  let authM : OracleComp HashSpec Node :=
    if ly = 3 then pure (l3Heap.auth0 lf)
    else do let (raw, _) ← htLeafM skSeed ly tree (lf ^^^ 1) none; pure (merkleNodeOf raw)
  let contM : Node → OracleComp HashSpec γ := fun auth0 =>
    let (a0Rem, targetT) := auth0Strip ly auth0
    searchLoop (fun ctr => wireHWots ly tree lf ctr curL curR) (decodeHWotsTarget ly targetT) (htMaxCtr ly) 0 >>=
    fun found =>
      match found with
      | none => k none
      | some (ctr, wdigs) =>
          (if ly < 3 then do
             let hh := htHeight ly
             let half := 2 ^ (hh - 1)
             let (lTop, lAuth, lCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (hh - 1) 0
             let (rTop, rAuth, rCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (hh - 1) half
             let layerAuth := (if lf < half then lAuth else rAuth) ++ [if lf < half then rTop else lTop]
             let layerChs := (if lf < half then lCh else rCh).getD []
             let (s1Nd, restChs) := splitStep1Chain ly wdigs layerChs
             pure (ctr, a0Rem, s1Nd, restChs, layerAuth.drop 1, lTop, rTop)
           else do
             let layerChs ← htLeafSkipM skSeed 3 0 lf wdigs
             let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
             pure (ctr, a0Rem, s1Nd, restChs, l3Heap.authMid lf, 0, 0)) >>= fun res => k (some res)
  have hauth0 : OnlyQueries (fun q => queryTag q < 2) authM ∧
      ∀ h : Hash, compBlocks h authM ≤ htSibCost ly := by
    dsimp only [authM]
    by_cases h3 : ly = 3
    · rw [if_pos h3, h3]
      exact ⟨onlyQueries_pure _ _, fun _ => by simp [htSibCost]⟩
    · simp only [h3, ↓reduceIte]
      refine ⟨onlyQueries_bind (onlyQueries_htLeafM _ _ _ _ _) fun _ => onlyQueries_pure _ _, fun h => ?_⟩
      rw [compBlocks_bind, compBlocks_htLeafM h skSeed ly tree (lf ^^^ 1) none (fun _ hc => by cases hc),
        compBlocks_pure, Nat.add_zero]
      have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 := by unfold D_LAYERS at hly; omega
      rcases hcases with rfl | rfl | rfl <;> decide
  -- Unfold `signHtLayerM` cleanly via bind associativity
  have hsignEq : signHtLayerM skSeed l3Heap gd ly curL curR >>= k = (authM >>= contM) := by
    unfold signHtLayerM
    dsimp only [authM, contM]
    by_cases h3 : ly = 3
    · rw [if_pos h3, if_pos h3, pure_bind, pure_bind, bind_assoc]
      congr 1; funext found
      cases found with
      | none => rw [pure_bind]
      | some p =>
        rcases p with ⟨ctr, wdigs⟩
        dsimp only
        rw [if_neg (by omega : ¬ ly < 3), if_neg (by omega : ¬ ly < 3)]
        conv_lhs => rw [bind_assoc]
        conv_rhs => rw [bind_assoc]
        apply congrArg; funext _; rw [pure_bind, pure_bind]
    · rw [if_neg h3, if_neg h3, bind_assoc, bind_assoc]
      congr 1; funext _; rw [pure_bind, pure_bind, bind_assoc]
      congr 1; funext found
      cases found with
      | none => rw [pure_bind]
      | some p =>
        rcases p with ⟨ctr, wdigs⟩
        dsimp only
        have hlt3 : ly < 3 := by unfold D_LAYERS at hly; omega
        rw [if_pos hlt3, if_pos hlt3]
        conv_lhs => rw [bind_assoc]
        conv_rhs => rw [bind_assoc]
        apply congrArg; funext _
        conv_lhs => rw [bind_assoc]
        conv_rhs => rw [bind_assoc]
        apply congrArg; funext _; rw [pure_bind, pure_bind]
  rw [hsignEq]
  -- Bound outer auth0 step via `V_bind_le`
  have hsubAfter : ∀ x ∈ support (roRun authM c), Sub c0 gd.posNat ly x.2 :=
    Sub_run hauth0.1 (fun q hq => Or.inl hq) hsub
  have hVauth : V zSign authM c ≤ zSign ^ htSibCost ly :=
    V_of_compBlocks_le zSign one_le_zSign authM (htSibCost ly) hauth0.2 c
  -- Now bound the continuation after `auth0`:
  let boundCont : ENNReal :=
    if L0 ≤ ly then
      htSf ly * (zSign ^ htTreeCost ly * ENNReal.ofReal Xs) +
        (zSign * failMass (decodeHWotsTarget ly 0)) ^ htMaxCtr ly * ENNReal.ofReal Xf
    else
      zSign ^ htMaxCtr ly * (zSign ^ htTreeCost ly * ENNReal.ofReal Xs + ENNReal.ofReal Xf)
  have hcont : ∀ auth0 c1, Sub c0 gd.posNat ly c1 → V zSign (contM auth0) c1 ≤ boundCont := by
    intro auth0 c1 hsub1
    dsimp only [contM, boundCont]
    let gCont : Option (Nat × WotsDigits) → OracleComp HashSpec γ := fun found =>
      match found with
      | none => k none
      | some (ctr, wdigs) =>
          (if ly < 3 then do
             let hh := htHeight ly
             let half := 2 ^ (hh - 1)
             let (lTop, lAuth, lCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (hh - 1) 0
             let (rTop, rAuth, rCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (hh - 1) half
             let layerAuth := (if lf < half then lAuth else rAuth) ++ [if lf < half then rTop else lTop]
             let layerChs := (if lf < half then lCh else rCh).getD []
             let (s1Nd, restChs) := splitStep1Chain ly wdigs layerChs
             pure (ctr, (auth0Strip ly auth0).1, s1Nd, restChs, layerAuth.drop 1, lTop, rTop)
           else do
             let layerChs ← htLeafSkipM skSeed 3 0 lf wdigs
             let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
             pure (ctr, (auth0Strip ly auth0).1, s1Nd, restChs, l3Heap.authMid lf, 0, 0)) >>= fun res => k (some res)
    have hTgtLt : (auth0Strip ly auth0).2 < htCarryT ly := by
      unfold auth0Strip; exact Nat.mod_lt _ (htCarryT_pos ly)
    have hfmEq : failMass (decodeHWotsTarget ly (auth0Strip ly auth0).2) =
        failMass (decodeHWotsTarget ly 0) :=
      failMass_decodeHWotsTarget_eq_zero ly _ hTgtLt
    have hcov : ∀ s, s < htMaxCtr ly → covL ly gd.posNat (wireHWots ly tree lf s curL curR) := by
      intro s hs
      exact ⟨s, curL, curR, lt_trans hs (htMaxCtr_lt_pow24 ly), by rw [hlfEq]⟩
    have hR : ∀ c' s u, s < htMaxCtr ly → Sub c0 gd.posNat (ly + 1) c' →
        Sub c0 gd.posNat (ly + 1) (c'.cacheQuery (wireHWots ly tree lf s curL curR) u) := by
      intro c' s u hs hsc
      exact Sub_cache hsc (Or.inr ⟨ly, by omega, hcov s hs⟩) u
    have hhinj : ∀ s s', s < htMaxCtr ly → s' < htMaxCtr ly →
        wireHWots ly tree lf s curL curR = wireHWots ly tree lf s' curL curR → s = s' := by
      intro s s' hs hs' heq
      have h16 : ly < 16 := lt_of_lt_of_le hly (by unfold D_LAYERS; decide)
      have htr : tree < 2 ^ 64 := htTree_lt (gd_posNat_lt_pow38 gd)
      have hlfl : lf < 4096 := by rw [hlfEq]; exact htLeaf_lt hly
      exact (wireHWots_inj h16 h16 htr htr hlfl hlfl
        (lt_trans hs (htMaxCtr_lt_pow24 ly)) (lt_trans hs' (htMaxCtr_lt_pow24 ly)) heq).2.2.2.1
    have hgs : ∀ c' ctr wdigs u, Sub c0 gd.posNat (ly + 1) c' →
        decodeHWotsTarget ly (auth0Strip ly auth0).2 u = some wdigs →
        V zSign (gCont (some (ctr, wdigs))) c' ≤
          zSign ^ htTreeCost ly * ENNReal.ofReal Xs := by
      intro c' ctr wdigs u hsc hdec
      let treeM : OracleComp HashSpec (Nat × Nat × Node × List Node × List Node × Node × Node) :=
        if ly < 3 then do
          let hh := htHeight ly
          let half := 2 ^ (hh - 1)
          let (lTop, lAuth, lCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (hh - 1) 0
          let (rTop, rAuth, rCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (hh - 1) half
          let layerAuth := (if lf < half then lAuth else rAuth) ++ [if lf < half then rTop else lTop]
          let layerChs := (if lf < half then lCh else rCh).getD []
          let (s1Nd, restChs) := splitStep1Chain ly wdigs layerChs
          pure (ctr, (auth0Strip ly auth0).1, s1Nd, restChs, layerAuth.drop 1, lTop, rTop)
        else do
          let layerChs ← htLeafSkipM skSeed 3 0 lf wdigs
          let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
          pure (ctr, (auth0Strip ly auth0).1, s1Nd, restChs, l3Heap.authMid lf, 0, 0)
      change V zSign (treeM >>= fun res => k (some res)) c' ≤ zSign ^ htTreeCost ly * ENNReal.ofReal Xs
      have hv : wotsValidX ly wdigs :=
        ((decodeHWotsCarry_some_iff _ _ _ _).mp ((decodeHWotsTarget_some_iff _ _ _ _).mp hdec)).1
      have htreeOQ : OnlyQueries (fun q => queryTag q < 2) treeM := by
        dsimp only [treeM]
        by_cases hlt3 : ly < 3
        · rw [if_pos hlt3]
          exact onlyQueries_bind (onlyQueries_htSubtreeM _ _ _ _ _ _ _ _ _) fun _ =>
            onlyQueries_bind (onlyQueries_htSubtreeM _ _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _
        · rw [if_neg hlt3]
          exact onlyQueries_bind (onlyQueries_htLeafSkipM _ _ _ _ _) fun _ => onlyQueries_pure _ _
      have htreeCB : ∀ h : Hash, compBlocks h treeM ≤ htTreeCost ly := by
        intro h
        dsimp only [treeM]
        by_cases hlt3 : ly < 3
        · rw [if_pos hlt3, compBlocks_bind, compBlocks_bind, compBlocks_pure, Nat.add_zero]
          exact le_of_eq (compBlocks_htSubtreeM_pair h skSeed ly tree lf hlt3 wdigs hv (lf ^^^ 1)
            (gd_sib_lt_htN gd hly) auth0)
        · have hly3 : ly = 3 := by unfold D_LAYERS at hly; omega
          rw [if_neg hlt3, hly3, compBlocks_bind, compBlocks_pure, Nat.add_zero]
          exact le_of_eq (compBlocks_htLeafSkipM_3 h skSeed 0 lf wdigs (hly3 ▸ hv))
      refine (V_bind_le zSign treeM (fun res => k (some res)) c' (ENNReal.ofReal Xs) fun x hx =>
        hks x.1 x.2 (Sub_run htreeOQ (fun q hq => Or.inl hq) hsc x hx)).trans ?_
      exact mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign treeM (htTreeCost ly) htreeCB c') le_rfl
    change V zSign (searchLoop (fun ctr => wireHWots ly tree lf ctr curL curR)
        (decodeHWotsTarget ly (auth0Strip ly auth0).2) (htMaxCtr ly) 0 >>= gCont) c1 ≤ _
    split_ifs with hL0
    · have hfresh : ∀ s, 0 ≤ s → s < htMaxCtr ly → c1 (wireHWots ly tree lf s curL curR) = none := by
        intro s _ hs
        have hq := hcov s hs
        refine hsub1 _ (hfr hL0 _ hq) ?_
        rintro (ht | ⟨l', hl', hc'⟩)
        · have := queryTag_of_covL hq; simp [TAG_H_WOTS] at this; omega
        · exact covL_layer_ne hly hl' (gd_posNat_lt_pow38 gd) hq hc'
      have hv := V_searchLoop_cont zSign (htSf ly) (fun ctr => wireHWots ly tree lf ctr curL curR)
        (decodeHWotsTarget ly (auth0Strip ly auth0).2) (htMaxCtr ly)
        (fun c _ => blocks_wireHWots _ _ _ _ _ _) hhinj gCont
        (zSign ^ htTreeCost ly * ENNReal.ofReal Xs) (ENNReal.ofReal Xf)
        (Sub c0 gd.posNat (ly + 1)) hR hgs hkf
        (by rw [hfmEq]; exact htSf_step hly) (htMaxCtr ly) 0 (by omega) c1 (Sub_mono (by omega) hsub1) hfresh
      rwa [hfmEq] at hv
    · have hgs2 : ∀ c' ctr wdigs u, Sub c0 gd.posNat (ly + 1) c' →
          decodeHWotsTarget ly (auth0Strip ly auth0).2 u = some wdigs →
          V zSign (gCont (some (ctr, wdigs))) c' ≤
            zSign ^ htTreeCost ly * ENNReal.ofReal Xs + ENNReal.ofReal Xf :=
        fun c' ctr wdigs u hsc hdec => (hgs c' ctr wdigs u hsc hdec).trans le_self_add
      have hkf2 : ∀ c', Sub c0 gd.posNat (ly + 1) c' →
          V zSign (gCont none) c' ≤
            zSign ^ htTreeCost ly * ENNReal.ofReal Xs + ENNReal.ofReal Xf :=
        fun c' hsc => (hkf c' hsc).trans le_add_self
      exact V_searchLoop_crude zSign one_le_zSign (fun ctr => wireHWots ly tree lf ctr curL curR)
        (decodeHWotsTarget ly (auth0Strip ly auth0).2) (htMaxCtr ly)
        (fun c _ => blocks_wireHWots _ _ _ _ _ _) gCont
        (zSign ^ htTreeCost ly * ENNReal.ofReal Xs + ENNReal.ofReal Xf)
        (Sub c0 gd.posNat (ly + 1)) hR hgs2 hkf2
        (htMaxCtr ly) 0 (by omega) c1 (Sub_mono (by omega) hsub1)
  -- Combine outer auth0 cost `zSign ^ htSibCost ly` with `hcont` and convert to `ENNReal.ofReal (hbRec L0 ly Xs Xf)`!
  refine (V_bind_le zSign authM contM c boundCont fun x hx => hcont x.1 x.2 (hsubAfter x hx)).trans ?_
  refine (mul_le_mul' hVauth le_rfl).trans ?_
  dsimp only [boundCont]
  unfold hbRec
  split_ifs with hL0
  · have hLHS : zSign ^ htSibCost ly * (htSf ly * (zSign ^ htTreeCost ly * ENNReal.ofReal Xs) +
        (zSign * failMass (decodeHWotsTarget ly 0)) ^ htMaxCtr ly * ENNReal.ofReal Xf) =
        htSf ly * (zSign ^ (htSibCost ly + htTreeCost ly) * ENNReal.ofReal Xs) +
        (zSign ^ htSibCost ly * (zSign * failMass (decodeHWotsTarget ly 0)) ^ htMaxCtr ly) * ENNReal.ofReal Xf := by
      rw [pow_add]; ring
    rw [hLHS]
    rw [ENNReal.ofReal_add (by have := Sr_nonneg ly; have := zTr_nonneg ly; positivity)
          (by have := zSibR_nonneg ly; have := zRr_nonneg ly; positivity),
      ENNReal.ofReal_mul (mul_nonneg (Sr_nonneg ly) (zTr_nonneg ly)),
      ENNReal.ofReal_mul (Sr_nonneg ly),
      ENNReal.ofReal_mul (by have := zSibR_nonneg ly; have := zRr_nonneg ly; positivity)]
    refine add_le_add ?_ ?_
    · rw [mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' (zSibTree_le hly) le_rfl)
    · exact mul_le_mul' (Fl_le hly) le_rfl
  · have hLHS : zSign ^ htSibCost ly * (zSign ^ htMaxCtr ly * (zSign ^ htTreeCost ly * ENNReal.ofReal Xs + ENNReal.ofReal Xf)) =
        zSign ^ htMaxCtr ly * (zSign ^ (htSibCost ly + htTreeCost ly) * ENNReal.ofReal Xs + zSign ^ htSibCost ly * ENNReal.ofReal Xf) := by
      rw [pow_add]; ring
    rw [hLHS]
    rw [ENNReal.ofReal_mul (zRr_nonneg ly),
      ENNReal.ofReal_add (mul_nonneg (zTr_nonneg ly) hXs0) (mul_nonneg (zSibR_nonneg ly) hXf0),
      ENNReal.ofReal_mul (zTr_nonneg ly), ENNReal.ofReal_mul (zSibR_nonneg ly)]
    exact mul_le_mul' (zR_le hly) (add_le_add (mul_le_mul' (zSibTree_le hly) le_rfl)
      (mul_le_mul' (zSib_le hly) le_rfl))

/-- Full 4-layer attempt bound (`bgsSignFtsM` + HT layers `0..3`) followed by continuation `k`. -/
theorem V_signAttemptM_cont (skSeed : BitVec 128) (l3Heap : L3Heap) (r : RVal) (gd : GoodDigest)
    (c0 : RCache) (L0 : Nat)
    (hfr : ∀ ly, L0 ≤ ly → ly < D_LAYERS → ∀ q, covL ly gd.posNat q → c0 q = none)
    {γ : Type} (k : Sum Nat CompactSig → OracleComp HashSpec γ)
    (X : ℝ) (hX0 : 0 ≤ X)
    (hkf : ∀ ly c, ly < D_LAYERS → Sub c0 gd.posNat (ly + 1) c → V zSign (k (Sum.inl ly)) c ≤ ENNReal.ofReal X)
    (hks : ∀ sig c, V zSign (k (Sum.inr sig)) c ≤ 1) :
    V zSign (signAttemptM skSeed l3Heap r gd >>= k) c0 ≤ ENNReal.ofReal (zFr * hb4 L0 X) := by
  have hbRec_nn : ∀ l {a b : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ hbRec L0 l a b := by
    intro l a b ha hb
    unfold hbRec; split_ifs <;>
      have := Sr_nonneg l <;> have := zTr_nonneg l <;> have := zSibR_nonneg l <;> have := zRr_nonneg l <;> positivity
  have hb3_nn : 0 ≤ hbRec L0 3 1 X := hbRec_nn 3 zero_le_one hX0
  have hb2_nn : 0 ≤ hbRec L0 2 (hbRec L0 3 1 X) X := hbRec_nn 2 hb3_nn hX0
  have hb1_nn : 0 ≤ hbRec L0 1 (hbRec L0 2 (hbRec L0 3 1 X) X) X := hbRec_nn 1 hb2_nn hX0
  have hb0_nn : 0 ≤ hb4 L0 X := hbRec_nn 0 hb1_nn hX0
  unfold signAttemptM
  dsimp only
  rw [bind_assoc]
  have hVbgs : V zSign (bgsSignFtsM skSeed gd) c0 ≤ ENNReal.ofReal zFr :=
    (V_of_compBlocks_le zSign one_le_zSign (bgsSignFtsM skSeed gd) BGS_SIGN_BLOCKS
      (fun h => le_of_eq (compBlocks_bgsSignFtsM h skSeed gd)) c0).trans zF_le
  rw [ENNReal.ofReal_mul zFr_nonneg]
  refine (V_bind_le zSign (bgsSignFtsM skSeed gd) _ c0 (ENNReal.ofReal (hb4 L0 X)) ?_).trans
    (mul_le_mul' hVbgs le_rfl)
  intro bgsRes hbgsMem
  have hsub0 : Sub c0 gd.posNat 0 bgsRes.2 :=
    Sub_run (onlyQueries_bgsSignFtsM skSeed gd) (fun q hq => Or.inl hq) (Sub_refl c0 gd.posNat 0) bgsRes hbgsMem
  rcases bgsRes with ⟨⟨⟨bgsL, bgsR⟩, step1Guard, bgsEdges, bgsMerkle⟩, c1⟩
  dsimp only at hsub0 ⊢
  rw [bind_assoc]
  -- Layer 0
  apply V_signHtLayerM_cont skSeed l3Heap gd 0 (by decide) bgsL bgsR c0 L0 (fun h => hfr 0 h (by decide)) _
    (hbRec L0 1 (hbRec L0 2 (hbRec L0 3 1 X) X) X) X hb1_nn hX0 _ _ c1 hsub0
  · rintro ⟨r0, a0, s0, c0l, m0, l0, r0n⟩ c2 hsub1
    dsimp only
    rw [bind_assoc]
    -- Layer 1
    apply V_signHtLayerM_cont skSeed l3Heap gd 1 (by decide) l0 r0n c0 L0 (fun h => hfr 1 h (by decide)) _
      (hbRec L0 2 (hbRec L0 3 1 X) X) X hb2_nn hX0 _ _ c2 hsub1
    · rintro ⟨r1, a1, s1, c1l, m1, l1, r1n⟩ c3 hsub2
      dsimp only
      rw [bind_assoc]
      -- Layer 2
      apply V_signHtLayerM_cont skSeed l3Heap gd 2 (by decide) l1 r1n c0 L0 (fun h => hfr 2 h (by decide)) _
        (hbRec L0 3 1 X) X hb3_nn hX0 _ _ c3 hsub2
      · rintro ⟨r2, a2, s2, c2l, m2, l2, r2n⟩ c4 hsub3
        dsimp only
        rw [bind_assoc]
        -- Layer 3
        apply V_signHtLayerM_cont skSeed l3Heap gd 3 (by decide) l2 r2n c0 L0 (fun h => hfr 3 h (by decide)) _
          1 X zero_le_one hX0 _ _ c4 hsub3
        · rintro ⟨r3, a3, s3, c3l, m3, _, _⟩ c5 _
          dsimp only; rw [pure_bind, ENNReal.ofReal_one]; exact hks _ c5
        · intro c' hc'; dsimp only; rw [pure_bind]; exact hkf 3 c' (by decide) hc'
      · intro c' hc'; dsimp only; rw [pure_bind]; exact hkf 2 c' (by decide) hc'
    · intro c' hc'; dsimp only; rw [pure_bind]; exact hkf 1 c' (by decide) hc'
  · intro c' hc'; dsimp only; rw [pure_bind]; exact hkf 0 c' (by decide) hc'

/-! ### 4. `LoopInv` & `GoodDigest` Counting Helpers -/

/-- Exact fraction counting over `GoodDigest` (`HTPos × BgsChoice`). -/
private theorem sum_goodDigest_indicator_lf3 (x : Nat) :
    ((Finset.univ.filter fun gd : GoodDigest => gd.lf3.val = x).card : Nat) * 416 ≤ Fintype.card GoodDigest := by
  by_cases hx : x < 416
  · let e : {gd : GoodDigest // gd.lf3.val = x} ≃
        Fin (htN 0) × Fin (htN 1) × Fin (htN 2) × BgsChoice := {
      toFun := fun ⟨gd, _⟩ => (gd.lf0, gd.lf1, gd.lf2, gd.bgs)
      invFun := fun ⟨l0, l1, l2, b⟩ =>
        ⟨⟨l0, l1, l2, ⟨x, hx⟩, b.uInit, b.leaves0, b.leaf11, b.rk0, b.rkM, b.rk11⟩, rfl⟩
      left_inv := fun ⟨gd, hgd⟩ => by
        apply Subtype.ext
        rcases gd with ⟨l0, l1, l2, l3, u, ls, l11, r0, rM, r11⟩
        have h3 : (⟨x, hx⟩ : Fin (htN 3)) = l3 := Fin.ext hgd.symm
        simp only [GoodDigest.bgs, h3]
      right_inv := fun ⟨_, _, _, _⟩ => rfl
    }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, card_bgsChoice,
      card_goodDigest]
    unfold HT_INST htN; ring_nf; exact le_rfl
  · have hemp : Finset.univ.filter (fun gd : GoodDigest => gd.lf3.val = x) = ∅ := by
      ext gd; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; have := gd.lf3.isLt; simp [htN] at this; omega
    rw [hemp, Finset.card_empty, Nat.zero_mul]; exact Nat.zero_le _

private theorem sum_goodDigest_indicator_lf321 (x y z : Nat) :
    ((Finset.univ.filter fun gd : GoodDigest => gd.lf3.val = x ∧ gd.lf2.val = y ∧ gd.lf1.val = z).card : Nat) *
        (416 * 512 * 992) ≤ Fintype.card GoodDigest := by
  by_cases hxyz : x < 416 ∧ y < 512 ∧ z < 992
  · obtain ⟨hx, hy, hz⟩ := hxyz
    let e : {gd : GoodDigest // gd.lf3.val = x ∧ gd.lf2.val = y ∧ gd.lf1.val = z} ≃
        Fin (htN 0) × BgsChoice := {
      toFun := fun ⟨gd, _⟩ => (gd.lf0, gd.bgs)
      invFun := fun ⟨l0, b⟩ =>
        ⟨⟨l0, ⟨z, hz⟩, ⟨y, hy⟩, ⟨x, hx⟩, b.uInit, b.leaves0, b.leaf11, b.rk0, b.rkM, b.rk11⟩,
         ⟨rfl, rfl, rfl⟩⟩
      left_inv := fun ⟨gd, h3, h2, h1⟩ => by
        apply Subtype.ext
        rcases gd with ⟨l0, l1, l2, l3, u, ls, l11, r0, rM, r11⟩
        have h1' : (⟨z, hz⟩ : Fin (htN 1)) = l1 := Fin.ext h1.symm
        have h2' : (⟨y, hy⟩ : Fin (htN 2)) = l2 := Fin.ext h2.symm
        have h3' : (⟨x, hx⟩ : Fin (htN 3)) = l3 := Fin.ext h3.symm
        simp only [GoodDigest.bgs, h1', h2', h3']
      right_inv := fun ⟨_, _⟩ => rfl
    }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin,
      card_bgsChoice, card_goodDigest]
    unfold HT_INST htN; ring_nf; exact le_rfl
  · have hemp : Finset.univ.filter (fun gd : GoodDigest => gd.lf3.val = x ∧ gd.lf2.val = y ∧ gd.lf1.val = z) = ∅ := by
      ext gd; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h3, h2, h1⟩
      have := gd.lf3.isLt; have := gd.lf2.isLt; have := gd.lf1.isLt; simp [htN] at *; omega
    rw [hemp, Finset.card_empty, Nat.zero_mul]; exact Nat.zero_le _

private theorem card_filter_contains_le {α β : Type} [Fintype α] [DecidableEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (M N : Nat) (h1 : ∀ x : β, (Finset.univ.filter fun a : α => f a == x).card * M ≤ N)
    (xs : List β) :
    (Finset.univ.filter fun a : α => xs.contains (f a)).card * M ≤ xs.length * N := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hsub : Finset.univ.filter (fun a : α => (x :: rest).contains (f a)) ⊆
        Finset.univ.filter (fun a : α => f a == x) ∪
        Finset.univ.filter (fun a : α => rest.contains (f a)) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.contains_eq_mem, decide_eq_true_eq,
        List.mem_cons, beq_iff_eq, Finset.mem_union] at ha ⊢
      exact ha
    have hcu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hm := Nat.mul_le_mul_right M hcu
    rw [Nat.add_mul] at hm
    have hx := h1 x
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem card_filter_mono {α : Type} [Fintype α]
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (h : ∀ a, p a → q a) :
    (Finset.univ.filter p).card ≤ (Finset.univ.filter q).card :=
  Finset.card_le_card fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a (Finset.mem_filter.mp ha).2⟩

private theorem card_filter_or_le {α : Type} [Fintype α] [DecidableEq α]
    (p q : α → Bool) :
    (Finset.univ.filter fun a : α => p a || q a).card ≤
      (Finset.univ.filter fun a : α => p a).card + (Finset.univ.filter fun a : α => q a).card := by
  have hsub : Finset.univ.filter (fun a : α => p a || q a) ⊆
      Finset.univ.filter (fun a : α => p a) ∪ Finset.univ.filter (fun a : α => q a) := by
    intro a h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true, Finset.mem_union] at h ⊢
    exact h
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem card_skip_le (badL3 : List Nat) (badL2 : List (Nat × Nat)) :
    (Finset.univ.filter fun gd : GoodDigest =>
        badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)).card * 416 ≤
      (badL3.length + badL2.length) * Fintype.card GoodDigest := by
  have hcu := card_filter_or_le
    (fun gd : GoodDigest => badL3.contains gd.lf3.val)
    (fun gd : GoodDigest => badL2.contains (gd.lf3.val, gd.lf2.val))
  have h1 := card_filter_contains_le (fun gd : GoodDigest => gd.lf3.val) 416 (Fintype.card GoodDigest)
    (fun x => (Nat.mul_le_mul_right 416
        (card_filter_mono (fun gd : GoodDigest => (gd.lf3.val == x) = true)
          (fun gd : GoodDigest => gd.lf3.val = x) (fun _ h => beq_iff_eq.mp h))).trans
      (sum_goodDigest_indicator_lf3 x)) badL3
  have h2 := card_filter_contains_le (fun gd : GoodDigest => (gd.lf3.val, gd.lf2.val)) 416 (Fintype.card GoodDigest)
    (fun p => (Nat.mul_le_mul_right 416
        (card_filter_mono (fun gd : GoodDigest => ((gd.lf3.val, gd.lf2.val) == p) = true)
          (fun gd : GoodDigest => gd.lf3.val = p.1) (fun _ h => congrArg Prod.fst (beq_iff_eq.mp h)))).trans
      (sum_goodDigest_indicator_lf3 p.1)) badL2
  have hm := Nat.mul_le_mul_right 416 hcu
  rw [Nat.add_mul] at hm
  rw [Nat.add_mul]
  exact Nat.le_trans hm (Nat.add_le_add h1 h2)

private theorem card_danger_le (dangerL1 : List (Nat × Nat × Nat)) :
    (Finset.univ.filter fun gd : GoodDigest =>
        dangerL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val)).card * (416 * 512 * 992) ≤
      dangerL1.length * Fintype.card GoodDigest :=
  card_filter_contains_le (fun gd : GoodDigest => (gd.lf3.val, gd.lf2.val, gd.lf1.val))
    (416 * 512 * 992) (Fintype.card GoodDigest)
    (fun p => (Nat.mul_le_mul_right (416 * 512 * 992)
        (card_filter_mono (fun gd : GoodDigest => ((gd.lf3.val, gd.lf2.val, gd.lf1.val) == p) = true)
          (fun gd : GoodDigest => gd.lf3.val = p.1 ∧ gd.lf2.val = p.2.1 ∧ gd.lf1.val = p.2.2)
          (fun _ h => by
            have h' := beq_iff_eq.mp h
            exact ⟨congrArg Prod.fst h', congrArg (fun q => q.2.1) h', congrArg (fun q => q.2.2) h'⟩))).trans
      (sum_goodDigest_indicator_lf321 p.1 p.2.1 p.2.2)) dangerL1

/-- Loop invariant for `signTryLoopMemo` at step `(trial, rejCnt, badL3, badL2)` and cache `c`. -/
structure LoopInv (r0 : RVal) (msg : Message) (trial rejCnt : Nat)
    (badL3 : List Nat) (badL2 : List (Nat × Nat)) (c : RCache) : Prop where
  hMsgFresh : ∀ s, trial ≤ s → s < M_FTS → c (wireHMsg (rAt r0 s) msg) = none
  hL3Fresh  : ∀ gd : GoodDigest, ¬ badL3.contains gd.lf3.val →
      ∀ q, covL 3 gd.posNat q → c q = none
  hL2Fresh  : ∀ gd : GoodDigest, ¬ (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) →
      ∀ q, covL 2 gd.posNat q → c q = none
  hDanger   : ∃ dangerL1 : List (Nat × Nat × Nat),
      dangerL1.length ≤ rejCnt ∧
      ∀ gd : GoodDigest,
        ¬ (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) →
        ¬ dangerL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val) →
        ∀ ly < 2, ∀ q, covL ly gd.posNat q → c q = none
  hSkipLen  : badL3.length + badL2.length ≤ rejCnt

private theorem gd_prefix_eq_of_lf3 (gd gd' : GoodDigest) (h : gd.posNat / 2 ^ htBitOffset 3 = gd'.posNat / 2 ^ htBitOffset 3) :
    gd.lf3.val = gd'.lf3.val := by
  have h0 := gd.lf0.isLt; have h1 := gd.lf1.isLt; have h2 := gd.lf2.isLt; have h3 := gd.lf3.isLt
  have h0' := gd'.lf0.isLt; have h1' := gd'.lf1.isLt; have h2' := gd'.lf2.isLt; have h3' := gd'.lf3.isLt
  simp only [GoodDigest.posNat, GoodDigest.htPos, htPosToNat, htBitOffset, htN] at h h0 h1 h2 h3 h0' h1' h2' h3'
  omega

private theorem gd_prefix_eq_of_lf2 (gd gd' : GoodDigest) (h : gd.posNat / 2 ^ htBitOffset 2 = gd'.posNat / 2 ^ htBitOffset 2) :
    gd.lf3.val = gd'.lf3.val ∧ gd.lf2.val = gd'.lf2.val := by
  have h0 := gd.lf0.isLt; have h1 := gd.lf1.isLt; have h2 := gd.lf2.isLt; have h3 := gd.lf3.isLt
  have h0' := gd'.lf0.isLt; have h1' := gd'.lf1.isLt; have h2' := gd'.lf2.isLt; have h3' := gd'.lf3.isLt
  simp only [GoodDigest.posNat, GoodDigest.htPos, htPosToNat, htBitOffset, htN] at h h0 h1 h2 h3 h0' h1' h2' h3'
  omega

private theorem gd_prefix_eq_of_lf1 (gd gd' : GoodDigest) (h : gd.posNat / 2 ^ htBitOffset 1 = gd'.posNat / 2 ^ htBitOffset 1) :
    gd.lf3.val = gd'.lf3.val ∧ gd.lf2.val = gd'.lf2.val ∧ gd.lf1.val = gd'.lf1.val := by
  have h0 := gd.lf0.isLt; have h1 := gd.lf1.isLt; have h2 := gd.lf2.isLt; have h3 := gd.lf3.isLt
  have h0' := gd'.lf0.isLt; have h1' := gd'.lf1.isLt; have h2' := gd'.lf2.isLt; have h3' := gd'.lf3.isLt
  simp only [GoodDigest.posNat, GoodDigest.htPos, htPosToNat, htBitOffset, htN] at h h0 h1 h2 h3 h0' h1' h2' h3'
  omega

private theorem rAt_inj {r0 : RVal} {s s' : Nat} (hs : s < M_FTS) (hs' : s' < M_FTS)
    (heq : rAt r0 s = rAt r0 s') : s = s' := by
  unfold rAt at heq
  have h297 : s < 2 ^ R_BITS := lt_trans hs (by decide)
  have h297' : s' < 2 ^ R_BITS := lt_trans hs' (by decide)
  have hsub : BitVec.ofNat R_BITS s = BitVec.ofNat R_BITS s' := add_left_cancel heq
  have hnat := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h297, Nat.mod_eq_of_lt h297'] at hnat
  exact hnat

private theorem LoopInv.cacheHMsg {r0 : RVal} {msg : Message} {trial rejCnt : Nat}
    {badL3 : List Nat} {badL2 : List (Nat × Nat)} {c : RCache}
    (hinv : LoopInv r0 msg trial rejCnt badL3 badL2 c) (ht : trial < M_FTS) (u : BitVec 256) :
    LoopInv r0 msg (trial + 1) rejCnt badL3 badL2 (c.cacheQuery (wireHMsg (rAt r0 trial) msg) u) := by
  have hneMsg : ∀ s, trial + 1 ≤ s → s < M_FTS → wireHMsg (rAt r0 s) msg ≠ wireHMsg (rAt r0 trial) msg := by
    intro s hs hsb heq
    have := rAt_inj hsb ht (wireHMsg_inj heq).1; omega
  have hneWots : ∀ l pos q, covL l pos q → q ≠ wireHMsg (rAt r0 trial) msg := by
    intro l pos q hq heq
    have h1 := queryTag_of_covL hq
    rw [heq, queryTag_wireHMsg] at h1; simp [TAG_H_MSG, TAG_H_WOTS] at h1
  refine ⟨fun s hs hsb => by rw [QueryCache.cacheQuery_of_ne _ _ (hneMsg s hs hsb)]; exact hinv.hMsgFresh s (by omega) hsb,
    fun gd h3 q hq => by rw [QueryCache.cacheQuery_of_ne _ _ (hneWots _ _ _ hq)]; exact hinv.hL3Fresh gd h3 q hq,
    fun gd h23 q hq => by rw [QueryCache.cacheQuery_of_ne _ _ (hneWots _ _ _ hq)]; exact hinv.hL2Fresh gd h23 q hq,
    ?_, hinv.hSkipLen⟩
  obtain ⟨dL1, hdLen, hdFr⟩ := hinv.hDanger
  exact ⟨dL1, hdLen, fun gd h23 hd ly hly q hq => by
    rw [QueryCache.cacheQuery_of_ne _ _ (hneWots _ _ _ hq)]; exact hdFr gd h23 hd ly hly q hq⟩

private theorem LoopInv.afterReject {r0 : RVal} {msg : Message} {trial rejCnt : Nat}
    {badL3 : List Nat} {badL2 : List (Nat × Nat)} {c0 c : RCache}
    (hinv : LoopInv r0 msg (trial + 1) rejCnt badL3 badL2 c0)
    (gd : GoodDigest) {ly : Nat} (hly : ly < D_LAYERS) (hsub : Sub c0 gd.posNat (ly + 1) c) :
    let badL3' := if ly = 3 then gd.lf3.val :: badL3 else badL3
    let badL2' := if ly = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2
    LoopInv r0 msg (trial + 1) (rejCnt + 1) badL3' badL2' c := by
  dsimp only
  have hSubKeep : ∀ q, c0 q = none → queryTag q ≥ 2 → (∀ l' ≤ ly, ¬ covL l' gd.posNat q) → c q = none := by
    intro q hc0 htag hnc
    refine hsub q hc0 ?_
    rintro (hlt2 | ⟨l', hl', hcov⟩)
    · omega
    · exact hnc l' (by omega) hcov
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs hsb
    refine hSubKeep _ (hinv.hMsgFresh s hs hsb) (by rw [queryTag_wireHMsg]; decide) fun l' _ hcov => ?_
    have h1 := queryTag_of_covL hcov; rw [queryTag_wireHMsg] at h1; simp [TAG_H_MSG, TAG_H_WOTS] at h1
  · intro gd' hnot3 q hq
    have hnot3_old : ¬ badL3.contains gd'.lf3.val := by
      split_ifs at hnot3 with h3
      · intro hm; exact hnot3 (by simp [List.contains_eq_mem] at hm ⊢; exact Or.inr hm)
      · exact hnot3
    refine hSubKeep q (hinv.hL3Fresh gd' hnot3_old q hq) (by rw [queryTag_of_covL hq]; decide) fun l' hl' hcov => ?_
    have hinj := covL_inj (by decide) (by unfold D_LAYERS at hly ⊢; omega) (gd_posNat_lt_pow38 gd')
      (gd_posNat_lt_pow38 gd) hq hcov
    have hl'3 : l' = 3 := hinj.1.symm
    have hly3 : ly = 3 := by unfold D_LAYERS at hly; omega
    subst hly3
    have heq3 := gd_prefix_eq_of_lf3 gd' gd hinj.2
    simp only [↓reduceIte, List.contains_eq_mem, List.mem_cons, decide_eq_true_eq] at hnot3
    exact hnot3 (Or.inl heq3)
  · intro gd' hnot23 q hq
    have hnot23_old : ¬ (badL3.contains gd'.lf3.val || badL2.contains (gd'.lf3.val, gd'.lf2.val)) := by
      intro hm; apply hnot23
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hm ⊢
      rcases hm with h3 | h2
      · left; split_ifs <;> simp [h3]
      · right; split_ifs <;> simp [h2]
    refine hSubKeep q (hinv.hL2Fresh gd' hnot23_old q hq) (by rw [queryTag_of_covL hq]; decide) fun l' hl' hcov => ?_
    have hinj := covL_inj (by decide) (by unfold D_LAYERS at hly ⊢; omega) (gd_posNat_lt_pow38 gd')
      (gd_posNat_lt_pow38 gd) hq hcov
    have hl'2 : l' = 2 := hinj.1.symm
    have ⟨heq3, heq2⟩ := gd_prefix_eq_of_lf2 gd' gd hinj.2
    have hge2 : ly = 2 ∨ ly = 3 := by unfold D_LAYERS at hly; omega
    rcases hge2 with rfl | rfl
    · simp only [show (2 : Nat) ≠ 3 by decide, ↓reduceIte, Bool.or_eq_true, List.contains_eq_mem,
        List.mem_cons, decide_eq_true_eq, Prod.mk.injEq] at hnot23
      exact hnot23 (Or.inr (Or.inl ⟨heq3, heq2⟩))
    · simp only [↓reduceIte, show (3 : Nat) ≠ 2 by decide, Bool.or_eq_true, List.contains_eq_mem,
        List.mem_cons, decide_eq_true_eq] at hnot23
      exact hnot23 (Or.inl (Or.inl heq3))
  · obtain ⟨dL1, hdLen, hdFr⟩ := hinv.hDanger
    let dL1' := if ly < 2 then (gd.lf3.val, gd.lf2.val, gd.lf1.val) :: dL1 else dL1
    have hdLen' : dL1'.length ≤ rejCnt + 1 := by
      dsimp only [dL1']
      split_ifs
      · simp only [List.length_cons]; omega
      · exact Nat.le_succ_of_le hdLen
    refine ⟨dL1', hdLen', ?_⟩
    intro gd' hnot23 hnotD ly' hly' q hq
    have hnot23_old : ¬ (badL3.contains gd'.lf3.val || badL2.contains (gd'.lf3.val, gd'.lf2.val)) := by
      intro hm; apply hnot23
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hm ⊢
      rcases hm with h3 | h2
      · left; split_ifs <;> simp [h3]
      · right; split_ifs <;> simp [h2]
    have hnotD_old : ¬ dL1.contains (gd'.lf3.val, gd'.lf2.val, gd'.lf1.val) := by
      intro hm; apply hnotD
      dsimp only [dL1']
      split_ifs
      · simp only [List.contains_eq_mem, List.mem_cons, decide_eq_true_eq] at hm ⊢; exact Or.inr hm
      · exact hm
    refine hSubKeep q (hdFr gd' hnot23_old hnotD_old ly' hly' q hq)
      (by rw [queryTag_of_covL hq]; decide) fun l' hl' hcov => ?_
    have hinj := covL_inj (by unfold D_LAYERS; omega) (by unfold D_LAYERS at hly ⊢; omega)
      (gd_posNat_lt_pow38 gd') (gd_posNat_lt_pow38 gd) hq hcov
    have heqL : l' = ly' := hinj.1.symm
    have hpref1 := prefix_mono (by omega : ly' ≤ 1) (by decide) hinj.2
    have ⟨heq3, heq2, heq1⟩ := gd_prefix_eq_of_lf1 gd' gd hpref1
    by_cases hlt2 : ly < 2
    · simp only [dL1', hlt2, ↓reduceIte, List.contains_eq_mem, List.mem_cons, decide_eq_true_eq,
        Prod.mk.injEq] at hnotD
      exact hnotD (Or.inl ⟨heq3, heq2, heq1⟩)
    · have h23 : ly = 2 ∨ ly = 3 := by unfold D_LAYERS at hly; omega
      rcases h23 with rfl | rfl
      · simp only [show (2 : Nat) ≠ 3 by decide, ↓reduceIte, Bool.or_eq_true, List.contains_eq_mem,
          List.mem_cons, decide_eq_true_eq, Prod.mk.injEq] at hnot23
        exact hnot23 (Or.inr (Or.inl ⟨heq3, heq2⟩))
      · simp only [↓reduceIte, show (3 : Nat) ≠ 2 by decide, Bool.or_eq_true, List.contains_eq_mem,
          List.mem_cons, decide_eq_true_eq] at hnot23
        exact hnot23 (Or.inl (Or.inl heq3))
  · have := hinv.hSkipLen
    split_ifs <;> simp <;> omega

/-! ### 5. Main Loop Induction & Final `V_signIdeal_le` (`≤ 2^16`) -/

theorem V_signTryLoopMemo_le (skSeed : BitVec 128) (msg : Message) (l3Heap : L3Heap) (r0 : RVal) :
    ∀ fuel trial rejCnt badL3 badL2 c,
      trial + fuel ≤ M_FTS → rejCnt ≤ REJ_CAP →
      LoopInv r0 msg trial rejCnt badL3 badL2 c →
      V zSign (signTryLoopMemo skSeed msg l3Heap r0 fuel trial rejCnt badL3 badL2) c ≤
        (ENNReal.ofReal (Ujt rejCnt)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro trial rejCnt badL3 badL2 c _ _ _
    simp only [signTryLoopMemo, V_pure]
    simpa using ENNReal.ofReal_le_ofReal (one_le_Ujt rejCnt)
  | succ fuel ih =>
    intro trial rejCnt badL3 badL2 c htb hrej hinv
    have hrej20 : rejCnt < 20 := by unfold REJ_CAP at hrej; omega
    let targetFn : Nat → Nat := fun lf3 => (authTopStrip (l3Heap.topSib lf3)).2
    have htf : ∀ lf3 < htN 3, targetFn lf3 < HMSG_T_MSG := fun _ _ => by
      unfold targetFn authTopStrip; exact Nat.mod_lt _ (by decide)
    unfold signTryLoopMemo
    rw [V_query, blocks_wireHMsg, pow_one, expectedValue_ro_fresh _ _ (hinv.hMsgFresh trial le_rfl (by omega))]
    -- Split uniform `BitVec 256` expectation into `none` (`failMass`) + sum over `GoodDigest`!
    obtain ⟨dL1, hdLen, hdFr⟩ := hinv.hDanger
    let c' (u : BitVec 256) : RCache := c.cacheQuery (wireHMsg (rAt r0 trial) msg) u
    let step (u : BitVec 256) : ENNReal :=
      V zSign (match decodeHMsgTarget targetFn u with
        | none => signTryLoopMemo skSeed msg l3Heap r0 fuel (trial + 1) rejCnt badL3 badL2
        | some gd =>
          if badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val) then
            signTryLoopMemo skSeed msg l3Heap r0 fuel (trial + 1) rejCnt badL3 badL2
          else
            signAttemptM skSeed l3Heap (rAt r0 trial) gd >>= fun res =>
              match res with
              | Sum.inr sig => pure (some sig)
              | Sum.inl failedLayer =>
                let badL3' := if failedLayer = 3 then gd.lf3.val :: badL3 else badL3
                let badL2' := if failedLayer = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2
                let rejCnt' := rejCnt + 1
                if rejCnt' > REJ_CAP then pure none
                else signTryLoopMemo skSeed msg l3Heap r0 fuel (trial + 1) rejCnt' badL3' badL2') (c' u)
    let gdBnd (gd : GoodDigest) : ENNReal :=
      if badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val) then
        (ENNReal.ofReal (Ujt rejCnt))
      else if dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val) then
        ENNReal.ofReal (zFr * (a2R + b2R * (Ujt (rejCnt + 1) : ℝ)))
      else
        ENNReal.ofReal (zFr * (a0R + b0R * (Ujt (rejCnt + 1) : ℝ)))
    have hstepLe : ∀ u : BitVec 256, step u ≤
        (if decodeHMsgTarget targetFn u = none then (ENNReal.ofReal (Ujt rejCnt)) else 0) +
        (match decodeHMsgTarget targetFn u with | some gd => gdBnd gd | none => 0) := by
      intro u
      have hinv' := hinv.cacheHMsg (by omega) u
      cases hdec : decodeHMsgTarget targetFn u with
      | none =>
        simp only [step, hdec, ↓reduceIte, add_zero]
        exact ih (trial + 1) rejCnt badL3 badL2 (c' u) (by omega) hrej hinv'
      | some gd =>
        simp only [step, hdec, reduceCtorEq, ↓reduceIte, zero_add]
        by_cases hskip : (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) = true
        · simp only [gdBnd, hskip, ↓reduceIte]
          exact ih (trial + 1) rejCnt badL3 badL2 (c' u) (by omega) hrej hinv'
        · have hnotSkip : ¬ (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) := by
            simpa using hskip
          simp only [gdBnd, hskip, Bool.false_eq_true, ↓reduceIte]
          let kAtt : Sum Nat CompactSig → OracleComp HashSpec (Option CompactSig) := fun res =>
            match res with
            | Sum.inr sig => pure (some sig)
            | Sum.inl failedLayer =>
              let badL3' := if failedLayer = 3 then gd.lf3.val :: badL3 else badL3
              let badL2' := if failedLayer = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2
              let rejCnt' := rejCnt + 1
              if rejCnt' > REJ_CAP then pure none
              else signTryLoopMemo skSeed msg l3Heap r0 fuel (trial + 1) rejCnt' badL3' badL2'
          have hcontFail : ∀ ly c1, ly < D_LAYERS → Sub (c' u) gd.posNat (ly + 1) c1 →
              V zSign (kAtt (Sum.inl ly)) c1 ≤ ENNReal.ofReal (Ujt (rejCnt + 1) : ℝ) := by
            intro ly c1 hly hsub1
            dsimp only [kAtt]
            by_cases hcap : rejCnt + 1 > REJ_CAP
            · rw [if_pos hcap]; simp only [V_pure]; simpa using ENNReal.ofReal_le_ofReal (one_le_Ujt (rejCnt + 1))
            · rw [if_neg hcap]
              exact ih (trial + 1) (rejCnt + 1) _ _ c1 (by omega) (by omega)
                (hinv'.afterReject gd hly hsub1)
          have hcontSucc : ∀ sig c1, V zSign (kAtt (Sum.inr sig)) c1 ≤ 1 := fun _ _ => by simp [kAtt]
          by_cases hdang : dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val) = true
          · simp only [hdang, ↓reduceIte]
            have hfr2 : ∀ ly, 2 ≤ ly → ly < D_LAYERS → ∀ q, covL ly gd.posNat q → c' u q = none := by
              intro ly h2 hly q hq
              have h23 : ly = 2 ∨ ly = 3 := by unfold D_LAYERS at hly; omega
              rcases h23 with rfl | rfl
              · exact hinv'.hL2Fresh gd hnotSkip q hq
              · exact hinv'.hL3Fresh gd (fun h => hnotSkip (by rw [h]; rfl)) q hq
            refine (V_signAttemptM_cont skSeed l3Heap (rAt r0 trial) gd (c' u) 2 hfr2 kAtt
              (Ujt (rejCnt + 1) : ℝ) (Ujt_nonneg _) hcontFail hcontSucc).trans ?_
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb4_2_le (Ujt_nonneg _)) zFr_nonneg)
          · simp only [hdang, Bool.false_eq_true, ↓reduceIte]
            have hnotD : ¬ dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val) := by simpa using hdang
            have hfr0 : ∀ ly, 0 ≤ ly → ly < D_LAYERS → ∀ q, covL ly gd.posNat q → c' u q = none := by
              intro ly _ hly q hq
              have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by unfold D_LAYERS at hly; omega
              rcases hcases with rfl | rfl | rfl | rfl
              · have hneW : q ≠ wireHMsg (rAt r0 trial) msg := by
                  intro heq; have := queryTag_of_covL hq; rw [heq, queryTag_wireHMsg] at this; simp [TAG_H_MSG, TAG_H_WOTS] at this
                dsimp only [c']
                rw [QueryCache.cacheQuery_of_ne _ _ hneW]
                exact hdFr gd hnotSkip hnotD 0 (by decide) q hq
              · have hneW : q ≠ wireHMsg (rAt r0 trial) msg := by
                  intro heq; have := queryTag_of_covL hq; rw [heq, queryTag_wireHMsg] at this; simp [TAG_H_MSG, TAG_H_WOTS] at this
                dsimp only [c']
                rw [QueryCache.cacheQuery_of_ne _ _ hneW]
                exact hdFr gd hnotSkip hnotD 1 (by decide) q hq
              · exact hinv'.hL2Fresh gd hnotSkip q hq
              · exact hinv'.hL3Fresh gd (fun h => hnotSkip (by rw [h]; rfl)) q hq
            refine (V_signAttemptM_cont skSeed l3Heap (rAt r0 trial) gd (c' u) 0 hfr0 kAtt
              (Ujt (rejCnt + 1) : ℝ) (Ujt_nonneg _) hcontFail hcontSucc).trans ?_
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb4_0_le (Ujt_nonneg _)) zFr_nonneg)
    -- Sum `hstepLe` over uniform `u : BitVec 256`
    have hev : expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) step ≤
        failMass (decodeHMsgTarget targetFn) * (ENNReal.ofReal (Ujt rejCnt)) +
        ((HMSG_MULT : ENNReal) / 2 ^ 256) * ∑ gd : GoodDigest, gdBnd gd := by
      refine (expectedValue_mono _ hstepLe).trans ?_
      rw [expectedValue_add]
      refine add_le_add ?_ ?_
      · rw [expectedValue_def, tsum_fintype]
        simp only [probOutput_uniformSample, card_bitVec_any, Nat.cast_pow, Nat.cast_ofNat,
          mul_ite, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, failMass, div_eq_mul_inv]
        ring_nf; exact le_rfl
      · rw [expectedValue_def, tsum_fintype]
        simp only [probOutput_uniformSample, card_bitVec_any, Nat.cast_pow, Nat.cast_ofNat]
        rw [← Finset.mul_sum,
          show (∑ i : BitVec 256, match decodeHMsgTarget targetFn i with | some gd => gdBnd gd | none => 0) =
            HMSG_MULT • ∑ gd : GoodDigest, gdBnd gd from sum_decodeHMsgTarget_eq targetFn htf gdBnd,
          nsmul_eq_mul, div_eq_mul_inv, mul_comm ((2 : ENNReal) ^ 256)⁻¹, mul_assoc]
        ring_nf; exact le_rfl
    -- Bound `∑ gd : GoodDigest, gdBnd gd` by `(card_skip / 416) * U_j + |GD| * HB0 + (card_danger / (416*512*992)) * HB2`!
    let A0 : ENNReal := ENNReal.ofReal (zFr * (a0R + b0R * (Ujt (rejCnt + 1) : ℝ)))
    let A2 : ENNReal := ENNReal.ofReal (zFr * (a2R + b2R * (Ujt (rejCnt + 1) : ℝ)))
    have hsumGd : ∑ gd : GoodDigest, gdBnd gd ≤
        ((Finset.univ.filter fun gd : GoodDigest =>
            badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)).card : ENNReal) * (ENNReal.ofReal (Ujt rejCnt)) +
        (Fintype.card GoodDigest : ENNReal) * A0 +
        ((Finset.univ.filter fun gd : GoodDigest =>
            dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val)).card : ENNReal) * A2 := by
      have hpt : ∀ gd : GoodDigest, gdBnd gd ≤
          (if badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val) then (ENNReal.ofReal (Ujt rejCnt)) else 0) +
          A0 +
          (if dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val) then A2 else 0) := by
        intro gd; unfold gdBnd
        split_ifs
        · exact le_self_add.trans le_self_add
        · simp only [add_zero]; exact le_self_add
        · simp only [zero_add]; exact le_add_self
        · simp only [zero_add, add_zero]; exact le_rfl
      refine (Finset.sum_le_sum fun gd _ => hpt gd).trans ?_
      simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact le_rfl
    -- Convert everything to `ENNReal.ofReal` and close with `levelOK_real hrej20`!
    have hgdCard : ((HMSG_MULT : ENNReal) / 2 ^ 256) * (Fintype.card GoodDigest : ENNReal) =
        ENNReal.ofReal pAccR := by
      rw [card_goodDigest, div_eq_mul_inv, mul_comm ((HMSG_MULT : ENNReal)), mul_assoc,
        ← Nat.cast_mul, mul_comm HMSG_MULT, hmsg_pass_factor, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h256 : (2 : ENNReal) ^ 256 = (2 : ENNReal) ^ 82 * (HMSG_DEN_174 : ENNReal) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
      rw [h256, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), mul_left_comm,
        ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp),
        one_mul, mul_comm, ← div_eq_mul_inv, pAccR, ENNReal.ofReal_div_of_pos (by unfold HMSG_DEN_174; positivity)]
      simp
    have hskipReal : ((HMSG_MULT : ENNReal) / 2 ^ 256) *
        ((Finset.univ.filter fun gd : GoodDigest =>
            badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)).card : ENNReal) ≤
        ENNReal.ofReal (pAccR * ((rejCnt : ℝ) / 416)) := by
      have hc := (card_skip_le badL3 badL2).trans (Nat.mul_le_mul_right _ hinv.hSkipLen)
      have hcE : ((Finset.univ.filter fun gd : GoodDigest =>
            badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)).card : ENNReal) ≤
          ((rejCnt : ENNReal) / 416) * (Fintype.card GoodDigest : ENNReal) := by
        rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        exact_mod_cast hc
      refine (mul_le_mul' le_rfl hcE).trans ?_
      rw [mul_left_comm, hgdCard, ENNReal.ofReal_mul pAccR_nonneg,
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, mul_comm]
    have hdangReal : ((HMSG_MULT : ENNReal) / 2 ^ 256) *
        ((Finset.univ.filter fun gd : GoodDigest =>
            dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val)).card : ENNReal) ≤
        ENNReal.ofReal (pAccR * ((rejCnt : ℝ) / (416 * 512 * 992))) := by
      have hc := (card_danger_le dL1).trans (Nat.mul_le_mul_right _ hdLen)
      have hcE : ((Finset.univ.filter fun gd : GoodDigest =>
            dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val)).card : ENNReal) ≤
          ((rejCnt : ENNReal) / (416 * 512 * 992)) * (Fintype.card GoodDigest : ENNReal) := by
        rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        exact_mod_cast hc
      refine (mul_le_mul' le_rfl hcE).trans ?_
      rw [mul_left_comm, hgdCard, ENNReal.ofReal_mul pAccR_nonneg,
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast,
        show ENNReal.ofReal (416 * 512 * 992 : ℝ) = (416 * 512 * 992 : ENNReal) by norm_num, mul_comm]
    have hfmMsg : failMass (decodeHMsgTarget targetFn) = ENNReal.ofReal fmMsgR := by
      rw [failMass_decodeHMsgTarget targetFn htf, fmMsgR,
        ENNReal.ofReal_div_of_pos (by unfold HMSG_DEN_174; positivity)]
      simp
    calc zSign * expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) step
        ≤ ENNReal.ofReal (baseR signBaseN) * (failMass (decodeHMsgTarget targetFn) * (ENNReal.ofReal (Ujt rejCnt)) +
            ((HMSG_MULT : ENNReal) / 2 ^ 256) * ∑ gd : GoodDigest, gdBnd gd) :=
          mul_le_mul' zSign_base_le hev
      _ ≤ ENNReal.ofReal (baseR signBaseN) * (ENNReal.ofReal fmMsgR * ENNReal.ofReal (Ujt rejCnt : ℝ) +
            (ENNReal.ofReal (pAccR * ((rejCnt : ℝ) / 416)) * ENNReal.ofReal (Ujt rejCnt : ℝ) +
             ENNReal.ofReal pAccR * A0 +
             ENNReal.ofReal (pAccR * ((rejCnt : ℝ) / (416 * 512 * 992))) * A2)) := by
          refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
          · rw [hfmMsg]
          · refine (mul_le_mul' le_rfl hsumGd).trans ?_
            rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hgdCard]
            exact add_le_add (add_le_add (mul_le_mul' hskipReal le_rfl) le_rfl) (mul_le_mul' hdangReal le_rfl)
      _ = ENNReal.ofReal (baseR signBaseN * (fmMsgR * (Ujt rejCnt : ℝ) + pAccR * (
            ((rejCnt : ℝ) / 416) * (Ujt rejCnt : ℝ) +
            zFr * (a0R + b0R * (Ujt (rejCnt + 1) : ℝ)) +
            ((rejCnt : ℝ) / (416 * 512 * 992)) * (zFr * (a2R + b2R * (Ujt (rejCnt + 1) : ℝ)))))) := by
          dsimp only [A0, A2]
          have hU := Ujt_nonneg rejCnt
          have hA0nn : 0 ≤ zFr * (a0R + b0R * (Ujt (rejCnt + 1) : ℝ)) := by
            have := Ujt_nonneg (rejCnt+1); have := zFr_nonneg; have := a0R_nonneg; have := b0R_nonneg; positivity
          have hA2nn : 0 ≤ zFr * (a2R + b2R * (Ujt (rejCnt + 1) : ℝ)) := by
            have := Ujt_nonneg (rejCnt+1); have := zFr_nonneg; have := a2R_nonneg; have := b2R_nonneg; positivity
          rw [← ENNReal.ofReal_mul fmMsgR_nonneg,
            ← ENNReal.ofReal_mul (mul_nonneg pAccR_nonneg (by positivity)),
            ← ENNReal.ofReal_mul pAccR_nonneg,
            ← ENNReal.ofReal_mul (mul_nonneg pAccR_nonneg (by positivity)),
            ← ENNReal.ofReal_add (by have := pAccR_nonneg; positivity) (mul_nonneg pAccR_nonneg hA0nn),
            ← ENNReal.ofReal_add (by have := pAccR_nonneg; positivity) (by have := pAccR_nonneg; positivity),
            ← ENNReal.ofReal_add (by have := fmMsgR_nonneg; positivity) (by have := pAccR_nonneg; positivity),
            ← ENNReal.ofReal_mul (by unfold baseR; positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (Ujt rejCnt : ℝ) := ENNReal.ofReal_le_ofReal (levelOK_real hrej20)

/-- Charge the stopped build exactly once. On exhaustion the continuation
costs zero; on success the salt costs one block, and fixes the message tape.
The loop bound is uniform in the frozen heap, salt and structural cache. -/
theorem V_signIdealWithFuel_pilot (fuel : Nat) (hf : fuel ≤ M_FTS) (sk : SecretKey) (msg : Message) :
    V zSign (signIdealWithFuel fuel sk msg) ∅ ≤ 61640 := by
  unfold signIdealWithFuel withSigningHeap
  rw [V_map]
  let seed := skSeedOf sk
  have hg := V_build_pilot zSign_base_le one_le_zSign (by norm_num [baseR, signBaseN, baseDen])
    (by norm_num [baseR, signBaseN, baseDen, padP, padPD, padPN, padPointN, padPointD])
    signGeo_ok seed false
  have hu1 : 1 ≤ ENNReal.ofReal (Ujt 0) := by simpa using ENNReal.ofReal_le_ofReal (one_le_Ujt 0)
  refine (V_bind_le zSign _ _ ∅ (zSign * ENNReal.ofReal (Ujt 0)) ?_).trans ?_
  · intro x hx
    have hfr0 : ∀ q, 2 ≤ queryTag q → x.2 q = none := fun q hq =>
      roRun_preserves_fresh (onlyQueries_buildL3HeapM seed false) (by omega) ∅ rfl x hx
    cases hp : x.1 with
    | exhausted => simpa using mul_le_mul' one_le_zSign hu1
    | found pair =>
      obtain ⟨heap, out⟩ := pair
      rw [V_query, blocks_wirePrfMsg, pow_one]
      apply mul_le_mul' le_rfl
      apply expectedValue_le_of_support
      intro y hy
      have hfr : ∀ q, 3 ≤ queryTag q → y.2 q = none := by
        intro q hq
        have htag : OnlyQueries (fun r => queryTag r = TAG_PRF_MSG)
            (hQuery (wirePrfMsg (skPrfOf sk) msg)) :=
          (onlyQueries_hQuery _ _).2 (queryTag_wirePrfMsg ..)
        exact roRun_preserves_fresh htag (by change ¬ queryTag q = 2; omega)
          x.2 (hfr0 q (by omega)) y (by rwa [roRun_hQuery])
      have hinv : LoopInv (rOfAns y.1) msg 0 0 [] [] y.2 :=
        ⟨fun s _ _ => hfr _ (by rw [queryTag_wireHMsg]),
         fun _ _ q hq => hfr _ (by rw [queryTag_of_covL hq]; decide),
         fun _ _ q hq => hfr _ (by rw [queryTag_of_covL hq]; decide),
         ⟨[], le_rfl, fun _ _ _ _ _ q hq => hfr _ (by rw [queryTag_of_covL hq]; decide)⟩, le_rfl⟩
      refine (V_bind_le zSign _ (fun v => pure (PadResult.found v)) y.2 1
        (fun _ _ => (V_pure ..).le)).trans ?_
      rw [mul_one]
      exact V_signTryLoopMemo_le seed msg heap (rOfAns y.1) fuel 0 0 [] [] y.2 (by omega) (by decide) hinv
  · calc _ ≤ (zSign^392638 * ENNReal.ofReal (priceR signGeoN)) * (zSign * ENNReal.ofReal (Ujt 0)) :=
               mul_le_mul' hg le_rfl
         _ = zSign^(392638+1) * (ENNReal.ofReal (priceR signGeoN) * ENNReal.ofReal (Ujt 0)) := by
               rw [pow_succ zSign 392638]; ac_rfl
         _ ≤ ENNReal.ofReal zL3r * (ENNReal.ofReal (priceR signGeoN) * ENNReal.ofReal (Ujt 0)) :=
               mul_le_mul' zL3_le le_rfl
         _ ≤ _ := by
               rw [← ENNReal.ofReal_mul (by unfold priceR; positivity), ← ENNReal.ofReal_mul zL3r_nonneg]
               calc _ ≤ ENNReal.ofReal 61640 := ENNReal.ofReal_le_ofReal (by
                        have hd : 0 < (priceDen : ℝ) := by norm_num [priceDen]
                        have hd' : 0 < (potDen : ℝ) := by norm_num [potDen]
                        have h : (signPriceN 392639 : ℝ) * signGeoN * potN 0 <
                            61640 * (priceDen : ℝ)^2 * potDen := by exact_mod_cast signTotal_ok
                        unfold zL3r priceR Ujt
                        simp only [div_mul_div_comm]
                        apply le_of_lt
                        apply (div_lt_iff₀ (mul_pos hd (mul_pos hd hd'))).2
                        simpa only [pow_two, mul_assoc] using h)
                    _ = _ := by simp

theorem V_signIdealWithFuel_le (fuel : Nat) (hf : fuel ≤ M_FTS) (sk : SecretKey) (msg : Message) :
    V zSign (signIdealWithFuel fuel sk msg) ∅ ≤ (2 : ENNReal)^16 :=
  (V_signIdealWithFuel_pilot fuel hf sk msg).trans (by norm_num)

/-- Direct signing includes the charged exhaustion. -/
theorem V_signIdeal_le (sk : SecretKey) (msg : Message) :
    V zSign (signIdeal sk msg) ∅ ≤ (2 : ENNReal)^16 :=
  V_signIdealWithFuel_le M_FTS le_rfl sk msg

end ShrincsGolfCandidate.M167_2832.Budgets
