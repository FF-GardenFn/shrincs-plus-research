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

@[simp] theorem cast_fracQ (a b : Nat) : (fracQ a b : ℝ) = (a : ℝ) / b := sorry

@[simp] theorem cast_gridQ (a b i : Nat) :
    (gridQ a b i : ℝ) = (a : ℝ) / b * 2^i := sorry

end PadRow

open PadRow

theorem padAtom_eq : padAtom = (ATOM_NUM : ℝ) / ATOM_DEN := sorry

theorem padHit_top_eq : padHit 2 161 = (TOP_HIT_NUM : ℝ) / TOP_HIT_DEN := sorry

theorem padHit_lower_eq : padHit 4 256 = (LOWER_HIT_NUM : ℝ) / LOWER_HIT_DEN := sorry

theorem padHit_top_bounds : (1 : ℝ)/162 < padHit 2 161 ∧ padHit 2 161 < 1/161 := sorry

theorem padHit_lower_bounds : (1 : ℝ)/257 < padHit 4 256 ∧ padHit 4 256 < 1/256 := sorry

theorem pad_sites :
    (padJoins 3, padMod 3) = (2,161) ∧ (padJoins 0, padMod 0) = (4,256) ∧
    (padJoins 1, padMod 1) = (4,256) := sorry

theorem padFactor_top_denom_pos : 0 < 1 - (1-padHit 2 161)*Z^2 := sorry

theorem padFactor_lower_denom_pos : 0 < 1 - (1-padHit 4 256)*Z^4 := sorry

theorem padFactor_key_denom_pos : 0 < 1 - (1-padHit 2 161)*Zk^2 := sorry

/-- At the fixed point: pay for the first nonzero trial even when trial zero could win. -/
theorem padFactor_step {p z : ℝ} {c : Nat} (hd : 0 < 1 - (1-p)*z^c) :
    z^c * (p + (1-p)*padFactor p z c) = padFactor p z c := sorry

theorem padFactor_top_eq : padFactor (padHit 2 161) Z 2 = (TOP_G_NUM : ℝ)/TOP_G_DEN := sorry

theorem padFactor_lower_eq :
    padFactor (padHit 4 256) Z 4 = (LOWER_G_NUM : ℝ)/LOWER_G_DEN := sorry

theorem padFactor_key_eq : padFactor (padHit 2 161) Zk 2 = (KEY_G_NUM : ℝ)/KEY_G_DEN := sorry

theorem padFactor_top_bounds :
    1 ≤ padFactor (padHit 2 161) Z 2 ∧ padFactor (padHit 2 161) Z 2 ≤ 1000954476722/10^12 := sorry

theorem padFactor_lower_bounds :
    1 ≤ padFactor (padHit 4 256) Z 4 ∧ padFactor (padHit 4 256) Z 4 ≤ 1003041674880/10^12 := sorry

theorem one_le_padFactor_key : 1 ≤ padFactor (padHit 2 161) Zk 2 := sorry

namespace PadRow

/-! Directed binary powering (the pilot BudgetsInfra argument). Each square is
followed by a division back to a fixed grid. The proof is by induction on the
number of bits, before any concrete exponent is supplied. -/
private noncomputable def fpVal (n : Nat) : ℝ := (n : ℝ) / fpUnit

private theorem div_round (a d : Nat) (hd : 0 < d) :
    ((a / d : Nat) : ℝ) ≤ (a : ℝ) / d ∧ (a : ℝ) / d ≤ ((a / d + 1 : Nat) : ℝ) := sorry

private theorem fp_round (x b : Nat) :
    fpVal (x*x*b / (fpUnit*fpUnit)) ≤ fpVal x ^ 2 * fpVal b ∧
    fpVal x ^ 2 * fpVal b ≤ fpVal (x*x*b / (fpUnit*fpUnit) + 1) := sorry

private theorem roundedPow_bounds (a : Nat) : ∀ k n, n < 2^k →
    fpVal (roundedPow false a k n) ≤ fpVal a ^ n ∧
    fpVal a ^ n ≤ fpVal (roundedPow true a k n) := sorry

private theorem base_of_check (b k a : Nat) (hb : 0 < b) (hk : b < 2^k)
    (hc : fpUnit * 2^16 ≤ roundedPow false a k b) :
    (2 : ENNReal)^((16 : ℝ)/b) ≤ ENNReal.ofReal (fpVal a) := sorry

private theorem upper_of_check {k n a v d : Nat} (hn : n < 2^k) (hd : 0 < d)
    (hc : roundedPow true a k n * d ≤ v * fpUnit) :
    fpVal a ^ n ≤ (v : ℝ)/d := sorry

private theorem zk_fp : fpVal ZK_FP = Zk := sorry

private theorem zs_fp : fpVal ZR_FP = Z := sorry

theorem signBase_le : signBase ≤ ENNReal.ofReal Z := sorry

end PadRow

theorem zKeygen_le : zKeygen ≤ ENNReal.ofReal Zk := sorry

theorem one_le_zKeygen : 1 ≤ zKeygen := sorry

/-- Charge the ordinary build and at most the final pk block; valid even on exhaustion. -/
theorem key_fixed_price : zKeygen^392639 ≤ ENNReal.ofReal ((KEY_FIXED_NUM : ℝ)/KEY_FIXED_DEN) := sorry

private theorem top_miss_nonneg : 0 ≤ 1 - padHit 2 161 := sorry
private theorem lower_miss_nonneg : 0 ≤ 1 - padHit 4 256 := sorry

theorem padTail_top_le :
    (1 - padHit 2 161)^(PAD_TRIALS-1) ≤ (TOP_FAIL_NUM : ℝ)/TOP_FAIL_DEN := sorry

theorem padTail_lower_le :
    (1 - padHit 4 256)^(PAD_TRIALS-1) ≤ (LOWER_FAIL_NUM : ℝ)/LOWER_FAIL_DEN := sorry

theorem padTail_top_lt : (1 - padHit 2 161)^(PAD_TRIALS-1) < (1/2 : ℝ)^294 := sorry

theorem reachable_lower_trees :
    htN 1 * htN 2 * htN 3 = TREES_L0 ∧ htN 2 * htN 3 = TREES_L1 := sorry

theorem epsPad_primary_eq :
    epsPad = (1 - padHit 2 161)^(PAD_TRIALS-1) +
      ((TREES_L0 + TREES_L1 : Nat) : ℝ) * (1 - padHit 4 256)^(PAD_TRIALS-1) := sorry

theorem epsPad_nonneg : 0 ≤ epsPad := sorry

theorem epsPad_le_json : epsPad ≤ (PAD_UNION_NUM : ℝ)/PAD_UNION_DEN := sorry

theorem epsPad_lt : epsPad < (776553/1000000 : ℝ)*(1/2 : ℝ)^157 := sorry

theorem epsPad_lt_pow : epsPad < (1/2 : ℝ)^157 := sorry

theorem completeness_le_json :
    epsPad + 4*(1/2 : ℝ)^299 + (1/2 : ℝ)^150 + (1/2 : ℝ)^146 ≤
      (COMPLETE_NUM : ℝ)/COMPLETE_DEN := sorry

theorem completeness_union_lt_scaled :
    epsPad + 4*(1/2 : ℝ)^299 + (1/2 : ℝ)^150 + (1/2 : ℝ)^146 <
      (531440/1000000 : ℝ)*(1/2 : ℝ)^145 := sorry

theorem completeness_union_lt :
    epsPad + 4*(1/2 : ℝ)^299 + (1/2 : ℝ)^150 + (1/2 : ℝ)^146 < (1/2 : ℝ)^145 := sorry

namespace PadRow

/-! The live 1024th-root comparison. Kept independent of Scheme so BUD-A can
build before BudgetsInfra; its base is definitionally Budgets.zSign. -/
theorem signBase_eq_ofReal : signBase = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN)) := sorry

theorem sign_grid_le (n ip fa : Nat) (sn sd : Nat) (hsd : 0 < sd)
    (hexp : 16 * n * 1024 ≤ (1024 * ip + fa) * BUDGET_SIGN)
    (hroot : 2 ^ fa * sd ^ 1024 ≤ sn ^ 1024) :
    signBase ^ n ≤ ENNReal.ofReal (((sn : ℝ) / (sd : ℝ)) * 2 ^ ip) := sorry

def dirtyQ : ℚ := gridQ zDirty_SN zDirty_SD zDirty_IP

theorem dirty_blocks : padJoins 0 * (PAD_TRIALS-1) = 131068 := sorry

theorem dirty_price_eq : (dirtyQ : ℝ) = 1474828167/1000000000 := sorry

theorem dirty_price_le :
    signBase^(padJoins 0 * (PAD_TRIALS-1)) ≤ ENNReal.ofReal (dirtyQ : ℝ) := sorry

theorem one_le_signBase : 1 ≤ signBase := sorry

/-- Stop at the actual nonzero count. This inequality is the replacement on a layer-0 replay. -/
theorem dirty_price_of_le {t : Nat} (ht : t ≤ PAD_TRIALS-1) :
    signBase^(padJoins 0 * t) ≤ ENNReal.ofReal (dirtyQ : ℝ) := sorry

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

theorem sib_price_le {l : Nat} (hl : l < 4) : signBase^(sibBlocks l) ≤ ENNReal.ofReal (sibQ l : ℝ) := sorry

theorem tree_price_le {l : Nat} (hl : l < 4) :
    signBase^(sibBlocks l + treeBlocks l) ≤ ENNReal.ofReal (zTrQ l : ℝ) := sorry

theorem wotsHit_of_fibre (l c : Nat) (hc : c < htCarryT l) :
    fracQ ((Finset.univ.filter (fun a : BitVec 256 => (WotsCode.decodeHWotsTarget l c a).isSome)).card)
      (2^256) = wotsHitQ l := sorry

theorem wots_geo_step {l : Nat} (hl : l < 4) :
    fracQ ZR_NUM ZR_DEN * (wotsHitQ l + (1-wotsHitQ l)*srQ l) ≤ srQ l := sorry

theorem wots_cap_exp {l : Nat} (hl : l < 4) :
    let n := K_HIT_144 * N_HTX l
    let d := 2^144
    2 * htPrBits l * 6931471808 * d * d ≤
      (2*n*d + n*n) * htMaxCtr l * 10000000000 := sorry

theorem counter_price_le {l : Nat} (hl : l < 4) :
    signBase^(htMaxCtr l) ≤ ENNReal.ofReal (zRrQ l : ℝ) := sorry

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

theorem cast_gQ (h l : Nat) : (gQ h l : ℝ) = g h l := sorry

theorem danger_pad_prices :
    g 2 0 = (dirtyQ : ℝ) ∧ g 2 1 = padFactor (padHit 4 256) Z 4 := sorry

noncomputable def hbRec (h l : Nat) (next x : ℝ) : ℝ :=
  (counterQ h l : ℝ) * (zTrQ l : ℝ) * g h l * next + (missQ h l : ℝ)*x

theorem hbRec_fresh {h l : Nat} (hl : h ≤ l) (next x : ℝ) :
    hbRec h l next x = (srQ l : ℝ) * (zTrQ l : ℝ) * g h l * next +
      (sibQ l : ℝ) * (zRrQ l : ℝ) * (1/2 : ℝ)^(htPrBits l) * x := sorry

theorem hbRec_dirty {h l : Nat} (hl : ¬ h ≤ l) (next x : ℝ) :
    hbRec h l next x = (zRrQ l : ℝ) * (zTrQ l : ℝ) * g h l * next +
      (sibQ l : ℝ) * (zRrQ l : ℝ) * x := sorry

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
    atX (affStep h l ab) x = hbRec h l (atX ab x) x := sorry

theorem hb4_eq (h : Nat) (x : ℝ) : hb4 h x = atX (affineQ h) x := sorry

theorem affine_fresh_exact :
    (affineQ 0).1 = fracQ A0_EXACT_NUM A0_EXACT_DEN ∧
    (affineQ 0).2 = fracQ B0_EXACT_NUM B0_EXACT_DEN := sorry

theorem affine_danger_exact :
    (affineQ 2).1 = fracQ A2_EXACT_NUM A2_EXACT_DEN ∧
    (affineQ 2).2 = fracQ B2_EXACT_NUM B2_EXACT_DEN := sorry

noncomputable def a0R : ℝ := (A0_NUM : ℝ)/A0_DEN
noncomputable def b0R : ℝ := (B0_NUM : ℝ)/B0_DEN
noncomputable def a2R : ℝ := A2_NUM
noncomputable def b2R : ℝ := B2_NUM

private theorem frac_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a*d ≤ c*b) :
    (a : ℝ)/b ≤ (c : ℝ)/d := sorry

theorem hb4_0_le {X : ℝ} (hX : 0 ≤ X) : hb4 0 X ≤ a0R + b0R*X := sorry

theorem hb4_2_le {X : ℝ} (hX : 0 ≤ X) : hb4 2 X ≤ a2R + b2R*X := sorry

/-! Retry check in the argument order used by BudgetsSign.levelOK_real. -/
noncomputable def zFr : ℝ := (zFr_SN : ℝ)/zFr_SD * 2^zFr_IP
noncomputable def fmMsgR : ℝ :=
  ((HMSG_DEN_174_CERT - HMSG_PASS_174_CERT : Nat) : ℝ) / HMSG_DEN_174_CERT
noncomputable def pAccR : ℝ := (HMSG_PASS_174_CERT : ℝ)/HMSG_DEN_174_CERT

theorem fmMsgR_eq : fmMsgR = 1 - pAccR := sorry

theorem one_le_Ujt (j : Nat) : 1 ≤ Ujt j := sorry

noncomputable def retryExpr (j : Nat) (u v : ℝ) : ℝ :=
  Z * (fmMsgR*u + pAccR * ((j:ℝ)/416*u +
    zFr*(a0R + b0R*v) + (j:ℝ)/(416*512*992)*(zFr*(a2R + b2R*v))))

noncomputable def retry (j : Nat) (v : ℝ) : ℝ := retryExpr j (Ujt j : ℝ) v

/-- Clear the denominators once, with symbolic j, current u and successor v. -/
private theorem retry_clear (j u v : Nat) :
    retryExpr j (u : ℝ) (v : ℝ) = (retryNum j u v : ℝ)/(retryDen : ℝ) := sorry

theorem retry_le_Ujt {j : Nat} (hj : j < 20) : retry j (Ujt (j+1) : ℝ) ≤ (Ujt j : ℝ) := sorry

theorem levelOK_real {j : Nat} (hj : j < 20) :
    Z * (fmMsgR * (Ujt j : ℝ) + pAccR * (
      ((j : ℝ)/416) * (Ujt j : ℝ) +
      zFr * (a0R + b0R * (Ujt (j+1) : ℝ)) +
      ((j : ℝ)/(416*512*992)) * (zFr * (a2R + b2R * (Ujt (j+1) : ℝ))))) ≤ (Ujt j : ℝ) := sorry

theorem Ujt_terminal : Ujt 20 = 1 := sorry

/-! Products outside the retry loop. There is one salt block and one top search. -/
noncomputable def zL3r : ℝ := ((zL3Pre_SN : ℝ)/zL3Pre_SD * 2^zL3Pre_IP) * Z

theorem sign_prefix_price_le : signBase^(392638+1) ≤ ENNReal.ofReal zL3r := sorry

theorem bgs_price_le : signBase^573214 ≤ ENNReal.ofReal zFr := sorry

theorem sign_prefix_eq : zL3r = (SIGN_PREFIX_NUM : ℝ)/SIGN_PREFIX_DEN := sorry

theorem sign_product_eq :
    zL3r * padFactor (padHit 2 161) Z 2 * (Ujt 0 : ℝ) = (SIGN_TOTAL_NUM : ℝ)/SIGN_TOTAL_DEN := sorry

theorem sign_product_le :
    zL3r * padFactor (padHit 2 161) Z 2 * (Ujt 0 : ℝ) ≤ 65189516609/1000000 := sorry

theorem sign_product_lt :
    zL3r * padFactor (padHit 2 161) Z 2 * (Ujt 0 : ℝ) < 65536 := sorry

theorem key_product_eq :
    ((KEY_FIXED_NUM : ℝ)/KEY_FIXED_DEN) * padFactor (padHit 2 161) Zk 2 =
      (KEY_TOTAL_NUM : ℝ)/KEY_TOTAL_DEN := sorry

theorem key_product_le :
    ((KEY_FIXED_NUM : ℝ)/KEY_FIXED_DEN) * padFactor (padHit 2 161) Zk 2 ≤ 61439350445/1000000 := sorry

theorem key_product_lt :
    ((KEY_FIXED_NUM : ℝ)/KEY_FIXED_DEN) * padFactor (padHit 2 161) Zk 2 < 65536 := sorry

/-- ENNReal wrappers with the left association of the live V_bind_le proof. -/
theorem sign_prefix_factor_U0_le :
    signBase^(392638+1) * ENNReal.ofReal (padFactor (padHit 2 161) Z 2) *
      ENNReal.ofReal (Ujt 0 : ℝ) ≤ (2 : ENNReal)^16 := sorry

theorem key_fixed_factor_le :
    zKeygen^392639 * ENNReal.ofReal (padFactor (padHit 2 161) Zk 2) ≤ (2 : ENNReal)^16 := sorry

/-- The compact header uses the high digit of the shortened quotient. Compute it
from the semantic radix before the staged Wide conversion. -/
theorem compact_top_radix :
    (MERKLE_RADIX-1) / (HMSG_T_MSG * padMod 3 * 2^96) + 1 = 111 := sorry

theorem small_product_params :
    htMaxCtr 0 * htMaxCtr 1 * htMaxCtr 2 * htMaxCtr 3 *
      ((MERKLE_RADIX-1) / (HMSG_T_MSG * padMod 3 * 2^96) + 1) *
      htAuth0HiRadix 0 * htAuth0HiRadix 1 * htAuth0HiRadix 2 * htAuth0HiRadix 3 *
      64 * HI_1^5 * HI_A^166 = SMALL_PROD_CERT := sorry

end PadRow
end Budgets
end ShrincsGolfCandidate.M167_2832
