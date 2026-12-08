-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import Mathlib.Data.Nat.Factorial.Basic

/-!
# `M167_2832` (`S = 2831 B`) Exact Rational & `Nat` Budget Witnesses (`BudgetWitnesses.lean`)

Zero floating-point approximations, kernel-pure (`decide` / `decide +kernel` only).
Matches `Bgs4/BudgetsSignNum.lean`, `Bgs4/Ext2899/Ext12/MaxForm2899Closure.lean` §7, and `ShrincsGolfCandidate.M167_2832.Params`.

Covers:
1. All 11 `WaveDKernel.Tag` `tagCost` exact `Nat` inequalities (`≤ c_max = 0.7664671 · 2^-127`).
2. `M_PR = 209076912225` (`prT = [80000, 200, 18, 2]`, factorial-free Stirling witnesses for large `k`, `Pr[|S| < M_PR] ≤ 2^-160`).
3. `CapReduce2899` (`REJ_CAP = 19`, `q_att^20 · 2^40 ≤ 2^-135`).
4. Accepted layer range and baseline signing witnesses. The pilot uses the finer prices and retry potential below.
5. Stopped top-search moments for both programs, `5024 · 2322 ≤ 4121 · 2831`, and exact integer `SMALL` packing (`+0.794 b` slack).
-/

namespace ShrincsGolfCandidate.M167_2832.BudgetWitnesses

abbrev S_BYTES_CERT : Nat := 2831
abbrev BUDGET_KEYGEN_CERT : Nat := 395263
abbrev BUDGET_SIGN_CERT : Nat := 3744996
abbrev KEYGEN_COMPS_CERT : Nat := 392639
abbrev VERIFY_COMPS_CERT : Nat := 2322
abbrev ZR_NUM : Nat := 80000237
abbrev ZR_DEN : Nat := 80000000

/-! ### 1. Exact `WaveDKernel.Tag` `tagCost` Witnesses (`≤ c_max = 1/M_a + 1/M_a²`) -/

/-- `.fHt (step >= 1)`: `1 / 221981075296080950774935779066817544192 ≤ c_max` (0.7664671 · 2^-127). -/
theorem tagCost_fHt_ge1_le : (1 : Nat) * 49275597789604360567748583998219254487912698399964137123053475347849872932864 ≤ 221981075296080950774935779066817544193 * 221981075296080950774935779066817544192 := by decide
/-- `.fHt (step = 0)`: `369 / 82008050427946169694673280391056138960896 ≤ c_max` (0.7655602 · 2^-127). -/
theorem tagCost_fHt_0_le : (369 : Nat) * 49275597789604360567748583998219254487912698399964137123053475347849872932864 ≤ 221981075296080950774935779066817544193 * 82008050427946169694673280391056138960896 := by decide
/-- `.wotsLeaf`: `221981075296080950774935779066817544193 / 49275597789604360567748583998219254487912698399964137123053475347849872932864 ≤ c_max` (0.7664671 · 2^-127). -/
theorem tagCost_wotsLeaf_le : (221981075296080950774935779066817544193 : Nat) * 49275597789604360567748583998219254487912698399964137123053475347849872932864 ≤ 221981075296080950774935779066817544193 * 49275597789604360567748583998219254487912698399964137123053475347849872932864 := by decide
/-- `.hHt`: `221981075296080950774935779066817544193 / 49275597789604360567748583998219254487912698399964137123053475347849872932864 ≤ c_max` (0.7664671 · 2^-127). -/
theorem tagCost_hHt_le : (221981075296080950774935779066817544193 : Nat) * 49275597789604360567748583998219254487912698399964137123053475347849872932864 ≤ 221981075296080950774935779066817544193 * 49275597789604360567748583998219254487912698399964137123053475347849872932864 := by decide
/-- `.topRoot (L3_top disclosed)`: `1 / 340282366920938463463374607431768211456 ≤ c_max` (0.5000000 · 2^-127). -/
theorem tagCost_topRoot_le : (1 : Nat) * 49275597789604360567748583998219254487912698399964137123053475347849872932864 ≤ 221981075296080950774935779066817544193 * 340282366920938463463374607431768211456 := by decide
/-- `.bgsGuard (s = 0 step-1)`: `369 / 82008050427946169694673280391056138960896 ≤ c_max` (0.7655602 · 2^-127). -/
theorem tagCost_bgsGuard0_le : (369 : Nat) * 49275597789604360567748583998219254487912698399964137123053475347849872932864 ≤ 221981075296080950774935779066817544193 * 82008050427946169694673280391056138960896 := by decide
/-- `.bgsGuard (s >= 1)`: `1 / 221981075296080950774935779066817544192 ≤ c_max` (0.7664671 · 2^-127). -/
theorem tagCost_bgsGuard_le : (1 : Nat) * 49275597789604360567748583998219254487912698399964137123053475347849872932864 ≤ 221981075296080950774935779066817544193 * 221981075296080950774935779066817544192 := by decide
/-- `.bgsLeaf`: `1 / 221981075296080950774935779066817544192 ≤ c_max` (0.7664671 · 2^-127). -/
theorem tagCost_bgsLeaf_le : (1 : Nat) * 49275597789604360567748583998219254487912698399964137123053475347849872932864 ≤ 221981075296080950774935779066817544193 * 221981075296080950774935779066817544192 := by decide
/-- `.bgsNode`: `1 / 221981075296080950774935779066817544192 ≤ c_max` (0.7664671 · 2^-127). -/
theorem tagCost_bgsNode_le : (1 : Nat) * 49275597789604360567748583998219254487912698399964137123053475347849872932864 ≤ 221981075296080950774935779066817544193 * 221981075296080950774935779066817544192 := by decide
/-- `.bgsMerkle`: `221981075296080950774935779066817544193 / 49275597789604360567748583998219254487912698399964137123053475347849872932864 ≤ c_max` (0.7664671 · 2^-127). -/
theorem tagCost_bgsMerkle_le : (221981075296080950774935779066817544193 : Nat) * 49275597789604360567748583998219254487912698399964137123053475347849872932864 ≤ 221981075296080950774935779066817544193 * 49275597789604360567748583998219254487912698399964137123053475347849872932864 := by decide
/-- `.hWots (K_HIT_144)`: `521628527002125853217430722226109284353 / 115792089237316195423570985008687907853269984665640564039457584007913129639936 ≤ c_max` (0.7664642 · 2^-127). -/
theorem tagCost_hWots_le : (521628527002125853217430722226109284353 : Nat) * 49275597789604360567748583998219254487912698399964137123053475347849872932864 ≤ 221981075296080950774935779066817544193 * 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by decide

/-! ### 2. Exact `M_PR` Loss & 4-Layer Tail Witnesses (`Pr[|S| < M_PR] ≤ 2^-160`) -/

theorem mpr_loss_ok :
    209597759488 - (1 * (80000 - 1) + 992 * (200 - 1) + 984064 * (18 - 1) + 503840768 * (2 - 1)) ≥ 209076912225 := by decide

/-- Layer `0` (`n=209597759488`, `k=80000`, `b=23`, actual `2^-18904.29 ≤ 2^-164`):
    factorial-free Stirling ratio witness `(3/1 · n / (k·2^b)) ≤ 15/16`, `(15/16)^11 ≤ 1/2`, `⌊k/m⌋ = 7272 ≥ 164`! -/
theorem prTailRatio_0 :
    3 * 209597759488 * 16 ≤ 1 * 15 * 80000 * 2 ^ 23 ∧
    15 ^ 11 * 2 ≤ 16 ^ 11 ∧
    164 ≤ 80000 / 11 := by decide +kernel
/-- Layer `1` (`n=211288064`, `k=200`, `b=23`, actual `2^-314.45 ≤ 2^-164`):
    factorial-free Stirling ratio witness `(3/1 · n / (k·2^b)) ≤ 1/2`, `(1/2)^1 ≤ 1/2`, `⌊k/m⌋ = 200 ≥ 164`! -/
theorem prTailRatio_1 :
    3 * 211288064 * 2 ≤ 1 * 1 * 200 * 2 ^ 23 ∧
    1 ^ 1 * 2 ≤ 2 ^ 1 ∧
    164 ≤ 200 / 1 := by decide +kernel
/-- Layer `2` (`n=212992`, `k=18`, `b=30`, actual `2^-273.90 ≤ 2^-164`): direct `tail_num`. -/
theorem prTailNat_2 : 212992 ^ 18 * 2 ^ 164 ≤ Nat.factorial 18 * 2 ^ (30 * 18) := by decide +kernel
/-- Layer `3` (`n=416`, `k=2`, `b=92`, actual `2^-167.60 ≤ 2^-161`): direct `tail_num`. -/
theorem prTailNat_3 : 416 ^ 2 * 2 ^ 161 ≤ Nat.factorial 2 * 2 ^ (92 * 2) := by decide +kernel

/-- Combined 4-layer exponent sum: `3 · 2^-164 + 2^-161 = 11/16 · 2^-160 ≤ 2^-160`. -/
theorem mpr_sum4_le : 3 * 2 ^ 0 + 2 ^ 3 ≤ 2 ^ 4 := by decide

/-! ### 3. Exact `CapReduce2899` & Completeness Witness (`REJ_CAP = 19`) -/

theorem cap_reduce_union_ok :
    1185203306735838691329 ^ 20 * 2 ^ (40 + 135) ≤ 4951760157141521099596496896 ^ 20 := by decide +kernel

/-! ### 4. Exact `BudgetsSignNum.lean` `zSign_pow_le`, `hSf`, & `hbR(0)` Witnesses (`SIGN_MGF ≤ 3,744,996`) -/

/-- `1 + t_ub + t_ub² ≤ zrR = 80000237 / 80000000` where `t_ub = 16 · 693147181 / (3744996 · 10^9)`. -/
theorem zrR_exp_bound_ok :
    let tN := 16 * 693147181
    let tD := BUDGET_SIGN_CERT * 1000000000
    (tD * tD + tN * tD + tN * tN) * ZR_DEN ≤ ZR_NUM * tD * tD := by decide +kernel

abbrev zL3Pre_N : Nat := 392638
abbrev zL3Pre_IP : Nat := 1
abbrev zL3Pre_FA : Nat := 174
abbrev zL3Pre_SN : Nat := 40044819
abbrev zL3Pre_SD : Nat := 25000000
theorem zL3Pre_pow_ok :
    16 * zL3Pre_N * 256 ≤ (256 * zL3Pre_IP + zL3Pre_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zL3Pre_FA * zL3Pre_SD ^ 256 ≤ zL3Pre_SN ^ 256 := by decide +kernel
abbrev zFr_N : Nat := 573471
abbrev zFr_IP : Nat := 2
abbrev zFr_FA : Nat := 116
abbrev zFr_SN : Nat := 136900243
abbrev zFr_SD : Nat := 100000000
theorem zFr_pow_ok :
    16 * zFr_N * 256 ≤ (256 * zFr_IP + zFr_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zFr_FA * zFr_SD ^ 256 ≤ zFr_SN ^ 256 := by decide +kernel
abbrev zTr0_N : Nat := 934718
abbrev zTr0_IP : Nat := 3
abbrev zTr0_FA : Nat := 255
abbrev zTr0_SN : Nat := 49864803
abbrev zTr0_SD : Nat := 25000000
theorem zTr0_pow_ok :
    16 * zTr0_N * 256 ≤ (256 * zTr0_IP + zTr0_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr0_FA * zTr0_SD ^ 256 ≤ zTr0_SN ^ 256 := by decide +kernel
abbrev zRr0_N : Nat := 835543
abbrev zRr0_IP : Nat := 3
abbrev zRr0_FA : Nat := 146
abbrev zRr0_SN : Nat := 148484517
abbrev zRr0_SD : Nat := 100000000
theorem zRr0_pow_ok :
    16 * zRr0_N * 256 ≤ (256 * zRr0_IP + zRr0_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr0_FA * zRr0_SD ^ 256 ≤ zRr0_SN ^ 256 := by decide +kernel
abbrev zTr1_N : Nat := 934718
abbrev zTr1_IP : Nat := 3
abbrev zTr1_FA : Nat := 255
abbrev zTr1_SN : Nat := 49864803
abbrev zTr1_SD : Nat := 25000000
theorem zTr1_pow_ok :
    16 * zTr1_N * 256 ≤ (256 * zTr1_IP + zTr1_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr1_FA * zTr1_SD ^ 256 ≤ zTr1_SN ^ 256 := by decide +kernel
abbrev zRr1_N : Nat := 835543
abbrev zRr1_IP : Nat := 3
abbrev zRr1_FA : Nat := 146
abbrev zRr1_SN : Nat := 148484517
abbrev zRr1_SD : Nat := 100000000
theorem zRr1_pow_ok :
    16 * zRr1_N * 256 ≤ (256 * zRr1_IP + zRr1_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr1_FA * zRr1_SD ^ 256 ≤ zRr1_SN ^ 256 := by decide +kernel
abbrev zTr2_N : Nat := 579070
abbrev zTr2_IP : Nat := 2
abbrev zTr2_FA : Nat := 122
abbrev zTr2_SN : Nat := 69571219
abbrev zTr2_SD : Nat := 50000000
theorem zTr2_pow_ok :
    16 * zTr2_N * 256 ≤ (256 * zTr2_IP + zTr2_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr2_FA * zTr2_SD ^ 256 ≤ zTr2_SN ^ 256 := by decide +kernel
abbrev zRr2_N : Nat := 816602
abbrev zRr2_IP : Nat := 3
abbrev zRr2_FA : Nat := 126
abbrev zRr2_SN : Nat := 87911
abbrev zRr2_SD : Nat := 62500
theorem zRr2_pow_ok :
    16 * zRr2_N * 256 ≤ (256 * zRr2_IP + zRr2_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr2_FA * zRr2_SD ^ 256 ≤ zRr2_SN ^ 256 := by decide +kernel
abbrev zTr3_N : Nat := 517
abbrev zTr3_IP : Nat := 0
abbrev zTr3_FA : Nat := 1
abbrev zTr3_SN : Nat := 12533891
abbrev zTr3_SD : Nat := 12500000
theorem zTr3_pow_ok :
    16 * zTr3_N * 256 ≤ (256 * zTr3_IP + zTr3_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr3_FA * zTr3_SD ^ 256 ≤ zTr3_SN ^ 256 := by decide +kernel
abbrev zRr3_N : Nat := 3342171
abbrev zRr3_IP : Nat := 14
abbrev zRr3_FA : Nat := 72
abbrev zRr3_SN : Nat := 474706
abbrev zRr3_SD : Nat := 390625
theorem zRr3_pow_ok :
    16 * zRr3_N * 256 ≤ (256 * zRr3_IP + zRr3_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr3_FA * zRr3_SD ^ 256 ≤ zRr3_SN ^ 256 := by decide +kernel

abbrev SR0_NUM : Nat := 11838047
abbrev SR0_DEN : Nat := 10000000
theorem hSf_layer_0 :
    ZR_NUM * (106375089022763812458719285147860503571 * SR0_DEN + (5575186299632655785383929568162090376495104 - 106375089022763812458719285147860503571) * SR0_NUM) ≤
      ZR_DEN * 5575186299632655785383929568162090376495104 * SR0_NUM := by decide +kernel
theorem ht_range_exp_layer_0 :
    2 * 23 * 6931471808 * 5575186299632655785383929568162090376495104 * 5575186299632655785383929568162090376495104 ≤
      (2 * 106375089022763812458719285147860503571 * 5575186299632655785383929568162090376495104 + 106375089022763812458719285147860503571 * 106375089022763812458719285147860503571) * 835543 * 10000000000 := by decide +kernel
abbrev SR1_NUM : Nat := 11838047
abbrev SR1_DEN : Nat := 10000000
theorem hSf_layer_1 :
    ZR_NUM * (106375089022763812458719285147860503571 * SR1_DEN + (5575186299632655785383929568162090376495104 - 106375089022763812458719285147860503571) * SR1_NUM) ≤
      ZR_DEN * 5575186299632655785383929568162090376495104 * SR1_NUM := by decide +kernel
theorem ht_range_exp_layer_1 :
    2 * 23 * 6931471808 * 5575186299632655785383929568162090376495104 * 5575186299632655785383929568162090376495104 ≤
      (2 * 106375089022763812458719285147860503571 * 5575186299632655785383929568162090376495104 + 106375089022763812458719285147860503571 * 106375089022763812458719285147860503571) * 835543 * 10000000000 := by decide +kernel
abbrev SR2_NUM : Nat := 11316561
abbrev SR2_DEN : Nat := 10000000
theorem hSf_layer_2 :
    ZR_NUM * (141967892795651663808216723349667030433 * SR2_DEN + (5575186299632655785383929568162090376495104 - 141967892795651663808216723349667030433) * SR2_NUM) ≤
      ZR_DEN * 5575186299632655785383929568162090376495104 * SR2_NUM := by decide +kernel
theorem ht_range_exp_layer_2 :
    2 * 30 * 6931471808 * 5575186299632655785383929568162090376495104 * 5575186299632655785383929568162090376495104 ≤
      (2 * 141967892795651663808216723349667030433 * 5575186299632655785383929568162090376495104 + 141967892795651663808216723349667030433 * 141967892795651663808216723349667030433) * 816602 * 10000000000 := by decide +kernel
abbrev SR3_NUM : Nat := 11838047
abbrev SR3_DEN : Nat := 10000000
theorem hSf_layer_3 :
    ZR_NUM * (106375089022763812458719285147860503571 * SR3_DEN + (5575186299632655785383929568162090376495104 - 106375089022763812458719285147860503571) * SR3_NUM) ≤
      ZR_DEN * 5575186299632655785383929568162090376495104 * SR3_NUM := by decide +kernel
theorem ht_range_exp_layer_3 :
    2 * 92 * 6931471808 * 5575186299632655785383929568162090376495104 * 5575186299632655785383929568162090376495104 ≤
      (2 * 106375089022763812458719285147860503571 * 5575186299632655785383929568162090376495104 + 106375089022763812458719285147860503571 * 106375089022763812458719285147860503571) * 3342171 * 10000000000 := by decide +kernel

abbrev SF_FTS_NUM : Nat := 13288328
abbrev SF_FTS_DEN : Nat := 10000000

theorem hSf_fts :
    ZR_NUM * (286662935559423219107743574261731624603271484375 * SF_FTS_DEN + (23945242826029513411849172299223580994042798784118784 - 286662935559423219107743574261731624603271484375) * SF_FTS_NUM) ≤
      ZR_DEN * 23945242826029513411849172299223580994042798784118784 * SF_FTS_NUM := by decide +kernel

/-- Rational upper bounds on exact `hbR 0 4 x = a0 + b0 · x` (scaled by `10^12`). -/
abbrev A0_UB_1E12 : Nat := 2667708182342156
abbrev B0_UB_1E12 : Nat := 31904324

theorem hbR0_a0_le : 40705996434664240310371193503941556856526499471779003120783 * 10 ^ 12 ≤ A0_UB_1E12 * 15258789062500000000000000000000000000000000000000000000 := by decide +kernel
theorem hbR0_b0_le : 229894880829298948550420540841143811864252102004920167376538434387 * 10 ^ 12 ≤ B0_UB_1E12 * 7205759403792793600000000000000000000000000000000000000000000000000000 := by decide +kernel

/-- Exact final `SIGN_MGF ≤ 3,744,996` (`zL3Pre · zFr · Sf_fts · a0 / (1 - zFr · Sf_fts · b0) ≤ 2^16`). -/
theorem sign_mgf_total_le :
    6073083270716130375879575977810972683 * 119209289550781250000 ≤ 7810686263774582847941997 * 97656250000000000000000000000000 := by decide +kernel

/-! ### 5. Exact `KEYGEN`, `VERIFY`, & `SMALL` Integer Packing Witnesses -/

theorem keygen_le_budget : KEYGEN_COMPS_CERT ≤ BUDGET_KEYGEN_CERT := by decide
theorem verify_le_budget : VERIFY_COMPS_CERT * 5024 ≤ 4121 * S_BYTES_CERT := by decide

abbrev SMALL_PROD_CERT : Nat := 62348082568345856376304288637743492890468462770108317104773416451263452503853836466452212040971955666212499960912371024612227364967685628762152649445335554925316685091401446336431722959249236034504764133625359449662207558098892562522078631940948048822889972663263806812213267208302852941451125379634299351712183232103204366920205964347855273564545991657526575423165260608119246737026522896761349724319747673299990684672
theorem small_packing_ok : SMALL_PROD_CERT ≤ 2 ^ (8 * 174) := by decide +kernel

/-! ### Pilot: the stopped two-join search and the finer signing potential

`padPointN / padPointD = 1 / (167 * 2^120) + 2^-184`. A nonzero
candidate hits with probability at least (1 - 32769 * padPointN / padPointD) / 256.
The zero candidate reuses the ordinary heap. Failure pays for the last attempted pair.
The power checks keep only 72 decimal places at each squaring; their direction
is proved in BudgetsInfra. No certificate constructs a multi-million digit power. -/

abbrev padPointD : Nat := 167 * 2 ^ 184
abbrev padPointN : Nat := 2 ^ 64 + 167
abbrev padPN : Nat := padPointD - 32769 * padPointN
abbrev padPD : Nat := 256 * padPointD
abbrev fpUnit : Nat := 10 ^ 72

def roundedPow (upper : Bool) (a : Nat) : Nat → Nat → Nat
  | 0, _ => fpUnit
  | k + 1, n =>
    if n = 0 then fpUnit else
      let r := roundedPow upper a k (n / 2)
      r * r * (if n % 2 = 0 then fpUnit else a) / (fpUnit * fpUnit) +
        (if upper then 1 else 0)

abbrev baseDen : Nat := 10 ^ 18
abbrev keyBaseN : Nat := 1000028058559687914
abbrev signBaseN : Nat := 1000002961384020264
abbrev scaledBase (a : Nat) : Nat := a * 10 ^ 54
abbrev priceDen : Nat := 10 ^ 12
abbrev keyFixedN : Nat := 60884278109000000
abbrev keyGeoN : Nat := 1014574750000
abbrev signGeoN : Nat := 1001518525000

/-- Cross-multiplied fixed point for G = p u / (1 - (1-p)u), u = z². -/
def geoOK (z g : Nat) : Prop :=
  z^2 * ((padPD - padPN) * g + padPN * priceDen) ≤ baseDen^2 * padPD * g

theorem keyBase_ok : fpUnit * 2^16 ≤ roundedPow false (scaledBase keyBaseN) 24 395263 := by decide +kernel
theorem signBase_ok : fpUnit * 2^16 ≤ roundedPow false (scaledBase signBaseN) 24 3744996 := by decide +kernel
theorem keyFixed_ok :
    roundedPow true (scaledBase keyBaseN) 24 392639 * priceDen ≤ keyFixedN * fpUnit := by decide +kernel
theorem keyGeo_ok : geoOK keyBaseN keyGeoN := by unfold geoOK; decide +kernel
theorem signGeo_ok : geoOK signBaseN signGeoN := by unfold geoOK; decide +kernel
theorem keyTotal_ok : keyFixedN * keyGeoN < 61772 * priceDen^2 := by decide +kernel

/-- A simple dyadic bound for 32767 nonzero misses. Even 257 candidates
per expected hit suffice. Split the exponent into 184 groups of 178. -/
theorem padTail_ok :
    padPD ≤ 257 * padPN ∧ 2 * 256 ^ 178 ≤ 257 ^ 178 ∧ 178 * 184 ≤ 32767 := by decide +kernel

/-- Outward prices (units of 10^-12) for the unmodified signing ledger. -/
def signPriceN : Nat → Nat
  | 0 => 1000000000000
  | 517 => 1001532205902
  | 941 => 1002790544579
  | 1130 => 1003351964298
  | 392639 => 3198727705309
  | 573470 => 5464444007544
  | 579070 => 5555820436119
  | 816602 => 11226404328359
  | 835543 => 11874105546457
  | 934718 => 15927622244190
  | 3342171 => 19879357034148723
  | _ => 0

def signPriceOK (n : Nat) : Bool := decide
  (roundedPow true (scaledBase signBaseN) 24 n * priceDen ≤ signPriceN n * fpUnit)

theorem signPrices_ok :
    [0, 517, 941, 1130, 392639, 573470, 579070, 816602, 835543, 934718, 3342171].all signPriceOK =
      true := by decide +kernel

abbrev pilotSf0 : Nat := 1183722723573
abbrev pilotSf2 : Nat := 1131599910862
abbrev pilotA0 : Nat := 2649463085039023
abbrev pilotB0 : Nat := 31910707
abbrev pilotA2 : Nat := 266599734983108440
abbrev pilotB2 : Nat := 2263879620111736
abbrev potDen : Nat := 1000000

/-- Backward recurrence from U₂₀ = 1, rounded up to a millionth. -/
def potN : Nat → Nat
  | 0 => 19240721587
  | 1 => 19303907160
  | 2 => 19367509069
  | 3 => 19431531444
  | 4 => 19495978467
  | 5 => 19560854379
  | 6 => 19626163475
  | 7 => 19691910109
  | 8 => 19758098693
  | 9 => 19824733698
  | 10 => 19891819657
  | 11 => 19959361163
  | 12 => 20027362873
  | 13 => 20095829506
  | 14 => 20164765848
  | 15 => 20234176748
  | 16 => 20304067125
  | 17 => 20374441858
  | 18 => 20445241436
  | 19 => 20479191660
  | _ => potDen

theorem signTotal_ok : signPriceN 392639 * signGeoN * potN 0 < 61640 * priceDen^2 * potDen := by
  decide +kernel

end ShrincsGolfCandidate.M167_2832.BudgetWitnesses
