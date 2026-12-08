-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import Mathlib.Data.Nat.Factorial.Basic

/-!
<<<<<<< ours
# `M167_2832` (`S = 2831 B`) Exact Rational & `Nat` Budget Witnesses (`BudgetWitnesses.lean`)
||||||| base
# `M167_2832` (`S = 2832 B`) Exact Rational & `Nat` Budget Witnesses (`BudgetWitnesses.lean`)
=======
# `M167_2832` (`S = 2825 B`) Exact Rational & `Nat` Budget Witnesses (`BudgetWitnesses.lean`)
>>>>>>> theirs

Zero floating-point approximations, kernel-pure (`decide` / `decide +kernel` only).
Matches `ShrincsGolfCandidate.M167_2832.Params` (`S = 2,825 B`, `R_BITS = 96`, `HI_A = 136`,
`HI_1 = 146`, `V = [419, 419, 471, 419]`, `HMSG_T_MSG = 128,500`).

Covers:
1. All 11 `WaveDKernel.Tag` `tagCost` exact `Nat` inequalities (`≤ c_max = 1/M_a + 1/M_a²`).
2. `M_PR = 209076912225` (`prT = [80000, 200, 18, 2]`, factorial-free Stirling witnesses for large `k`, `Pr[|S| < M_PR] ≤ 2^-160`).
<<<<<<< ours
3. `CapReduce2899` (`REJ_CAP = 19`, `q_att^20 · 2^40 ≤ 2^-135`).
4. Accepted layer range and baseline signing witnesses. The pilot uses the finer prices and retry potential below.
5. Stopped top-search moments for both programs, `5024 · 2322 ≤ 4121 · 2831`, and exact integer `SMALL` packing (`+0.794 b` slack).
||||||| base
3. `CapReduce2899` (`REJ_CAP = 19`, `q_att^20 · 2^40 ≤ 2^-135`).
4. Exact `BudgetsSignNum.lean` `zSign_pow_le`, `hSf_all`, `ht_range_fail`, `hbR(0)` (`SIGN_MGF = 3727369.3 ≤ 3744996`).
5. Exact `KEYGEN = 392639 ≤ 395263`, `5024 · 2322 ≤ 4121 · 2832`, and exact integer `SMALL` packing (`+0.794 b` slack).
=======
3. `CapReduce` (`REJ_CAP = 19`, `q_att^20 · 2^40 ≤ 2^-135`).
4. Exact `BudgetsSign` `zSign_pow_le`, `hSf_all`, `ht_range_fail`, `hbR(0)` (`zL3 · U0 ≤ 64401.13 ≤ 65536 = 2^16`).
5. Exact `KEYGEN = 392639 ≤ 395263`, `5024 · 2317 ≤ 4121 · 2825`, and exact integer `SMALL167` packing.
>>>>>>> theirs
-/

namespace ShrincsGolfCandidate.M167_2832.BudgetWitnesses

<<<<<<< ours
abbrev S_BYTES_CERT : Nat := 2831
||||||| base
abbrev S_BYTES_CERT : Nat := 2832
=======
abbrev S_BYTES_CERT : Nat := 2825
>>>>>>> theirs
abbrev BUDGET_KEYGEN_CERT : Nat := 395263
abbrev BUDGET_SIGN_CERT : Nat := 3744996
abbrev KEYGEN_COMPS_CERT : Nat := 392639
abbrev VERIFY_COMPS_CERT : Nat := 2317
abbrev ZR_NUM : Nat := 10000029614
abbrev ZR_DEN : Nat := 10000000000

/-! ### 1. Exact `WaveDKernel.Tag` `tagCost` Witnesses (`≤ c_max = 1/M_a + 1/M_a²`, `HI_A = 136`, `HI_1 = 146`) -/

/-- `.fHt (step >= 1)`: `1 / M_a ≤ c_max`. -/
theorem tagCost_fHt_ge1_le : (1 : Nat) * 32679603310140996559972670573741020868745142156611448249417228299108295376896 ≤ 180775007426748558714917760198126862337 * 180775007426748558714917760198126862336 := by decide
/-- `.fHt (step = 0)`: `137 / (73 · 2^128) ≤ c_max`. -/
theorem tagCost_fHt_0_le : (137 : Nat) * 32679603310140996559972670573741020868745142156611448249417228299108295376896 ≤ 180775007426748558714917760198126862337 * 24840612785228507832826346342519079436288 := by decide
/-- `.wotsLeaf`: `(M_a + 1) / M_a² ≤ c_max`. -/
theorem tagCost_wotsLeaf_le : (180775007426748558714917760198126862337 : Nat) * 32679603310140996559972670573741020868745142156611448249417228299108295376896 ≤ 180775007426748558714917760198126862337 * 32679603310140996559972670573741020868745142156611448249417228299108295376896 := by decide
/-- `.hHt`: `(M_a + 1) / M_a² ≤ c_max`. -/
theorem tagCost_hHt_le : (180775007426748558714917760198126862337 : Nat) * 32679603310140996559972670573741020868745142156611448249417228299108295376896 ≤ 180775007426748558714917760198126862337 * 32679603310140996559972670573741020868745142156611448249417228299108295376896 := by decide
/-- `.topRoot (L3_top disclosed)`: `1 / 2^128 ≤ c_max`. -/
theorem tagCost_topRoot_le : (1 : Nat) * 32679603310140996559972670573741020868745142156611448249417228299108295376896 ≤ 180775007426748558714917760198126862337 * 340282366920938463463374607431768211456 := by decide
/-- `.bgsGuard (s = 0 step-1)`: `137 / (73 · 2^128) ≤ c_max`. -/
theorem tagCost_bgsGuard0_le : (137 : Nat) * 32679603310140996559972670573741020868745142156611448249417228299108295376896 ≤ 180775007426748558714917760198126862337 * 24840612785228507832826346342519079436288 := by decide
/-- `.bgsGuard (s >= 1)`: `1 / M_a ≤ c_max`. -/
theorem tagCost_bgsGuard_le : (1 : Nat) * 32679603310140996559972670573741020868745142156611448249417228299108295376896 ≤ 180775007426748558714917760198126862337 * 180775007426748558714917760198126862336 := by decide
/-- `.bgsLeaf`: `1 / M_a ≤ c_max`. -/
theorem tagCost_bgsLeaf_le : (1 : Nat) * 32679603310140996559972670573741020868745142156611448249417228299108295376896 ≤ 180775007426748558714917760198126862337 * 180775007426748558714917760198126862336 := by decide
/-- `.bgsNode`: `1 / M_a ≤ c_max`. -/
theorem tagCost_bgsNode_le : (1 : Nat) * 32679603310140996559972670573741020868745142156611448249417228299108295376896 ≤ 180775007426748558714917760198126862337 * 180775007426748558714917760198126862336 := by decide
/-- `.bgsMerkle`: `(M_a + 1) / M_a² ≤ c_max`. -/
theorem tagCost_bgsMerkle_le : (180775007426748558714917760198126862337 : Nat) * 32679603310140996559972670573741020868745142156611448249417228299108295376896 ≤ 180775007426748558714917760198126862337 * 32679603310140996559972670573741020868745142156611448249417228299108295376896 := by decide
/-- `.hWots (K_HIT_144 = 123361)`: `K_HIT_144 / 2^144 + 1 / 2^256 ≤ c_max`. -/
theorem tagCost_hWots_le : (640526932765714871083150557668920262657 : Nat) * 32679603310140996559972670573741020868745142156611448249417228299108295376896 ≤ 180775007426748558714917760198126862337 * 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by decide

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

/-! ### 3. Exact `CapReduce` & Completeness Witness (`REJ_CAP = 19`) -/

theorem cap_reduce_union_ok :
    1185203306735838691329 ^ 20 * 2 ^ (40 + 135) ≤ 4951760157141521099596496896 ^ 20 := by decide +kernel

/-! ### 4. Exact `BudgetsSign` `zSign_pow_le`, `hSf`, & `hbR(0)` Witnesses (`SIGN_MGF ≤ 3,744,996`) -/

/-- `1 + t_ub + t_ub² ≤ zrR = 10000029614 / 10000000000` where `t_ub = 16 · 693147181 / (3744996 · 10^9)`. -/
theorem zrR_exp_bound_ok :
    let tN := 16 * 693147181
    let tD := BUDGET_SIGN_CERT * 1000000000
    (tD * tD + tN * tD + tN * tN) * ZR_DEN ≤ ZR_NUM * tD * tD := by decide +kernel

abbrev zL3Pre_N : Nat := 392638
abbrev zL3Pre_IP : Nat := 1
abbrev zL3Pre_FA : Nat := 694
abbrev zL3Pre_SN : Nat := 1599625711
abbrev zL3Pre_SD : Nat := 1000000000
theorem zL3Pre_pow_ok :
    16 * zL3Pre_N * 1024 ≤ (1024 * zL3Pre_IP + zL3Pre_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zL3Pre_FA * zL3Pre_SD ^ 1024 ≤ zL3Pre_SN ^ 1024 := by decide +kernel
abbrev zFr_N : Nat := 573214
abbrev zFr_IP : Nat := 2
abbrev zFr_FA : Nat := 460
abbrev zFr_SN : Nat := 1365300718
abbrev zFr_SD : Nat := 1000000000
theorem zFr_pow_ok :
    16 * zFr_N * 1024 ≤ (1024 * zFr_IP + zFr_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zFr_FA * zFr_SD ^ 1024 ≤ zFr_SN ^ 1024 := by decide +kernel
abbrev zTr0_N : Nat := 934718
abbrev zTr0_IP : Nat := 3
abbrev zTr0_FA : Nat := 1018
abbrev zTr0_SN : Nat := 1991893655
abbrev zTr0_SD : Nat := 1000000000
theorem zTr0_pow_ok :
    16 * zTr0_N * 1024 ≤ (1024 * zTr0_IP + zTr0_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr0_FA * zTr0_SD ^ 1024 ≤ zTr0_SN ^ 1024 := by decide +kernel
abbrev zRr0_N : Nat := 672396
abbrev zRr0_IP : Nat := 2
abbrev zRr0_FA : Nat := 894
abbrev zRr0_SN : Nat := 1831526881
abbrev zRr0_SD : Nat := 1000000000
theorem zRr0_pow_ok :
    16 * zRr0_N * 1024 ≤ (1024 * zRr0_IP + zRr0_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr0_FA * zRr0_SD ^ 1024 ≤ zRr0_SN ^ 1024 := by decide +kernel
abbrev zTr1_N : Nat := 934718
abbrev zTr1_IP : Nat := 3
abbrev zTr1_FA : Nat := 1018
abbrev zTr1_SN : Nat := 1991893655
abbrev zTr1_SD : Nat := 1000000000
theorem zTr1_pow_ok :
    16 * zTr1_N * 1024 ≤ (1024 * zTr1_IP + zTr1_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr1_FA * zTr1_SD ^ 1024 ≤ zTr1_SN ^ 1024 := by decide +kernel
abbrev zRr1_N : Nat := 672396
abbrev zRr1_IP : Nat := 2
abbrev zRr1_FA : Nat := 894
abbrev zRr1_SN : Nat := 1831526881
abbrev zRr1_SD : Nat := 1000000000
theorem zRr1_pow_ok :
    16 * zRr1_N * 1024 ≤ (1024 * zRr1_IP + zRr1_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr1_FA * zRr1_SD ^ 1024 ≤ zRr1_SN ^ 1024 := by decide +kernel
abbrev zTr2_N : Nat := 568318
abbrev zTr2_IP : Nat := 2
abbrev zTr2_FA : Nat := 439
abbrev zTr2_SN : Nat := 1346030348
abbrev zTr2_SD : Nat := 1000000000
theorem zTr2_pow_ok :
    16 * zTr2_N * 1024 ≤ (1024 * zTr2_IP + zTr2_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr2_FA * zTr2_SD ^ 1024 ≤ zTr2_SN ^ 1024 := by decide +kernel
abbrev zRr2_N : Nat := 733984
abbrev zRr2_IP : Nat := 3
abbrev zRr2_FA : Nat := 140
abbrev zRr2_SN : Nat := 1099401803
abbrev zRr2_SD : Nat := 1000000000
theorem zRr2_pow_ok :
    16 * zRr2_N * 1024 ≤ (1024 * zRr2_IP + zRr2_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr2_FA * zRr2_SD ^ 1024 ≤ zRr2_SN ^ 1024 := by decide +kernel
abbrev zTr3_N : Nat := 516
abbrev zTr3_IP : Nat := 0
abbrev zTr3_FA : Nat := 3
abbrev zTr3_SN : Nat := 1002032768
abbrev zTr3_SD : Nat := 1000000000
theorem zTr3_pow_ok :
    16 * zTr3_N * 1024 ≤ (1024 * zTr3_IP + zTr3_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr3_FA * zTr3_SD ^ 1024 ≤ zTr3_SN ^ 1024 := by decide +kernel
abbrev zRr3_N : Nat := 2689581
abbrev zRr3_IP : Nat := 11
abbrev zRr3_FA : Nat := 503
abbrev zRr3_SN : Nat := 1405624203
abbrev zRr3_SD : Nat := 1000000000
theorem zRr3_pow_ok :
    16 * zRr3_N * 1024 ≤ (1024 * zRr3_IP + zRr3_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr3_FA * zRr3_SD ^ 1024 ≤ zRr3_SN ^ 1024 := by decide +kernel

abbrev SR0_NUM : Nat := 11427303
abbrev SR0_DEN : Nat := 10000000
theorem hSf_layer_0 :
    ZR_NUM * (8261576786500946353158461269095228655 * SR0_DEN + (348449143727040986586495598010130648530944 - 8261576786500946353158461269095228655) * SR0_NUM) ≤
      ZR_DEN * 348449143727040986586495598010130648530944 * SR0_NUM := by decide +kernel
theorem ht_range_exp_layer_0 :
    2 * 23 * 6931471808 * 348449143727040986586495598010130648530944 * 348449143727040986586495598010130648530944 ≤
      (2 * 8261576786500946353158461269095228655 * 348449143727040986586495598010130648530944 + 8261576786500946353158461269095228655 * 8261576786500946353158461269095228655) * 672396 * 10000000000 := by decide +kernel
abbrev SR1_NUM : Nat := 11427303
abbrev SR1_DEN : Nat := 10000000
theorem hSf_layer_1 :
    ZR_NUM * (8261576786500946353158461269095228655 * SR1_DEN + (348449143727040986586495598010130648530944 - 8261576786500946353158461269095228655) * SR1_NUM) ≤
      ZR_DEN * 348449143727040986586495598010130648530944 * SR1_NUM := by decide +kernel
theorem ht_range_exp_layer_1 :
    2 * 23 * 6931471808 * 348449143727040986586495598010130648530944 * 348449143727040986586495598010130648530944 ≤
      (2 * 8261576786500946353158461269095228655 * 348449143727040986586495598010130648530944 + 8261576786500946353158461269095228655 * 8261576786500946353158461269095228655) * 672396 * 10000000000 := by decide +kernel
abbrev SR2_NUM : Nat := 11167323
abbrev SR2_DEN : Nat := 10000000
theorem hSf_layer_2 :
    ZR_NUM * (631791018210472820069946366683366332859 * SR2_DEN + (22300745198530623141535718272648361505980416 - 631791018210472820069946366683366332859) * SR2_NUM) ≤
      ZR_DEN * 22300745198530623141535718272648361505980416 * SR2_NUM := by decide +kernel
theorem ht_range_exp_layer_2 :
    2 * 30 * 6931471808 * 22300745198530623141535718272648361505980416 * 22300745198530623141535718272648361505980416 ≤
      (2 * 631791018210472820069946366683366332859 * 22300745198530623141535718272648361505980416 + 631791018210472820069946366683366332859 * 631791018210472820069946366683366332859) * 733984 * 10000000000 := by decide +kernel
abbrev SR3_NUM : Nat := 11427303
abbrev SR3_DEN : Nat := 10000000
theorem hSf_layer_3 :
    ZR_NUM * (8261576786500946353158461269095228655 * SR3_DEN + (348449143727040986586495598010130648530944 - 8261576786500946353158461269095228655) * SR3_NUM) ≤
      ZR_DEN * 348449143727040986586495598010130648530944 * SR3_NUM := by decide +kernel
theorem ht_range_exp_layer_3 :
    2 * 92 * 6931471808 * 348449143727040986586495598010130648530944 * 348449143727040986586495598010130648530944 ≤
      (2 * 8261576786500946353158461269095228655 * 348449143727040986586495598010130648530944 + 8261576786500946353158461269095228655 * 8261576786500946353158461269095228655) * 2689581 * 10000000000 := by decide +kernel

abbrev SF_FTS_NUM : Nat := 16143062
abbrev SF_FTS_DEN : Nat := 10000000

theorem hSf_fts :
    ZR_NUM * (186344290532972713410935843688803092197076992000 * SF_FTS_DEN + (23945242826029513411849172299223580994042798784118784 - 186344290532972713410935843688803092197076992000) * SF_FTS_NUM) ≤
      ZR_DEN * 23945242826029513411849172299223580994042798784118784 * SF_FTS_NUM := by decide +kernel

/-- Rational upper bounds on exact `hbR 0 4 x = a0 + b0 · x` (scaled by `10^12`). -/
abbrev A0_UB_1E12 : Nat := 2282912910435592
abbrev B0_UB_1E12 : Nat := 19558873

theorem hbR0_a0_le : 6966897309678929985181967194114585551627452377009188039677907 * 10 ^ 12 ≤ A0_UB_1E12 * 3051757812500000000000000000000000000000000000000000000000 := by decide +kernel
theorem hbR0_b0_le : 1847283278270093691778254903221246962871811976134649892581917704056532147 * 10 ^ 12 ≤ B0_UB_1E12 * 94447329657392904273920000000000000000000000000000000000000000000000000000000 := by decide +kernel

/-- Exact final `SIGN_MGF ≤ 3,744,996` (`zL3Pre · zFr · Sf_fts · a0 / (1 - zFr · Sf_fts · b0) ≤ 2^16`). -/
theorem sign_mgf_total_le :
    2515196819482471842988829077488980133331 ≤ 65536 * 39055764372116657888109492687500000 := by decide +kernel

/-! ### 5. Exact `KEYGEN`, `VERIFY`, & `SMALL167` Integer Packing Witnesses -/

theorem keygen_le_budget : KEYGEN_COMPS_CERT ≤ BUDGET_KEYGEN_CERT := by decide
theorem verify_le_budget : VERIFY_COMPS_CERT * 5024 ≤ 4121 * S_BYTES_CERT := by decide

abbrev SMALL_PROD_CERT : Nat := 940265821325039633580874942451999097782936534089865079696142924856010736192853153361475162808066920525706665081444682012509271049465701664304552818803111679781712642225123177862577465625041326429664285261017458175936721914977412844347118530485955840884109849140751155938990308544665589662113970747323970190707966125624043890456042330119619232639916841257924382983657207648625099610605167732428405473280
theorem small_packing_ok : SMALL_PROD_CERT ≤ 2 ^ (8 * 167) := by decide +kernel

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
