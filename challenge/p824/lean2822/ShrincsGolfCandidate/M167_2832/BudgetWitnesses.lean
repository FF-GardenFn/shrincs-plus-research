import Mathlib.Data.Nat.Factorial.Basic

/-!
# M167_2832: natural-number budget certificates for the 2,822-byte row

The four WOTS sums are 418, 418, 471, 418. Long signing prices use the live
1/1024-bit root witnesses. For keygen and pad exhaustion only *rounded*
intermediates are squared; no check evaluates a 32767th or 395263rd power.
The real interpretations and the four-layer affine calculation are in BudgetsPad.
-/

namespace ShrincsGolfCandidate.M167_2832.BudgetWitnesses

abbrev S_BYTES_CERT : Nat := 2822
abbrev BUDGET_KEYGEN_CERT : Nat := 395263
abbrev BUDGET_SIGN_CERT : Nat := 3744996
abbrev KEYGEN_COMPS_CERT : Nat := 392639
abbrev VERIFY_COMPS_CERT : Nat := 2314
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
    2 ^ zL3Pre_FA * zL3Pre_SD ^ 1024 ≤ zL3Pre_SN ^ 1024 := ⟨by decide +kernel, by decide +kernel⟩

abbrev zFr_N : Nat := 573214
abbrev zFr_IP : Nat := 2
abbrev zFr_FA : Nat := 460
abbrev zFr_SN : Nat := 1365300718
abbrev zFr_SD : Nat := 1000000000
theorem zFr_pow_ok :
    16 * zFr_N * 1024 ≤ (1024 * zFr_IP + zFr_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zFr_FA * zFr_SD ^ 1024 ≤ zFr_SN ^ 1024 := ⟨by decide +kernel, by decide +kernel⟩

abbrev zTr0_N : Nat := 934718
abbrev zTr0_IP : Nat := 3
abbrev zTr0_FA : Nat := 1018
abbrev zTr0_SN : Nat := 1991893655
abbrev zTr0_SD : Nat := 1000000000
theorem zTr0_pow_ok :
    16 * zTr0_N * 1024 ≤ (1024 * zTr0_IP + zTr0_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr0_FA * zTr0_SD ^ 1024 ≤ zTr0_SN ^ 1024 := ⟨by decide +kernel, by decide +kernel⟩

abbrev zRr0_N : Nat := 680443
abbrev zRr0_IP : Nat := 2
abbrev zRr0_FA : Nat := 929
abbrev zRr0_SN : Nat := 1875436691
abbrev zRr0_SD : Nat := 1000000000
theorem zRr0_pow_ok :
    16 * zRr0_N * 1024 ≤ (1024 * zRr0_IP + zRr0_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr0_FA * zRr0_SD ^ 1024 ≤ zRr0_SN ^ 1024 := ⟨by decide +kernel, by decide +kernel⟩

abbrev zTr1_N : Nat := 934718
abbrev zTr1_IP : Nat := 3
abbrev zTr1_FA : Nat := 1018
abbrev zTr1_SN : Nat := 1991893655
abbrev zTr1_SD : Nat := 1000000000
theorem zTr1_pow_ok :
    16 * zTr1_N * 1024 ≤ (1024 * zTr1_IP + zTr1_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr1_FA * zTr1_SD ^ 1024 ≤ zTr1_SN ^ 1024 := ⟨by decide +kernel, by decide +kernel⟩

abbrev zRr1_N : Nat := 680443
abbrev zRr1_IP : Nat := 2
abbrev zRr1_FA : Nat := 929
abbrev zRr1_SN : Nat := 1875436691
abbrev zRr1_SD : Nat := 1000000000
theorem zRr1_pow_ok :
    16 * zRr1_N * 1024 ≤ (1024 * zRr1_IP + zRr1_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr1_FA * zRr1_SD ^ 1024 ≤ zRr1_SN ^ 1024 := ⟨by decide +kernel, by decide +kernel⟩

abbrev zTr2_N : Nat := 568318
abbrev zTr2_IP : Nat := 2
abbrev zTr2_FA : Nat := 439
abbrev zTr2_SN : Nat := 1346030348
abbrev zTr2_SD : Nat := 1000000000
theorem zTr2_pow_ok :
    16 * zTr2_N * 1024 ≤ (1024 * zTr2_IP + zTr2_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr2_FA * zTr2_SD ^ 1024 ≤ zTr2_SN ^ 1024 := ⟨by decide +kernel, by decide +kernel⟩

abbrev zRr2_N : Nat := 733984
abbrev zRr2_IP : Nat := 3
abbrev zRr2_FA : Nat := 140
abbrev zRr2_SN : Nat := 1099401803
abbrev zRr2_SD : Nat := 1000000000
theorem zRr2_pow_ok :
    16 * zRr2_N * 1024 ≤ (1024 * zRr2_IP + zRr2_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr2_FA * zRr2_SD ^ 1024 ≤ zRr2_SN ^ 1024 := ⟨by decide +kernel, by decide +kernel⟩

abbrev zTr3_N : Nat := 517
abbrev zTr3_IP : Nat := 0
abbrev zTr3_FA : Nat := 3
abbrev zTr3_SN : Nat := 1002032768
abbrev zTr3_SD : Nat := 1000000000
theorem zTr3_pow_ok :
    16 * zTr3_N * 1024 ≤ (1024 * zTr3_IP + zTr3_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr3_FA * zTr3_SD ^ 1024 ≤ zTr3_SN ^ 1024 := ⟨by decide +kernel, by decide +kernel⟩

abbrev zRr3_N : Nat := 2721772
abbrev zRr3_IP : Nat := 11
abbrev zRr3_FA : Nat := 644
abbrev zRr3_SN : Nat := 1546392184
abbrev zRr3_SD : Nat := 1000000000
theorem zRr3_pow_ok :
    16 * zRr3_N * 1024 ≤ (1024 * zRr3_IP + zRr3_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr3_FA * zRr3_SD ^ 1024 ≤ zRr3_SN ^ 1024 := ⟨by decide +kernel, by decide +kernel⟩

abbrev zDirty_N : Nat := 131068
abbrev zDirty_IP : Nat := 0
abbrev zDirty_FA : Nat := 574
abbrev zDirty_SN : Nat := 1474828167
abbrev zDirty_SD : Nat := 1000000000
theorem zDirty_pow_ok :
    16 * zDirty_N * 1024 ≤ (1024 * zDirty_IP + zDirty_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zDirty_FA * zDirty_SD ^ 1024 ≤ zDirty_SN ^ 1024 := ⟨by decide +kernel, by decide +kernel⟩

abbrev zSib_N : Nat := 1109
abbrev zSib_IP : Nat := 0
abbrev zSib_FA : Nat := 5
abbrev zSib_SN : Nat := 5017
abbrev zSib_SD : Nat := 5000
theorem zSib_pow_ok :
    16 * zSib_N * 1024 ≤ (1024 * zSib_IP + zSib_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zSib_FA * zSib_SD ^ 1024 ≤ zSib_SN ^ 1024 := ⟨by decide +kernel, by decide +kernel⟩

abbrev SR0_NUM : Nat := 11446857
abbrev SR0_DEN : Nat := 10000000
abbrev WOTS0_NUM : Nat := 261243800779143689528778438317477644901
abbrev WOTS0_DEN : Nat := 11150372599265311570767859136324180752990208
theorem hSf_layer_0 :
    ZR_NUM * (WOTS0_NUM * SR0_DEN + (WOTS0_DEN - WOTS0_NUM) * SR0_NUM) ≤
      ZR_DEN * WOTS0_DEN * SR0_NUM := by decide +kernel
theorem ht_range_exp_layer_0 :
    2 * 23 * 6931471808 * WOTS0_DEN * WOTS0_DEN ≤
      (2 * WOTS0_NUM * WOTS0_DEN + WOTS0_NUM * WOTS0_NUM) * zRr0_N * 10000000000 := by decide +kernel

abbrev SR1_NUM : Nat := 11446857
abbrev SR1_DEN : Nat := 10000000
abbrev WOTS1_NUM : Nat := 261243800779143689528778438317477644901
abbrev WOTS1_DEN : Nat := 11150372599265311570767859136324180752990208
theorem hSf_layer_1 :
    ZR_NUM * (WOTS1_NUM * SR1_DEN + (WOTS1_DEN - WOTS1_NUM) * SR1_NUM) ≤
      ZR_DEN * WOTS1_DEN * SR1_NUM := by decide +kernel
theorem ht_range_exp_layer_1 :
    2 * 23 * 6931471808 * WOTS1_DEN * WOTS1_DEN ≤
      (2 * WOTS1_NUM * WOTS1_DEN + WOTS1_NUM * WOTS1_NUM) * zRr1_N * 10000000000 := by decide +kernel

abbrev SR2_NUM : Nat := 11167323
abbrev SR2_DEN : Nat := 10000000
abbrev WOTS2_NUM : Nat := 631791018210472820069946366683366332859
abbrev WOTS2_DEN : Nat := 22300745198530623141535718272648361505980416
theorem hSf_layer_2 :
    ZR_NUM * (WOTS2_NUM * SR2_DEN + (WOTS2_DEN - WOTS2_NUM) * SR2_NUM) ≤
      ZR_DEN * WOTS2_DEN * SR2_NUM := by decide +kernel
theorem ht_range_exp_layer_2 :
    2 * 30 * 6931471808 * WOTS2_DEN * WOTS2_DEN ≤
      (2 * WOTS2_NUM * WOTS2_DEN + WOTS2_NUM * WOTS2_NUM) * zRr2_N * 10000000000 := by decide +kernel

abbrev SR3_NUM : Nat := 11446857
abbrev SR3_DEN : Nat := 10000000
abbrev WOTS3_NUM : Nat := 261243800779143689528778438317477644901
abbrev WOTS3_DEN : Nat := 11150372599265311570767859136324180752990208
theorem hSf_layer_3 :
    ZR_NUM * (WOTS3_NUM * SR3_DEN + (WOTS3_DEN - WOTS3_NUM) * SR3_NUM) ≤
      ZR_DEN * WOTS3_DEN * SR3_NUM := by decide +kernel
theorem ht_range_exp_layer_3 :
    2 * 92 * 6931471808 * WOTS3_DEN * WOTS3_DEN ≤
      (2 * WOTS3_NUM * WOTS3_DEN + WOTS3_NUM * WOTS3_NUM) * zRr3_N * 10000000000 := by decide +kernel

abbrev HMSG_PASS_174_CERT : Nat := 186344290532972713410935843688803092197076992000
abbrev HMSG_DEN_174_CERT : Nat := 2 ^ 174
abbrev SF_FTS_NUM : Nat := 16143062
abbrev SF_FTS_DEN : Nat := 10000000
theorem hSf_fts :
    ZR_NUM * (HMSG_PASS_174_CERT * SF_FTS_DEN +
      (HMSG_DEN_174_CERT - HMSG_PASS_174_CERT) * SF_FTS_NUM) ≤
      ZR_DEN * HMSG_DEN_174_CERT * SF_FTS_NUM := by decide +kernel

/-! ### Pad hits, geometric factors and power certificates -/

abbrev ATOM_NUM : Nat := 2305843009213693969
abbrev ATOM_DEN : Nat := 416838787115521769473470391384884097944297041233939791872
abbrev TOP_HIT_NUM : Nat := 3441452084242113139534268492219569605160128460479783835254135000476506388844742356767088399
abbrev TOP_HIT_DEN : Nat := 554073785562980215465017227247350859805999403077134660173030202224391713535627584081884086272
abbrev LOWER_HIT_NUM : Nat := 416838787115521769473470391384883871263788334463326781389
abbrev LOWER_HIT_DEN : Nat := 106710729501573572985208420194530329073740042555888586719232
abbrev TOP_G_NUM : Nat := 28678937227539157040028227566804841529607055370703704497464219639225439530716214291687703509204733531740188117
abbrev TOP_G_DEN : Nat := 28651589951903335803960483039147908845140057743415813114318976430048739026504619535868564884163542967735299541
abbrev LOWER_G_NUM : Nat := 260527328026870156353554429694588226512359487588587242327341162544799656586508172948297927233389
abbrev LOWER_G_DEN : Nat := 259737291631593245598883049461421641124835609164270193885414111297658631123738854774869424738157
abbrev KEY_G_NUM : Nat := 16234175525136540953010415222068399528179697035225335056934285588958780018037356583547640544443480104316126526442034046253467
abbrev KEY_G_DEN : Nat := 16087508256362011032565768465993369935463502332442476985638846176703181754597752383999127103851450628907948711947277390920091
abbrev ZK_NUM : Nat := 1000028058559687914
abbrev ZK_DEN : Nat := 1000000000000000000
abbrev GEO_DEN : Nat := 1000000000000
abbrev TOP_G_UP : Nat := 1000954476722
abbrev LOWER_G_UP : Nat := 1003041674880
abbrev KEY_FIXED_NUM : Nat := 60884278108657
abbrev KEY_FIXED_DEN : Nat := 1000000000

/-- Denominator and numerator of the geometric factor after clearing the hit and price denominators. -/
def geoDen (p d z w c : Nat) : Nat := d * w ^ c - (d - p) * z ^ c
def geoNum (p z c : Nat) : Nat := p * z ^ c
theorem topGeo_ok :
    0 < geoDen TOP_HIT_NUM TOP_HIT_DEN ZR_NUM ZR_DEN 2 ∧
    TOP_G_NUM * geoDen TOP_HIT_NUM TOP_HIT_DEN ZR_NUM ZR_DEN 2 = TOP_G_DEN * geoNum TOP_HIT_NUM ZR_NUM 2 := by decide +kernel
theorem lowerGeo_ok :
    0 < geoDen LOWER_HIT_NUM LOWER_HIT_DEN ZR_NUM ZR_DEN 4 ∧
    LOWER_G_NUM * geoDen LOWER_HIT_NUM LOWER_HIT_DEN ZR_NUM ZR_DEN 4 = LOWER_G_DEN * geoNum LOWER_HIT_NUM ZR_NUM 4 := by decide +kernel
theorem keyGeo_ok :
    0 < geoDen TOP_HIT_NUM TOP_HIT_DEN ZK_NUM ZK_DEN 2 ∧
    KEY_G_NUM * geoDen TOP_HIT_NUM TOP_HIT_DEN ZK_NUM ZK_DEN 2 = KEY_G_DEN * geoNum TOP_HIT_NUM ZK_NUM 2 := by decide +kernel
theorem topGeo_round_ok :
    TOP_G_NUM * GEO_DEN ≤ TOP_G_UP * TOP_G_DEN := by decide +kernel
theorem lowerGeo_round_ok :
    LOWER_G_NUM * GEO_DEN ≤ LOWER_G_UP * LOWER_G_DEN := by decide +kernel

/-- Pilot's binary power with directed rounding after each bit. The unit is
finer than the 144-place grid used to publish the tail certificates. -/
abbrev fpUnit : Nat := 10 ^ 168

def roundedPow (upper : Bool) (a : Nat) : Nat → Nat → Nat
  | 0, _ => fpUnit
  | k + 1, n =>
    if n = 0 then fpUnit else
      let v := roundedPow upper a k (n / 2)
      v * v * (if n % 2 = 0 then fpUnit else a) / (fpUnit * fpUnit) +
        (if upper then 1 else 0)

abbrev ZK_FP : Nat := ZK_NUM * 10 ^ 150
abbrev ZR_FP : Nat := ZR_NUM * 10 ^ 158
theorem signBase_ok :
    fpUnit * 2 ^ 16 ≤ roundedPow false ZR_FP 22 BUDGET_SIGN_CERT := by decide +kernel
theorem keyBase_ok :
    fpUnit * 2 ^ 16 ≤ roundedPow false ZK_FP 19 BUDGET_KEYGEN_CERT := by decide +kernel
theorem keyFixed_ok :
    roundedPow true ZK_FP 19 KEYGEN_COMPS_CERT * KEY_FIXED_DEN ≤ KEY_FIXED_NUM * fpUnit := by decide +kernel

abbrev TOP_FAIL_NUM : Nat := 10838314660623476815397687244081043968993312425038553783
abbrev TOP_FAIL_DEN : Nat := 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
abbrev TOP_MISS_FP : Nat := (TOP_HIT_DEN - TOP_HIT_NUM) * fpUnit / TOP_HIT_DEN + 1
theorem topMiss_round_ok :
    (TOP_HIT_DEN - TOP_HIT_NUM) * fpUnit ≤ TOP_MISS_FP * TOP_HIT_DEN := by decide +kernel
theorem topTail_ok :
    roundedPow true TOP_MISS_FP 15 32767 * TOP_FAIL_DEN ≤ TOP_FAIL_NUM * fpUnit := by decide +kernel

abbrev LOWER_FAIL_NUM : Nat := 20097817859881424435835168483513219661453864789363645040072986162757163037234503843977041
abbrev LOWER_FAIL_DEN : Nat := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
abbrev LOWER_MISS_FP : Nat := (LOWER_HIT_DEN - LOWER_HIT_NUM) * fpUnit / LOWER_HIT_DEN + 1
theorem lowerMiss_round_ok :
    (LOWER_HIT_DEN - LOWER_HIT_NUM) * fpUnit ≤ LOWER_MISS_FP * LOWER_HIT_DEN := by decide +kernel
theorem lowerTail_ok :
    roundedPow true LOWER_MISS_FP 15 32767 * LOWER_FAIL_DEN ≤ LOWER_FAIL_NUM * fpUnit := by decide +kernel

/-! ### The two affine bounds and the twenty retry rows -/

abbrev A0_EXACT_NUM : Nat := 475306247823222653470899780356717943744852342108044994282419671526129594856327605266007627178149913752152003044412467337092278104194678703226235892414713699544241904574430153429968380749680338390163906564092400390760913673653676725992853749500941227973
abbrev A0_EXACT_DEN : Nat := 205882143140000362092325255346644087760646020764334024373386719871417065012510420859604016454224912678386769832865348157998548254234411755536867195854407929946649170026305841669785668981190945434570312500000000000000000000000000000000000000000000000
abbrev A0_NUM : Nat := 23086327
abbrev A0_DEN : Nat := 10000
abbrev B0_EXACT_NUM : Nat := 15982076345870503645740416221486047219521253655870312847049135052751038490997986889419728045912161780424018111379686450975094146720920575145575894797339801596899147320983114343124390235882384001506607992603766856830941575889676816630343760937242474903411715038287
abbrev B0_EXACT_DEN : Nat := 796467963646532291608441856514769637860811793515502800551660596941636291916366729452137172957499757219893126823292653021130044525209426422616500067540089851150531754629002428685404190262146751471429129149884661760000000000000000000000000000000000000000000000000000000
abbrev B0_NUM : Nat := 16053
abbrev B0_DEN : Nat := 800000000

abbrev A2_EXACT_NUM : Nat := 72226066397287595268135600373349854687547230626256202869545888058863000884682073901397225400669388833706720275758054610035391805161503133632595937008699892859763990225911
abbrev A2_EXACT_DEN : Nat := 495409568083940974424139117167323381662055223778286350031688902468983900306203565168131684757532119750976562500000000000000000000000000000000000000000000000000000000
abbrev A2_NUM : Nat := 145791
abbrev A2_DEN : Nat := 1
abbrev B2_EXACT_NUM : Nat := 2557801941713732987767484105053559090120454584513300778626230151940790602423989655134930892490420392218411770501392708251946984066084610078094318492286236776195994140913584924952459399909
abbrev B2_EXACT_DEN : Nat := 1916522938050584887124275796856807142445541592627137938657270369705070237583832235059330844202006053282164270484684800000000000000000000000000000000000000000000000000000000000000000000
abbrev B2_NUM : Nat := 1335
abbrev B2_DEN : Nat := 1
abbrev A0_UB_1E12 : Nat := 2308632699145809
abbrev B0_UB_1E12 : Nat := 20066189

theorem hbR0_a0_le :
    A0_EXACT_NUM * 10 ^ 12 ≤ A0_UB_1E12 * A0_EXACT_DEN := by decide +kernel
theorem hbR0_a0_round_ok :
    A0_UB_1E12 * A0_DEN ≤ A0_NUM * 10 ^ 12 := by decide +kernel
theorem hbR2_a2_le :
    A2_EXACT_NUM * A2_DEN ≤ A2_NUM * A2_EXACT_DEN := by decide +kernel
theorem hbR0_b0_le :
    B0_EXACT_NUM * 10 ^ 12 ≤ B0_UB_1E12 * B0_EXACT_DEN := by decide +kernel
theorem hbR0_b0_round_ok :
    B0_UB_1E12 * B0_DEN ≤ B0_NUM * 10 ^ 12 := by decide +kernel
theorem hbR2_b2_le :
    B2_EXACT_NUM * B2_DEN ≤ B2_NUM * B2_EXACT_DEN := by decide +kernel

/-- U₂₀ = 1: the twentieth unsuccessful attempt is terminal. -/
def Ujt : Nat → Nat
  | 0 => 20357
  | 1 => 20438
  | 2 => 20519
  | 3 => 20600
  | 4 => 20683
  | 5 => 20766
  | 6 => 20850
  | 7 => 20934
  | 8 => 21019
  | 9 => 21105
  | 10 => 21192
  | 11 => 21279
  | 12 => 21367
  | 13 => 21455
  | 14 => 21545
  | 15 => 21635
  | 16 => 21726
  | 17 => 21818
  | 18 => 21910
  | 19 => 21974
  | _ => 1

abbrev AFFINE_DEN : Nat := 4000000000
abbrev A0_SCALED : Nat := A0_NUM * (AFFINE_DEN / A0_DEN)
abbrev B0_SCALED : Nat := B0_NUM * (AFFINE_DEN / B0_DEN)

def retryDen : Nat :=
  ZR_DEN * HMSG_DEN_174_CERT * (416 * 512 * 992) * zFr_SD * AFFINE_DEN

def retryNum (j u v : Nat) : Nat :=
  let trees := 416 * 512 * 992
  let f := zFr_SN * 2 ^ zFr_IP
  ZR_NUM * ((HMSG_DEN_174_CERT - HMSG_PASS_174_CERT) * u * trees * zFr_SD * AFFINE_DEN +
    HMSG_PASS_174_CERT * (j * (512 * 992) * u * zFr_SD * AFFINE_DEN +
      trees * f * (A0_SCALED + B0_SCALED * v) +
      j * f * ((A2_NUM + B2_NUM * v) * AFFINE_DEN)))

def levelCheckNat (j : Nat) : Bool :=
  decide (retryNum j (Ujt j) (Ujt (j+1)) ≤ retryDen * Ujt j)

-- Each check has its own closed proof; the list theorem is the live interface.
theorem levelCheckNat_0 : levelCheckNat 0 = true := by decide +kernel
theorem levelCheckNat_1 : levelCheckNat 1 = true := by decide +kernel
theorem levelCheckNat_2 : levelCheckNat 2 = true := by decide +kernel
theorem levelCheckNat_3 : levelCheckNat 3 = true := by decide +kernel
theorem levelCheckNat_4 : levelCheckNat 4 = true := by decide +kernel
theorem levelCheckNat_5 : levelCheckNat 5 = true := by decide +kernel
theorem levelCheckNat_6 : levelCheckNat 6 = true := by decide +kernel
theorem levelCheckNat_7 : levelCheckNat 7 = true := by decide +kernel
theorem levelCheckNat_8 : levelCheckNat 8 = true := by decide +kernel
theorem levelCheckNat_9 : levelCheckNat 9 = true := by decide +kernel
theorem levelCheckNat_10 : levelCheckNat 10 = true := by decide +kernel
theorem levelCheckNat_11 : levelCheckNat 11 = true := by decide +kernel
theorem levelCheckNat_12 : levelCheckNat 12 = true := by decide +kernel
theorem levelCheckNat_13 : levelCheckNat 13 = true := by decide +kernel
theorem levelCheckNat_14 : levelCheckNat 14 = true := by decide +kernel
theorem levelCheckNat_15 : levelCheckNat 15 = true := by decide +kernel
theorem levelCheckNat_16 : levelCheckNat 16 = true := by decide +kernel
theorem levelCheckNat_17 : levelCheckNat 17 = true := by decide +kernel
theorem levelCheckNat_18 : levelCheckNat 18 = true := by decide +kernel
theorem levelCheckNat_19 : levelCheckNat 19 = true := by decide +kernel

theorem levelCheckNat_all : ((List.range 20).all levelCheckNat) = true := by
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].all levelCheckNat = true
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    levelCheckNat_0, levelCheckNat_1, levelCheckNat_2, levelCheckNat_3,
    levelCheckNat_4, levelCheckNat_5, levelCheckNat_6, levelCheckNat_7,
    levelCheckNat_8, levelCheckNat_9, levelCheckNat_10, levelCheckNat_11,
    levelCheckNat_12, levelCheckNat_13, levelCheckNat_14, levelCheckNat_15,
    levelCheckNat_16, levelCheckNat_17, levelCheckNat_18, levelCheckNat_19]

/-! ### Final moments, completeness union and small-field product -/

abbrev SIGN_PREFIX_NUM : Nat := 7998152240657902777
abbrev SIGN_PREFIX_DEN : Nat := 2500000000000000000
abbrev SIGN_TOTAL_NUM : Nat := 4669458247581061305627267427597098332296304507801202023797508765978800770623808803832469695918701321211715631691531599249563600404513
abbrev SIGN_TOTAL_DEN : Nat := 71628974879758339509901207597869772112850144358539532785797441075121847566261548839671412210408857419338248852500000000000000000
abbrev KEY_TOTAL_NUM : Nat := 988406057537165957376232187607096858673047595781856433006012102810868762398525593037729827450504176596247265013748511741173036655588963819
abbrev KEY_TOTAL_DEN : Nat := 16087508256362011032565768465993369935463502332442476985638846176703181754597752383999127103851450628907948711947277390920091000000000
abbrev PAD_UNION_NUM : Nat := 2125354850330290651481671188100482274178738287430474870469114842935508008013601434631026744181431
abbrev PAD_UNION_DEN : Nat := 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
abbrev COMPLETE_NUM : Nat := 136048534524901045248437795436006566590152404157234191716413015301544848882940759077191250665611143241533827817736045528971918298900562353327713729
abbrev COMPLETE_DEN : Nat := 11417981541647679048466287755595961091061972992000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
abbrev SIGN_MILLIONTHS : Nat := 65189516609
abbrev KEY_MILLIONTHS : Nat := 61439350445

theorem sign_prefix_ok :
    SIGN_PREFIX_NUM * (zL3Pre_SD * ZR_DEN) =
      SIGN_PREFIX_DEN * (zL3Pre_SN * 2 ^ zL3Pre_IP * ZR_NUM) := by decide +kernel
theorem sign_product_ok :
    SIGN_TOTAL_NUM * (SIGN_PREFIX_DEN * TOP_G_DEN) =
      SIGN_TOTAL_DEN * (SIGN_PREFIX_NUM * TOP_G_NUM * Ujt 0) := by decide +kernel
theorem key_product_ok :
    KEY_TOTAL_NUM * (KEY_FIXED_DEN * KEY_G_DEN) =
      KEY_TOTAL_DEN * (KEY_FIXED_NUM * KEY_G_NUM) := by decide +kernel
theorem sign_millionths_ok :
    SIGN_TOTAL_NUM * 10 ^ 6 ≤ SIGN_MILLIONTHS * SIGN_TOTAL_DEN ∧
    SIGN_MILLIONTHS < 65536 * 10 ^ 6 := by decide +kernel
theorem key_millionths_ok :
    KEY_TOTAL_NUM * 10 ^ 6 ≤ KEY_MILLIONTHS * KEY_TOTAL_DEN ∧
    KEY_MILLIONTHS < 65536 * 10 ^ 6 := by decide +kernel
theorem sign_mgf_total_le :
    SIGN_TOTAL_NUM ≤ 65536 * SIGN_TOTAL_DEN := by decide +kernel
theorem keygen_mgf_total_le :
    KEY_TOTAL_NUM ≤ 65536 * KEY_TOTAL_DEN := by decide +kernel

abbrev TREES_L0 : Nat := 211288064
abbrev TREES_L1 : Nat := 212992
theorem pad_union_ok :
    PAD_UNION_NUM * (TOP_FAIL_DEN * LOWER_FAIL_DEN) =
      PAD_UNION_DEN * (TOP_FAIL_NUM * LOWER_FAIL_DEN +
        (TREES_L0 + TREES_L1) * LOWER_FAIL_NUM * TOP_FAIL_DEN) := by decide +kernel
theorem pad_union_lt :
    PAD_UNION_NUM * 2 ^ 157 * 1000000 < 776553 * PAD_UNION_DEN := by decide +kernel
theorem completeness_ok :
    COMPLETE_NUM * (PAD_UNION_DEN * 2 ^ 299) =
      COMPLETE_DEN * (PAD_UNION_NUM * 2 ^ 299 + PAD_UNION_DEN * (4 + 2 ^ 149 + 2 ^ 153)) := by decide +kernel
theorem completeness_lt :
    COMPLETE_NUM * 2 ^ 145 * 1000000 < 531440 * COMPLETE_DEN := by decide +kernel

/-- Independent triangular evaluation of the unchanged Ncap recurrence in BudgetsCapCore. -/
private def capStep : List Nat → Nat → List Nat
  | a :: b :: xs, j => ((25202 + 992*j)*a + 24986*b) :: capStep (b :: xs) (j+1)
  | _, _ => []

private def capTriangle : Nat → List Nat
  | 0 => List.replicate 21 1
  | k+1 => capStep (capTriangle k) 0
abbrev NCAP_20_0 : Nat := 59448486639710732080832306579266469283288765236407077536307005272328492656571042876823837868032
theorem cap_triangle_ok :
    capTriangle 20 = [NCAP_20_0] := by decide +kernel

private def tabRow (f : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, j => f j :: tabRow f n (j+1)

private theorem capStep_tab (f g : Nat → Nat)
    (step : ∀ j, g j = (25202 + 992*j)*f j + 24986*f (j+1)) :
    ∀ n j, capStep (tabRow f (n+1) j) j = tabRow g n j := by
  intro n; induction n with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    change ((25202 + 992*j)*f j + 24986*f (j+1)) ::
        capStep (tabRow f (n+1) (j+1)) (j+1) = g j :: tabRow g n (j+1)
    rw [← step, ih]

/-- Use the checked triangular table without reducing the binary recursion at depth 20. -/
theorem cap_recurrence_value (F : Nat → Nat → Nat) (base : ∀ j, F 0 j = 1)
    (step : ∀ n j, F (n+1) j = (25202+992*j)*F n j + 24986*F n (j+1)) :
    F 20 0 = NCAP_20_0 := by
  have init : ∀ n j, tabRow (F 0) n j = List.replicate n 1 := by
    intro n; induction n with
    | zero => intro j; rfl
    | succ n ih => intro j; rw [tabRow, base, ih, List.replicate_succ]
  have row : ∀ k, k ≤ 20 → capTriangle k = tabRow (F k) (21-k) 0 := by
    intro k; induction k with
    | zero => intro _; exact (init 21 0).symm
    | succ k ih =>
      intro hk
      rw [capTriangle, ih (by omega), show 21-k = (21-(k+1))+1 by omega]
      exact capStep_tab _ _ (step k) _ _
  have h := (row 20 le_rfl).symm.trans cap_triangle_ok
  exact (List.cons.inj h).1

theorem cap_num32_ok :
    NCAP_20_0 * 2 ^ 402 ≤ (209597759488 - 209597759488 / 8) ^ 20 := by decide +kernel

/-- KEYGEN_COMPS_CERT is the zero-tweak success price, not a fixed cost for keygen. -/
theorem keygen_le_budget :
    KEYGEN_COMPS_CERT ≤ BUDGET_KEYGEN_CERT := by decide
theorem verify_le_budget :
    VERIFY_COMPS_CERT * 5024 ≤ 4121 * S_BYTES_CERT := by decide
abbrev SMALL_PROD_CERT : Nat := 1480495995023846868468332034334284057182878523142329733375701082831909326921011282229224211191703046042457790133884838445722524674787211483345886800177686325567956095277478380333104452947572508996806049913062745387451822503773835051702190577737013966118892432614810432946985507729630657265703320596047506508529257490832771231066488002232248861678327352449762122152049797230787554935165269079502991917056
theorem small_product_eq :
    zRr0_N * zRr1_N * zRr2_N * zRr3_N * 111 * 209 ^ 3 * 253 * 64 *
      146 ^ 5 * 136 ^ 166 = SMALL_PROD_CERT := by decide +kernel
theorem small_packing_lt : SMALL_PROD_CERT < 2 ^ (8 * 167) := by decide +kernel
theorem small_packing_ok :
    SMALL_PROD_CERT ≤ 2 ^ (8 * 167) := Nat.le_of_lt small_packing_lt

end ShrincsGolfCandidate.M167_2832.BudgetWitnesses
