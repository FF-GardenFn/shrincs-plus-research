import ShrincsGolfCandidate.F5_2871.Completeness

/-!
# F5_2871 Compression Budgets and Universal Resource Bounds (`S = 2,851 B`)

Derived from submission 5e052658's file of the same name (Apache 2.0). Changed for the dense layer labels: at
2,851 bytes `VERIFY_MAX_COMPS` is 2,338 (was 2,339) and `verify_comps_le_limit` reads `4121 * 2851`; with the target
sum 508 of layer 1 (lower acceptance bound `minAccept = 20381`) its `momentExtra` is `0.1701` (was `0.1675`), in
its definition and in `totalMoment_bound`; the figures in comments follow. Every statement is unchanged.

Proves:
- `f5_compressionBudgets`: keygen deterministic bound (`355,071 ≤ 395,263`) and signing exponential
  moment bound `E[2^(16 * N_sign / 3,744,996)] ≤ 2^16` via independent domain splitting over
  `nonGrind`, `hmsgDomain`, and the four `wotsDomain l` searches. The top table is part of the
  deterministic count (`SIGN_DET_COMPS = 3,462,630`), so `Total MGF ≈ 64,954 ≤ 65,536`; the gate-carry
  walk target is fixed by the `nonGrind` table, and its acceptance count is unchanged.
- `f5_completeness`: re-exported from `F5_2871.Completeness`.
- Universal competition inequalities for `S = 2,851 B`:
  - `keygen_comps_le_budget`: `Spec.KEYGEN_COMPS = 355,071 ≤ 395,263 = BUDGET_KEYGEN`
  - `VERIFY_MAX_COMPS = 2,338`: `5024 * n ≤ 4121 * 2851` for all `n ≤ 2,338` (actual `2,338`)
  - `VERIFY_MAX_CYCLES = 570,200 = 2851 * 200`
  - `verification_compression_limit_of_bound` and `verify_cycles_lt_limit`
-/

namespace ShrincsGolfCandidate.F5_2871.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871
open Requests Digits OccOwner BgsCode Spec Wire Completeness
open scoped ENNReal BigOperators

set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false
set_option backward.isDefEq.respectTransparency false

/-- Compression upper-bound refinement interface for `F5_2871` keygen and sign. -/
def F5CompressionBounds (layout : Layout) (image : Program → Riscv.Image) : Prop :=
  (∀ h sk, (evalWithAnswerFn h ((f5Sub layout image).run .keygen sk)).compressions ≤ Spec.KEYGEN_COMPS) ∧
  (∀ h sk msg, (evalWithAnswerFn h ((f5Sub layout image).run .sign (sk, msg))).compressions ≤
    Spec.signCompBoundF h sk msg)

/-! ### Universal competition budget inequalities for `S = 2,871 B` -/

/-- Exact claimed signature size (`S = 2,871`). -/
theorem signature_bytes (layout : Layout) (image : Program → Riscv.Image) :
    (f5Sub layout image).sizes.signature = SIG_BYTES := rfl

/-- Keygen compression budget inequality: `355,071 ≤ 395,263`. -/
theorem keygen_comps_le_budget : Spec.KEYGEN_COMPS ≤ BUDGET_KEYGEN := by decide

/-- Maximum verification cycle ceiling permitted for `S = 2,851` (`2851 * 200 = 570,200`). -/
abbrev VERIFY_MAX_CYCLES : Nat := SIG_BYTES * VERIFICATION_CYCLES_PER_BYTE

/-- Verification cycle ceiling inequality for any claimed `C ≤ 570,200`. -/
theorem verification_cycle_limit (layout : Layout) (image : Program → Riscv.Image)
    {C : Nat} (hC : C ≤ VERIFY_MAX_CYCLES) :
    C ≤ (f5Sub layout image).sizes.signature * VERIFICATION_CYCLES_PER_BYTE := hC

/-- Maximum verification compressions permitted for `S = 2,851` (`⌊4121 * 2851 / 5024⌋ = 2,338`). -/
abbrev VERIFY_MAX_COMPS : Nat := 2338

/-- Verification compression ceiling inequality for any count `n ≤ 2,338`. -/
theorem verify_comps_le_limit (layout : Layout) (image : Program → Riscv.Image)
    {n : Nat} (hn : n ≤ VERIFY_MAX_COMPS) :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * n ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * (f5Sub layout image).sizes.signature := by
  change 5024 * n ≤ 4121 * 2851
  unfold VERIFY_MAX_COMPS at hn
  omega

/-- Universal verification compression limit from a worst-case bound `≤ 2,338` compressions. -/
theorem verification_compression_limit_of_bound {layout : Layout} {image : Program → Riscv.Image}
    (hcomp : ∀ h input, (evalWithAnswerFn h ((f5Sub layout image).run .verify input)).compressions ≤ VERIFY_MAX_COMPS) :
    (f5Sub layout image).VerificationCompressionLimit :=
  fun h input => verify_comps_le_limit layout image (hcomp h input)

/-- Universal verification termination from `VerificationCycles C` with `C ≤ 570,200`. -/
theorem verify_cycles_lt_limit {layout : Layout} {image : Program → Riscv.Image}
    {C : Nat} (hC : C ≤ VERIFY_MAX_CYCLES)
    (hcyc : (f5Sub layout image).VerificationCycles C) :
    ∀ h input, (evalWithAnswerFn h ((f5Sub layout image).run .verify input)).cycles < CYCLE_LIMIT :=
  fun h input => Nat.lt_of_le_of_lt ((hcyc h input).trans hC) (by decide)

/-! ### Exponential moment bounds for keygen and signing compressions -/

private theorem moment_of_bound (budget count : Nat) (positive : 0 < budget)
    (bound : count ≤ budget) :
    (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * count / budget) ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  rw [← ENNReal.rpow_natCast]
  apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
  apply (div_le_iff₀ (by exact_mod_cast positive : (0 : ℝ) < budget)).mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast bound) (Nat.cast_nonneg _)

private theorem expectation_map {A B : Type} (p : ProbComp A) (f : A → B) (v : B → ENNReal) :
    expectedValue (f <$> p) v = expectedValue p (v ∘ f) := by
  rw [map_eq_bind_pure_comp, expectation_bind]
  simp only [Function.comp_def, expectation_pure]

private theorem expectation_if {A : Type} (p : ProbComp A) (event : A → Prop)
    [DecidablePred event] (a b : ENNReal) :
    expectedValue p (fun x => if event x then a else b) =
      Pr[event | p] * a + Pr[fun x => ¬event x | p] * b := by
  have he (x : A) : (if event x then a else b) =
      (if event x then 1 else 0) * a + (if ¬event x then 1 else 0) * b := by
    by_cases h : event x <;> simp [h]
  simp only [he, expectedValue_add, expectedValue_mul_const, expectedValue_ite_one]

private def scan (accept : BitVec 256 → Bool) : {n : Nat} → (Fin n → BitVec 256) → Nat
  | 0, _ => 0
  | _ + 1, g => if accept (g 0) then 1 else 1 + scan accept (fun i => g i.succ)

private theorem scan_eq_steps (accept : BitVec 256 → Bool) (pred : Nat → Bool)
    (n start : Nat) (g : Fin n → BitVec 256)
    (agree : ∀ i : Fin n, accept (g i) = pred (start + i.val)) :
    scan accept g = findCtrSteps pred n start := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [scan, findCtrSteps, show pred start = accept (g 0) from (agree 0).symm]
    split
    · rfl
    · congr 1
      apply ih
      intro i
      rw [agree i.succ]
      congr 1
      simp only [Fin.val_succ]
      omega

private def headTail (n : Nat) :
    BitVec 256 × (Fin n → BitVec 256) ≃ (Fin (n + 1) → BitVec 256) where
  toFun x := Fin.cons x.1 x.2
  invFun g := (g 0, fun i => g i.succ)
  left_inv x := by simp
  right_inv g := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp

private noncomputable def stepBase : ENNReal :=
  ENNReal.ofReal (100000296145 / 100000000000)

/-- Tight MGF extra factors in units of `10^-4`: `[0.3122, 0.1675, 0.1701, 0.1441, 0.1151]`. -/
private def momentExtra : Option (Fin 4) → Nat
  | none => 3122
  | some l => ![1675, 1701, 1441, 1151] l

private noncomputable def extraCap (k : Option (Fin 4)) : ENNReal :=
  ENNReal.ofReal ((momentExtra k : ℝ) / 10000)

private noncomputable def momentCap (k : Option (Fin 4)) : ENNReal := 1 + extraCap k

private theorem fixed_point_bound (k : Option (Fin 4)) :
    stepBase * (1 + ENNReal.ofReal (badRate k) * extraCap k) ≤ momentCap k := by
  unfold stepBase momentCap extraCap
  rw [← ENNReal.ofReal_one,
    ← ENNReal.ofReal_mul (badRate_nonneg k),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (mul_nonneg (badRate_nonneg k) (by positivity)),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 100000296145 / 100000000000),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  cases k with
  | none => norm_num [badRate, minAccept, momentExtra]
  | some l => fin_cases l <;> norm_num [badRate, minAccept, momentExtra]

/-- Truncated geometric moment by induction from `R[p + (1-p)K] ≤ K`. -/
private theorem scan_moment (k : Option (Fin 4)) (t : Target k) (n : Nat) :
    expectedValue ($ᵗ (Fin n → BitVec 256)) (fun g => stepBase ^ scan (accepts k t) g) ≤ momentCap k := by
  induction n with
  | zero =>
    apply expectedValue_le_of_le
    intro g
    simp [scan, momentCap]
  | succ n ih =>
    rw [expectation_eq_of_law (uniform_pair_equiv (headTail n)).symm, expectation_bind]
    let p : ProbComp (BitVec 256) := $ᵗ BitVec 256
    let good (a : BitVec 256) : Prop := accepts k t a = true
    let bad : ENNReal := Pr[fun a => ¬good a | p]
    have hmass : Pr[good | p] + bad = 1 := by
      simpa only [p, probFailure_uniformSample, tsub_zero] using probEvent_compl p good
    have hbad : bad ≤ ENNReal.ofReal (badRate k) := badProbability_le k t
    calc
      _ ≤ expectedValue p (fun a => if good a then stepBase else stepBase * momentCap k) := by
        apply expectedValue_mono
        intro a
        rw [expectation_bind]
        simp only [expectation_pure, headTail, Equiv.coe_fn_mk, scan, Fin.cons_zero, Fin.cons_succ]
        by_cases ha : good a
        · rw [if_pos ha]
          apply expectedValue_le_of_le
          intro g
          simp [show accepts k t a = true from ha]
        · rw [if_neg ha]
          have he : ∀ g : Fin n → BitVec 256,
              stepBase ^ (if accepts k t a = true then 1 else 1 + scan (accepts k t) g) =
                stepBase ^ scan (accepts k t) g * stepBase := by
            intro g
            rw [if_neg (show ¬accepts k t a = true from ha), pow_add, pow_one, mul_comm stepBase]
          simp_rw [he]
          rw [expectedValue_mul_const, mul_comm stepBase]
          exact mul_le_mul_left ih _
      _ = Pr[good | p] * stepBase + bad * (stepBase * momentCap k) := expectation_if p good _ _
      _ = stepBase * (1 + bad * extraCap k) := by
        rw [momentCap]
        calc
          _ = stepBase * ((Pr[good | p] + bad) + bad * extraCap k) := by ring
          _ = _ := by rw [hmass]
      _ ≤ _ := (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_left hbad _)) _).trans (fixed_point_bound k)

private theorem search_moment {k : Option (Fin 4)} (s : Search k) :
    expectedValue drawTable (fun f => stepBase ^ s.steps (extend ∅ f)) ≤ momentCap k := by
  have he (f : FinHash) : scan (accepts k s.target) (f ∘ s.coord) = s.steps (extend ∅ f) := by
    apply scan_eq_steps
    intro i
    rw [Nat.zero_add, Search.pred, s.answer_eq]
    rfl
  simp_rw [← he]
  change expectedValue drawTable ((fun g => stepBase ^ scan (accepts k s.target) g) ∘
    (fun f => f ∘ s.coord)) ≤ _
  rw [← expectation_map, expectation_eq_of_law s.uniform_trials]
  exact scan_moment k s.target _

private noncomputable def signExponent (count : Nat) : ℝ :=
  (COMPRESSION_TAIL_PARAMETER : ℝ) * count / BUDGET_SIGN

private noncomputable def detMoment : ENNReal := (2 : ENNReal) ^ signExponent SIGN_DET_COMPS

private theorem step_rpow_le : (2 : ENNReal) ^ signExponent 1 ≤ stepBase := by
  have he : (2 : ℝ) ^ ((16 : ℝ) / 3744996) ≤ 100000296145 / 100000000000 := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    calc
      _ ≤ Real.exp (0.6931471808 * (16 / 3744996)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (by norm_num))
      _ ≤ 1 / (1 - 0.6931471808 * (16 / 3744996)) :=
        Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num
  simpa only [stepBase, signExponent, COMPRESSION_TAIL_PARAMETER, BUDGET_SIGN, Nat.cast_ofNat,
    Nat.cast_one, mul_one, ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal he

private theorem signExponent_add (a b : Nat) :
    signExponent (a + b) = signExponent a + signExponent b := by
  unfold signExponent
  rw [Nat.cast_add, mul_add, add_div]

private theorem sign_moment_pointwise (det steps count : Nat) (h : count ≤ det + steps) :
    (2 : ENNReal) ^ signExponent count ≤ (2 : ENNReal) ^ signExponent det * stepBase ^ steps := by
  have hmono : signExponent count ≤ signExponent (det + steps) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Nat.cast_nonneg _)
  have he : signExponent steps = signExponent 1 * (steps : ℝ) := by
    unfold signExponent
    push_cast
    ring
  calc
    _ ≤ (2 : ENNReal) ^ signExponent (det + steps) :=
      ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hmono
    _ = (2 : ENNReal) ^ signExponent det * ((2 : ENNReal) ^ signExponent 1) ^ steps := by
      rw [signExponent_add, ENNReal.rpow_add _ _ (by norm_num) (by finiteness), he,
        ENNReal.rpow_mul, ENNReal.rpow_natCast]
    _ ≤ _ := mul_le_mul_right (pow_le_pow_left' step_rpow_le _) _

private theorem detMoment_bound : detMoment ≤ ENNReal.ofReal ((2 : ℝ) ^ (14 : Nat) * (17335 / 10000)) := by
  have hsmall : Real.exp (55011 / 100000) ≤ 17335 / 10000 := by
    refine (Real.exp_bound' (x := 55011 / 100000) (by norm_num) (by norm_num) (n := 7) (by decide)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hfrac : Real.log 2 * ((16 : ℝ) * 3462630 / 3744996 - 14) ≤ 55011 / 100000 := by
    refine (mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (by norm_num)).trans ?_
    norm_num
  have he : (2 : ℝ) ^ ((16 : ℝ) * 3462630 / 3744996) ≤ (2 : ℝ) ^ (14 : Nat) * (17335 / 10000) := by
    have hs : (16 : ℝ) * 3462630 / 3744996 = (14 : ℝ) + ((16 : ℝ) * 3462630 / 3744996 - 14) := by ring
    rw [hs, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (2 : ℝ) ^ (14 : ℝ) = (2 : ℝ) ^ (14 : Nat) from Real.rpow_natCast _ _,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hfrac).trans hsmall) (by positivity)
  simpa only [detMoment, signExponent, COMPRESSION_TAIL_PARAMETER, SIGN_DET_COMPS, BUDGET_SIGN,
    Nat.cast_ofNat, ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    using ENNReal.ofReal_le_ofReal he

private def ftsPos (s : Search none) (h : Hash) : Position :=
  match s.ctr h with
  | none => ⟨0, by decide⟩
  | some ctr => (decodeHMsg (h (s.query ctr))).pos

private theorem ftsPos_congr (s : Search none) {h g : Hash}
    (he : ∀ q, hmsgDomain q → h q = g q) : ftsPos s h = ftsPos s g := by
  have hc : s.ctr h = s.ctr g := congrArg (fun p => findCtrAux p (trialCount none) 0) (s.pred_congr he)
  unfold ftsPos
  rw [hc]
  split
  · rfl
  · rw [he _ (s.domain _)]

private theorem wotsSteps_eq (h : Hash) (sk : SecretKey) (t : Position) (l : Fin 4) :
    (wotsFor h sk l (layerIndex l t)).steps h =
      findCtrSteps (fun c => wotsAcceptAns l
        (h (reqWotsDigest l.val (htLeafIdx t.val l) c (htTreeAddr t.val l)
          (childRoot h (skSeedOf sk) l (layerIndex l t).val)))
        (htTargetF h (skSeedOf sk) t.val l))
        (htGm l + 1) 0 := by
  rw [layer_leaf_eq, layer_addr_eq, htTarget_layer_eq]
  rfl

attribute [local irreducible] findCtrSteps

private theorem signCompBound_le_searches (h : Hash) (sk : SecretKey) (msg : Message) :
    let s := ftsFor h sk msg
    signCompBoundF h sk msg ≤ SIGN_DET_COMPS +
      (s.steps h + ∑ l : Fin 4, (wotsFor h sk l (layerIndex l (ftsPos s h))).steps h) := by
  let s := ftsFor h sk msg
  change signCompBoundF h sk msg ≤ SIGN_DET_COMPS +
    (s.steps h + ∑ l : Fin 4, (wotsFor h sk l (layerIndex l (ftsPos s h))).steps h)
  unfold signCompBoundF
  dsimp only
  rw [show findFtsCtrF h (gcTgtF h (skSeedOf sk)) (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) msg =
    s.ctr h from rfl]
  cases hc : s.ctr h with
  | none =>
    change 1 + TABLE_COMPS + s.steps h ≤ _
    exact (Nat.add_le_add_right (by decide : 1 + TABLE_COMPS ≤ SIGN_DET_COMPS) _).trans
      (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  | some ctr =>
    let t := (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) ctr) msg))).pos
    have ht : ftsPos s h = t := by rw [ftsPos, hc]; rfl
    rw [ht, Fin.sum_univ_four]
    let steps (l : Fin 4) := (wotsFor h sk l (layerIndex l t)).steps h
    change _ ≤ SIGN_DET_COMPS + (s.steps h +
      (steps ⟨0, by decide⟩ + steps ⟨1, by decide⟩ + steps ⟨2, by decide⟩ + steps ⟨3, by decide⟩))
    dsimp only [steps]
    rw [wotsSteps_eq, wotsSteps_eq, wotsSteps_eq, wotsSteps_eq]
    have h0 : childRoot h (skSeedOf sk) ⟨0, by decide⟩ (layerIndex ⟨0, by decide⟩ t).val =
        bgsRoot256F h (skSeedOf sk) (BitVec.ofNat 64 t.val) := by
      dsimp only [childRoot, layerIndex]
      congr 1
      change BitVec.ofNat 64 (t.val / 1) = BitVec.ofNat 64 t.val
      rw [Nat.div_one]
    have h1 : childRoot h (skSeedOf sk) ⟨1, by decide⟩ (layerIndex ⟨1, by decide⟩ t).val =
        xmssRoot256F h (skSeedOf sk) ⟨0, by decide⟩ (htTreeAddr t.val ⟨0, by decide⟩) := rfl
    have h2 : childRoot h (skSeedOf sk) ⟨2, by decide⟩ (layerIndex ⟨2, by decide⟩ t).val =
        xmssRoot256F h (skSeedOf sk) ⟨1, by decide⟩ (htTreeAddr t.val ⟨1, by decide⟩) := rfl
    have h3 : childRoot h (skSeedOf sk) ⟨3, by decide⟩ (layerIndex ⟨3, by decide⟩ t).val =
        xmssRoot256F h (skSeedOf sk) ⟨2, by decide⟩ (htTreeAddr t.val ⟨2, by decide⟩) := rfl
    have hs : s.steps h =
        findCtrSteps (fun i => hmsgAcceptT (gcTgtF h (skSeedOf sk)) (h (reqHMsgFolded
          (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) i) msg)))
          (FTS_MAX_CTR + 1) 0 := rfl
    rw [h0, h1, h2, h3, hs]
    simp only [t, Nat.add_assoc]
    exact le_rfl

private theorem answer_fts_view (f a b : FinHash) {q : Query} (hq : hmsgDomain q) :
    extend ∅ (merge nonGrind f (merge hmsgDomain a b)) q = extend ∅ a q := by
  simp [answer_merge, hq, grindDomain_not_nonGrind (k := none) hq]

private theorem answer_wots_view (f a b : FinHash) (l : Fin 4) {q : Query} (hq : wotsDomain l q) :
    extend ∅ (merge nonGrind f (merge hmsgDomain a b)) q = extend ∅ b q := by
  simp [answer_merge, wots_not_hmsg hq, grindDomain_not_nonGrind (k := some l) hq]

private theorem sign_under_tables (f a b : FinHash) (sk : SecretKey) (msg : Message) :
    let s := ftsFor (extend ∅ f) sk msg
    let t := ftsPos s (extend ∅ a)
    signCompBoundF (extend ∅ (merge nonGrind f (merge hmsgDomain a b))) sk msg ≤
      SIGN_DET_COMPS + (s.steps (extend ∅ a) +
        ∑ l : Fin 4, (wotsFor (extend ∅ f) sk l (layerIndex l t)).steps (extend ∅ b)) := by
  dsimp only
  let full := extend ∅ (merge nonGrind f (merge hmsgDomain a b))
  have he (q : Query) : hmsgDomain q → full q = extend ∅ a q := answer_fts_view f a b
  have hf (s : Search none) : s.steps full = s.steps (extend ∅ a) :=
    congrArg (fun p => findCtrSteps p (trialCount none) 0) (s.pred_congr he)
  have hw (l : Fin 4) (s : Search (some l)) : s.steps full = s.steps (extend ∅ b) :=
    congrArg (fun p => findCtrSteps p (trialCount (some l)) 0)
      (s.pred_congr (fun _ => answer_wots_view f a b l))
  have h := signCompBound_le_searches full sk msg
  dsimp only at h
  change signCompBoundF full sk msg ≤ _
  have hs : ftsFor full sk msg = ftsFor (extend ∅ f) sk msg := ftsFor_merge f _ sk msg
  have ht (l : Fin 4) (t : Fin (layerPositions l)) :
      wotsFor full sk l t = wotsFor (extend ∅ f) sk l t := wotsFor_merge f _ sk l t
  rw [hs, ftsPos_congr _ he] at h
  simp only [ht, hf, hw] at h
  exact h

private theorem wots_product_moment (h : Hash) (sk : SecretKey) (t : Position) :
    expectedValue drawTable (fun b =>
      ∏ l : Fin 4, stepBase ^ (wotsFor h sk l (layerIndex l t)).steps (extend ∅ b)) ≤
      ∏ l : Fin 4, momentCap (some l) := by
  classical
  let v (l : Fin 4) (f : FinHash) := stepBase ^ (wotsFor h sk l (layerIndex l t)).steps (extend ∅ f)
  have own (l : Fin 4) (f g : FinHash) : v l (merge (wotsDomain l) f g) = v l f := by
    unfold v Search.steps
    rw [Search.pred_congr _ (g := extend ∅ f) (by
      intro q hq
      change wotsDomain l q at hq
      simp [answer_merge, hq])]
  have other {l m : Fin 4} (ne : m ≠ l) (f g : FinHash) :
      v m (merge (wotsDomain l) f g) = v m g := by
    unfold v Search.steps
    rw [Search.pred_congr _ (g := extend ∅ g) (by
      intro q hq
      simp [answer_merge, wots_disjoint ne hq])]
  suffices ∀ I : Finset (Fin 4), expectedValue drawTable (fun f => ∏ l ∈ I, v l f) ≤
      ∏ l ∈ I, momentCap (some l) from this Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using expectedValue_le_of_le drawTable (fun _ => le_rfl)
  | @insert l I hl ih =>
    rw [expectation_merge (wotsDomain l)]
    have he (f g : FinHash) : (∏ m ∈ I, v m (merge (wotsDomain l) f g)) = ∏ m ∈ I, v m g :=
      Finset.prod_congr rfl fun m hm => by
        have hn : m ≠ l := fun hml => hl (hml ▸ hm)
        exact other hn f g
    simp only [Finset.prod_insert hl, own, he]
    calc
      _ = expectedValue drawTable (v l) *
          expectedValue drawTable (fun g => ∏ m ∈ I, v m g) := by
        simp_rw [mul_comm (v l _), expectedValue_mul_const]
        simp_rw [mul_comm (expectedValue drawTable (fun g => ∏ m ∈ I, v m g)), expectedValue_mul_const]
      _ ≤ _ := mul_le_mul' (search_moment (wotsFor h sk l (layerIndex l t))) ih

private theorem totalMoment_bound :
    (momentCap none * (∏ l : Fin 4, momentCap (some l))) * detMoment ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  refine (mul_le_mul_right detMoment_bound _).trans ?_
  have hreal :
      ((1 + 3122 / 10000 : ℝ) * ((1 + 1675 / 10000) * (1 + 1701 / 10000) *
        (1 + 1441 / 10000) * (1 + 1151 / 10000))) * (2 ^ (14 : Nat) * (17335 / 10000)) ≤ 2 ^ (16 : Nat) := by
    norm_num
  have hcast :
      (momentCap none * (∏ l : Fin 4, momentCap (some l))) *
        ENNReal.ofReal ((2 : ℝ) ^ (14 : Nat) * (17335 / 10000)) =
      ENNReal.ofReal (((1 + 3122 / 10000 : ℝ) * ((1 + 1675 / 10000) * (1 + 1701 / 10000) *
        (1 + 1441 / 10000) * (1 + 1151 / 10000))) * (2 ^ (14 : Nat) * (17335 / 10000))) := by
    rw [Fin.prod_univ_four]
    simp only [momentCap, extraCap, momentExtra, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Nat.cast_ofNat]
    repeat rw [← ENNReal.ofReal_one]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
  rw [hcast]
  simpa only [COMPRESSION_TAIL_PARAMETER, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hreal

private theorem signing_moment (sk : SecretKey) (msg : Message) :
    expectedValue drawTable (fun f => (2 : ENNReal) ^ signExponent (signCompBoundF (extend ∅ f) sk msg)) ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  rw [expectation_merge nonGrind]
  refine (expectedValue_le_of_le drawTable (c := (momentCap none *
    (∏ l : Fin 4, momentCap (some l))) * detMoment) ?_).trans totalMoment_bound
  intro f
  rw [expectation_merge hmsgDomain]
  let s := ftsFor (extend ∅ f) sk msg
  let u (a : FinHash) : ENNReal := stepBase ^ s.steps (extend ∅ a)
  let v (a b : FinHash) : ENNReal :=
    ∏ l : Fin 4, stepBase ^ (wotsFor (extend ∅ f) sk l
      (layerIndex l (ftsPos s (extend ∅ a)))).steps (extend ∅ b)
  calc
    _ ≤ expectedValue drawTable (fun a =>
        expectedValue drawTable (fun b => v a b * (u a * detMoment))) := by
      apply expectedValue_mono
      intro a
      apply expectedValue_mono
      intro b
      have h := sign_under_tables f a b sk msg
      refine (sign_moment_pointwise _ _ _ h).trans_eq ?_
      change detMoment * stepBase ^ (_ + _) = v a b * (u a * detMoment)
      rw [pow_add]
      change detMoment * (u a * stepBase ^ _) = v a b * (u a * detMoment)
      rw [show v a b = stepBase ^ ∑ l : Fin 4,
          (wotsFor (extend ∅ f) sk l (layerIndex l (ftsPos s (extend ∅ a)))).steps (extend ∅ b) from
        Finset.prod_pow_eq_pow_sum _ _ _]
      simp only [mul_assoc, mul_comm]
      rfl
    _ ≤ _ := by
      simp_rw [expectedValue_mul_const]
      calc
        _ ≤ expectedValue drawTable (fun a =>
            (∏ l : Fin 4, momentCap (some l)) * (u a * detMoment)) := by
          apply expectedValue_mono
          intro a
          exact mul_le_mul_left (wots_product_moment _ _ _) _
        _ = (expectedValue drawTable u * (∏ l : Fin 4, momentCap (some l))) * detMoment := by
          simp_rw [← mul_assoc, mul_comm (∏ l : Fin 4, momentCap (some l)), expectedValue_mul_const]
        _ ≤ _ := mul_le_mul_left (mul_le_mul_left (search_moment s) _) _

private theorem honest_keygen_compressions {layout : Layout} {image : Program → Riscv.Image}
    (href : F5OutputRefines layout image) (hcomp : F5CompressionBounds layout image)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((f5Sub layout image).honest sk msg)).compressions .keygen ≤ BUDGET_KEYGEN := by
  simp only [Submission.honest, evalWithAnswerFn_bind, href.1 h sk]
  split <;> simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    Function.update_apply, reduceCtorEq, ↓reduceIte]
  all_goals exact (hcomp.1 h sk).trans keygen_comps_le_budget

private theorem honest_sign_compressions {layout : Layout} {image : Program → Riscv.Image}
    (href : F5OutputRefines layout image) (hcomp : F5CompressionBounds layout image)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((f5Sub layout image).honest sk msg)).compressions .sign ≤ signCompBoundF h sk msg := by
  simp only [Submission.honest, evalWithAnswerFn_bind, href.1 h sk]
  split <;> simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    Function.update_apply, reduceCtorEq, ↓reduceIte]
  all_goals exact hcomp.2 h sk msg

attribute [local irreducible] signCompBoundF

private theorem honest_expectation {layout : Layout} {image : Program → Riscv.Image}
    (hbnd : F5QueriesBounded layout image) (sk : SecretKey) (msg : Message)
    (value : HonestResult → ENNReal) :
    expectedValue (withRandomOracle ((f5Sub layout image).honest sk msg)) value =
      expectedValue drawTable (fun f => value (evalWithAnswerFn (extend ∅ f) ((f5Sub layout image).honest sk msg))) := by
  rw [withRandomOracle, expectation_eq_of_law (eager _ (honest_bounded hbnd sk msg) ∅),
    expectation_bind]
  simp only [expectation_pure]

private theorem signExponent_mono {a b : Nat} (h : a ≤ b) : signExponent a ≤ signExponent b :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- **F5_2871 Compression Budgets:** keygen and signing satisfy `E[2^(16 * N_P / BUDGET_P)] ≤ 2^16`. -/
theorem f5_compressionBudgets {layout : Layout} {image : Program → Riscv.Image}
    (href : F5OutputRefines layout image) (hcomp : F5CompressionBounds layout image)
    (hbnd : F5QueriesBounded layout image) : (f5Sub layout image).CompressionBudgets := by
  intro sk program budget hb
  rw [expectation_bind]
  apply expectedValue_le_of_le
  intro msg
  rw [honest_expectation hbnd]
  cases program <;> simp only [Program.budget, Option.some.injEq, reduceCtorEq] at hb
  · subst budget
    apply expectedValue_le_of_le
    intro f
    exact moment_of_bound _ _ (by decide) (honest_keygen_compressions href hcomp (extend ∅ f) sk msg)
  · subst budget
    refine (expectedValue_mono drawTable ?_).trans (signing_moment sk msg)
    intro f
    exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
      (signExponent_mono (honest_sign_compressions href hcomp (extend ∅ f) sk msg))

/-- Re-export of F5_2871 completeness alongside compression budgets. -/
theorem f5_completeness {layout : Layout} {image : Program → Riscv.Image}
    (loNodeC_valid : ∀ x, Top39.ValidC (loNodeC x)) (loNodeM_valid : ∀ x, Top39.ValidM (loNodeM x))
    (href : F5OutputRefines layout image) (hbnd : F5QueriesBounded layout image) :
    (f5Sub layout image).Completeness :=
  Completeness.f5_completeness loNodeC_valid loNodeM_valid href hbnd


end ShrincsGolfCandidate.F5_2871.Budgets
