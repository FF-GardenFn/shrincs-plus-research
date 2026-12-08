-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SecProjHLock

/-!
# `M167_2832` `(H)` Projection Closure (`SecProjHClose.lean`)

Zero dependency on `Bgs4.Scheme`. Assembles the explicit `(H)` projection (`detached_projH_explicit`):
1. `Pr[finalBadH st = true | detachedWinSt Q adv] ≤ E_E[Pr[detBadH covBgs | detGame (Pfam E.e) (Aof E adv Q) Q (2^40)]]`
2. `Pr[BadHalfCasc st.sd | detachedWinSt Q adv] ≤ E_E[Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2^40)]]`
3. `E[otherCount | detachedWinSt Q adv] = E_E[E[#other | detGameO (Pfam E.e) (Aof E adv Q) Q (2^40)]]`
-/

namespace ShrincsGolfCandidate.M167_2832.SecProjH

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.OccComplete
open ShrincsGolfCandidate.M167_2832.Budgets (M167Sizes tableDraw extend idealProgram)
open ShrincsGolfCandidate.M167_2832.SecTransfer
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecHonest
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.M167_2832.SecSignSecrets
open ShrincsGolfCandidate.M167_2832.SecDetached
open ShrincsGolfCandidate.M167_2832.SecR97Eager
open ShrincsGolfCandidate.M167_2832.MaxFormClosure (runO detGameO detGame_eq_detGameO detBadH r97Cost)
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
  (Prm Core Adv detGame ind ind_of ind_of_not probEvent_eq_ev_ind probEvent_bind_eq_ev' ev_congr_S ev_const)
open scoped BigOperators ENNReal

set_option maxHeartbeats 1000000
attribute [local irreducible] SecCircuit.topTrialsM Scheme.searchL3NonzeroM
set_option maxRecDepth 65536
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
attribute [local irreducible] footprint tableDraw extend unifFiber
attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal M_WOTS

/-! ### 1. Expectation and support helpers -/

theorem ev_bind {α β : Type} (mx : ProbComp α) (my : α → ProbComp β) (F : β → ℝ≥0∞) :
    expectedValue (mx >>= my) F = expectedValue mx (fun x => expectedValue (my x) F) := by
  simp only [expectedValue_def, probOutput_bind_eq_tsum]
  calc ∑' b, (∑' a, Pr[= a | mx] * Pr[= b | my a]) * F b
      = ∑' b, ∑' a, Pr[= a | mx] * (Pr[= b | my a] * F b) := by
          refine tsum_congr fun b => ?_
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr fun a => mul_assoc _ _ _
    _ = ∑' a, ∑' b, Pr[= a | mx] * (Pr[= b | my a] * F b) := ENNReal.tsum_comm
    _ = ∑' a, Pr[= a | mx] * ∑' b, Pr[= b | my a] * F b :=
          tsum_congr fun a => ENNReal.tsum_mul_left

theorem ev_congr_support {α : Type} (mx : ProbComp α) {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ support mx, f x = g x) : expectedValue mx f = expectedValue mx g := by
  simp only [expectedValue_def]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ support mx
  · rw [h x hx]
  · rw [probOutput_eq_zero_of_not_mem_support hx, zero_mul, zero_mul]

theorem ev_le_support {α : Type} (mx : ProbComp α) {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ support mx, f x ≤ g x) : expectedValue mx f ≤ expectedValue mx g := by
  simp only [expectedValue_def]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ support mx
  · gcongr; exact h x hx
  · rw [probOutput_eq_zero_of_not_mem_support hx, zero_mul, zero_mul]

theorem probEvent_congr_S {α : Type} {mx my : ProbComp α} (h : 𝒮[mx] = 𝒮[my]) (q : α → Prop) :
    Pr[q | mx] = Pr[q | my] := by
  rw [probEvent_eq_ev_ind, probEvent_eq_ev_ind]
  exact ev_congr_S h _

theorem mem_support_of_evalSPMF_eq {α : Type} {m1 m2 : ProbComp α} (h : 𝒮[m1] = 𝒮[m2]) {x : α} :
    x ∈ support m1 ↔ x ∈ support m2 := by
  have hpo : Pr[= x | m1] = Pr[= x | m2] := by
    rw [← probOutput_evalSPMF, h, probOutput_evalSPMF]
  rw [← not_iff_not, ← probOutput_eq_zero_iff, ← probOutput_eq_zero_iff, hpo]

theorem mem_support_sampleFn {α β : Type} [DecidableEq α] (L : List α) (dflt : β) (m : ProbComp β)
    {f : α → β} (hf : f ∈ support (sampleFn L dflt m)) : ∀ x ∈ L, f x ∈ support m := by
  induction L generalizing f with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
    simp only [sampleFn, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hf
    obtain ⟨v, hv, f0, hf0, rfl⟩ := hf
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxr
    · simpa using hv
    · by_cases hxa : x = a
      · subst hxa; simpa using hv
      · rw [Function.update_of_ne hxa]; exact ih hf0 x hxr

theorem mem_support_unifFiber' {α β : Type} {instF : Fintype α} {instD : DecidableEq β} {instS : SampleableType α}
    (f : α → β) {b : β} (hb : ∃ a', f a' = b) {a : α} (ha : a ∈ support (@unifFiber α β instF instD instS f b)) :
    f a = b :=
  @mem_support_unifFiber α β instF instD instS f b hb a ha

theorem hdec_of_support (ω : Sec) {fib : (RVal × Message) × Option GoodDigest → BitVec 256}
    {T : G97 × Message → Option GoodDigest} (hfib : fib ∈ support (SF ω)) (hT : T ∈ support (ST ω)) :
    ∀ r m, decFam ω (fib ((r, m), T (ofR r, m))) = T (ofR r, m) := by
  intro r m
  unfold ST at hT
  have hTmem : T (ofR r, m) ∈ support (accDist (Pfam ω)) :=
    mem_support_sampleFn _ _ _ hT (ofR r, m) (mem_listT _)
  have hdecMem : T (ofR r, m) ∈ support (decFam ω <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))) :=
    (mem_support_of_evalSPMF_eq (accDist_Pfam ω)).mp hTmem
  rw [support_map] at hdecMem
  obtain ⟨a0, _, ha0⟩ := hdecMem
  unfold SF at hfib
  rw [mem_support_of_evalSPMF_eq (sampleFnD_erase _ listF_nodup _ _ ((r, m), T (ofR r, m)) (mem_listF _))] at hfib
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hfib
  obtain ⟨v, hv, f0, _, rfl⟩ := hfib
  rw [Function.update_self]
  exact mem_support_unifFiber' (decFam ω) ⟨a0, ha0⟩ hv

/-! ### 2. Splitting `sampleFullSecrets` into `sampleEnv` and `innerDraw` -/

theorem accOK_with_prfMsg (e : Sec) (pm : Message → BitVec 256) (gd : GoodDigest) :
    accOK { e with prfMsg := pm } gd = accOK e gd := by
  unfold accOK; rw [plantedWots_congr (ω1 := { e with prfMsg := pm }) (ω2 := e) rfl]

theorem decFam_with_prfMsg (e : Sec) (pm : Message → BitVec 256) :
    decFam { e with prfMsg := pm } = decFam e := by
  funext a
  have sp : ({ e with prfMsg := pm } : Sec).spine = e.spine := rfl
  simp only [decFam, sp, accOK_with_prfMsg]

theorem accF_with_prfMsg (e : Sec) (pm : Message → BitVec 256) :
    accF { e with prfMsg := pm } = accF e := by
  funext a; unfold accF; rw [decFam_with_prfMsg]

theorem Pfam_with_prfMsg (e : Sec) (pm : Message → BitVec 256) :
    Pfam { e with prfMsg := pm } = Pfam e := by
  unfold Pfam distF; rw [accF_with_prfMsg, decFam_with_prfMsg]

theorem SF_with_prfMsg (e : Sec) (pm : Message → BitVec 256) :
    SF { e with prfMsg := pm } = SF e := by
  unfold SF; rw [decFam_with_prfMsg]

theorem ST_with_prfMsg (e : Sec) (pm : Message → BitVec 256) :
    ST { e with prfMsg := pm } = ST e := by
  unfold ST; rw [Pfam_with_prfMsg]

noncomputable def sampleSecNoPm (D : Finset Query) : ProbComp Sec := do
  let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
  let sv ← sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
  let av ← sampleFn (nonRootSites D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let wotsRaw ← sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)
  let v : CircuitVals := ⟨sv, av⟩
  let top ← sampleTopRecord (.ofVals v) (initialTopRows v)
  let z ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  pure { sk, v := CircuitVals.withRoot v z, prfMsg := fun _ => 0, wotsRaw, top }

theorem sampleFullSecrets_split (D : Finset Query) :
    𝒮[sampleFullSecrets M_FTS M_WOTS D] =
      𝒮[sampleSecNoPm D >>= fun e =>
          sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun pm =>
            pure { e with prfMsg := pm }] := by
  unfold sampleFullSecrets sampleFullSecretsForSk sampleSecNoPm
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr'; intro sk
  apply evalSPMF_bind_congr'; intro sv
  apply evalSPMF_bind_congr'; intro av
  let v : CircuitVals := ⟨sv, av⟩
  let rest : ProbComp Sec := do
    let ws ← sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)
    let r ← sampleTopRecord (.ofVals v) (initialTopRows v)
    let z ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
    pure ⟨sk, CircuitVals.withRoot v z, fun _ => 0, ws, r⟩
  have law := swap2 (sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)))
    rest (fun pm e => pure ({ e with prfMsg := pm } : Sec))
  simpa only [rest, v, bind_assoc, pure_bind] using law

noncomputable def sampleEnv (D : Finset Query) (adv : Adversary M167Sizes) : ProbComp Env := do
  let e ← sampleSecNoPm D
  let gN ← SN D
  let fib ← SF e
  let tp ← TS (cb (adv (pkRootOf (e.v.av topRootSite))))
  pure ⟨e, gN, fib, tp⟩

theorem mem_support_sampleEnv_fib (D : Finset Query) (adv : Adversary M167Sizes) {E : Env}
    (hE : E ∈ support (sampleEnv D adv)) : E.fib ∈ support (SF E.e) := by
  unfold sampleEnv at hE
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hE
  obtain ⟨e, _, gN, _, fib, hfib, tp, _, rfl⟩ := hE
  exact hfib

noncomputable def innerDraw (D : Finset Query) (e : Sec) :
    ProbComp ((Message → BitVec 256) × (G97 × Message → Option GoodDigest)) :=
  sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun pm =>
    ST e >>= fun T => pure (pm, T)

theorem mem_support_innerDraw_T (D : Finset Query) (e : Sec)
    {p : (Message → BitVec 256) × (G97 × Message → Option GoodDigest)}
    (hp : p ∈ support (innerDraw D e)) : p.2 ∈ support (ST e) := by
  unfold innerDraw at hp
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨pm, _, T, hT, rfl⟩ := hp
  exact hT

theorem detachedWinSt_eq_env (Q : ℕ) (adv : Adversary M167Sizes) :
    𝒮[detachedWinSt Q adv] =
      𝒮[sampleEnv (allDomain Q adv) adv >>= fun E =>
          innerDraw (allDomain Q adv) E.e >>= fun p =>
            simulateQ (fixed (Hof E p.2)) (detachedFinal (secOf E p.1) Q (advT E.tp adv))] := by
  set D := allDomain Q adv with hD
  unfold detachedWinSt
  trans 𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
      SH D ω >>= fun H => simulateQ (fixed H) (detachedFinal ω Q adv)]
  · apply evalSPMF_bind_congr'; intro ω
    rw [shared_eager_abs (detachedFinal ω Q adv) D
      (footprint_detachedFinal_subset_allDomain ω Q adv) (SH D ω) (hashAbsorbs_SH D ω) ∅]
    apply evalSPMF_bind_congr'; intro H
    rw [overlayC_empty]
  trans 𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
      SH D ω >>= fun H => TS (cb (adv (pkRootOf (ω.v.av topRootSite)))) >>= fun tp =>
        simulateQ (fixed H) (detachedFinal ω Q (advT tp adv))]
  · apply evalSPMF_bind_congr'; intro ω
    apply evalSPMF_bind_congr'; intro H
    exact detachedFinal_tape ω H Q adv _ le_rfl
  rw [R97ProbBase.evalSPMF_bind_left (sampleFullSecrets_split D)]
  unfold sampleEnv innerDraw SH
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr'; intro e
  simp_rw [SF_with_prfMsg, ST_with_prfMsg]
  rw [swap2]
  apply evalSPMF_bind_congr'; intro gN
  rw [swap2]
  apply evalSPMF_bind_congr'; intro fib
  trans 𝒮[sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun pm =>
      TS (cb (adv (pkRootOf (e.v.av topRootSite)))) >>= fun tp =>
        ST e >>= fun T =>
          simulateQ (fixed (mergeH gN fib T)) (detachedFinal ({ e with prfMsg := pm } : Sec) Q (advT tp adv))]
  · apply evalSPMF_bind_congr'; intro pm; exact swap2 _ _ _
  rw [swap2]; rfl

/-! ### 3. Eager R97 bridge (`detGame` & `detGameO`) -/

theorem SR_bind_r0_T {β : Type} (D : Finset Query) (e : Sec)
    (k : (Message → G97) → (G97 × Message → Option GoodDigest) → ProbComp β) :
    𝒮[SR D e >>= fun t => k t.r0 t.T] =
      𝒮[innerDraw D e >>= fun p => k (r0Of p.1) p.2] := by
  unfold SR innerDraw
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr'; intro pm
  apply evalSPMF_bind_congr'; intro T
  exact R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _

theorem detGame_pred_eq_eager (Q : ℕ) (adv : Adversary M167Sizes) (E : Env)
    (P : Core G97 Message GoodDigest → Prop)
    (hP_ob : ∀ c b, P { c with otherBad := b } ↔ P c) :
    Pr[P | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)] =
      expectedValue (innerDraw (allDomain Q adv) E.e) (fun p =>
        ind (P (erun (Pfam E.e) (r0Of p.1) p.2 (Aof E adv Q) Q (2 ^ 40) R97.emptyCore).1)) := by
  classical
  set D := allDomain Q adv
  set OUT : Core G97 Message GoodDigest × ℕ → Bool := fun p => decide (P p.1) with hOUT
  have hOUT_ob : ∀ c b n, OUT ({ c with otherBad := b }, n) = OUT (c, n) := fun c b _ => by
    simp only [OUT, propext (hP_ob c b)]
  have heag := runO_eager (absorbs_SR D E.e (mem_listMsg_allDomain Q adv))
    (Aof E adv Q) Q (2 ^ 40) R97.emptyCore OUT hOUT_ob
  have hLHS : Pr[P | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)] =
      Pr[= true | runO (Pfam E.e) (Aof E adv Q) Q (2 ^ 40) ⟨R97.emptyCore, [], []⟩ >>=
        fun p => pure (OUT (p.1.core, p.2))] := by
    rw [detGame_eq_detGameO]
    unfold detGameO
    simp only [bind_assoc, pure_bind, R97.initSt]
    rw [← probEvent_eq_eq_probOutput, probEvent_bind_eq_ev', probEvent_bind_eq_ev']
    refine congrArg (expectedValue _) (funext fun p => ?_)
    simp only [probEvent_pure, OUT, decide_eq_true_eq]
  rw [hLHS, ← probEvent_eq_eq_probOutput, probEvent_congr_S heag]
  simp_rw [ext_empty]
  rw [probEvent_congr_S (SR_bind_r0_T D E.e (fun r0 T =>
    pure (OUT (erun (Pfam E.e) r0 T (Aof E adv Q) Q (2 ^ 40) R97.emptyCore))))]
  rw [probEvent_bind_eq_ev']
  refine congrArg (expectedValue _) (funext fun p => ?_)
  rw [probEvent_pure]
  by_cases h : P (erun (Pfam E.e) (r0Of p.1) p.2 (Aof E adv Q) Q (2 ^ 40) R97.emptyCore).1
  · rw [ind_of h]; simp only [OUT, decide_eq_true h, if_true]
  · rw [ind_of_not h]; simp only [OUT, decide_eq_false h, Bool.false_eq_true, if_false]

theorem detGameO_other_eq_eager (Q : ℕ) (adv : Adversary M167Sizes) (E : Env) :
    expectedValue (detGameO (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)) (fun p => (p.2 : ℝ≥0∞)) =
      expectedValue (innerDraw (allDomain Q adv) E.e) (fun p =>
        ((erun (Pfam E.e) (r0Of p.1) p.2 (Aof E adv Q) Q (2 ^ 40) R97.emptyCore).2 : ℝ≥0∞)) := by
  set D := allDomain Q adv
  have heag := runO_eager (absorbs_SR D E.e (mem_listMsg_allDomain Q adv))
    (Aof E adv Q) Q (2 ^ 40) R97.emptyCore (fun p => p.2) (fun _ _ _ => rfl)
  have hLHS : expectedValue (detGameO (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)) (fun p => (p.2 : ℝ≥0∞)) =
      expectedValue (runO (Pfam E.e) (Aof E adv Q) Q (2 ^ 40) ⟨R97.emptyCore, [], []⟩ >>=
        fun p => pure p.2) (fun n => (n : ℝ≥0∞)) := by
    unfold detGameO
    simp only [R97.initSt, ev_bind, expectedValue_pure]
  rw [hLHS, ev_congr_S heag]
  simp_rw [ext_empty]
  rw [ev_congr_S (SR_bind_r0_T D E.e (fun r0 T =>
    pure (erun (Pfam E.e) r0 T (Aof E adv Q) Q (2 ^ 40) R97.emptyCore).2))]
  rw [ev_bind]
  simp only [expectedValue_pure]

/-! ### 4. Explicit `(H)` + `BadHalfCasc` + `#other` Projection Theorem -/

theorem good_badH_le {X : ProbComp DetState} {r : Core G97 Message GoodDigest × ℕ} (hG : Good X r 0) :
    Pr[fun st => finalBadH st = true | X] ≤ ind (detBadH covBgs r.1) := by
  by_cases h : detBadH covBgs r.1
  · rw [ind_of h]; exact probEvent_le_one
  · rw [ind_of_not h, probEvent_eq_ev_ind]
    have hz : expectedValue X (fun st => ind (finalBadH st = true)) = expectedValue X (fun _ => 0) :=
      ev_congr_support X fun s hs => ind_of_not fun hb => h ((hG s hs).1 hb)
    rw [hz, ev_const]

theorem good_badHalfCasc_le {X : ProbComp DetState} {r : Core G97 Message GoodDigest × ℕ} (hG : Good X r 0) :
    Pr[fun st => BadHalfCasc st.sd | X] ≤ ind (BadHalfCasc r.1.sd) := by
  by_cases h : BadHalfCasc r.1.sd
  · rw [ind_of h]; exact probEvent_le_one
  · rw [ind_of_not h, probEvent_eq_ev_ind]
    have hz : expectedValue X (fun st => ind (BadHalfCasc st.sd)) = expectedValue X (fun _ => 0) :=
      ev_congr_support X fun s hs => ind_of_not fun hb => h ((hG s hs).2.1 hb)
    rw [hz, ev_const]

theorem good_otherCount_eq {X : ProbComp DetState} {r : Core G97 Message GoodDigest × ℕ} (hG : Good X r 0) :
    expectedValue X (fun st => (otherCount st : ℝ≥0∞)) = (r.2 : ℝ≥0∞) := by
  have hc : expectedValue X (fun st => (otherCount st : ℝ≥0∞)) = expectedValue X (fun _ => (r.2 : ℝ≥0∞)) :=
    ev_congr_support X fun s hs => by rw [(hG s hs).2.2, zero_add]
  rw [hc, ev_const]

/-- **Explicit `(H)` + `BadHalfCasc` + `#other` projection for `M167_2832`.** -/
theorem detached_projH_explicit (adv : Adversary M167Sizes) (Q : ℕ) :
    Pr[fun st => finalBadH st = true | detachedWinSt Q adv] ≤
      expectedValue (sampleEnv (allDomain Q adv) adv)
        (fun E => Pr[detBadH covBgs | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)]) ∧
    Pr[fun st => BadHalfCasc st.sd | detachedWinSt Q adv] ≤
      expectedValue (sampleEnv (allDomain Q adv) adv)
        (fun E => Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)]) ∧
    expectedValue (detachedWinSt Q adv) (fun st => (otherCount st : ℝ≥0∞)) =
      expectedValue (sampleEnv (allDomain Q adv) adv)
        (fun E => expectedValue (detGameO (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)) (fun p => (p.2 : ℝ≥0∞))) := by
  set D := allDomain Q adv with hD
  have hwin := detachedWinSt_eq_env Q adv
  refine ⟨?_, ?_, ?_⟩
  · rw [probEvent_congr_S hwin, probEvent_bind_eq_ev']
    refine ev_le_support (sampleEnv D adv) fun E hE => ?_
    rw [probEvent_bind_eq_ev', detGame_pred_eq_eager Q adv E (detBadH covBgs) (fun _ _ => Iff.rfl)]
    refine ev_le_support (innerDraw D E.e) fun p hp => ?_
    have hdec := hdec_of_support E.e (mem_support_sampleEnv_fib D adv hE) (mem_support_innerDraw_T D E.e hp)
    exact good_badH_le (lock_final E p.1 p.2 hdec adv Q)
  · rw [probEvent_congr_S hwin, probEvent_bind_eq_ev']
    refine ev_le_support (sampleEnv D adv) fun E hE => ?_
    rw [probEvent_bind_eq_ev', detGame_pred_eq_eager Q adv E (fun c => BadHalfCasc c.sd) (fun _ _ => Iff.rfl)]
    refine ev_le_support (innerDraw D E.e) fun p hp => ?_
    have hdec := hdec_of_support E.e (mem_support_sampleEnv_fib D adv hE) (mem_support_innerDraw_T D E.e hp)
    exact good_badHalfCasc_le (lock_final E p.1 p.2 hdec adv Q)
  · rw [ev_congr_S hwin, ev_bind]
    refine ev_congr_support (sampleEnv D adv) fun E hE => ?_
    rw [ev_bind, detGameO_other_eq_eager Q adv E]
    refine ev_congr_support (innerDraw D E.e) fun p hp => ?_
    have hdec := hdec_of_support E.e (mem_support_sampleEnv_fib D adv hE) (mem_support_innerDraw_T D E.e hp)
    exact good_otherCount_eq (lock_final E p.1 p.2 hdec adv Q)

/-- Marginalizing a possibly dependent continuation that always returns the
same observation. All samplers here are total, including the exhausted tag. -/
private theorem drop_unobserved {α β : Type} (m : ProbComp α) (k : α → ProbComp β) (x : β)
    (law : ∀ a, 𝒮[k a] = 𝒮[(pure x : ProbComp β)]) :
    𝒮[m >>= k] = 𝒮[(pure x : ProbComp β)] :=
  (evalSPMF_bind_congr' m law).trans
    (R97ProbBase.evalSPMF_bind_const_of_probFailure_zero m (VarDecomp.probFailure_probComp _) _)

theorem sampleEnv_wotsRaw_law (D : Finset Query) (adv : Adversary M167Sizes) :
    𝒮[(fun E : Env => E.e.wotsRaw) <$> sampleEnv D adv] =
      𝒮[sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)] := by
  unfold sampleEnv sampleSecNoPm
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp]
  trans 𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun _ =>
      sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun _ =>
        sampleFn (nonRootSites D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ =>
          sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun wotsRaw => pure wotsRaw]
  · apply evalSPMF_bind_congr'; intro sk
    apply evalSPMF_bind_congr'; intro sv
    apply evalSPMF_bind_congr'; intro av
    apply evalSPMF_bind_congr'; intro wotsRaw
    apply drop_unobserved; intro r
    apply drop_unobserved; intro z
    apply drop_unobserved; intro gN
    apply drop_unobserved; intro fib
    apply drop_unobserved; intro tp
    rfl
  · rw [R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
    rw [R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
    rw [R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
    simp

end ShrincsGolfCandidate.M167_2832.SecProjH
