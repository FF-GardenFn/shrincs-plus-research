import ShrincsGolfCandidate.M167_2832.SecProjHLock
import ShrincsGolfCandidate.M167_2832.SecProjO2Factor

/-!
# `M167_2832` `(H)` Projection Closure (`SecProjHClose.lean`)

Zero dependency on `Bgs4.Scheme`. Assembles the explicit `(H)` projection (`detached_projH_explicit`):
1. `Pr[finalBadH st = true | detachedWinStZ Q adv] ≤ E_E[Pr[detBadH covBgs | detGame (Pfam E.e) (Aof E adv Q) Q (2^40)]]`
2. `Pr[BadHalfCasc st.sd | detachedWinStZ Q adv] ≤ E_E[Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2^40)]]`
3. `E[otherCount | detachedWinStZ Q adv] = E_E[E[#other | detGameO (Pfam E.e) (Aof E adv Q) Q (2^40)]]`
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
set_option maxRecDepth 65536
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
attribute [local irreducible] footprint tableDraw extend unifFiber sampleFullSecrets
  Scheme.searchPadM Scheme.padNonzeroM
attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal M_WOTS

/-! ### 1. Expectation and support helpers -/

theorem ev_bind {α β : Type} (mx : ProbComp α) (my : α → ProbComp β) (F : β → ℝ≥0∞) :
    expectedValue (mx >>= my) F = expectedValue mx (fun x => expectedValue (my x) F) := sorry

theorem ev_congr_support {α : Type} (mx : ProbComp α) {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ support mx, f x = g x) : expectedValue mx f = expectedValue mx g := sorry

theorem ev_le_support {α : Type} (mx : ProbComp α) {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ support mx, f x ≤ g x) : expectedValue mx f ≤ expectedValue mx g := sorry

theorem probEvent_congr_S {α : Type} {mx my : ProbComp α} (h : 𝒮[mx] = 𝒮[my]) (q : α → Prop) :
    Pr[q | mx] = Pr[q | my] := sorry

theorem mem_support_of_evalSPMF_eq {α : Type} {m1 m2 : ProbComp α} (h : 𝒮[m1] = 𝒮[m2]) {x : α} :
    x ∈ support m1 ↔ x ∈ support m2 := sorry

theorem mem_support_sampleFn {α β : Type} [DecidableEq α] (L : List α) (dflt : β) (m : ProbComp β)
    {f : α → β} (hf : f ∈ support (sampleFn L dflt m)) : ∀ x ∈ L, f x ∈ support m := sorry

theorem mem_support_unifFiber' {α β : Type} {instF : Fintype α} {instD : DecidableEq β} {instS : SampleableType α}
    (f : α → β) {b : β} (hb : ∃ a', f a' = b) {a : α} (ha : a ∈ support (@unifFiber α β instF instD instS f b)) :
    f a = b := sorry

theorem hdec_of_support (ω : Sec) {fib : (RVal × Message) × Option GoodDigest → BitVec 256}
    {T : G97 × Message → Option GoodDigest} (hfib : fib ∈ support (SF ω)) (hT : T ∈ support (ST ω)) :
    ∀ r m, decFam ω (fib ((r, m), T (ofR r, m))) = T (ofR r, m) := sorry

/-! ### 2. Splitting `sampleFullSecrets` into `sampleEnv` and `innerDraw` -/

theorem SF_with_prfMsg (e : Sec) (pm : Message → BitVec 256) :
    SF { e with prfMsg := pm } = SF e := sorry

theorem ST_with_prfMsg (e : Sec) (pm : Message → BitVec 256) :
    ST { e with prfMsg := pm } = ST e := sorry

/-- Forget only the salts. In particular this projects the original joint law of raw
    labels and stopped records, including duplicates and exhausted blocks. -/
noncomputable def sampleSecNoPm (D : Finset Query) : ProbComp Sec :=
  (fun e : Sec => { e with prfMsg := fun _ => 0 }) <$> sampleFullSecrets M_FTS M_WOTS D

private theorem omit_draw {α β : Type} (m : ProbComp α) (k : α → ProbComp β) (p : ProbComp β)
    (h : ∀ a, 𝒮[k a] = 𝒮[p]) : 𝒮[m >>= k] = 𝒮[p] := sorry

theorem sampleFullSecrets_split (D : Finset Query) :
    𝒮[sampleFullSecrets M_FTS M_WOTS D] =
      𝒮[sampleSecNoPm D >>= fun e =>
          sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun pm =>
            pure { e with prfMsg := pm }] := sorry

noncomputable def sampleEnv (D : Finset Query) (adv : Adversary M167Sizes) : ProbComp Env := do
  let e ← sampleSecNoPm D
  let gN ← SN D
  let fib ← SF e
  let tp ← TS (cb (adv (pkRootOf (e.v.av topRootSite))))
  pure ⟨e, gN, fib, tp⟩

noncomputable abbrev sampleEnvZ := sampleEnv

theorem mem_support_sampleEnv_fib (D : Finset Query) (adv : Adversary M167Sizes) {E : Env}
    (hE : E ∈ support (sampleEnv D adv)) : E.fib ∈ support (SF E.e) := sorry

noncomputable def innerDraw (D : Finset Query) (e : Sec) :
    ProbComp ((Message → BitVec 256) × (G97 × Message → Option GoodDigest)) :=
  sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun pm =>
    ST e >>= fun T => pure (pm, T)

theorem mem_support_innerDraw_T (D : Finset Query) (e : Sec)
    {p : (Message → BitVec 256) × (G97 × Message → Option GoodDigest)}
    (hp : p ∈ support (innerDraw D e)) : p.2 ∈ support (ST e) := sorry

theorem detachedWinSt_eq_env (Q : ℕ) (adv : Adversary M167Sizes) :
    𝒮[detachedWinStZ Q adv] =
      𝒮[sampleEnv (allDomain Q adv) adv >>= fun E =>
          innerDraw (allDomain Q adv) E.e >>= fun p =>
            simulateQ (fixed (Hof E p.2)) (detachedFinal (secOf E p.1) Q (advT E.tp adv))] := sorry

/-! ### 3. Eager R97 bridge (`detGame` & `detGameO`) -/

theorem SR_bind_r0_T {β : Type} (D : Finset Query) (e : Sec)
    (k : (Message → G97) → (G97 × Message → Option GoodDigest) → ProbComp β) :
    𝒮[SR D e >>= fun t => k t.r0 t.T] =
      𝒮[innerDraw D e >>= fun p => k (r0Of p.1) p.2] := sorry

theorem detGame_pred_eq_eager (Q : ℕ) (adv : Adversary M167Sizes) (E : Env)
    (P : Core G97 Message GoodDigest → Prop)
    (hP_ob : ∀ c b, P { c with otherBad := b } ↔ P c) :
    Pr[P | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)] =
      expectedValue (innerDraw (allDomain Q adv) E.e) (fun p =>
        ind (P (erun (Pfam E.e) (r0Of p.1) p.2 (Aof E adv Q) Q (2 ^ 40) R97.emptyCore).1)) := sorry

theorem detGameO_other_eq_eager (Q : ℕ) (adv : Adversary M167Sizes) (E : Env) :
    expectedValue (detGameO (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)) (fun p => (p.2 : ℝ≥0∞)) =
      expectedValue (innerDraw (allDomain Q adv) E.e) (fun p =>
        ((erun (Pfam E.e) (r0Of p.1) p.2 (Aof E adv Q) Q (2 ^ 40) R97.emptyCore).2 : ℝ≥0∞)) := sorry

/-! ### 4. Explicit `(H)` + `BadHalfCasc` + `#other` Projection Theorem -/

theorem good_badH_le {X : ProbComp DetState} {r : Core G97 Message GoodDigest × ℕ} (hG : Good X r 0) :
    Pr[fun st => finalBadH st = true | X] ≤ ind (detBadH covBgs r.1) := sorry

theorem good_badHalfCasc_le {X : ProbComp DetState} {r : Core G97 Message GoodDigest × ℕ} (hG : Good X r 0) :
    Pr[fun st => BadHalfCasc st.sd | X] ≤ ind (BadHalfCasc r.1.sd) := sorry

theorem good_otherCount_eq {X : ProbComp DetState} {r : Core G97 Message GoodDigest × ℕ} (hG : Good X r 0) :
    expectedValue X (fun st => (otherCount st : ℝ≥0∞)) = (r.2 : ℝ≥0∞) := sorry

/-- **Explicit `(H)` + `BadHalfCasc` + `#other` projection for `M167_2832`.** -/
theorem detached_projH_explicit (adv : Adversary M167Sizes) (Q : ℕ) :
    Pr[fun st => finalBadH st = true | detachedWinStZ Q adv] ≤
      expectedValue (sampleEnv (allDomain Q adv) adv)
        (fun E => Pr[detBadH covBgs | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)]) ∧
    Pr[fun st => BadHalfCasc st.sd | detachedWinStZ Q adv] ≤
      expectedValue (sampleEnv (allDomain Q adv) adv)
        (fun E => Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)]) ∧
    expectedValue (detachedWinStZ Q adv) (fun st => (otherCount st : ℝ≥0∞)) =
      expectedValue (sampleEnv (allDomain Q adv) adv)
        (fun E => expectedValue (detGameO (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)) (fun p => (p.2 : ℝ≥0∞))) := sorry

theorem detached_projH_explicitZ (adv : Adversary M167Sizes) (Q : ℕ) :
    Pr[fun st => finalBadH st = true | detachedWinStZ Q adv] ≤
      expectedValue (sampleEnvZ (allDomain Q adv) adv)
        (fun E => Pr[detBadH covBgs | detGame (PfamZ E.e) (Aof E adv Q) Q (2 ^ 40)]) ∧
    Pr[fun st => BadHalfCasc st.sd | detachedWinStZ Q adv] ≤
      expectedValue (sampleEnvZ (allDomain Q adv) adv)
        (fun E => Pr[fun c => BadHalfCasc c.sd | detGame (PfamZ E.e) (Aof E adv Q) Q (2 ^ 40)]) ∧
    expectedValue (detachedWinStZ Q adv) (fun st => (otherCount st : ℝ≥0∞)) =
      expectedValue (sampleEnvZ (allDomain Q adv) adv)
        (fun E => expectedValue (detGameO (PfamZ E.e) (Aof E adv Q) Q (2 ^ 40)) (fun p => (p.2 : ℝ≥0∞))) := sorry

/-- Every observation of the key, raw labels and complete stopped records has
    its original joint law. The environment replaces just the salt function. -/
theorem sampleEnv_observeZ {α : Type} (D : Finset Query) (adv : Adversary M167Sizes) (f : Sec → α) :
    𝒮[(fun E : Env => f E.e) <$> sampleEnvZ D adv] =
      𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun e => pure (f { e with prfMsg := fun _ => 0 })] := sorry

theorem sampleEnv_wotsRaw_law (D : Finset Query) (adv : Adversary M167Sizes) :
    𝒮[(fun E : Env => E.e.wotsRaw) <$> sampleEnv D adv] =
      𝒮[sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)] := sorry

theorem sampleEnv_wotsRaw_lawZ (D : Finset Query) (adv : Adversary M167Sizes) :
    𝒮[(fun E : Env => E.e.wotsRaw) <$> sampleEnvZ D adv] =
      𝒮[sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)] := sorry

end ShrincsGolfCandidate.M167_2832.SecProjH
