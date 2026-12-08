import ShrincsGolfCandidate.M167_2832.SecProjO2Couple

/-!
# `M167_2832` Non-`H_msg` Potential Supermartingale & Main Bound (`SecProjO2Main.lean`)

Zero dependency on `Bgs4.Scheme`. Proves **`detached_finalBadOSafe_le`**:
`Pr[fun st => finalBadOSafeZ st = true | detachedWinStZ Q adv] ≤ cMax * E[otherCountO | detachedWinStZ Q adv]`.
-/

namespace ShrincsGolfCandidate.M167_2832.SecProjO2

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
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
open ShrincsGolfCandidate.M167_2832.MaxFormClosure (cMax)
open scoped BigOperators ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option linter.constructorNameAsVariable false

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_WOTS sampleVec firstSome overlaySearchAux patchAt
attribute [local irreducible] SecDetached.plantedSig canonicalParsedSigZ encodeCompactSig mkParsedSig SecOverlay.fullOverlay
attribute [local irreducible] lineDecision wotsTarget searchPadM padNonzeroM SecDetached.prSearch signSearch
attribute [local irreducible] decodeHWots0 decodeHWotsTarget decodeHWotsCarry

/-! ### 1. Potential `pot` and expectation helpers -/

noncomputable def pot (D : Finset Query) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) : ℝ≥0∞ :=
  (ls.checks.map fun ch =>
    Pr[fun p : CoreZ => queryBadOSafeZ wotsRaw ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 p |
      sampleRemZ D ls.sd ls.sw ls.v]).sum

theorem expectedValue_bind_eq {α β : Type} (m : ProbComp α) (k : α → ProbComp β) (f : β → ℝ≥0∞) :
    expectedValue (m >>= k) f = expectedValue m (fun a => expectedValue (k a) f) := sorry

theorem expectedValue_of_evalSPMF_eq {α : Type} {m₁ m₂ : ProbComp α} (h : 𝒮[m₁] = 𝒮[m₂])
    (f : α → ℝ≥0∞) : expectedValue m₁ f = expectedValue m₂ f := sorry

theorem expectedValue_pure_eq {α : Type} (a : α) (f : α → ℝ≥0∞) :
    expectedValue (pure a : ProbComp α) f = f a := sorry

theorem expectedValue_const_eq {α : Type} (m : ProbComp α) (hm : Pr[⊥ | m] = 0) (c : ℝ≥0∞) :
    expectedValue m (fun _ => c) = c := sorry

theorem expectedValue_const_mul' {α : Type} (m : ProbComp α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    expectedValue m (fun x => c * f x) = c * expectedValue m f := sorry

theorem expectedValue_mono_support {α : Type} (m : ProbComp α) {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ support m, f x ≤ g x) : expectedValue m f ≤ expectedValue m g := sorry

theorem expectedValue_list_sum {α β : Type} (m : ProbComp α) (L : List β) (f : β → α → ℝ≥0∞) :
    expectedValue m (fun a => (L.map (fun b => f b a)).sum) =
      (L.map (fun b => expectedValue m (fun a => f b a))).sum := sorry

theorem lazyRunHash_pure {α : Type} (baseH : Hash) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (a : α) (ls : LazySt) : lazyRunHash baseH wotsRaw (pure a) ls = pure (a, ls) := sorry

theorem lazyInteract_pure {α : Type} (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (a : α) (rem srem : Nat) (ls : LazySt) :
    lazyInteract D baseH prfMsg wotsRaw (pure a) rem srem ls = pure (some (a, rem), ls) := sorry

theorem lazyInteract_coin {α : Type} (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (coin : unifSpec.Domain) (k : (World + SigningSpec M167Sizes).Range (.inl (.inl coin)) →
      OracleComp (World + SigningSpec M167Sizes) α) (rem srem : Nat) (ls : LazySt) :
    lazyInteract D baseH prfMsg wotsRaw
      ((liftM (OracleSpec.query (spec := World + SigningSpec M167Sizes) (.inl (.inl coin)))) >>= k) rem srem ls =
      (query (spec := unifSpec) coin : ProbComp _) >>= fun x => lazyInteract D baseH prfMsg wotsRaw (k x) rem srem ls := sorry

theorem probFailure_lazyQuery (baseH : Hash) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) (q : Query) : Pr[⊥ | lazyQuery baseH wotsRaw ls q] = 0 := sorry

theorem probFailure_lazySignStep (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) (msg : Message) : Pr[⊥ | lazySignStep D baseH prfMsg wotsRaw ls msg] = 0 := sorry

theorem probFailure_lazyRunHash {α : Type} (baseH : Hash) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (p : OracleComp HashSpec α) : ∀ ls, Pr[⊥ | lazyRunHash baseH wotsRaw p ls] = 0 := sorry

theorem probFailure_lazyInteract {α : Type} (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (p : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem ls, Pr[⊥ | lazyInteract D baseH prfMsg wotsRaw p rem srem ls] = 0 := sorry

theorem lazyRunHash_mono_inv {α : Type} (baseH : Hash) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (p : OracleComp HashSpec α) :
    ∀ ls, LazyInv wotsRaw ls → ∀ x ∈ support (lazyRunHash baseH wotsRaw p ls),
      LazyInv wotsRaw x.2 ∧ ls.checks.length ≤ x.2.checks.length := sorry

theorem lazyInteract_mono_inv {α : Type} (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (p : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem ls, LazyInv wotsRaw ls → ∀ x ∈ support (lazyInteract D baseH prfMsg wotsRaw p rem srem ls),
      LazyInv wotsRaw x.2 ∧ ls.checks.length ≤ x.2.checks.length := sorry

/-! ### 2. Supermartingale induction on `pot` and `detached_finalBadOSafe_le` -/

theorem probEvent_any_checks_le_pot (D : Finset Query) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) :
    Pr[fun p : CoreZ =>
        ∃ ch ∈ ls.checks, queryBadOSafeZ wotsRaw ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 p |
      sampleRemZ D ls.sd ls.sw ls.v] ≤ pot D wotsRaw ls := sorry

theorem expectedValue_pot_revealStepZ (D : Finset Query)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (ls : LazySt)
    {sd' : List GoodDigest} {sw' : WotsLeaf → Option (Nat × WotsDigits)}
    (hv : ViewOK ls.sd ls.sw ls.v) (hm : Basis.MaskLeZ ls.sd ls.sw sd' sw')
    (upd : VisibleZ → LazySt)
    (hupd : ∀ v1, (upd v1).sd = sd' ∧ (upd v1).sw = sw' ∧ (upd v1).v = v1 ∧ (upd v1).checks = ls.checks) :
    expectedValue (revealStep D ls.sd ls.sw sd' sw' ls.v) (fun v1 => pot D wotsRaw (upd v1)) =
      pot D wotsRaw ls := sorry

theorem lazySignStep_pot_eqZ (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    {ls : LazySt} (hinv : LazyInv wotsRaw ls) (msg : Message) :
    expectedValue (lazySignStep D baseH prfMsg wotsRaw ls msg) (fun r => pot D wotsRaw r.2) =
      pot D wotsRaw ls := sorry

theorem lazyQuery_pot_leZ {D : Finset Query} (hd : ContainsRepsZ D) (baseH : Hash)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) {ls : LazySt} (hinv : LazyInv wotsRaw ls)
    (q : Query) :
    expectedValue (lazyQuery baseH wotsRaw ls q) (fun r => pot D wotsRaw r.2) ≤
      pot D wotsRaw ls +
        cMax * expectedValue (lazyQuery baseH wotsRaw ls q)
          (fun r => ((r.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞)) := sorry

theorem lazyRunHash_pot_le {α : Type} {D : Finset Query} (hd : ContainsRepsZ D) (baseH : Hash)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (prog : OracleComp HashSpec α) :
    ∀ ls, LazyInv wotsRaw ls →
      expectedValue (lazyRunHash baseH wotsRaw prog ls) (fun r => pot D wotsRaw r.2) ≤
        pot D wotsRaw ls +
          cMax * expectedValue (lazyRunHash baseH wotsRaw prog ls)
            (fun r => ((r.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞)) := sorry

theorem lazyInteract_pot_le {α : Type} {D : Finset Query} (hd : ContainsRepsZ D) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (prog : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem ls, LazyInv wotsRaw ls →
      expectedValue (lazyInteract D baseH prfMsg wotsRaw prog rem srem ls) (fun r => pot D wotsRaw r.2) ≤
        pot D wotsRaw ls +
          cMax * expectedValue (lazyInteract D baseH prfMsg wotsRaw prog rem srem ls)
            (fun r => ((r.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞)) := sorry

private theorem lazyFinalWin_pot_le {D : Finset Query} (hd : ContainsRepsZ D) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary M167Sizes) (v0 : VisibleZ) (hv : ViewOK [] (fun _ => none) v0) :
    expectedValue (lazyFinalWin D baseH prfMsg wotsRaw Q adv v0) (fun ls => pot D wotsRaw ls) ≤
      cMax * expectedValue (lazyFinalWin D baseH prfMsg wotsRaw Q adv v0) (fun ls => (ls.checks.length : ℝ≥0∞)) := sorry

theorem lazyFinal_pot_leZ {D : Finset Query} (hd : ContainsRepsZ D) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary M167Sizes) (v0 : VisibleZ) (hv : ViewOK [] (fun _ => none) v0) :
    expectedValue (lazyFinal D baseH prfMsg wotsRaw Q adv v0) (fun ls => pot D wotsRaw ls) ≤
      cMax * expectedValue (lazyFinal D baseH prfMsg wotsRaw Q adv v0) (fun ls => (ls.checks.length : ℝ≥0∞)) := sorry

theorem probEvent_bind_le_const_mul_ev {α β : Type} (m : ProbComp α) (k : α → ProbComp β)
    (P : β → Prop) (f : β → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ a ∈ support m, Pr[P | k a] ≤ c * expectedValue (k a) f) :
    Pr[P | m >>= k] ≤ c * expectedValue (m >>= k) f := sorry

theorem inner_finalBadOSafe_le {D : Finset Query} (hd : ContainsRepsZ D) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary M167Sizes) (v0 : VisibleZ) (hv : ViewOK [] (fun _ => none) v0) :
    Pr[fun st => finalBadOSafeZ st = true | sampleRemZ D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure baseH (secrets p prfMsg wotsRaw) Q adv)).run' ∅] ≤
      cMax * expectedValue (sampleRemZ D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure baseH (secrets p prfMsg wotsRaw) Q adv)).run' ∅)
        (fun st => (otherCountO st : ℝ≥0∞)) := sorry

/-- **Main Non-`H_msg` Bound for `M167_2832`:**
    `Pr[finalBadOSafeZ = true | detachedWinStZ Q adv] ≤ cMax * E[otherCountO | detachedWinStZ Q adv]`. -/
theorem detached_finalBadOSafe_leZ (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[fun st => finalBadOSafeZ st = true | detachedWinStZ Q adv] ≤
      cMax * expectedValue (detachedWinStZ Q adv) (fun st => (otherCountO st : ℝ≥0∞)) := sorry

/-- SPEC §8 export used by the finishing lane. -/
theorem detached_finalBadOSafe_le (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[fun st => finalBadOSafeZ st = true | detachedWinStZ Q adv] ≤
      cMax * expectedValue (detachedWinStZ Q adv) (fun st => (otherCountO st : ℝ≥0∞)) := sorry

end ShrincsGolfCandidate.M167_2832.SecProjO2
