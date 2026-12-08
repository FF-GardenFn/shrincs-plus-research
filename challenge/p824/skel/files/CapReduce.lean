import ShrincsGolfCandidate.M167_2832.SecTransfer

/-!
# Cap reduction for the 2,822-byte signer

The strict memo signer and the plain signer use the same selected heap, salt and
layer outputs on `PadGood`. Their first difference then witnesses the live cap
event. Count *good mismatches* under the original table draw and apply
`Budgets.fiber_cap_bound` once, for the existential over all messages.
-/

namespace ShrincsGolfCandidate.M167_2832.CapReduce

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Budgets
open ShrincsGolfCandidate.M167_2832.SecTransfer
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] buildL3HeapM ordinaryL3HeapM searchPadM padNonzeroM
  searchLoop htSubtreeM htSubtreeCapM htLeafM htLeafSkipM htLayerFailsAt
  frozenNode htTreeNode canonL3Heap bgsSignFtsM signHtLayerWith signHtLayerM
  signAttemptWith signAttemptTotalM signAttemptM signTryLoopMemo signTryLoopPlain

/-! ### 1. Program-agreement transfer on `gameTrimmedWithSk` -/

private theorem interactTrimmed_eq_of_sign_agree {α : Type} (p1 p2 : Programs M167Sizes)
    (h : Hash) (sk : SecretKey)
    (hsign : ∀ msg, evalWithAnswerFn h (p1 .sign (sk, msg)) = evalWithAnswerFn h (p2 .sign (sk, msg)))
    (a : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem log,
      simulateQ (fixed h) (interactTrimmed p1 sk a rem srem log) =
        simulateQ (fixed h) (interactTrimmed p2 sk a rem srem log) := sorry

theorem gameTrimmedWithSk_eq_of_sign_agree (p1 p2 : Programs M167Sizes) (Q : Nat)
    (adv : Adversary M167Sizes) (h : Hash) (sk : SecretKey)
    (hkg : p1 .keygen sk = p2 .keygen sk)
    (hvf : ∀ msg pk sig, p1 .verify (msg, pk, sig) = p2 .verify (msg, pk, sig))
    (hsign : ∀ msg, evalWithAnswerFn h (p1 .sign (sk, msg)) = evalWithAnswerFn h (p2 .sign (sk, msg))) :
    simulateQ (fixed h) (gameTrimmedWithSk p1 Q adv sk) =
      simulateQ (fixed h) (gameTrimmedWithSk p2 Q adv sk) := sorry

/-! ### 2. `signIdeal ≠ signIdealPlain → CapEv` -/

private theorem gd_htLeafAt_eq_htLeaf' (gd : GoodDigest) {l : Nat} (hl : l < 4) :
    gd.htLeafAt l = htLeaf l (htPosToNat gd.htPos) := sorry

private def LayerRefines (strict : PadResult (Option HtOut)) (plain : Option HtOut) : Prop :=
  ∀ o, strict = .found o → plain = o

private theorem layer_common_bind {α : Type} (h : Hash) {p : OracleComp HashSpec α}
    {f : α → OracleComp HashSpec (PadResult (Option HtOut))}
    {g : α → OracleComp HashSpec (Option HtOut)}
    (next : ∀ a, LayerRefines (evalWithAnswerFn h (f a)) (evalWithAnswerFn h (g a))) :
    LayerRefines (evalWithAnswerFn h (p >>= f)) (evalWithAnswerFn h (p >>= g)) := sorry

/-- The callbacks in DEF receive the same witnesses. A strict found result
determines the entire plain output, even without a global goodness premise. -/
private theorem layer_found_eq_plain (h : Hash) (seed : BitVec 128) (hp : L3Heap)
    (gd : GoodDigest) (ly : Nat) (x y : Node) :
    LayerRefines (evalWithAnswerFn h (signHtLayerM seed hp gd ly x y))
      (evalWithAnswerFn h (signHtLayerWith none some some seed hp gd ly x y)) := sorry

/-- Specialize the one-layer SC specification at the actual physical tree.
Only exhaustion needs a witness from the key-wide hypothesis. -/
private theorem layer_on_good (h : Hash) (sk : SecretKey) (gd : GoodDigest)
    {ly : Nat} (hly : ly < D_LAYERS) (x y : Node) (hg : PadGood h sk) :
    let seed := skSeedOf sk
    let hp := canonL3Heap h seed
    let out := evalWithAnswerFn h (signHtLayerWith none some some seed hp gd ly x y)
    evalWithAnswerFn h (signHtLayerM seed hp gd ly x y) = .found out ∧
      match out with
      | none => htLayerFailsAt h seed ly (htTree ly gd.posNat) (gd.htLeafAt ly) x y
      | some (_, _, _, _, _, nextL, nextR) =>
        ¬ htLayerFailsAt h seed ly (htTree ly gd.posNat) (gd.htLeafAt ly) x y ∧
          (ly < 3 → (nextL, nextR) = htCanonCur h seed gd (ly + 1)) := sorry

/-- Lift the strict/plain equality of one layer through the attempt's two
continuations. The two evaluations are compared only after replacing the
strict result by a constructor; a WOTS miss names this layer. -/
private theorem layer_cont_agrees (h : Hash) (l : Nat)
    (strict : OracleComp HashSpec (PadResult (Option HtOut)))
    (plain : OracleComp HashSpec (Option HtOut))
    (ks : HtOut → OracleComp HashSpec (PadResult (Sum Nat CompactSig)))
    (kp : HtOut → OracleComp HashSpec (Sum Nat CompactSig))
    (hl : evalWithAnswerFn h strict = .found (evalWithAnswerFn h plain))
    (hk : ∀ out, evalWithAnswerFn h (ks out) = .found (evalWithAnswerFn h (kp out))) :
    evalWithAnswerFn h (do
      match ← strict with
      | .exhausted => pure .exhausted
      | .found none => pure (.found (.inl l))
      | .found (some out) => ks out) =
    PadResult.found (evalWithAnswerFn h (do
      match ← plain with
      | none => pure (.inl l)
      | some out => kp out)) := sorry

/-- On a good key all four layer calls agree, including the auth lists that
are passed to the compact encoder. This is an equality of outputs, not just
of acceptance bits. -/
theorem eval_signAttemptM_eq_total_good (h : Hash) (sk : SecretKey) (r : RVal)
    (gd : GoodDigest) (hg : PadGood h sk) :
    evalWithAnswerFn h (signAttemptM (skSeedOf sk) (canonL3Heap h (skSeedOf sk)) r gd) =
      .found (evalWithAnswerFn h (signAttemptTotalM (skSeedOf sk) (canonL3Heap h (skSeedOf sk)) r gd)) := sorry

/-- Peel a layer from a successful totalized attempt. All programs here are
variables: rewriting the outer bind cannot unfold a search or a tree build. -/
private theorem layer_of_returned (h : Hash) (l : Nat) (p : OracleComp HashSpec (Option HtOut))
    (k : HtOut → OracleComp HashSpec (Sum Nat CompactSig)) (sig : CompactSig)
    (he : evalWithAnswerFn h (do
      match ← p with
      | none => pure (.inl l)
      | some out => k out) = .inr sig) :
    ∃ out, evalWithAnswerFn h p = some out ∧ evalWithAnswerFn h (k out) = .inr sig := sorry

/-- On a returned path each actual WOTS query used the canonical pair for
its physical position. In particular the layer above a searched child used
the two frozen halves of that child. -/
private theorem no_layerFails_of_returned (h : Hash) (sk : SecretKey) (r : RVal)
    (gd : GoodDigest) (hg : PadGood h sk) (sig : CompactSig)
    (ha : evalWithAnswerFn h
      (signAttemptTotalM (skSeedOf sk) (canonL3Heap h (skSeedOf sk)) r gd) = .inr sig) :
    ∀ l, l < D_LAYERS → ¬ layerFails h (skSeedOf sk) l gd.htPos := sorry

/-- A WOTS failure prevents signing at this position. Structural exhaustion
is not a rejection witness: the strict statement therefore needs PadGood. -/
theorem eval_signAttemptM_is_inl_of_layerFails (h : Hash) (sk : SecretKey) (r : RVal)
    (gd : GoodDigest) (hg : PadGood h sk) {l : Nat} (hl : l < D_LAYERS)
    (hf : layerFails h (skSeedOf sk) l gd.htPos) :
    ∃ fl, evalWithAnswerFn h (signAttemptM (skSeedOf sk) (canonL3Heap h (skSeedOf sk)) r gd) =
      .found (.inl fl) := sorry

private theorem eval_after_hash {α : Type} (h : Hash) (q : Query)
    (k : BitVec 256 → OracleComp HashSpec α) :
    evalWithAnswerFn h (hQuery q >>= k) = evalWithAnswerFn h (k (h q)) := sorry

/-- On a structurally good table, disagreement implies a valid cap pattern
before the first good digest. Induction is on the remaining message fuel. -/
theorem cap_diff_link_good (D : Finset Query) (sk : SecretKey) (glo : Dlo D → BitVec 256)
    (gm : Dm D → BitVec 256) (gw : Dw D → BitVec 256) (msg : Message)
    (hg : PadGood (hOf D glo gm gw) sk) :
    ∀ fuel i k badL3 badL2, MemoSoundFull (hOf D glo gm gw) (skSeedOf sk) badL3 badL2 → k ≤ REJ_CAP →
      evalWithAnswerFn (hOf D glo gm gw)
        (signTryLoopMemo (skSeedOf sk) msg (l3Fix D (skSeedOf sk) glo) (rFix D sk glo msg) fuel i k badL3 badL2) ≠
      evalWithAnswerFn (hOf D glo gm gw)
        (signTryLoopPlain (skSeedOf sk) msg (l3Fix D (skSeedOf sk) glo) (rFix D sk glo msg) fuel i) →
      ∃ β ∈ Pats (memoOf badL3 badL2) (REJ_CAP + 1 - k),
        EB (DecPos (targetFnFix D (skSeedOf sk) glo) (goodPos D (skSeedOf sk) glo gw))
          (β.map (fun b => DecPos (targetFnFix D (skSeedOf sk) glo) (hitPos D (skSeedOf sk) glo gw b)))
          ((List.range' i fuel).map (fun c => hOf D glo gm gw (wireHMsg (rAt (rFix D sk glo msg) c) msg))) := sorry

theorem sign_ne_implies_CapEvZ (D : Finset Query) (hfts : Q_fts ⊆ D) (sk : SecretKey)
    (glo : Dlo D → BitVec 256) (gm : Dm D → BitVec 256) (gw : Dw D → BitVec 256) (msg : Message)
    (hg : PadGood (hOf D glo gm gw) sk)
    (hne : evalWithAnswerFn (hOf D glo gm gw) (signIdeal sk msg) ≠
      evalWithAnswerFn (hOf D glo gm gw) (signIdealPlain sk msg)) :
    CapEv D hfts sk glo msg gm gw := sorry

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal

/-! ### 3. Count good mismatches on the original eager table. -/

theorem padGood_hOf_iff (D : Finset Query) (sk : SecretKey) (glo : Dlo D → BitVec 256)
    (gm : Dm D → BitVec 256) (gw : Dw D → BitVec 256) :
    PadGood (hOf D glo gm gw) sk ↔ PadGood (hLo D glo) sk := sorry

open Classical in
private theorem prob_table_fiber_cap (sk : SecretKey) (D : Finset Query)
    (hfts : Q_fts ⊆ D) (hht : Q_ht ⊆ D) (E : Hash → Prop)
    (incl : ∀ (glo : Dlo D → BitVec 256) (gm : Dm D → BitVec 256) (gw : Dw D → BitVec 256),
      E (hOf D glo gm gw) →
        ConcBad32 D hht (skSeedOf sk) glo gw ∨ ∃ msg : Message, CapEv D hfts sk glo msg gm gw) :
    Pr[fun g => E (extend D ∅ g) | tableDraw D] ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := sorry

/-- The indicator is inside the event on the full table. There is no
normalization by the probability that the physical trees have winners. -/
theorem prob_exists_signIdeal_ne_plain_good (sk : SecretKey) (D : Finset Query)
    (hfts : Q_fts ⊆ D) (hht : Q_ht ⊆ D) :
    Pr[fun g => PadGood (extend D ∅ g) sk ∧ ∃ msg : Message,
      evalWithAnswerFn (extend D ∅ g) (signIdeal sk msg) ≠
        evalWithAnswerFn (extend D ∅ g) (signIdealPlain sk msg) | tableDraw D] ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := sorry

private theorem prob_mask_add {α : Type} (p : ProbComp α) (P G : α → Prop) :
    Pr[P | p] ≤ Pr[fun x => G x ∧ P x | p] + Pr[fun x => ¬ G x | p] := sorry

/-- Unmasked mismatch also includes fatal lower exhaustion. -/
theorem prob_exists_signIdeal_ne_plain (sk : SecretKey) (D : Finset Query)
    (hfts : Q_fts ⊆ D) (hht : Q_ht ⊆ D) (hpad : padStructuralDomain ⊆ D) :
    Pr[fun g => ∃ msg : Message, evalWithAnswerFn (extend D ∅ g) (signIdeal sk msg) ≠
        evalWithAnswerFn (extend D ∅ g) (signIdealPlain sk msg) | tableDraw D] ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal epsPad := sorry

theorem shared_event_add_le {α : Type} (p1 p2 : OracleComp World α) (E : α → Prop)
    (D : Finset Query) (h1 : SecTransfer.footprint p1 ⊆ D) (h2 : SecTransfer.footprint p2 ⊆ D)
    (Bad : (D → BitVec 256) → Prop)
    (hagree : ∀ g, ¬ Bad g →
      simulateQ (fixed (extend D ∅ g)) p1 = simulateQ (fixed (extend D ∅ g)) p2) :
    Pr[E | (simulateQ shared p1).run' ∅] ≤
      Pr[E | (simulateQ shared p2).run' ∅] + Pr[Bad | tableDraw D] := sorry

/-- Both continuations keep the very same good-key indicator. Signing
agreement is needed only if that indicator is true and no message differs. -/
theorem trimmed_ideal_good_le_plain (adv : Adversary M167Sizes) (Q : Nat) (D : Finset Query)
    (hfts : Q_fts ⊆ D) (hht : Q_ht ⊆ D) :
    Pr[= true | trimmedGood D idealProgram Q adv] ≤
      Pr[= true | trimmedGood D (progWith signPlain) Q adv] + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := sorry

/-- Handoff to the enlarged domain in SecDetachedA. The right side still
masks the plain game on the sampled key. No pad premise on the game or the
adversary survives; the one exceptional mass is BUD's unconditional bound. -/
theorem real_le_trimmed_plain_good (adv : Adversary M167Sizes) (Q : Nat) (D : Finset Query)
    (hd : SecTransfer.footprint (gameTrimmed idealProgram Q adv) ⊆ D)
    (hfts : Q_fts ⊆ D) (hht : Q_ht ⊆ D) (hpad : padStructuralDomain ⊆ D) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      Pr[= true | trimmedGood D (progWith signPlain) Q adv] +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal epsPad := sorry

/-- The rounded allowance used in the two final budget ranges. -/
theorem real_le_trimmed_plain_good_pow (adv : Adversary M167Sizes) (Q : Nat) (D : Finset Query)
    (hd : SecTransfer.footprint (gameTrimmed idealProgram Q adv) ⊆ D)
    (hfts : Q_fts ⊆ D) (hht : Q_ht ⊆ D) (hpad : padStructuralDomain ⊆ D) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      Pr[= true | trimmedGood D (progWith signPlain) Q adv] +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal ((1 / 2 : ℝ) ^ 157) := sorry

/-- Unmasked corollary of the cap comparison, with both exceptional masses.
Use the preceding masked theorem for the detached-game reduction. -/
theorem trimmed_ideal_le_plain (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] ≤
      Pr[= true | (simulateQ shared (gameTrimmed (progWith signPlain) Q adv)).run' ∅] +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal epsPad := sorry

end ShrincsGolfCandidate.M167_2832.CapReduce
