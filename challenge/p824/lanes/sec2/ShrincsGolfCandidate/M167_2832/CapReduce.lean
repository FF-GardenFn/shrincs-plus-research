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
        simulateQ (fixed h) (interactTrimmed p2 sk a rem srem log) := by
  induction a using OracleComp.inductionOn with
  | pure x => intro _ _ _; rfl
  | query_bind q k ih =>
    intro rem srem log
    cases q with
    | inl wq =>
      cases wq with
      | inl coin =>
        change (query (spec := unifSpec) coin >>= fun x =>
            simulateQ (fixed h) (interactTrimmed p1 sk (k x) rem srem log)) =
          (query (spec := unifSpec) coin >>= fun x =>
            simulateQ (fixed h) (interactTrimmed p2 sk (k x) rem srem log))
        exact bind_congr fun x => ih x rem srem log
      | inr hq =>
        by_cases hrem : rem = 0
        · change simulateQ (fixed h) (if rem = 0 then pure none else _) =
            simulateQ (fixed h) (if rem = 0 then pure none else _)
          rw [if_pos hrem, if_pos hrem]
        · change simulateQ (fixed h) (if rem = 0 then pure none else _) =
            simulateQ (fixed h) (if rem = 0 then pure none else _)
          rw [if_neg hrem, if_neg hrem, simulateQ_bind, simulateQ_spec_query,
            simulateQ_bind, simulateQ_spec_query]
          change (pure (h hq) >>= fun ans => simulateQ (fixed h) (interactTrimmed p1 sk (k ans) (rem - 1) srem log)) =
            (pure (h hq) >>= fun ans => simulateQ (fixed h) (interactTrimmed p2 sk (k ans) (rem - 1) srem log))
          rw [pure_bind, pure_bind]
          exact ih (h hq) (rem - 1) srem log
    | inr msg =>
      by_cases hstop : rem = 0 ∨ srem = 0
      · change simulateQ (fixed h) (if rem = 0 ∨ srem = 0 then pure none else _) =
          simulateQ (fixed h) (if rem = 0 ∨ srem = 0 then pure none else _)
        rw [if_pos hstop, if_pos hstop]
      · change simulateQ (fixed h) (if rem = 0 ∨ srem = 0 then pure none else _) =
          simulateQ (fixed h) (if rem = 0 ∨ srem = 0 then pure none else _)
        rw [if_neg hstop, if_neg hstop, simulateQ_bind, simulateQ_fixed_liftM,
          simulateQ_bind, simulateQ_fixed_liftM, pure_bind, pure_bind, hsign msg]
        exact ih _ (rem - 1) (srem - 1) _

theorem gameTrimmedWithSk_eq_of_sign_agree (p1 p2 : Programs M167Sizes) (Q : Nat)
    (adv : Adversary M167Sizes) (h : Hash) (sk : SecretKey)
    (hkg : p1 .keygen sk = p2 .keygen sk)
    (hvf : ∀ msg pk sig, p1 .verify (msg, pk, sig) = p2 .verify (msg, pk, sig))
    (hsign : ∀ msg, evalWithAnswerFn h (p1 .sign (sk, msg)) = evalWithAnswerFn h (p2 .sign (sk, msg))) :
    simulateQ (fixed h) (gameTrimmedWithSk p1 Q adv sk) =
      simulateQ (fixed h) (gameTrimmedWithSk p2 Q adv sk) := by
  unfold gameTrimmedWithSk
  rw [simulateQ_bind, simulateQ_fixed_liftM, simulateQ_bind, simulateQ_fixed_liftM, hkg, pure_bind, pure_bind]
  cases evalWithAnswerFn h (p2 .keygen sk) with
  | none => rfl
  | some pk =>
    rw [simulateQ_bind, simulateQ_bind, interactTrimmed_eq_of_sign_agree p1 p2 h sk hsign]
    apply bind_congr; intro res
    cases res with
    | none => rfl
    | some t =>
      rcases t with ⟨fin, log, remAfter⟩
      cases fin with
      | none => rfl
      | some forgery =>
        simp only [simulateQ_fixed_liftM, verifyTrimmed, hvf]

/-! ### 2. `signIdeal ≠ signIdealPlain → CapEv` -/

private theorem gd_htLeafAt_eq_htLeaf' (gd : GoodDigest) {l : Nat} (hl : l < 4) :
    gd.htLeafAt l = htLeaf l (htPosToNat gd.htPos) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact (htLeaf_htPosToNat_0 gd.htPos).symm
  · exact (htLeaf_htPosToNat_1 gd.htPos).symm
  · exact (htLeaf_htPosToNat_2 gd.htPos).symm
  · exact (htLeaf_htPosToNat_3 gd.htPos).symm

private def LayerRefines (strict : PadResult (Option HtOut)) (plain : Option HtOut) : Prop :=
  ∀ o, strict = .found o → plain = o

private theorem layer_common_bind {α : Type} (h : Hash) {p : OracleComp HashSpec α}
    {f : α → OracleComp HashSpec (PadResult (Option HtOut))}
    {g : α → OracleComp HashSpec (Option HtOut)}
    (next : ∀ a, LayerRefines (evalWithAnswerFn h (f a)) (evalWithAnswerFn h (g a))) :
    LayerRefines (evalWithAnswerFn h (p >>= f)) (evalWithAnswerFn h (p >>= g)) := by
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind]
  exact next _

/-- The callbacks in DEF receive the same witnesses. A strict found result
determines the entire plain output, even without a global goodness premise. -/
private theorem layer_found_eq_plain (h : Hash) (seed : BitVec 128) (hp : L3Heap)
    (gd : GoodDigest) (ly : Nat) (x y : Node) :
    LayerRefines (evalWithAnswerFn h (signHtLayerM seed hp gd ly x y))
      (evalWithAnswerFn h (signHtLayerWith none some some seed hp gd ly x y)) := by
  unfold signHtLayerM
  rw [signHtLayerWith_eq (.found none : PadResult (Option HtOut))
        (fun out => .found (some out)) (fun _ => .exhausted) seed hp gd ly x y,
      signHtLayerWith_eq (none : Option HtOut) some some seed hp gd ly x y]
  apply layer_common_bind h
  intro choice
  simp only [evalWithAnswerFn_pure]
  cases choice with
  | wotsMiss => exact fun _ eq => PadResult.found.inj eq
  | usable out => exact fun _ eq => PadResult.found.inj eq
  | padMiss out => intro o eq; cases eq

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
          (ly < 3 → (nextL, nextR) = htCanonCur h seed gd (ly + 1)) := by
  dsimp only
  cases hs : evalWithAnswerFn h (signHtLayerM (skSeedOf sk) (canonL3Heap h (skSeedOf sk)) gd ly x y) with
  | exhausted =>
    obtain ⟨_, hen, lose⟩ := eval_signHtLayerM_spec h (skSeedOf sk) gd hly x y .exhausted hs
    obtain ⟨w, win⟩ := hg gd ⟨ly, hly⟩ hen
    rw [lose] at win
    cases win
  | found o =>
    have hp := layer_found_eq_plain h (skSeedOf sk) (canonL3Heap h (skSeedOf sk)) gd ly x y o hs
    have spec := eval_signHtLayerM_spec h (skSeedOf sk) gd hly x y (.found o) hs
    rw [hp]
    refine ⟨Eq.refl _, ?_⟩
    cases o with
    | none => exact spec
    | some out =>
      rcases out with ⟨ctr, a0, s1, chains, auth, nextL, nextR⟩
      obtain ⟨ok, _, _, _, _, _, _, _, halves, _⟩ := spec
      exact ⟨ok, fun low => Prod.ext (halves low).1 (halves low).2⟩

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
      | some out => kp out)) := by
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, hl]
  cases evalWithAnswerFn h plain with
  | none => rw [evalWithAnswerFn_pure, evalWithAnswerFn_pure]
  | some out => exact hk out

/-- On a good key all four layer calls agree, including the auth lists that
are passed to the compact encoder. This is an equality of outputs, not just
of acceptance bits. -/
theorem eval_signAttemptM_eq_total_good (h : Hash) (sk : SecretKey) (r : RVal)
    (gd : GoodDigest) (hg : PadGood h sk) :
    evalWithAnswerFn h (signAttemptM (skSeedOf sk) (canonL3Heap h (skSeedOf sk)) r gd) =
      .found (evalWithAnswerFn h (signAttemptTotalM (skSeedOf sk) (canonL3Heap h (skSeedOf sk)) r gd)) := by
  unfold signAttemptM signAttemptTotalM signAttemptWith
  conv_lhs => rw [evalWithAnswerFn_bind]
  conv_rhs => rw [evalWithAnswerFn_bind]
  generalize evalWithAnswerFn h (bgsSignFtsM (skSeedOf sk) gd) = b
  rcases b with ⟨⟨bL, bR⟩, guard, edges, merkle⟩
  apply layer_cont_agrees h 0 _ _ _ _ (layer_on_good h sk gd (by decide : 0 < 4) bL bR hg).1
  rintro ⟨_, _, _, _, _, x0, y0⟩
  apply layer_cont_agrees h 1 _ _ _ _ (layer_on_good h sk gd (by decide : 1 < 4) x0 y0 hg).1
  rintro ⟨_, _, _, _, _, x1, y1⟩
  apply layer_cont_agrees h 2 _ _ _ _ (layer_on_good h sk gd (by decide : 2 < 4) x1 y1 hg).1
  rintro ⟨_, _, _, _, _, x2, y2⟩
  apply layer_cont_agrees h 3 _ _ _ _ (layer_on_good h sk gd (by decide : 3 < 4) x2 y2 hg).1
  rintro ⟨_, _, _, _, _, _, _⟩
  rw [evalWithAnswerFn_pure, evalWithAnswerFn_pure]

/-- Peel a layer from a successful totalized attempt. All programs here are
variables: rewriting the outer bind cannot unfold a search or a tree build. -/
private theorem layer_of_returned (h : Hash) (l : Nat) (p : OracleComp HashSpec (Option HtOut))
    (k : HtOut → OracleComp HashSpec (Sum Nat CompactSig)) (sig : CompactSig)
    (he : evalWithAnswerFn h (do
      match ← p with
      | none => pure (.inl l)
      | some out => k out) = .inr sig) :
    ∃ out, evalWithAnswerFn h p = some out ∧ evalWithAnswerFn h (k out) = .inr sig := by
  rw [evalWithAnswerFn_bind] at he
  cases hp : evalWithAnswerFn h p with
  | none => rw [hp, evalWithAnswerFn_pure] at he; cases he
  | some out =>
    rw [hp] at he
    exact ⟨out, rfl, he⟩

/-- On a returned path each actual WOTS query used the canonical pair for
its physical position. In particular the layer above a searched child used
the two frozen halves of that child. -/
private theorem no_layerFails_of_returned (h : Hash) (sk : SecretKey) (r : RVal)
    (gd : GoodDigest) (hg : PadGood h sk) (sig : CompactSig)
    (ha : evalWithAnswerFn h
      (signAttemptTotalM (skSeedOf sk) (canonL3Heap h (skSeedOf sk)) r gd) = .inr sig) :
    ∀ l, l < D_LAYERS → ¬ layerFails h (skSeedOf sk) l gd.htPos := by
  have hbgs := (eval_bgsSignFtsM_spec h (skSeedOf sk) gd).1
  unfold signAttemptTotalM signAttemptWith at ha
  rw [evalWithAnswerFn_bind] at ha
  generalize evalWithAnswerFn h (bgsSignFtsM (skSeedOf sk) gd) = b at ha hbgs
  rcases b with ⟨⟨bL, bR⟩, guard, edges, merkle⟩
  obtain ⟨⟨_, _, _, _, _, x0, y0⟩, e0, ha1⟩ := layer_of_returned h 0
    (signHtLayerWith none some some (skSeedOf sk) (canonL3Heap h (skSeedOf sk)) gd 0 bL bR) _ sig ha
  obtain ⟨⟨_, _, _, _, _, x1, y1⟩, e1, ha2⟩ := layer_of_returned h 1
    (signHtLayerWith none some some (skSeedOf sk) (canonL3Heap h (skSeedOf sk)) gd 1 x0 y0) _ sig ha1
  obtain ⟨⟨_, _, _, _, _, x2, y2⟩, e2, ha3⟩ := layer_of_returned h 2
    (signHtLayerWith none some some (skSeedOf sk) (canonL3Heap h (skSeedOf sk)) gd 2 x1 y1) _ sig ha2
  obtain ⟨⟨_, _, _, _, _, _, _⟩, e3, _⟩ := layer_of_returned h 3
    (signHtLayerWith none some some (skSeedOf sk) (canonL3Heap h (skSeedOf sk)) gd 3 x2 y2) _ sig ha3
  have s0 := (layer_on_good h sk gd (by decide : 0 < 4) bL bR hg).2
  have s1 := (layer_on_good h sk gd (by decide : 1 < 4) x0 y0 hg).2
  have s2 := (layer_on_good h sk gd (by decide : 2 < 4) x1 y1 hg).2
  have s3 := (layer_on_good h sk gd (by decide : 3 < 4) x2 y2 hg).2
  rw [e0] at s0; rw [e1] at s1; rw [e2] at s2; rw [e3] at s3
  let seed := skSeedOf sk
  have p0 : (bL, bR) = htCanonCur h seed gd 0 := hbgs
  have p1 := s0.2 (by decide : 0 < 3)
  have p2 := s1.2 (by decide : 1 < 3)
  have p3 := s2.2 (by decide : 2 < 3)
  have step (l : Nat) (hl : l < D_LAYERS) (x y : Node)
      (pair : (x,y) = htCanonCur h seed gd l)
      (ok : ¬ htLayerFailsAt h seed l (htTree l gd.posNat) (gd.htLeafAt l) x y)
      (cur : htCanonCurPos h seed l gd.htPos = htCanonCur h seed gd l) :
      ¬ layerFails h seed l gd.htPos := by
    unfold layerFails
    rw [cur, ← pair, ← gd_htLeafAt_eq_htLeaf' gd hl]
    exact ok
  intro l hl
  have cases4 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases cases4 with rfl | rfl | rfl | rfl
  · exact step 0 hl _ _ p0 s0.1 (by rfl)
  · exact step 1 hl _ _ p1 s1.1 (by rfl)
  · exact step 2 hl _ _ p2 s2.1 (by rfl)
  · exact step 3 hl _ _ p3 s3.1 (by rfl)

/-- A WOTS failure prevents signing at this position. Structural exhaustion
is not a rejection witness: the strict statement therefore needs PadGood. -/
theorem eval_signAttemptM_is_inl_of_layerFails (h : Hash) (sk : SecretKey) (r : RVal)
    (gd : GoodDigest) (hg : PadGood h sk) {l : Nat} (hl : l < D_LAYERS)
    (hf : layerFails h (skSeedOf sk) l gd.htPos) :
    ∃ fl, evalWithAnswerFn h (signAttemptM (skSeedOf sk) (canonL3Heap h (skSeedOf sk)) r gd) =
      .found (.inl fl) := by
  have he := eval_signAttemptM_eq_total_good h sk r gd hg
  cases ht : evalWithAnswerFn h (signAttemptTotalM (skSeedOf sk) (canonL3Heap h (skSeedOf sk)) r gd) with
  | inl fl => rw [ht] at he; exact ⟨fl, he⟩
  | inr sig => exact (no_layerFails_of_returned h sk r gd hg sig ht l hl hf).elim

private theorem eval_after_hash {α : Type} (h : Hash) (q : Query)
    (k : BitVec 256 → OracleComp HashSpec α) :
    evalWithAnswerFn h (hQuery q >>= k) = evalWithAnswerFn h (k (h q)) := by
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]

attribute [local irreducible] l3Fix authTopStrip decodeHMsgTarget

-- At zero the memo is unused. Reduce just this case, without generating
-- the successor equation or opening its union over Blocks.
private theorem nil_mem_Pats_zero (m : MemoPR) : [] ∈ Pats m 0 := by
  have hz : Pats m 0 = {[]} := by
    delta Pats
    rfl'
  rw [hz]
  exact Finset.mem_singleton_self _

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
          ((List.range' i fuel).map (fun c => hOf D glo gm gw (wireHMsg (rAt (rFix D sk glo msg) c) msg))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ hne
    exact (hne (by rw [signTryLoopMemo, signTryLoopPlain])).elim
  | succ fuel ih =>
    intro i k badL3 badL2 hm hk hne
    set h := hOf D glo gm gw
    set skSeed := skSeedOf sk
    set tf := targetFnFix D skSeed glo
    have notGood : ∀ gd, decodeHMsgTarget tf (h (wireHMsg (rAt (rFix D sk glo msg) i) msg)) = some gd →
        (∃ l, l < D_LAYERS ∧ layerFails h skSeed l gd.htPos) →
        ¬ DecPos tf (goodPos D skSeed glo gw) (h (wireHMsg (rAt (rFix D sk glo msg) i) msg)) := by
      rintro gd hd ⟨l, hl, hf⟩ ⟨gd', hd', hgood⟩
      rw [hd] at hd'; cases hd'
      exact hgood l hl ((layerFails_hOf_m D glo gm (fun _ => 0) gw skSeed l gd.htPos).mp hf)
    have extR : ∀ β : List (Nat × Nat),
        ¬ DecPos tf (goodPos D skSeed glo gw) (h (wireHMsg (rAt (rFix D sk glo msg) i) msg)) →
        EB (DecPos tf (goodPos D skSeed glo gw))
          (β.map (fun b => DecPos tf (hitPos D skSeed glo gw b)))
          ((List.range' (i + 1) fuel).map (fun c => h (wireHMsg (rAt (rFix D sk glo msg) c) msg))) →
        EB (DecPos tf (goodPos D skSeed glo gw))
          (β.map (fun b => DecPos tf (hitPos D skSeed glo gw b)))
          (h (wireHMsg (rAt (rFix D sk glo msg) i) msg) ::
            (List.range' (i + 1) fuel).map (fun c => h (wireHMsg (rAt (rFix D sk glo msg) c) msg))) := by
      intro β hnu hE; cases β with | nil => trivial | cons b β => exact Or.inr ⟨hnu, hE⟩
    rw [List.range'_succ, List.map_cons]
    rw [signTryLoopMemo, signTryLoopPlain, eval_after_hash, eval_after_hash] at hne
    -- Substitute the hash answer and the local targetFn in both continuations.
    dsimp only at hne
    cases hd : decodeHMsgTarget tf (h (wireHMsg (rAt (rFix D sk glo msg) i) msg)) with
    | none =>
      have hd' : decodeHMsgTarget (fun lf3 => (authTopStrip ((l3Fix D skSeed glo).topSib lf3)).2)
          (h (wireHMsg (rAt (rFix D sk glo msg) i) msg)) = none := hd
      rw [hd'] at hne
      have hnu : ¬ DecPos tf (goodPos D skSeed glo gw) (h (wireHMsg (rAt (rFix D sk glo msg) i) msg)) := by
        rintro ⟨gd', hd0, _⟩; rw [hd] at hd0; cases hd0
      obtain ⟨β, hβ, hE⟩ := ih (i + 1) k badL3 badL2 hm hk hne
      exact ⟨β, hβ, extR β hnu hE⟩
    | some gd =>
      have hd' : decodeHMsgTarget (fun lf3 => (authTopStrip ((l3Fix D skSeed glo).topSib lf3)).2)
          (h (wireHMsg (rAt (rFix D sk glo msg) i) msg)) = some gd := hd
      rw [hd'] at hne; dsimp only at hne
      have hl3Eq : l3Fix D skSeed glo = canonL3Heap h skSeed := (canonL3Heap_hOf D skSeed glo gm gw).symm
      by_cases hs : (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) = true
      · rw [if_pos hs] at hne
        have hfail : ∃ l, l < D_LAYERS ∧ layerFails h skSeed l gd.htPos := by
          simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hs
          rcases hs with h3 | h2
          · exact ⟨3, by decide, (layerFails_3_iff h skSeed gd.htPos).mpr (hm.1 _ h3).2⟩
          · exact ⟨2, by decide, (layerFails_2_iff h skSeed gd.htPos).mpr (hm.2 _ h2).2.2⟩
        obtain ⟨l, hl, hfl⟩ := hfail
        obtain ⟨fl, hsfl⟩ := eval_signAttemptM_is_inl_of_layerFails h sk (rAt (rFix D sk glo msg) i) gd hg hl hfl
        have he := eval_signAttemptM_eq_total_good h sk (rAt (rFix D sk glo msg) i) gd hg
        have hflEq := PadResult.found.inj (he.symm.trans hsfl)
        rw [evalWithAnswerFn_bind, hl3Eq, hflEq] at hne; dsimp only at hne
        rw [← hl3Eq] at hne
        have hnu := notGood gd hd ⟨l, hl, hfl⟩
        obtain ⟨β, hβ, hE⟩ := ih (i + 1) k badL3 badL2 hm hk hne
        exact ⟨β, hβ, extR β hnu hE⟩
      · rw [if_neg hs, evalWithAnswerFn_bind, evalWithAnswerFn_bind, hl3Eq] at hne
        have ha := eval_signAttemptM_eq_total_good h sk (rAt (rFix D sk glo msg) i) gd hg
        cases ht : evalWithAnswerFn h (signAttemptTotalM skSeed (canonL3Heap h skSeed) (rAt (rFix D sk glo msg) i) gd) with
        | inr sig =>
          rw [ht] at ha
          rw [ha, ht] at hne
          exact (hne (Eq.refl (some sig))).elim
        | inl fl =>
          rw [ht] at ha
          rw [ha, ht] at hne; dsimp only at hne
          obtain ⟨hfl, hf⟩ := eval_signAttemptM_inl_spec h sk hg (rAt (rFix D sk glo msg) i) gd fl ha
          have hhit : DecPos tf (hitPos D skSeed glo gw (fl, posPref fl gd.htPos))
              (h (wireHMsg (rAt (rFix D sk glo msg) i) msg)) :=
            ⟨gd, hd, rfl, (layerFails_hOf_m D glo gm (fun _ => 0) gw skSeed fl gd.htPos).mp hf⟩
          have hB : (fl, posPref fl gd.htPos) ∈ Blocks := mem_Blocks.mpr ⟨hfl, posPref_lt hfl gd.htPos⟩
          have hok : okB (memoOf badL3 badL2) (fl, posPref fl gd.htPos) := by
            simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, not_or] at hs
            constructor
            · intro h2; subst h2; unfold memoOf
              simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
              intro p hp hpeq
              have hpR := hm.2 p hp
              have hg2 : gd.lf2.val < 512 := gd.lf2.isLt
              have hg3 : gd.lf3.val < 416 := gd.lf3.isLt
              simp only [GoodDigest.htPos, posPref] at hpeq
              have heq : p = (gd.lf3.val, gd.lf2.val) := Prod.ext (by omega) (by omega)
              exact hs.2 (heq ▸ hp)
            · intro h3; subst h3; unfold memoOf
              simp only [List.mem_toFinset, GoodDigest.htPos, posPref]
              exact hs.1
          by_cases hcap : k + 1 > REJ_CAP
          · refine ⟨[(fl, posPref fl gd.htPos)], ?_, Or.inl ⟨hhit, trivial⟩⟩
            rw [show REJ_CAP + 1 - k = 0 + 1 by omega, mem_Pats_cons]
            exact ⟨hB, hok, nil_mem_Pats_zero _⟩
          · rw [if_neg hcap, ← hl3Eq] at hne
            have hm' : MemoSoundFull h skSeed
                (if fl = 3 then gd.lf3.val :: badL3 else badL3)
                (if fl = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2) := by
              constructor
              · intro lf3 hmem; split_ifs at hmem with h3
                · rcases List.mem_cons.mp hmem with rfl | hmem'
                  · exact ⟨gd.lf3.isLt, (layerFails_3_iff h skSeed gd.htPos).mp (h3 ▸ hf)⟩
                  · exact hm.1 _ hmem'
                · exact hm.1 _ hmem
              · intro p hmem; split_ifs at hmem with h2
                · rcases List.mem_cons.mp hmem with rfl | hmem'
                  · exact ⟨gd.lf3.isLt, gd.lf2.isLt, (layerFails_2_iff h skSeed gd.htPos).mp (h2 ▸ hf)⟩
                  · exact hm.2 _ hmem'
                · exact hm.2 _ hmem
            obtain ⟨β, hβ, hE'⟩ := ih (i + 1) (k + 1) _ _ hm' (by omega) hne
            refine ⟨(fl, posPref fl gd.htPos) :: β, ?_, Or.inl ⟨hhit, hE'⟩⟩
            rw [show REJ_CAP + 1 - k = (REJ_CAP + 1 - (k + 1)) + 1 by omega, mem_Pats_cons, ← memoB_memoOf]
            exact ⟨hB, hok, hβ⟩

theorem sign_ne_implies_CapEvZ (D : Finset Query) (hfts : Q_fts ⊆ D) (sk : SecretKey)
    (glo : Dlo D → BitVec 256) (gm : Dm D → BitVec 256) (gw : Dw D → BitVec 256) (msg : Message)
    (hg : PadGood (hOf D glo gm gw) sk)
    (hne : evalWithAnswerFn (hOf D glo gm gw) (signIdeal sk msg) ≠
      evalWithAnswerFn (hOf D glo gm gw) (signIdealPlain sk msg)) :
    CapEv D hfts sk glo msg gm gw := by
  let gd := gdAtPos (repPos 3 0)
  obtain ⟨w, hw⟩ := hg gd (3 : Fin D_LAYERS) (by decide)
  have win : padOutcome (hOf D glo gm gw) (skSeedOf sk) 3 0 = .found w := by
    change padOutcome (hOf D glo gm gw) (skSeedOf sk) 3 (htTree 3 gd.posNat) = .found w at hw
    rwa [(gd_htTree_eq gd).1] at hw
  unfold signIdeal signIdealPlain at hne
  rw [eval_signMemoWithFuel_found (hOf D glo gm gw) sk msg M_FTS win,
      eval_signPlainWithFuel_found (hOf D glo gm gw) sk msg M_FTS win] at hne
  have hr : rOfAns (hOf D glo gm gw (wirePrfMsg (skPrfOf sk) msg)) = rFix D sk glo msg := by
    exact congrArg rOfAns (hOf_tag_lt3 D glo gm gw _ (by rw [queryTag_wirePrfMsg]; decide))
  rw [hr, canonL3Heap_hOf D (skSeedOf sk) glo gm gw] at hne
  obtain ⟨β, hβ, hE⟩ := cap_diff_link_good D sk glo gm gw msg hg M_FTS 0 0 [] []
    (memoSoundFull_empty _ _) (Nat.zero_le _) hne
  have emptyMemo : memoOf [] [] = MemoPR.empty := by simp [memoOf, MemoPR.empty]
  exact ⟨β, by simpa only [emptyMemo, Nat.sub_zero] using hβ,
    by rw [qsm_map D hfts sk glo gm gw msg]; exact hE⟩

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal

/-! ### 3. Count good mismatches on the original eager table. -/

theorem padGood_hOf_iff (D : Finset Query) (sk : SecretKey) (glo : Dlo D → BitVec 256)
    (gm : Dm D → BitVec 256) (gw : Dw D → BitVec 256) :
    PadGood (hOf D glo gm gw) sk ↔ PadGood (hLo D glo) sk :=
  SecTransfer.padGoodH_congr (fun q hq => hOf_tag_lt3 D glo gm gw q (by omega)) sk

open Classical in
private theorem prob_table_fiber_cap (sk : SecretKey) (D : Finset Query)
    (hfts : Q_fts ⊆ D) (hht : Q_ht ⊆ D) (E : Hash → Prop)
    (incl : ∀ (glo : Dlo D → BitVec 256) (gm : Dm D → BitVec 256) (gw : Dw D → BitVec 256),
      E (hOf D glo gm gw) →
        ConcBad32 D hht (skSeedOf sk) glo gw ∨ ∃ msg : Message, CapEv D hfts sk glo msg gm gw) :
    Pr[fun g => E (extend D ∅ g) | tableDraw D] ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := by
  let _ : SampleableType (D → BitVec 256) := tableSampler D
  have hunif : tableDraw D = ($ᵗ (D → BitVec 256) : ProbComp (D → BitVec 256)) := rfl
  rw [hunif, probEvent_uniformSample]
  have hfiber : ∀ glo : Dlo D → BitVec 256,
      (Fintype.card {ghi : Dhi D → BitVec 256 //
          E (extend D ∅ ((splitD D).symm (glo, ghi)))} : ENNReal) /
        (Fintype.card (Dhi D → BitVec 256) : ENNReal) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := by
    intro glo
    have hc : Fintype.card {ghi : Dhi D → BitVec 256 //
          E (extend D ∅ ((splitD D).symm (glo, ghi)))} =
        Fintype.card {p : (Dm D → BitVec 256) × (Dw D → BitVec 256) //
          E (hOf D glo p.1 p.2)} :=
      Fintype.card_congr ((splitH D).subtypeEquiv fun ghi => by
        simp only [hOf, Prod.mk.eta, Equiv.symm_apply_apply])
    have hleCard : (Fintype.card {p : (Dm D → BitVec 256) × (Dw D → BitVec 256) //
          E (hOf D glo p.1 p.2)} : ENNReal) ≤
        (Fintype.card {p : (Dm D → BitVec 256) × (Dw D → BitVec 256) //
          ConcBad32 D hht (skSeedOf sk) glo p.2 ∨ ∃ msg : Message, CapEv D hfts sk glo msg p.1 p.2} : ENNReal) := by
      exact_mod_cast Fintype.card_le_of_injective
        (f := fun (x : {p : (Dm D → BitVec 256) × (Dw D → BitVec 256) //
            E (hOf D glo p.1 p.2)}) =>
          (⟨x.1, incl glo x.1.1 x.1.2 x.2⟩ :
            {p : (Dm D → BitVec 256) × (Dw D → BitVec 256) //
              ConcBad32 D hht (skSeedOf sk) glo p.2 ∨ ∃ msg : Message, CapEv D hfts sk glo msg p.1 p.2}))
        (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))
    have hden : Fintype.card (Dhi D → BitVec 256) =
        Fintype.card (Dm D → BitVec 256) * Fintype.card (Dw D → BitVec 256) := by
      rw [Fintype.card_congr (splitH D), Fintype.card_prod]
    rw [hc, hden, Nat.cast_mul]
    exact ENNReal.div_le_of_le_mul (hleCard.trans (fiber_cap_bound D hfts hht sk glo))
  let eAll : {g : D → BitVec 256 //
      E (extend D ∅ g)} ≃
      (glo : Dlo D → BitVec 256) × {ghi : Dhi D → BitVec 256 //
        E (extend D ∅ ((splitD D).symm (glo, ghi)))} := {
    toFun := fun ⟨g, hg⟩ =>
      ⟨(splitD D g).1, ⟨(splitD D g).2, by simpa [(splitD D).symm_apply_apply] using hg⟩⟩
    invFun := fun ⟨glo, ⟨ghi, hgh⟩⟩ => ⟨(splitD D).symm (glo, ghi), hgh⟩
    left_inv := fun ⟨g, _⟩ => Subtype.ext ((splitD D).symm_apply_apply g)
    right_inv := fun ⟨glo, ⟨ghi, _⟩⟩ => by
      have h1 : (splitD D ((splitD D).symm (glo, ghi))).1 = glo := congrArg Prod.fst ((splitD D).apply_symm_apply (glo, ghi))
      have h2 : (splitD D ((splitD D).symm (glo, ghi))).2 = ghi := congrArg Prod.snd ((splitD D).apply_symm_apply (glo, ghi))
      exact Sigma.ext h1 ((Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [h1])).mpr h2) }
  have hcardAll : (Fintype.card {g : D → BitVec 256 //
      E (extend D ∅ g)} : ENNReal) =
      ∑ glo : Dlo D → BitVec 256,
        (Fintype.card {ghi : Dhi D → BitVec 256 //
          E (extend D ∅ ((splitD D).symm (glo, ghi)))} : ENNReal) := by
    rw [Fintype.card_congr eAll, Fintype.card_sigma, Nat.cast_sum]
  have hcardDenom : (Fintype.card (D → BitVec 256) : ENNReal) =
      (Fintype.card (Dlo D → BitVec 256) : ENNReal) * (Fintype.card (Dhi D → BitVec 256) : ENNReal) := by
    rw [Fintype.card_congr (splitD D), Fintype.card_prod, Nat.cast_mul]
  have hloPos : (Fintype.card (Dlo D → BitVec 256) : ENNReal) ≠ 0 := card_fun_ne_zero _
  have hloTop : (Fintype.card (Dlo D → BitVec 256) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← Fintype.card_subtype, hcardAll, hcardDenom, ENNReal.div_eq_inv_mul, Finset.mul_sum]
  simp_rw [← ENNReal.div_eq_inv_mul]
  calc ∑ glo : Dlo D → BitVec 256, _ / ((Fintype.card (Dlo D → BitVec 256) : ENNReal) *
        (Fintype.card (Dhi D → BitVec 256) : ENNReal))
      = ∑ glo : Dlo D → BitVec 256,
        (_ / (Fintype.card (Dhi D → BitVec 256) : ENNReal)) / (Fintype.card (Dlo D → BitVec 256) : ENNReal) := by
          apply Finset.sum_congr rfl; intro glo _
          rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hloPos) (Or.inl hloTop), div_eq_mul_inv, div_eq_mul_inv]; ring
    _ ≤ ∑ _glo : Dlo D → BitVec 256, ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) / (Fintype.card (Dlo D → BitVec 256) : ENNReal) :=
        Finset.sum_le_sum fun glo _ => ENNReal.div_le_div_right (hfiber glo) _
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ENNReal.div_eq_inv_mul,
          ← mul_assoc, ENNReal.mul_inv_cancel hloPos hloTop, one_mul]

/-- The indicator is inside the event on the full table. There is no
normalization by the probability that the physical trees have winners. -/
theorem prob_exists_signIdeal_ne_plain_good (sk : SecretKey) (D : Finset Query)
    (hfts : Q_fts ⊆ D) (hht : Q_ht ⊆ D) :
    Pr[fun g => PadGood (extend D ∅ g) sk ∧ ∃ msg : Message,
      evalWithAnswerFn (extend D ∅ g) (signIdeal sk msg) ≠
        evalWithAnswerFn (extend D ∅ g) (signIdealPlain sk msg) | tableDraw D] ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := by
  apply prob_table_fiber_cap sk D hfts hht (fun h => PadGood h sk ∧ ∃ msg : Message,
    evalWithAnswerFn h (signIdeal sk msg) ≠ evalWithAnswerFn h (signIdealPlain sk msg))
  intro glo gm gw
  have hglo := padGood_hOf_iff D sk glo gm gw
  by_cases ok : PadGood (hLo D glo) sk
  · rintro ⟨_, msg, hdiff⟩
    exact Or.inr ⟨msg, sign_ne_implies_CapEvZ D hfts sk glo gm gw msg (hglo.mpr ok) hdiff⟩
  · rintro ⟨hg, _⟩
    exact (ok (hglo.mp hg)).elim

private theorem prob_mask_add {α : Type} (p : ProbComp α) (P G : α → Prop) :
    Pr[P | p] ≤ Pr[fun x => G x ∧ P x | p] + Pr[fun x => ¬ G x | p] := by
  classical
  rw [probEvent_eq_tsum_ite, probEvent_eq_tsum_ite, probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hg : G x <;> by_cases hp : P x <;> simp [hg, hp]

/-- Unmasked mismatch also includes fatal lower exhaustion. -/
theorem prob_exists_signIdeal_ne_plain (sk : SecretKey) (D : Finset Query)
    (hfts : Q_fts ⊆ D) (hht : Q_ht ⊆ D) (hpad : padStructuralDomain ⊆ D) :
    Pr[fun g => ∃ msg : Message, evalWithAnswerFn (extend D ∅ g) (signIdeal sk msg) ≠
        evalWithAnswerFn (extend D ∅ g) (signIdealPlain sk msg) | tableDraw D] ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal epsPad := by
  exact (prob_mask_add (tableDraw D) _ (fun g => PadGood (extend D ∅ g) sk)).trans
    (add_le_add (prob_exists_signIdeal_ne_plain_good sk D hfts hht) (prob_padBad_on_cover sk D hpad))

theorem shared_event_add_le {α : Type} (p1 p2 : OracleComp World α) (E : α → Prop)
    (D : Finset Query) (h1 : SecTransfer.footprint p1 ⊆ D) (h2 : SecTransfer.footprint p2 ⊆ D)
    (Bad : (D → BitVec 256) → Prop)
    (hagree : ∀ g, ¬ Bad g →
      simulateQ (fixed (extend D ∅ g)) p1 = simulateQ (fixed (extend D ∅ g)) p2) :
    Pr[E | (simulateQ shared p1).run' ∅] ≤
      Pr[E | (simulateQ shared p2).run' ∅] + Pr[Bad | tableDraw D] := by
  classical
  have hprob : ∀ {β : Type} {c1 c2 : ProbComp β} {P : β → Prop}, 𝒮[c1] = 𝒮[c2] → Pr[P | c1] = Pr[P | c2] := by
    intro β c1 c2 P heq
    simp only [probEvent_eq_tsum_ite, probOutput_def, heq]
  rw [hprob (shared_eager p1 D h1 ∅), hprob (shared_eager p2 D h2 ∅)]
  rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum, probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun g => ?_
  by_cases hb : Bad g
  · rw [if_pos hb]
    calc Pr[= g | tableDraw D] * Pr[E | simulateQ (fixed (extend D ∅ g)) p1]
        ≤ Pr[= g | tableDraw D] * 1 := mul_le_mul' le_rfl probEvent_le_one
      _ = Pr[= g | tableDraw D] := mul_one _
      _ ≤ _ := le_add_self
  · rw [if_neg hb, add_zero, hagree g hb]

/-- Both continuations keep the very same good-key indicator. Signing
agreement is needed only if that indicator is true and no message differs. -/
theorem trimmed_ideal_good_le_plain (adv : Adversary M167Sizes) (Q : Nat) (D : Finset Query)
    (hfts : Q_fts ⊆ D) (hht : Q_ht ⊆ D) :
    Pr[= true | trimmedGood D idealProgram Q adv] ≤
      Pr[= true | trimmedGood D (progWith signPlain) Q adv] + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := by
  classical
  unfold trimmedGood
  apply bind_win_le_add_const
  intro sk
  let bad := fun g : D → BitVec 256 => PadGood (extend D ∅ g) sk ∧ ∃ msg : Message,
    evalWithAnswerFn (extend D ∅ g) (signIdeal sk msg) ≠
      evalWithAnswerFn (extend D ∅ g) (signIdealPlain sk msg)
  refine (bind_win_le_add_event (tableDraw D) _ _ bad ?_).trans
    (add_le_add le_rfl (prob_exists_signIdeal_ne_plain_good sk D hfts hht))
  intro g hn
  by_cases hg : PadGood (extend D ∅ g) sk
  · have he := gameTrimmedWithSk_eq_of_sign_agree idealProgram (progWith signPlain) Q adv
        (extend D ∅ g) sk (by rfl) (fun _ _ _ => rfl) (fun msg => by
          by_contra hdiff
          exact hn ⟨hg, msg, hdiff⟩)
    simpa only [fixedTrimmedGood, if_pos hg] using
      (le_of_eq (congrArg (fun p : ProbComp Bool => Pr[= true | p]) he))
  · simp only [fixedTrimmedGood, if_neg hg, le_refl]

/-- Handoff to the enlarged domain in SecDetachedA. The right side still
masks the plain game on the sampled key. No pad premise on the game or the
adversary survives; the one exceptional mass is BUD's unconditional bound. -/
theorem real_le_trimmed_plain_good (adv : Adversary M167Sizes) (Q : Nat) (D : Finset Query)
    (hd : SecTransfer.footprint (gameTrimmed idealProgram Q adv) ⊆ D)
    (hfts : Q_fts ⊆ D) (hht : Q_ht ⊆ D) (hpad : padStructuralDomain ⊆ D) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      Pr[= true | trimmedGood D (progWith signPlain) Q adv] +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal epsPad :=
  (real_le_trimmed_good adv Q D hd hpad).trans
    (add_le_add (trimmed_ideal_good_le_plain adv Q D hfts hht) le_rfl)

/-- The rounded allowance used in the two final budget ranges. -/
theorem real_le_trimmed_plain_good_pow (adv : Adversary M167Sizes) (Q : Nat) (D : Finset Query)
    (hd : SecTransfer.footprint (gameTrimmed idealProgram Q adv) ⊆ D)
    (hfts : Q_fts ⊆ D) (hht : Q_ht ⊆ D) (hpad : padStructuralDomain ⊆ D) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      Pr[= true | trimmedGood D (progWith signPlain) Q adv] +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal ((1 / 2 : ℝ) ^ 157) :=
  (real_le_trimmed_plain_good adv Q D hd hfts hht hpad).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal epsPad_lt_pow.le))

-- Prove the inclusions before substituting the game footprints and the query
-- domains. The caller only needs a witness, so the union itself can stay hidden.
private theorem exists_comparison_domain {α : Type} (a b f w p : Finset α) :
    ∃ u : Finset α, a ⊆ u ∧ b ⊆ u ∧ f ⊆ u ∧ w ⊆ u ∧ p ⊆ u := by
  letI : DecidableEq α := Classical.decEq α
  have cover (s t : Finset α) : s ⊆ s ∪ t ∧ t ⊆ s ∪ t :=
    ⟨fun _ hx => Finset.mem_union_left t hx, fun _ hx => Finset.mem_union_right s hx⟩
  obtain ⟨ha, hb⟩ := cover a b
  obtain ⟨hf, hw⟩ := cover f w
  obtain ⟨hfw, hp⟩ := cover (f ∪ w) p
  obtain ⟨hab, hfwp⟩ := cover (a ∪ b) ((f ∪ w) ∪ p)
  exact ⟨(a ∪ b) ∪ ((f ∪ w) ∪ p), ha.trans hab, hb.trans hab,
    (hf.trans hfw).trans hfwp, (hw.trans hfw).trans hfwp, hp.trans hfwp⟩

attribute [local irreducible] SecTransfer.footprint gameTrimmed Q_fts Q_ht padStructuralDomain

/-- Unmasked corollary of the cap comparison, with both exceptional masses.
Use the preceding masked theorem for the detached-game reduction. -/
theorem trimmed_ideal_le_plain (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] ≤
      Pr[= true | (simulateQ shared (gameTrimmed (progWith signPlain) Q adv)).run' ∅] +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal epsPad := by
  obtain ⟨D, h₁, h₂, hfts, hht, hp⟩ := exists_comparison_domain
    (SecTransfer.footprint (gameTrimmed idealProgram Q adv))
    (SecTransfer.footprint (gameTrimmed (progWith signPlain) Q adv)) Q_fts Q_ht padStructuralDomain
  have mask := trimmed_le_trimmed_good D idealProgram Q adv h₁ hp
  have cap := trimmed_ideal_good_le_plain adv Q D hfts hht
  have plain := trimmed_good_le_trimmed D (progWith signPlain) Q adv h₂
  exact mask.trans (add_le_add (cap.trans (add_le_add plain le_rfl)) le_rfl)

end ShrincsGolfCandidate.M167_2832.CapReduce
