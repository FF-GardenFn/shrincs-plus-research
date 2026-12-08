-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SecTransfer

/-!
# `M167_2832` Cap Reduction (`signIdeal` → `signIdealPlain`, `≤ 2^-145`) (`CapReduce.lean`)

Consumes `BudgetsCompleteness.fiber_cap_bound` directly (zero duplicated combinatorics or counting)
to prove:
  `Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] ≤`
  `Pr[= true | (simulateQ shared (gameTrimmed (progWith signPlain) Q adv)).run' ∅] + 2^-145`.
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
attribute [local irreducible] buildL3HeapM searchL3NonzeroM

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

/-- If any layer `l < 4` fails at `gd.htPos`, `signAttemptM` returns `Sum.inl _` (never `Sum.inr`). -/
theorem eval_signAttemptM_is_inl_of_layerFails (h : Hash) (skSeed : BitVec 128) (r : RVal)
    (gd : GoodDigest) {l : Nat} (hl : l < D_LAYERS) (hf : layerFails h skSeed l gd.htPos) :
    ∃ fl, evalWithAnswerFn h (signAttemptM skSeed (canonL3Heap h skSeed) r gd) = Sum.inl fl := by
  cases hres : evalWithAnswerFn h (signAttemptM skSeed (canonL3Heap h skSeed) r gd) with
  | inl fl => exact ⟨fl, rfl⟩
  | inr sig =>
    exfalso
    have hbgs := (eval_bgsSignFtsM_spec h skSeed gd).1
    unfold signAttemptM at hres; dsimp only at hres
    rw [evalWithAnswerFn_bind] at hres
    generalize evalWithAnswerFn h (bgsSignFtsM skSeed gd) = bgsRes at hbgs hres
    rcases bgsRes with ⟨⟨bgsL, bgsR⟩, _, _, _⟩
    dsimp only at hbgs hres
    rw [evalWithAnswerFn_bind] at hres
    generalize hs0 : evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd 0 bgsL bgsR) = res0
    have hl0 := eval_signHtLayerM_budget h skSeed gd (by decide : 0 < 4) bgsL bgsR res0 hs0
    rw [hs0] at hres; cases res0 with
    | none => rw [evalWithAnswerFn_pure] at hres; cases hres
    | some o0 =>
      rcases o0 with ⟨_, _, _, _, _, l0, r0n⟩
      have hnf0 : ¬ layerFails h skSeed 0 gd.htPos := by
        have hlf := gd_htLeafAt_eq_htLeaf' gd (by decide : 0 < 4)
        have h1 : (bgsTopPair h skSeed (htPosToNat gd.htPos)).1 = bgsL := congrArg Prod.fst hbgs.symm
        have h2 : (bgsTopPair h skSeed (htPosToNat gd.htPos)).2 = bgsR := congrArg Prod.snd hbgs.symm
        change ¬ htLayerFailsAt h skSeed 0 (htTree 0 gd.posNat) (htLeaf 0 (htPosToNat gd.htPos))
          (bgsTopPair h skSeed (htPosToNat gd.htPos)).1 (bgsTopPair h skSeed (htPosToNat gd.htPos)).2
        rw [h1, h2, ← hlf]; exact hl0.1
      have htop0 := hl0.2 (by decide)
      rw [evalWithAnswerFn_bind] at hres
      generalize hs1 : evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd 1 l0 r0n) = res1
      have hl1 := eval_signHtLayerM_budget h skSeed gd (by decide : 1 < 4) l0 r0n res1 hs1
      rw [hs1] at hres; cases res1 with
      | none => rw [evalWithAnswerFn_pure] at hres; cases hres
      | some o1 =>
        rcases o1 with ⟨_, _, _, _, _, l1, r1n⟩
        have hnf1 : ¬ layerFails h skSeed 1 gd.htPos := by
          have hlf := gd_htLeafAt_eq_htLeaf' gd (by decide : 1 < 4)
          rw [hlf, htop0.1, htop0.2] at hl1; exact hl1.1
        have htop1 := hl1.2 (by decide)
        rw [evalWithAnswerFn_bind] at hres
        generalize hs2 : evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd 2 l1 r1n) = res2
        have hl2 := eval_signHtLayerM_budget h skSeed gd (by decide : 2 < 4) l1 r1n res2 hs2
        rw [hs2] at hres; cases res2 with
        | none => rw [evalWithAnswerFn_pure] at hres; cases hres
        | some o2 =>
          rcases o2 with ⟨_, _, _, _, _, l2, r2n⟩
          have hnf2 : ¬ layerFails h skSeed 2 gd.htPos := by
            have hlf := gd_htLeafAt_eq_htLeaf' gd (by decide : 2 < 4)
            rw [hlf, htop1.1, htop1.2] at hl2; exact hl2.1
          have htop2 := hl2.2 (by decide)
          rw [evalWithAnswerFn_bind] at hres
          generalize hs3 : evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd 3 l2 r2n) = res3
          have hl3 := eval_signHtLayerM_budget h skSeed gd (by decide : 3 < 4) l2 r2n res3 hs3
          rw [hs3] at hres; cases res3 with
          | none => rw [evalWithAnswerFn_pure] at hres; cases hres
          | some o3 =>
            rcases o3 with ⟨_, _, _, _, _, _, _⟩
            have hnf3 : ¬ layerFails h skSeed 3 gd.htPos := by
              have hlf := gd_htLeafAt_eq_htLeaf' gd (by decide : 3 < 4)
              rw [hlf, htop2.1, htop2.2] at hl3; exact hl3.1
            have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
            rcases hcases with rfl | rfl | rfl | rfl
            · exact hnf0 hf
            · exact hnf1 hf
            · exact hnf2 hf
            · exact hnf3 hf

/-- If `signTryLoopMemo` and `signTryLoopPlain` disagree under `hOf`, a valid cap pattern is hit before the first good answer. -/
theorem cap_diff_link (D : Finset Query) (sk : SecretKey) (glo : Dlo D → BitVec 256)
    (gm : Dm D → BitVec 256) (gw : Dw D → BitVec 256) (msg : Message) :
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
  | zero => intro _ _ _ _ _ _ hne; exact absurd rfl hne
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
    unfold signTryLoopMemo signTryLoopPlain at hne
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hne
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
        obtain ⟨fl, hflEq⟩ := eval_signAttemptM_is_inl_of_layerFails h skSeed (rAt (rFix D sk glo msg) i) gd hl hfl
        rw [evalWithAnswerFn_bind, hl3Eq, hflEq] at hne; dsimp only at hne
        rw [← hl3Eq] at hne
        have hnu := notGood gd hd ⟨l, hl, hfl⟩
        obtain ⟨β, hβ, hE⟩ := ih (i + 1) k badL3 badL2 hm hk hne
        exact ⟨β, hβ, extR β hnu hE⟩
      · rw [if_neg hs, evalWithAnswerFn_bind, evalWithAnswerFn_bind, hl3Eq] at hne
        cases ha : evalWithAnswerFn h (signAttemptM skSeed (canonL3Heap h skSeed) (rAt (rFix D sk glo msg) i) gd) with
        | inr sig => rw [ha] at hne; exact absurd rfl hne
        | inl fl =>
          rw [ha] at hne; dsimp only at hne
          obtain ⟨hfl, hf⟩ := eval_signAttemptM_inl_spec h skSeed (rAt (rFix D sk glo msg) i) gd fl ha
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
            exact ⟨hB, hok, by rw [Pats]; exact Finset.mem_singleton_self _⟩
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

/-- On a winning table both occurrences of the cap decoder see the actual chosen heap.
No equality with the ordinary right half, nor permutation of message answers, is needed. -/
theorem targetFnFix_of_found (D : Finset Query) (seed : BitVec 128)
    (glo : Dlo D → BitVec 256) (gm : Dm D → BitVec 256) (gw : Dw D → BitVec 256)
    {hp : L3Heap} (win : evalWithAnswerFn (hOf D glo gm gw) (buildL3HeapM seed false) =
      .found (hp, ())) :
    targetFnFix D seed glo = fun lf => (authTopStrip (hp.topSib lf)).2 := by
  have heap : canonL3Heap (hOf D glo gm gw) seed = hp := by
    rw [canonL3Heap_eq_build, win]
  unfold targetFnFix
  rw [← canonL3Heap_hOf D seed glo gm gw, heap]

/-- The same exhausted preamble prevents both loops from running, even on different
messages. Keeping the gate opaque here avoids reducing the structural search. -/
theorem sign_eq_plain_of_pad_false (h : Hash) (sk : SecretKey) (msg : Message)
    (stop : evalWithAnswerFn h (padOK (skSeedOf sk)) = false) :
    evalWithAnswerFn h (signIdeal sk msg) = evalWithAnswerFn h (signIdealPlain sk msg) := by
  simp only [signIdeal, signIdealPlain, signIdealWithFuel, signIdealPlainWithFuel,
    eval_signing_preamble, stop, Bool.false_eq_true, if_false]

theorem sign_ne_implies_CapEv (D : Finset Query) (hfts : Q_fts ⊆ D) (sk : SecretKey)
    (glo : Dlo D → BitVec 256) (gm : Dm D → BitVec 256) (gw : Dw D → BitVec 256) (msg : Message)
    (hne : evalWithAnswerFn (hOf D glo gm gw) (signIdeal sk msg) ≠
      evalWithAnswerFn (hOf D glo gm gw) (signIdealPlain sk msg)) :
    CapEv D hfts sk glo msg gm gw := by
  have hp : evalWithAnswerFn (hOf D glo gm gw) (padOK (skSeedOf sk)) = true := by
    cases gate : evalWithAnswerFn (hOf D glo gm gw) (padOK (skSeedOf sk)) with
    | false => exact (hne (sign_eq_plain_of_pad_false _ sk msg gate)).elim
    | true => rfl
  simp only [signIdeal, signIdealPlain, signIdealWithFuel, signIdealPlainWithFuel,
    eval_signing_preamble, hp, ↓reduceIte] at hne
  have hr : rOfAns (hOf D glo gm gw (wirePrfMsg (skPrfOf sk) msg)) = rFix D sk glo msg := by
    rw [hOf_tag_lt3 D glo gm gw _ (by rw [queryTag_wirePrfMsg]; decide)]; rfl
  rw [hr, canonL3Heap_hOf D (skSeedOf sk) glo gm gw] at hne
  obtain ⟨β, hβ, hE⟩ := cap_diff_link D sk glo gm gw msg M_FTS 0 0 [] []
    (memoSoundFull_empty _ _) (Nat.zero_le _) hne
  exact ⟨β, by simpa [memoOf, MemoPR.empty] using hβ,
    by rw [qsm_map D hfts sk glo gm gw msg]; exact hE⟩

/-! ### 3. Eager-table bound `prob_exists_signIdeal_ne_plain ≤ 2^-145` & `trimmed_ideal_le_plain` -/

open Classical in
theorem prob_exists_signIdeal_ne_plain (sk : SecretKey) (D : Finset Query)
    (hfts : Q_fts ⊆ D) (hht : Q_ht ⊆ D) :
    Pr[fun g : D → BitVec 256 =>
        ∃ msg : Message, evalWithAnswerFn (extend D ∅ g) (signIdeal sk msg) ≠
          evalWithAnswerFn (extend D ∅ g) (signIdealPlain sk msg) |
        tableDraw D] ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := by
  let _ : SampleableType (D → BitVec 256) := tableSampler D
  have hunif : tableDraw D = ($ᵗ (D → BitVec 256) : ProbComp (D → BitVec 256)) := rfl
  rw [hunif, probEvent_uniformSample]
  have hfiber : ∀ glo : Dlo D → BitVec 256,
      (Fintype.card {ghi : Dhi D → BitVec 256 //
          ∃ msg : Message, evalWithAnswerFn (extend D ∅ ((splitD D).symm (glo, ghi))) (signIdeal sk msg) ≠
            evalWithAnswerFn (extend D ∅ ((splitD D).symm (glo, ghi))) (signIdealPlain sk msg)} : ENNReal) /
        (Fintype.card (Dhi D → BitVec 256) : ENNReal) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := by
    intro glo
    have hc : Fintype.card {ghi : Dhi D → BitVec 256 //
          ∃ msg : Message, evalWithAnswerFn (extend D ∅ ((splitD D).symm (glo, ghi))) (signIdeal sk msg) ≠
            evalWithAnswerFn (extend D ∅ ((splitD D).symm (glo, ghi))) (signIdealPlain sk msg)} =
        Fintype.card {p : (Dm D → BitVec 256) × (Dw D → BitVec 256) //
          ∃ msg : Message, evalWithAnswerFn (hOf D glo p.1 p.2) (signIdeal sk msg) ≠
            evalWithAnswerFn (hOf D glo p.1 p.2) (signIdealPlain sk msg)} :=
      Fintype.card_congr ((splitH D).subtypeEquiv fun ghi => by
        simp only [hOf, Prod.mk.eta, Equiv.symm_apply_apply])
    have hleCard : (Fintype.card {p : (Dm D → BitVec 256) × (Dw D → BitVec 256) //
          ∃ msg : Message, evalWithAnswerFn (hOf D glo p.1 p.2) (signIdeal sk msg) ≠
            evalWithAnswerFn (hOf D glo p.1 p.2) (signIdealPlain sk msg)} : ENNReal) ≤
        (Fintype.card {p : (Dm D → BitVec 256) × (Dw D → BitVec 256) //
          ConcBad32 D hht (skSeedOf sk) glo p.2 ∨ ∃ msg : Message, CapEv D hfts sk glo msg p.1 p.2} : ENNReal) := by
      exact_mod_cast Fintype.card_le_of_injective
        (f := fun (x : {p : (Dm D → BitVec 256) × (Dw D → BitVec 256) //
            ∃ msg : Message, evalWithAnswerFn (hOf D glo p.1 p.2) (signIdeal sk msg) ≠
              evalWithAnswerFn (hOf D glo p.1 p.2) (signIdealPlain sk msg)}) =>
          (⟨x.1, Or.inr ⟨x.2.choose, sign_ne_implies_CapEv D hfts sk glo x.1.1 x.1.2 x.2.choose x.2.choose_spec⟩⟩ :
            {p : (Dm D → BitVec 256) × (Dw D → BitVec 256) //
              ConcBad32 D hht (skSeedOf sk) glo p.2 ∨ ∃ msg : Message, CapEv D hfts sk glo msg p.1 p.2}))
        (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))
    have hden : Fintype.card (Dhi D → BitVec 256) =
        Fintype.card (Dm D → BitVec 256) * Fintype.card (Dw D → BitVec 256) := by
      rw [Fintype.card_congr (splitH D), Fintype.card_prod]
    rw [hc, hden, Nat.cast_mul]
    exact ENNReal.div_le_of_le_mul (hleCard.trans (fiber_cap_bound D hfts hht sk glo))
  let eAll : {g : D → BitVec 256 //
      ∃ msg : Message, evalWithAnswerFn (extend D ∅ g) (signIdeal sk msg) ≠
        evalWithAnswerFn (extend D ∅ g) (signIdealPlain sk msg)} ≃
      (glo : Dlo D → BitVec 256) × {ghi : Dhi D → BitVec 256 //
        ∃ msg : Message, evalWithAnswerFn (extend D ∅ ((splitD D).symm (glo, ghi))) (signIdeal sk msg) ≠
          evalWithAnswerFn (extend D ∅ ((splitD D).symm (glo, ghi))) (signIdealPlain sk msg)} := {
    toFun := fun ⟨g, hg⟩ =>
      ⟨(splitD D g).1, ⟨(splitD D g).2, by simpa [(splitD D).symm_apply_apply] using hg⟩⟩
    invFun := fun ⟨glo, ⟨ghi, hgh⟩⟩ => ⟨(splitD D).symm (glo, ghi), hgh⟩
    left_inv := fun ⟨g, _⟩ => Subtype.ext ((splitD D).symm_apply_apply g)
    right_inv := fun ⟨glo, ⟨ghi, _⟩⟩ => by
      have h1 : (splitD D ((splitD D).symm (glo, ghi))).1 = glo := congrArg Prod.fst ((splitD D).apply_symm_apply (glo, ghi))
      have h2 : (splitD D ((splitD D).symm (glo, ghi))).2 = ghi := congrArg Prod.snd ((splitD D).apply_symm_apply (glo, ghi))
      exact Sigma.ext h1 ((Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [h1])).mpr h2) }
  have hcardAll : (Fintype.card {g : D → BitVec 256 //
      ∃ msg : Message, evalWithAnswerFn (extend D ∅ g) (signIdeal sk msg) ≠
        evalWithAnswerFn (extend D ∅ g) (signIdealPlain sk msg)} : ENNReal) =
      ∑ glo : Dlo D → BitVec 256,
        (Fintype.card {ghi : Dhi D → BitVec 256 //
          ∃ msg : Message, evalWithAnswerFn (extend D ∅ ((splitD D).symm (glo, ghi))) (signIdeal sk msg) ≠
            evalWithAnswerFn (extend D ∅ ((splitD D).symm (glo, ghi))) (signIdealPlain sk msg)} : ENNReal) := by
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

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal

/-- Main cap reduction theorem: replacing capped `signIdeal` by uncapped `signIdealPlain`
    in `gameTrimmed` adds at most `2^-145`. -/
theorem trimmed_ideal_le_plain (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] ≤
      Pr[= true | (simulateQ shared (gameTrimmed (progWith signPlain) Q adv)).run' ∅] +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := by
  have hsplit : ∀ (progs : Programs M167Sizes),
      Pr[= true | (simulateQ shared (gameTrimmed progs Q adv)).run' ∅] =
        ∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
          Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk progs Q adv sk)).run' ∅] := by
    intro progs
    rw [← probEvent_eq_eq_probOutput]
    unfold gameTrimmed
    rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
    have hsk : (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey)).run ∅ =
        (fun sk => (sk, ∅)) <$> ($ᵗ SecretKey : ProbComp SecretKey) := rfl
    rw [hsk, map_eq_pure_bind, bind_assoc]
    simp only [pure_bind, probEvent_bind_eq_tsum]; rfl
  rw [hsplit idealProgram, hsplit (progWith signPlain)]
  have hper : ∀ sk : SecretKey,
      Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk idealProgram Q adv sk)).run' ∅] ≤
        Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk (progWith signPlain) Q adv sk)).run' ∅] +
          ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := by
    intro sk
    let D := SecTransfer.footprint (gameTrimmedWithSk idealProgram Q adv sk) ∪
             SecTransfer.footprint (gameTrimmedWithSk (progWith signPlain) Q adv sk) ∪
             Q_fts ∪ Q_ht
    have h1 : SecTransfer.footprint (gameTrimmedWithSk idealProgram Q adv sk) ⊆ D := fun q hq =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hq))
    have h2 : SecTransfer.footprint (gameTrimmedWithSk (progWith signPlain) Q adv sk) ⊆ D := fun q hq =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hq))
    have hfts : Q_fts ⊆ D := fun q hq => Finset.mem_union_left _ (Finset.mem_union_right _ hq)
    have hht : Q_ht ⊆ D := fun q hq => Finset.mem_union_right _ hq
    refine (shared_event_add_le _ _ (fun b => b = true) D h1 h2
      (fun g => ∃ msg, evalWithAnswerFn (extend D ∅ g) (signIdeal sk msg) ≠
        evalWithAnswerFn (extend D ∅ g) (signIdealPlain sk msg))
      (fun g hnot => by
        apply gameTrimmedWithSk_eq_of_sign_agree idealProgram (progWith signPlain)
        · rfl
        · intro _ _ _; rfl
        · intro msg; by_contra hne; exact hnot ⟨msg, hne⟩)).trans ?_
    exact add_le_add le_rfl (prob_exists_signIdeal_ne_plain sk D hfts hht)
  calc ∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
          Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk idealProgram Q adv sk)).run' ∅]
      ≤ ∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
          (Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk (progWith signPlain) Q adv sk)).run' ∅] +
            ENNReal.ofReal ((1 / 2 : ℝ) ^ 145)) :=
        ENNReal.tsum_le_tsum fun sk => mul_le_mul' le_rfl (hper sk)
    _ = (∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
          Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk (progWith signPlain) Q adv sk)).run' ∅]) +
        (∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)]) * ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := by
        simp_rw [mul_add]; rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    _ ≤ _ := by
        gcongr
        exact mul_le_of_le_one_left (by simp) tsum_probOutput_le_one

end ShrincsGolfCandidate.M167_2832.CapReduce
