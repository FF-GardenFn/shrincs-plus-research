-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SecDetachedB

/-!
# `M167_2832` Detached Game, Part C: Lock-Step Coupling & 3-Way Safe Split (`SecDetachedC.lean`)

Zero dependency on `Bgs4.Scheme`. Proves:
1. `verify_false_of_finalBad_false` (via `SecExtract.no_forgery_when_good`).
2. `realOnSecrets_le_detached`, `trimmed_plain_le_detached`, and `real_le_detached_plus_cap`.
3. `detachedWinSt_safeSync`: every final state in the support of `detachedWinSt Q adv` satisfies `SafeSync`.
4. `detachedWin_le_split3`: splits the detached game's winning probability into
   `Pr[finalBadOSafe] + Pr[finalBadH] + Pr[BadHalfCasc st.sd]`.
-/

namespace ShrincsGolfCandidate.M167_2832.SecDetached

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.OccComplete
open ShrincsGolfCandidate.M167_2832.Budgets (M167Sizes tableDraw extend idealProgram)
open ShrincsGolfCandidate.M167_2832.SecTransfer
open ShrincsGolfCandidate.M167_2832.CapReduce
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecHonest
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.M167_2832.SecSignSecrets
open ShrincsGolfCandidate.M167_2832.SecExtract
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
attribute [local irreducible] SecCircuit.topTrialsM Scheme.searchL3NonzeroM

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_WOTS sampleVec firstSome overlaySearchAux patchAt
attribute [local irreducible] allDomain sampleFullSecrets gameTrimmed gameTrimmedWithSk fullOverlay

/-! ### 1. Helpers -/

theorem simulateQ_fixed_liftM' {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    simulateQ (fixed h) (liftM p : OracleComp World α) = pure (evalWithAnswerFn h p) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [liftM_bind]
    change simulateQ (fixed h) ((liftM (World.query (.inr q)) : OracleComp World _) >>= _) = _
    rw [simulateQ_bind, simulateQ_spec_query]
    change pure (h q) >>= (fun v => simulateQ (fixed h) (liftM (k v))) = _
    rw [pure_bind, ih]; rfl

theorem eval_cut_some_eq {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    ∀ (rem : Nat) (res : α),
      evalWithAnswerFn h (cut (fun _ => 1) p rem) = some res →
      evalWithAnswerFn h p = res ∧
      ∀ q ∈ queriedOn h p, q ∈ queriedOn h (cut (fun _ => 1) p rem) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem res hcut
    simp only [cut_pure, evalWithAnswerFn_pure, Option.some.injEq] at hcut
    exact ⟨hcut, fun q hq => by simp [queriedOn] at hq⟩
  | query_bind q k ih =>
    intro rem res hcut
    rw [cut_query] at hcut ⊢
    by_cases h1 : 1 ≤ rem
    · rw [if_pos h1] at hcut ⊢
      change evalWithAnswerFn h (cut (fun _ => 1) (k (h q)) (rem - 1)) = some res at hcut
      obtain ⟨heq, hsub⟩ := ih (h q) (rem - 1) res hcut
      refine ⟨heq, fun q' hq' => ?_⟩
      change q' ∈ q :: queriedOn h (k (h q)) at hq'
      change q' ∈ q :: queriedOn h (cut (fun _ => 1) (k (h q)) (rem - 1))
      rcases List.mem_cons.mp hq' with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem q (hsub q' hrest)
    · rw [if_neg h1, evalWithAnswerFn_pure] at hcut; cases hcut

theorem queriedOn_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    queriedOn h (f <$> p) = queriedOn h p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [queriedOn]
  | query_bind q k ih =>
    change q :: queriedOn h (f <$> k (h q)) = q :: queriedOn h (k (h q))
    rw [ih (h q)]

/-! ### 2. Zero forgery when `finalBad = false` -/

/-- Allowed circuit queries can include misses. Only a winner's row can
bind there; all other joins have the ordinary inputs, except the deferred root. -/
private theorem allowed_binding (ω : FullSecrets M_FTS M_WOTS) (st : DetState) {w : TopTrial}
    (ok : ValidTopRecord ω.v ω.top) (win : ω.top.outcome = .found w)
    {q : Query} {s : Site} {xs : List Node} {raw : BitVec 256}
    (allowed : allowedAns ω st q = some raw) (hf : frame q = some (s,xs))
    (hit : matchesOpeningSite ω.v w s raw) :
    xs = (parents s).map (openingLabel ω.v (some (w.spine (.ofVals ω.v)))) ∧
      ∀ u ∈ parents s, Disclosed st.sd st.sw u := by
  classical
  by_cases pub : ∀ u ∈ parents s, Disclosed st.sd st.sw u
  · have row : framedRow ω q s xs = some raw := by
      have h := allowed
      simp only [allowedAns, hf] at h
      rwa [if_pos pub] at h
    refine ⟨?_, pub⟩
    have payload (key : q = canonicalQuery ω.v s (some (w.spine (.ofVals ω.v)))) :
        xs = (parents s).map (openingLabel ω.v (some (w.spine (.ofVals ω.v)))) := by
      have f := frame_canonicalQuery ω.v s (some (w.spine (.ofVals ω.v)))
      rw [← key] at f
      exact congrArg Prod.snd (Option.some.inj (hf.symm.trans f))
    by_cases search : s = l3ParentSite ∨ s = l3Top1Site
    · have cell : ω.top.rows q = some raw := by
        have h := row
        unfold framedRow at h
        rwa [if_pos search] at h
      exact payload (binding_cached_query ok win cell hf hit)
    · by_cases root : s = topRootSite
      · subst s
        by_cases key : q = canonicalQuery ω.v topRootSite (some (w.spine (.ofVals ω.v)))
        · exact payload key
        · have h := row
          unfold framedRow at h
          rw [if_neg search, if_pos rfl, win] at h
          dsimp only at h
          rw [if_neg key] at h
          cases h
      · by_cases same : xs = (parents s).map (labelNode ω.v)
        · exact same.trans (parent_values_off_search ω.v _ s (fun e => search (Or.inl e))
            (fun e => search (Or.inr e)) root).symm
        · have h := row
          unfold framedRow at h
          rw [if_neg search, if_neg root, if_neg same] at h
          cases h
  · have h := allowed
    simp only [allowedAns, hf] at h
    rw [if_neg pub] at h
    cases h

theorem verify_false_of_finalBad_false (ω : FullSecrets M_FTS M_WOTS) (base : Hash)
    {winner : TopTrial} (ok : ValidTopRecord ω.v ω.top) (win : ω.top.outcome = .found winner)
    (st1 : DetState) (hdi1 : DetInv ω base st1) (hbi1 : BadInv ω base st1)
    (forgery : Forgery M167Sizes) (remAfter : Nat)
    (hnotLog : ¬ st1.log.Contains forgery.message forgery.signature)
    (hfb : finalBad (evalDetHash ω base
      (cut (fun _ => 1) (idealProgram .verify (forgery.message, pkRootOf (ω.v.av topRootSite), forgery.signature))
        remAfter) st1).2 = false) :
    evalWithAnswerFn (fullOverlay base ω)
      (verifyTrimmed (progWith signPlain) (pkRootOf (ω.v.av topRootSite)) st1.log forgery remAfter) = false := by
  classical
  have sp : ω.spine = some (winner.spine (.ofVals ω.v)) := by rw [FullSecrets.spine, win]
  set h := fullOverlay base ω
  set pk := pkRootOf (ω.v.av topRootSite)
  set cutV := cut (fun _ => 1) (idealProgram .verify (forgery.message, pk, forgery.signature)) remAfter
  obtain ⟨hdi2, hbi2, hsd2, hsw2, hsp2, hlg2, hhh2, hgood2⟩ := evalDetHash_spec ω base cutV st1 hdi1 hbi1
  set st2 := (evalDetHash ω base cutV st1).2
  unfold finalBad at hfb
  have hnb2 : st2.badNow = false := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hfb).1).1
  have htag3F : st2.tag3.any (hmsgBadEntry st2) = false :=
    (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hfb).1).2
  have htag4F : st2.tag4Ans.any (fun p => match st2.sw p.1 with
      | some (_, cw0) => decide (decodeHWots0 p.1.l.val p.2 = some cw0) | none => false) = false :=
    (Bool.or_eq_false_iff.mp hfb).2
  obtain ⟨_, hQcut⟩ := hgood2 hnb2
  have hseenInv := hbi2 hnb2
  unfold verifyTrimmed
  rw [evalWithAnswerFn_bind]
  change evalWithAnswerFn h (match evalWithAnswerFn h cutV with
    | some (some ()) => pure (decide (¬ st1.log.Contains forgery.message forgery.signature))
    | _ => pure false) = false
  cases hcut : evalWithAnswerFn h cutV with
  | none => rfl
  | some ou =>
    cases ou with
    | none => rfl
    | some u =>
      cases u
      exfalso
      obtain ⟨hverOpt, hqSub⟩ :=
        eval_cut_some_eq h (idealProgram .verify (forgery.message, pk, forgery.signature)) remAfter (some ()) hcut
      have hver : evalWithAnswerFn h (verifyIdeal pk forgery.message forgery.signature) = true := by
        have hm : idealProgram .verify (forgery.message, pk, forgery.signature) =
            (fun ok => if ok then some () else none) <$> verifyIdeal pk forgery.message forgery.signature := rfl
        rw [hm, evalWithAnswerFn_map] at hverOpt
        cases hb : evalWithAnswerFn h (verifyIdeal pk forgery.message forgery.signature)
        · rw [hb] at hverOpt; cases hverOpt
        · rfl
      have hlogHas : st2.log.Contains forgery.message forgery.signature := by
        apply no_forgery_when_good (h_real := h) (sk := ω.sk) (v := ω.v) (sd := st2.sd) (sw := st2.sw)
          (fullOverlay_agrees base ω ok) win hdi2.hcons
          (fun w ctr0 cw0 hw => by
            obtain ⟨gd, _, hwEq⟩ := hdi2.hcons.toDigest w (by rw [hw]; rfl)
            have hraw := hdi2.hswRaw w ctr0 cw0 hw
            rw [hwEq] at hraw ⊢
            rw [honestWotsSearch_fullOverlay base ω (htPosToFin gd.htPos) w.l]
            exact hraw)
          hver
          (fun q => allowedAns ω st1 q = some (h q) ∨ q ∈ st2.seenCase2)
          (fun q hq => by
            apply hQcut q
            apply hqSub q
            change q ∈ queriedOn h ((fun ok => if ok then some () else none) <$> verifyIdeal pk forgery.message forgery.signature)
            rwa [queriedOn_map])
        · -- hCirc
          intro q s xs hQv hfr hmatch
          rcases hQv with hal | hseen
          · obtain ⟨eq, pub⟩ := allowed_binding ω st1 ok win hal hfr hmatch
            exact ⟨eq, fun u hu => hsd2.symm ▸ hsw2.symm ▸ pub u hu⟩
          · obtain ⟨hfo, hnoMatch, _, _⟩ := hseenInv q hseen
            change h q = base q at hfo
            rw [hfo] at hmatch
            exact (hnoMatch s xs hfr (by simpa only [bindingMatch, recordMatch, win] using hmatch)).elim
        · -- hWots
          intro q w c lt rt ctr0 cw0 hQv hwf hsw hdec
          rcases hQv with hal | hseen
          · unfold allowedAns at hal
            have htag : queryTag q = TAG_H_WOTS := queryTag_of_wotsFrame hwf
            have h0 : frame q = none := frame_eq_none_of_queryTag_ne (by rw [htag]; decide)
            rw [h0, hwf] at hal; dsimp only at hal
            split_ifs at hal with hcond
            injection hal with hans
            have hdec' : decodeHWots0 w.l.val (vecPrefix (htSearchCap M_WOTS w.l.val) (htSearchCap_le M_WOTS w.l.val)
                (ω.wotsRaw w) ⟨c, hcond.2.2.1⟩) = some cw0 := by
              change decodeHWots0 w.l.val (ω.wotsRaw w ⟨c, lt_of_lt_of_le hcond.2.2.1
                (htSearchCap_le M_WOTS w.l.val)⟩) = some cw0
              rw [← decodeHWotsTarget_carryShift w.l.val (auth0CarryOf ω.v w) (auth0CarryOf_lt ω.v w), hans]
              exact hdec
            have hf1 := firstSome_eq_of_inSearchPrefix_some (decodeHWots0 w.l.val) (htSearchCap M_WOTS w.l.val)
              (vecPrefix (htSearchCap M_WOTS w.l.val) (htSearchCap_le M_WOTS w.l.val) (ω.wotsRaw w)) c cw0
              hcond.2.2 hdec'
            have hf2 := hdi2.hswRaw w ctr0 cw0 (hsw2 ▸ hsw)
            rw [hf1] at hf2; injection hf2 with hp
            rcases Prod.mk.inj hp with ⟨hcEq, _⟩
            have hc24 : ctr0 < 2 ^ 24 :=
              lt_of_lt_of_le (lt_of_lt_of_le (hcEq ▸ hcond.2.2.1) (htSearchCap_le M_WOTS w.l.val)) M_WOTS_le_pow24
            exact ⟨by rw [hcEq, Nat.mod_eq_of_lt hc24], hcond.2.1⟩
          · exfalso
            obtain ⟨hfo, _, _, hmem4⟩ := hseenInv q hseen
            change h q = base q at hfo
            rw [hfo] at hdec
            have hmem := hmem4 w c lt rt hwf
            have hdec0 : decodeHWots0 w.l.val ((carryShift w.l.val (auth0CarryOf ω.v w)).symm (base q)) = some cw0 := by
              rw [← decodeHWotsTarget_eq_decodeHWots0_symm w.l.val (auth0CarryOf ω.v w) (auth0CarryOf_lt ω.v w)]
              exact hdec
            have hall := List.any_eq_false.mp htag4F (w, (carryShift w.l.val (auth0CarryOf ω.v w)).symm (base q)) hmem
            simp only [hsw, hdec0, decide_true] at hall; exact hall trivial
        · -- hMsg
          intro q r m gd hQv hmf hdec hcov
          rcases hQv with hal | hseen
          · rw [allowedAns_of_hMsgFrame ω st1 hmf] at hal; cases hal
          · obtain ⟨hfo, _, hmem3, _⟩ := hseenInv q hseen
            change h q = base q at hfo
            rw [hfo, ← sp] at hdec
            have hmem := hmem3 r m hmf
            have hall := List.any_eq_false.mp htag3F (r, m, decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base q)) hmem
            have hpt : st2.sigPt m = some r := by
              by_contra hne
              apply hall
              unfold hmsgBadEntry
              simp only [hdec]
              exact decide_eq_true ⟨hcov, hne⟩
            obtain ⟨sig', hl', hs', j, hrej, hjs, hrj⟩ := hdi2.hsig m r hpt
            have hprf : h (wirePrfMsg (skPrfOf ω.sk) m) = ω.prfMsg m := fullOverlay_wirePrfMsg base ω m
            obtain ⟨sj, hsj⟩ := Option.isSome_iff_exists.mp hjs
            obtain ⟨gdj, ctrs, cws, hdj, hSj, _⟩ := trialFromSecrets_some hsj
            refine ⟨sig', hl', (eval_signIdealPlain_fullOverlay base ω m ok).trans hs', j, gdj, ?_, ?_, ?_, ?_⟩
            · intro k hk
              rw [hprf, ← sp]
              exact (trialRejected_iff base ω m k).mpr (hrej k hk)
            · rw [hprf, ← sp]
              show decodeHMsgTarget (l3CarryWith ω.v ω.spine) (fullOverlay base ω (wireHMsg (rAt (rOfAns (ω.prfMsg m)) j) m)) = some gdj
              rw [fullOverlay_wireHMsg]; exact hdj
            · intro l
              rw [honestWotsSearch_fullOverlay base ω (htPosToFin gdj.htPos) l, hSj l]; rfl
            · rw [hprf]; exact hrj
      rw [hlg2] at hlogHas
      exact hnotLog hlogHas

/-! ### 3. Lock-step coupling -/

theorem detachedInteract_fixed_bad_stays {β : Type} (ω : FullSecrets M_FTS M_WOTS) (base : Hash)
    (p' : OracleComp (World + SigningSpec M167Sizes) β) :
    ∀ (r0 s0 : Nat) (s : DetState), DetInv ω base s → BadInv ω base s → s.badNow = true →
      ∀ r' ∈ support (simulateQ (fixed base) (detachedInteract ω p' r0 s0 s)),
        DetInv ω base r'.2 ∧ BadInv ω base r'.2 ∧ r'.2.badNow = true := by
  induction p' using OracleComp.inductionOn with
  | pure a =>
    intro r0 s0 s hdi0 hbi0 hbt0 r' hr'
    rw [detachedInteract_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr'
    subst hr'; exact ⟨hdi0, hbi0, hbt0⟩
  | query_bind q0 k0 ih0 =>
    intro r0 s0 s hdi0 hbi0 hbt0 r' hr'
    rw [detachedInteract_query] at hr'
    cases q0 with
    | inl qW0 =>
      cases qW0 with
      | inl coin0 =>
        dsimp only at hr'; rw [simulateQ_bind, simulateQ_spec_query] at hr'
        simp only [fixed] at hr'; rw [mem_support_bind_iff] at hr'; rcases hr' with ⟨x, _, hkx⟩
        exact ih0 x r0 s0 s hdi0 hbi0 hbt0 r' hkx
      | inr hq0 =>
        dsimp only at hr'
        by_cases hr0 : r0 = 0
        · rw [if_pos hr0, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr'
          subst hr'; exact ⟨hdi0, hbi0, hbt0⟩
        · rw [if_neg hr0, simulateQ_bind] at hr'; unfold detachedQuery at hr'
          cases hal0 : allowedAns ω s hq0 with
          | some a0 =>
            rw [hal0, simulateQ_pure, pure_bind] at hr'
            exact ih0 a0 (r0 - 1) s0 s hdi0 hbi0 hbt0 r' hr'
          | none =>
            rw [hal0] at hr'
            simp only [simulateQ_bind, simulateQ_spec_query, fixed, simulateQ_pure, pure_bind] at hr'
            obtain ⟨_, hbi0', hsd0', hsw0', hsp0', hlg0', _⟩ := recordBadDet_step ω base s hbi0 hq0 hal0
            have hdi0' := detInv_of_eq hdi0 hsd0' hsw0' hsp0' hlg0'
            have hbt0' := recordBadDet_badNow_mono ω s hq0 (base hq0) hbt0
            exact ih0 (base hq0) (r0 - 1) s0 _ hdi0' hbi0' hbt0' r' hr'
    | inr msg0 =>
      dsimp only at hr'
      by_cases hr0 : r0 = 0 ∨ s0 = 0
      · rw [if_pos hr0, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr'
        subst hr'; exact ⟨hdi0, hbi0, hbt0⟩
      · rw [if_neg hr0, simulateQ_bind, simulateQ_fixed_signStepDet, pure_bind] at hr'
        obtain ⟨hdi0', hbi0'⟩ := detInv_signStepDetFixed ω base s hdi0 hbi0 msg0
        have hbt0' : (signStepDetFixed ω base s msg0).2.badNow = true :=
          (signFromFound_badNow ω _ msg0 _).1.trans hbt0
        exact ih0 _ (r0 - 1) (s0 - 1) _ hdi0' hbi0' hbt0' r' hr'

theorem fixed_interact_real_le_detached {α : Type} (ω : FullSecrets M_FTS M_WOTS) (base : Hash)
    (ok : ValidTopRecord ω.v ω.top) (p : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem st, DetInv ω base st → BadInv ω base st →
      ∀ (kReal : Option (α × SigningLog M167Sizes × Nat) → ProbComp Bool)
        (kDet : Option (α × Nat) × DetState → ProbComp Bool),
      (∀ res st', DetInv ω base st' → BadInv ω base st' →
        (st'.badNow = false →
          Pr[= true | kReal (res.map fun x => (x.1, st'.log, x.2))] ≤ Pr[= true | kDet (res, st')]) ∧
        (st'.badNow = true → Pr[= true | kDet (res, st')] = 1)) →
      Pr[= true | simulateQ (fixed (fullOverlay base ω))
          (interactTrimmed (progWith signPlain) ω.sk p rem srem st.log) >>= kReal] ≤
      Pr[= true | simulateQ (fixed base) (detachedInteract ω p rem srem st) >>= kDet] := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem srem st hdi hbi kReal kDet hk
    change Pr[= true | simulateQ (fixed (fullOverlay base ω)) (pure (some (a, st.log, rem))) >>= kReal] ≤ _
    rw [detachedInteract_pure]; simp only [simulateQ_pure, pure_bind]
    by_cases hnb : st.badNow = false
    · exact (hk (some (a, rem)) st hdi hbi).1 hnb
    · have hbt : st.badNow = true := by cases h : st.badNow <;> simp [h] at hnb ⊢
      rw [(hk (some (a, rem)) st hdi hbi).2 hbt]; exact probOutput_le_one
  | query_bind q k ih =>
    intro rem srem st hdi hbi kReal kDet hk
    have hreal : interactTrimmed (progWith signPlain) ω.sk
        ((liftM ((World + SigningSpec M167Sizes).query q) :
            OracleComp (World + SigningSpec M167Sizes) ((World + SigningSpec M167Sizes).Range q)) >>= k)
        rem srem st.log =
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            interactTrimmed (progWith signPlain) ω.sk (k x) rem srem st.log
      | .inl (.inr hq) =>
          if rem = 0 then pure none
          else (liftM (World.query (.inr hq)) : OracleComp World _) >>= fun ans =>
            interactTrimmed (progWith signPlain) ω.sk (k ans) (rem - 1) srem st.log
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure none
          else liftM ((progWith signPlain) .sign (ω.sk, msg)) >>= fun ans =>
            interactTrimmed (progWith signPlain) ω.sk (k ans) (rem - 1) (srem - 1) (st.log ++ [⟨msg, ans⟩]) := by
      cases q with
      | inl wq => cases wq <;> simp [interactTrimmed]
      | inr msg => simp [interactTrimmed]
    rw [hreal, detachedInteract_query]
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        dsimp only; rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
        simp only [fixed, bind_assoc]; rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        exact ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (ih x rem srem st hdi hbi kReal kDet hk)
      | inr hq =>
        dsimp only
        by_cases h0 : rem = 0
        · rw [if_pos h0, if_pos h0, simulateQ_pure, simulateQ_pure, pure_bind, pure_bind]
          by_cases hnb : st.badNow = false
          · exact (hk none st hdi hbi).1 hnb
          · have hbt : st.badNow = true := by cases h : st.badNow <;> simp [h] at hnb ⊢
            rw [(hk none st hdi hbi).2 hbt]; exact probOutput_le_one
        · rw [if_neg h0, if_neg h0, simulateQ_bind, simulateQ_spec_query, simulateQ_bind]
          simp only [fixed, pure_bind]; unfold detachedQuery
          cases hal : allowedAns ω st hq with
          | some ans =>
            have hfo := allowedAns_eq_fullOverlay ω base st hal
            rw [hfo, simulateQ_pure, pure_bind]
            exact ih ans (rem - 1) srem st hdi hbi kReal kDet hk
          | none =>
            simp only [simulateQ_bind, simulateQ_spec_query, fixed, simulateQ_pure, pure_bind]
            obtain ⟨hstep, hbi1, hsd1, hsw1, hsp1, hlg1, _⟩ := recordBadDet_step ω base st hbi hq hal
            set st1 := recordBadDet ω st hq (base hq)
            have hdi1 : DetInv ω base st1 := detInv_of_eq hdi hsd1 hsw1 hsp1 hlg1
            by_cases hnb1 : st1.badNow = false
            · have hfo : fullOverlay base ω hq = base hq := (hstep hnb1).2
              rw [hfo, ← hlg1]
              exact ih (base hq) (rem - 1) srem st1 hdi1 hbi1 kReal kDet hk
            · have hbt1 : st1.badNow = true := by cases h : st1.badNow <;> simp [h] at hnb1 ⊢
              have hrhsOne : Pr[= true | simulateQ (fixed base)
                  (detachedInteract ω (k (base hq)) (rem - 1) srem st1) >>= kDet] = 1 := by
                rw [probOutput_bind_eq_tsum]
                have hpt : ∀ r', Pr[= r' | simulateQ (fixed base)
                    (detachedInteract ω (k (base hq)) (rem - 1) srem st1)] * Pr[= true | kDet r'] =
                    Pr[= r' | simulateQ (fixed base) (detachedInteract ω (k (base hq)) (rem - 1) srem st1)] := by
                  intro r'
                  by_cases hr' : r' ∈ support (simulateQ (fixed base)
                      (detachedInteract ω (k (base hq)) (rem - 1) srem st1))
                  · obtain ⟨hdi', hbi', hbt'⟩ :=
                      detachedInteract_fixed_bad_stays ω base (k (base hq)) (rem - 1) srem st1 hdi1 hbi1 hbt1 r' hr'
                    rw [(hk r'.1 r'.2 hdi' hbi').2 hbt', mul_one]
                  · rw [probOutput_eq_zero _ r' hr', zero_mul]
                simp_rw [hpt]
                exact tsum_probOutput_of_probFailure_zero _ (by simp)
              rw [hrhsOne]; exact probOutput_le_one
    | inr msg =>
      dsimp only
      by_cases h0 : rem = 0 ∨ srem = 0
      · rw [if_pos h0, if_pos h0, simulateQ_pure, simulateQ_pure, pure_bind, pure_bind]
        by_cases hnb : st.badNow = false
        · exact (hk none st hdi hbi).1 hnb
        · have hbt : st.badNow = true := by cases h : st.badNow <;> simp [h] at hnb ⊢
          rw [(hk none st hdi hbi).2 hbt]; exact probOutput_le_one
      · rw [if_neg h0, if_neg h0, simulateQ_bind, simulateQ_fixed_liftM', pure_bind]
        rw [simulateQ_bind, simulateQ_fixed_signStepDet, pure_bind]
        obtain ⟨hdi1, hbi1⟩ := detInv_signStepDetFixed ω base st hdi hbi msg
        have hfst := signStepDetFixed_fst ω base st msg ok
        have hlg := signStepDetFixed_log ω base st msg ok
        have hsp : (progWith signPlain) .sign (ω.sk, msg) = signPlain (ω.sk, msg) := rfl
        rw [hsp, ← hlg, ← hfst]
        exact ih (signStepDetFixed ω base st msg).1 (rem - 1) (srem - 1) (signStepDetFixed ω base st msg).2
          hdi1 hbi1 kReal kDet hk

theorem evalDetHash_badNow_mono {β : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (base : Hash) (p' : OracleComp HashSpec β) :
    ∀ (s0 : DetState), s0.badNow = true → (evalDetHash ω base p' s0).2.badNow = true := by
  induction p' using OracleComp.inductionOn with
  | pure _ => intro _ h; exact h
  | query_bind q0 k0 ih0 =>
    intro s0 h; rw [evalDetHash_query_bind]
    cases allowedAns ω s0 q0 with
    | some a => exact ih0 a s0 h
    | none => exact ih0 (base q0) _ (recordBadDet_badNow_mono ω s0 q0 (base q0) h)

/-! ### 4. Main detached domination (`real_le_detached_plus_cap`) -/

noncomputable def kReal5b (h : Hash) (pk : PublicKey) :
    Option (Option (Forgery M167Sizes) × SigningLog M167Sizes × Nat) → ProbComp Bool := fun res =>
  match res with
  | none => pure false
  | some (none, _, _) => pure false
  | some (some forgery, log, remAfter) => pure (evalWithAnswerFn h (verifyTrimmed (progWith signPlain) pk log forgery remAfter))

noncomputable def kDet5b (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (pk : PublicKey) :
    Option (Option (Forgery M167Sizes) × Nat) × DetState → ProbComp Bool := fun r =>
  match r with
  | (some (some forgery, remAfter), st1) =>
      if st1.log.Contains forgery.message forgery.signature then pure (finalBad st1)
      else pure (finalBad (evalDetHash ω base
        (cut (fun _ => 1) (idealProgram .verify (forgery.message, pk, forgery.signature)) remAfter) st1).2)
  | (_, st1) => pure (finalBad st1)

theorem real_game_split (h : Hash) (sk : SecretKey) (pk : PublicKey) (Q : Nat) (adv : Adversary M167Sizes)
    (hkg : evalWithAnswerFn h ((progWith signPlain) .keygen sk) = some pk) :
    simulateQ (fixed h) (gameTrimmedWithSk (progWith signPlain) Q adv sk) =
      simulateQ (fixed h) (interactTrimmed (progWith signPlain) sk (adv pk) Q (min Q LIFETIME) []) >>= kReal5b h pk := by
  unfold gameTrimmedWithSk
  rw [simulateQ_bind, simulateQ_fixed_liftM', pure_bind, hkg]
  show simulateQ (fixed h) (interactTrimmed (progWith signPlain) sk (adv pk) Q (min Q LIFETIME) [] >>= fun res => _) = _
  rw [simulateQ_bind]
  refine bind_congr fun res => ?_
  rcases res with _ | ⟨_ | forgery, log, remAfter⟩
  · rfl
  · rfl
  · exact simulateQ_fixed_liftM' _ _

theorem det_game_split (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (Q : Nat) (adv : Adversary M167Sizes)
    {w : TopTrial} (win : ω.top.outcome = .found w) :
    simulateQ (fixed base) (detachedGame ω Q adv) =
      simulateQ (fixed base) (detachedInteract ω (adv (pkRootOf (ω.v.av topRootSite))) Q (min Q LIFETIME)
        initDetState) >>= kDet5b ω base (pkRootOf (ω.v.av topRootSite)) := by
  rw [detachedGame, detachedFinal, win]
  unfold detachedFinalWin
  rw [map_bind, simulateQ_bind]
  refine bind_congr fun r => ?_
  rcases r with ⟨_ | ⟨_ | forgery, remAfter⟩, st1⟩
  · simp [kDet5b]
  · simp [kDet5b]
  · show simulateQ (fixed base) (finalBad <$> (if st1.log.Contains forgery.message forgery.signature then pure st1
        else detachedRunHash ω (cut (fun _ => 1) (idealProgram .verify (forgery.message, pkRootOf (ω.v.av topRootSite),
          forgery.signature)) remAfter) st1 >>= fun p => pure p.2)) = _
    split_ifs with hlog
    · simp only [map_pure, simulateQ_pure, kDet5b, if_pos hlog]
    · rw [map_bind, simulateQ_bind, simulateQ_fixed_detachedRunHash, pure_bind]
      simp only [map_pure, simulateQ_pure, kDet5b, if_neg hlog]

theorem kont5b_bad (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (pk : PublicKey)
    (res : Option (Option (Forgery M167Sizes) × Nat)) (st' : DetState) (hbt' : st'.badNow = true) :
    Pr[= true | kDet5b ω base pk (res, st')] = 1 := by
  have hfb : finalBad st' = true := by unfold finalBad; rw [hbt']; rfl
  rcases res with _ | ⟨_ | forgery, remAfter⟩
  · simp only [kDet5b, probOutput_pure, hfb, ↓reduceIte]
  · simp only [kDet5b, probOutput_pure, hfb, ↓reduceIte]
  · simp only [kDet5b]
    split_ifs
    · simp only [probOutput_pure, hfb, ↓reduceIte]
    · have hstay := evalDetHash_badNow_mono ω base
        (cut (fun _ => 1) (idealProgram .verify (forgery.message, pk, forgery.signature)) remAfter) st' hbt'
      have hfb2 : finalBad (evalDetHash ω base
          (cut (fun _ => 1) (idealProgram .verify (forgery.message, pk, forgery.signature)) remAfter) st').2 = true := by
        unfold finalBad; rw [hstay]; rfl
      simp only [probOutput_pure, hfb2, ↓reduceIte]

theorem kont5b_good (ω : FullSecrets M_FTS M_WOTS) (base : Hash)
    {w : TopTrial} (ok : ValidTopRecord ω.v ω.top) (win : ω.top.outcome = .found w)
    (res : Option (Option (Forgery M167Sizes) × Nat)) (st' : DetState)
    (hdi' : DetInv ω base st') (hbi' : BadInv ω base st') :
    Pr[= true | kReal5b (fullOverlay base ω) (pkRootOf (ω.v.av topRootSite))
        (res.map fun x => (x.1, st'.log, x.2))] ≤
      Pr[= true | kDet5b ω base (pkRootOf (ω.v.av topRootSite)) (res, st')] := by
  rcases res with _ | ⟨_ | forgery, remAfter⟩
  · simp only [Option.map_none, kReal5b, probOutput_pure]; simp
  · simp only [Option.map_some, kReal5b, probOutput_pure]; simp
  · simp only [Option.map_some, kReal5b, kDet5b]
    by_cases hlog : st'.log.Contains forgery.message forgery.signature
    · rw [if_pos hlog]
      have hvf : evalWithAnswerFn (fullOverlay base ω)
          (verifyTrimmed (progWith signPlain) (pkRootOf (ω.v.av topRootSite)) st'.log forgery remAfter) = false := by
        unfold verifyTrimmed; rw [evalWithAnswerFn_bind]
        generalize evalWithAnswerFn (fullOverlay base ω) (cut (fun _ => 1)
          ((progWith signPlain) .verify (forgery.message, pkRootOf (ω.v.av topRootSite), forgery.signature)) remAfter) = o
        rcases o with _ | _ | u
        · rfl
        · rfl
        · cases u; simp [hlog]
      rw [hvf, probOutput_pure]; simp
    · rw [if_neg hlog]
      by_cases hfb : finalBad (evalDetHash ω base (cut (fun _ => 1)
          (idealProgram .verify (forgery.message, pkRootOf (ω.v.av topRootSite), forgery.signature)) remAfter) st').2 = true
      · rw [hfb, probOutput_pure, probOutput_pure]; simp only [↓reduceIte]; split_ifs <;> simp
      · have hfbF : finalBad (evalDetHash ω base (cut (fun _ => 1)
            (idealProgram .verify (forgery.message, pkRootOf (ω.v.av topRootSite), forgery.signature)) remAfter) st').2 =
              false := by
          cases h : finalBad _ <;> simp [h] at hfb ⊢
        have hvf := verify_false_of_finalBad_false ω base ok win st' hdi' hbi' forgery remAfter hlog hfbF
        rw [hvf, probOutput_pure]; simp

/-- On a failed key generation the game returns `false` with no further call
(stated for abstract programs, so that nothing can evaluate the key generator). -/
private theorem game_keygen_none (h : Hash) (programs : Programs M167Sizes) (Q : Nat)
    (adv : Adversary M167Sizes) (sk : SecretKey)
    (hkg : evalWithAnswerFn h (programs .keygen sk) = none) :
    simulateQ (fixed h) (gameTrimmedWithSk programs Q adv sk) = pure false := by
  unfold gameTrimmedWithSk
  rw [simulateQ_bind, simulateQ_fixed_liftM', pure_bind, hkg]
  simp only [simulateQ_pure]

theorem realOnSecrets_le_detached (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (Q : Nat)
    (adv : Adversary M167Sizes) (ok : ValidTopRecord ω.v ω.top) :
    Pr[= true | simulateQ (fixed (fullOverlay base ω)) (gameTrimmedWithSk (progWith signPlain) Q adv ω.sk)] ≤
    Pr[= true | simulateQ (fixed base) (detachedGame ω Q adv)] := by
  have projected : (progWith signPlain) .keygen ω.sk = keygenIdeal ω.sk := rfl
  have key := eval_keygenIdeal_fullOverlay base ω ok
  cases win : ω.top.outcome with
  | exhausted =>
    rw [win] at key
    have hnone : evalWithAnswerFn (fullOverlay base ω) ((progWith signPlain) .keygen ω.sk) = none := by
      rw [projected]; exact key
    rw [game_keygen_none _ _ Q adv ω.sk hnone]
    simp only [probOutput_pure, Bool.true_eq_false, reduceCtorEq, if_false, ↓reduceIte, zero_le]
  | found w =>
    rw [win] at key
    rw [real_game_split (fullOverlay base ω) ω.sk _ Q adv (by rw [projected]; exact key), det_game_split ω base Q adv win]
    exact fixed_interact_real_le_detached ω base ok _ Q (min Q LIFETIME) initDetState
      (detInv_init ω base) (badInv_init ω base) _ _
      (fun res st' hdi' hbi' => ⟨fun _ => kont5b_good ω base ok win res st' hdi' hbi',
        fun hbt' => kont5b_bad ω base _ res st' hbt'⟩)

theorem trimmed_plain_le_detached (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[= true | (simulateQ shared (gameTrimmed (progWith signPlain) Q adv)).run' ∅] ≤
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame ω Q adv)).run' ∅] := by
  rw [trimmed_plain_eq_realOnSecrets]
  set D := allDomain Q adv
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum
  intro ω
  by_cases hs : ω ∈ support (sampleFullSecrets M_FTS M_WOTS D)
  · have src := hs
    rw [sampleFullSecrets, mem_support_bind_iff] at src
    obtain ⟨sk, _, hr⟩ := src
    have ok := sampled_top_valid hr
    apply mul_le_mul' le_rfl
    have hsh : Pr[= true | (simulateQ shared (detachedGame ω Q adv)).run' ∅] =
        Pr[= true | tableDraw D >>= fun g =>
          simulateQ (fixed (extend D ∅ g)) (detachedGame ω Q adv)] := by
      rw [← probOutput_evalSPMF, shared_eager (detachedGame ω Q adv) D
        (footprint_detachedGame_subset_allDomain ω Q adv) ∅, probOutput_evalSPMF]
    rw [hsh, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
    exact ENNReal.tsum_le_tsum fun g => mul_le_mul' le_rfl (realOnSecrets_le_detached ω (extend D ∅ g) Q adv ok)
  · rw [probOutput_eq_zero _ ω hs, zero_mul, zero_mul]

theorem real_le_detached_plus_cap (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame ω Q adv)).run' ∅] +
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) :=
  (real_le_trimmed adv Q).trans <|
    (trimmed_ideal_le_plain adv Q).trans <|
      add_le_add (trimmed_plain_le_detached adv Q) le_rfl

/-! ### 5. `SafeSync` invariance & 3-way split (`finalBadOSafe`, `finalBadH`, `BadHalfCasc`) -/

/-- The `H_msg` part of `finalBad`. -/
noncomputable def finalBadH (st : DetState) : Bool := st.tag3.any (hmsgBadEntry st)

/-- The causal safe non-`H_msg` part of `finalBad`: `badNowSafe` or WOTS codeword collision. -/
noncomputable def finalBadOSafe (st : DetState) : Bool :=
  st.badNowSafe ||
  st.tag4Ans.any (fun p =>
    match st.sw p.1 with
    | some (_, cw0) => decide (decodeHWots0 p.1.l.val p.2 = some cw0)
    | none => false)

/-- Averaged detached game law on final `DetState`. -/
noncomputable def detachedWinSt (Q : Nat) (adv : Adversary M167Sizes) : ProbComp DetState :=
  sampleFullSecrets M_FTS M_WOTS (allDomain Q adv) >>= fun ω =>
    (simulateQ shared (detachedFinal ω Q adv)).run' ∅

theorem detachedWin_eq (Q : Nat) (adv : Adversary M167Sizes) :
    Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame ω Q adv)).run' ∅] =
      Pr[fun st => finalBad st = true | detachedWinSt Q adv] := by
  unfold detachedWinSt detachedGame
  rw [probOutput_bind_eq_tsum, probEvent_bind_eq_tsum]
  refine tsum_congr fun ω => ?_; congr 1
  rw [simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map,
    ← probEvent_eq_eq_probOutput, probEvent_map, probEvent_map, probEvent_map]
  rfl

private theorem evalDetHash_safeSync {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (base : Hash) (p : OracleComp HashSpec α) :
    ∀ st, SafeSync st → SafeSync (evalDetHash ω base p st).2 := by
  induction p using OracleComp.inductionOn with
  | pure a => intro st hs; exact hs
  | query_bind q k ih =>
    intro st hs; rw [evalDetHash_query_bind]
    cases allowedAns ω st q with
    | some a => exact ih a st hs
    | none => exact ih (base q) _ (recordBadDet_safeSync ω st q (base q) hs)

private theorem detachedInteract_fixed_safeSync {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (base : Hash) (p : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem st, SafeSync st →
      ∀ r ∈ support (simulateQ (fixed base) (detachedInteract ω p rem srem st)), SafeSync r.2 := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem srem st hs r hr
    rw [detachedInteract_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact hs
  | query_bind q k ih =>
    intro rem srem st hs r hr; rw [detachedInteract_query] at hr
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        dsimp only at hr; rw [simulateQ_bind, simulateQ_spec_query] at hr; simp only [fixed] at hr
        rw [mem_support_bind_iff] at hr; rcases hr with ⟨x, _, hkx⟩
        exact ih x rem srem st hs r hkx
      | inr hq =>
        dsimp only at hr
        by_cases h0 : rem = 0
        · rw [if_pos h0, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hs
        · rw [if_neg h0, simulateQ_bind] at hr; unfold detachedQuery at hr
          cases hal : allowedAns ω st hq with
          | some a => rw [hal, simulateQ_pure, pure_bind] at hr; exact ih a (rem - 1) srem st hs r hr
          | none =>
            rw [hal] at hr; simp only [simulateQ_bind, simulateQ_spec_query, fixed, simulateQ_pure, pure_bind] at hr
            exact ih (base hq) (rem - 1) srem _ (recordBadDet_safeSync ω st hq (base hq) hs) r hr
    | inr msg =>
      dsimp only at hr
      by_cases h0 : rem = 0 ∨ srem = 0
      · rw [if_pos h0, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hs
      · rw [if_neg h0, simulateQ_bind, simulateQ_fixed_signStepDet, pure_bind] at hr
        have hs1 : SafeSync (signStepDetFixed ω base st msg).2 := signFromFound_safeSync ω _ msg _ hs
        exact ih _ (rem - 1) (srem - 1) _ hs1 r hr

theorem detachedFinal_fixed_safeSync (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (Q : Nat)
    (adv : Adversary M167Sizes) {st : DetState}
    (hst : st ∈ support (simulateQ (fixed base) (detachedFinal ω Q adv))) : SafeSync st := by
  cases hw : ω.top.outcome with
  | exhausted =>
    simp only [detachedFinal, hw, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
    rw [hst]; exact safeSync_init
  | found w =>
    rw [detachedFinal, hw, detachedFinalWin] at hst
    rw [simulateQ_bind, mem_support_bind_iff] at hst
    rcases hst with ⟨⟨res, st1⟩, hr1, hr2⟩
    have hs1 : SafeSync st1 := detachedInteract_fixed_safeSync ω base _ Q (min Q LIFETIME) initDetState safeSync_init _ hr1
    rcases res with _ | ⟨_ | forgery, remAfter⟩
    · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr2; subst hr2; exact hs1
    · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr2; subst hr2; exact hs1
    · dsimp only at hr2
      split_ifs at hr2
      · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr2; subst hr2; exact hs1
      · rw [simulateQ_bind, simulateQ_fixed_detachedRunHash, pure_bind, simulateQ_pure,
            support_pure, Set.mem_singleton_iff] at hr2
        subst hr2
        exact evalDetHash_safeSync ω base _ st1 hs1

theorem detachedWinSt_safeSync (Q : Nat) (adv : Adversary M167Sizes) {st : DetState}
    (hst : st ∈ support (detachedWinSt Q adv)) : SafeSync st := by
  unfold detachedWinSt at hst
  rw [mem_support_bind_iff] at hst
  rcases hst with ⟨ω, _, hstω⟩
  have hsup : support ((simulateQ shared (detachedFinal ω Q adv)).run' ∅) =
      support (tableDraw (allDomain Q adv) >>= fun g =>
        simulateQ (fixed (extend (allDomain Q adv) ∅ g)) (detachedFinal ω Q adv)) := by
    ext x
    have hpo : Pr[= x | (simulateQ shared (detachedFinal ω Q adv)).run' ∅] =
        Pr[= x | tableDraw (allDomain Q adv) >>= fun g =>
          simulateQ (fixed (extend (allDomain Q adv) ∅ g)) (detachedFinal ω Q adv)] := by
      rw [← probOutput_evalSPMF,
        shared_eager (detachedFinal ω Q adv) (allDomain Q adv) (footprint_detachedFinal_subset_allDomain ω Q adv) ∅,
        probOutput_evalSPMF]
    rw [← not_iff_not, ← probOutput_eq_zero_iff, ← probOutput_eq_zero_iff, hpo]
  rw [hsup, mem_support_bind_iff] at hstω
  rcases hstω with ⟨g, _, hstg⟩
  exact detachedFinal_fixed_safeSync ω (extend (allDomain Q adv) ∅ g) Q adv hstg

/-- **3-way split of the detached game**: `finalBad` is covered by causal safe `finalBadOSafe`,
    `H_msg` forgery `finalBadH`, and the bad-tape half-cascade event `BadHalfCasc st.sd`. -/
theorem detachedWin_le_split3 (Q : Nat) (adv : Adversary M167Sizes) :
    Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame ω Q adv)).run' ∅] ≤
      Pr[fun st => finalBadOSafe st = true | detachedWinSt Q adv] +
      Pr[fun st => finalBadH st = true | detachedWinSt Q adv] +
      Pr[fun st => BadHalfCasc st.sd | detachedWinSt Q adv] := by
  rw [detachedWin_eq]
  have h1 : Pr[fun st => finalBad st = true | detachedWinSt Q adv] ≤
      Pr[fun st => (finalBadOSafe st = true ∨ finalBadH st = true) ∨ BadHalfCasc st.sd | detachedWinSt Q adv] := by
    refine probEvent_mono fun st hsup hfb => ?_
    by_cases hhc : BadHalfCasc st.sd
    · exact Or.inr hhc
    · left
      have hsync : st.badNow = st.badNowSafe := detachedWinSt_safeSync Q adv hsup hhc
      unfold finalBad at hfb; unfold finalBadOSafe finalBadH
      rw [hsync] at hfb
      cases hb : st.badNowSafe <;> cases ht : st.tag3.any (hmsgBadEntry st) <;> simp [hb, ht] at hfb ⊢
      exact hfb
  exact h1.trans <| (probEvent_or_le _ _ _).trans <| add_le_add (probEvent_or_le _ _ _) le_rfl

end ShrincsGolfCandidate.M167_2832.SecDetached
