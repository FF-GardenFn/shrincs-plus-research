import ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899B2

/-!
# EXT-15B · `BlindSim2899B3.lean`: §5b, part 3 — zero forgery at a good end state, lock-step coupling

Port of Wave D's `BlindGame.lean` §5b (`fixed_realOnSecrets_le_detached`, `trimmed_le_detached_shared`) to the 2,899 B
detached game of `BlindSim2899B1.lean`.

For a fixed oracle `base` and planted secrets `ω`, the real trimmed game on `fullOverlay base ω` and the detached game
on `base` run in lock-step (answers, signatures and logs equal) until the detached game raises a bad flag; when the
detached game ends without `finalBad`, EXT-13's `no_forgery_when_good` shows the real forgery was replayed. The
`H_msg` hypothesis of `no_forgery_when_good` is discharged from the detached `H_msg` bad event: a verifier `H_msg`
query whose answer is `bgsDigestCoveredGT`-covered is, by `¬ finalBad`, the signature point of its (signed) message,
and `DetInv.hsig` supplies the accepted-trial facts.

The sign program enters only through `SignIface.val_sound` (in `detInv_signStepDetFixed`). So
`realOnSecrets_le_detached`, `trimmed_le_detached` and `real_le_detached` hold for every `sgn` meeting the interface,
a capped signer included.

**Carry1** (derived from the accepted 2,881-byte leader's file of the same path, with the layer-carry steps of the
earlier accepted family's `BlindSim2899B3.lean`; both from the organizer's Apache 2.0 repository): `hWots` of
`no_forgery_when_good` is now about the TARGET decoder `decodeTargetC w.l (topDigitV ω.v w)`. On an allowed (planted)
query the answer is the shift of the raw answer, so the target decode is the reference decode of the raw answer
(`decodeTargetC_carryShift`); on a recorded Case-2 query the target decode of `base q` is the reference decode of
the recorded inverse shift, which `¬ finalBad` excludes.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Carry1 (carryShift)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] keygenIdeal signIdeal verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome overlaySearchAux patchAt

/-! ### 6. Zero forgery at the end of a good detached run -/

theorem verify_false_of_finalBad_false (ω : FullSecrets M_FTS M_WOTS) (base : Hash)
    (st1 : DetState) (hdi1 : DetInv ω base st1) (hbi1 : BadInv ω base st1)
    (forgery : Forgery bgs4Sizes) (remAfter : Nat)
    (hnotLog : ¬ st1.log.Contains forgery.message forgery.signature)
    (hfb : finalBad (evalDetHash ω base
      (cut (fun _ => 1) (verifyIdeal (forgery.message, pkRootOf (ω.v.av topRootSite), forgery.signature))
        remAfter) st1).2 = false) (programs : Programs bgs4Sizes)
    (hverP : ∀ x, programs .verify x = verifyIdeal x) :
    evalWithAnswerFn (fullOverlay base ω)
      (verifyTrimmed programs (pkRootOf (ω.v.av topRootSite)) st1.log forgery remAfter) = false := by
  classical
  set h := fullOverlay base ω
  set pk := pkRootOf (ω.v.av topRootSite)
  set cutV := cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter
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
  rw [evalWithAnswerFn_bind, hverP]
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
      obtain ⟨hver, hqSub⟩ :=
        eval_cut_some_eq h (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter (some ()) hcut
      have hlogHas : st2.log.Contains forgery.message forgery.signature := by
        apply no_forgery_when_good (h_real := h) (sk := ω.sk) (v := ω.v) (sd := st2.sd) (sw := st2.sw)
          (fullOverlay_agrees base ω) hdi2.hcons
          (fun w ctr0 cw0 hw => by
            obtain ⟨gd, _, hwEq⟩ := hdi2.hcons.toDigest w (by rw [hw]; rfl)
            have hraw := hdi2.hswRaw w ctr0 cw0 hw
            rw [hwEq] at hraw ⊢
            rw [honestWotsSearch_fullOverlay base ω ⟨gd.pos.toNat, gd.pos.isLt⟩ w.l]
            exact hraw)
          hver
          (fun q => allowedAns ω st1 q = some (h q) ∨ q ∈ st2.seenCase2)
          (fun q hq => hQcut q (hqSub q hq))
        · -- hCirc
          intro q s xs hQv hfr hmatch
          rcases hQv with hal | hseen
          · unfold allowedAns at hal; rw [hfr] at hal; dsimp only at hal
            split_ifs at hal with hcond
            exact ⟨hcond.1, fun u hu => hsd2.symm ▸ hsw2.symm ▸ hcond.2 u hu⟩
          · obtain ⟨hfo, hnoMatch, _, _⟩ := hseenInv q hseen
            rw [detAns_of_none ω _ (hMsgFrame_none_of_tag' (by
              rw [queryTag_eq_zero_of_frame hfr]; simp [TAG_CIRCUIT, TAG_H_MSG]))] at hfo
            change h q = base q at hfo
            rw [hfo] at hmatch
            exact absurd hmatch (hnoMatch s xs hfr)
        · -- hWots
          intro q w c lt rt ctr0 cw0 hQv hwf hsw hdec
          rcases hQv with hal | hseen
          · unfold allowedAns at hal
            have htag : queryTag q = TAG_H_WOTS := queryTag_of_wotsFrame hwf
            have h0 : frame q = none := by
              cases hf : frame q with
              | none => rfl
              | some r =>
                have := queryTag_eq_zero_of_frame hf; rw [htag] at this; simp [TAG_H_WOTS, TAG_CIRCUIT] at this
            rw [h0, hwf] at hal; dsimp only at hal
            split_ifs at hal with hcond
            injection hal with hans
            have hdec' : decodeHWots0 w.l.val (vecPrefix (htSearchCap M_WOTS w.l.val) (htSearchCap_le M_WOTS w.l.val)
                (ω.wotsRaw w) ⟨c, hcond.2.2.1⟩) = some cw0 := by
              change decodeHWots0 w.l.val (ω.wotsRaw w ⟨c, lt_of_lt_of_le hcond.2.2.1
                (htSearchCap_le M_WOTS w.l.val)⟩) = some cw0
              rw [← decodeTargetC_carryShift (topDigitV_lt ω.v w), hans]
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
            rw [detAns_of_none ω _ (hMsgFrame_none_of_tag' (by
              rw [queryTag_of_wotsFrame hwf]; simp [TAG_H_WOTS, TAG_H_MSG]))] at hfo
            change h q = base q at hfo
            rw [hfo] at hdec
            have hmem := hmem4 w c lt rt hwf
            have hdec0 : decodeHWots0 w.l.val ((carryShift w.l.val (topDigitV ω.v w)).symm (base q)) = some cw0 := by
              rw [← decodeTargetC_carryShift (topDigitV_lt ω.v w), Equiv.apply_symm_apply]
              exact hdec
            have hall := List.any_eq_false.mp htag4F (w, (carryShift w.l.val (topDigitV ω.v w)).symm (base q)) hmem
            simp only [hsw, hdec0, decide_true] at hall; exact hall trivial
        · -- hMsg
          intro q r m gd hQv hmf hdec hcov
          rcases hQv with hal | hseen
          · rw [allowedAns_of_hMsgFrame ω st1 hmf] at hal; cases hal
          · obtain ⟨hfo, _, hmem3, _⟩ := hseenInv q hseen
            rw [detAns_of_hMsg ω _ hmf] at hfo
            change h q = gateRelabelV ω.v (base q) at hfo
            rw [hfo, decodeHMsgV_gateRelabelV] at hdec
            have hmem := hmem3 r m hmf
            have hall := List.any_eq_false.mp htag3F (r, m, base q) hmem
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
            refine ⟨sig', hl', (eval_signIdealPlain_fullOverlay base ω m).trans hs', j, gdj, ?_, ?_, ?_, ?_⟩
            · intro k hk
              rw [hprf]
              exact (trialRejected_iff base ω m k).mpr (hrej k hk)
            · rw [hprf]
              show decodeHMsgV ω.v (fullOverlay base ω (wireHMsg (rAt (rOfAns (ω.prfMsg m)) j) m)) = some gdj
              rw [decodeHMsgV_fullOverlay_wireHMsg]; exact hdj
            · intro l
              rw [honestWotsSearch_fullOverlay base ω ⟨gdj.pos.toNat, gdj.pos.isLt⟩ l, hSj l]; rfl
            · rw [hprf]; exact hrj
      rw [hlg2] at hlogHas
      exact hnotLog hlogHas

/-! ### 7. Lock-step coupling of the interactions -/

theorem detachedInteract_fixed_bad_stays {β : Type} {sgn : SignProg} (hI : SignIface sgn)
    (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (p' : OracleComp (World + SigningSpec bgs4Sizes) β) :
    ∀ (r0 s0 : Nat) (s : DetState), DetInv ω base s → BadInv ω base s → s.badNow = true →
      ∀ r' ∈ support (simulateQ (fixed base) (detachedInteract sgn ω p' r0 s0 s)),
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
        dsimp only at hr'
        rw [simulateQ_bind, simulateQ_spec_query] at hr'
        simp only [fixed] at hr'
        rw [mem_support_bind_iff] at hr'; rcases hr' with ⟨x, _, hkx⟩
        exact ih0 x r0 s0 s hdi0 hbi0 hbt0 r' hkx
      | inr hq0 =>
        dsimp only at hr'
        by_cases hr0 : r0 = 0
        · rw [if_pos hr0, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr'
          subst hr'; exact ⟨hdi0, hbi0, hbt0⟩
        · rw [if_neg hr0, simulateQ_bind] at hr'
          unfold detachedQuery at hr'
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
            exact ih0 (detAns ω hq0 (base hq0)) (r0 - 1) s0 _ hdi0' hbi0' hbt0' r' hr'
    | inr msg0 =>
      dsimp only at hr'
      by_cases hr0 : r0 = 0 ∨ s0 = 0
      · rw [if_pos hr0, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr'
        subst hr'; exact ⟨hdi0, hbi0, hbt0⟩
      · rw [if_neg hr0, simulateQ_bind, simulateQ_fixed_signStepDet, pure_bind] at hr'
        obtain ⟨hdi0', hbi0'⟩ := detInv_signStepDetFixed hI ω base s hdi0 hbi0 msg0
        have hbt0' : (signStepDetFixed sgn ω base s msg0).2.badNow = true :=
          signFromFound_badNow_mono ω _ msg0 _ _ hbt0
        exact ih0 _ (r0 - 1) (s0 - 1) _ hdi0' hbi0' hbt0' r' hr'

theorem fixed_interact_real_le_detached {α : Type} {sgn : SignProg} (hI : SignIface sgn)
    (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (p : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ rem srem st, DetInv ω base st → BadInv ω base st →
      ∀ (kReal : Option (α × SigningLog bgs4Sizes × Nat) → ProbComp Bool)
        (kDet : Option (α × Nat) × DetState → ProbComp Bool),
      (∀ res st', DetInv ω base st' → BadInv ω base st' →
        (st'.badNow = false →
          Pr[= true | kReal (res.map fun x => (x.1, st'.log, x.2))] ≤ Pr[= true | kDet (res, st')]) ∧
        (st'.badNow = true → Pr[= true | kDet (res, st')] = 1)) →
      Pr[= true | simulateQ (fixed (fullOverlay base ω))
          (interactTrimmed (progWith sgn) ω.sk p rem srem st.log) >>= kReal] ≤
      Pr[= true | simulateQ (fixed base) (detachedInteract sgn ω p rem srem st) >>= kDet] := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem srem st hdi hbi kReal kDet hk
    change Pr[= true | simulateQ (fixed (fullOverlay base ω)) (pure (some (a, st.log, rem))) >>= kReal] ≤ _
    rw [detachedInteract_pure]
    simp only [simulateQ_pure, pure_bind]
    by_cases hnb : st.badNow = false
    · exact (hk (some (a, rem)) st hdi hbi).1 hnb
    · have hbt : st.badNow = true := by cases h : st.badNow <;> simp [h] at hnb ⊢
      rw [(hk (some (a, rem)) st hdi hbi).2 hbt]; exact probOutput_le_one
  | query_bind q k ih =>
    intro rem srem st hdi hbi kReal kDet hk
    have hreal : interactTrimmed (progWith sgn) ω.sk
        ((liftM ((World + SigningSpec bgs4Sizes).query q) :
            OracleComp (World + SigningSpec bgs4Sizes) ((World + SigningSpec bgs4Sizes).Range q)) >>= k)
        rem srem st.log =
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            interactTrimmed (progWith sgn) ω.sk (k x) rem srem st.log
      | .inl (.inr hq) =>
          if rem = 0 then pure none
          else (liftM (World.query (.inr hq)) : OracleComp World _) >>= fun ans =>
            interactTrimmed (progWith sgn) ω.sk (k ans) (rem - 1) srem st.log
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure none
          else liftM ((progWith sgn) .sign (ω.sk, msg)) >>= fun ans =>
            interactTrimmed (progWith sgn) ω.sk (k ans) (rem - 1) (srem - 1) (st.log ++ [⟨msg, ans⟩]) := by
      cases q with
      | inl wq => cases wq <;> rfl
      | inr msg => rfl
    rw [hreal, detachedInteract_query]
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        dsimp only
        rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
        simp only [fixed, bind_assoc]
        rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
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
          simp only [fixed, pure_bind]
          unfold detachedQuery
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
            · have hfo : fullOverlay base ω hq = detAns ω hq (base hq) := (hstep hnb1).2
              rw [hfo, ← hlg1]
              exact ih (detAns ω hq (base hq)) (rem - 1) srem st1 hdi1 hbi1 kReal kDet hk
            · have hbt1 : st1.badNow = true := by cases h : st1.badNow <;> simp [h] at hnb1 ⊢
              have hrhsOne : Pr[= true | simulateQ (fixed base)
                  (detachedInteract sgn ω (k (detAns ω hq (base hq))) (rem - 1) srem st1) >>= kDet] = 1 := by
                rw [probOutput_bind_eq_tsum]
                have hpt : ∀ r', Pr[= r' | simulateQ (fixed base)
                    (detachedInteract sgn ω (k (detAns ω hq (base hq))) (rem - 1) srem st1)] * Pr[= true | kDet r'] =
                    Pr[= r' | simulateQ (fixed base) (detachedInteract sgn ω (k (detAns ω hq (base hq))) (rem - 1) srem st1)] := by
                  intro r'
                  by_cases hr' : r' ∈ support (simulateQ (fixed base)
                      (detachedInteract sgn ω (k (detAns ω hq (base hq))) (rem - 1) srem st1))
                  · obtain ⟨hdi', hbi', hbt'⟩ :=
                      detachedInteract_fixed_bad_stays hI ω base (k (detAns ω hq (base hq))) (rem - 1) srem st1 hdi1 hbi1 hbt1
                        r' hr'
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
        obtain ⟨hdi1, hbi1⟩ := detInv_signStepDetFixed hI ω base st hdi hbi msg
        have hfst := signStepDetFixed_fst sgn ω base st msg
        have hlg := signStepDetFixed_log sgn ω base st msg
        change Pr[= true | simulateQ (fixed (fullOverlay base ω)) (interactTrimmed (progWith sgn) ω.sk
            (k (evalWithAnswerFn (fullOverlay base ω) (sgn (ω.sk, msg)))) (rem - 1) (srem - 1)
            (st.log ++ [⟨msg, evalWithAnswerFn (fullOverlay base ω) (sgn (ω.sk, msg))⟩])) >>= kReal] ≤ _
        rw [← hlg, ← hfst]
        exact ih (signStepDetFixed sgn ω base st msg).1 (rem - 1) (srem - 1) (signStepDetFixed sgn ω base st msg).2
          hdi1 hbi1 kReal kDet hk

theorem evalDetHash_badNow_mono {β : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (base : Hash) (p' : OracleComp HashSpec β) :
    ∀ (s0 : DetState), s0.badNow = true → (evalDetHash ω base p' s0).2.badNow = true := by
  induction p' using OracleComp.inductionOn with
  | pure _ => intro _ h; exact h
  | query_bind q0 k0 ih0 =>
    intro s0 h
    rw [evalDetHash_query_bind]
    cases allowedAns ω s0 q0 with
    | some a => exact ih0 a s0 h
    | none => exact ih0 (detAns ω q0 (base q0)) _ (recordBadDet_badNow_mono ω s0 q0 (base q0) h)

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899
