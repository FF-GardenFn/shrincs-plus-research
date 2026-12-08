import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.Disclosed

/-!
# `S = 2,883 B` blind game, §2 (end): `no_forgery_when_good` (`BlindGame2899/NoForgery.lean`)

Port of `no_forgery_when_good` onto `bgs9l5-2883` (`9L5` Butterfly, `S = 2,883 B`). If the real oracle agrees with the planted circuit, every
query made by the verifier on the forgery satisfies the local binding invariants (`hCirc`, `hWots`, `hMsg`), and
the signing state is consistent (`hcons`, `hswReal`), then the forgery is in the log.

`9L5-2883` notes:
* the run invariant is `GoodVerificationRun2899` with `disclosed := Disclosed2899 sd sw`
  (`Circuit.GoodVerificationRun` is unsatisfiable with it, `CoverGT.not_goodRun_disclosed2899`);
* merged `H_wots`: `hswReal` is stated with `honestWotsSearch` and `hWots` binds the child pair
  `(lt, rt) = honestMsgPair v w`;
* the off-trace oracle `h_ver` flips the low bit of `v.raw s` and answers every other off-trace query with
  `offTraceAns` (all ones; carry1: zero decodes under the dense decoder, all ones decodes to nothing);
* carry1: `hWots` is stated with the target decoder at the canonical digit (`decodeTargetC w.l (topDigitV v w)`);
* the `H_msg` hypothesis `hMsg` is triggered by the **true** coverage `bgsDigestCoveredGT`, and returns that the
  forger's raw `R` is the honest signer's first *accepted* trial `R_i = R_0 + i` (all earlier trials rejected,
  trial `i` decodes and all four `H_wots` searches succeed). The index is then unique (`trial_index_unique`).

Derived from the security argument of the accepted contest entries it follows: the accepted 2,881-byte leader's
file of the same path, with the carry1 target-aware binding (both from the organizer's Apache 2.0 repository).
The receipts at the end also cover the lane's ported upstream theorems (`Security/Circuit`,
`BlindGame2899/Localize`, `Security/WaveD/WotsPatch2899`), printed here so that those files need no rebuild.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Carry1 (decodeTargetC decodeTargetC_allOnes)
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899 (Disclosed2899)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-- The list of oracle queries `p` makes when run against `h`. -/
def queriedOn {α : Type} (h : Hash) (p : OracleComp HashSpec α) : List Query :=
  OracleComp.construct (fun _ => []) (fun q _ next => q :: next (h q)) p

theorem evalWithAnswerFn_congr_queriedOn {α : Type} {h1 h2 : Hash} (p : OracleComp HashSpec α)
    (hag : ∀ q ∈ queriedOn h1 p, h1 q = h2 q) :
    evalWithAnswerFn h1 p = evalWithAnswerFn h2 p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    have hq : h1 q = h2 q := hag q (List.mem_cons_self ..)
    change evalWithAnswerFn h1 (k (h1 q)) = evalWithAnswerFn h2 (k (h2 q))
    rw [← hq]
    exact ih (h1 q) (fun q' hq' => hag q' (List.mem_cons_of_mem q hq'))

theorem decodeHWots_zero (l : Nat) : decodeHWots l (0#256) = none := by
  cases h : decodeHWots l (0#256) with
  | none => rfl
  | some v =>
    exfalso
    obtain ⟨hvX, h0, _, h2⟩ := (decodeHWots_some_iff l _ v).mp h
    have e0 : wotsEnc0 l v = 0 := by rw [← h0]; simp [hWotsW0]
    have e1 : wotsEnc1 l v = 0 := by rw [← h2]; simp [hWotsW1]
    have hu := unrank_wotsEnc l hvX.1
    rw [e0, e1] at hu
    have hs : wotsSum v = 0 := by
      rw [← hu]; unfold wotsSum unrankWots wotsDigitOf
      apply Finset.sum_eq_zero; intro i _
      split_ifs <;> simp
    have hV := hvX.1.2.2
    have hv : htV l ≠ 0 := by rcases l with _ | _ | _ | _ | n <;> simp [htV]
    omega

/-- The off-trace answer of `h_ver` (carry1): all ones, rejected by every dense decoder (`decodeTargetC_allOnes`).
    A named constant, so no simplification rewrites it. -/
def offTraceAns : BitVec 256 := BitVec.allOnes 256

theorem decodeTargetC_offTraceAns (l c : Nat) : decodeTargetC l c offTraceAns = none :=
  decodeTargetC_allOnes l c

private theorem toNat_mod_two_siteRed (s : Site) (x : BitVec 256) :
    (siteRed s x).toNat % 2 = x.toNat % 2 := by
  have hs : ∀ y : BitVec 256, (step1NodeOf y).toNat % 2 = y.toNat % 2 := by
    intro y; rw [step1NodeOf_toNat]; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega
  have hc : ∀ y : BitVec 256, (chainNodeOf y).toNat % 2 = y.toNat % 2 := by
    intro y; rw [chainNodeOf_toNat]; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega
  have hm : ∀ y : BitVec 256, (merkleNodeOf y).toNat % 2 = y.toNat % 2 := by
    intro y; rw [merkleNodeOf_toNat]; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega
  cases s with
  | bgsLeafChain _ _ _ _ st => simp only [siteRed]; split_ifs; exact hs x; exact hc x
  | bgsLeaf => exact hc x
  | bgsEdgeChain => exact hc x
  | bgsNode _ _ _ d _ => simp only [siteRed]; split_ifs; exact hm x; exact hc x
  | bgsMerkle => exact hm x
  | htF _ _ _ _ st => simp only [siteRed]; split_ifs; exact hs x; exact hc x
  | htLeaf => exact hm x
  | htH => exact hm x

private theorem toNat_xor_one_mod_two (x : BitVec 256) : (x ^^^ 1#256).toNat % 2 ≠ x.toNat % 2 := by
  have h0 : (x ^^^ 1#256).getLsbD 0 = !(x.getLsbD 0) := by simp
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat] at h0
  simp only [Nat.testBit_zero] at h0
  intro h; rw [h] at h0; cases (decide (x.toNat % 2 = 1)) <;> simp_all

/-- Flipping the low bit of the planted raw answer never matches the site. -/
theorem not_matchesSite_xor (v : CircuitVals) (s : Site) : ¬ matchesSite v s (v.raw s ^^^ 1#256) := by
  unfold matchesSite
  have hp : ∀ y : BitVec 256, (pkRootOf y).toNat % 2 = y.toNat % 2 := by
    intro y; simp [pkRootOf, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; try omega
  split_ifs with htop
  · subst htop
    have hraw : v.raw topRootSite = v.av topRootSite := by
      simp [CircuitVals.raw, zeroSite, topRootSite]
    rw [hraw]
    intro h
    apply toNat_xor_one_mod_two (v.av topRootSite)
    rw [← hp, ← hp (v.av topRootSite), h]
  · intro h
    apply toNat_xor_one_mod_two (v.raw s)
    rw [← toNat_mod_two_siteRed s, ← toNat_mod_two_siteRed s (v.raw s), h]

/-- The honest signer's first accepted trial is unique: if trials below `i` (resp. `j`) are all rejected and
    trial `i` (resp. `j`) decodes with every `H_wots` search succeeding, then `i = j`. -/
theorem trial_index_unique {h : Hash} {v : CircuitVals} {r0 : RVal} {msg : Message} {i j : Nat}
    {gi gj : GoodDigest}
    (hri : ∀ k < i, TrialRejected h v r0 msg k)
    (hdi : decodeHMsgV v (h (wireHMsg (rAt r0 i) msg)) = some gi)
    (hai : ∀ l : Fin D_LAYERS, (honestWotsSearch h v (wotsLeafOfPos l ⟨gi.pos.toNat, gi.pos.isLt⟩)).isSome)
    (hrj : ∀ k < j, TrialRejected h v r0 msg k)
    (hdj : decodeHMsgV v (h (wireHMsg (rAt r0 j) msg)) = some gj)
    (haj : ∀ l : Fin D_LAYERS, (honestWotsSearch h v (wotsLeafOfPos l ⟨gj.pos.toNat, gj.pos.isLt⟩)).isSome) :
    i = j := by
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · obtain ⟨l, hl⟩ := hrj i hlt gi hdi
    have := hai l; rw [hl] at this; cases this
  · exact heq
  · obtain ⟨l, hl⟩ := hri j hgt gj hdj
    have := haj l; rw [hl] at this; cases this

/-- **No forgery on good runs (2,899 B).** -/
theorem no_forgery_when_good {h_real : Hash} {sk : SecretKey} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {log : SigningLog bgs4Sizes} {msg : Message} {sig : Bytes S_BYTES}
    (hag : AgreesOnCircuit h_real (skSeedOf sk) v)
    (hcons : SignedConsistent sd sw)
    (hswReal : ∀ w ctr0 cw0, sw w = some (ctr0, cw0) → honestWotsSearch h_real v w = some (ctr0, cw0))
    (hver : evalWithAnswerFn h_real (verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) = some ())
    (Q_ver : Query → Prop)
    (hQver : ∀ q ∈ queriedOn h_real (verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)), Q_ver q)
    (hCirc : ∀ q s xs, Q_ver q → frame q = some (s, xs) →
      matchesSite v s (h_real q) →
      xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, Disclosed2899 sd sw u)
    (hWots : ∀ q w c lt rt ctr0 cw0, Q_ver q → wotsFrame q = some (w, c, lt, rt) →
      sw w = some (ctr0, cw0) → decodeTargetC w.l.val (topDigitV v w) (h_real q) = some cw0 →
      c = ctr0 % 2 ^ 24 ∧ (lt, rt) = honestMsgPair v w)
    (hMsg : ∀ q r m gd, Q_ver q → hMsgFrame q = some (r, m) →
      decodeHMsgV v (h_real q) = some gd → bgsDigestCoveredGT sd gd →
      ∃ sig', log.Contains m sig' ∧ evalWithAnswerFn h_real (signIdealPlain (sk, m)) = some sig' ∧
        ∃ (i : Nat) (gd' : GoodDigest),
          (∀ k < i, TrialRejected h_real v (rOfAns (h_real (wirePrfMsg (skPrfOf sk) m))) m k) ∧
          decodeHMsgV v (h_real (wireHMsg (rAt (rOfAns (h_real (wirePrfMsg (skPrfOf sk) m))) i) m)) = some gd' ∧
          (∀ l : Fin D_LAYERS,
            (honestWotsSearch h_real v (wotsLeafOfPos l ⟨gd'.pos.toNat, gd'.pos.isLt⟩)).isSome) ∧
          r = rAt (rOfAns (h_real (wirePrfMsg (skPrfOf sk) m))) i) :
    log.Contains msg sig := by
  classical
  let h_ver : Hash := fun q =>
    if Q_ver q then h_real q
    else match frame q with
      | some (s, _) => v.raw s ^^^ 1#256
      | none => offTraceAns
  have hcongr : evalWithAnswerFn h_real (verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) =
      evalWithAnswerFn h_ver (verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) := by
    apply evalWithAnswerFn_congr_queriedOn
    intro q hq
    simp [h_ver, hQver q hq]
  have hver' : evalWithAnswerFn h_ver (verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) = some () :=
    hcongr.symm.trans hver
  have hrun : GoodVerificationRun2899 h_ver v (Disclosed2899 sd sw) sw sd := {
    circuitBind := by
      intro q s xs hfr hmatch
      by_cases hq : Q_ver q
      · simp only [h_ver, hq, ↓reduceIte] at hmatch
        exact hCirc q s xs hq hfr hmatch
      · simp only [h_ver, hq, ↓reduceIte, hfr] at hmatch
        exact absurd hmatch (not_matchesSite_xor v s)
    wotsBind := by
      intro w ctr lt rt ctr0 cw0 hsw hdec
      set q := wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt
      by_cases hq : Q_ver q
      · simp only [h_ver, hq, ↓reduceIte] at hdec
        have hRes := hWots q w (ctr % 2 ^ 24) lt rt ctr0 cw0 hq (wotsFrame_wireHWots w ctr lt rt) hsw hdec
        have hsr := hswReal w ctr0 cw0 hsw
        unfold honestWotsSearch at hsr
        obtain ⟨_, hctr0Lt, _⟩ := evalWithAnswerFn_searchLoop_some h_real _ _ (htMaxCtr w.l.val) 0 ctr0 cw0 hsr
        have hc24 : ctr0 < 2 ^ 24 := by
          rw [Nat.zero_add] at hctr0Lt
          exact lt_of_lt_of_le hctr0Lt (le_trans (htMaxCtr_le _) (by decide))
        exact ⟨hRes.1.trans (Nat.mod_eq_of_lt hc24), hRes.2⟩
      · exfalso
        have hfrNone : frame q = none := by
          cases hf : frame q with
          | none => rfl
          | some res =>
            have h0 := queryTag_eq_zero_of_frame hf
            have h4 := queryTag_wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt
            rw [h0] at h4; simp [TAG_CIRCUIT, TAG_H_WOTS] at h4
        simp only [h_ver, hq, ↓reduceIte, hfrNone, decodeTargetC_offTraceAns] at hdec
        cases hdec
    signedWotsValid := hcons.validWots
    htDisclosed := disclosed_htDisclosed sd sw
    bgsLeafDisclosed := disclosed_bgsLeafDisclosed sd sw
    bgsEdgeDisclosed := disclosed_bgsEdgeDisclosed sd sw
  }
  obtain ⟨p, gd, ctrs, cws, hdecSig, hdecMsg, hcov, hswAll, _, hsigEq⟩ :=
    localize_forgery2899 hrun hver'
  have hqMsgMem : wireHMsg p.r msg ∈
      queriedOn h_real (verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) := by
    unfold verifyIdeal verifyCore
    simp only [decodeSigW_of_decodeSig hdecSig]
    simp [queriedOn, hQuery, wireOf]
  have hqMsg : Q_ver (wireHMsg p.r msg) := hQver _ hqMsgMem
  have hdecMsgReal : decodeHMsgV v (h_real (wireHMsg p.r msg)) = some gd := by
    simpa only [h_ver, hqMsg, ↓reduceIte] using hdecMsg
  obtain ⟨sig', hLog', hSign', i, gd', hrej, hdec', hacc, hrEq⟩ :=
    hMsg _ p.r msg gd hqMsg (hMsgFrame_wireHMsg p.r msg) hdecMsgReal hcov
  obtain ⟨i', gd'', ctrs', cws', _, hrej', hdec'', hS', hsigEq'⟩ := eval_signIdealPlain_honest hag hSign'
  have hacc' : ∀ l : Fin D_LAYERS,
      (honestWotsSearch h_real v (wotsLeafOfPos l ⟨gd''.pos.toNat, gd''.pos.isLt⟩)).isSome := by
    intro l; rw [hS' l]; rfl
  have hii : i = i' := trial_index_unique hrej hdec' hacc hrej' hdec'' hacc'
  subst hii
  have hgd' : gd' = gd'' := by rw [hdec'] at hdec''; exact Option.some.inj hdec''
  subst hgd'
  have hgdEq : gd = gd' := by
    rw [hrEq] at hdecMsgReal
    rw [hdecMsgReal] at hdec'; exact Option.some.inj hdec'
  subst hgdEq
  have hctrsEq : ctrs = ctrs' ∧ cws = cws' := by
    have hpt : ∀ l : Fin D_LAYERS, ctrs l = ctrs' l ∧ cws l = cws' l := by
      intro l
      have h1 := hswReal (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) (ctrs l) (cws l) (hswAll l)
      have h2 := hS' l
      rw [h1] at h2
      injection h2 with hp
      exact Prod.mk.inj hp
    exact ⟨funext fun l => (hpt l).1, funext fun l => (hpt l).2⟩
  rcases hctrsEq with ⟨rfl, rfl⟩
  have hsigSame : sig = sig' := by rw [hsigEq, hsigEq', hrEq]
  rwa [hsigSame]

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.no_forgery_when_good
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.decodeTargetC_offTraceAns
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.localize_core2899
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.localize_forgery2899
#print axioms ShrincsGolfCandidate.Bgs4.Security.Circuit.verifyHtLoop_backward
#print axioms ShrincsGolfCandidate.Bgs4.Security.Circuit.localize_core
#print axioms ShrincsGolfCandidate.Bgs4.Security.Circuit.localize_forgery
#print axioms ShrincsGolfCandidate.Bgs4.Security.Circuit.localize_forgery_eq_honest
#print axioms ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899.sampleVec_map_equiv
#print axioms ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899.decodeValidWots_reencodeWots
#print axioms ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899.patchWots_law
