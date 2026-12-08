-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SecExtractBgs

/-!
# `M167_2832` Backward Verifier Extraction — Part 2: Hypertree, `localize_forgery`, and `no_forgery_when_good` (`SecExtract.lean`)

Zero dependency on `Bgs4.Scheme`. Exports:
- `htChainM_backward`, `htVerifyChainsM_backward`, `htVerifyClimbM_backward`,
  `verifyHtLayerM_core_backward`, `verifyHtLayerM_lt3_backward`, `verifyHtLayerM_3_backward`
- `localize_forgery`
- `queriedOn`, `evalWithAnswerFn_congr_queriedOn`, `not_matchesSite_xor`,
  `decodeHWotsTarget_allOnes`, `trial_index_unique`, `no_forgery_when_good`.
-/

namespace ShrincsGolfCandidate.M167_2832.SecExtract

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccComplete (KnownList bgsCoveredList)
open ShrincsGolfCandidate.M167_2832.SecCircuit
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecHonest
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.Budgets (M167Sizes)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. Hypertree Backward Extraction -/

theorem htChainM_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw)
    (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val))
    (ci : Fin (htL l.val)) :
    ∀ steps start (hst : start + steps ≤ htW l.val - 1) (nd : Node),
      evalWithAnswerFn h (htChainM l.val tr.val lf.val ci.val start steps nd) =
        labelNode v (htChainLabel l tr lf ci (start + steps) hst) →
      Disclosed sd sw (htChainLabel l tr lf ci (start + steps) hst) →
      nd = labelNode v (htChainLabel l tr lf ci start (by omega)) ∧
      Disclosed sd sw (htChainLabel l tr lf ci start (by omega)) := by
  intro steps
  induction steps with
  | zero =>
    intro start hst nd heq hdisc
    simp only [htChainM, evalWithAnswerFn_pure, Nat.add_zero] at heq hdisc ⊢
    exact ⟨heq, hdisc⟩
  | succ steps ih =>
    intro start hst nd heq hdisc
    simp only [htChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    have hstepEq : evalWithAnswerFn h (htChainM l.val tr.val lf.val ci.val (start + 1) steps
        (chainRed start (h (wireF l.val tr.val lf.val ci.val start nd)))) =
        labelNode v (htChainLabel l tr lf ci (start + 1 + steps) (by omega)) := by
      rw [heq]; simp only [hadd]
    have hstepDisc : Disclosed sd sw (htChainLabel l tr lf ci (start + 1 + steps) (by omega)) := by
      simpa only [hadd] using hdisc
    obtain ⟨hmid, _⟩ := ih (start + 1) (by omega) _ hstepEq hstepDisc
    let site : Site := .htF l tr lf ci ⟨start, by omega⟩
    have hfr : frame (wireF l.val tr.val lf.val ci.val start nd) = some (site, [nd]) :=
      frame_siteQuery site [nd] rfl
    have hne : site ≠ topRootSite := by intro hc; dsimp only [site, topRootSite] at hc; cases hc
    have hmatch : matchesSite v site (h (wireF l.val tr.val lf.val ci.val start nd)) := by
      apply matchesSite_of_red hne
      dsimp only [site, siteRed, labelNode_inr]
      unfold chainRed htChainLabel at hmid
      simp only [labelNode_inr, siteRed] at hmid
      split_ifs at hmid ⊢ <;> exact hmid
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ site [nd] trivial hfr hmatch
    simp only [site, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ (by simp [site, parents])⟩

theorem htVerifyChainsM_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw)
    (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val))
    (wdigs : WotsDigits) (hval : wotsValid l.val wdigs) (p : ParsedSig) (chainOff : Nat) :
    let s1i := step1Idx l.val wdigs
    ∀ rem c off acc,
      c + rem = htL l.val →
      off = chainOff + (if c ≤ s1i then c else c - 1) →
      evalWithAnswerFn h (htVerifyChainsM l.val tr.val lf.val s1i chainOff wdigs p rem c off acc) =
        (List.finRange (htL l.val)).map (fun ci => labelNode v (htChainLabel l tr lf ci (htW l.val - 1) le_rfl)) →
      (∀ ci : Fin (htL l.val), Disclosed sd sw (htChainLabel l tr lf ci (htW l.val - 1) le_rfl)) →
      ∀ ci : Fin (htL l.val), c ≤ ci.val →
        let mid := if ci.val = s1i then p.step1 ⟨1 + l.val, by have := l.isLt; unfold D_LAYERS N_STEP1 at *; omega⟩
          else if h : chainOff + (if ci.val < s1i then ci.val else ci.val - 1) < N_CHAINS then
            p.chains ⟨chainOff + (if ci.val < s1i then ci.val else ci.val - 1), h⟩ else 0
        mid = labelNode v (htChainLabel l tr lf ci ((htW l.val - 1) - wotsNat wdigs ci.val) (Nat.sub_le _ _)) ∧
        Disclosed sd sw (htChainLabel l tr lf ci ((htW l.val - 1) - wotsNat wdigs ci.val) (Nat.sub_le _ _)) := by
  dsimp only
  let s1i := step1Idx l.val wdigs
  intro rem
  induction rem with
  | zero => intro c _ _ hcr _ _ _ ci hci; omega
  | succ rem ih =>
    intro c off acc hcr hoff heq hdisc
    have hcLt : c < htL l.val := by omega
    have hly5 : 1 + l.val < N_STEP1 := by have := l.isLt; unfold D_LAYERS N_STEP1 at *; omega
    simp only [htVerifyChainsM, evalWithAnswerFn_bind] at heq
    let midC := if c = s1i then p.step1 ⟨1 + l.val, hly5⟩
      else if h : off < N_CHAINS then p.chains ⟨off, h⟩ else 0
    let off' := if c = s1i then off else off + 1
    have hpairEq : (if c = s1i then (if hly : 1 + l.val < N_STEP1 then p.step1 ⟨1 + l.val, hly⟩ else 0, off)
        else (if h : off < N_CHAINS then p.chains ⟨off, h⟩ else 0, off + 1)) = (midC, off') := by
      dsimp only [midC, off']; split_ifs <;> simp
    rw [hpairEq] at heq
    have hoff' : off' = chainOff + (if c + 1 ≤ s1i then c + 1 else c + 1 - 1) := by
      dsimp only [off']; rw [hoff]; split_ifs <;> omega
    have hrest := ih (c + 1) off' _ (by omega) hoff' heq hdisc
    have hlenAll : ∀ r' c' o' a',
        (evalWithAnswerFn h (htVerifyChainsM l.val tr.val lf.val s1i chainOff wdigs p r' c' o' a')).length =
          a'.length + r' := by
      intro r'; induction r' with
      | zero => intro _ _ a'; simp [htVerifyChainsM]
      | succ r' ihr =>
        intro c' o' a'; simp only [htVerifyChainsM, evalWithAnswerFn_bind, ihr]; simp; omega
    have hpref : ∀ r' c' o' a',
        (evalWithAnswerFn h (htVerifyChainsM l.val tr.val lf.val s1i chainOff wdigs p r' c' o' a')).take a'.length =
          a'.reverse := by
      intro r'; induction r' with
      | zero => intro _ _ a'; simp [htVerifyChainsM]
      | succ r' ihr =>
        intro c' o' a'
        simp only [htVerifyChainsM, evalWithAnswerFn_bind]
        let pr := if c' = s1i then
            (if hly : 1 + l.val < N_STEP1 then p.step1 ⟨1 + l.val, hly⟩ else 0, o')
          else
            (if h : o' < N_CHAINS then p.chains ⟨o', h⟩ else 0, o' + 1)
        let nxt := evalWithAnswerFn h (htChainM l.val tr.val lf.val c'
          ((htW l.val - 1) - wotsNat wdigs c') (wotsNat wdigs c') pr.1)
        have h1 := ihr (c' + 1) pr.2 (nxt :: a')
        have h2 := congrArg (List.take a'.length) h1
        rw [List.take_take, List.length_cons, Nat.min_eq_left (Nat.le_succ _)] at h2
        conv_rhs at h2 =>
          rw [List.reverse_cons, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        exact h2
    have haccLen : acc.length = c := by
      have hl := congrArg List.length heq
      rw [hlenAll] at hl; simp at hl; omega
    have hendEq : evalWithAnswerFn h (htChainM l.val tr.val lf.val c
        ((htW l.val - 1) - wotsNat wdigs c) (wotsNat wdigs c) midC) =
        labelNode v (htChainLabel l tr lf ⟨c, hcLt⟩ (htW l.val - 1) le_rfl) := by
      let nxt := evalWithAnswerFn h (htChainM l.val tr.val lf.val c
        ((htW l.val - 1) - wotsNat wdigs c) (wotsNat wdigs c) midC)
      have htk := hpref rem (c + 1) off' (nxt :: acc)
      change (evalWithAnswerFn h (htVerifyChainsM l.val tr.val lf.val s1i chainOff wdigs p rem (c + 1) off' (nxt :: acc))).take (nxt :: acc).length = (nxt :: acc).reverse at htk
      rw [heq] at htk
      have hgc := congrArg (fun xs => xs.getD c 0) htk
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at hgc
      rw [List.reverse_cons, List.getElem?_append_right (by simp [haccLen]),
          List.length_reverse, haccLen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hgc
      rw [List.getElem?_take_of_lt (by simp [haccLen]),
          List.getElem?_eq_getElem (by simp [hcLt]), Option.getD_some,
          List.getElem_map, List.getElem_finRange] at hgc
      exact hgc.symm
    have hdvLt : wotsNat wdigs c ≤ htW l.val - 1 := by
      have h22 : c < 22 := lt_of_lt_of_le hcLt (WotsCode.htL_le_22 l.val)
      have hw := hval.1 ⟨c, h22⟩
      simp only [wotsNat, h22, ↓reduceDIte]; omega
    have hsubAdd : (htW l.val - 1) - wotsNat wdigs c + wotsNat wdigs c = htW l.val - 1 :=
      Nat.sub_add_cancel hdvLt
    have hcBack := htChainM_backward hrun l tr lf ⟨c, hcLt⟩ (wotsNat wdigs c)
      ((htW l.val - 1) - wotsNat wdigs c) (by omega) midC
      (by simpa only [hsubAdd] using hendEq) (by simpa only [hsubAdd] using hdisc ⟨c, hcLt⟩)
    intro ci hci
    by_cases hEq : ci.val = c
    · have hciFin : ci = ⟨c, hcLt⟩ := Fin.ext hEq
      subst hciFin
      have hmidEq : (if c = s1i then p.step1 ⟨1 + l.val, hly5⟩
          else if h : chainOff + (if c < s1i then c else c - 1) < N_CHAINS then
            p.chains ⟨chainOff + (if c < s1i then c else c - 1), h⟩ else 0) = midC := by
        dsimp only [midC]; rw [hoff]
        by_cases hcs : c = s1i
        · rw [if_pos hcs, if_pos hcs]
        · rw [if_neg hcs, if_neg hcs]
          have hltIff : (c < s1i) ↔ (c ≤ step1Idx l.val wdigs) := by dsimp only [s1i]; omega
          simp only [hltIff]
      rw [hmidEq]; exact hcBack
    · exact hrest ci (by omega)

/-- A backward step concerns the site on the live path. Its sibling may
be the adjustable interval even though the path itself cannot enter it. -/
def ClimbBinding (h : Hash) (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (value : Label → Node) (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val))
    (lf : Fin (2 ^ htHeight l.val)) : Prop :=
  ∀ (k : Nat) (hk : k + 1 < htHeight l.val) (hi : lf.val / 2 ^ (k+1) < 2 ^ (htHeight l.val - 1 - k))
    (left right : Node),
    let s := Site.htH l tr ⟨k, by omega⟩ ⟨lf.val / 2 ^ (k+1), hi⟩
    merkleNodeOf (h (wireH l.val tr.val (lf.val / 2 ^ (k+1)) k left right)) = value (.inr s) →
    [left, right] = (parents s).map value ∧ ∀ u ∈ parents s, Disclosed sd sw u

/-- One designated input per site on a winning tree. The full physical
dictionary, which includes misses, is used to answer queries, not to define a match. -/
def OpeningBinding (h : Hash) (v : CircuitVals) (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (a : TopTrial) : Prop :=
  ∀ q s xs, frame q = some (s, xs) → matchesOpeningSite v a s (h q) →
    xs = (parents s).map (openingLabel v (some (a.spine (.ofVals v)))) ∧
      ∀ u ∈ parents s, Disclosed sd sw u

private theorem ordinary_parent_values (v : CircuitVals) (sp : L3Spine)
    (s : Site) (hs : OrdinaryBindSite s) :
    (parents s).map (openingLabel v (some sp)) = (parents s).map (labelNode v) := by
  have chain (l tr lf c n hn) : openingLabel v (some sp) (htChainLabel l tr lf c n hn) =
      labelNode v (htChainLabel l tr lf c n hn) := by cases n <;> rfl
  cases s with
  | bgsLeaf11 pos ow lf st => rcases st with ⟨n, hn⟩; cases n <;> rfl
  | bgsLeafGL => rfl
  | bgsEdge pos l ow d i st =>
    rcases st with ⟨n,hn⟩
    cases n with
    | succ => rfl
    | zero => simp only [parents, List.map_cons, List.map_nil, bgsEdgeLabel]; split_ifs <;> rfl
  | bgsNode => rfl
  | bgsMerkle pos h i => rcases h with ⟨n,hn⟩; cases n <;> rfl
  | htF l tr lf c st => rcases st with ⟨n,hn⟩; cases n <;> rfl
  | htLeaf l tr lf =>
    simp only [parents]
    split_ifs with live
    · simp only [List.map_map]; exact List.map_congr_left fun c _ => chain l tr lf c _ _
    · rfl
  | htH l tr k i =>
    change l.val ≠ 3 at hs
    rcases k with ⟨n, hn⟩
    cases n with
    | zero => rfl
    | succ n =>
      simp only [parents, List.map_cons, List.map_nil, htTreeLabel, openingLabel, hs, false_and, if_false]

private theorem ordinary_match (v : CircuitVals) (a : TopTrial) (s : Site) (hs : OrdinaryBindSite s)
    (raw : BitVec 256) : matchesOpeningSite v a s raw ↔ matchesSite v s raw := by
  have np : s ≠ l3ParentSite := by rintro rfl; exact hs rfl
  have ny : s ≠ l3Top1Site := by rintro rfl; exact hs rfl
  simp only [matchesOpeningSite, matchesSite, TopTrial.authRaw, np, ny, if_false]

private theorem authTopRestore_fields {q0 carry : Nat} {x y : Node}
    (clear : q0 % 256 = 0) (hc : carry < HMSG_T_MSG) (ok : authTopRestore q0 carry x = some y) :
    q0 = clearTopQuotient (authTopStrip y).1 ∧ carry = (authTopStrip y).2 := by
  obtain ⟨hq, hr⟩ := authTopReconstruct_strip_eq hc ok
  refine ⟨?_, hr.symm⟩
  unfold clearTopQuotient
  rw [hq]
  have small := Nat.mod_lt (99 * (x.toNat + 255 * carry)) (by decide : 0 < 256)
  omega

private theorem encodeCompact_clear (p : ParsedSig) : encodeCompactSig p.clearTopByte = encodeCompactSig p :=
  (congrArg compactWide (expandCompact_encodeCompactSig p)).symm.trans (compactWide_expandCompact _)

private theorem lowerClimbBinding {h : Hash} {v : CircuitVals} {sd sw}
    (hrun : GoodVerificationRun h v sd sw) (l : Fin D_LAYERS) (hl : l.val < 3)
    (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val)) :
    ClimbBinding h sd sw (labelNode v) l tr lf := by
  intro k hk hi left right sl he
  let s := Site.htH l tr ⟨k, by omega⟩ ⟨lf.val / 2 ^ (k+1), hi⟩
  have nr : s ≠ topRootSite := by
    intro eq
    have e := congrArg (fun z => match z with | Site.htH ly _ _ _ => ly.val | _ => 0) eq
    change l.val = 3 at e
    omega
  exact hrun.circuitBind _ s _ (show l.val ≠ 3 by omega)
    (frame_siteQuery s [left, right] rfl) (matchesSite_of_red nr he)

private theorem topSite_eq_iff (k k' : Fin (htHeight 3))
    (j : Fin (2 ^ (htHeight 3 - 1 - k.val))) (j' : Fin (2 ^ (htHeight 3 - 1 - k'.val))) :
    Site.htH ⟨3, by decide⟩ ⟨0, by decide⟩ k j = .htH ⟨3, by decide⟩ ⟨0, by decide⟩ k' j' ↔
      k.val = k'.val ∧ j.val = j'.val := by
  constructor
  · intro e
    exact Prod.mk.inj (congrArg (fun z => match z with
      | Site.htH _ _ h i => (h.val, i.val) | _ => (0, 0)) e)
  · rcases k with ⟨k,hk⟩; rcases k' with ⟨k',hk'⟩
    rcases j with ⟨j,hj⟩; rcases j' with ⟨j',hj'⟩
    rintro ⟨rfl, rfl⟩; rfl

private theorem lookup_other (sp : L3Spine) (level idx : Nat) (ordinary : Node)
    (hd : ¬ (level = 6 ∧ idx = 7)) (hp : ¬ (level = 7 ∧ idx = 3))
    (hy : ¬ (level = 8 ∧ idx = 1)) : sp.lookup level idx ordinary = ordinary := by
  unfold L3Spine.lookup
  split <;> first | rfl | exfalso; omega

/-- The three modified labels can appear as parents only at the next two
searched joins and the root. The physical input at the interval itself is ordinary. -/
theorem parent_values_off_search (v : CircuitVals) (w : L3Spine) (s : Site)
    (p : s ≠ l3ParentSite) (y : s ≠ l3Top1Site) (r : s ≠ topRootSite) :
    (parents s).map (openingLabel v (some w)) = (parents s).map (labelNode v) := by
  cases s with
  | htH l tr k j =>
    by_cases top : l.val = 3
    · have el : l = (⟨3, by decide⟩ : Fin D_LAYERS) := Fin.ext top
      subst l
      have zt : tr = ⟨0, by decide⟩ := by
        apply Fin.ext
        have lim := tr.isLt
        change tr.val < 1 at lim
        change tr.val = 0
        omega
      subst tr
      have n6 : ¬ (k.val = 6 ∧ j.val = 3) := fun e => p ((topSite_eq_iff ..).mpr e)
      have n7 : ¬ (k.val = 7 ∧ j.val = 1) := fun e => y ((topSite_eq_iff ..).mpr e)
      have n8 : ¬ (k.val = 8 ∧ j.val = 0) := fun e => r ((topSite_eq_iff ..).mpr e)
      rcases k with ⟨n,hn⟩
      cases n with
      | zero => rfl
      | succ n =>
        dsimp only at n6 n7 n8
        simp only [parents, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        constructor
        · exact lookup_other w (n+1) (2*j.val) _ (by omega) (by omega) (by omega)
        · exact lookup_other w (n+1) (2*j.val+1) _ (by omega) (by omega) (by omega)
    · exact ordinary_parent_values v w _ top
  | _ => exact ordinary_parent_values v w _ trivial

private theorem topClimbBinding {h : Hash} {v : CircuitVals} {sd sw} {a : TopTrial}
    (bindTop : OpeningBinding h v sd sw a) (lf : Fin (2 ^ htHeight 3)) (live : lf.val < 416) :
    ClimbBinding h sd sw (openingLabel v (some (a.spine (.ofVals v))))
      ⟨3, by decide⟩ ⟨0, by decide⟩ lf := by
  intro k hk hi left right sl he
  let idx := lf.val / 2 ^ (k+1)
  let s := Site.htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨k, by omega⟩ ⟨idx, hi⟩
  have ep : s = l3ParentSite ↔ k = 6 ∧ idx = 3 := topSite_eq_iff .. 
  have ey : s = l3Top1Site ↔ k = 7 ∧ idx = 1 := topSite_eq_iff ..
  have nr : s ≠ topRootSite := by
    intro eq
    have coord : k = 8 ∧ idx = 0 := (topSite_eq_iff ..).mp eq
    change k + 1 < 9 at hk
    omega
  have label : openingLabel v (some (a.spine (.ofVals v))) (.inr s) =
      siteRed s (a.authRaw v s) := by
    by_cases p : s = l3ParentSite
    · rw [p]; rfl
    by_cases y : s = l3Top1Site
    · rw [y]; rfl
    have hd : ¬ (k+1 = 6 ∧ idx = 7) := by
      rintro ⟨ht, hj⟩
      change lf.val / 2 ^ (k+1) = 7 at hj
      rw [ht] at hj
      omega
    unfold TopTrial.authRaw
    rw [if_neg p, if_neg y]
    exact lookup_other _ (k+1) idx _ hd (by have := mt ep.mpr p; omega) (by have := mt ey.mpr y; omega)
  apply bindTop _ s _ (frame_siteQuery s [left, right] rfl)
  unfold matchesOpeningSite
  rw [if_neg nr]
  exact he.trans label

theorem htVerifyClimbM_backward {h : Hash} (value : Label → Node)
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (authList : List Node)
    (lf : Fin (2 ^ htHeight l.val)) (bindRow : ClimbBinding h sd sw value l tr lf) :
    ∀ rem k (hkr : k + rem < htHeight l.val) (cur : Node) (lastRaw : BitVec 256),
      (evalWithAnswerFn h (htVerifyClimbM l.val tr.val authList rem k (lf.val / 2 ^ k) cur lastRaw)).1 =
        value (.inr (htTreeLabel l tr (k + rem) (lf.val / 2 ^ (k + rem)) (Nat.le_of_lt hkr) (by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hkr)]; exact lf.isLt))) →
      Disclosed sd sw (.inr (htTreeLabel l tr (k + rem) (lf.val / 2 ^ (k + rem)) (Nat.le_of_lt hkr) (by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hkr)]; exact lf.isLt))) →
      cur = value (.inr (htTreeLabel l tr k (lf.val / 2 ^ k) (by omega) (by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact lf.isLt))) ∧
      Disclosed sd sw (.inr (htTreeLabel l tr k (lf.val / 2 ^ k) (by omega) (by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact lf.isLt))) ∧
      ∀ j (hj : j < rem),
        authList.getD (k + j) 0 = value (.inr (htTreeLabel l tr (k + j)
          (siblingIdx (lf.val / 2 ^ (k + j))) (by omega) (by
            have hlt : lf.val / 2 ^ (k + j) < 2 ^ (htHeight l.val - (k + j)) := by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact lf.isLt
            exact siblingIdx_lt_pow (by omega) hlt))) := by
  intro rem
  induction rem with
  | zero =>
    intro k hkr cur lastRaw heq hdisc
    simp only [htVerifyClimbM, evalWithAnswerFn_pure, Nat.add_zero] at heq hdisc ⊢
    exact ⟨heq, hdisc, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ rem ih =>
    intro k hkr cur lastRaw heq hdisc
    have hkLt : k < htHeight l.val := by omega
    have hdiv : (lf.val / 2 ^ k) / 2 = lf.val / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    simp only [htVerifyClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    rw [hdiv] at heq
    have hadd : k + 1 + rem = k + (rem + 1) := by omega
    have htlCongr : ∀ {a b : Nat} (ha : a ≤ htHeight l.val) (hb : b ≤ htHeight l.val)
        {ia ib : Nat} (hia : ia < 2 ^ (htHeight l.val - a)) (hib : ib < 2 ^ (htHeight l.val - b)),
        a = b → ia = ib → htTreeLabel l tr a ia ha hia = htTreeLabel l tr b ib hb hib := by
      rintro a _ _ _ ia _ _ _ rfl rfl; rfl
    have heq' : (evalWithAnswerFn h (htVerifyClimbM l.val tr.val authList rem (k + 1) (lf.val / 2 ^ (k + 1))
        (merkleNodeOf (h (wireH l.val tr.val (lf.val / 2 ^ (k + 1)) k
          (if (lf.val / 2 ^ k) % 2 = 0 then cur else authList.getD k 0)
          (if (lf.val / 2 ^ k) % 2 = 0 then authList.getD k 0 else cur))))
        (h (wireH l.val tr.val (lf.val / 2 ^ (k + 1)) k
          (if (lf.val / 2 ^ k) % 2 = 0 then cur else authList.getD k 0)
          (if (lf.val / 2 ^ k) % 2 = 0 then authList.getD k 0 else cur))))).1 =
        value (.inr (htTreeLabel l tr (k + 1 + rem) (lf.val / 2 ^ (k + 1 + rem)) (by omega) (by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact lf.isLt))) := by
      rw [heq]; exact congrArg (fun s => value (.inr s)) (htlCongr _ _ _ _ hadd.symm (by rw [hadd]))
    have hdisc' : Disclosed sd sw (.inr (htTreeLabel l tr (k + 1 + rem) (lf.val / 2 ^ (k + 1 + rem)) (by omega) (by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact lf.isLt))) := by
      rwa [htlCongr _ _ _ _ hadd (by rw [hadd])]
    obtain ⟨hnxtEq, hnxtDisc, hrest⟩ := ih (k + 1) (by omega) _ _ heq' hdisc'
    let sib := authList.getD k 0
    let left := if (lf.val / 2 ^ k) % 2 = 0 then cur else sib
    let right := if (lf.val / 2 ^ k) % 2 = 0 then sib else cur
    have hidxLt : lf.val / 2 ^ (k + 1) < 2 ^ (htHeight l.val - 1 - k) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show htHeight l.val - 1 - k + (k + 1) = htHeight l.val by omega]
      exact lf.isLt
    have hidxLt' : lf.val / 2 ^ (k + 1) < 2 ^ (htHeight l.val - (k + 1)) := by
      simpa only [show htHeight l.val - (k + 1) = htHeight l.val - 1 - k by omega] using hidxLt
    let site : Site := .htH l tr ⟨k, hkLt⟩ ⟨lf.val / 2 ^ (k + 1), hidxLt⟩
    have hsiteEq : htTreeLabel l tr (k + 1) (lf.val / 2 ^ (k + 1)) (by omega) hidxLt' = site := rfl
    rw [hsiteEq] at hnxtEq
    obtain ⟨hxs, hpd⟩ := bindRow k (by omega) hidxLt left right hnxtEq
    have h21 : 2 * (lf.val / 2 ^ (k + 1)) + 1 < 2 ^ (htHeight l.val - k) := by
      have haux : ∀ a b : Nat, a < b → 2 * a + 1 < 2 * b := by omega
      rw [show htHeight l.val - k = (htHeight l.val - 1 - k) + 1 by omega, pow_succ' 2 (htHeight l.val - 1 - k)]
      exact haux _ _ hidxLt
    have hp0 := hpd (.inr (htTreeLabel l tr k (2 * (lf.val / 2 ^ (k + 1))) (by omega) (Nat.lt_of_succ_lt h21)))
      (by simp [site, parents])
    have hp1 := hpd (.inr (htTreeLabel l tr k (2 * (lf.val / 2 ^ (k + 1)) + 1) (by omega) h21))
      (by simp [site, parents])
    simp only [site, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    have h2m : 2 * (lf.val / 2 ^ (k + 1)) = 2 * ((lf.val / 2 ^ k) / 2) := by rw [← hdiv]
    have hlfKLt : lf.val / 2 ^ k < 2 ^ (htHeight l.val - k) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact lf.isLt
    have hsibKLt : siblingIdx (lf.val / 2 ^ k) < 2 ^ (htHeight l.val - k) := siblingIdx_lt_pow (by omega) hlfKLt
    have hpair : (cur = value (.inr (htTreeLabel l tr k (lf.val / 2 ^ k) (by omega) hlfKLt)) ∧
        Disclosed sd sw (.inr (htTreeLabel l tr k (lf.val / 2 ^ k) (by omega) hlfKLt))) ∧
      sib = value (.inr (htTreeLabel l tr k (siblingIdx (lf.val / 2 ^ k)) (by omega) hsibKLt)) := by
      by_cases hev : (lf.val / 2 ^ k) % 2 = 0
      · have h0 : 2 * (lf.val / 2 ^ (k + 1)) = lf.val / 2 ^ k := by omega
        have h1 : 2 * (lf.val / 2 ^ (k + 1)) + 1 = siblingIdx (lf.val / 2 ^ k) := by rw [siblingIdx_eq_ite, if_pos hev]; omega
        have hL : left = cur := by simp [left, hev]
        have hR : right = sib := by simp [right, hev]
        rw [hL, hR] at hxs
        rw [htlCongr _ (Nat.le_of_lt hkLt) _ hlfKLt rfl h0, htlCongr _ (Nat.le_of_lt hkLt) _ hsibKLt rfl h1] at hxs
        rw [htlCongr _ (Nat.le_of_lt hkLt) _ hlfKLt rfl h0] at hp0
        exact ⟨⟨hxs.1, hp0⟩, hxs.2⟩
      · have h0 : 2 * (lf.val / 2 ^ (k + 1)) = siblingIdx (lf.val / 2 ^ k) := by rw [siblingIdx_eq_ite, if_neg hev]; omega
        have h1 : 2 * (lf.val / 2 ^ (k + 1)) + 1 = lf.val / 2 ^ k := by omega
        have hL : left = sib := by simp [left, hev]
        have hR : right = cur := by simp [right, hev]
        rw [hL, hR] at hxs
        rw [htlCongr _ (Nat.le_of_lt hkLt) _ hsibKLt rfl h0, htlCongr _ (Nat.le_of_lt hkLt) _ hlfKLt rfl h1] at hxs
        rw [htlCongr _ (Nat.le_of_lt hkLt) _ hlfKLt rfl h1] at hp1
        exact ⟨⟨hxs.2, hp1⟩, hxs.1⟩
    refine ⟨hpair.1.1, hpair.1.2, ?_⟩
    intro j hj
    cases j with
    | zero => simpa only [Nat.add_zero] using hpair.2
    | succ j' =>
      simpa only [show k + (j' + 1) = k + 1 + j' by omega] using hrest j' (by omega)

/-- Extract the actual computed half and the restored opposite half from the
ordered final query. No ninth climb or pre-restored authentication field is assumed. -/
private theorem htVerifyClimbM_l3_top {h : Hash} {v : CircuitVals} {sd sw} {a : TopTrial}
    (bindTop : OpeningBinding h v sd sw a) (authList : List Node)
    (lf3 : Fin (2 ^ htHeight 3)) (live : lf3.val < 416) (leafM y : Node)
    (hpk : let x := (evalWithAnswerFn h (htVerifyClimbM 3 0 authList 8 0 lf3.val leafM 0)).1
           let pair := if lf3.val / 256 = 0 then (x,y) else (y,x)
           pkRootOf (h (wireH 3 0 0 8 pair.1 pair.2)) = pkRootOf (v.av topRootSite)) :
    let value := openingLabel v (some (a.spine (.ofVals v)))
    leafM = labelNode v (.inr (.htLeaf ⟨3, by decide⟩ ⟨0, by decide⟩ lf3)) ∧
    Disclosed sd sw (.inr (.htLeaf ⟨3, by decide⟩ ⟨0, by decide⟩ lf3)) ∧
    authList.getD 0 0 = labelNode v (.inr (.htLeaf ⟨3, by decide⟩ ⟨0, by decide⟩
      ⟨siblingIdx lf3.val, siblingIdx_lt_pow (by decide) lf3.isLt⟩)) ∧
    (∀ j : Fin 7, authList.getD (j.val + 1) 0 = value (.inr (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩
      (j.val + 1) (siblingIdx (lf3.val / 2 ^ (j.val + 1))) (by have := j.isLt; simp [htHeight]; omega)
      (htMidSib_lt (l := 3) (by decide) lf3.isLt (by exact j.isLt))))) ∧
    y = topSibling v (some (a.spine (.ofVals v))) lf3.val := by
  let value := openingLabel v (some (a.spine (.ofVals v)))
  let cur8 := (evalWithAnswerFn h (htVerifyClimbM 3 0 authList 8 0 lf3.val leafM 0)).1
  let pair : Node × Node := if lf3.val / 256 = 0 then (cur8, y) else (y, cur8)
  have hbit : lf3.val / 256 = 0 ∨ lf3.val / 256 = 1 := by omega
  have hp : pkRootOf (h (wireH 3 0 0 8 pair.1 pair.2)) = pkRootOf (v.av topRootSite) := hpk
  have hfr := frame_siteQuery topRootSite [pair.1, pair.2] rfl
  have matchRoot : matchesOpeningSite v a topRootSite (h (wireH 3 0 0 8 pair.1 pair.2)) := by
    unfold matchesOpeningSite; rw [if_pos rfl]; exact hp
  have bound := (bindTop _ _ _ hfr matchRoot).1
  change [pair.1, pair.2] = [value (.inr l3Top0Site), value (.inr l3Top1Site)] at bound
  have hxs : pair.1 = value (.inr l3Top0Site) ∧ pair.2 = value (.inr l3Top1Site) := by
    simpa only [List.cons.injEq, and_true] using bound
  have hcur8 : cur8 = value (.inr (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ 8 (lf3.val / 2 ^ 8) (by decide)
      (by have := lf3.isLt; simp [htHeight] at this ⊢; omega))) ∧
      Disclosed sd sw (.inr (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ 8 (lf3.val / 2 ^ 8) (by decide)
      (by have := lf3.isLt; simp [htHeight] at this ⊢; omega))) ∧
      y = if lf3.val / 256 = 0 then value (.inr l3Top1Site) else value (.inr l3Top0Site) := by
    rcases hbit with hb0 | hb1
    · have hL : pair.1 = cur8 := by
        show (if lf3.val / 256 = 0 then (cur8, y) else (y, cur8)).1 = cur8
        rw [if_pos hb0]
      have hR : pair.2 = y := by
        show (if lf3.val / 256 = 0 then (cur8, y) else (y, cur8)).2 = y
        rw [if_pos hb0]
      rw [hL, hR] at hxs
      have h8Eq : htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ 8 (lf3.val / 2 ^ 8) (by decide)
          (by have := lf3.isLt; simp [htHeight] at this ⊢; omega) = l3Top0Site := by
        unfold htTreeLabel l3Top0Site; dsimp only
        congr 1; exact Fin.ext (by change lf3.val / 256 = 0; exact hb0)
      rw [h8Eq, if_pos hb0]
      exact ⟨hxs.1, disclosed_l3Top0Site sd sw, hxs.2⟩
    · have hn0 : ¬ lf3.val / 256 = 0 := by omega
      have hL : pair.1 = y := by
        show (if lf3.val / 256 = 0 then (cur8, y) else (y, cur8)).1 = y
        rw [if_neg hn0]
      have hR : pair.2 = cur8 := by
        show (if lf3.val / 256 = 0 then (cur8, y) else (y, cur8)).2 = cur8
        rw [if_neg hn0]
      rw [hL, hR] at hxs
      have h8Eq : htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ 8 (lf3.val / 2 ^ 8) (by decide)
          (by have := lf3.isLt; simp [htHeight] at this ⊢; omega) = l3Top1Site := by
        unfold htTreeLabel l3Top1Site; dsimp only
        congr 1; exact Fin.ext (by change lf3.val / 256 = 1; exact hb1)
      rw [h8Eq, if_neg hn0]
      exact ⟨hxs.2, disclosed_l3Top1Site sd sw, hxs.1⟩
  have hcl := htVerifyClimbM_backward value ⟨3, by decide⟩ ⟨0, by decide⟩ authList lf3
    (topClimbBinding bindTop lf3 live) 8 0 (by decide) leafM 0
    (by simpa only [pow_zero, Nat.div_one, Nat.zero_add] using hcur8.1)
    (by simpa only [Nat.zero_add] using hcur8.2.1)
  have hlf0 : htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ 0 (lf3.val / 2 ^ 0) (by decide)
      (by rw [pow_zero, Nat.div_one]; exact lf3.isLt) = .htLeaf ⟨3, by decide⟩ ⟨0, by decide⟩ lf3 := by
    unfold htTreeLabel; dsimp only; congr 1; exact Fin.ext (by simp)
  rw [hlf0] at hcl
  refine ⟨hcl.1, hcl.2.1, ?_, ?_, hcur8.2.2⟩
  · have h0 := hcl.2.2 0 (by decide)
    rw [h0]
    have e : siblingIdx (lf3.val / 2 ^ 0) = siblingIdx lf3.val := by rw [pow_zero, Nat.div_one]
    exact congrArg (fun i : Fin (2 ^ htHeight 3) =>
      labelNode v (.inr (.htLeaf ⟨3, by decide⟩ ⟨0, by decide⟩ i))) (Fin.ext e)
  · intro j
    simpa only [Nat.zero_add] using hcl.2.2 (j.val + 1) (by have := j.isLt; omega)

private theorem splitStep1Chain_of_extract {ly : Nat} {wdigs : WotsDigits}
    (p : ParsedSig) (hly5 : 1 + ly < N_STEP1) (hoff : htChainOff ly + (htL ly - 1) ≤ N_CHAINS)
    (chs : List Node) (hlen : chs.length = htL ly)
    (heq : ∀ ci : Fin (htL ly),
      (if ci.val = step1Idx ly wdigs then p.step1 ⟨1 + ly, hly5⟩
       else if h : htChainOff ly + (if ci.val < step1Idx ly wdigs then ci.val else ci.val - 1) < N_CHAINS then
         p.chains ⟨htChainOff ly + (if ci.val < step1Idx ly wdigs then ci.val else ci.val - 1), h⟩ else 0) =
      chs.getD ci.val 0) :
    p.step1 ⟨1 + ly, hly5⟩ = (splitStep1Chain ly wdigs chs).1 ∧
    sliceChains p (htChainOff ly) (htL ly - 1) = (splitStep1Chain ly wdigs chs).2 := by
  let s1i := step1Idx ly wdigs
  have hs1Lt : s1i < htL ly := step1Idx_lt ly wdigs
  have h1 : p.step1 ⟨1 + ly, hly5⟩ = (splitStep1Chain ly wdigs chs).1 := by
    have := heq ⟨s1i, hs1Lt⟩
    simpa [splitStep1Chain, s1i] using this
  have hrestLen : (splitStep1Chain ly wdigs chs).2.length = htL ly - 1 := by
    unfold splitStep1Chain; dsimp only
    have hfm : ∀ (xs : List Node) (base idx : Nat), base ≤ idx → idx < base + xs.length →
        ((xs.zipIdx base).filterMap (fun (nd, c) => if c = idx then none else some nd)).length = xs.length - 1 := by
      intro xs; induction xs with
      | nil => intro _ _ _ h; simp at h; omega
      | cons a tl ih =>
        intro base idx hle hlt
        simp only [List.zipIdx_cons, List.filterMap_cons]
        by_cases hb : base = idx
        · rw [if_pos hb]; dsimp only
          have hall : ∀ (ys : List Node) (b : Nat), idx < b →
              ((ys.zipIdx b).filterMap (fun (nd, c) => if c = idx then none else some nd)).length = ys.length := by
            intro ys; induction ys with
            | nil => intro _ _; rfl
            | cons y ys' ihy =>
              intro b hgt; simp only [List.zipIdx_cons, List.filterMap_cons, if_neg (by omega : b ≠ idx), List.length_cons]
              exact congrArg Nat.succ (ihy (b + 1) (by omega))
          rw [hall tl (base + 1) (by omega)]; simp
        · rw [if_neg hb]; dsimp only [List.length_cons]
          have htl := ih (base + 1) idx (by omega) (by simp at hlt; omega)
          have htlPos : 0 < tl.length := by simp at hlt; omega
          rw [htl]; omega
    rw [hfm chs 0 s1i (Nat.zero_le _) (by omega), hlen]
  have hrestGet : ∀ j (hj : j < htL ly - 1),
      ((chs.zipIdx).filterMap (fun (nd, c) => if c = s1i then none else some nd)).getD j 0 =
        chs.getD (if j < s1i then j else j + 1) 0 := by
    have haux : ∀ (xs : List Node) (base : Nat) (j : Nat), j < xs.length - 1 →
        base ≤ s1i → s1i < base + xs.length →
        ((xs.zipIdx base).filterMap (fun (nd, c) => if c = s1i then none else some nd)).getD j 0 =
          xs.getD (if base + j < s1i then j else j + 1) 0 := by
      intro xs; induction xs with
      | nil => intro _ _ hj _ _; simp at hj
      | cons a tl ih =>
        intro base j hj hle hlt
        simp only [List.zipIdx_cons, List.filterMap_cons]
        by_cases hb : base = s1i
        · rw [if_pos hb]; dsimp only
          rw [if_neg (by omega)]
          have hall : ∀ (ys : List Node) (b : Nat), s1i < b →
              (ys.zipIdx b).filterMap (fun (nd, c) => if c = s1i then none else some nd) = ys := by
            intro ys; induction ys with
            | nil => intro _ _; rfl
            | cons y ys' ihy =>
              intro b hgt; simp only [List.zipIdx_cons, List.filterMap_cons, if_neg (by omega : b ≠ s1i)]
              exact congrArg (y :: ·) (ihy (b + 1) (by omega))
          rw [hall tl (base + 1) (by omega)]; simp
        · rw [if_neg hb]; dsimp only
          cases j with
          | zero =>
            simp only [List.getD_cons_zero]
            rw [if_pos (by omega)]; rfl
          | succ j' =>
            simp only [List.getD_cons_succ]
            have h1 := ih (base + 1) j' (by simp at hj; omega) (by omega) (by simp at hlt; omega)
            rw [h1]
            by_cases hlt' : base + (j' + 1) < s1i
            · rw [if_pos (by omega), if_pos hlt']; rfl
            · rw [if_neg (by omega), if_neg hlt']; rfl
    intro j hj; simpa only [Nat.zero_add] using haux chs 0 j (by omega) (Nat.zero_le _) (by omega)
  refine ⟨h1, ?_⟩
  apply List.ext_getElem (by simp [sliceChains, hrestLen])
  intro j hj1 hj2
  simp only [sliceChains, List.length_map, List.length_range] at hj1
  have hL : (sliceChains p (htChainOff ly) (htL ly - 1))[j] = p.chains ⟨htChainOff ly + j, by omega⟩ := by
    simp [sliceChains, show htChainOff ly + j < N_CHAINS by omega]
  have hR : (splitStep1Chain ly wdigs chs).2[j] = (splitStep1Chain ly wdigs chs).2.getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some]
  rw [hL, hR]; unfold splitStep1Chain; dsimp only
  rw [hrestGet j hj1]
  let cIdx := if j < s1i then j else j + 1
  have hcLt : cIdx < htL ly := by dsimp only [cIdx]; split_ifs <;> omega
  have hneS : cIdx ≠ s1i := by dsimp only [cIdx]; split_ifs <;> omega
  have hjBack : (if cIdx < s1i then cIdx else cIdx - 1) = j := by dsimp only [cIdx]; split_ifs <;> omega
  have hc := heq ⟨cIdx, hcLt⟩
  dsimp only at hc
  rw [if_neg hneS, hjBack, dif_pos (by omega)] at hc
  exact hc

/-- Extract one verified HT layer `l : Fin D_LAYERS` from its leaf node and auth path. -/
theorem verifyHtLayerM_core_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw) (gd : GoodDigest) (p : ParsedSig)
    (hpEnc : Encodable p) (l : Fin D_LAYERS) (curLeft curRight : Node)
    {wdigs : WotsDigits} {tDec : Nat} {auth0 : Node}
    (hdecW : decodeHWotsCarry l.val (h (wireHWots l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val) (p.rHt l) curLeft curRight)) = some (wdigs, tDec))
    (hrec0 : auth0Reconstruct l.val (p.auth0Rem l) tDec = some auth0)
    (hleafEq : merkleNodeOf (h (wireWotsLeaf l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val)
        (evalWithAnswerFn h (htVerifyChainsM l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val)
          (step1Idx l.val wdigs) (htChainOff l.val) wdigs p (htL l.val) 0 (htChainOff l.val) [])))) =
      labelNode v (.inr (.htLeaf l (wotsLeafOfPos l (htPosToFin gd.htPos)).tree (wotsLeafOfPos l (htPosToFin gd.htPos)).leaf)))
    (hauth0Eq : auth0 = labelNode v (.inr (auth0Site (wotsLeafOfPos l (htPosToFin gd.htPos))))) :
    let pos := htPosToFin gd.htPos
    let wl := wotsLeafOfPos l pos
    ∃ ctr0,
      sw wl = some (ctr0, wdigs) ∧
      p.rHt l = ctr0 ∧
      (curLeft, curRight) = honestMsgPair v wl ∧
      p.auth0Rem l = (auth0Strip l.val (labelNode v (.inr (auth0Site wl)))).1 ∧
      p.step1 ⟨1 + l.val, by have := l.isLt; unfold D_LAYERS N_STEP1 at *; omega⟩ = canonicalHtStep1 v pos l wdigs ∧
      sliceChains p (htChainOff l.val) (htL l.val - 1) = canonicalHtRestChains v pos l wdigs := by
  dsimp only
  let pos := htPosToFin gd.htPos
  let wl := wotsLeafOfPos l pos
  have hlfEq : gd.htLeafAt l.val = wl.leaf.val := gd_htLeafAt_eq_htLeaf gd l.isLt
  have htrEq : htTree l.val gd.posNat = wl.tree.val := rfl
  have hlfN : wl.leaf.val < htN l.val := by rw [← hlfEq]; exact gd_htLeafAt_lt gd l.isLt
  have hvalX : wotsValidX l.val wdigs := decodeHWotsCarry_validX hdecW
  let ends := evalWithAnswerFn h (htVerifyChainsM l.val wl.tree.val wl.leaf.val
    (step1Idx l.val wdigs) (htChainOff l.val) wdigs p (htL l.val) 0 (htChainOff l.val) [])
  have hlenEnds : ends.length = htL l.val := by
    have hl : ∀ r' c' o' a',
        (evalWithAnswerFn h (htVerifyChainsM l.val wl.tree.val wl.leaf.val
          (step1Idx l.val wdigs) (htChainOff l.val) wdigs p r' c' o' a')).length = a'.length + r' := by
      intro r'; induction r' with
      | zero => intro _ _ a'; simp [htVerifyChainsM]
      | succ r' ihr => intro c' o' a'; simp only [htVerifyChainsM, evalWithAnswerFn_bind, ihr]; simp; omega
    simpa [ends] using hl (htL l.val) 0 (htChainOff l.val) []
  let leafSite : Site := .htLeaf l wl.tree wl.leaf
  have hfr : frame (wireWotsLeaf l.val wl.tree.val wl.leaf.val ends) = some (leafSite, ends) :=
    frame_siteQuery leafSite ends (by simp [leafSite, parents, hlfN, hlenEnds])
  have hne : leafSite ≠ topRootSite := by intro hc; dsimp only [leafSite, topRootSite] at hc; cases hc
  have hmatch : matchesSite v leafSite (h (wireWotsLeaf l.val wl.tree.val wl.leaf.val ends)) := by
    apply matchesSite_of_red hne
    change merkleNodeOf _ = labelNode v (.inr leafSite)
    rw [hlfEq, htrEq] at hleafEq
    exact hleafEq
  obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ leafSite ends trivial hfr hmatch
  have hendsEq : ends = (List.finRange (htL l.val)).map (fun ci => labelNode v (htChainLabel l wl.tree wl.leaf ci (htW l.val - 1) le_rfl)) := by
    simpa only [leafSite, parents, if_pos hlfN, List.map_map, Function.comp_def] using hxs
  have hdiscAll : ∀ ci : Fin (htL l.val), Disclosed sd sw (htChainLabel l wl.tree wl.leaf ci (htW l.val - 1) le_rfl) :=
    fun ci => hpd _ (by simp only [leafSite, parents, if_pos hlfN, List.mem_map]; exact ⟨ci, List.mem_finRange _, rfl⟩)
  have hchBack := htVerifyChainsM_backward hrun l wl.tree wl.leaf wdigs hvalX.1 p (htChainOff l.val)
    (htL l.val) 0 (htChainOff l.val) [] (Nat.zero_add _) (by simp) hendsEq hdiscAll
  have hci0 : 0 < htL l.val := htL_pos l.val
  obtain ⟨ctr0, cw0, hsw0, _⟩ := disclosed_htChainLabel wl ⟨0, hci0⟩ _ _ (hchBack ⟨0, hci0⟩ (Nat.zero_le _)).2
  have hle : ∀ ci : Fin (htL l.val), wotsNat wdigs ci.val ≤ wotsNat cw0 ci.val := by
    intro ci
    obtain ⟨ctr', cw', hsw', hle'⟩ := disclosed_htChainLabel wl ci _ _ (hchBack ci (Nat.zero_le _)).2
    rw [hsw0] at hsw'; injection hsw' with hp; have hcw : cw0 = cw' := (Prod.mk.inj hp).2; subst hcw
    have h22 : ci.val < 22 := lt_of_lt_of_le ci.isLt (WotsCode.htL_le_22 l.val)
    have hvalid0 : wotsValid l.val cw0 := (hrun.signedWotsValid wl ctr0 cw0 hsw0).1
    have hw1 : wotsNat wdigs ci.val ≤ htW l.val - 1 := by
      have := hvalX.1.1 ⟨ci.val, h22⟩; simp only [wotsNat, h22, ↓reduceDIte]; omega
    have hw2 : wotsNat cw0 ci.val ≤ htW l.val - 1 := by
      have := hvalid0.1 ⟨ci.val, h22⟩; simp only [wotsNat, h22, ↓reduceDIte]; omega
    dsimp only [wl, wotsLeafOfPos] at hle'; omega
  have hwdEq : wdigs = cw0 := wotsDigits_eq_of_le_and_sum_eq hvalX.1 (hrun.signedWotsValid wl ctr0 cw0 hsw0).1 hle
  subst hwdEq
  have htLt : tDec < htCarryT l.val := decodeHWotsCarry_carry_lt hdecW
  obtain ⟨hremEq, hcarryEq⟩ := auth0Reconstruct_strip_eq htLt hrec0
  rw [hauth0Eq] at hremEq hcarryEq
  have hdecTgt : decodeHWotsTarget l.val (auth0CarryOf v wl)
      (h (wireHWots l.val wl.tree.val wl.leaf.val (p.rHt l) curLeft curRight)) = some wdigs := by
    rw [decodeHWotsTarget_some_iff]
    have hcar : auth0CarryOf v wl = tDec := hcarryEq
    rw [hcar, ← hlfEq, ← htrEq]
    exact hdecW
  obtain ⟨hctrMod, hpairEq⟩ := hrun.wotsBind wl (p.rHt l) curLeft curRight ctr0 wdigs hsw0 hdecTgt
  have hctrLt : p.rHt l < 2 ^ 24 := lt_trans (hpEnc.1 l) (htMaxCtr_lt_pow24 l.val)
  have hctrEq : p.rHt l = ctr0 := by rw [Nat.mod_eq_of_lt hctrLt] at hctrMod; exact hctrMod
  have hly5 : 1 + l.val < N_STEP1 := by have := l.isLt; unfold D_LAYERS N_STEP1 at *; omega
  have hoff : htChainOff l.val + (htL l.val - 1) ≤ N_CHAINS := by fin_cases l <;> decide
  have hsp := splitStep1Chain_of_extract p hly5 hoff (canonicalHtChainsAll v pos l wdigs)
    (by simp [canonicalHtChainsAll]) (fun ci => by
      have h1 := (hchBack ci (Nat.zero_le _)).1
      unfold canonicalHtChainsAll
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
          List.getElem_map, List.getElem_finRange]
      exact h1)
  exact ⟨ctr0, hsw0, hctrEq, hpairEq, hremEq.symm, hsp.1, hsp.2⟩

/-- Extract a lower HT layer (`l.val < 3`) given its expected output pair `(nextLeft, nextRight)`. -/
theorem verifyHtLayerM_lt3_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw) (gd : GoodDigest) (p : ParsedSig)
    (hpEnc : Encodable p) (topCarry : Nat) (l : Fin D_LAYERS) (hl3 : l.val < 3)
    (curLeft curRight : Node) {lastRaw : BitVec 256}
    (hver : evalWithAnswerFn h (verifyHtLayerM gd p topCarry l.val l.isLt curLeft curRight) =
      some (honestMsgPair v (wotsLeafOfPos ⟨l.val + 1, by unfold D_LAYERS; omega⟩ (htPosToFin gd.htPos)), lastRaw))
    (hd0 : Disclosed sd sw (.inr (honestMsgChild (wotsLeafOfPos ⟨l.val + 1, by unfold D_LAYERS; omega⟩ (htPosToFin gd.htPos)) ⟨0, by decide⟩)))
    (hd1 : Disclosed sd sw (.inr (honestMsgChild (wotsLeafOfPos ⟨l.val + 1, by unfold D_LAYERS; omega⟩ (htPosToFin gd.htPos)) ⟨1, by decide⟩))) :
    let pos := htPosToFin gd.htPos
    let wl := wotsLeafOfPos l pos
    ∃ ctr0 wdigs,
      sw wl = some (ctr0, wdigs) ∧
      p.rHt l = ctr0 ∧
      (curLeft, curRight) = honestMsgPair v wl ∧
      p.auth0Rem l = (auth0Strip l.val (labelNode v (.inr (auth0Site wl)))).1 ∧
      p.step1 ⟨1 + l.val, by have := l.isLt; unfold D_LAYERS N_STEP1 at *; omega⟩ = canonicalHtStep1 v pos l wdigs ∧
      sliceChains p (htChainOff l.val) (htL l.val - 1) = canonicalHtRestChains v pos l wdigs ∧
      sliceMerkle p (htMerkleOff l.val) (htMidAuthLen l.val) = canonicalHtMidAuth v pos l := by
  dsimp only
  let pos := htPosToFin gd.htPos
  let wl := wotsLeafOfPos l pos
  let lNext : Fin D_LAYERS := ⟨l.val + 1, by unfold D_LAYERS; omega⟩
  have hlfEq : gd.htLeafAt l.val = wl.leaf.val := gd_htLeafAt_eq_htLeaf gd l.isLt
  have htrEq : htTree l.val gd.posNat = wl.tree.val := rfl
  change evalWithAnswerFn h (verifyHtLayerM gd p topCarry l.val l.isLt curLeft curRight) =
      some (honestMsgPair v (wotsLeafOfPos lNext pos), lastRaw) at hver
  change Disclosed sd sw (.inr (honestMsgChild (wotsLeafOfPos lNext pos) ⟨0, by decide⟩)) at hd0
  change Disclosed sd sw (.inr (honestMsgChild (wotsLeafOfPos lNext pos) ⟨1, by decide⟩)) at hd1
  unfold verifyHtLayerM at hver; dsimp only at hver
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hver
  cases hdecW : decodeHWotsCarry l.val (h (wireHWots l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val) (p.rHt l) curLeft curRight)) with
  | none => rw [hdecW] at hver; simp at hver
  | some wt =>
    rcases wt with ⟨wdigs, tDec⟩
    rw [hdecW] at hver; dsimp only at hver
    cases hrec0 : auth0Reconstruct l.val (p.auth0Rem l) tDec with
    | none => rw [hrec0] at hver; simp at hver
    | some auth0 =>
      rw [hrec0] at hver; dsimp only at hver
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, if_pos hl3,
          evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hver
      injection hver with hpairRaw
      have hpairEq := congrArg Prod.fst hpairRaw
      have hchild : ∀ b : Fin 2, honestMsgChild (wotsLeafOfPos lNext pos) b =
          htTreeLabel l wl.tree (htHeight l.val - 1) b.val (Nat.sub_le _ _)
            (by have := htHeight_pos l.val; have := b.isLt; rw [show htHeight l.val - (htHeight l.val - 1) = 1 by omega]; omega) := by
        intro b; unfold honestMsgChild wotsLeafOfPos lNext; dsimp only
        rw [dif_neg (Nat.succ_ne_zero l.val)]
        have htrNext : htTree (l.val + 1) pos.val * 2 ^ htHeight (l.val + 1) + htLeaf (l.val + 1) pos.val = wl.tree.val :=
          htTree_succ_mul_add_leaf hl3 pos.val
        have htrNextLt : htTree (l.val + 1) pos.val * 2 ^ htHeight (l.val + 1) + htLeaf (l.val + 1) pos.val < 2 ^ htTreeBits l.val := by
          rw [htrNext]; exact wl.tree.isLt
        have hfin : (⟨htTree (l.val + 1) pos.val * 2 ^ htHeight (l.val + 1) + htLeaf (l.val + 1) pos.val, htrNextLt⟩ : Fin (2 ^ htTreeBits l.val)) = wl.tree :=
          Fin.ext htrNext
        simp only [Nat.add_sub_cancel]
        exact congrArg (fun t => htTreeLabel l t _ _ _ _) hfin
      have hht2 : 2 ≤ htHeight l.val := by
        have : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 := by omega
        rcases this with h | h | h <;> simp [h, htHeight]
      have hbit : wl.leaf.val / 2 ^ (htHeight l.val - 1) = 0 ∨ wl.leaf.val / 2 ^ (htHeight l.val - 1) = 1 := by
        have hlfP : wl.leaf.val < 2 * 2 ^ (htHeight l.val - 1) := by
          have hlt : wl.leaf.val < 2 ^ htHeight l.val := wl.leaf.isLt
          rwa [show htHeight l.val = (htHeight l.val - 1) + 1 by omega, pow_succ' 2 (htHeight l.val - 1)] at hlt
        have hpos : 0 < 2 ^ (htHeight l.val - 1) := by positivity
        have hlt2 : wl.leaf.val / 2 ^ (htHeight l.val - 1) < 2 := by
          rw [Nat.div_lt_iff_lt_mul hpos]; linarith
        generalize wl.leaf.val / 2 ^ (htHeight l.val - 1) = q at hlt2 ⊢
        omega
      let authList := auth0 :: sliceMerkle p (htMerkleOff l.val) (htHeight l.val - 2)
      let topIdx := htMerkleOff l.val + (htHeight l.val - 2)
      have htopLt : topIdx < N_MERKLE_UNCARRY := by
        have : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 := by omega
        rcases this with h | h | h <;> simp [topIdx, h, htMerkleOff, htHeight, N_MERKLE_UNCARRY]
      set curH := (evalWithAnswerFn h (htVerifyClimbM l.val wl.tree.val authList (htHeight l.val - 1) 0 wl.leaf.val
          (merkleNodeOf (h (wireWotsLeaf l.val wl.tree.val wl.leaf.val
            (evalWithAnswerFn h (htVerifyChainsM l.val wl.tree.val wl.leaf.val
              (step1Idx l.val wdigs) (htChainOff l.val) wdigs p (htL l.val) 0 (htChainOff l.val) []))))) 0)).1
      have htlCongr : ∀ ia ib hia hib, ia = ib →
          htTreeLabel l wl.tree (htHeight l.val - 1) ia (Nat.sub_le _ _) hia =
          htTreeLabel l wl.tree (htHeight l.val - 1) ib (Nat.sub_le _ _) hib := by
        rintro ia _ _ _ rfl; rfl
      have hmidTop : htHeight l.val - 2 < htMidAuthLen l.val := by
        simp only [htMidAuthLen, hl3, ↓reduceIte]; omega
      have hcurTop :
          curH = labelNode v (.inr (htTreeLabel l wl.tree (htHeight l.val - 1) (wl.leaf.val / 2 ^ (htHeight l.val - 1))
            (Nat.sub_le _ _) (by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact wl.leaf.isLt))) ∧
          Disclosed sd sw (.inr (htTreeLabel l wl.tree (htHeight l.val - 1) (wl.leaf.val / 2 ^ (htHeight l.val - 1))
            (Nat.sub_le _ _) (by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact wl.leaf.isLt))) ∧
          p.merkle ⟨topIdx, htopLt⟩ = labelNode v (.inr (htTreeLabel l wl.tree (htHeight l.val - 1)
            (siblingIdx (wl.leaf.val / 2 ^ (htHeight l.val - 1))) (Nat.sub_le _ _)
            (by have := htMidSib_lt l.isLt wl.leaf.isLt hmidTop; simpa only [show htHeight l.val - 2 + 1 = htHeight l.val - 1 by omega] using this))) := by
        rcases hbit with hb0 | hb1
        · have hmod : (wl.leaf.val / 2 ^ (htHeight l.val - 1)) % 2 = 0 := by rw [hb0]
          rw [hlfEq, htrEq, dif_pos htopLt, if_pos hmod] at hpairEq
          have h1 := congrArg Prod.fst hpairEq; have h2 := congrArg Prod.snd hpairEq
          dsimp only [honestMsgPair] at h1 h2
          rw [hchild 0] at h1; rw [hchild ⟨0, by decide⟩] at hd0
          rw [hchild 1] at h2; rw [hchild ⟨1, by decide⟩] at hd1
          rw [htlCongr _ _ _ (by rw [show htHeight l.val - (htHeight l.val - 1) = 1 by omega]; decide) hb0]
          refine ⟨h1, hd0, ?_⟩
          rw [h2]; exact congrArg (fun s => labelNode v (.inr s))
            (htlCongr _ _ (by rw [show htHeight l.val - (htHeight l.val - 1) = 1 by omega]; decide) _ (by rw [hb0]; decide))
        · have hmod : (wl.leaf.val / 2 ^ (htHeight l.val - 1)) % 2 ≠ 0 := by rw [hb1]; decide
          rw [hlfEq, htrEq, dif_pos htopLt, if_neg hmod] at hpairEq
          have h1 := congrArg Prod.fst hpairEq; have h2 := congrArg Prod.snd hpairEq
          dsimp only [honestMsgPair] at h1 h2
          rw [hchild 0] at h1; rw [hchild ⟨0, by decide⟩] at hd0
          rw [hchild 1] at h2; rw [hchild ⟨1, by decide⟩] at hd1
          rw [htlCongr _ _ _ (by rw [show htHeight l.val - (htHeight l.val - 1) = 1 by omega]; decide) hb1]
          refine ⟨h2, hd1, ?_⟩
          rw [h1]; exact congrArg (fun s => labelNode v (.inr s))
            (htlCongr _ _ (by rw [show htHeight l.val - (htHeight l.val - 1) = 1 by omega]; decide) _ (by rw [hb1]; decide))
      have hcl := htVerifyClimbM_backward (labelNode v) l wl.tree authList wl.leaf
        (lowerClimbBinding hrun l hl3 wl.tree wl.leaf) (htHeight l.val - 1) 0 (by omega) _ 0
        (by simpa only [pow_zero, Nat.div_one, Nat.zero_add] using hcurTop.1)
        (by simpa only [Nat.zero_add] using hcurTop.2.1)
      have hlf0 : htTreeLabel l wl.tree 0 (wl.leaf.val / 2 ^ 0) (Nat.zero_le _)
          (by rw [pow_zero, Nat.div_one]; exact wl.leaf.isLt) = .htLeaf l wl.tree wl.leaf := by
        unfold htTreeLabel; dsimp only; congr 1; exact Fin.ext (by simp)
      rw [hlf0] at hcl
      have ha0Eq : auth0 = labelNode v (.inr (auth0Site wl)) := by
        have h0 := hcl.2.2 0 (by omega)
        have hget0 : authList.getD (0 + 0) 0 = auth0 := rfl
        rw [hget0] at h0
        rw [h0]
        congr 1; congr 1
        unfold htTreeLabel auth0Site; dsimp only [wl]
        congr 1; exact Fin.ext (by simp)
      have hlfM := hcl.1
      rw [← hlfEq, ← htrEq] at hlfM
      obtain ⟨ctr0, hsw0, hrEq, hprEq, hremEq, hs1Eq, hchEq⟩ :=
        verifyHtLayerM_core_backward hrun gd p hpEnc l curLeft curRight hdecW hrec0 hlfM ha0Eq
      refine ⟨ctr0, wdigs, hsw0, hrEq, hprEq, hremEq, hs1Eq, hchEq, ?_⟩
      apply List.ext_getElem (by simp [sliceMerkle, canonicalHtMidAuth])
      intro j hj1 hj2
      simp only [sliceMerkle, List.length_map, List.length_range, htMidAuthLen, hl3, ↓reduceIte] at hj1
      have hsmLt : htMerkleOff l.val + j < N_MERKLE_UNCARRY := by dsimp [topIdx] at htopLt; omega
      have hL : (sliceMerkle p (htMerkleOff l.val) (htMidAuthLen l.val))[j] = p.merkle ⟨htMerkleOff l.val + j, hsmLt⟩ := by
        simp [sliceMerkle, hsmLt]
      rw [hL]
      simp only [canonicalHtMidAuth, openingLabel_none, List.getElem_map, List.getElem_finRange]
      by_cases hjTop : j < htHeight l.val - 2
      · have hclJ := hcl.2.2 (j + 1) (by omega)
        have hgetA : authList.getD (0 + (j + 1)) 0 = p.merkle ⟨htMerkleOff l.val + j, hsmLt⟩ := by
          simp only [Nat.zero_add, authList, List.getD_cons_succ]
          exact sliceMerkle_getD p (htMerkleOff l.val) (htHeight l.val - 2) j hjTop hsmLt
        rw [← hgetA, hclJ]
        have htlC : ∀ {a b : Nat} (ha : a ≤ htHeight l.val) (hb : b ≤ htHeight l.val)
            {ia ib : Nat} (hia : ia < 2 ^ (htHeight l.val - a)) (hib : ib < 2 ^ (htHeight l.val - b)),
            a = b → ia = ib → htTreeLabel l wl.tree a ia ha hia = htTreeLabel l wl.tree b ib hb hib := by
          rintro a _ _ _ ia _ _ _ rfl rfl; rfl
        exact congrArg (fun s => labelNode v (.inr s))
          (htlC _ _ _ _ (by simp only [Fin.val_cast, Nat.zero_add]) (by simp only [Fin.val_cast, Nat.zero_add]; rfl))
      · have hjEq : j = htHeight l.val - 2 := by omega
        have hfin : (⟨htMerkleOff l.val + j, hsmLt⟩ : Fin N_MERKLE_UNCARRY) = ⟨topIdx, htopLt⟩ := Fin.ext (by dsimp [topIdx]; omega)
        rw [hfin, hcurTop.2.2]
        have htlC : ∀ {a b : Nat} (ha : a ≤ htHeight l.val) (hb : b ≤ htHeight l.val)
            {ia ib : Nat} (hia : ia < 2 ^ (htHeight l.val - a)) (hib : ib < 2 ^ (htHeight l.val - b)),
            a = b → ia = ib → htTreeLabel l wl.tree a ia ha hia = htTreeLabel l wl.tree b ib hb hib := by
          rintro a _ _ _ ia _ _ _ rfl rfl; rfl
        exact congrArg (fun s => labelNode v (.inr s))
          (htlC _ _ _ _ (by simp only [Fin.val_cast]; omega)
            (by simp only [Fin.val_cast]; rw [show j + 1 = htHeight l.val - 1 by omega]))

/-- Extract the top HT layer (`l = 3`) from `pkRootOf finalRaw = pkRootOf (v.av topRootSite)`. -/
theorem verifyHtLayerM_3_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {a : TopTrial} (hrun : GoodVerificationRun h v sd sw) (bindTop : OpeningBinding h v sd sw a) (gd : GoodDigest) (p : ParsedSig)
    (hpEnc : CompactEncodable p) (topCarry : Nat) (hc : topCarry < HMSG_T_MSG) (curLeft curRight : Node)
    {pair3 : Node × Node} {finalRaw : BitVec 256}
    (hver : evalWithAnswerFn h (verifyHtLayerM gd p topCarry 3 (by decide) curLeft curRight) = some (pair3, finalRaw))
    (hpk : pkRootOf finalRaw = pkRootOf (v.av topRootSite)) :
    let pos := htPosToFin gd.htPos
    let l3 : Fin D_LAYERS := ⟨3, by decide⟩
    let wl := wotsLeafOfPos l3 pos
    ∃ ctr0 wdigs,
      sw wl = some (ctr0, wdigs) ∧
      p.rHt l3 = ctr0 ∧
      (curLeft, curRight) = honestMsgPair v wl ∧
      p.auth0Rem l3 = (auth0Strip 3 (labelNode v (.inr (auth0Site wl)))).1 ∧
      p.step1 ⟨4, by decide⟩ = canonicalHtStep1 v pos l3 wdigs ∧
      sliceChains p (htChainOff 3) (htL 3 - 1) = canonicalHtRestChains v pos l3 wdigs ∧
      sliceMerkle p (htMerkleOff 3) 7 = canonicalHtMidAuth v pos l3 (some (a.spine (.ofVals v))) ∧
      p.authTopRem = clearTopQuotient (canonicalAuthTopRem v gd (some (a.spine (.ofVals v)))) ∧
      topCarry = l3CarryWith v (some (a.spine (.ofVals v))) gd.lf3.val := by
  dsimp only
  let pos := htPosToFin gd.htPos
  let l3 : Fin D_LAYERS := ⟨3, by decide⟩
  let wl := wotsLeafOfPos l3 pos
  have hlfEq : gd.htLeafAt 3 = wl.leaf.val := gd_htLeafAt_eq_htLeaf gd (by decide)
  have hlf3Eq : gd.lf3.val = wl.leaf.val := hlfEq
  have htr3 : htTree 3 gd.posNat = 0 := (gd_htTree_eq gd).1
  unfold verifyHtLayerM at hver; dsimp only at hver
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hver
  cases hdecW : decodeHWotsCarry 3 (h (wireHWots 3 (htTree 3 gd.posNat) (gd.htLeafAt 3) (p.rHt l3) curLeft curRight)) with
  | none => rw [hdecW] at hver; simp at hver
  | some wt =>
    rcases wt with ⟨wdigs, tDec⟩
    rw [hdecW] at hver; dsimp only at hver
    cases hrec0 : auth0Reconstruct 3 (p.auth0Rem l3) tDec with
    | none => rw [hrec0] at hver; simp at hver
    | some auth0 =>
      rw [hrec0] at hver; dsimp only at hver
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, if_neg (by decide),
          evalWithAnswerFn_bind] at hver
      -- No tactic `let`s: the kernel must never compare `evalWithAnswerFn h P` with a `P` that differs
      -- only by let-variables (it would evaluate the climb).
      generalize hx : evalWithAnswerFn h (htVerifyClimbM 3 0 (auth0 :: sliceMerkle p (htMerkleOff 3) 7) 8 0 (gd.htLeafAt 3)
        (merkleNodeOf (h (wireWotsLeaf 3 (htTree 3 gd.posNat) (gd.htLeafAt 3)
          (evalWithAnswerFn h (htVerifyChainsM 3 (htTree 3 gd.posNat) (gd.htLeafAt 3)
            (step1Idx 3 wdigs) (htChainOff 3) wdigs p (htL 3) 0 (htChainOff 3) []))))) 0) = xl at hver
      rcases xl with ⟨x, last⟩
      dsimp only at hver
      obtain ⟨y, restored⟩ : ∃ y, authTopRestore p.authTopRem topCarry x = some y := by
        cases hy : authTopRestore p.authTopRem topCarry x with
        | none => rw [hy, evalWithAnswerFn_pure] at hver; cases hver
        | some y => exact ⟨y,rfl⟩
      rw [restored] at hver
      dsimp only at hver
      have raw : h (wireH 3 0 0 8 (if gd.htLeafAt 3 / 256 = 0 then (x,y) else (y,x)).1
          (if gd.htLeafAt 3 / 256 = 0 then (x,y) else (y,x)).2) = finalRaw := by
        by_cases side : gd.htLeafAt 3 / 256 = 0
        · rw [if_pos side]
          rw [if_pos side] at hver
          dsimp only at hver
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure,
            Option.some.injEq, Prod.mk.injEq] at hver
          exact hver.2
        · rw [if_neg side]
          rw [if_neg side] at hver
          dsimp only at hver
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure,
            Option.some.injEq, Prod.mk.injEq] at hver
          exact hver.2
      have live : wl.leaf.val < 416 := hlf3Eq ▸ gd.lf3.isLt
      obtain ⟨hleafEq, _, ha0Eq, hmidEq, hy⟩ := htVerifyClimbM_l3_top bindTop (auth0 :: sliceMerkle p (htMerkleOff 3) 7) wl.leaf live
        (merkleNodeOf (h (wireWotsLeaf 3 (htTree 3 gd.posNat) (gd.htLeafAt 3)
          (evalWithAnswerFn h (htVerifyChainsM 3 (htTree 3 gd.posNat) (gd.htLeafAt 3)
            (step1Idx 3 wdigs) (htChainOff 3) wdigs p (htL 3) 0 (htChainOff 3) []))))) y
        (by dsimp only; rw [← hlfEq, hx]; dsimp only; exact (congrArg pkRootOf raw).trans hpk)
      have htrFin : wl.tree = (⟨0, by decide⟩ : Fin (2 ^ htTreeBits 3)) := Fin.ext htr3
      have hleafEq' : merkleNodeOf (h (wireWotsLeaf 3 (htTree 3 gd.posNat) (gd.htLeafAt 3)
          (evalWithAnswerFn h (htVerifyChainsM 3 (htTree 3 gd.posNat) (gd.htLeafAt 3)
            (step1Idx 3 wdigs) (htChainOff 3) wdigs p (htL 3) 0 (htChainOff 3) [])))) =
          labelNode v (.inr (.htLeaf l3 wl.tree wl.leaf)) := by
        rw [htrFin]; exact hleafEq
      have ha0Eq' : auth0 = labelNode v (.inr (auth0Site wl)) := by
        change auth0 = _ at ha0Eq
        unfold auth0Site; rw [ha0Eq]
        exact congrArg (fun t => labelNode v (.inr (.htLeaf l3 t _))) htrFin.symm
      rw [← hlf3Eq] at hy
      obtain ⟨hquo, hcarry⟩ := authTopRestore_fields hpEnc.2 hc restored
      rw [hy] at hquo hcarry
      obtain ⟨ctr0, hsw0, hrEq, hprEq, hremEq, hs1Eq, hchEq⟩ :=
        verifyHtLayerM_core_backward hrun gd p hpEnc.1 l3 curLeft curRight hdecW hrec0 hleafEq' ha0Eq'
      refine ⟨ctr0, wdigs, hsw0, hrEq, hprEq, hremEq, hs1Eq, hchEq, ?_, hquo, hcarry⟩
      apply List.ext_getElem (by simp [sliceMerkle, canonicalHtMidAuth, htMidAuthLen])
      intro j hj1 hj2
      simp only [sliceMerkle, List.length_map, List.length_range] at hj1
      have hsmLt : htMerkleOff 3 + j < N_MERKLE_UNCARRY := by
        have h30 : htMerkleOff 3 = 30 := rfl
        have h37 : N_MERKLE_UNCARRY = 37 := rfl
        omega
      have hL : (sliceMerkle p (htMerkleOff 3) 7)[j] = p.merkle ⟨htMerkleOff 3 + j, hsmLt⟩ := by
        simp [sliceMerkle, hsmLt]
      rw [hL]
      have hmj := hmidEq ⟨j, hj1⟩
      have hgetM : (auth0 :: sliceMerkle p (htMerkleOff 3) 7).getD (j + 1) 0 = p.merkle ⟨htMerkleOff 3 + j, hsmLt⟩ := by
        change (sliceMerkle p (htMerkleOff 3) 7).getD j 0 = _
        exact sliceMerkle_getD p (htMerkleOff 3) 7 j hj1 hsmLt
      rw [hgetM] at hmj
      rw [hmj]
      simp only [canonicalHtMidAuth, List.getElem_map, List.getElem_finRange]
      exact congrArg (fun t => openingLabel v (some (a.spine (.ofVals v))) (.inr (htTreeLabel l3 t _ _ _ _))) htrFin.symm

/-! ### 2. Fast `ParsedSig` Extensionality & `localize_forgery` -/

private theorem sliceChains_join (p : ParsedSig) (o a b : Nat) :
    sliceChains p o a ++ sliceChains p (o + a) b = sliceChains p o (a + b) := by
  unfold sliceChains
  rw [List.range_add, List.map_append, List.map_map]; congr 1
  apply List.map_congr_left; intro x _; simp only [Function.comp_def, Nat.add_assoc]

private theorem sliceMerkle_join (p : ParsedSig) (o a b : Nat) :
    sliceMerkle p o a ++ sliceMerkle p (o + a) b = sliceMerkle p o (a + b) := by
  unfold sliceMerkle
  rw [List.range_add, List.map_append, List.map_map]; congr 1
  apply List.map_congr_left; intro x _; simp only [Function.comp_def, Nat.add_assoc]

section ParsedSigCanon

attribute [local irreducible] htPosToFin auth0Strip labelNode wotsLeafOfPos auth0Site
  canonicalBgsStep1 canonicalBgsRoundEdges canonicalBgsEdges canonicalBgsMerkle
  canonicalHtStep1 canonicalHtRestChains canonicalHtMidAuth canonicalAuthTopRem

private theorem parsedSig_eq_canonical {v : CircuitVals} {gd : GoodDigest}
    {cws : Fin D_LAYERS → WotsDigits} {r : RVal} {ctrs : Fin D_LAYERS → Nat} {p : ParsedSig} {sp : Option L3Spine}
    (hr : p.r = r)
    (hrHt : ∀ l : Fin D_LAYERS, p.rHt l = ctrs l)
    (hTop : p.authTopRem = clearTopQuotient (canonicalAuthTopRem v gd sp))
    (hA0 : ∀ l : Fin D_LAYERS, p.auth0Rem l = (auth0Strip l.val (labelNode v (.inr (auth0Site (wotsLeafOfPos l (htPosToFin gd.htPos)))))).1)
    (hS0 : p.step1 ⟨0, by decide⟩ = canonicalBgsStep1 v gd)
    (hSHt : ∀ l : Fin D_LAYERS, p.step1 ⟨1 + l.val, by have := l.isLt; unfold D_LAYERS N_STEP1 at *; omega⟩ =
      canonicalHtStep1 v (htPosToFin gd.htPos) l (cws l))
    (hBgsCh : ∀ ri : Fin BGS_ROUNDS, sliceChains p (bgsRoundEdgeOff ri.val) (bgsRoundL ri.val) = canonicalBgsRoundEdges v gd ri)
    (hHtCh : ∀ l : Fin D_LAYERS, sliceChains p (htChainOff l.val) (htL l.val - 1) =
      canonicalHtRestChains v (htPosToFin gd.htPos) l (cws l))
    (hBgsMk : ∀ j : Fin 4, p.merkle ⟨j.val, by have := j.isLt; unfold N_MERKLE_UNCARRY; omega⟩ =
      (canonicalBgsMerkle v gd).getD j.val 0)
    (hHtMk : ∀ l : Fin D_LAYERS, sliceMerkle p (htMerkleOff l.val) (htMidAuthLen l.val) =
      canonicalHtMidAuth v (htPosToFin gd.htPos) l (if l.val = 3 then sp else none)) :
    p = (canonicalParsedSig v gd cws r ctrs sp).clearTopByte := by
  let pos := htPosToFin gd.htPos
  have hmk : ∀ (p1 p2 : ParsedSig),
      p1.r = p2.r → p1.rHt = p2.rHt → p1.authTopRem = p2.authTopRem → p1.auth0Rem = p2.auth0Rem →
      p1.step1 = p2.step1 → p1.chains = p2.chains → p1.merkle = p2.merkle → p1 = p2 := by
    rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ rfl rfl rfl rfl rfl rfl rfl; rfl
  apply hmk
  · exact hr
  · funext l; rw [hrHt l]; unfold canonicalParsedSig mkParsedSig ParsedSig.clearTopByte; dsimp only
    rcases l with ⟨lv, hlv⟩
    have : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
  · exact hTop
  · funext l; rw [hA0 l]; unfold canonicalParsedSig mkParsedSig ParsedSig.clearTopByte; dsimp only
    rcases l with ⟨lv, hlv⟩
    have : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
  · funext i; unfold canonicalParsedSig mkParsedSig ParsedSig.clearTopByte; dsimp only
    rcases i with ⟨iv, hiv⟩; unfold N_STEP1 at hiv
    have : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
    · exact hS0
    · exact hSHt ⟨0, by decide⟩
    · exact hSHt ⟨1, by decide⟩
    · exact hSHt ⟨2, by decide⟩
    · exact hSHt ⟨3, by decide⟩
  · funext i
    have hbgs46 : sliceChains p 0 46 = canonicalBgsEdges v gd := by
      unfold canonicalBgsEdges
      have hfr : List.finRange BGS_ROUNDS =
          [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
           ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
           ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩] := by decide
      rw [hfr]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← hBgsCh ⟨0, by decide⟩, ← hBgsCh ⟨1, by decide⟩, ← hBgsCh ⟨2, by decide⟩,
          ← hBgsCh ⟨3, by decide⟩, ← hBgsCh ⟨4, by decide⟩, ← hBgsCh ⟨5, by decide⟩,
          ← hBgsCh ⟨6, by decide⟩, ← hBgsCh ⟨7, by decide⟩, ← hBgsCh ⟨8, by decide⟩,
          ← hBgsCh ⟨9, by decide⟩, ← hBgsCh ⟨10, by decide⟩, ← hBgsCh ⟨11, by decide⟩]
      change sliceChains p 0 46 =
        sliceChains p 0 4 ++ (sliceChains p 4 4 ++ (sliceChains p 8 4 ++ (sliceChains p 12 4 ++
        (sliceChains p 16 4 ++ (sliceChains p 20 4 ++ (sliceChains p 24 4 ++ (sliceChains p 28 4 ++
        (sliceChains p 32 4 ++ (sliceChains p 36 4 ++ (sliceChains p 40 4 ++ sliceChains p 44 2))))))))))
      rw [sliceChains_join p 40 4 2, sliceChains_join p 36 4 6, sliceChains_join p 32 4 10,
          sliceChains_join p 28 4 14, sliceChains_join p 24 4 18, sliceChains_join p 20 4 22,
          sliceChains_join p 16 4 26, sliceChains_join p 12 4 30, sliceChains_join p 8 4 34,
          sliceChains_join p 4 4 38, sliceChains_join p 0 4 42]
    have hchAll : sliceChains p 0 N_CHAINS =
        canonicalBgsEdges v gd ++
        canonicalHtRestChains v pos ⟨0, by decide⟩ (cws ⟨0, by decide⟩) ++
        canonicalHtRestChains v pos ⟨1, by decide⟩ (cws ⟨1, by decide⟩) ++
        canonicalHtRestChains v pos ⟨2, by decide⟩ (cws ⟨2, by decide⟩) ++
        canonicalHtRestChains v pos ⟨3, by decide⟩ (cws ⟨3, by decide⟩) := by
      rw [← hbgs46, ← hHtCh ⟨0, by decide⟩, ← hHtCh ⟨1, by decide⟩, ← hHtCh ⟨2, by decide⟩, ← hHtCh ⟨3, by decide⟩]
      change sliceChains p 0 129 =
        sliceChains p 0 46 ++ sliceChains p 46 21 ++ sliceChains p 67 21 ++
        sliceChains p 88 20 ++ sliceChains p 108 21
      rw [sliceChains_join p 0 46 21, sliceChains_join p 0 67 21,
          sliceChains_join p 0 88 20, sliceChains_join p 0 108 21]
    have hget := congrArg (fun xs => xs.getD i.val 0) hchAll
    rw [sliceChains_getD p 0 N_CHAINS i.val i.isLt (by simp)] at hget
    have hfi : (⟨0 + i.val, by have := i.isLt; omega⟩ : Fin N_CHAINS) = i := Fin.ext (Nat.zero_add i.val)
    rw [hfi] at hget
    unfold canonicalParsedSig mkParsedSig ParsedSig.clearTopByte; dsimp only
    exact hget
  · funext j
    have hbgs4 : sliceMerkle p 0 4 = canonicalBgsMerkle v gd := by
      apply List.ext_getElem (by simp [sliceMerkle, canonicalBgsMerkle])
      intro k hk1 hk2
      simp only [sliceMerkle, List.length_map, List.length_range] at hk1
      have hL : (sliceMerkle p 0 4)[k] = p.merkle ⟨k, by unfold N_MERKLE_UNCARRY; omega⟩ := by
        simp [sliceMerkle, show k < N_MERKLE_UNCARRY by unfold N_MERKLE_UNCARRY; omega]
      have hR : (canonicalBgsMerkle v gd)[k] = (canonicalBgsMerkle v gd).getD k 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]
      rw [hL, hR]; exact hBgsMk ⟨k, hk1⟩
    have hmkAll : sliceMerkle p 0 N_MERKLE_UNCARRY =
        canonicalBgsMerkle v gd ++
        canonicalHtMidAuth v pos ⟨0, by decide⟩ ++
        canonicalHtMidAuth v pos ⟨1, by decide⟩ ++
        canonicalHtMidAuth v pos ⟨2, by decide⟩ ++
        canonicalHtMidAuth v pos ⟨3, by decide⟩ sp := by
      have hm0 : sliceMerkle p (htMerkleOff 0) (htMidAuthLen 0) = canonicalHtMidAuth v pos ⟨0, by decide⟩ :=
        hHtMk ⟨0, by decide⟩
      have hm1 : sliceMerkle p (htMerkleOff 1) (htMidAuthLen 1) = canonicalHtMidAuth v pos ⟨1, by decide⟩ :=
        hHtMk ⟨1, by decide⟩
      have hm2 : sliceMerkle p (htMerkleOff 2) (htMidAuthLen 2) = canonicalHtMidAuth v pos ⟨2, by decide⟩ :=
        hHtMk ⟨2, by decide⟩
      have hm3 : sliceMerkle p (htMerkleOff 3) (htMidAuthLen 3) = canonicalHtMidAuth v pos ⟨3, by decide⟩ sp :=
        hHtMk ⟨3, by decide⟩
      rw [← hbgs4, ← hm0, ← hm1, ← hm2, ← hm3]
      change sliceMerkle p 0 37 =
        sliceMerkle p 0 4 ++ sliceMerkle p 4 9 ++ sliceMerkle p 13 9 ++
        sliceMerkle p 22 8 ++ sliceMerkle p 30 7
      rw [sliceMerkle_join p 0 4 9, sliceMerkle_join p 0 13 9,
          sliceMerkle_join p 0 22 8, sliceMerkle_join p 0 30 7]
    have hget := congrArg (fun xs => xs.getD j.val 0) hmkAll
    rw [sliceMerkle_getD p 0 N_MERKLE_UNCARRY j.val j.isLt (by simp)] at hget
    have hfj : (⟨0 + j.val, by have := j.isLt; omega⟩ : Fin N_MERKLE_UNCARRY) = j := Fin.ext (Nat.zero_add j.val)
    rw [hfj] at hget
    unfold canonicalParsedSig mkParsedSig ParsedSig.clearTopByte; dsimp only
    exact hget

end ParsedSigCanon

attribute [local irreducible] bgsVerifyFtsM verifyHtLayerM encodeCompactSig canonicalParsedSig
  auth0Strip labelNode auth0Site
  canonicalBgsStep1 canonicalBgsRoundEdges canonicalBgsEdges canonicalBgsMerkle
  canonicalHtStep1 canonicalHtRestChains canonicalHtMidAuth

/-- **Forgery localization**: on any `GoodVerificationRun`, every accepting signature decodes to a
    canonical signature for a BGS-covered digest whose four HT WOTS leaves were all signed. -/
theorem localize_forgery {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {a : TopTrial} (hrun : GoodVerificationRun h v sd sw) (bindTop : OpeningBinding h v sd sw a)
    (hcons : SignedConsistent sd sw)
    {msg : Message} {sig : CompactSig}
    (hver : evalWithAnswerFn h (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) = true) :
    ∃ (p : ParsedSig) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      decodeCompactSig sig = some p ∧
      decodeHMsgTarget (l3CarryWith v (some (a.spine (.ofVals v)))) (h (wireHMsg p.r msg)) = some gd ∧
      bgsCoveredList (histAt sd gd.posNat) gd.bgs ∧
      (∀ l : Fin D_LAYERS, sw (wotsLeafOfPos l (htPosToFin gd.htPos)) = some (ctrs l, cws l)) ∧
      p = (canonicalParsedSig v gd cws p.r ctrs (some (a.spine (.ofVals v)))).clearTopByte ∧
      sig = encodeCompactSig (canonicalParsedSig v gd cws p.r ctrs (some (a.spine (.ofVals v)))) := by
  unfold verifyIdeal at hver
  cases hdec : decodeCompactSig sig with
  | none => rw [hdec] at hver; simp at hver
  | some p =>
    rw [hdec] at hver; dsimp only at hver
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hver
    cases hmsg : decodeHMsgCarry (h (wireHMsg p.r msg)) with
    | none => rw [hmsg] at hver; simp at hver
    | some gc =>
      rcases gc with ⟨gd, carryMsg⟩
      rw [hmsg] at hver; dsimp only at hver
      rw [evalWithAnswerFn_bind] at hver
      set bgsP := evalWithAnswerFn h (bgsVerifyFtsM gd p) with hbgsP_def
      rw [evalWithAnswerFn_bind] at hver
      cases hv0 : evalWithAnswerFn h (verifyHtLayerM gd p carryMsg 0 (by decide) bgsP.1 bgsP.2) with
      | none => rw [hv0] at hver; simp at hver
      | some r0 =>
        rcases r0 with ⟨⟨l0, r0'⟩, raw0⟩; rw [hv0] at hver; dsimp only at hver
        rw [evalWithAnswerFn_bind] at hver
        cases hv1 : evalWithAnswerFn h (verifyHtLayerM gd p carryMsg 1 (by decide) l0 r0') with
        | none => rw [hv1] at hver; simp at hver
        | some r1 =>
          rcases r1 with ⟨⟨l1, r1'⟩, raw1⟩; rw [hv1] at hver; dsimp only at hver
          rw [evalWithAnswerFn_bind] at hver
          cases hv2 : evalWithAnswerFn h (verifyHtLayerM gd p carryMsg 2 (by decide) l1 r1') with
          | none => rw [hv2] at hver; simp at hver
          | some r2 =>
            rcases r2 with ⟨⟨l2, r2'⟩, raw2⟩; rw [hv2] at hver; dsimp only at hver
            rw [evalWithAnswerFn_bind] at hver
            cases hv3 : evalWithAnswerFn h (verifyHtLayerM gd p carryMsg 3 (by decide) l2 r2') with
            | none => rw [hv3] at hver; simp at hver
            | some r3 =>
              rcases r3 with ⟨p3, finalRaw⟩; rw [hv3] at hver; dsimp only at hver
              rw [evalWithAnswerFn_pure] at hver
              have hpk : pkRootOf finalRaw = pkRootOf (v.av topRootSite) := beq_iff_eq.mp hver
              have hpEnc := decodeCompactSig_encodable hdec
              let pos := htPosToFin gd.htPos
              have hnotNone : ∀ l : Fin D_LAYERS, ∀ ctr w, sw (wotsLeafOfPos l pos) = some (ctr, w) →
                  ∀ b : Fin 2, Disclosed sd sw (.inr (honestMsgChild (wotsLeafOfPos l pos) b)) := by
                intro l ctr w hswL b
                obtain ⟨gd', hmem, hEq⟩ := hcons.toDigest _ (by rw [hswL]; rfl)
                by_cases h0 : l.val = 0
                · have hl0 : l = ⟨0, by decide⟩ := Fin.ext h0; subst hl0
                  have hposEq : gd'.posNat = pos.val := by
                    have h1 := congrArg (fun x : WotsLeaf => x.tree.val) hEq
                    have h2 := congrArg (fun x : WotsLeaf => x.leaf.val) hEq
                    have hd1 := htTree_zero_mul_add_leaf pos.val
                    have hd2 := htTree_zero_mul_add_leaf gd'.posNat
                    dsimp [wotsLeafOfPos] at h1 h2
                    change htTree 0 pos.val = htTree 0 gd'.posNat at h1
                    change htLeaf 0 pos.val = htLeaf 0 gd'.posNat at h2
                    rw [h1, h2] at hd1; rw [← hd2, hd1]
                  unfold honestMsgChild wotsLeafOfPos; dsimp only [↓reduceDIte]
                  left; refine ⟨gd'.bgs, mem_histAt_iff.mpr ⟨gd', hmem, ?_, rfl⟩, ?_⟩
                  · rw [hposEq]; exact (htTree_zero_mul_add_leaf pos.val).symm
                  · have h16 : gd'.bgs.uInit.val < 16 := gd'.bgs.uInit.isLt
                    have h01 : gd'.bgs.uInit.val / 2 ^ 3 = 0 ∨ gd'.bgs.uInit.val / 2 ^ 3 = 1 := by omega
                    have hb01 : b.val = 0 ∨ b.val = 1 := by have := b.isLt; omega
                    rcases h01 with hu | hu <;> rcases hb01 with hb | hb
                    · left; simpa [BGS_U_LOG, hb] using hu
                    · right; simp only [hb, siblingIdx]; rw [show (2 : Nat) + 1 = 3 from rfl, hu]; decide
                    · right; simp only [hb, siblingIdx]; rw [show (2 : Nat) + 1 = 3 from rfl, hu]; decide
                    · left; simpa [BGS_U_LOG, hb] using hu
                · have hprev : (sw (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos))).isSome :=
                    hcons.ofDigest gd' hmem ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩
                  have htrEq : htTree (l.val - 1) gd'.posNat =
                      (wotsLeafOfPos l pos).tree.val * 2 ^ htHeight l.val + (wotsLeafOfPos l pos).leaf.val := by
                    have h1 := congrArg (fun x : WotsLeaf => x.tree.val) hEq
                    have h2 := congrArg (fun x : WotsLeaf => x.leaf.val) hEq
                    dsimp [wotsLeafOfPos] at h1 h2 ⊢
                    rw [h1, h2]
                    have hlm1 : l.val - 1 < 3 := by have := l.isLt; unfold D_LAYERS at *; omega
                    change htTree (l.val - 1) gd'.posNat = htTree l.val gd'.posNat * 2 ^ htHeight l.val + htLeaf l.val gd'.posNat
                    simpa only [show l.val - 1 + 1 = l.val by omega] using (htTree_succ_mul_add_leaf hlm1 gd'.posNat).symm
                  unfold honestMsgChild
                  have hwl0 : (wotsLeafOfPos l pos).l.val ≠ 0 := h0
                  rw [dif_neg hwl0]
                  have hhtGt : 1 < htHeight (l.val - 1) := by
                    have : l.val - 1 = 0 ∨ l.val - 1 = 1 ∨ l.val - 1 = 2 := by have := l.isLt; unfold D_LAYERS at *; omega
                    rcases this with h | h | h <;> simp [h, htHeight]
                  have hhtSub : htHeight (l.val - 1) - 1 = (htHeight (l.val - 1) - 2) + 1 := by omega
                  have htrLt : (wotsLeafOfPos l pos).tree.val * 2 ^ htHeight l.val + (wotsLeafOfPos l pos).leaf.val <
                      2 ^ htTreeBits (l.val - 1) := by
                    rw [← htrEq]; exact (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).tree.isLt
                  have hlbl : htTreeLabel ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩
                      ⟨(wotsLeafOfPos l pos).tree.val * 2 ^ htHeight l.val + (wotsLeafOfPos l pos).leaf.val, htrLt⟩
                      (htHeight (l.val - 1) - 1) b.val (Nat.sub_le _ _)
                      (by rw [show htHeight (l.val - 1) - (htHeight (l.val - 1) - 1) = 1 by omega]; exact b.isLt) =
                      .htH ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩
                      ⟨(wotsLeafOfPos l pos).tree.val * 2 ^ htHeight l.val + (wotsLeafOfPos l pos).leaf.val, htrLt⟩
                      ⟨htHeight (l.val - 1) - 2, by dsimp only; omega⟩
                      ⟨b.val, by rw [show htHeight (l.val - 1) - 1 - (htHeight (l.val - 1) - 2) = 1 by omega]; exact b.isLt⟩ := by
                    have hfn : ∀ lv (hlv : lv ≤ htHeight (l.val - 1)) (k : Nat) (hk : k < htHeight (l.val - 1))
                        (hi1 : b.val < 2 ^ (htHeight (l.val - 1) - lv))
                        (hi2 : b.val < 2 ^ (htHeight (l.val - 1) - 1 - k)), lv = k + 1 →
                        htTreeLabel ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩
                          ⟨(wotsLeafOfPos l pos).tree.val * 2 ^ htHeight l.val + (wotsLeafOfPos l pos).leaf.val, htrLt⟩
                          lv b.val hlv hi1 =
                        .htH ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩
                          ⟨(wotsLeafOfPos l pos).tree.val * 2 ^ htHeight l.val + (wotsLeafOfPos l pos).leaf.val, htrLt⟩
                          ⟨k, hk⟩ ⟨b.val, hi2⟩ := by
                      rintro _ _ k hk hi1 hi2 rfl; rfl
                    exact hfn _ _ _ _ _ _ hhtSub
                  change Disclosed sd sw (.inr (htTreeLabel ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩
                      ⟨(wotsLeafOfPos l pos).tree.val * 2 ^ htHeight l.val + (wotsLeafOfPos l pos).leaf.val, htrLt⟩
                      (htHeight (l.val - 1) - 1) b.val (Nat.sub_le _ _)
                      (by rw [show htHeight (l.val - 1) - (htHeight (l.val - 1) - 1) = 1 by omega]; exact b.isLt)))
                  rw [hlbl]; right
                  refine ⟨(wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).leaf, ?_, ?_⟩
                  · have htrFin : (⟨(wotsLeafOfPos l pos).tree.val * 2 ^ htHeight l.val + (wotsLeafOfPos l pos).leaf.val, htrLt⟩ : Fin (2 ^ htTreeBits (l.val - 1))) =
                        (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).tree :=
                      Fin.ext htrEq.symm
                    rw [htrFin]; exact hprev
                  · have hlfLt := (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).leaf.isLt
                    have hlfP : (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).leaf.val <
                        2 * 2 ^ (htHeight (l.val - 1) - 2 + 1) := by
                      have hlt' : (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).leaf.val <
                          2 ^ htHeight (l.val - 1) := hlfLt
                      rwa [show htHeight (l.val - 1) = (htHeight (l.val - 1) - 2 + 1) + 1 by omega,
                        pow_succ' 2 (htHeight (l.val - 1) - 2 + 1)] at hlt'
                    have hlt2 : (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).leaf.val /
                        2 ^ (htHeight (l.val - 1) - 2 + 1) < 2 := by
                      rw [Nat.div_lt_iff_lt_mul (by positivity)]; linarith
                    have h01 : (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).leaf.val /
                        2 ^ (htHeight (l.val - 1) - 2 + 1) = 0 ∨
                        (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).leaf.val /
                        2 ^ (htHeight (l.val - 1) - 2 + 1) = 1 := by
                      generalize (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).leaf.val /
                        2 ^ (htHeight (l.val - 1) - 2 + 1) = q at hlt2 ⊢; omega
                    have hb01 : b.val = 0 ∨ b.val = 1 := by have := b.isLt; omega
                    rcases h01 with hq | hq <;> rcases hb01 with hb | hb
                    · left; dsimp only; omega
                    · right; refine ⟨by dsimp only; omega, by dsimp only; rw [hq, hb]; decide⟩
                    · right; refine ⟨by dsimp only; omega, by dsimp only; rw [hq, hb]; decide⟩
                    · left; dsimp only; omega
              obtain ⟨ctr3, cw3, hsw3, hr3, hpr3, ha03, hs13, hch3, hmk3, hquo, hcarr⟩ :=
                verifyHtLayerM_3_backward hrun bindTop gd p hpEnc carryMsg (decodeHMsgCarry_carry_lt hmsg) l2 r2' hv3 hpk
              obtain ⟨ctr2, cw2, hsw2, hr2, hpr2, ha02, hs12, hch2, hmk2⟩ :=
                verifyHtLayerM_lt3_backward hrun gd p hpEnc.1 carryMsg ⟨2, by decide⟩ (by decide) l1 r1'
                  (by rw [hpr3] at hv2; exact hv2) (hnotNone ⟨3, by decide⟩ ctr3 cw3 hsw3 ⟨0, by decide⟩)
                  (hnotNone ⟨3, by decide⟩ ctr3 cw3 hsw3 ⟨1, by decide⟩)
              obtain ⟨ctr1, cw1, hsw1, hr1, hpr1, ha01, hs11, hch1, hmk1⟩ :=
                verifyHtLayerM_lt3_backward hrun gd p hpEnc.1 carryMsg ⟨1, by decide⟩ (by decide) l0 r0'
                  (by rw [hpr2] at hv1; exact hv1) (hnotNone ⟨2, by decide⟩ ctr2 cw2 hsw2 ⟨0, by decide⟩)
                  (hnotNone ⟨2, by decide⟩ ctr2 cw2 hsw2 ⟨1, by decide⟩)
              obtain ⟨ctr0, cw0, hsw0, hr0, hpr0, ha00, hs10, hch0, hmk0⟩ :=
                verifyHtLayerM_lt3_backward hrun gd p hpEnc.1 carryMsg ⟨0, by decide⟩ (by decide) bgsP.1 bgsP.2
                  (by rw [hpr1] at hv0; exact hv0) (hnotNone ⟨1, by decide⟩ ctr1 cw1 hsw1 ⟨0, by decide⟩)
                  (hnotNone ⟨1, by decide⟩ ctr1 cw1 hsw1 ⟨1, by decide⟩)
              obtain ⟨hbgsS1, hbgsCh, hbgsMk, hcov⟩ :=
                bgsVerifyFtsM_backward hrun gd p (by rw [← hbgsP_def]; exact hpr0)
                  (hnotNone ⟨0, by decide⟩ ctr0 cw0 hsw0 ⟨0, by decide⟩)
                  (hnotNone ⟨0, by decide⟩ ctr0 cw0 hsw0 ⟨1, by decide⟩)
              have hmsgTgt : decodeHMsgTarget (l3CarryWith v (some (a.spine (.ofVals v))))
                  (h (wireHMsg p.r msg)) = some gd :=
                (decodeHMsgTarget_some_iff _ _ _).mpr (by rw [← hcarr]; exact hmsg)
              let ctrs : Fin D_LAYERS → Nat := ![ctr0, ctr1, ctr2, ctr3]
              let cws : Fin D_LAYERS → WotsDigits := ![cw0, cw1, cw2, cw3]
              have hpEq : p = (canonicalParsedSig v gd cws p.r ctrs (some (a.spine (.ofVals v)))).clearTopByte :=
                parsedSig_eq_canonical rfl
                  (fun l => by rcases l with ⟨lv, hlv⟩; unfold D_LAYERS at hlv; have : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 := by omega
                               rcases this with rfl | rfl | rfl | rfl; exact hr0; exact hr1; exact hr2; exact hr3)
                  hquo
                  (fun l => by rcases l with ⟨lv, hlv⟩; unfold D_LAYERS at hlv; have : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 := by omega
                               rcases this with rfl | rfl | rfl | rfl; exact ha00; exact ha01; exact ha02; exact ha03)
                  hbgsS1
                  (fun l => by rcases l with ⟨lv, hlv⟩; unfold D_LAYERS at hlv; have : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 := by omega
                               rcases this with rfl | rfl | rfl | rfl; exact hs10; exact hs11; exact hs12; exact hs13)
                  hbgsCh
                  (fun l => by rcases l with ⟨lv, hlv⟩; unfold D_LAYERS at hlv; have : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 := by omega
                               rcases this with rfl | rfl | rfl | rfl; exact hch0; exact hch1; exact hch2; exact hch3)
                  hbgsMk
                  (fun l => by rcases l with ⟨lv, hlv⟩; unfold D_LAYERS at hlv; have : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 := by omega
                               rcases this with rfl | rfl | rfl | rfl; exact hmk0; exact hmk1; exact hmk2; exact hmk3)
              refine ⟨p, gd, ctrs, cws, rfl, hmsgTgt, hcov, ?_, hpEq, ?_⟩
              · intro l; rcases l with ⟨lv, hlv⟩; unfold D_LAYERS at hlv; have : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 := by omega
                rcases this with rfl | rfl | rfl | rfl; exact hsw0; exact hsw1; exact hsw2; exact hsw3
              · exact (encodeCompactSig_decodeCompactSig hdec).symm.trans
                    ((congrArg encodeCompactSig hpEq).trans (encodeCompact_clear _))

/-! ### 3. `queriedOn`, `not_matchesSite_xor`, `decodeHWotsTarget_allOnes`, `no_forgery_when_good` -/

/-- The list of oracle queries `p` makes when run against `h`. -/
def queriedOn {α : Type} (h : Hash) (p : OracleComp HashSpec α) : List Query :=
  OracleComp.construct (fun _ => []) (fun q _ next => q :: next (h q)) p

theorem evalWithAnswerFn_congr_queriedOn {α : Type} {h1 h2 : Hash} (p : OracleComp HashSpec α)
    (hag : ∀ q ∈ queriedOn h1 p, h1 q = h2 q) :
    evalWithAnswerFn h1 p = evalWithAnswerFn h2 p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    have hq : h1 q = h2 q := hag q List.mem_cons_self
    change evalWithAnswerFn h1 (k (h1 q)) = evalWithAnswerFn h2 (k (h2 q))
    rw [← hq]
    exact ih (h1 q) (fun q' hq' => hag q' (List.mem_cons_of_mem q hq'))

private theorem toNat_mod_two_siteRed (s : Site) (x : BitVec 256) :
    (siteRed s x).toNat % 2 = x.toNat % 2 := by
  have hs : ∀ y : BitVec 256, (step1NodeOf y).toNat % 2 = y.toNat % 2 := by
    intro y; rw [step1NodeOf_toNat]; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega
  have hc : ∀ y : BitVec 256, (chainNodeOf y).toNat % 2 = y.toNat % 2 := by
    intro y; rw [chainNodeOf_toNat]; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega
  have hm : ∀ y : BitVec 256, (merkleNodeOf y).toNat % 2 = y.toNat % 2 := by
    intro y; rw [merkleNodeOf_toNat]; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega
  cases s with
  | bgsLeaf11 _ _ _ st => simp only [siteRed]; split_ifs; exact hs x; exact hc x
  | bgsLeafGL => exact hc x
  | bgsEdge => exact hc x
  | bgsNode _ _ _ _ _ => simp only [siteRed]; split_ifs; exact hm x; exact hc x
  | bgsMerkle => exact hm x
  | htF _ _ _ _ st => simp only [siteRed]; split_ifs; exact hs x; exact hc x
  | htLeaf => exact hm x
  | htH => exact hm x

private theorem toNat_xor_one_mod_two (x : BitVec 256) : (x ^^^ 1#256).toNat % 2 ≠ x.toNat % 2 := by
  have h0 : (x ^^^ 1#256).getLsbD 0 = !(x.getLsbD 0) := by simp
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat] at h0
  simp only [Nat.testBit_zero] at h0
  intro h; rw [h] at h0; cases (decide (x.toNat % 2 = 1)) <;> simp_all

theorem not_matchesSite_xor (v : CircuitVals) (s : Site) : ¬ matchesSite v s (v.av s ^^^ 1#256) := by
  unfold matchesSite
  have hp : ∀ y : BitVec 256, (pkRootOf y).toNat % 2 = y.toNat % 2 := by
    intro y; simp [pkRootOf, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  split_ifs with htop
  · subst htop; intro h
    apply toNat_xor_one_mod_two (v.av topRootSite)
    rw [← hp, ← hp (v.av topRootSite), h]
  · intro h
    apply toNat_xor_one_mod_two (v.av s)
    rw [← toNat_mod_two_siteRed s, ← toNat_mod_two_siteRed s (v.av s), h]

theorem decodeHWotsTarget_allOnes (l c : Nat) :
    decodeHWotsTarget l c (BitVec.allOnes 256) = none := by
  unfold decodeHWotsTarget decodeHWotsCarry; dsimp only
  have hall : hWotsX144 (BitVec.allOnes 256) = 2 ^ 144 - 1 := by
    unfold hWotsX144; simp [BitVec.extractLsb']
  have hcap := wots_x144_cap l
  rw [hall, if_neg (by omega)]

theorem trial_index_unique {h : Hash} {v : CircuitVals} {r0 : RVal} {msg : Message} {i j : Nat}
    {gi gj : GoodDigest} {sp : Option L3Spine}
    (hri : ∀ k < i, TrialRejected h v r0 msg k sp)
    (hdi : decodeHMsgTarget (l3CarryWith v sp) (h (wireHMsg (rAt r0 i) msg)) = some gi)
    (hai : ∀ l : Fin D_LAYERS, (honestWotsSearch h v (wotsLeafOfPos l (htPosToFin gi.htPos))).isSome)
    (hrj : ∀ k < j, TrialRejected h v r0 msg k sp)
    (hdj : decodeHMsgTarget (l3CarryWith v sp) (h (wireHMsg (rAt r0 j) msg)) = some gj)
    (haj : ∀ l : Fin D_LAYERS, (honestWotsSearch h v (wotsLeafOfPos l (htPosToFin gj.htPos))).isSome) :
    i = j := by
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · obtain ⟨l, hl⟩ := hrj i hlt gi hdi
    have := hai l; rw [hl] at this; cases this
  · exact heq
  · obtain ⟨l, hl⟩ := hri j hgt gj hdj
    have := haj l; rw [hl] at this; cases this

/-- **No forgery on good runs (`M167_2832`)**. -/
theorem no_forgery_when_good {h_real : Hash} {sk : SecretKey} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {log : SigningLog M167Sizes} {msg : Message} {sig : CompactSig} {rec : TopRecord} {a : TopTrial}
    (hag : AgreesOnSearch h_real (skSeedOf sk) v rec) (win : rec.outcome = .found a)
    (hcons : SignedConsistent sd sw)
    (hswReal : ∀ w ctr0 cw0, sw w = some (ctr0, cw0) → honestWotsSearch h_real v w = some (ctr0, cw0))
    (hver : evalWithAnswerFn h_real (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) = true)
    (Q_ver : Query → Prop)
    (hQver : ∀ q ∈ queriedOn h_real (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig), Q_ver q)
    (hCirc : ∀ q s xs, Q_ver q → frame q = some (s, xs) →
      matchesOpeningSite v a s (h_real q) →
      xs = (parents s).map (openingLabel v (some (a.spine (.ofVals v)))) ∧ ∀ u ∈ parents s, Disclosed sd sw u)
    (hWots : ∀ q w c lt rt ctr0 cw0, Q_ver q → wotsFrame q = some (w, c, lt, rt) →
      sw w = some (ctr0, cw0) → decodeHWotsTarget w.l.val (auth0CarryOf v w) (h_real q) = some cw0 →
      c = ctr0 % 2 ^ 24 ∧ (lt, rt) = honestMsgPair v w)
    (hMsg : ∀ q r m gd, Q_ver q → hMsgFrame q = some (r, m) →
      decodeHMsgTarget (l3CarryWith v (some (a.spine (.ofVals v)))) (h_real q) = some gd → bgsCoveredList (histAt sd gd.posNat) gd.bgs →
      ∃ sig', log.Contains m sig' ∧ evalWithAnswerFn h_real (signIdealPlain sk m) = some sig' ∧
        ∃ (i : Nat) (gd' : GoodDigest),
          (∀ k < i, TrialRejected h_real v (rOfAns (h_real (wirePrfMsg (skPrfOf sk) m))) m k (some (a.spine (.ofVals v)))) ∧
          decodeHMsgTarget (l3CarryWith v (some (a.spine (.ofVals v)))) (h_real (wireHMsg (rAt (rOfAns (h_real (wirePrfMsg (skPrfOf sk) m))) i) m)) = some gd' ∧
          (∀ l : Fin D_LAYERS,
            (honestWotsSearch h_real v (wotsLeafOfPos l (htPosToFin gd'.htPos))).isSome) ∧
          r = rAt (rOfAns (h_real (wirePrfMsg (skPrfOf sk) m))) i) :
    log.Contains msg sig := by
  classical
  let h_ver : Hash := fun q =>
    if Q_ver q then h_real q
    else match frame q with
      | some (s, _) => a.authRaw v s ^^^ 1#256
      | none => BitVec.allOnes 256
  have hcongr : evalWithAnswerFn h_real (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) =
      evalWithAnswerFn h_ver (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) := by
    apply evalWithAnswerFn_congr_queriedOn
    intro q hq; simp [h_ver, hQver q hq]
  have hver' : evalWithAnswerFn h_ver (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) = true :=
    hcongr.symm.trans hver
  have top : OpeningBinding h_ver v sd sw a := by
    intro q s xs hfr hm
    by_cases hq : Q_ver q
    · simp only [h_ver, hq, if_true] at hm
      exact hCirc q s xs hq hfr hm
    · simp only [h_ver, hq, if_false, hfr] at hm
      let bindingVals : CircuitVals := ⟨v.sv, a.authRaw v⟩
      have nope := SecCircuit.not_matchesSite_xor bindingVals s
      exact False.elim (nope (show matchesSite bindingVals s (bindingVals.av s ^^^ 1#256) from
        (show matchesOpeningSite v a s (a.authRaw v s ^^^ 1#256) from hm)))
  have hrun : GoodVerificationRun h_ver v sd sw := {
    circuitBind := by
      intro q s xs basic hfr hm
      obtain ⟨he, hd⟩ := top q s xs hfr ((ordinary_match v a s basic _).mpr hm)
      exact ⟨he.trans (ordinary_parent_values v _ s basic), hd⟩
    wotsBind := by
      intro w ctr lt rt ctr0 cw0 hsw hdec
      set q := wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt
      by_cases hq : Q_ver q
      · simp only [h_ver, hq, ↓reduceIte] at hdec
        have hRes := hWots q w (ctr % 2 ^ 24) lt rt ctr0 cw0 hq (wotsFrame_wireHWots w ctr lt rt) hsw hdec
        have hsr := hswReal w ctr0 cw0 hsw
        unfold honestWotsSearch at hsr
        obtain ⟨_, hctr0Lt, _⟩ := evalWithAnswerFn_searchLoop_some h_real _ _ (htMaxCtr w.l.val) 0 (ctr0, cw0) hsr
        have hc24 : ctr0 < 2 ^ 24 := by
          rw [Nat.zero_add] at hctr0Lt
          exact lt_trans hctr0Lt (htMaxCtr_lt_pow24 w.l.val)
        exact ⟨hRes.1.trans (Nat.mod_eq_of_lt hc24), hRes.2⟩
      · exfalso
        have hfrNone : frame q = none := by
          cases hf : frame q with
          | none => rfl
          | some res =>
            have h0 := queryTag_eq_zero_of_frame hf
            have h4 := queryTag_wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt
            rw [h0] at h4; simp [TAG_CIRCUIT, TAG_H_WOTS] at h4
        simp only [h_ver, hq, ↓reduceIte, hfrNone, decodeHWotsTarget_allOnes] at hdec
        cases hdec
    signedWotsValid := hcons.validWots
  }
  obtain ⟨p, gd, ctrs, cws, hdecSig, hdecMsg, hcov, hswAll, _, hsigEq⟩ :=
    localize_forgery hrun top hcons hver'
  have hqMsgMem : wireHMsg p.r msg ∈
      queriedOn h_real (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) := by
    unfold verifyIdeal; simp only [hdecSig, queriedOn, hQuery]
    exact List.mem_cons_self
  have hqMsg : Q_ver (wireHMsg p.r msg) := hQver _ hqMsgMem
  have hdecMsgReal : decodeHMsgTarget (l3CarryWith v (some (a.spine (.ofVals v)))) (h_real (wireHMsg p.r msg)) = some gd := by
    simpa only [h_ver, hqMsg, ↓reduceIte] using hdecMsg
  obtain ⟨sig', hLog', hSign', i, gd', hrej, hdec', hacc, hrEq⟩ :=
    hMsg _ p.r msg gd hqMsg (hMsgFrame_wireHMsg p.r msg) hdecMsgReal hcov
  obtain ⟨i', gd'', ctrs', cws', _, hrej', hdec'', hS', hsigEq'⟩ := eval_signIdealPlain_honest hag win hSign'
  have hacc' : ∀ l : Fin D_LAYERS,
      (honestWotsSearch h_real v (wotsLeafOfPos l (htPosToFin gd''.htPos))).isSome := by
    intro l; rw [hS' l]; rfl
  have hii : i = i' := trial_index_unique hrej hdec' hacc hrej' hdec'' hacc'
  subst hii
  have hgd' : gd' = gd'' := by rw [hdec'] at hdec''; exact Option.some.inj hdec''
  subst hgd'
  have hgdEq : gd = gd' := by
    rw [hrEq] at hdecMsgReal; rw [hdecMsgReal] at hdec'; exact Option.some.inj hdec'
  subst hgdEq
  have hctrsEq : ctrs = ctrs' ∧ cws = cws' := by
    have hpt : ∀ l : Fin D_LAYERS, ctrs l = ctrs' l ∧ cws l = cws' l := by
      intro l
      have h1 := hswReal (wotsLeafOfPos l (htPosToFin gd.htPos)) (ctrs l) (cws l) (hswAll l)
      have h2 := hS' l
      rw [h1] at h2; injection h2 with hp; exact Prod.mk.inj hp
    exact ⟨funext fun l => (hpt l).1, funext fun l => (hpt l).2⟩
  rcases hctrsEq with ⟨rfl, rfl⟩
  have hsigSame : sig = sig' := by rw [hsigEq, hsigEq', hrEq]
  rwa [hsigSame]

end ShrincsGolfCandidate.M167_2832.SecExtract
