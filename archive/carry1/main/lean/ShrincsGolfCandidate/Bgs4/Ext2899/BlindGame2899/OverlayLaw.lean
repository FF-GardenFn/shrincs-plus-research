import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.Overlay

/-!
# `S = 2,899 B` blind game, §4c (part 2): four-layer peeling proof of `fullOverlay_law`
(`BlindGame2899/OverlayLaw.lean`)

Derived from the accepted 2,881-byte leader's file of the same path; the carried layer `layer4` follows the earlier
accepted family's `OverlayLaw.lean` (both from the organizer's Apache 2.0 repository). Carry1: `layer4` takes the
target function `carry` (instantiated with `topDigitV ⟨sv, av⟩`, fixed while layer 4 is peeled, like `pr`), runs the
target decoder `decodeTargetC w.l (carry w)` over the shifted prefix `carryShift w.l (carry w) ∘ wotsRaw w`, and
`peel_layer4` absorbs the shift with `sampleVec_map_equiv`; `fullOverlay_law` keeps its statement.

EXT-13 port of Wave D's peeling proof. The only structural change: the `H_wots` layer `layer4` is parameterized
by the planted input-pair function `pr : WotsLeaf → Node × Node` (instantiated with EXT-8's
`honestMsgPair ⟨sv, av⟩`) instead of Wave D's `av ∘ honestMsgSite`. It is fixed while layer 4 is peeled, exactly as
Wave D's root was.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899
open ShrincsGolfCandidate.Carry1 (carryShift decodeTargetC htDigitRadix)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome overlaySearchAux patchAt

/-! #### 4c (cont.). Four-Layer Peeling Proof of `fullOverlay_law` -/

private def layer0 (D : Finset Query) (sv : Seed → BitVec 128) (av : Site → BitVec 256)
    (L : List Site) (g : D → BitVec 256) : D → BitVec 256 :=
  match L with
  | [] => g
  | s :: rest =>
      let g0 := layer0 D sv av rest g
      let cq := canonicalQuery ⟨sv, av⟩ s
      if hq : cq ∈ D then Function.update g0 ⟨cq, hq⟩ (av s) else g0

private def layer2 (D : Finset Query) (skPrf : BitVec 128)
    (prfMsg : Message → BitVec 256) (L : List Message) (g : D → BitVec 256) : D → BitVec 256 :=
  match L with
  | [] => g
  | msg :: rest =>
      let g2 := layer2 D skPrf prfMsg rest g
      let q := wirePrfMsg skPrf msg
      if hq : q ∈ D then Function.update g2 ⟨q, hq⟩ (prfMsg msg) else g2

private def layer4 (mWots : Nat) (D : Finset Query) (pr : WotsLeaf → Node × Node)
    (carry : WotsLeaf → Nat)
    (wotsRaw : WotsLeaf → Fin mWots → BitVec 256) (L : List WotsLeaf) (g : D → BitVec 256) :
    D → BitVec 256 :=
  match L with
  | [] => g
  | w :: rest =>
      overlaySearchAux (decodeTargetC w.l.val (carry w))
        (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (pr w).1 (pr w).2)
        D (htSearchCap mWots w.l.val) 0
        (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val)
          (fun c => carryShift w.l.val (carry w) (wotsRaw w c)))
        (layer4 mWots D pr carry wotsRaw rest g)

private theorem wireHWots_inj_on_fuel {mWots k : Nat} (hmWots : mWots ≤ 2 ^ 24) (hk : k ≤ mWots)
    (w : WotsLeaf) (lt rt : Node)
    (i j : Fin k)
    (heq : wireHWots w.l.val w.tree.val w.leaf.val (0 + i.val) lt rt =
           wireHWots w.l.val w.tree.val w.leaf.val (0 + j.val) lt rt) : i = j := by
  simp only [Nat.zero_add] at heq
  have hi : i.val < 2 ^ 24 := lt_of_lt_of_le (lt_of_lt_of_le i.isLt hk) hmWots
  have hj : j.val < 2 ^ 24 := lt_of_lt_of_le (lt_of_lt_of_le j.isLt hk) hmWots
  have htr : w.tree.val < 2 ^ 64 :=
    lt_of_lt_of_le w.tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_28 w.l.val) (by decide)))
  have hlf : w.leaf.val < 4096 :=
    lt_of_lt_of_le w.leaf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten w.l.val)) (by decide))
  have hl : w.l.val < 16 := lt_trans w.l.isLt (by decide)
  exact Fin.ext (wireHWots_inj hl hl htr htr hlf hlf hi hj heq).2.2.2.1

private theorem layer4_apply_eq {mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (D : Finset Query) (pr : WotsLeaf → Node × Node) (carry : WotsLeaf → Nat)
    (wotsRaw : WotsLeaf → Fin mWots → BitVec 256) (L : List WotsLeaf) (g : D → BitVec 256) (q : D) :
    layer4 mWots D pr carry wotsRaw L g q =
      match wotsFrame q.val with
      | some (w, c, lt, rt) =>
          letI := Classical.propDecidable
          if h : w ∈ L ∧ (lt, rt) = pr w ∧
              inSearchPrefix (decodeTargetC w.l.val (carry w)) (htSearchCap mWots w.l.val)
                (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val)
                  (fun i => carryShift w.l.val (carry w) (wotsRaw w i))) c then
            carryShift w.l.val (carry w) (wotsRaw w ⟨c, lt_of_lt_of_le h.2.2.1 (htSearchCap_le mWots w.l.val)⟩)
          else g q
      | none => g q := by
  classical
  induction L with
  | nil =>
    unfold layer4
    cases wotsFrame q.val <;> simp
  | cons w rest ih =>
    unfold layer4
    let kw := htSearchCap mWots w.l.val
    have hkw : kw ≤ mWots := htSearchCap_le mWots w.l.val
    let rawW : Fin kw → BitVec 256 := vecPrefix kw hkw (fun i => carryShift w.l.val (carry w) (wotsRaw w i))
    rw [overlaySearchAux_apply_eq (decodeTargetC w.l.val (carry w)) _ D kw 0
      rawW _ (wireHWots_inj_on_fuel hmWots hkw w _ _) q]
    cases hw : wotsFrame q.val with
    | none =>
      have hnot : ¬ ∃ c : Fin kw, inSearchPrefix (decodeTargetC w.l.val (carry w)) kw rawW c.val ∧
          q.val = wireHWots w.l.val w.tree.val w.leaf.val (0 + c.val) (pr w).1 (pr w).2 := by
        rintro ⟨c, _, heq⟩
        simp only [Nat.zero_add] at heq
        rw [heq, wotsFrame_wireHWots w] at hw
        cases hw
      rw [dif_neg hnot, ih, hw]
    | some p =>
      rcases p with ⟨w', c', lt', rt'⟩
      dsimp only
      by_cases hhit : w' = w ∧ (lt', rt') = pr w ∧
          inSearchPrefix (decodeTargetC w.l.val (carry w)) kw rawW c'
      · rcases hhit with ⟨rfl, hpair, hcPref⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        have hqEq : q.val = wireHWots w'.l.val w'.tree.val w'.leaf.val c' (pr w').1 (pr w').2 :=
          (wireHWots_of_wotsFrame hw).1
        have hex : ∃ c : Fin kw, inSearchPrefix (decodeTargetC w'.l.val (carry w')) kw rawW c.val ∧
            q.val = wireHWots w'.l.val w'.tree.val w'.leaf.val (0 + c.val) (pr w').1 (pr w').2 :=
          ⟨⟨c', hcPref.1⟩, hcPref, by simpa using hqEq⟩
        rw [dif_pos hex, dif_pos ⟨List.mem_cons_self, rfl, hcPref⟩]
        have hch : Classical.choose hex = ⟨c', hcPref.1⟩ :=
          wireHWots_inj_on_fuel hmWots hkw w' _ _ _ _ ((Classical.choose_spec hex).2.symm.trans (by simpa using hqEq))
        rw [hch]; rfl
      · have hnot : ¬ ∃ c : Fin kw, inSearchPrefix (decodeTargetC w.l.val (carry w)) kw rawW c.val ∧
            q.val = wireHWots w.l.val w.tree.val w.leaf.val (0 + c.val) (pr w).1 (pr w).2 := by
          rintro ⟨c, hcPref, heq⟩
          simp only [Nat.zero_add] at heq
          have hc24 : c.val < 2 ^ 24 := lt_of_lt_of_le (lt_of_lt_of_le c.isLt hkw) hmWots
          rw [heq, wotsFrame_wireHWots w, Nat.mod_eq_of_lt hc24] at hw
          injection hw with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
          rcases Prod.mk.inj hp2 with ⟨rfl, hp3⟩
          rcases Prod.mk.inj hp3 with ⟨rfl, rfl⟩
          exact hhit ⟨rfl, rfl, hcPref⟩
        rw [dif_neg hnot, ih, hw]; dsimp only
        by_cases hrest : w' ∈ rest ∧ (lt', rt') = pr w' ∧
            inSearchPrefix (decodeTargetC w'.l.val (carry w')) (htSearchCap mWots w'.l.val)
              (vecPrefix (htSearchCap mWots w'.l.val) (htSearchCap_le mWots w'.l.val)
                (fun i => carryShift w'.l.val (carry w') (wotsRaw w' i))) c'
        · rw [dif_pos hrest, dif_pos ⟨List.mem_cons_of_mem w hrest.1, hrest.2⟩]
        · have hnot' : ¬ (w' ∈ w :: rest ∧ (lt', rt') = pr w' ∧
              inSearchPrefix (decodeTargetC w'.l.val (carry w')) (htSearchCap mWots w'.l.val)
                (vecPrefix (htSearchCap mWots w'.l.val) (htSearchCap_le mWots w'.l.val)
                  (fun i => carryShift w'.l.val (carry w') (wotsRaw w' i))) c') := by
            rintro ⟨hwm, hnd, hcp⟩
            rcases List.mem_cons.mp hwm with rfl | hwr
            · exact hhit ⟨rfl, hnd, hcp⟩
            · exact hrest ⟨hwr, hnd, hcp⟩
          rw [dif_neg hrest, dif_neg hnot']

private theorem layer2_apply_eq (D : Finset Query) (skPrf : BitVec 128)
    (prfMsg : Message → BitVec 256) (L : List Message) (g : D → BitVec 256) (q : D) :
    layer2 D skPrf prfMsg L g q =
      match prfMsgFrame skPrf q.val with
      | some msg => if msg ∈ L then prfMsg msg else g q
      | none => g q := by
  induction L with
  | nil =>
    unfold layer2
    cases prfMsgFrame skPrf q.val <;> simp
  | cons msg rest ih =>
    unfold layer2; dsimp only
    by_cases hq : q.val = wirePrfMsg skPrf msg
    · have hmem : wirePrfMsg skPrf msg ∈ D := hq ▸ q.property
      have hqSub : q = ⟨wirePrfMsg skPrf msg, hmem⟩ := Subtype.ext hq
      have h1 : prfMsgFrame skPrf q.val = some msg := by rw [hq, prfMsgFrame_wirePrfMsg]
      rw [dif_pos hmem, h1]; dsimp only; rw [if_pos List.mem_cons_self, hqSub, Function.update_self]
    · have hupd : (if h : wirePrfMsg skPrf msg ∈ D then
          Function.update (layer2 D skPrf prfMsg rest g) ⟨wirePrfMsg skPrf msg, h⟩ (prfMsg msg)
          else layer2 D skPrf prfMsg rest g) q = layer2 D skPrf prfMsg rest g q := by
        by_cases hmem : wirePrfMsg skPrf msg ∈ D
        · rw [dif_pos hmem]
          exact Function.update_of_ne (fun he : q = ⟨wirePrfMsg skPrf msg, hmem⟩ => hq (congrArg Subtype.val he)) _ _
        · rw [dif_neg hmem]
      rw [hupd, ih]
      cases hp : prfMsgFrame skPrf q.val with
      | none => rfl
      | some msg' =>
        have hne : msg' ≠ msg := fun heq => by
          subst heq; exact hq (wirePrfMsg_of_prfMsgFrame hp)
        simp [hne]

private theorem layer0_apply_eq (D : Finset Query) (sv : Seed → BitVec 128) (av : Site → BitVec 256)
    (L : List Site) (g : D → BitVec 256) (q : D) :
    layer0 D sv av L g q =
      match frame q.val with
      | some (s, xs) =>
          if s ∈ L ∧ xs = (parents s).map (labelNode ⟨sv, av⟩) then av s else g q
      | none => g q := by
  induction L with
  | nil =>
    unfold layer0
    cases frame q.val <;> simp
  | cons s rest ih =>
    unfold layer0; dsimp only
    by_cases hq : q.val = canonicalQuery ⟨sv, av⟩ s
    · have hmem : canonicalQuery ⟨sv, av⟩ s ∈ D := hq ▸ q.property
      have hqSub : q = ⟨canonicalQuery ⟨sv, av⟩ s, hmem⟩ := Subtype.ext hq
      have hfr : frame q.val = some (s, (parents s).map (labelNode ⟨sv, av⟩)) := by
        rw [hq]; exact frame_siteQuery s _ (List.length_map _)
      rw [dif_pos hmem, hfr]; dsimp only; rw [if_pos ⟨List.mem_cons_self, rfl⟩, hqSub, Function.update_self]
    · have hupd : (if h : canonicalQuery ⟨sv, av⟩ s ∈ D then
          Function.update (layer0 D sv av rest g) ⟨canonicalQuery ⟨sv, av⟩ s, h⟩ (av s)
          else layer0 D sv av rest g) q = layer0 D sv av rest g q := by
        by_cases hmem : canonicalQuery ⟨sv, av⟩ s ∈ D
        · rw [dif_pos hmem]
          exact Function.update_of_ne (fun he : q = ⟨canonicalQuery ⟨sv, av⟩ s, hmem⟩ => hq (congrArg Subtype.val he)) _ _
        · rw [dif_neg hmem]
      rw [hupd, ih]
      cases hfr : frame q.val with
      | none => rfl
      | some p =>
        rcases p with ⟨s', xs'⟩
        by_cases heq : s' = s ∧ xs' = (parents s).map (labelNode ⟨sv, av⟩)
        · rcases heq with ⟨rfl, rfl⟩
          exact absurd (siteQuery_of_frame hfr).1 hq
        · have hiff : (s' ∈ s :: rest ∧ xs' = (parents s').map (labelNode ⟨sv, av⟩)) ↔
              (s' ∈ rest ∧ xs' = (parents s').map (labelNode ⟨sv, av⟩)) := by
            constructor
            · rintro ⟨hmem, hxs⟩
              rcases List.mem_cons.mp hmem with rfl | hr
              · exact absurd ⟨rfl, hxs⟩ heq
              · exact ⟨hr, hxs⟩
            · rintro ⟨hr, hxs⟩; exact ⟨List.mem_cons_of_mem s hr, hxs⟩
          simp only [hiff]

private def layer1 (D : Finset Query) (skSeed : BitVec 128) (sv : Seed → BitVec 128)
    (Q1 : List Query) (g : D → BitVec 256) : D → BitVec 256 :=
  match Q1 with
  | [] => g
  | q :: rest =>
      let g1 := layer1 D skSeed sv rest g
      if hq : q ∈ D then
        match prfFrame skSeed q with
        | some (s0, some s1) => Function.update g1 ⟨q, hq⟩ (combinePrfAns (sv s0) (sv s1))
        | some (s0, none) => Function.update g1 ⟨q, hq⟩ (combinePrfAns (sv s0) ((g1 ⟨q, hq⟩).extractLsb' 128 128))
        | none => g1
      else g1

private theorem layer1_apply_eq (D : Finset Query) (skSeed : BitVec 128) (sv : Seed → BitVec 128)
    (Q1 : List Query) (hnd : Q1.Nodup) (g : D → BitVec 256) (q : D) :
    layer1 D skSeed sv Q1 g q =
      if q.val ∈ Q1 then
        match prfFrame skSeed q.val with
        | some (s0, some s1) => combinePrfAns (sv s0) (sv s1)
        | some (s0, none) => combinePrfAns (sv s0) ((g q).extractLsb' 128 128)
        | none => g q
      else g q := by
  induction Q1 with
  | nil => simp [layer1]
  | cons q0 rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hq0Not, hndRest⟩
    unfold layer1; dsimp only
    by_cases heq : q.val = q0
    · have hmem : q0 ∈ D := heq ▸ q.property
      have hqSub : q = ⟨q0, hmem⟩ := Subtype.ext heq
      have hrestVal : layer1 D skSeed sv rest g q = g q := by
        rw [ih hndRest, if_neg (by rwa [heq])]
      rw [dif_pos hmem, if_pos (by rw [heq]; exact List.mem_cons_self)]
      cases hp : prfFrame skSeed q0 with
      | none =>
        rw [heq, hp]; exact hrestVal
      | some p =>
        rcases p with ⟨s0, os1⟩
        cases os1 with
        | none =>
          dsimp only
          have hpq : prfFrame skSeed q.val = some (s0, none) := by rw [heq, hp]
          rw [hpq]; dsimp only
          rw [hqSub, Function.update_self]
          have hrv : layer1 D skSeed sv rest g ⟨q0, hmem⟩ = g ⟨q0, hmem⟩ := by rwa [← hqSub]
          rw [hrv]
        | some s1 =>
          dsimp only
          have hpq : prfFrame skSeed q.val = some (s0, some s1) := by rw [heq, hp]
          rw [hpq]; dsimp only
          rw [hqSub, Function.update_self]
    · have hstep : (if hq : q0 ∈ D then
          match prfFrame skSeed q0 with
          | some (s0, some s1) => Function.update (layer1 D skSeed sv rest g) ⟨q0, hq⟩ (combinePrfAns (sv s0) (sv s1))
          | some (s0, none) => Function.update (layer1 D skSeed sv rest g) ⟨q0, hq⟩
              (combinePrfAns (sv s0) ((layer1 D skSeed sv rest g ⟨q0, hq⟩).extractLsb' 128 128))
          | none => layer1 D skSeed sv rest g
          else layer1 D skSeed sv rest g) q = layer1 D skSeed sv rest g q := by
        by_cases hmem : q0 ∈ D
        · rw [dif_pos hmem]
          have hqne : q ≠ ⟨q0, hmem⟩ := fun h => heq (congrArg Subtype.val h)
          cases prfFrame skSeed q0 with
          | none => rfl
          | some p => rcases p with ⟨s0, os1⟩; cases os1 <;> exact Function.update_of_ne hqne _ _
        · rw [dif_neg hmem]
      rw [hstep, ih hndRest]
      simp [heq]

private theorem layer1_of_none (D : Finset Query) (skSeed : BitVec 128) (sv : Seed → BitVec 128)
    (Q1 : List Query) (hnd : Q1.Nodup) (g : D → BitVec 256)
    {q : D} (h : prfFrame skSeed q.val = none) :
    layer1 D skSeed sv Q1 g q = g q := by
  rw [layer1_apply_eq D skSeed sv Q1 hnd, h]
  split_ifs <;> rfl

private theorem prfFrame_seeds_ne {skSeed : BitVec 128} {q : Query} {s0 s1 : Seed}
    (hf : prfFrame skSeed q = some (s0, some s1)) : s0 ≠ s1 := by
  unfold prfFrame prfFrameFromFields at hf
  dsimp only at hf
  split_ifs at hf
  · injection hf with hp; rcases Prod.mk.inj hp with ⟨rfl, hs1⟩
    injection hs1 with h1; subst h1
    intro heq; injection heq with _ _ _ hlf; have := congrArg Fin.val hlf; dsimp only at this; omega
  · injection hf with hp; rcases Prod.mk.inj hp with ⟨rfl, hs1⟩
    injection hs1 with h1; subst h1
    intro heq; injection heq with _ _ _ hci; have := congrArg Fin.val hci; dsimp only at this; omega
  · injection hf with hp; cases (Prod.mk.inj hp).2

private theorem peel_layer1 {α : Type} (D : Finset Query) (skSeed : BitVec 128) :
    ∀ (Q1 : List Query) (_hQnd : Q1.Nodup) (L : List Seed) (_hLnd : L.Nodup)
      (_hsub : ∀ q ∈ Q1, q ∈ D ∧
        ∀ s0 os1, prfFrame skSeed q = some (s0, os1) → s0 ∈ L ∧ ∀ s1, os1 = some s1 → s1 ∈ L)
      (k : (D → BitVec 256) → ProbComp α),
      𝒮[sampleFn L 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv =>
        tableDraw D >>= fun g => k (layer1 D skSeed sv Q1 g)] =
      𝒮[tableDraw D >>= k] := by
  intro Q1
  induction Q1 with
  | nil =>
    intro _ L _ _ k
    simp only [layer1]
    exact evalSPMF_bind_const_of_probFailure_zero (sampleFn L 0 ($ᵗ BitVec 128)) (probFailure_sampleFn _ _ _) _
  | cons q0 rest ih =>
    intro hQnd L hLnd hsub k
    rw [List.nodup_cons] at hQnd
    rcases hQnd with ⟨hq0Not, hndRest⟩
    have hq0Mem : q0 ∈ D := (hsub q0 List.mem_cons_self).1
    cases hp0 : prfFrame skSeed q0 with
    | none =>
      have hEq : ∀ (sv : Seed → BitVec 128) (g : D → BitVec 256),
          layer1 D skSeed sv (q0 :: rest) g = layer1 D skSeed sv rest g := by
        intro sv g; funext q
        rw [layer1_apply_eq D skSeed sv (q0 :: rest) (List.nodup_cons.mpr ⟨hq0Not, hndRest⟩),
            layer1_apply_eq D skSeed sv rest hndRest]
        by_cases hq : q.val = q0
        · rw [if_pos (by rw [hq]; exact List.mem_cons_self), if_neg (by rwa [hq]), hq, hp0]
        · have hiff : q.val ∈ q0 :: rest ↔ q.val ∈ rest := by simp [hq]
          simp only [hiff]
      simp_rw [hEq]
      exact ih hndRest L hLnd (fun q hq => hsub q (List.mem_cons_of_mem q0 hq)) k
    | some p0 =>
      rcases p0 with ⟨s0, os1⟩
      obtain ⟨hs0L, hs1L⟩ := (hsub q0 List.mem_cons_self).2 s0 os1 hp0
      have hdisj : ∀ q ∈ rest, ∀ s0' os1', prfFrame skSeed q = some (s0', os1') →
          s0' ≠ s0 ∧ (∀ s1', os1' = some s1' → s1' ≠ s0) ∧
          (∀ s1, os1 = some s1 → s0' ≠ s1 ∧ ∀ s1', os1' = some s1' → s1' ≠ s1) := by
        intro q hq s0' os1' hp'
        have hqne : q ≠ q0 := fun h => hq0Not (h ▸ hq)
        have h0 := (wirePrf_of_prfFrame hp0).1
        have h0' := (wirePrf_of_prfFrame hp').1
        refine ⟨fun he => hqne (h0'.trans (he ▸ h0.symm)),
                fun s1' hs1' he => hqne (((wirePrf_of_prfFrame hp').2 s1' hs1').trans (he ▸ h0.symm)),
                fun s1 hs1 => ⟨fun he => hqne (h0'.trans (he ▸ ((wirePrf_of_prfFrame hp0).2 s1 hs1).symm)),
                  fun s1' hs1' he => hqne (((wirePrf_of_prfFrame hp').2 s1' hs1').trans (he ▸ ((wirePrf_of_prfFrame hp0).2 s1 hs1).symm))⟩⟩
      cases os1 with
      | none =>
        rw [evalSPMF_bind_left (sampleFn_erase L hLnd 0 ($ᵗ BitVec 128) s0 hs0L)]
        simp only [bind_assoc, pure_bind]
        have hStep : ∀ (v0 : BitVec 128) (f : Seed → BitVec 128) (g : D → BitVec 256),
            layer1 D skSeed (Function.update f s0 v0) (q0 :: rest) g =
            layer1 D skSeed f rest
              (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 ((g ⟨q0, hq0Mem⟩).extractLsb' 128 128))) := by
          intro v0 f g; funext q
          rw [layer1_apply_eq D skSeed _ (q0 :: rest) (List.nodup_cons.mpr ⟨hq0Not, hndRest⟩),
              layer1_apply_eq D skSeed f rest hndRest]
          by_cases hq : q = ⟨q0, hq0Mem⟩
          · subst hq
            rw [if_pos List.mem_cons_self, if_neg hq0Not, hp0]; dsimp only
            rw [Function.update_self, Function.update_self]
          · have hqne : q.val ≠ q0 := fun h => hq (Subtype.ext h)
            have hupd : Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 ((g ⟨q0, hq0Mem⟩).extractLsb' 128 128)) q = g q :=
              Function.update_of_ne hq _ g
            by_cases hqr : q.val ∈ rest
            · rw [if_pos (List.mem_cons_of_mem q0 hqr), if_pos hqr, hupd]
              cases hp' : prfFrame skSeed q.val with
              | none => rfl
              | some p' =>
                rcases p' with ⟨s0', os1'⟩
                have hd := hdisj q.val hqr s0' os1' hp'
                cases os1' with
                | none => simp only [Function.update_of_ne hd.1]
                | some s1' => simp only [Function.update_of_ne hd.1, Function.update_of_ne (hd.2.1 s1' rfl)]
            · have hnot : q.val ∉ q0 :: rest := by simp [hqne, hqr]
              rw [if_neg hnot, if_neg hqr, hupd]
        simp_rw [hStep]
        rw [evalSPMF_bind_bind_swap]
        have hinner : ∀ f : Seed → BitVec 128,
            𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v0 => tableDraw D >>= fun g =>
              k (layer1 D skSeed f rest
                (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 ((g ⟨q0, hq0Mem⟩).extractLsb' 128 128))))] =
            𝒮[tableDraw D >>= fun g => k (layer1 D skSeed f rest g)] := fun f =>
          tableDraw_update_lo_absorb D q0 hq0Mem (fun g => k (layer1 D skSeed f rest g))
        rw [evalSPMF_bind_congr' _ hinner]
        refine ih hndRest (L.erase s0) (hLnd.erase s0) (fun q hq => ?_) k
        obtain ⟨hqD, hqS⟩ := hsub q (List.mem_cons_of_mem q0 hq)
        refine ⟨hqD, fun s0' os1' hp' => ?_⟩
        obtain ⟨h0L, h1L⟩ := hqS s0' os1' hp'
        have hd := hdisj q hq s0' os1' hp'
        exact ⟨(List.mem_erase_of_ne hd.1).mpr h0L, fun s1' hs1' => (List.mem_erase_of_ne (hd.2.1 s1' hs1')).mpr (h1L s1' hs1')⟩
      | some s1 =>
        have hs01 : s0 ≠ s1 := prfFrame_seeds_ne hp0
        have hs1L' : s1 ∈ L.erase s0 := (List.mem_erase_of_ne hs01.symm).mpr (hs1L s1 rfl)
        have herase2 :
            𝒮[sampleFn L 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))] =
            𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v0 =>
              ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v1 =>
              sampleFn ((L.erase s0).erase s1) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun f =>
              pure (Function.update (Function.update f s1 v1) s0 v0)] := by
          rw [sampleFn_erase L hLnd 0 _ s0 hs0L]
          apply evalSPMF_bind_congr' _; intro v0
          simpa only [bind_assoc, pure_bind] using
            evalSPMF_bind_left (sampleFn_erase (L.erase s0) (hLnd.erase s0) 0 _ s1 hs1L')
              (fun f => pure (Function.update f s0 v0))
        rw [evalSPMF_bind_left herase2]
        simp only [bind_assoc, pure_bind]
        have hStep : ∀ (v0 v1 : BitVec 128) (f : Seed → BitVec 128) (g : D → BitVec 256),
            layer1 D skSeed (Function.update (Function.update f s1 v1) s0 v0) (q0 :: rest) g =
            layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 v1)) := by
          intro v0 v1 f g; funext q
          rw [layer1_apply_eq D skSeed _ (q0 :: rest) (List.nodup_cons.mpr ⟨hq0Not, hndRest⟩),
              layer1_apply_eq D skSeed f rest hndRest]
          by_cases hq : q = ⟨q0, hq0Mem⟩
          · subst hq
            rw [if_pos List.mem_cons_self, if_neg hq0Not, hp0]; dsimp only
            rw [Function.update_self, Function.update_of_ne hs01.symm, Function.update_self, Function.update_self]
          · have hqne : q.val ≠ q0 := fun h => hq (Subtype.ext h)
            have hupd : Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 v1) q = g q :=
              Function.update_of_ne hq _ g
            by_cases hqr : q.val ∈ rest
            · rw [if_pos (List.mem_cons_of_mem q0 hqr), if_pos hqr, hupd]
              cases hp' : prfFrame skSeed q.val with
              | none => rfl
              | some p' =>
                rcases p' with ⟨s0', os1'⟩
                have hd := hdisj q.val hqr s0' os1' hp'
                cases os1' with
                | none => simp only [Function.update_of_ne hd.1, Function.update_of_ne (hd.2.2 s1 rfl).1]
                | some s1' =>
                  simp only [Function.update_of_ne hd.1, Function.update_of_ne (hd.2.2 s1 rfl).1,
                             Function.update_of_ne (hd.2.1 s1' rfl), Function.update_of_ne ((hd.2.2 s1 rfl).2 s1' rfl)]
            · have hnot : q.val ∉ q0 :: rest := by simp [hqne, hqr]
              rw [if_neg hnot, if_neg hqr, hupd]
        simp_rw [hStep]
        trans 𝒮[sampleFn ((L.erase s0).erase s1) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun f =>
            ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v0 =>
            ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v1 =>
            tableDraw D >>= fun g =>
            k (layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 v1)))]
        · trans 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v0 =>
              sampleFn ((L.erase s0).erase s1) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun f =>
              ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v1 =>
              tableDraw D >>= fun g =>
              k (layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 v1)))]
          · apply evalSPMF_bind_congr' _; intro v0
            exact evalSPMF_bind_bind_swap _ _ _
          · exact evalSPMF_bind_bind_swap _ _ _
        have hinner : ∀ f : Seed → BitVec 128,
            𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v0 =>
              ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v1 =>
              tableDraw D >>= fun g =>
              k (layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 v1)))] =
            𝒮[tableDraw D >>= fun g => k (layer1 D skSeed f rest g)] := by
          intro f
          have hcomb :
              𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v0 =>
                ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v1 =>
                tableDraw D >>= fun g =>
                k (layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 v1)))] =
              𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
                tableDraw D >>= fun g =>
                k (layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ v))] := by
            simpa only [bind_assoc, pure_bind] using
              evalSPMF_bind_left uniform_combinePrfAns
                (fun v => tableDraw D >>= fun g => k (layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ v)))
          rw [hcomb]
          exact tableDraw_update_absorb D q0 hq0Mem (fun g => k (layer1 D skSeed f rest g))
        rw [evalSPMF_bind_congr' _ hinner]
        refine ih hndRest ((L.erase s0).erase s1) ((hLnd.erase s0).erase s1) (fun q hq => ?_) k
        obtain ⟨hqD, hqS⟩ := hsub q (List.mem_cons_of_mem q0 hq)
        refine ⟨hqD, fun s0' os1' hp' => ?_⟩
        obtain ⟨h0L, h1L⟩ := hqS s0' os1' hp'
        have hd := hdisj q hq s0' os1' hp'
        exact ⟨(List.mem_erase_of_ne (hd.2.2 s1 rfl).1).mpr ((List.mem_erase_of_ne hd.1).mpr h0L),
          fun s1' hs1' => (List.mem_erase_of_ne ((hd.2.2 s1 rfl).2 s1' hs1')).mpr ((List.mem_erase_of_ne (hd.2.1 s1' hs1')).mpr (h1L s1' hs1'))⟩

private theorem layer1_congr_at (D : Finset Query) (skSeed : BitVec 128) (sv : Seed → BitVec 128)
    (Q1 : List Query) (hnd : Q1.Nodup) {g1 g2 : D → BitVec 256} {q : D} (hg : g1 q = g2 q) :
    layer1 D skSeed sv Q1 g1 q = layer1 D skSeed sv Q1 g2 q := by
  rw [layer1_apply_eq D skSeed sv Q1 hnd, layer1_apply_eq D skSeed sv Q1 hnd, hg]

private theorem peel_layer4 {α : Type} {mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (D : Finset Query) (pr : WotsLeaf → Node × Node) (carry : WotsLeaf → Nat)
    (L : List WotsLeaf) (hnd : L.Nodup) (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFn L (fun _ => 0) (sampleVec mWots) >>= fun wotsRaw =>
      tableDraw D >>= fun g => k (layer4 mWots D pr carry wotsRaw L g)] =
    𝒮[tableDraw D >>= k] := by
  induction L generalizing k with
  | nil => simp [sampleFn, layer4]
  | cons w rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hwNot, hndRest⟩
    simp only [sampleFn, layer4, bind_assoc, pure_bind]
    have hEq : ∀ (raw : Fin mWots → BitVec 256) (f : WotsLeaf → Fin mWots → BitVec 256) (g : D → BitVec 256),
        layer4 mWots D pr carry (Function.update f w raw) rest g = layer4 mWots D pr carry f rest g := by
      intro raw f g
      funext q
      rw [layer4_apply_eq hmWots, layer4_apply_eq hmWots]
      cases wotsFrame q.val with
      | none => rfl
      | some p =>
        rcases p with ⟨w', c', lt', rt'⟩
        dsimp only
        by_cases hmem : w' ∈ rest
        · have hne : w' ≠ w := fun h => hwNot (h ▸ hmem)
          have huf : Function.update f w raw w' = f w' := Function.update_of_ne hne raw f
          rw [huf]
        · simp [hmem]
    simp_rw [Function.update_self, hEq]
    rw [evalSPMF_bind_bind_swap]
    have hinner : ∀ f : WotsLeaf → Fin mWots → BitVec 256,
        𝒮[sampleVec mWots >>= fun raw => tableDraw D >>= fun g =>
          k (overlaySearchAux (decodeTargetC w.l.val (carry w))
            (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (pr w).1 (pr w).2)
            D (htSearchCap mWots w.l.val) 0
            (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val)
              (fun c => carryShift w.l.val (carry w) (raw c)))
            (layer4 mWots D pr carry f rest g))] =
        𝒮[tableDraw D >>= fun g => k (layer4 mWots D pr carry f rest g)] := by
      intro f
      let kw := htSearchCap mWots w.l.val
      have hkw : kw ≤ mWots := htSearchCap_le mWots w.l.val
      have hdrop :
          𝒮[sampleVec mWots >>= fun raw => tableDraw D >>= fun g =>
            k (overlaySearchAux (decodeTargetC w.l.val (carry w))
              (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (pr w).1 (pr w).2)
              D kw 0
              (vecPrefix kw hkw (fun c => carryShift w.l.val (carry w) (raw c)))
              (layer4 mWots D pr carry f rest g))] =
          𝒮[sampleVec mWots >>= fun raw => tableDraw D >>= fun g =>
            k (overlaySearchAux (decodeTargetC w.l.val (carry w))
              (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (pr w).1 (pr w).2)
              D kw 0 (vecPrefix kw hkw raw)
              (layer4 mWots D pr carry f rest g))] := by
        symm
        rw [← evalSPMF_bind_left (sampleVec_map_equiv (carryShift w.l.val (carry w)) mWots)]
        simp [map_eq_bind_pure_comp, bind_assoc, pure_bind]
      rw [hdrop]
      rw [sampleVec_prefix_map kw hkw (fun raw => tableDraw D >>= fun g =>
        k (overlaySearchAux (decodeTargetC w.l.val (carry w))
          (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (pr w).1 (pr w).2)
          D kw 0 raw (layer4 mWots D pr carry f rest g)))]
      have hcomm : ∀ (raw : Fin kw → BitVec 256) (g : D → BitVec 256),
          overlaySearchAux (decodeTargetC w.l.val (carry w))
            (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (pr w).1 (pr w).2)
            D kw 0 raw (layer4 mWots D pr carry f rest g) =
          layer4 mWots D pr carry f rest
            (overlaySearchAux (decodeTargetC w.l.val (carry w))
              (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (pr w).1 (pr w).2)
              D kw 0 raw g) := by
        intro raw g; funext q
        rw [overlaySearchAux_apply_eq (decodeTargetC w.l.val (carry w)) _ D kw 0 raw _ (wireHWots_inj_on_fuel hmWots hkw w _ _) q,
            layer4_apply_eq hmWots, layer4_apply_eq hmWots,
            overlaySearchAux_apply_eq (decodeTargetC w.l.val (carry w)) _ D kw 0 raw _ (wireHWots_inj_on_fuel hmWots hkw w _ _) q]
        cases hw : wotsFrame q.val with
        | none => rfl
        | some p =>
          rcases p with ⟨w', c', lt', rt'⟩
          by_cases hmem : w' ∈ rest
          · have hne : w' ≠ w := fun h => hwNot (h ▸ hmem)
            have hnot : ¬ ∃ c : Fin kw, inSearchPrefix (decodeTargetC w.l.val (carry w)) kw raw c.val ∧
                q.val = wireHWots w.l.val w.tree.val w.leaf.val (0 + c.val) (pr w).1 (pr w).2 := by
              rintro ⟨c, _, heq⟩
              simp only [Nat.zero_add] at heq
              rw [heq, wotsFrame_wireHWots w] at hw
              injection hw with hp; exact hne (Prod.mk.inj hp).1.symm
            rw [dif_neg hnot, dif_neg hnot]
          · simp only [hmem, false_and, ↓reduceDIte]
      simp_rw [hcomm]
      exact overlaySearch_law (decodeTargetC w.l.val (carry w)) _ D kw 0 (wireHWots_inj_on_fuel hmWots hkw w _ _) (fun g => k (layer4 mWots D pr carry f rest g))
    rw [evalSPMF_bind_congr' _ hinner]
    exact ih hndRest k

private theorem layer4_of_none {mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (D : Finset Query) (pr : WotsLeaf → Node × Node) (carry : WotsLeaf → Nat)
    (wotsRaw : WotsLeaf → Fin mWots → BitVec 256)
    (L : List WotsLeaf) (g : D → BitVec 256) {q : D} (h : wotsFrame q.val = none) :
    layer4 mWots D pr carry wotsRaw L g q = g q := by
  rw [layer4_apply_eq hmWots, h]

private theorem layer2_of_none (D : Finset Query) (skPrf : BitVec 128)
    (prfMsg : Message → BitVec 256) (L : List Message) (g : D → BitVec 256)
    {q : D} (h : prfMsgFrame skPrf q.val = none) :
    layer2 D skPrf prfMsg L g q = g q := by
  rw [layer2_apply_eq, h]

private theorem layer0_of_none (D : Finset Query) (sv : Seed → BitVec 128) (av : Site → BitVec 256)
    (L : List Site) (g : D → BitVec 256) {q : D} (h : frame q.val = none) :
    layer0 D sv av L g q = g q := by
  rw [layer0_apply_eq, h]

private theorem layer0_congr_at (D : Finset Query) (sv : Seed → BitVec 128) (av : Site → BitVec 256)
    (L : List Site) {g1 g2 : D → BitVec 256} {q : D} (hg : g1 q = g2 q) :
    layer0 D sv av L g1 q = layer0 D sv av L g2 q := by
  rw [layer0_apply_eq, layer0_apply_eq, hg]

private theorem layer2_congr_at (D : Finset Query) (skPrf : BitVec 128)
    (prfMsg : Message → BitVec 256) (L : List Message) {g1 g2 : D → BitVec 256} {q : D} (hg : g1 q = g2 q) :
    layer2 D skPrf prfMsg L g1 q = layer2 D skPrf prfMsg L g2 q := by
  rw [layer2_apply_eq, layer2_apply_eq, hg]

private theorem peel_layer2 {α : Type} (D : Finset Query) (skPrf : BitVec 128)
    (L : List Message) (hnd : L.Nodup) (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFn L 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun prfMsg =>
      tableDraw D >>= fun g => k (layer2 D skPrf prfMsg L g)] =
    𝒮[tableDraw D >>= k] := by
  induction L generalizing k with
  | nil => simp [sampleFn, layer2]
  | cons msg rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hmsgNot, hndRest⟩
    simp only [sampleFn, layer2, bind_assoc, pure_bind]
    have hEq : ∀ (v : BitVec 256) (f : Message → BitVec 256) (g : D → BitVec 256),
        layer2 D skPrf (Function.update f msg v) rest g = layer2 D skPrf f rest g := by
      intro v f g; funext q
      rw [layer2_apply_eq, layer2_apply_eq]
      cases prfMsgFrame skPrf q.val with
      | none => rfl
      | some msg' =>
        by_cases hmem : msg' ∈ rest
        · have hne : msg' ≠ msg := fun h => hmsgNot (h ▸ hmem)
          simp only [hmem, ↓reduceIte, Function.update_of_ne hne]
        · simp [hmem]
    simp_rw [Function.update_self, hEq]
    rw [evalSPMF_bind_bind_swap]
    have hinner : ∀ (f : Message → BitVec 256),
        𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
          tableDraw D >>= fun g =>
          k (if hq : wirePrfMsg skPrf msg ∈ D then
              Function.update (layer2 D skPrf f rest g) ⟨wirePrfMsg skPrf msg, hq⟩ v
            else layer2 D skPrf f rest g)] =
        𝒮[tableDraw D >>= fun g => k (layer2 D skPrf f rest g)] := by
      intro f
      by_cases hmem : wirePrfMsg skPrf msg ∈ D
      · simp only [hmem, ↓reduceDIte]
        have hcomm : ∀ (v : BitVec 256) (g : D → BitVec 256),
            Function.update (layer2 D skPrf f rest g) ⟨wirePrfMsg skPrf msg, hmem⟩ v =
            layer2 D skPrf f rest (Function.update g ⟨wirePrfMsg skPrf msg, hmem⟩ v) := by
          intro v g; funext q
          by_cases hq : q = ⟨wirePrfMsg skPrf msg, hmem⟩
          · have hp : prfMsgFrame skPrf q.val = some msg := by rw [hq]; exact prfMsgFrame_wirePrfMsg skPrf msg
            rw [layer2_apply_eq, hp]; dsimp only
            rw [if_neg hmsgNot, hq, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hq, layer2_apply_eq, layer2_apply_eq]
            cases prfMsgFrame skPrf q.val with
            | none => exact (Function.update_of_ne hq v g).symm
            | some msg' =>
              by_cases hm' : msg' ∈ rest
              · simp [hm']
              · simp [hm', Function.update_of_ne hq]
        simp_rw [hcomm]
        exact tableDraw_update_absorb D (wirePrfMsg skPrf msg) hmem (fun g => k (layer2 D skPrf f rest g))
      · simp only [hmem, ↓reduceDIte]
        rw [evalSPMF_bind_const_of_probFailure_zero ($ᵗ BitVec 256) (by simp)]
    rw [evalSPMF_bind_congr' _ hinner]
    exact ih hndRest k

private theorem peel_layer0 {α : Type} (D : Finset Query) (sv : Seed → BitVec 128)
    (L : List Site) (hnd : L.Nodup)
    (hpw : L.Pairwise (fun s1 s2 => labelDepth (.inr s2) ≤ labelDepth (.inr s1)))
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFn L 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun av =>
      tableDraw D >>= fun g => k (layer0 D sv av L g)] =
    𝒮[tableDraw D >>= k] := by
  induction L generalizing k with
  | nil => simp [sampleFn, layer0]
  | cons s rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hpw
    rcases hnd with ⟨hsNot, hndRest⟩
    rcases hpw with ⟨hsMax, hpwRest⟩
    simp only [sampleFn, layer0, bind_assoc, pure_bind]
    have hnotPar : ∀ s' ∈ rest, Sum.inr s ∉ parents s' := fun s' hs' hpar => by
      have hlt := labelDepth_parent_lt s' hpar
      have hle := hsMax s' hs'
      omega
    have hnotParSelf : Sum.inr s ∉ parents s := fun hpar => by
      have hlt := labelDepth_parent_lt s hpar
      omega
    have hcqSelf : ∀ (v : BitVec 256) (fav : Site → BitVec 256),
        canonicalQuery ⟨sv, Function.update fav s v⟩ s = canonicalQuery ⟨sv, fav⟩ s := by
      intro v fav
      unfold canonicalQuery
      congr 1
      apply List.map_congr_left
      intro u hu
      cases u with
      | inl sd => rfl
      | inr p =>
        have hne : p ≠ s := fun h => hnotParSelf (h ▸ hu)
        simp only [labelNode, CircuitVals.raw, Function.update_of_ne hne]
    have hEqRest : ∀ (v : BitVec 256) (fav : Site → BitVec 256) (g : D → BitVec 256),
        layer0 D sv (Function.update fav s v) rest g = layer0 D sv fav rest g := by
      intro v fav g; funext q
      rw [layer0_apply_eq, layer0_apply_eq]
      cases frame q.val with
      | none => rfl
      | some p =>
        rcases p with ⟨s', xs'⟩
        by_cases hmem : s' ∈ rest
        · have hne : s' ≠ s := fun h => hsNot (h ▸ hmem)
          have hmap : (parents s').map (labelNode ⟨sv, Function.update fav s v⟩) =
              (parents s').map (labelNode ⟨sv, fav⟩) := by
            apply List.map_congr_left; intro u hu
            cases u with
            | inl sd => rfl
            | inr sp =>
              have hne' : sp ≠ s := fun h => hnotPar s' hmem (h ▸ hu)
              simp only [labelNode, CircuitVals.raw, Function.update_of_ne hne']
          simp only [hmem, true_and, hmap, Function.update_of_ne hne]
        · simp [hmem]
    simp_rw [Function.update_self, hcqSelf, hEqRest]
    rw [evalSPMF_bind_bind_swap]
    have hinner : ∀ (fav : Site → BitVec 256),
        𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
          tableDraw D >>= fun g =>
          k (if hq : canonicalQuery ⟨sv, fav⟩ s ∈ D then
              Function.update (layer0 D sv fav rest g) ⟨canonicalQuery ⟨sv, fav⟩ s, hq⟩ v
            else layer0 D sv fav rest g)] =
        𝒮[tableDraw D >>= fun g => k (layer0 D sv fav rest g)] := by
      intro fav
      set cq := canonicalQuery ⟨sv, fav⟩ s
      by_cases hmem : cq ∈ D
      · simp only [hmem, ↓reduceDIte]
        have hcomm : ∀ (v : BitVec 256) (g : D → BitVec 256),
            Function.update (layer0 D sv fav rest g) ⟨cq, hmem⟩ v =
            layer0 D sv fav rest (Function.update g ⟨cq, hmem⟩ v) := by
          intro v g; funext q
          by_cases hq : q = ⟨cq, hmem⟩
          · subst hq
            have hfr : frame cq = some (s, (parents s).map (labelNode ⟨sv, fav⟩)) :=
              frame_siteQuery s _ (List.length_map _)
            rw [Function.update_self, layer0_apply_eq, hfr]
            simp only [hsNot, false_and, ↓reduceIte, Function.update_self]
          · rw [Function.update_of_ne hq, layer0_apply_eq, layer0_apply_eq]
            cases frame q.val with
            | none => exact (Function.update_of_ne hq v g).symm
            | some p =>
              rcases p with ⟨s', xs'⟩
              by_cases hm' : s' ∈ rest ∧ xs' = (parents s').map (labelNode ⟨sv, fav⟩)
              · simp [hm']
              · simp [hm', Function.update_of_ne hq]
        simp_rw [hcomm]
        exact tableDraw_update_absorb D cq hmem (fun g => k (layer0 D sv fav rest g))
      · simp only [hmem, ↓reduceDIte]
        rw [evalSPMF_bind_const_of_probFailure_zero ($ᵗ BitVec 256) (by simp)]
    rw [evalSPMF_bind_congr' _ hinner]
    exact ih hndRest hpwRest k

/-- Gate carry: the `H_msg` relabeling layer (an involution of the table). -/
private noncomputable def layer3 (D : Finset Query) (v : CircuitVals) (g : D → BitVec 256) : D → BitVec 256 :=
  fun q => match hMsgFrame q.val with
    | some _ => gateRelabelV v (g q)
    | none => g q

private theorem layer3_of_none (D : Finset Query) (v : CircuitVals) (g : D → BitVec 256) {q : D}
    (h : hMsgFrame q.val = none) : layer3 D v g q = g q := by
  unfold layer3; rw [h]

private theorem layer3_invol (D : Finset Query) (v : CircuitVals) : Function.Involutive (layer3 D v) := by
  intro g; funext q
  cases h : hMsgFrame q.val with
  | none => rw [layer3_of_none _ _ _ h, layer3_of_none _ _ _ h]
  | some r =>
    have e : ∀ g' : D → BitVec 256, layer3 D v g' q = gateRelabelV v (g' q) := by
      intro g'; unfold layer3; rw [h]
    rw [e, e, gateRelabelV_invol]

/-- A uniform table read through the (involutive) `H_msg` relabeling is a uniform table. -/
private theorem peel_layer3 {α : Type} (D : Finset Query) (v : CircuitVals) (k : (D → BitVec 256) → ProbComp α) :
    𝒮[tableDraw D >>= fun g => k (layer3 D v g)] = 𝒮[tableDraw D >>= k] := by
  have hbij : Function.Bijective (layer3 D v) := (layer3_invol D v).bijective
  have h1 : (tableDraw D >>= fun g => k (layer3 D v g)) = (layer3 D v <$> tableDraw D) >>= k := by
    simp [map_eq_bind_pure_comp, bind_assoc]
  rw [h1]
  exact evalSPMF_bind_left (evalSPMF_map_bijective_uniform_cross (α := D → BitVec 256) (β := D → BitVec 256) (layer3 D v) hbij) k

/-- The overlay without the gate relabeling (`H_msg` answered by `base` itself). -/
private noncomputable def fullOverlayNoMsg {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) (q : Query) :
    BitVec 256 :=
  match hMsgFrame q with
  | some _ => base q
  | none => fullOverlay base ω q

private theorem fullOverlayNoMsg_eq_layers {mFts mWots : Nat}
    (hmWots : mWots ≤ 2 ^ 24) (D : Finset Query) (ω : FullSecrets mFts mWots) (g : D → BitVec 256) :
    (fun q : D => fullOverlayNoMsg (extend D ∅ g) ω q.val) =
      layer4 mWots D (honestMsgPair ω.v) (topDigitV ω.v) ω.wotsRaw (listWots D)
        (layer2 D (skPrfOf ω.sk) ω.prfMsg (listMsg D)
          (layer0 D ω.v.sv ω.v.av (listSite D)
            (layer1 D (skSeedOf ω.sk) ω.v.sv
              ((D.filter fun q => (prfFrame (skSeedOf ω.sk) q).isSome).toList) g))) := by
  classical
  funext q
  set Q1 := (D.filter fun q => (prfFrame (skSeedOf ω.sk) q).isSome).toList
  have hQ1nd : Q1.Nodup := Finset.nodup_toList _
  have hext : extend D ∅ g q.val = g q := by simp [extend, q.property]
  unfold fullOverlayNoMsg
  cases h3 : hMsgFrame q.val with
  | some r =>
    have htag : queryTag q.val = TAG_H_MSG := queryTag_of_hMsgFrame h3
    have h2 : prfMsgFrame (skPrfOf ω.sk) q.val = none := by
      cases h : prfMsgFrame (skPrfOf ω.sk) q.val with | none => rfl | some m =>
        have := (queryTag_of_prfMsgFrame h).1; rw [htag] at this; simp [TAG_H_MSG, TAG_PRF_MSG] at this
    have h4 : wotsFrame q.val = none := by
      cases h : wotsFrame q.val with | none => rfl | some rr =>
        have := queryTag_of_wotsFrame h; rw [htag] at this; simp [TAG_H_MSG, TAG_H_WOTS] at this
    have h0 : frame q.val = none := by
      cases h : frame q.val with | none => rfl | some rr =>
        have := queryTag_eq_zero_of_frame h; rw [htag] at this; simp [TAG_H_MSG, TAG_CIRCUIT] at this
    have h1 : prfFrame (skSeedOf ω.sk) q.val = none := by
      cases h : prfFrame (skSeedOf ω.sk) q.val with | none => rfl | some rr =>
        have := queryTag_eq_prf_of_prfFrame h; rw [htag] at this; simp [TAG_H_MSG, TAG_PRF] at this
    dsimp only
    rw [layer4_of_none hmWots _ _ _ _ _ _ h4, layer2_of_none _ _ _ _ _ h2, layer0_of_none _ _ _ _ _ h0,
      layer1_of_none _ _ _ Q1 hQ1nd _ h1, hext]
  | none =>
    dsimp only
    cases h2 : prfMsgFrame (skPrfOf ω.sk) q.val with
    | some msg =>
      have htag : queryTag q.val = TAG_PRF_MSG := (queryTag_of_prfMsgFrame h2).1
      have h4 : wotsFrame q.val = none := by
        cases h : wotsFrame q.val with | none => rfl | some r =>
          have := queryTag_of_wotsFrame h; rw [htag] at this; simp [TAG_PRF_MSG, TAG_H_WOTS] at this
      have hmsg : msg ∈ listMsg D := (mem_listMsg D msg).mpr (mem_domMsg_of_prfMsgFrame q.property h2)
      rw [fullOverlay_of_prfMsgFrame _ ω h2, layer4_of_none hmWots _ _ _ _ _ _ h4, layer2_apply_eq, h2]; dsimp only
      rw [if_pos hmsg]
    | none =>
      cases h4 : wotsFrame q.val with
      | some p4 =>
        rcases p4 with ⟨w, c, lt, rt⟩
        have htag : queryTag q.val = TAG_H_WOTS := queryTag_of_wotsFrame h4
        have h0 : frame q.val = none := by
          cases h : frame q.val with | none => rfl | some rr =>
            have := queryTag_eq_zero_of_frame h; rw [htag] at this; simp [TAG_H_WOTS, TAG_CIRCUIT] at this
        have h1 : prfFrame (skSeedOf ω.sk) q.val = none := by
          cases h : prfFrame (skSeedOf ω.sk) q.val with | none => rfl | some rr =>
            have := queryTag_eq_prf_of_prfFrame h; rw [htag] at this; simp [TAG_H_WOTS, TAG_PRF] at this
        have hw : w ∈ listWots D := (mem_listWots D w).mpr (mem_domWots_of_wotsFrame q.property h4)
        rw [fullOverlay_of_wotsFrame _ ω h4, layer4_apply_eq hmWots, h4]
        dsimp only
        have hprefEq : inSearchPrefix (decodeTargetC w.l.val (topDigitV ω.v w))
              (htSearchCap mWots w.l.val)
              (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val)
                (fun i => carryShift w.l.val (topDigitV ω.v w) (ω.wotsRaw w i))) c ↔
            inSearchPrefix (decodeHWots0 w.l.val) (htSearchCap mWots w.l.val)
              (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c :=
          inSearchPrefix_carryShiftC (topDigitV_lt ω.v w) (htSearchCap mWots w.l.val)
            (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c
        by_cases hc : (lt, rt) = honestMsgPair ω.v w ∧ inSearchPrefix (decodeHWots0 w.l.val) (htSearchCap mWots w.l.val) (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c
        · rw [dif_pos hc, dif_pos ⟨hw, hc.1, hprefEq.mpr hc.2⟩]
        · rw [dif_neg hc, dif_neg (fun h => hc ⟨h.2.1, hprefEq.mp h.2.2⟩), hext,
              layer2_of_none _ _ _ _ _ h2, layer0_of_none _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1]
      | none =>
        rw [layer4_of_none hmWots _ _ _ _ _ _ h4, layer2_of_none _ _ _ _ _ h2]
        have hfo : fullOverlay (extend D ∅ g) ω q.val = circuitOverlay (extend D ∅ g) (skSeedOf ω.sk) ω.v q.val := by
          unfold fullOverlay; rw [h3, h2, h4]
        rw [hfo]
        unfold circuitOverlay
        cases h1 : prfFrame (skSeedOf ω.sk) q.val with
        | some p1 =>
          have h0 : frame q.val = none := frame_eq_none_of_prfFrame h1
          have hmemQ1 : q.val ∈ Q1 := by
            simp only [Q1, Finset.mem_toList, Finset.mem_filter, q.property, h1, Option.isSome_some, and_self]
          rw [layer0_of_none _ _ _ _ _ h0, layer1_apply_eq D _ _ Q1 hQ1nd, if_pos hmemQ1, h1]
          rcases p1 with ⟨s0, os1⟩
          cases os1 <;> simp [hext]
        | none =>
          rw [layer0_apply_eq]
          cases h0 : frame q.val with
          | none =>
            rw [layer1_of_none _ _ _ Q1 hQ1nd _ h1, hext]
          | some p0 =>
            rcases p0 with ⟨s, xs⟩
            dsimp only
            have hs : s ∈ listSite D := (mem_listSite D s).mpr (mem_domSite_of_frame q.property h0)
            by_cases hxs : xs = (parents s).map (labelNode ω.v)
            · rw [if_pos hxs, if_pos ⟨hs, hxs⟩]
            · rw [if_neg hxs, if_neg (fun h => hxs h.2), layer1_of_none _ _ _ Q1 hQ1nd _ h1, hext]

attribute [local irreducible] layer1 layer0 layer2 layer4

/-- The law of the overlay without the gate relabeling (the pre-gate-carry `fullOverlay_law`). -/
private theorem fullOverlayNoMsg_law {α : Type} {mFts mWots : Nat}
    (hmWots : mWots ≤ 2 ^ 24) (D : Finset Query) (sk : SecretKey)
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFullSecretsForSk mFts mWots D sk >>= fun ω => tableDraw D >>= fun g =>
      k (fun q => fullOverlayNoMsg (extend D ∅ g) ω q.val)] =
    𝒮[tableDraw D >>= k] := by
  classical
  simp only [sampleFullSecretsForSk, bind_assoc, pure_bind]
  simp_rw [fullOverlayNoMsg_eq_layers hmWots]
  set Q1 := (D.filter fun q => (prfFrame (skSeedOf sk) q).isSome).toList
  have hQ1nd : Q1.Nodup := Finset.nodup_toList _
  have h4 : ∀ (sv : Seed → BitVec 128) (av : Site → BitVec 256) (prfMsg : Message → BitVec 256),
      𝒮[sampleFn (listWots D) (fun _ => 0) (sampleVec mWots) >>= fun wotsRaw =>
        tableDraw D >>= fun g =>
        k (layer4 mWots D (honestMsgPair ⟨sv, av⟩) (topDigitV ⟨sv, av⟩) wotsRaw (listWots D)
            (layer2 D (skPrfOf sk) prfMsg (listMsg D)
              (layer0 D sv av (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))))] =
      𝒮[tableDraw D >>= fun g =>
        k (layer2 D (skPrfOf sk) prfMsg (listMsg D)
            (layer0 D sv av (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)))] := by
    intro sv av prfMsg
    have hcomm : ∀ (wotsRaw : WotsLeaf → Fin mWots → BitVec 256) (g : D → BitVec 256),
        layer4 mWots D (honestMsgPair ⟨sv, av⟩) (topDigitV ⟨sv, av⟩) wotsRaw (listWots D)
          (layer2 D (skPrfOf sk) prfMsg (listMsg D)
            (layer0 D sv av (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))) =
        layer2 D (skPrfOf sk) prfMsg (listMsg D)
          (layer0 D sv av (listSite D)
            (layer1 D (skSeedOf sk) sv Q1 (layer4 mWots D (honestMsgPair ⟨sv, av⟩) (topDigitV ⟨sv, av⟩) wotsRaw (listWots D) g))) := by
      intro wotsRaw g; funext q
      cases hwf : wotsFrame q.val with
      | none =>
        rw [layer4_of_none hmWots _ _ _ _ _ _ hwf]
        exact layer2_congr_at _ _ _ _
          (layer0_congr_at _ _ _ _
            (layer1_congr_at _ _ _ _ hQ1nd (layer4_of_none hmWots _ _ _ _ _ _ hwf).symm))
      | some p =>
        have htag : queryTag q.val = TAG_H_WOTS := queryTag_of_wotsFrame hwf
        have h2 : prfMsgFrame (skPrfOf sk) q.val = none := by
          cases h : prfMsgFrame (skPrfOf sk) q.val with | none => rfl | some r =>
            have := (queryTag_of_prfMsgFrame h).1; rw [htag] at this; simp [TAG_H_WOTS, TAG_PRF_MSG] at this
        have h0 : frame q.val = none := by
          cases h : frame q.val with | none => rfl | some r =>
            have := queryTag_eq_zero_of_frame h; rw [htag] at this; simp [TAG_H_WOTS, TAG_CIRCUIT] at this
        have h1 : prfFrame (skSeedOf sk) q.val = none := by
          cases h : prfFrame (skSeedOf sk) q.val with | none => rfl | some r =>
            have := queryTag_eq_prf_of_prfFrame h; rw [htag] at this; simp [TAG_H_WOTS, TAG_PRF] at this
        rw [layer2_of_none _ _ _ _ _ h2, layer0_of_none _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1,
            layer4_apply_eq hmWots, layer4_apply_eq hmWots, hwf]; dsimp only
        rw [layer2_of_none _ _ _ _ _ h2, layer0_of_none _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1]
    simp_rw [hcomm]
    exact peel_layer4 hmWots D (honestMsgPair ⟨sv, av⟩) (topDigitV ⟨sv, av⟩) (listWots D) (listWots_nodup D)
      (fun g => k (layer2 D (skPrfOf sk) prfMsg (listMsg D)
        (layer0 D sv av (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))))
  have h2 : ∀ (sv : Seed → BitVec 128) (av : Site → BitVec 256),
      𝒮[sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun prfMsg =>
        tableDraw D >>= fun g =>
        k (layer2 D (skPrfOf sk) prfMsg (listMsg D)
            (layer0 D sv av (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)))] =
      𝒮[tableDraw D >>= fun g =>
        k (layer0 D sv av (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))] := by
    intro sv av
    have hcomm : ∀ (prfMsg : Message → BitVec 256) (g : D → BitVec 256),
        layer2 D (skPrfOf sk) prfMsg (listMsg D)
          (layer0 D sv av (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)) =
        layer0 D sv av (listSite D)
          (layer1 D (skSeedOf sk) sv Q1 (layer2 D (skPrfOf sk) prfMsg (listMsg D) g)) := by
      intro prfMsg g; funext q
      cases hpf : prfMsgFrame (skPrfOf sk) q.val with
      | none =>
        rw [layer2_of_none _ _ _ _ _ hpf]
        exact layer0_congr_at _ _ _ _
          (layer1_congr_at _ _ _ _ hQ1nd (layer2_of_none _ _ _ _ _ hpf).symm)
      | some msg =>
        have htag : queryTag q.val = TAG_PRF_MSG := (queryTag_of_prfMsgFrame hpf).1
        have h0 : frame q.val = none := by
          cases h : frame q.val with | none => rfl | some r =>
            have := queryTag_eq_zero_of_frame h; rw [htag] at this; simp [TAG_PRF_MSG, TAG_CIRCUIT] at this
        have h1 : prfFrame (skSeedOf sk) q.val = none := by
          cases h : prfFrame (skSeedOf sk) q.val with | none => rfl | some r =>
            have := queryTag_eq_prf_of_prfFrame h; rw [htag] at this; simp [TAG_PRF_MSG, TAG_PRF] at this
        rw [layer0_of_none _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1,
            layer2_apply_eq, layer2_apply_eq, hpf]; dsimp only
        rw [layer0_of_none _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1]
    simp_rw [hcomm]
    exact peel_layer2 D (skPrfOf sk) (listMsg D) (listMsg_nodup D)
      (fun g => k (layer0 D sv av (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)))
  have h0 : ∀ (sv : Seed → BitVec 128),
      𝒮[sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun av =>
        tableDraw D >>= fun g =>
        k (layer0 D sv av (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))] =
      𝒮[tableDraw D >>= fun g => k (layer1 D (skSeedOf sk) sv Q1 g)] := by
    intro sv
    have hcomm : ∀ (av : Site → BitVec 256) (g : D → BitVec 256),
        layer0 D sv av (listSite D) (layer1 D (skSeedOf sk) sv Q1 g) =
        layer1 D (skSeedOf sk) sv Q1 (layer0 D sv av (listSite D) g) := by
      intro av g; funext q
      cases hfr : frame q.val with
      | none =>
        rw [layer0_of_none _ _ _ _ _ hfr]
        exact layer1_congr_at _ _ _ _ hQ1nd (layer0_of_none _ _ _ _ _ hfr).symm
      | some p =>
        have h1 : prfFrame (skSeedOf sk) q.val = none := prfFrame_eq_none_of_frame hfr
        rw [layer1_of_none _ _ _ Q1 hQ1nd _ h1, layer0_apply_eq, layer0_apply_eq, hfr]; dsimp only
        rw [layer1_of_none _ _ _ Q1 hQ1nd _ h1]
    simp_rw [hcomm]
    exact peel_layer0 D sv (listSite D) (listSite_nodup D) (listSite_pairwise D)
      (fun g => k (layer1 D (skSeedOf sk) sv Q1 g))
  trans 𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv =>
      tableDraw D >>= fun g => k (layer1 D (skSeedOf sk) sv Q1 g)]
  · apply evalSPMF_bind_congr' _; intro sv
    trans 𝒮[sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun av =>
        tableDraw D >>= fun g => k (layer0 D sv av (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))]
    · apply evalSPMF_bind_congr' _; intro av
      trans 𝒮[sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun prfMsg =>
          tableDraw D >>= fun g => k (layer2 D (skPrfOf sk) prfMsg (listMsg D)
            (layer0 D sv av (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)))]
      · apply evalSPMF_bind_congr' _; intro prfMsg
        exact h4 sv av prfMsg
      · exact h2 sv av
    · exact h0 sv
  · refine peel_layer1 D (skSeedOf sk) Q1 (Finset.nodup_toList _) (listSeed D) (listSeed_nodup D) ?_ k
    intro q hq
    have hqD : q ∈ D := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).1
    exact ⟨hqD, fun s0 os1 hp =>
      let ⟨h0, h1⟩ := mem_domSeed_of_prfFrame hqD hp
      ⟨(mem_listSeed D s0).mpr h0, fun s1 hs1 => (mem_listSeed D s1).mpr (h1 s1 hs1)⟩⟩

private theorem eval_searchLoop_eq_firstSome_zero {β : Type} (h : Hash) (inputs : Nat → Query)
    (dec : BitVec 256 → Option β) (M : Nat) (raw : Fin M → BitVec 256)
    (hag : ∀ (c : Fin M), inSearchPrefix dec M raw c.val → h (inputs c.val) = raw c) :
    evalWithAnswerFn h (searchLoop inputs dec M 0) = firstSome dec M raw := by
  rw [eval_searchLoop_eq_firstSome h inputs dec M 0 raw (fun c hc => by rw [Nat.zero_add]; exact hag c hc)]
  generalize firstSome dec M raw = o
  cases o with
  | none => rfl
  | some p => simp only [Option.map_eq_map, Option.map_some, Nat.zero_add]


/-- **Full-Overlay Law** (gate carry): sampling `ω ← sampleFullSecretsForSk mFts mWots D sk` and `g ← tableDraw D`,
    then applying `fullOverlay (extend D ∅ g) ω` restricted to `D`, has the exact law of `tableDraw D`. The `H_msg`
    entries are read through the involution `gateRelabelV ω.v`, which preserves the uniform table (`peel_layer3`). -/
theorem fullOverlay_law {α : Type} {mFts mWots : Nat}
    (hmWots : mWots ≤ 2 ^ 24) (D : Finset Query) (sk : SecretKey)
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFullSecretsForSk mFts mWots D sk >>= fun ω => tableDraw D >>= fun g =>
      k (fun q => fullOverlay (extend D ∅ g) ω q.val)] =
    𝒮[tableDraw D >>= k] := by
  classical
  have hper : ∀ ω : FullSecrets mFts mWots,
      𝒮[tableDraw D >>= fun g => k (fun q => fullOverlay (extend D ∅ g) ω q.val)] =
      𝒮[tableDraw D >>= fun g => k (fun q => fullOverlayNoMsg (extend D ∅ g) ω q.val)] := by
    intro ω
    have hcomm : ∀ g : D → BitVec 256, (fun q : D => fullOverlay (extend D ∅ g) ω q.val) =
        (fun q : D => fullOverlayNoMsg (extend D ∅ (layer3 D ω.v g)) ω q.val) := by
      intro g; funext q
      have hext1 : extend D ∅ g q.val = g q := by simp [extend, q.property]
      have hext3 : extend D ∅ (layer3 D ω.v g) q.val = layer3 D ω.v g q := by simp [extend, q.property]
      unfold fullOverlayNoMsg
      cases h3 : hMsgFrame q.val with
      | some r =>
        dsimp only
        rw [fullOverlay_of_hMsgFrame _ ω h3, hext1, hext3]
        unfold layer3; rw [h3]
      | none =>
        dsimp only
        apply fullOverlay_congr_base
        rw [hext1, hext3, layer3_of_none _ _ _ h3]
    simp_rw [hcomm]
    exact peel_layer3 D ω.v (fun g => k (fun q => fullOverlayNoMsg (extend D ∅ g) ω q.val))
  rw [← fullOverlayNoMsg_law hmWots D sk k]
  apply evalSPMF_bind_congr' _
  intro ω
  exact hper ω

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.fullOverlay_law
