import ShrincsGolfCandidate.Tail7.Security.DetW
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindProjHClose2899

/-!
# Tail7 security, package `Back`: the second half of the parent's chain with the weight

`tail7/SECURITY-ROUTE.md`, sections 4, 5 and 7. The weight is the second component of `detachedWinStW`
(`DetW.lean`): the tail `tailComp c ω.v` run on the same lazy oracle after the detached game.

* `detachedWinStW_eq_factor` (deliverable 1): the analogue of `detachedWinSt_eq_factor`; message-hash table
  eager, the rest lazy, the tail appended and read at `v0`.
* `detachedW_finalBadO_le` (deliverable 2): the non-message part, from the weighted inner bound `WInner c`
  (the `WPot` package's statement), lifted over `prfMsg, wotsRaw, gH, v0` as `detached_finalBadO_le` lifts
  `inner_finalBadO_le`.
* `detachedWinStW_eq_env`, `detachedW_count_eq`, `detachedW_badH_le` (deliverable 3): the environment form with
  the tail; the tail is a deterministic function of the environment's non-message table and `e.v`, its
  indicator is `wOf c E`.
* `detachedW_finalBad_le` (deliverable 4): the weighted family bound.

The only hypothesis about the domain is `hDomT : DomT sgn Q adv c`, that is
`∀ v, footprint (tailComp c v) ⊆ allDomain sgn Q adv` (the tail's query points are in the patched `allDomain`;
`BackWPT.lean` proves it for `c ≤ SEARCH_CAP` from the overlay's `tailDomain`).
-/

namespace ShrincsGolfCandidate.Tail7.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899 (sampleVec Disclosed2899)
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BB2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97.Refined (r97Cost detBadH detGameO)
open ShrincsGolfCandidate.Tail7
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option autoImplicit false
set_option linter.constructorNameAsVariable false

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome overlaySearchAux
attribute [local irreducible] plantedSig canonicalParsedSig encodeSig mkParsedSig fullOverlay

/-! ### 0. Helpers: footprints of the tail, the tail's dependence on `v` and on the oracle -/

namespace Back

theorem footprint_bind_pred {α β : Type} (P : Query → Prop) (p : OracleComp World α)
    (k : α → OracleComp World β) (hp : ∀ q ∈ footprint p, P q) (hk : ∀ x, ∀ q ∈ footprint (k x), P q) :
    ∀ q ∈ footprint (p >>= k), P q := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hk a
  | query_bind q f ih =>
    rw [bind_assoc]
    intro r hr
    cases q with
    | inl coin =>
      obtain ⟨v, hv⟩ := (mem_footprint_query_inl coin _ r).mp hr
      exact ih v (fun q' hq' => hp q' ((mem_footprint_query_inl coin f q').mpr ⟨v, hq'⟩)) r hv
    | inr hq =>
      rcases (mem_footprint_query_inr hq _ r).mp hr with rfl | ⟨v, hv⟩
      · exact hp r ((mem_footprint_query_inr r f r).mpr (Or.inl rfl))
      · exact ih v (fun q' hq' => hp q' ((mem_footprint_query_inr hq f q').mpr (Or.inr ⟨v, hq'⟩))) r hv

theorem footprint_pure_mem {α : Type} (a : α) (q : Query) (hq : q ∈ footprint (pure a : OracleComp World α)) :
    False := by
  simp at hq

theorem footprint_ask (v : CircuitVals) (r : Query) : ∀ q ∈ footprint (ask v r), q = r := by
  intro q hq
  unfold ask at hq
  cases hc : canon v r with
  | some a =>
    simp only [hc] at hq
    exact (footprint_pure_mem a q hq).elim
  | none =>
    simp only [hc] at hq
    have he : (liftM (World.query (.inr r)) : OracleComp World (BitVec 256)) =
        (liftM (World.query (.inr r)) : OracleComp World (BitVec 256)) >>= pure := (bind_pure _).symm
    rw [he] at hq
    rcases (mem_footprint_query_inr r _ q).mp hq with h | ⟨x, hx⟩
    · exact h
    · exact (footprint_pure_mem x q hx).elim

/-- `q` is a tag-`0` `H_HT` query. -/
def IsWireH (q : Query) : Prop := ∃ l t i h : Nat, ∃ a b : Node, q = wireH l t i h a b

theorem footprint_trialV (v : CircuitVals) (j : Nat) : ∀ q ∈ footprint (trialV v j), IsWireH q := by
  unfold trialV
  refine footprint_bind_pred _ _ _ (fun q hq => ⟨_, _, _, _, _, _, footprint_ask v _ q hq⟩) fun a => ?_
  refine footprint_bind_pred _ _ _ (fun q hq => ⟨_, _, _, _, _, _, footprint_ask v _ q hq⟩) fun b => ?_
  exact fun q hq => ⟨_, _, _, _, _, _, footprint_ask v _ q hq⟩

theorem footprint_tailLoop (v : CircuitVals) : ∀ n j, ∀ q ∈ footprint (tailLoop v n j), IsWireH q
  | 0, j => by
    intro q hq
    simp only [tailLoop] at hq
    exact (footprint_pure_mem _ q hq).elim
  | n + 1, j => by
    simp only [tailLoop]
    refine footprint_bind_pred _ _ _ (footprint_trialV v j) fun y => ?_
    split_ifs
    · exact fun q hq => (footprint_pure_mem _ q hq).elim
    · exact footprint_tailLoop v n (j + 1)

theorem footprint_tailComp (c : Nat) (v : CircuitVals) : ∀ q ∈ footprint (tailComp c v), IsWireH q := by
  unfold tailComp
  split_ifs
  · exact footprint_tailLoop v c 1
  · exact fun q hq => (footprint_pure_mem _ q hq).elim

theorem hMsgFrame_wireH (l t i h : Nat) (a b : Node) : hMsgFrame (wireH l t i h a b) = none := by
  cases hf : hMsgFrame (wireH l t i h a b) with
  | none => rfl
  | some x =>
    exfalso
    have h1 := queryTag_of_hMsgFrame hf
    have h2 : queryTag (wireH l t i h a b) = TAG_CIRCUIT :=
      queryTag_wireCircuit 1 (by decide) KIND_H_HT l t i h 0 [a, b]
    rw [h2] at h1
    exact absurd h1 (by simp [TAG_CIRCUIT, TAG_H_MSG])

theorem hMsgFrame_of_footprint_tailComp {c : Nat} {v : CircuitVals} {q : Query}
    (hq : q ∈ footprint (tailComp c v)) : hMsgFrame q = none := by
  obtain ⟨l, t, i, h, a, b, rfl⟩ := footprint_tailComp c v q hq
  exact hMsgFrame_wireH l t i h a b

theorem footprint_tailPair (c : Nat) (v : CircuitVals) (st : DetState) :
    ∀ q ∈ footprint (tailComp c v >>= fun w => pure (st, w)), q ∈ footprint (tailComp c v) :=
  footprint_bind_pred _ _ _ (fun _ h => h) fun _ q hq => (footprint_pure_mem _ q hq).elim

/-- The eight top-tree values the tail reads agree. -/
def TailAgree (v v' : CircuitVals) : Prop :=
  v.av sKl = v'.av sKl ∧ v.av sKr = v'.av sKr ∧ v.av sS6 = v'.av sS6 ∧ v.av sHd = v'.av sHd ∧
    v.av sS7 = v'.av sS7 ∧ v.av sP = v'.av sP ∧ v.av sXL = v'.av sXL ∧ v.av sXR = v'.av sXR

theorem labelNode_congr_htH {v v' : CircuitVals} {l : Fin D_LAYERS} {t : Fin (2 ^ htTreeBits l.val)}
    {h : Fin (htHeight l.val)} {i : Fin (2 ^ (htHeight l.val - 1 - h.val))}
    (hv : v.av (.htH l t h i) = v'.av (.htH l t h i)) :
    labelNode v (.inr (.htH l t h i)) = labelNode v' (.inr (.htH l t h i)) := by
  change merkleNodeOf (v.av (.htH l t h i)) = merkleNodeOf (v'.av (.htH l t h i))
  rw [hv]

theorem ask_congr {v v' : CircuitVals} {r : Query} (h : canon v r = canon v' r) : ask v r = ask v' r := by
  unfold ask; rw [h]

/-! #### Header words of `wireH` (own copies, so that this file depends only on `Tail.lean`'s definitions) -/

theorem bk_packHdr0_toNat (t k l i j s h : Nat) :
    (packHdr0 t k l i j s h).toNat =
      t % 256 + (k % 16) * 256 + (l % 16) * 4096 + (i % 4096) * 65536 + (j % 32) * 268435456 +
        (s % 128) * 8589934592 + (h % 16777216) * 1099511627776 := by
  simp only [packHdr0, BitVec.toNat_ofNat, Nat.reducePow]
  omega

theorem bk_wireH_word0 (l t i h : Nat) (a b : Node) :
    unpackWord (wireH l t i h a b).2 0 = packHdr0 TAG_CIRCUIT KIND_H_HT l i h 0 (hiMaskOf [a, b]) := by
  unfold wireH wireCircuit
  rw [query_word 1 (by decide) _ (by decide)]
  rfl

theorem bk_wireH_word1 (l t i h : Nat) (a b : Node) :
    unpackWord (wireH l t i h a b).2 1 = BitVec.ofNat 64 t := by
  unfold wireH wireCircuit
  rw [query_word 1 (by decide) _ (by decide)]
  rfl

theorem bk_wireH_tree_mod (l t i h : Nat) (a b : Node) :
    wireH l t i h a b = wireH l (t % 2 ^ 64) i h a b := by
  have e : BitVec.ofNat 64 t = BitVec.ofNat 64 (t % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    simp
  unfold wireH wireCircuit
  rw [e]

theorem bk_frame_wireH_handle_none (j : Nat) (hj : j % 2 ^ 64 ≠ 0) (a b : Node) :
    frame (wireH 3 j 7 5 a b) = none := by
  have hW := bk_packHdr0_toNat TAG_CIRCUIT KIND_H_HT 3 7 5 0 (hiMaskOf [a, b])
  have e1 : ((packHdr0 TAG_CIRCUIT KIND_H_HT 3 7 5 0 (hiMaskOf [a, b])).toNat / 2 ^ 8) % 16 = 2 := by
    rw [hW]; simp only [TAG_CIRCUIT, KIND_H_HT, Nat.reducePow]; omega
  have e2 : ((packHdr0 TAG_CIRCUIT KIND_H_HT 3 7 5 0 (hiMaskOf [a, b])).toNat / 2 ^ 12) % 16 = 3 := by
    rw [hW]; simp only [TAG_CIRCUIT, KIND_H_HT, Nat.reducePow]; omega
  have e3 : ((packHdr0 TAG_CIRCUIT KIND_H_HT 3 7 5 0 (hiMaskOf [a, b])).toNat / 2 ^ 16) % 4096 = 7 := by
    rw [hW]; simp only [TAG_CIRCUIT, KIND_H_HT, Nat.reducePow]; omega
  have e4 : ((packHdr0 TAG_CIRCUIT KIND_H_HT 3 7 5 0 (hiMaskOf [a, b])).toNat / 2 ^ 28) % 32 = 5 := by
    rw [hW]; simp only [TAG_CIRCUIT, KIND_H_HT, Nat.reducePow]; omega
  have hj' : ¬ (j % 2 ^ 64 < 2 ^ htTreeBits 3) := by
    simp only [htTreeBits, pow_zero]; omega
  unfold frame
  dsimp only
  rw [bk_wireH_word0, bk_wireH_word1, BitVec.toNat_ofNat, e1, e2, e3, e4]
  unfold frameFromFields
  simp only [KIND_F_HT, KIND_WOTS_LEAF, KIND_H_HT, show ¬ ((2 : Nat) = 0) by decide,
    show ¬ ((2 : Nat) = 1) by decide, ↓reduceIte, show (3 : Nat) < D_LAYERS by decide, ↓reduceDIte, hj']

/-- `canon` depends on `v` only at the frame's site and its parents. -/
theorem canon_congr_of_frame {v v' : CircuitVals} {r : Query}
    (h : ∀ s xs, frame r = some (s, xs) →
      v.av s = v'.av s ∧ (parents s).map (labelNode v) = (parents s).map (labelNode v')) :
    canon v r = canon v' r := by
  unfold canon
  cases hf : frame r with
  | none => rfl
  | some sx =>
    obtain ⟨s, xs⟩ := sx
    obtain ⟨h1, h2⟩ := h s xs hf
    simp only [h1, h2]

theorem canon_congr_site {v v' : CircuitVals} {r : Query} {s0 : Site} {xs0 : List Node}
    (hf0 : frame r = some (s0, xs0)) (hav : v.av s0 = v'.av s0)
    (hpar : (parents s0).map (labelNode v) = (parents s0).map (labelNode v')) :
    canon v r = canon v' r := by
  refine canon_congr_of_frame fun s xs hf => ?_
  rw [hf0] at hf
  simp only [Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  exact ⟨hav, hpar⟩

theorem tailComp_congr {v v' : CircuitVals} (h : TailAgree v v') (c : Nat) : tailComp c v = tailComp c v' := by
  obtain ⟨hKl, hKr, hS6, hHd, hS7, hP, hXL, hXR⟩ := h
  have lKl : labelNode v (.inr sKl) = labelNode v' (.inr sKl) := labelNode_congr_htH hKl
  have lKr : labelNode v (.inr sKr) = labelNode v' (.inr sKr) := labelNode_congr_htH hKr
  have lS6 : labelNode v (.inr sS6) = labelNode v' (.inr sS6) := labelNode_congr_htH hS6
  have lHd : labelNode v (.inr sHd) = labelNode v' (.inr sHd) := labelNode_congr_htH hHd
  have lS7 : labelNode v (.inr sS7) = labelNode v' (.inr sS7) := labelNode_congr_htH hS7
  have lP : labelNode v (.inr sP) = labelNode v' (.inr sP) := labelNode_congr_htH hP
  have lXL : labelNode v (.inr sXL) = labelNode v' (.inr sXL) := labelNode_congr_htH hXL
  have lXR : labelNode v (.inr sXR) = labelNode v' (.inr sXR) := labelNode_congr_htH hXR
  have hspine : spineV v = spineV v' := by
    unfold spineV; rw [lKl, lKr, lS6, lS7, lXL]
  have hxR : xRV v = xRV v' := by unfold xRV; rw [lXR]
  have pHd : (parents sHd).map (labelNode v) = (parents sHd).map (labelNode v') := by
    change [labelNode v (.inr sKl), labelNode v (.inr sKr)] = [labelNode v' (.inr sKl), labelNode v' (.inr sKr)]
    rw [lKl, lKr]
  have pP : (parents sP).map (labelNode v) = (parents sP).map (labelNode v') := by
    change [labelNode v (.inr sS6), labelNode v (.inr sHd)] = [labelNode v' (.inr sS6), labelNode v' (.inr sHd)]
    rw [lS6, lHd]
  have pXR : (parents sXR).map (labelNode v) = (parents sXR).map (labelNode v') := by
    change [labelNode v (.inr sS7), labelNode v (.inr sP)] = [labelNode v' (.inr sS7), labelNode v' (.inr sP)]
    rw [lS7, lP]
  have c1 : ∀ j, ask v (wireH 3 j 7 5 (spineV v).kl (spineV v).kr) =
      ask v' (wireH 3 j 7 5 (spineV v).kl (spineV v).kr) := by
    intro j
    refine ask_congr ?_
    by_cases hj : j % 2 ^ 64 = 0
    · rw [bk_wireH_tree_mod, hj]
      exact canon_congr_site (frame_siteQuery sHd [(spineV v).kl, (spineV v).kr] rfl) hHd pHd
    · refine canon_congr_of_frame fun s xs hf => ?_
      rw [bk_frame_wireH_handle_none j hj] at hf
      cases hf
  have c2 : ∀ z, ask v (wireH 3 0 3 6 (spineV v).s6 z) = ask v' (wireH 3 0 3 6 (spineV v).s6 z) :=
    fun z => ask_congr (canon_congr_site (frame_siteQuery sP [(spineV v).s6, z] rfl) hP pP)
  have c3 : ∀ z, ask v (wireH 3 0 1 7 (spineV v).s7 z) = ask v' (wireH 3 0 1 7 (spineV v).s7 z) :=
    fun z => ask_congr (canon_congr_site (frame_siteQuery sXR [(spineV v).s7, z] rfl) hXR pXR)
  have htr : ∀ j, trialV v j = trialV v' j := by
    intro j
    unfold trialV
    simp only [c1, c2, c3]
    rw [hspine]
  have hloop : ∀ n j, tailLoop v n j = tailLoop v' n j := by
    intro n
    induction n with
    | zero => intro j; rfl
    | succ n ih =>
      intro j
      simp only [tailLoop]
      rw [htr j, hspine]
      simp only [ih]
  unfold tailComp
  rw [hxR, hspine, hloop c 1]

theorem disclosed_htH_top {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {t : Fin (2 ^ htTreeBits 3)} {h : Fin (htHeight 3)} {i : Fin (2 ^ (htHeight 3 - 1 - h.val))}
    (hh : 4 ≤ h.val) :
    Disclosed2899 sd sw (.inr (.htH ⟨3, by decide⟩ t h i)) :=
  Or.inl ⟨rfl, hh⟩

theorem tailAgree_of_vAgreeOn {v v' : CircuitVals}
    (h : ProjO2.vAgreeOn (Disclosed2899 [] (fun _ => none)) v v') : TailAgree v v' :=
  ⟨h.2 sKl (disclosed_htH_top (by decide)), h.2 sKr (disclosed_htH_top (by decide)),
    h.2 sS6 (disclosed_htH_top (by decide)), h.2 sHd (disclosed_htH_top (by decide)),
    h.2 sS7 (disclosed_htH_top (by decide)), h.2 sP (disclosed_htH_top (by decide)),
    h.2 sXL (disclosed_htH_top (by decide)), h.2 sXR (disclosed_htH_top (by decide))⟩

/-! #### The tail under a fixed oracle reads only tag-`0` `H_HT` points -/

theorem tans_congr_pt {v : CircuitVals} {h1 h2 : Hash} {r : Query} (h : h1 r = h2 r) :
    tans v h1 r = tans v h2 r := by
  unfold tans; rw [h]

theorem tans_congr {v : CircuitVals} {h1 h2 : Hash}
    (hag : ∀ l t i hh : Nat, ∀ a b : Node, h1 (wireH l t i hh a b) = h2 (wireH l t i hh a b))
    (l t i hh : Nat) (a b : Node) :
    tans v h1 (wireH l t i hh a b) = tans v h2 (wireH l t i hh a b) :=
  tans_congr_pt (hag l t i hh a b)

theorem tailVal_congr {v : CircuitVals} {h1 h2 : Hash}
    (hag : ∀ l t i hh : Nat, ∀ a b : Node, h1 (wireH l t i hh a b) = h2 (wireH l t i hh a b)) (c : Nat) :
    tailVal c v h1 = tailVal c v h2 := by
  have htr : ∀ j, trialVal v h1 j = trialVal v h2 j := by
    intro j; unfold trialVal; simp only [tans_congr hag]
  have hloop : ∀ n j, loopVal v h1 n j = loopVal v h2 n j := by
    intro n
    induction n with
    | zero => intro j; rfl
    | succ n ih => intro j; simp only [loopVal, htr, ih]
  unfold tailVal; rw [hloop]

theorem Hof_of_none (E : ProjH.Env) (T : G97 × Message → Option GoodDigest) {q : Query}
    (h : hMsgFrame q = none) : ProjH.Hof E T q = E.gN q := by
  unfold ProjH.Hof; rw [ProjH.mergeH_apply, h]

theorem tailVal_Hof (c : Nat) (v : CircuitVals) (E : ProjH.Env) (T : G97 × Message → Option GoodDigest) :
    tailVal c v (ProjH.Hof E T) = tailVal c v E.gN := by
  exact tailVal_congr (fun l t i hh a b => Hof_of_none E T (hMsgFrame_wireH l t i hh a b)) c

/-- Under the environment's oracle the tail is the constant `tailVal c E.e.v E.gN`. -/
theorem simulateQ_fixed_Hof_tail (E : ProjH.Env) (T : G97 × Message → Option GoodDigest) (c : Nat)
    (P : OracleComp World DetState) :
    simulateQ (fixed (ProjH.Hof E T)) (P >>= fun st => tailComp c E.e.v >>= fun w => pure (st, w)) =
      simulateQ (fixed (ProjH.Hof E T)) P >>= fun st => pure (st, tailVal c E.e.v E.gN) := by
  rw [simulateQ_bind]
  refine bind_congr fun st => ?_
  rw [simulateQ_bind, simulateQ_fixed_tailComp, pure_bind, simulateQ_pure, tailVal_Hof]

/-! #### Expectation helpers -/

theorem ev_bind_le_const_mul {α β : Type} (m : ProbComp α) (k : α → ProbComp β) (f g : β → ℝ≥0∞)
    (c : ℝ≥0∞) (h : ∀ a ∈ support m, expectedValue (k a) f ≤ c * expectedValue (k a) g) :
    expectedValue (m >>= k) f ≤ c * expectedValue (m >>= k) g := by
  rw [ProjO2.expectedValue_bind_eq, ProjO2.expectedValue_bind_eq, ← ProjH.expectedValue_const_mul']
  exact ProjO2.expectedValue_mono_support m h

theorem probEvent_eq_ev_ite {α : Type} (mx : ProbComp α) (P : α → Prop) [DecidablePred P] :
    Pr[P | mx] = expectedValue mx (fun x => if P x then 1 else 0) :=
  (expectedValue_ite_one mx P).symm

end Back

/-- **The domain hypothesis of the package**: the tail's queries lie in `allDomain` (the overlay's patched
    `BlindSim2899A.lean` adds them as `tailDomain`; `BackWPT.lean` discharges this for `c ≤ SEARCH_CAP`). -/
def DomT (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) (c : Nat) : Prop :=
  ∀ v : CircuitVals, footprint (tailComp c v) ⊆ allDomain sgn Q adv

/-! ### 1. Factorisation with the tail (deliverable 1) -/

/-- **Deliverable 1.** The analogue of `detachedWinSt_eq_factor` for `detachedWinStW`: the message-hash table is
    eager, the rest lazy, the tail appended and read at the initial reveal `v0` (the tail reads only top-tree
    sites with height field at least `4`, which `sampleRem` leaves at `v0`). -/
theorem detachedWinStW_eq_factor {sgn : SignProg} (hI : SignIface sgn) (hCap : ProjO2.SignOutDetCap sgn)
    (Q : Nat) (adv : Adversary bgs4Sizes) (c : Nat)
    (hDomT : DomT sgn Q adv c) :
    let D := allDomain sgn Q adv
    let DH := D.filter (fun q => (hMsgFrame q).isSome)
    𝒮[detachedWinStW sgn Q adv c] =
      𝒮[sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun prfMsg =>
        sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun wotsRaw =>
        tableDraw DH >>= fun gH =>
        ProjO2.initReveal D >>= fun v0 =>
        ProjO2.sampleRem D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (ProjO2.detachedFinalPure sgn (extend DH ∅ gH) ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv >>=
          fun st => tailComp c v0 >>= fun w => pure (st, w))).run' ∅] := by
  intro D DH
  set DO := D.filter (fun q => (hMsgFrame q).isNone) with hDO
  unfold detachedWinStW
  have hTD : ∀ (v : CircuitVals) (st : DetState),
      footprint (tailComp c v >>= fun w => pure (st, w)) ⊆ D := fun v st q hq =>
    hDomT v (Back.footprint_tailPair c v st q hq)
  have hTO : ∀ (v : CircuitVals) (st : DetState),
      footprint (tailComp c v >>= fun w => pure (st, w)) ⊆ DO := by
    intro v st q hq
    have hq' := Back.footprint_tailPair c v st q hq
    refine Finset.mem_filter.mpr ⟨hDomT v hq', ?_⟩
    rw [Back.hMsgFrame_of_footprint_tailComp hq']; rfl
  have h1 : ∀ ω : FullSecrets M_FTS M_WOTS,
      𝒮[(simulateQ shared (detachedFinal sgn ω Q adv >>= fun st =>
          tailComp c ω.v >>= fun w => pure (st, w))).run' ∅] =
        𝒮[tableDraw DH >>= fun gH =>
          (simulateQ shared (ProjO2.detachedFinalPure sgn (extend DH ∅ gH) ω Q adv >>= fun st =>
            tailComp c ω.v >>= fun w => pure (st, w))).run' ∅] := by
    intro ω
    rw [shared_eager _ D (footprint_bind_subset_union _ _ D
      (ProjO2.footprint_detachedFinal_subset_allDomain sgn ω Q adv) (hTD ω.v)) ∅]
    have hts := R97ProbBase.evalSPMF_bind_left (ProjO2.tableDraw_split_H D) (fun base => simulateQ (fixed base)
      (detachedFinal sgn ω Q adv >>= fun st => tailComp c ω.v >>= fun w => pure (st, w)))
    simp only [bind_assoc, pure_bind] at hts
    rw [hts]
    apply evalSPMF_bind_congr' _; intro gH
    rw [shared_eager _ DO (footprint_bind_subset_union _ _ DO
      (ProjO2.footprint_detachedFinalPure_subset sgn (extend DH ∅ gH) ω Q adv) (hTO ω.v)) ∅]
    apply evalSPMF_bind_congr' _; intro gO
    have hHagree : ∀ q, (hMsgFrame q).isSome → ProjO2.mergeH D gH gO q = extend DH ∅ gH q :=
      fun q hq => by unfold ProjO2.mergeH; rw [if_pos hq]
    have hOagree : ∀ {α : Type} (p : OracleComp World α), footprint p ⊆ DO →
        simulateQ (fixed (ProjO2.mergeH D gH gO)) p = simulateQ (fixed (extend DO ∅ gO)) p := by
      intro α p hp
      refine simulateQ_fixed_congr_on_footprint p fun q hq => ?_
      have hqO : q ∈ DO := hp hq
      have hhn : ¬ (hMsgFrame q).isSome := by simpa using (Finset.mem_filter.mp hqO).2
      exact ProjO2.mergeH_of_not_isSome D gH gO hhn
    have hP : simulateQ (fixed (ProjO2.mergeH D gH gO))
        (detachedFinal sgn ω Q adv >>= fun st => tailComp c ω.v >>= fun w => pure (st, w)) =
        simulateQ (fixed (ProjO2.mergeH D gH gO))
          (ProjO2.detachedFinalPure sgn (extend DH ∅ gH) ω Q adv >>= fun st =>
            tailComp c ω.v >>= fun w => pure (st, w)) := by
      rw [simulateQ_bind, simulateQ_bind, ProjO2.simulateQ_fixed_detachedFinal_eq_pure hI hCap hHagree]
    rw [hP]
    exact congrArg evalSPMF (hOagree _ (footprint_bind_subset_union _ _ DO
      (ProjO2.footprint_detachedFinalPure_subset sgn (extend DH ∅ gH) ω Q adv) (hTO ω.v)))
  have h2 : 𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
      (simulateQ shared (detachedFinal sgn ω Q adv >>= fun st =>
        tailComp c ω.v >>= fun w => pure (st, w))).run' ∅] =
      𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω => tableDraw DH >>= fun gH =>
        (simulateQ shared (ProjO2.detachedFinalPure sgn (extend DH ∅ gH) ω Q adv >>= fun st =>
          tailComp c ω.v >>= fun w => pure (st, w))).run' ∅] := by
    apply evalSPMF_bind_congr' _; intro ω; exact h1 ω
  rw [h2, R97ProbBase.evalSPMF_bind_left (ProjO2.sampleFullSecrets_factor D)]
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr' _; intro prfMsg
  apply evalSPMF_bind_congr' _; intro wotsRaw
  have hsw1 : ∀ v0, 𝒮[ProjO2.sampleRem D [] (fun _ => none) v0 >>= fun p =>
      tableDraw DH >>= fun gH =>
      (simulateQ shared (ProjO2.detachedFinalPure sgn (extend DH ∅ gH) ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv >>=
        fun st => tailComp c p.2 >>= fun w => pure (st, w))).run' ∅] =
      𝒮[tableDraw DH >>= fun gH => ProjO2.sampleRem D [] (fun _ => none) v0 >>= fun p =>
      (simulateQ shared (ProjO2.detachedFinalPure sgn (extend DH ∅ gH) ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv >>=
        fun st => tailComp c v0 >>= fun w => pure (st, w))).run' ∅] := by
    intro v0
    trans 𝒮[ProjO2.sampleRem D [] (fun _ => none) v0 >>= fun p =>
      tableDraw DH >>= fun gH =>
      (simulateQ shared (ProjO2.detachedFinalPure sgn (extend DH ∅ gH) ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv >>=
        fun st => tailComp c v0 >>= fun w => pure (st, w))).run' ∅]
    · apply evalSPMF_bind_congr_support; intro p hp
      try dsimp only
      rw [Back.tailComp_congr (Back.tailAgree_of_vAgreeOn (ProjO2.vAgreeOn_of_mem_support_sampleRem hp)) c]
    · exact evalSPMF_bind_bind_swap _ _ _
  trans 𝒮[ProjO2.initReveal D >>= fun v0 => tableDraw DH >>= fun gH =>
      ProjO2.sampleRem D [] (fun _ => none) v0 >>= fun p =>
      (simulateQ shared (ProjO2.detachedFinalPure sgn (extend DH ∅ gH) ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv >>=
        fun st => tailComp c v0 >>= fun w => pure (st, w))).run' ∅]
  · apply evalSPMF_bind_congr' _; intro v0; exact hsw1 v0
  · exact evalSPMF_bind_bind_swap _ _ _

/-! ### 2. The non-message part with the weight (deliverable 2) -/

/-- **The weighted inner bound**, the `WPot` package's statement (taken here as a hypothesis): for every `v0`,
    the weighted non-message failure of the lazy-secret detached game followed by the tail is at most `c2899`
    times the weighted count of non-message steps. -/
def WInner (c : Nat) : Prop :=
  ∀ (D : Finset Query), (∀ s : Site, s ∈ domSite D) → (∀ s : Seed, s ∈ domSeed D) →
  ∀ (sgn : SignProg) (baseH : Hash) (prfMsg : Message → BitVec 256)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (Q : Nat) (adv : Adversary bgs4Sizes) (v0 : CircuitVals),
    expectedValue
      (ProjO2.sampleRem D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (ProjO2.detachedFinalPure sgn baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv >>= fun st =>
          tailComp c v0 >>= fun w => pure (st, w))).run' ∅)
      (fun r => if finalBadO r.1 = true ∧ r.2 = true then 1 else 0) ≤
    c2899 * expectedValue
      (ProjO2.sampleRem D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (ProjO2.detachedFinalPure sgn baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv >>= fun st =>
          tailComp c v0 >>= fun w => pure (st, w))).run' ∅)
      (fun r => if r.2 = true then (ProjH.otherCount r.1 : ℝ≥0∞) else 0)

/-- **Deliverable 2.** `E[1[finalBadO ∧ w]] ≤ c2899 · E[1[w] · otherCount]` on `detachedWinStW`, from `WInner c`,
    lifted over `prfMsg, wotsRaw, gH, v0` exactly as `detached_finalBadO_le` lifts `inner_finalBadO_le`. -/
theorem detachedW_finalBadO_le {sgn : SignProg} (hI : SignIface sgn) (hCap : ProjO2.SignOutDetCap sgn)
    (Q : Nat) (adv : Adversary bgs4Sizes) (c : Nat)
    (hDomT : DomT sgn Q adv c) (hInner : WInner c) :
    Pr[fun r => finalBadO r.1 = true ∧ r.2 = true | detachedWinStW sgn Q adv c] ≤
      c2899 * expectedValue (detachedWinStW sgn Q adv c)
        (fun r => if r.2 = true then (ProjH.otherCount r.1 : ℝ≥0∞) else 0) := by
  have hSite : ∀ s : Site, s ∈ domSite (allDomain sgn Q adv) :=
    fun s => (mem_listSite _ s).mp (mem_listSite_allDomain sgn Q adv s)
  have hSeed : ∀ s : Seed, s ∈ domSeed (allDomain sgn Q adv) :=
    fun s => (mem_listSeed _ s).mp (mem_listSeed_allDomain sgn Q adv s)
  have hfac := detachedWinStW_eq_factor hI hCap Q adv c hDomT
  rw [Back.probEvent_eq_ev_ite, R97.ev_congr_S hfac, R97.ev_congr_S hfac]
  refine Back.ev_bind_le_const_mul _ _ _ _ _ fun prfMsg _ => ?_
  refine Back.ev_bind_le_const_mul _ _ _ _ _ fun wotsRaw _ => ?_
  refine Back.ev_bind_le_const_mul _ _ _ _ _ fun gH _ => ?_
  refine Back.ev_bind_le_const_mul _ _ _ _ _ fun v0 _ => ?_
  exact hInner _ hSite hSeed sgn _ prfMsg wotsRaw Q adv v0

/-! ### 3. The environment form with the tail (deliverable 3) -/

theorem detachedFinal_tape_tail (sgn : SignProg) (ω : ProjH.Sec) (H : Hash) (Q : ℕ)
    (adv : Adversary bgs4Sizes) (c K : ℕ) (hK : ProjH.cb (adv (pkRootOf (ω.v.av topRootSite))) ≤ K) :
    𝒮[simulateQ (fixed H) (detachedFinal sgn ω Q adv >>= fun st => tailComp c ω.v >>= fun w => pure (st, w))] =
      𝒮[ProjH.TS K >>= fun tp => simulateQ (fixed H)
        (detachedFinal sgn ω Q (ProjH.advT tp adv) >>= fun st => tailComp c ω.v >>= fun w => pure (st, w))] := by
  rw [simulateQ_bind, R97ProbBase.evalSPMF_bind_left (ProjH.detachedFinal_tape sgn ω H Q adv K hK)]
  simp only [bind_assoc, simulateQ_bind]

/-- **Deliverable 3, the law.** The analogue of `detachedWinSt_eq_env` whose law also outputs the tail's
    result; under the environment's fixed oracle the tail reads `E.e.v`. -/
theorem detachedWinStW_eq_env (sgn : SignProg) (Q : ℕ) (adv : Adversary bgs4Sizes) (c : ℕ)
    (hDomT : DomT sgn Q adv c) :
    𝒮[detachedWinStW sgn Q adv c] =
      𝒮[ProjH.sampleEnv (allDomain sgn Q adv) adv >>= fun E =>
          ProjH.innerDraw (allDomain sgn Q adv) E.e >>= fun p =>
            simulateQ (fixed (ProjH.Hof E p.2))
              (detachedFinal sgn (ProjH.secOf E p.1) Q (ProjH.advT E.tp adv) >>= fun st =>
                tailComp c E.e.v >>= fun w => pure (st, w))] := by
  set D := allDomain sgn Q adv with hD
  unfold detachedWinStW
  have hTD : ∀ (v : CircuitVals) (st : DetState),
      footprint (tailComp c v >>= fun w => pure (st, w)) ⊆ D := fun v st q hq =>
    hDomT v (Back.footprint_tailPair c v st q hq)
  trans 𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
      ProjH.SH D ω >>= fun H => simulateQ (fixed H)
        (detachedFinal sgn ω Q adv >>= fun st => tailComp c ω.v >>= fun w => pure (st, w))]
  · apply evalSPMF_bind_congr'; intro ω
    rw [ProjHGen.shared_eager_abs _ D (footprint_bind_subset_union _ _ D
      (ProjH.footprint_detachedFinal_subset_allDomain sgn ω Q adv) (hTD ω.v))
      (ProjH.SH D ω) (ProjH.hashAbsorbs_SH D ω) ∅]
    apply evalSPMF_bind_congr'; intro H
    rw [ProjHGen.overlayC_empty]
  trans 𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
      ProjH.SH D ω >>= fun H => ProjH.TS (ProjH.cb (adv (pkRootOf (ω.v.av topRootSite)))) >>= fun tp =>
        simulateQ (fixed H) (detachedFinal sgn ω Q (ProjH.advT tp adv) >>= fun st =>
          tailComp c ω.v >>= fun w => pure (st, w))]
  · apply evalSPMF_bind_congr'; intro ω
    apply evalSPMF_bind_congr'; intro H
    exact detachedFinal_tape_tail sgn ω H Q adv c _ le_rfl
  rw [R97ProbBase.evalSPMF_bind_left (ProjH.sampleFullSecrets_split D)]
  unfold ProjH.sampleEnv ProjH.innerDraw ProjH.SH
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr'; intro e
  simp_rw [ProjH.SF_with_prfMsg, ProjH.ST_with_prfMsg]
  rw [ProjH.swap2]
  apply evalSPMF_bind_congr'; intro gN
  rw [ProjH.swap2]
  apply evalSPMF_bind_congr'; intro fib
  trans 𝒮[sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun pm =>
      ProjH.TS (ProjH.cb (adv (pkRootOf (e.v.av topRootSite)))) >>= fun tp =>
        ProjH.ST e >>= fun T =>
          simulateQ (fixed (ProjH.mergeH gN fib T))
            (detachedFinal sgn { e with prfMsg := pm } Q (ProjH.advT tp adv) >>= fun st =>
              tailComp c e.v >>= fun w => pure (st, w))]
  · apply evalSPMF_bind_congr'; intro pm
    exact ProjH.swap2 _ _ _
  rw [ProjH.swap2]
  rfl

/-- The weight as a function of the environment: the tail's result under the environment's non-message table
    `E.gN` and circuit values `E.e.v`, as a `0/1` value. -/
noncomputable def wOf (c : Nat) (E : ProjH.Env) : ℝ≥0∞ := if tailVal c E.e.v E.gN = true then 1 else 0

theorem wOf_le_one (c : Nat) (E : ProjH.Env) : wOf c E ≤ 1 := by
  unfold wOf; split_ifs <;> simp

/-- Per environment and inner draw, the tail's result is the constant `tailVal c E.e.v E.gN`. -/
theorem ev_env_point (sgn : SignProg) (Q : ℕ) (adv : Adversary bgs4Sizes) (c : ℕ) (E : ProjH.Env)
    (p : (Message → BitVec 256) × (G97 × Message → Option GoodDigest)) (f : DetState × Bool → ℝ≥0∞) :
    expectedValue (simulateQ (fixed (ProjH.Hof E p.2))
        (detachedFinal sgn (ProjH.secOf E p.1) Q (ProjH.advT E.tp adv) >>= fun st =>
          tailComp c E.e.v >>= fun w => pure (st, w))) f =
      expectedValue (simulateQ (fixed (ProjH.Hof E p.2))
        (detachedFinal sgn (ProjH.secOf E p.1) Q (ProjH.advT E.tp adv)))
        (fun st => f (st, tailVal c E.e.v E.gN)) := by
  rw [Back.simulateQ_fixed_Hof_tail, ProjO2.expectedValue_bind_eq]
  simp only [ProjO2.expectedValue_pure_eq]

theorem ev_env_count (sgn : SignProg) (Q : ℕ) (adv : Adversary bgs4Sizes) (c : ℕ) (E : ProjH.Env)
    (p : (Message → BitVec 256) × (G97 × Message → Option GoodDigest)) :
    expectedValue (simulateQ (fixed (ProjH.Hof E p.2))
        (detachedFinal sgn (ProjH.secOf E p.1) Q (ProjH.advT E.tp adv) >>= fun st =>
          tailComp c E.e.v >>= fun w => pure (st, w)))
        (fun r => if r.2 = true then (ProjH.otherCount r.1 : ℝ≥0∞) else 0) =
      wOf c E * expectedValue (simulateQ (fixed (ProjH.Hof E p.2))
        (detachedFinal sgn (ProjH.secOf E p.1) Q (ProjH.advT E.tp adv)))
        (fun st => (ProjH.otherCount st : ℝ≥0∞)) := by
  rw [ev_env_point]
  unfold wOf
  cases tailVal c E.e.v E.gN <;> simp [R97.ev_const]

theorem ev_env_badH (sgn : SignProg) (Q : ℕ) (adv : Adversary bgs4Sizes) (c : ℕ) (E : ProjH.Env)
    (p : (Message → BitVec 256) × (G97 × Message → Option GoodDigest)) :
    expectedValue (simulateQ (fixed (ProjH.Hof E p.2))
        (detachedFinal sgn (ProjH.secOf E p.1) Q (ProjH.advT E.tp adv) >>= fun st =>
          tailComp c E.e.v >>= fun w => pure (st, w)))
        (fun r => if finalBadH r.1 = true ∧ r.2 = true then 1 else 0) =
      wOf c E * Pr[fun st => finalBadH st = true | simulateQ (fixed (ProjH.Hof E p.2))
        (detachedFinal sgn (ProjH.secOf E p.1) Q (ProjH.advT E.tp adv))] := by
  rw [ev_env_point, Back.probEvent_eq_ev_ite]
  unfold wOf
  cases tailVal c E.e.v E.gN <;> simp [R97.ev_const]

theorem ev_env_w (sgn : SignProg) (Q : ℕ) (adv : Adversary bgs4Sizes) (c : ℕ) (E : ProjH.Env)
    (p : (Message → BitVec 256) × (G97 × Message → Option GoodDigest)) :
    expectedValue (simulateQ (fixed (ProjH.Hof E p.2))
        (detachedFinal sgn (ProjH.secOf E p.1) Q (ProjH.advT E.tp adv) >>= fun st =>
          tailComp c E.e.v >>= fun w => pure (st, w)))
        (fun r => if r.2 = true then (1 : ℝ≥0∞) else 0) = wOf c E := by
  rw [ev_env_point]
  unfold wOf
  cases tailVal c E.e.v E.gN <;> simp [R97.ev_const]

/-- **Deliverable 3, the count.** `E[1[w] · otherCount | detachedWinStW] = E_E[wOf E · E[#other | detGameO]]`. -/
theorem detachedW_count_eq {sgn : SignProg} (hS : ProjH.SignComplete sgn) (Q : ℕ) (adv : Adversary bgs4Sizes)
    (c : ℕ) (hDomT : DomT sgn Q adv c) :
    expectedValue (detachedWinStW sgn Q adv c)
        (fun r => if r.2 = true then (ProjH.otherCount r.1 : ℝ≥0∞) else 0) =
      expectedValue (ProjH.sampleEnv (allDomain sgn Q adv) adv) (fun E => wOf c E *
        expectedValue (detGameO (ProjH.Pfam E.e) (ProjH.Aof E adv Q) Q L2899) (fun p => (p.2 : ℝ≥0∞))) := by
  set D := allDomain sgn Q adv with hD
  rw [R97.ev_congr_S (detachedWinStW_eq_env sgn Q adv c hDomT), ProjH.ev_bind]
  refine ProjH.ev_congr_support _ fun E hE => ?_
  rw [ProjH.ev_bind, ProjH.detGameO_other_eq_eager sgn Q adv E, ← R97.ev_const_mul]
  refine ProjH.ev_congr_support _ fun p hp => ?_
  have hdec := ProjH.hdec_of_support E.e (ProjH.mem_support_sampleEnv_fib D adv hE)
    (ProjH.mem_support_innerDraw_T D E.e hp)
  rw [ev_env_count, ProjH.good_otherCount_eq (ProjH.lock_final sgn hS E p.1 p.2 hdec adv Q)]

/-- **Deliverable 3, the message part.** `E[1[finalBadH ∧ w] | detachedWinStW] ≤ E_E[wOf E · Pr[detBadH]]`. -/
theorem detachedW_badH_le {sgn : SignProg} (hS : ProjH.SignComplete sgn) (Q : ℕ) (adv : Adversary bgs4Sizes)
    (c : ℕ) (hDomT : DomT sgn Q adv c) :
    expectedValue (detachedWinStW sgn Q adv c)
        (fun r => if finalBadH r.1 = true ∧ r.2 = true then 1 else 0) ≤
      expectedValue (ProjH.sampleEnv (allDomain sgn Q adv) adv) (fun E => wOf c E *
        Pr[detBadH covGT | R97.detGame (ProjH.Pfam E.e) (ProjH.Aof E adv Q) Q L2899]) := by
  set D := allDomain sgn Q adv with hD
  rw [R97.ev_congr_S (detachedWinStW_eq_env sgn Q adv c hDomT), ProjH.ev_bind]
  refine ProjH.ev_le_support _ fun E hE => ?_
  rw [ProjH.ev_bind, ProjH.detGame_detBadH_eq_eager sgn Q adv E, ← R97.ev_const_mul]
  refine ProjH.ev_le_support _ fun p hp => ?_
  have hdec := ProjH.hdec_of_support E.e (ProjH.mem_support_sampleEnv_fib D adv hE)
    (ProjH.mem_support_innerDraw_T D E.e hp)
  have hG := ProjH.good_badH_le (ProjH.lock_final sgn hS E p.1 p.2 hdec adv Q)
  rw [ev_env_badH]
  exact mul_le_mul' le_rfl hG

/-- `Pr[w | detachedWinStW] = E_E[wOf E]`. -/
theorem detachedW_weight_eq (sgn : SignProg) (Q : ℕ) (adv : Adversary bgs4Sizes) (c : ℕ)
    (hDomT : DomT sgn Q adv c) :
    Pr[fun r => r.2 = true | detachedWinStW sgn Q adv c] =
      expectedValue (ProjH.sampleEnv (allDomain sgn Q adv) adv) (fun E => wOf c E) := by
  rw [Back.probEvent_eq_ev_ite, R97.ev_congr_S (detachedWinStW_eq_env sgn Q adv c hDomT), ProjH.ev_bind]
  refine ProjH.ev_congr_support _ fun E _ => ?_
  rw [ProjH.ev_bind]
  refine (ProjH.ev_congr_support _ fun p _ => ?_).trans (R97.ev_const _ (wOf c E))
  exact ev_env_w sgn Q adv c E p

/-! ### 4. The weighted family bound (deliverable 4) -/

/-- **Deliverable 4.** `Pr[finalBad ∧ w | detachedWinStW] ≤ E_E[wOf E · r97Cost (Pfam E.e) covGT c2899 (Aof E adv Q)]`. -/
theorem detachedW_finalBad_le {sgn : SignProg} (hI : SignIface sgn) (hCap : ProjO2.SignOutDetCap sgn)
    (hS : ProjH.SignComplete sgn) (Q : ℕ) (adv : Adversary bgs4Sizes) (c : ℕ)
    (hDomT : DomT sgn Q adv c) (hInner : WInner c) :
    Pr[fun r => finalBad r.1 = true ∧ r.2 = true | detachedWinStW sgn Q adv c] ≤
      expectedValue (ProjH.sampleEnv (allDomain sgn Q adv) adv)
        (fun E => wOf c E * r97Cost (ProjH.Pfam E.e) covGT c2899 (ProjH.Aof E adv Q) Q L2899) := by
  have hO := detachedW_finalBadO_le hI hCap Q adv c hDomT hInner
  have hH := detachedW_badH_le hS Q adv c hDomT
  have hcnt := detachedW_count_eq hS Q adv c hDomT
  rw [Back.probEvent_eq_ev_ite] at hO ⊢
  have hsplit : expectedValue (detachedWinStW sgn Q adv c)
        (fun r => if finalBad r.1 = true ∧ r.2 = true then (1 : ℝ≥0∞) else 0) ≤
      expectedValue (detachedWinStW sgn Q adv c)
          (fun r => if finalBadO r.1 = true ∧ r.2 = true then (1 : ℝ≥0∞) else 0) +
        expectedValue (detachedWinStW sgn Q adv c)
          (fun r => if finalBadH r.1 = true ∧ r.2 = true then (1 : ℝ≥0∞) else 0) := by
    rw [← expectedValue_add]
    refine expectedValue_mono _ fun r => ?_
    rcases r with ⟨st, w⟩
    dsimp only
    rw [finalBad_eq_or]
    cases finalBadO st <;> cases finalBadH st <;> cases w <;> simp
  have hsum : expectedValue (ProjH.sampleEnv (allDomain sgn Q adv) adv)
        (fun E => wOf c E * r97Cost (ProjH.Pfam E.e) covGT c2899 (ProjH.Aof E adv Q) Q L2899) =
      c2899 * expectedValue (ProjH.sampleEnv (allDomain sgn Q adv) adv) (fun E => wOf c E *
          expectedValue (detGameO (ProjH.Pfam E.e) (ProjH.Aof E adv Q) Q L2899) (fun p => (p.2 : ℝ≥0∞))) +
        expectedValue (ProjH.sampleEnv (allDomain sgn Q adv) adv) (fun E => wOf c E *
          Pr[detBadH covGT | R97.detGame (ProjH.Pfam E.e) (ProjH.Aof E adv Q) Q L2899]) := by
    rw [← R97.ev_const_mul, ← expectedValue_add]
    congr 1; funext E
    unfold r97Cost; ring
  rw [hsum]
  refine hsplit.trans (add_le_add ?_ hH)
  rw [← hcnt]; exact hO

/-- Deliverable 4 for the plain signer. -/
theorem detachedW_finalBad_le_plain (Q : ℕ) (adv : Adversary bgs4Sizes) (c : ℕ)
    (hDomT : DomT signPlain Q adv c) (hInner : WInner c) :
    Pr[fun r => finalBad r.1 = true ∧ r.2 = true | detachedWinStW signPlain Q adv c] ≤
      expectedValue (ProjH.sampleEnv (allDomain signPlain Q adv) adv)
        (fun E => wOf c E * r97Cost (ProjH.Pfam E.e) covGT c2899 (ProjH.Aof E adv Q) Q L2899) :=
  detachedW_finalBad_le signIface_plain ProjO2.signOutDetCap_plain ProjH.signComplete_plain Q adv c hDomT hInner

#print axioms detachedWinStW_eq_factor
#print axioms detachedW_finalBadO_le
#print axioms detachedWinStW_eq_env
#print axioms detachedW_count_eq
#print axioms detachedW_badH_le
#print axioms detachedW_weight_eq
#print axioms detachedW_finalBad_le
#print axioms detachedW_finalBad_le_plain

end ShrincsGolfCandidate.Tail7.Security
