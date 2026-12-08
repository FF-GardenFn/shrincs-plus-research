import ShrincsGolfCandidate.M167_2832.SecPadReveal

/-! Per-query non-message cost for the stopped-record projection. -/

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
open ShrincsGolfCandidate.M167_2832.MaxFormClosure (cNumM167 cDenM167 cMaxR cMax)
open ShrincsGolfCandidate.M167_2832.SiteMass
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel (fr fr_add fr_le_fr)
open scoped BigOperators ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option linter.constructorNameAsVariable false

attribute [local irreducible] M_WOTS sampleVec firstSome

/-! ### 3. Uniform point-mass lemmas for seeds, keys, and `M167_2832` sites -/

theorem probEvent_uniform_bitVec128_eq (g : BitVec 128) :
    Pr[fun x : BitVec 128 => x = g | ($ᵗ BitVec 128 : ProbComp (BitVec 128))] ≤ mS := sorry

theorem probEvent_uniform_seedNode_eq (g : Node) :
    Pr[fun x : BitVec 128 => seedNode x = g | ($ᵗ BitVec 128 : ProbComp (BitVec 128))] ≤ mS := sorry

/-- Per-site upper bound on the point mass of `siteRed s`. -/
noncomputable def siteRedBound : Site → ℝ≥0∞
  | .bgsLeaf11 _ _ _ step => if step.val = 0 then m1 else mC
  | .bgsLeafGL .. => mC
  | .bgsEdge .. => mC
  | .bgsNode _ layer _ depth _ => if layer.val = 0 ∧ depth.val = 0 then mA else mC
  | .bgsMerkle .. => mA
  | .htF _ _ _ _ step => if step.val = 0 then m1 else mC
  | .htLeaf .. => mA
  | .htH .. => mA

theorem siteRedBound_le_mA (s : Site) : siteRedBound s ≤ mA := sorry

theorem probEvent_siteRed_le (s : Site) (g : Node) :
    Pr[fun x : BitVec 256 => siteRed s x = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      siteRedBound s := sorry

theorem probEvent_matchesSite_le (s : Site) (v : CircuitVals) :
    Pr[fun y : BitVec 256 => matchesSite v s y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      siteRedBound s := sorry

/-! ### 4. Structural parent lemmas for `M167_2832` -/

theorem signedConsistent_leaf_lt_htN {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (hcons : SignedConsistent sd sw) :
    ∀ w : WotsLeaf, (sw w).isSome → w.leaf.val < htN w.l.val := sorry

theorem merklePairSite_two_distinct_parents (s : Site) (hs : MerklePairSite s) :
    ∃ u0 u1 : Label,
      (parents s)[0]? = some u0 ∧ (parents s)[1]? = some u1 ∧ u0 ≠ u1 := sorry

/-! ### 5. `sampleRem`, `queryBadOSafe`, and the static one-query cost bound `≤ cMax` -/

/-- Sample the remaining undisclosed secrets (`sk`, undisclosed `sv`, undisclosed `av`) onto `v0`. -/
noncomputable def sampleRem (D : Finset Query) (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (v0 : CircuitVals) :
    ProbComp (SecretKey × CircuitVals) := by
  classical
  exact do
    let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
    let sv ← sampleFnOnto ((listSeed D).filter (fun s => !decide (DisclosedZ sd sw (.inl s))))
      v0.sv ($ᵗ BitVec 128 : ProbComp (BitVec 128))
    let av ← sampleFnOnto ((listSite D).filter (fun s => !decide (DisclosedZ sd sw (.inr s))))
      v0.av ($ᵗ BitVec 256 : ProbComp (BitVec 256))
    return (sk, ⟨sv, av⟩)

@[simp] theorem probFailure_sampleRem (D : Finset Query) (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (v0 : CircuitVals) :
    Pr[⊥ | sampleRem D sd sw v0] = 0 := sorry

/-- Fixed WOTS target `(ctr, cw)` determined solely by `wotsRaw w`. -/
noncomputable def wotsTarget (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (w : WotsLeaf) :
    Option (Nat × WotsDigits) :=
  firstSome (decodeHWots0 w.l.val) (htSearchCap M_WOTS w.l.val)
    (vecPrefix (htSearchCap M_WOTS w.l.val) (htSearchCap_le M_WOTS w.l.val) (wotsRaw w))

theorem plantedWots_eq_wotsTarget (ω : FullSecrets M_FTS M_WOTS) (l : Fin D_LAYERS)
    (pos : Fin (2 ^ H_TOTAL)) :
    plantedWots ω l pos = wotsTarget ω.wotsRaw (wotsLeafOfPos l pos) := sorry

private theorem probEvent_prod_le {α β : Type} (m1 : ProbComp α) (m2 : ProbComp β)
    (P : α → Prop) (Q : β → Prop) (b1 b2 : ℝ≥0∞) (h1 : Pr[P | m1] ≤ b1) (h2 : Pr[Q | m2] ≤ b2) :
    Pr[fun p : α × β => P p.1 ∧ Q p.2 | m1 >>= fun x => m2 >>= fun y => pure (x, y)] ≤ b1 * b2 := sorry

private theorem probEvent_joint_fst_le {α : Type} (m : ProbComp α) (hm : Pr[⊥ | m] = 0)
    (P : BitVec 256 → α → Prop) (b : ℝ≥0∞)
    (hb : ∀ a, Pr[fun y => P y a | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ b) :
    Pr[fun p : BitVec 256 × α => P p.1 p.2 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => m >>= fun a => pure (y, a)] ≤ b := sorry

private theorem probEvent_snd_le {α : Type} (m : ProbComp α) (Q : α → Prop) (b : ℝ≥0∞)
    (hb : Pr[Q | m] ≤ b) :
    Pr[fun p : BitVec 256 × α => Q p.2 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => m >>= fun a => pure (y, a)] ≤ b := sorry

/-- Marginals of the ordinary fields. In particular this pair lemma says
nothing about two selected operands. -/
theorem probEvent_sampleRem_seed {D sd sw v0} (hd : ContainsRepsZ D) (hc : SignedConsistent sd sw)
    {s : Seed} (hidden : ¬ DisclosedZ sd sw (.inl s)) (g : Node) :
    Pr[fun c => labelNode c.v (.inl s) = g | sampleRemZ D sd sw v0] ≤ mS := sorry

theorem probEvent_sampleRem_site {D sd sw v0} (hd : ContainsRepsZ D) (hc : SignedConsistent sd sw)
    {s : Site} (hidden : ¬ DisclosedZ sd sw (.inr s)) (g : Node) :
    Pr[fun c => labelNode c.v (.inr s) = g | sampleRemZ D sd sw v0] ≤ siteRedBound s := sorry

private theorem probEvent_sampleRem_sk {D sd sw v0} (P : SecretKey → Prop) :
    Pr[fun c => P c.sk | sampleRemZ D sd sw v0] = Pr[P | ($ᵗ SecretKey : ProbComp SecretKey)] := sorry

private theorem label_atom (u : Label) (z : Node) : Pr[fun n => n = z | labelDraw u] ≤ mA := sorry

theorem probEvent_sampleRem_two_labels {D sd sw v0} (hd : ContainsRepsZ D) (hc : SignedConsistent sd sw)
    {u v : Label} (hne : u ≠ v) (hu : ¬ DisclosedZ sd sw u) (hv : ¬ DisclosedZ sd sw v) (x y : Node) :
    Pr[fun c => labelNode c.v u = x ∧ labelNode c.v v = y | sampleRemZ D sd sw v0] ≤ mA*mA := sorry

private theorem probEvent_parentHit_le
    (D : Finset Query) (hd : ContainsRepsZ D)
    (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (hcons : SignedConsistent sd sw) (hnoHC : ¬ BadHalfCasc sd)
    (v0 : VisibleZ) (s : Site) (xs : List Node) :
    Pr[fun p : CoreZ => UndisclosedParentsMatch p.v sd sw s xs |
      sampleRemZ D sd sw v0] + siteRedBound s ≤ cMax := sorry


/-- The output word is fresh even when its target is biased by stopping. The
pad node's authentic output is its ordinary reduction; the xor is an input
override at the *next* site. -/
theorem probEvent_matchesOpeningSite_le (c : CoreZ) (s : Site) :
    Pr[fun y => matchesOpeningSiteZ c.v c.record s y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      siteRedBound s := sorry

private theorem probEvent_matchesSite_joint_le (D : Finset Query) (sd : List GoodDigest)
    (sw : SignedWords) (v0 : VisibleZ) (s : Site) :
    Pr[fun p => matchesOpeningSiteZ p.2.v p.2.record s p.1 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
      sampleRemZ D sd sw v0 >>= fun c => pure (y,c)] ≤ siteRedBound s := sorry

/-- The detached input test reads only the circuit, records, and disclosure mask at query time. -/
abbrev badInputZ (v : CircuitVals) (f : RecordFamily) (sd : List GoodDigest) (sw : SignedWords)
    (q : Query) (s : Site) (xs : List Node) : Prop :=
  SecDetached.badInputZ
    ({ sk := 0#256, v := v, prfMsg := fun _ => 0, wotsRaw := fun _ _ => 0, record := f } : FullSecrets 0 0)
    { initDetState with sd := sd, sw := sw } q s xs

private theorem input_and_output_le {D sd sw v0} (hd : ContainsRepsZ D) (hc : SignedConsistent sd sw)
    (hh : ¬ BadHalfCasc sd) {q s xs} (hf : frame q = some (s,xs)) :
    Pr[fun c => badInputZ c.v c.record sd sw q s xs | sampleRemZ D sd sw v0] +
      siteRedBound s ≤ cMax := sorry

/-- An unsigned leaf signs either two ordinary coordinates or the selected
pair of its *one* physical child. The parent tree being open is irrelevant. -/
private theorem unsigned_input_le {D sd sw v0} (hd : ContainsRepsZ D) (hc : SignedConsistent sd sw)
    (w : WotsLeaf) (x y : Node) :
    Pr[fun c => sw w = none ∧ (x,y) = selMsgPairZ c.v c.record w | sampleRemZ D sd sw v0] ≤
      256*mA*mA := sorry

/-- The recorded query mask is an argument. The future signed-word test is
outside the half-cascade gate, including for a currently unsigned leaf. -/
def queryBadOSafeZ (raw : WotsLeaf → Fin M_WOTS → BitVec 256) (sd : List GoodDigest)
    (sw : SignedWords) (q : Query) (y : BitVec 256) (c : CoreZ) : Prop :=
  match frame q with
  | some (s,xs) => ¬ BadHalfCasc sd ∧
      (badInputZ c.v c.record sd sw q s xs ∨ matchesOpeningSiteZ c.v c.record s y)
  | none =>
    if queryTag q = TAG_PRF then ¬ BadHalfCasc sd ∧ extractSkSeed q = skSeedOf c.sk
    else if queryTag q = TAG_PRF_MSG then ¬ BadHalfCasc sd ∧ extractSkPrf q = skPrfOf c.sk
    else match wotsFrame q with
    | some (w,_,lt,rt) =>
      (¬ BadHalfCasc sd ∧ sw w = none ∧ (lt,rt) = selMsgPairZ c.v c.record w) ∨
      (match wotsTarget raw w with
       | some (_,word) => decodeHWotsTarget w.l.val (auth0CarryOf c.v w) y = some word
       | none => False)
    | none => False

theorem queryBadOSafe_prob_leZ {D sd sw v0} (hd : ContainsRepsZ D) (hc : SignedConsistent sd sw)
    (hv : ViewOK sd sw v0) (raw : WotsLeaf → Fin M_WOTS → BitVec 256) (q : Query) :
    Pr[fun p => queryBadOSafeZ raw sd sw q p.1 p.2 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
      sampleRemZ D sd sw v0 >>= fun core => pure (y,core)] ≤ cMax := sorry

abbrev queryBadOSafe := queryBadOSafeZ

theorem queryBadOSafe_prob_le {D sd sw v0} (hd : ContainsRepsZ D) (hc : SignedConsistent sd sw)
    (hv : ViewOK sd sw v0) (raw : WotsLeaf → Fin M_WOTS → BitVec 256) (q : Query) :
    Pr[fun p => queryBadOSafe raw sd sw q p.1 p.2 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
      sampleRemZ D sd sw v0 >>= fun core => pure (y,core)] ≤ cMax := sorry

end ShrincsGolfCandidate.M167_2832.SecProjO2
