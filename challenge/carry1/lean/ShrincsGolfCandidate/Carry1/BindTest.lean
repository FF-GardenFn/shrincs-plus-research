import ShrincsGolfCandidate.Bgs4.Security.Circuit

/-!
# Carry1 · package K: target-aware layer binding under root binding (the decisive lemma)

Derived from the security argument of the accepted contest entries it follows (the organizer's repository,
Apache License 2.0): the backward hypertree argument `verifyHtLoop_backward` of the accepted 2,881-byte leader
(`submission/ShrincsGolfCandidate/Bgs4/Security/Circuit.lean`, with its helpers `chainM_ht_backward`,
`authClimbM_ht_backward`, `verifyLeafClimb_ht_backward`, `curPair`, `curPair_succ`), whose proof text is followed
line by line below where it still applies.

What changes against the leader (the carry1 design, `carry1/SPEC.md` sections 1, 3, 4):
* each hypertree layer digest is decoded by a DENSE pair decoder `decodePair l ans = some (word, digit)`; the digit
  is one mixed-radix digit of the top authentication node `auth[3][8]` (`gcNodeV`);
* the verifier makes ONE probe per layer with the FULL counter (rejecting a counter at or above `ctrMax l`), threads
  the four digits through the loop, recomposes the node from (gate bits, raw bits, four digits, small quotient)
  with a range check (`NodeCodec.recomp`), and splices it at level `GC_LEVEL = 8` of the layer-3 climb, before the
  root hash (`spliceTop`);
* the run invariant's `wotsBind` field is stated with the TARGET decoder at the canonical digit
  (`decodeTarget l (topDigit cc v w) ans = some cw0`), not with the pair decoder.

Main theorem `verifyHtLoopK_backward`: from an accepting run of the modified verifier on a good trace, the
recomposed node is the canonical one and the transmitted pieces are canonical (`TopOK`), and for EVERY layer
`l ∈ 0..3` the decoded digit is the canonical target digit, the layer digest query is the signer's own (full
counter, honest child pair), and chains and authentication path are canonical (`LayerOK`).

Order of the argument (the point under test). The loop is processed layer 0 first, so the backward induction meets
layer 3 innermost. In the layer-3 step the root binding (`htop`, the 128-bit root match) and `circuitBind` climb
the spliced path back to the canonical one, which pins the recomposed node (`node_eq_gcNodeV`); codec injectivity
(`NodeCodec.split_recomp`) then pins ALL FOUR digits the verifier decoded (`ds ++ [d] = digits of the canonical
node`). This prefix fact is returned by the induction hypothesis to every outer layer BEFORE that layer's
`wotsBind` is invoked; there the pair decode is rewritten as a target decode at the canonical digit (`hdT`,
`hdecT`), and the target-aware `wotsBind` alone closes the step.

Deterministic: no probability, no oracle sampling, no machine code.
-/

namespace ShrincsGolfCandidate.Carry1

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.Circuit

/-! ### 0. Helpers (the leader's private ones, copied) -/

theorem map_finRange_succ_consK {α : Type} {n : Nat} (f : Fin (n + 1) → α) :
    (List.finRange (n + 1)).map f =
      f ⟨0, Nat.zero_lt_succ n⟩ ::
        (List.finRange n).map (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  rw [List.finRange_succ, List.map_cons, List.map_map]; rfl

theorem map_finRange_congrK {α : Type} {n m : Nat} (hnm : n = m)
    (f : Fin n → α) (g : Fin m → α)
    (hfg : ∀ i (hn : i < n) (hm : i < m), f ⟨i, hn⟩ = g ⟨i, hm⟩) :
    (List.finRange n).map f = (List.finRange m).map g := by
  subst hnm
  apply List.map_congr_left
  intro i _; exact hfg i.val i.isLt i.isLt

theorem div_pow_ltK {n h k : Nat} (hn : n < 2 ^ h) (hk : k ≤ h) :
    n / 2 ^ k < 2 ^ (h - k) := by
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, show k + (h - k) = h by omega]
  exact hn

theorem getD_append_leftK {α : Type} (xs ys : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_append_rightK {α : Type} (xs ys : List α) (i : Nat) (d : α) (hi : xs.length ≤ i) :
    (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

theorem take_append_getD_eqK {α : Type} (xs : List α) (n : Nat) (d : α) (h : xs.length = n + 1) :
    xs.take n ++ [xs.getD n d] = xs := by
  have hn : n < xs.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
  conv_rhs => rw [← List.take_append_drop n xs]
  congr 1
  rw [List.drop_eq_getElem_cons hn, List.drop_of_length_le (by omega)]

/-- The leader's `curPair` (private there): the honest `H_wots` input pair carried into layer `D_LAYERS - rem`. -/
def curPairK (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (rem : Nat) (hrem : rem ≤ D_LAYERS) : Node × Node :=
  if rem = D_LAYERS then forestChildren v pos
  else if rem = 0 then (0, 0)
  else
    let prevL : Fin D_LAYERS := ⟨D_LAYERS - 1 - rem, by unfold D_LAYERS at hrem ⊢; omega⟩
    htTreeChildren v prevL ⟨htTree prevL.val pos.val, htTree_lt prevL.val prevL.isLt pos.isLt⟩

theorem htTreeChildren_congrK (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (l1 l2 : Fin D_LAYERS)
    (hl : l1 = l2) :
    htTreeChildren v l1 ⟨htTree l1.val pos.val, htTree_lt l1.val l1.isLt pos.isLt⟩ =
      htTreeChildren v l2 ⟨htTree l2.val pos.val, htTree_lt l2.val l2.isLt pos.isLt⟩ := by
  subst hl; rfl

theorem curPairK_succ (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (rem : Nat) (hrem : rem + 1 ≤ D_LAYERS) :
    curPairK v pos (rem + 1) hrem =
      honestMsgPair v (wotsLeafOfPos ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS at *; omega⟩ pos) := by
  by_cases hrem3 : rem = 3
  · subst hrem3
    have h4 : (3 + 1 : Nat) = D_LAYERS := rfl
    simp only [curPairK, h4, ↓reduceIte]
    exact (honestMsgPair_wotsLeafOfPos_zero v pos).symm
  · have hne4 : rem + 1 ≠ D_LAYERS := by unfold D_LAYERS at hrem ⊢; omega
    simp only [curPairK, hne4, Nat.add_one_ne_zero, ↓reduceIte]
    have hlt3 : 3 - (rem + 1) < 3 := by omega
    have hlEq : (⟨D_LAYERS - (rem + 1), by unfold D_LAYERS at *; omega⟩ : Fin D_LAYERS) =
        ⟨3 - (rem + 1) + 1, by unfold D_LAYERS; omega⟩ := Fin.ext (by dsimp only; unfold D_LAYERS at hrem ⊢; omega)
    rw [hlEq, honestMsgPair_wotsLeafOfPos_succ v (3 - (rem + 1)) hlt3 pos]
    exact htTreeChildren_congrK v pos _ _ (Fin.ext (by dsimp only; unfold D_LAYERS; omega))

/-! ### 1. The interface -/

/-- The dense digest decoders, as an interface (package B discharges it): the PAIR decoder returns the word and one
    mixed-radix digit of the top node; the TARGET decoder returns the word only when the digit is `c`. -/
structure DenseDecoders where
  decodePair : Nat → BitVec 256 → Option (WotsDigits × Nat)
  decodeTarget : Nat → Nat → BitVec 256 → Option WotsDigits
  /-- radix of layer `l`'s digit (`T0 = T1 = 58099`, `T2 = T3 = 54666` in the design) -/
  digRadix : Nat → Nat
  target_iff : ∀ (l c : Nat) (ans : BitVec 256) (w : WotsDigits),
    decodeTarget l c ans = some w ↔ decodePair l ans = some (w, c)
  digit_lt : ∀ (l : Nat) (ans : BitVec 256) (w : WotsDigits) (d : Nat),
    decodePair l ans = some (w, d) → d < digRadix l
  word_valid : ∀ (l : Nat) (ans : BitVec 256) (w : WotsDigits) (d : Nat),
    decodePair l ans = some (w, d) → wotsValid l w

/-- The pieces the verifier recomposes `auth[3][8]` from: the gate bits (message digest), the raw wire bits, the
    four layer digits (layer order `0..3`) and the small quotient. -/
structure NodePieces where
  gate : Nat
  raw : Nat
  digits : List Nat
  sq : Nat

/-- Pieces the wire and the decoders can produce: every piece below its radix, four digits. -/
def PiecesOK (gateR rawR sqR : Nat) (digRadix : Nat → Nat) (pc : NodePieces) : Prop :=
  pc.gate < gateR ∧ pc.raw < rawR ∧ pc.sq < sqR ∧ pc.digits.length = D_LAYERS ∧
    ∀ i, i < pc.digits.length → pc.digits.getD i 0 < digRadix i

/-- The node codec, as an interface (package C discharges it): a recomposition with the range check (`none` =
    rejected, e.g. `q ≥ 69·2^63`) and the canonical split; `split_recomp` is injectivity in inverse form, under the
    digit-below-radix hypotheses. -/
structure NodeCodec (digRadix : Nat → Nat) where
  gateR : Nat
  rawR : Nat
  sqR : Nat
  recomp : NodePieces → Option Node
  split : Node → NodePieces
  split_recomp : ∀ (pc : NodePieces) (n : Node), recomp pc = some n →
    PiecesOK gateR rawR sqR digRadix pc → split n = pc

/-- The carried inputs of the verifier other than the digits: the gate bits (from the message digest) and the raw
    bits and small quotient (from the wire). -/
structure CarryIn where
  gate : Nat
  raw : Nat
  sq : Nat

/-- Delayed splice: the wire's first `GC_LEVEL = 8` layer-3 auth nodes, then the recomposed node (level 8, the root
    child the signature sends). -/
def spliceTop (auth : List Node) (node : Node) : List Node := auth.take GC_LEVEL ++ [node]

/-- The auth path the verifier climbs on layer `l`: the wire's on the merged layers, the spliced one on the top. -/
def authUsed (p : ParsedSig) (l : Nat) (node : Node) : List Node :=
  if htMerged l then htAuthOf p l else spliceTop (htAuthOf p l) node

/-- The least position under WOTS leaf `w` (its address bits, low bits zero). -/
theorem posOfLeaf_lt (w : WotsLeaf) :
    (w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val) * 2 ^ htBitOffset w.l.val < 2 ^ H_TOTAL := by
  have ht := w.tree.isLt
  have hf := w.leaf.isLt
  have hH := htBitOffset_add_height_add_treeBits w.l.val w.l.isLt
  have h1 : w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val < 2 ^ htTreeBits w.l.val * 2 ^ htHeight w.l.val := by
    calc w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val
        < w.tree.val * 2 ^ htHeight w.l.val + 2 ^ htHeight w.l.val := Nat.add_lt_add_left hf _
      _ = (w.tree.val + 1) * 2 ^ htHeight w.l.val := by ring
      _ ≤ 2 ^ htTreeBits w.l.val * 2 ^ htHeight w.l.val := Nat.mul_le_mul_right _ ht
  have h2 : 2 ^ htTreeBits w.l.val * 2 ^ htHeight w.l.val * 2 ^ htBitOffset w.l.val = 2 ^ H_TOTAL := by
    rw [← hH, pow_add, pow_add]; ring
  rw [← h2]
  exact mul_lt_mul_of_pos_right h1 (by positivity)

def posOfLeaf (w : WotsLeaf) : Fin (2 ^ H_TOTAL) :=
  ⟨(w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val) * 2 ^ htBitOffset w.l.val, posOfLeaf_lt w⟩

/-- The signer's target digit for WOTS leaf `w`: digit `w.l` of the canonical split of the circuit's `auth[3][8]`
    under `w` (a function of the planted values and of the leaf address, through the one bit `leaf3 ≥ 256`). -/
def topDigit {digRadix : Nat → Nat} (cc : NodeCodec digRadix) (v : CircuitVals) (w : WotsLeaf) : Nat :=
  (cc.split (gcNodeV v (posOfLeaf w))).digits.getD w.l.val 0

/-! ### 2. The modified verifier (one probe, full counter, digits threaded, delayed splice) -/

/-- One probe of layer `l` with the full counter `ctr` (rejected at or above `ctrMax l`). -/
def probeK (dd : DenseDecoders) (ctrMax : Nat → Nat) (l tree leaf ctr : Nat) (cur : Node × Node) :
    OracleComp HashSpec (Option (WotsDigits × Nat)) :=
  if ctr < ctrMax l then do
    let wAns ← hQuery (wireHWots l tree leaf ctr cur.1 cur.2)
    pure (dd.decodePair l wAns)
  else pure none

/-- The verifier's hypertree loop on the dense design: the leader's loop with one probe per layer, the decoded
    digits accumulated in `ds`, and on the top layer the node recomposed (range-checked) and spliced at level 8. -/
def verifyHtLoopK (dd : DenseDecoders) (recomp : NodePieces → Option Node) (ctrMax : Nat → Nat)
    (p : ParsedSig) (cin : CarryIn) :
    Nat → Nat → Node × Node → List Nat → OracleComp HashSpec (Option (BitVec 256))
  | 0, _, _, _ => pure none
  | rem + 1, remPos, cur, ds => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let ctrL := p.ctrsHt ⟨l, by dsimp only [l]; unfold D_LAYERS; omega⟩
      let res ← probeK dd ctrMax l tree leaf ctrL cur
      match res with
      | none => pure none
      | some (vHt, d) => do
          let chains := reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)
          let leafAns ← verifyLeafM l tree leaf (htVf vHt) chains
          let auth := htAuthOf p l
          if htMerged l then do
            let top ← authClimbM l tree 0 leaf (auth.take (hl - 1)) leafAns
            verifyHtLoopK dd recomp ctrMax p cin rem tree
              (mergedChildren (leaf / 2 ^ (hl - 1)) top (auth.getD (hl - 1) 0)) (ds ++ [d])
          else
            match recomp ⟨cin.gate, cin.raw, ds ++ [d], cin.sq⟩ with
            | none => pure none
            | some node => do
                let top ← authClimbM l tree 0 leaf (spliceTop auth node) leafAns
                pure (some top)

theorem eval_probeK_some (h : Hash) (dd : DenseDecoders) (ctrMax : Nat → Nat) (l tree leaf ctr : Nat)
    (cur : Node × Node) (r : WotsDigits × Nat)
    (hr : evalWithAnswerFn h (probeK dd ctrMax l tree leaf ctr cur) = some r) :
    ctr < ctrMax l ∧ dd.decodePair l (h (wireHWots l tree leaf ctr cur.1 cur.2)) = some r := by
  unfold probeK at hr
  split_ifs at hr with hc
  · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure] at hr
    exact ⟨hc, hr⟩
  · simp at hr

/-! ### 3. The run invariant with the target-aware `wotsBind` -/

/-- The leader's `circuitBind` field, as a predicate. -/
abbrev CircuitBind (h : Hash) (v : CircuitVals) (disclosed : Label → Prop) : Prop :=
  ∀ (q : Query) (s : Site) (xs : List Node),
    frame q = some (s, xs) →
    matchesSite v s (h q) →
    xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, disclosed u

/-- The leader's `GoodVerificationRun` with ONE change: `wotsBind` is stated with the target decoder at the canonical
    digit `topDigit cc v w` (the leader states it with the sparse `decodeHWots`). Every other field is the leader's. -/
structure GoodVerificationRunK (dd : DenseDecoders) (cc : NodeCodec dd.digRadix)
    (h : Hash) (v : CircuitVals) (disclosed : Label → Prop)
    (signedWots : WotsLeaf → Option (Nat × WotsDigits))
    (signedDigests : List GoodDigest) : Prop where
  circuitBind : ∀ (q : Query) (s : Site) (xs : List Node),
    frame q = some (s, xs) →
    matchesSite v s (h q) →
    xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, disclosed u
  wotsBind : ∀ (w : WotsLeaf) (ctr : Nat) (lt rt : Node) (ctr0 : Nat) (cw0 : WotsDigits),
    signedWots w = some (ctr0, cw0) →
    dd.decodeTarget w.l.val (topDigit cc v w) (h (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt)) = some cw0 →
    ctr % 2 ^ 24 = ctr0 ∧ (lt, rt) = honestMsgPair v w
  signedWotsValid : ∀ (w : WotsLeaf) (ctr0 : Nat) (cw0 : WotsDigits),
    signedWots w = some (ctr0, cw0) → wotsValid w.l.val cw0
  bgsLeafDisclosed : ∀ (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID) (leaf : Fin BGS_T)
      (st : Nat) (hst : st ≤ bgsCap BGS_L),
    disclosed (bgsLeafLabel pos s owner leaf st hst) →
    ∃ gd ∈ signedDigests, gd.pos.toNat = pos.val ∧ openOwner gd s = owner ∧ gd.leaves s = leaf ∧
      bgsCap BGS_L - (layerCw gd s.val ⟨5, by decide⟩).val ≤ st
  bgsEdgeDisclosed : ∀ (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID)
      (j : Fin BGS_L) (nodeIdx : Fin (2 ^ (j.val + 1))) (st : Nat) (hst : st ≤ bgsCap j.val),
    disclosed (bgsEdgeLabel pos s owner j nodeIdx st hst) →
    ∃ gd ∈ signedDigests, gd.pos.toNat = pos.val ∧ openOwner gd s = owner ∧
      ((gd.leaves s).val / 2 ^ (4 - j.val) = nodeIdx.val ∨
       (siblingIdx ((gd.leaves s).val / 2 ^ (4 - j.val)) = nodeIdx.val ∧
        bgsCap j.val - (layerCw gd s.val ⟨j.val, by have := j.isLt; unfold BGS_L at *; omega⟩).val ≤ st))
  htDisclosed : ∀ (w : WotsLeaf) (ci : Fin (htL w.l.val)) (st : Nat) (hst : st ≤ htW w.l.val - 1),
    disclosed (htChainLabel w.l w.tree w.leaf ci st hst) →
    ∃ ctr0 cw0, signedWots w = some (ctr0, cw0) ∧
      htW w.l.val - 1 - (cw0 ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_24 w.l.val)⟩).val ≤ st

/-! ### 4. The canonical target digit of a position -/

theorem htBitOffset_le_three (l : Nat) (hl : l < D_LAYERS) : htBitOffset l ≤ htBitOffset 3 := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem div_mul_pow_div_pow {n a c : Nat} (hac : a ≤ c) : n / 2 ^ a * 2 ^ a / 2 ^ c = n / 2 ^ c := by
  have hpa : 0 < 2 ^ a := by positivity
  have hc : 2 ^ c = 2 ^ a * 2 ^ (c - a) := by rw [← pow_add]; congr 1; omega
  rw [hc, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hpa]

theorem posOfLeaf_wotsLeafOfPos_div (l : Fin D_LAYERS) (pos : Fin (2 ^ H_TOTAL)) :
    (posOfLeaf (wotsLeafOfPos l pos)).val / 2 ^ htBitOffset 3 = pos.val / 2 ^ htBitOffset 3 := by
  show (htTree l.val pos.val * 2 ^ htHeight l.val + htLeaf l.val pos.val) * 2 ^ htBitOffset l.val /
    2 ^ htBitOffset 3 = _
  rw [htTree_mul_add_leaf_eq_div]
  exact div_mul_pow_div_pow (htBitOffset_le_three l.val l.isLt)

theorem gcNodeV_congr (v : CircuitVals) {p1 p2 : Fin (2 ^ H_TOTAL)}
    (hp : p1.val / 2 ^ htBitOffset 3 = p2.val / 2 ^ htBitOffset 3) : gcNodeV v p1 = gcNodeV v p2 := by
  unfold gcNodeV
  have key : ∀ (i1 i2 : Nat) (hi1 : i1 < 2 ^ (htHeight 3 - GC_LEVEL)) (hi2 : i2 < 2 ^ (htHeight 3 - GC_LEVEL)),
      i1 = i2 → merkleNodeOf (v.raw (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ GC_LEVEL i1 (by decide) hi1)) =
        merkleNodeOf (v.raw (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ GC_LEVEL i2 (by decide) hi2)) := by
    rintro i1 _ _ _ rfl; rfl
  exact key _ _ _ _ (by rw [hp])

/-- On every layer of position `pos`, the target digit is digit `l` of the canonical split of `gcNodeV v pos`. -/
theorem topDigit_wotsLeafOfPos {digRadix : Nat → Nat} (cc : NodeCodec digRadix) (v : CircuitVals)
    (l : Fin D_LAYERS) (pos : Fin (2 ^ H_TOTAL)) :
    topDigit cc v (wotsLeafOfPos l pos) = (cc.split (gcNodeV v pos)).digits.getD l.val 0 := by
  show (cc.split (gcNodeV v (posOfLeaf (wotsLeafOfPos l pos)))).digits.getD l.val 0 = _
  rw [gcNodeV_congr v (posOfLeaf_wotsLeafOfPos_div l pos)]

/-- The spliced path carries the node at level `GC_LEVEL`. -/
theorem spliceTop_getD (auth : List Node) (node : Node) (hlen : GC_LEVEL ≤ auth.length) :
    (spliceTop auth node).getD GC_LEVEL 0 = node := by
  have htk : (auth.take GC_LEVEL).length = GC_LEVEL := by rw [List.length_take]; omega
  unfold spliceTop
  rw [getD_append_rightK _ _ _ _ htk.le, htk, Nat.sub_self]
  rfl

/-- The node equation: a spliced path equal to the canonical layer-3 path carries the canonical `auth[3][8]`. -/
theorem node_eq_gcNodeV {v : CircuitVals} (pos : Fin (2 ^ H_TOTAL)) {auth : List Node} {node : Node}
    (l : Fin D_LAYERS) (hl3 : l.val = 3) (hlen : GC_LEVEL ≤ auth.length)
    (heq : spliceTop auth node =
      htAuthPath v l (wotsLeafOfPos l pos).tree (wotsLeafOfPos l pos).leaf (htHeight l.val) le_rfl) :
    node = gcNodeV v pos := by
  have hl : l = ⟨3, by decide⟩ := Fin.ext hl3
  subst hl
  have h1 := spliceTop_getD auth node hlen
  rw [heq] at h1
  exact h1.symm.trans (htAuthPiece_three_gc v pos)

/-! ### 5. The leader's per-layer backward lemmas, with `circuitBind` as the only hypothesis -/

theorem chainM_ht_backwardK {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    (hcb : CircuitBind h v disclosed)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) :
    ∀ steps start (hst : start + steps ≤ htW l.val - 1) (nd : Node),
      evalWithAnswerFn h (chainM l.val tree.val leaf.val ci.val start steps nd) =
        labelNode v (htChainLabel l tree leaf ci (start + steps) hst) →
      disclosed (htChainLabel l tree leaf ci (start + steps) hst) →
      nd = labelNode v (htChainLabel l tree leaf ci start (by omega)) ∧
      disclosed (htChainLabel l tree leaf ci start (by omega)) := by
  intro steps
  induction steps with
  | zero =>
    intro start hst nd heq hdisc
    simp only [chainM, evalWithAnswerFn_pure, Nat.add_zero] at heq hdisc ⊢
    exact ⟨heq, hdisc⟩
  | succ steps ih =>
    intro start hst nd heq hdisc
    simp only [chainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    have hstepEq : evalWithAnswerFn h (chainM l.val tree.val leaf.val ci.val (start + 1) steps
        (chainRed start (h (wireF l.val tree.val leaf.val ci.val start nd)))) =
        labelNode v (htChainLabel l tree leaf ci (start + 1 + steps) (by omega)) := by
      rw [heq]; simp only [hadd]
    have hstepDisc : disclosed (htChainLabel l tree leaf ci (start + 1 + steps) (by omega)) := by
      simpa only [hadd] using hdisc
    obtain ⟨hmid, _⟩ := ih (start + 1) (by omega) _ hstepEq hstepDisc
    let s : Site := .htF l tree leaf ci ⟨start, by omega⟩
    have hfr : frame (wireF l.val tree.val leaf.val ci.val start nd) = some (s, [nd]) := by
      have hsq : siteQuery s [nd] = wireF l.val tree.val leaf.val ci.val start nd := rfl
      rw [← hsq]; exact frame_siteQuery s [nd] rfl
    have hne : s ≠ topRootSite := by intro hc; dsimp only [s, topRootSite] at hc; cases hc
    have hmatch : matchesSite v s (h (wireF l.val tree.val leaf.val ci.val start nd)) := by
      apply matchesSite_of_red hne
      rw [siteRed_htF]; exact hmid
    obtain ⟨hxs, hpd⟩ := hcb _ s [nd] hfr hmatch
    simp only [s, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ (by simp [s, parents])⟩

theorem eval_goChains_specK (h : Hash) (layer tree leaf maxStep : Nat)
    (vf : Nat → Nat) :
    ∀ (cs : List Node) (ci : Nat) (acc : List Node),
      evalWithAnswerFn h (verifyLeafM.goChains layer tree leaf vf maxStep ci cs acc) =
        acc.reverse ++ (List.finRange cs.length).map fun i =>
          evalWithAnswerFn h (chainM layer tree leaf (ci + i.val)
            (maxStep - vf (ci + i.val)) (vf (ci + i.val)) cs[i.val]) := by
  intro cs
  induction cs with
  | nil => intro ci acc; simp [verifyLeafM.goChains]
  | cons nd rest ih =>
    intro ci acc
    simp only [verifyLeafM.goChains, evalWithAnswerFn_bind]
    rw [ih (ci + 1), List.reverse_cons, List.append_assoc, List.singleton_append]
    apply congrArg (acc.reverse ++ ·)
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      cases i with
      | zero => simp
      | succ j =>
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_finRange]
        congr 1; simp [show ci + 1 + j = ci + (j + 1) by omega]

theorem authClimbM_ht_backwardK {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    (hcb : CircuitBind h v disclosed)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) :
    ∀ (auth : List Node) (lvl nidx : Nat) (hl : lvl + auth.length ≤ htHeight l.val)
      (hn : nidx < 2 ^ (htHeight l.val - lvl)) (cur : BitVec 256),
      matchesSite v (htTreeLabel l tree (lvl + auth.length) (nidx / 2 ^ auth.length) hl
          (by have := div_pow_ltK hn (by omega : auth.length ≤ htHeight l.val - lvl)
              rwa [show htHeight l.val - lvl - auth.length = htHeight l.val - (lvl + auth.length) by omega] at this))
        (evalWithAnswerFn h (authClimbM l.val tree.val lvl nidx auth cur)) →
      matchesSite v (htTreeLabel l tree lvl nidx (by omega) hn) cur ∧
      auth = (List.finRange auth.length).map fun i =>
        labelNode v (.inr (htTreeLabel l tree (lvl + i.val) (siblingIdx (nidx / 2 ^ i.val)) (by omega)
          (by have := siblingIdx_div_pow_lt hn (by omega : i.val < htHeight l.val - lvl)
              rwa [show htHeight l.val - lvl - i.val = htHeight l.val - (lvl + i.val) by omega] at this))) := by
  intro auth
  induction auth with
  | nil =>
    intro lvl nidx hl hn cur hmatch
    simp only [authClimbM, evalWithAnswerFn_pure, List.length_nil, Nat.add_zero, pow_zero,
      Nat.div_one] at hmatch
    exact ⟨hmatch, rfl⟩
  | cons sib rest ih =>
    intro lvl nidx hl hn cur hmatch
    have hl' : lvl + rest.length + 1 ≤ htHeight l.val := by simp only [List.length_cons] at hl; omega
    simp only [authClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hmatch
    have hn2 : nidx / 2 < 2 ^ (htHeight l.val - (lvl + 1)) := by
      have := div_pow_ltK hn (by omega : 1 ≤ htHeight l.val - lvl)
      rwa [show htHeight l.val - (lvl + 1) = htHeight l.val - lvl - 1 by omega]
    set left := if nidx % 2 = 0 then merkleNodeOf cur else sib
    set right := if nidx % 2 = 0 then sib else merkleNodeOf cur
    have hEqNext :
        matchesSite v (htTreeLabel l tree (lvl + 1 + rest.length) ((nidx / 2) / 2 ^ rest.length) (by omega)
            (by have := div_pow_ltK hn2 (by omega : rest.length ≤ htHeight l.val - (lvl + 1))
                rwa [show htHeight l.val - (lvl + 1) - rest.length = htHeight l.val - (lvl + 1 + rest.length) by omega] at this))
          (evalWithAnswerFn h (authClimbM l.val tree.val (lvl + 1) (nidx / 2) rest
            (h (wireH l.val tree.val (nidx / 2) lvl left right)))) := by
      have h1 : lvl + (sib :: rest).length = lvl + 1 + rest.length := by simp; omega
      have h2 : nidx / 2 ^ (sib :: rest).length = (nidx / 2) / 2 ^ rest.length := by
        rw [Nat.div_div_eq_div_mul, List.length_cons, pow_succ']
      have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ htHeight l.val) (ha2 : a2 ≤ htHeight l.val)
          (hb1 : b1 < 2 ^ (htHeight l.val - a1)) (hb2 : b2 < 2 ^ (htHeight l.val - a2)),
          a1 = a2 → b1 = b2 →
          htTreeLabel l tree a1 b1 ha1 hb1 = htTreeLabel l tree a2 b2 ha2 hb2 := by
        rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
      rw [hfn _ _ _ _ _ _ _ _ h1.symm h2.symm]
      exact hmatch
    obtain ⟨hmid, hrest⟩ := ih (lvl + 1) (nidx / 2) (by omega) hn2 _ hEqNext
    let hFin : Fin (htHeight l.val) := ⟨lvl, by omega⟩
    let idxFin : Fin (2 ^ (htHeight l.val - 1 - hFin.val)) :=
      ⟨nidx / 2, by rwa [show htHeight l.val - 1 - hFin.val = htHeight l.val - (lvl + 1) by dsimp only [hFin]; omega]⟩
    let s : Site := .htH l tree hFin idxFin
    have hfr : frame (wireH l.val tree.val (nidx / 2) lvl left right) = some (s, [left, right]) := by
      have hsq : siteQuery s [left, right] = wireH l.val tree.val (nidx / 2) lvl left right := rfl
      rw [← hsq]; exact frame_siteQuery s [left, right] rfl
    have hsSite : htTreeLabel l tree (lvl + 1) (nidx / 2) (by omega) hn2 = s := rfl
    rw [hsSite] at hmid
    obtain ⟨hxs, _⟩ := hcb _ s [left, right] hfr hmid
    simp only [s, hFin, idxFin, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    obtain ⟨hL, hR⟩ := hxs
    have hneT : htTreeLabel l tree lvl nidx (by omega) hn ≠ topRootSite :=
      htTreeLabel_ne_top l tree lvl nidx _ hn (by omega)
    have hcur_sib : matchesSite v (htTreeLabel l tree lvl nidx (by omega) hn) cur ∧
        sib = labelNode v (.inr (htTreeLabel l tree lvl (siblingIdx nidx) (by omega)
          (siblingIdx_lt_pow (by omega) hn))) := by
      have hfn : ∀ (b1 b2 : Nat) (hb1 : b1 < 2 ^ (htHeight l.val - lvl)) (hb2 : b2 < 2 ^ (htHeight l.val - lvl)),
          b1 = b2 → htTreeLabel l tree lvl b1 (by omega) hb1 = htTreeLabel l tree lvl b2 (by omega) hb2 := by
        rintro b1 _ _ _ rfl; rfl
      by_cases hmod : nidx % 2 = 0
      · have h2m : 2 * (nidx / 2) = nidx := by omega
        have h2m1 : 2 * (nidx / 2) + 1 = siblingIdx nidx := by simp [siblingIdx, hmod]; omega
        simp only [left, right, hmod, ↓reduceIte] at hL hR
        refine ⟨matchesSite_of_red hneT ?_, hR.trans (congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ h2m1))⟩
        rw [siteRed_htTreeLabel]
        exact hL.trans (congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ h2m))
      · have h2m : 2 * (nidx / 2) = siblingIdx nidx := by simp [siblingIdx, hmod]; omega
        have h2m1 : 2 * (nidx / 2) + 1 = nidx := by omega
        simp only [left, right, hmod, ↓reduceIte] at hL hR
        refine ⟨matchesSite_of_red hneT ?_, hL.trans (congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ h2m))⟩
        rw [siteRed_htTreeLabel]
        exact hR.trans (congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ h2m1))
    refine ⟨hcur_sib.1, ?_⟩
    have hmap : ∀ m (hm : lvl + m ≤ htHeight l.val) (hmEq : m = rest.length + 1),
        (List.finRange m).map (fun i : Fin m =>
          labelNode v (.inr (htTreeLabel l tree (lvl + i.val) (siblingIdx (nidx / 2 ^ i.val)) (by omega)
            (by have hi := i.isLt
                have := siblingIdx_div_pow_lt hn (by omega : i.val < htHeight l.val - lvl)
                rwa [show htHeight l.val - lvl - i.val = htHeight l.val - (lvl + i.val) by omega] at this)))) =
        labelNode v (.inr (htTreeLabel l tree lvl (siblingIdx nidx) (by omega) (siblingIdx_lt_pow (by omega) hn))) ::
        (List.finRange rest.length).map (fun i =>
          labelNode v (.inr (htTreeLabel l tree (lvl + 1 + i.val) (siblingIdx ((nidx / 2) / 2 ^ i.val)) (by omega)
            (by have hi := i.isLt
                have := siblingIdx_div_pow_lt hn2 (by omega : i.val < htHeight l.val - (lvl + 1))
                rwa [show htHeight l.val - (lvl + 1) - i.val = htHeight l.val - (lvl + 1 + i.val) by omega] at this)))) := by
      intro m hm hmEq; subst hmEq; rw [map_finRange_succ_consK]; apply congrArg₂ List.cons
      · simp only [Nat.add_zero, pow_zero, Nat.div_one]
      · apply List.map_congr_left; intro i _
        have h1 : lvl + (i.val + 1) = lvl + 1 + i.val := by omega
        have h2 : siblingIdx (nidx / 2 ^ (i.val + 1)) = siblingIdx ((nidx / 2) / 2 ^ i.val) := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ htHeight l.val) (ha2 : a2 ≤ htHeight l.val)
            (hb1 : b1 < 2 ^ (htHeight l.val - a1)) (hb2 : b2 < 2 ^ (htHeight l.val - a2)),
            a1 = a2 → b1 = b2 →
            htTreeLabel l tree a1 b1 ha1 hb1 = htTreeLabel l tree a2 b2 ha2 hb2 := by
          rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
        exact congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ _ _ _ _ h1 h2)
    rw [hmap (sib :: rest).length hl rfl, hcur_sib.2]; exact congrArg (List.cons _) hrest

/-- The leader's `verifyLeafClimb_ht_backward`, with `circuitBind` as the only hypothesis. -/
theorem verifyLeafClimb_ht_backwardK {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    (hcb : CircuitBind h v disclosed)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (hpres : leaf.val < htN l.val) (vHt : WotsDigits)
    (hvValid : wotsValid l.val vHt)
    (chains auth : List Node) (k : Nat) (hk : k ≤ htHeight l.val)
    (hchLen : chains.length = htL l.val) (hauthLen : auth.length = k)
    (hroot : matchesSite v (htTreeLabel l tree k (leaf.val / 2 ^ k) hk
        (by have := div_pow_ltK leaf.isLt hk; exact this))
        (evalWithAnswerFn h (authClimbM l.val tree.val 0 leaf.val auth
          (evalWithAnswerFn h (verifyLeafM l.val tree.val leaf.val (htVf vHt) chains))))) :
    auth = htAuthPath v l tree leaf k hk ∧
    chains = htSavedChains v l tree leaf vHt ∧
    ∀ ci : Fin (htL l.val), disclosed (htChainLabel l tree leaf ci
      (htW l.val - 1 - (vHt ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_24 l.val)⟩).val) (Nat.sub_le _ _)) := by
  unfold verifyLeafM at hroot
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hroot
  set endpoints := evalWithAnswerFn h (verifyLeafM.goChains l.val tree.val leaf.val (htVf vHt) (htW l.val - 1) 0 chains [])
    with hend_def
  have hclimb : matchesSite v (htTreeLabel l tree (0 + auth.length) (leaf.val / 2 ^ auth.length) (by omega)
        (by have := div_pow_ltK leaf.isLt (by omega : auth.length ≤ htHeight l.val)
            rwa [Nat.zero_add]))
      (evalWithAnswerFn h (authClimbM l.val tree.val 0 leaf.val auth
        (h (wireWotsLeaf l.val tree.val leaf.val endpoints)))) := by
    have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ htHeight l.val) (ha2 : a2 ≤ htHeight l.val)
        (hb1 : b1 < 2 ^ (htHeight l.val - a1)) (hb2 : b2 < 2 ^ (htHeight l.val - a2)),
        a1 = a2 → b1 = b2 →
        htTreeLabel l tree a1 b1 ha1 hb1 = htTreeLabel l tree a2 b2 ha2 hb2 := by
      rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
    rw [hfn _ k _ (leaf.val / 2 ^ k) _ hk _ (by have := div_pow_ltK leaf.isLt hk; exact this)
      (by omega) (by rw [hauthLen])]
    exact hroot
  obtain ⟨hleafMatch, hauthEq⟩ := authClimbM_ht_backwardK hcb l tree auth 0 leaf.val (by omega)
    (by simp only [Nat.sub_zero]; exact leaf.isLt) _ hclimb
  have hendSpec := eval_goChains_specK h l.val tree.val leaf.val (htW l.val - 1) (htVf vHt) chains 0 []
  simp only [List.reverse_nil, List.nil_append, Nat.zero_add] at hendSpec
  rw [← hend_def] at hendSpec
  have hendLen : endpoints.length = htL l.val := by rw [hendSpec]; simp [hchLen]
  let sLeaf : Site := .htLeaf l tree leaf
  have hfrLeaf : frame (wireWotsLeaf l.val tree.val leaf.val endpoints) = some (sLeaf, endpoints) :=
    frame_siteQuery sLeaf endpoints (by simp [sLeaf, hendLen, htLeafArity, hpres])
  obtain ⟨hendEq, hendDisc⟩ := hcb _ sLeaf endpoints hfrLeaf hleafMatch
  have hchainsStep : ∀ ci : Fin (htL l.val),
      chains[ci.val]'(by omega) = labelNode v (htChainLabel l tree leaf ci
        (htW l.val - 1 - (vHt ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_24 l.val)⟩).val) (Nat.sub_le _ _)) ∧
      disclosed (htChainLabel l tree leaf ci
        (htW l.val - 1 - (vHt ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_24 l.val)⟩).val) (Nat.sub_le _ _)) := by
    intro ci
    have h23 : ci.val < 24 := lt_of_lt_of_le ci.isLt (Codebook.htL_le_24 l.val)
    have hciLen : ci.val < endpoints.length := by omega
    have hget : endpoints[ci.val]'hciLen = labelNode v (htChainLabel l tree leaf ci (htW l.val - 1) le_rfl) := by
      have hg := congrArg (fun l : List Node => l[ci.val]?) hendEq
      simp only [List.getElem?_eq_getElem hciLen, sLeaf, parents_htLeaf_present l tree leaf hpres, List.getElem?_map,
        List.getElem?_eq_getElem (by simp : ci.val < (List.finRange (htL l.val)).length),
        List.getElem_finRange, Option.map_some, Option.some.injEq] at hg
      exact hg
    have hget2 : endpoints[ci.val]'hciLen =
        evalWithAnswerFn h (chainM l.val tree.val leaf.val ci.val
          (htW l.val - 1 - (vHt ⟨ci.val, h23⟩).val) (vHt ⟨ci.val, h23⟩).val (chains[ci.val]'(by omega))) := by
      have hg := congrArg (fun l : List Node => l[ci.val]?) hendSpec
      have hfinLen : ci.val < (List.finRange chains.length).length := by simp [hchLen]
      rw [List.getElem?_eq_getElem hciLen, List.getElem?_map, List.getElem?_eq_getElem hfinLen,
          List.getElem_finRange, Option.map_some] at hg
      injection hg with hg'
      simp only [Fin.val_cast, htVf, h23, ↓reduceDIte] at hg'
      exact hg'
    have hvLe : (vHt ⟨ci.val, h23⟩).val ≤ htW l.val - 1 := by
      have := hvValid.1 ⟨ci.val, h23⟩; omega
    have haddMax : htW l.val - 1 - (vHt ⟨ci.val, h23⟩).val + (vHt ⟨ci.val, h23⟩).val = htW l.val - 1 := by omega
    have hchEq : evalWithAnswerFn h (chainM l.val tree.val leaf.val ci.val
        (htW l.val - 1 - (vHt ⟨ci.val, h23⟩).val) (vHt ⟨ci.val, h23⟩).val (chains[ci.val]'(by omega))) =
        labelNode v (htChainLabel l tree leaf ci
          (htW l.val - 1 - (vHt ⟨ci.val, h23⟩).val + (vHt ⟨ci.val, h23⟩).val) (by omega)) := by
      rw [← hget2, hget]; simp only [haddMax]
    have hdiscMax : disclosed (htChainLabel l tree leaf ci
        (htW l.val - 1 - (vHt ⟨ci.val, h23⟩).val + (vHt ⟨ci.val, h23⟩).val) (by omega)) := by
      have hm : htChainLabel l tree leaf ci (htW l.val - 1) le_rfl ∈ parents sLeaf := by
        simp only [sLeaf, parents_htLeaf_present l tree leaf hpres, List.mem_map]
        exact ⟨ci, List.mem_finRange ci, rfl⟩
      simpa only [haddMax] using hendDisc _ hm
    exact chainM_ht_backwardK hcb l tree leaf ci (vHt ⟨ci.val, h23⟩).val
      (htW l.val - 1 - (vHt ⟨ci.val, h23⟩).val) (by omega) _ hchEq hdiscMax
  refine ⟨?_, ?_, fun ci => (hchainsStep ci).2⟩
  · rw [hauthEq]; unfold htAuthPath
    exact map_finRange_congrK hauthLen _ _ (fun i _ _ => by simp only [Nat.zero_add])
  · apply List.ext_getElem
    · simp [hchLen, htSavedChains]
    · intro i h1 h2
      simp only [htSavedChains, List.getElem_map, List.getElem_finRange]
      exact (hchainsStep ⟨i, by omega⟩).1

/-! ### 6. What the backward argument concludes -/

/-- Layer `l` of position `pos`: the signer's leaf is signed with `(ctr0, cw0)`, the transmitted counter IS `ctr0`
    (full counter), the signer's own digest query decodes to `(cw0, target digit)`, and the chains and the auth path
    the verifier used are the canonical ones (on layer 3 the spliced path with the canonical node). -/
def LayerOK (dd : DenseDecoders) (cc : NodeCodec dd.digRadix) (h : Hash) (v : CircuitVals)
    (signedWots : WotsLeaf → Option (Nat × WotsDigits)) (p : ParsedSig) (pos : Fin (2 ^ H_TOTAL))
    (l : Fin D_LAYERS) : Prop :=
  let w := wotsLeafOfPos l pos
  ∃ ctr0 cw0,
    signedWots w = some (ctr0, cw0) ∧
    p.ctrsHt l = ctr0 ∧
    dd.decodePair l.val (h (wireHWots l.val w.tree.val w.leaf.val ctr0 (honestMsgPair v w).1 (honestMsgPair v w).2)) =
      some (cw0, topDigit cc v w) ∧
    reconstructWotsChains l.val cw0 (htStep1Of p l.val) (htOthersOf p l.val) = htSavedChains v l w.tree w.leaf cw0 ∧
    authUsed p l.val (gcNodeV v pos) = htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl

/-- The top node: the transmitted gate bits, raw bits and small quotient are those of the canonical split of
    `auth[3][8]`, and the recomposition of the canonical split is the canonical node. -/
def TopOK {digRadix : Nat → Nat} (cc : NodeCodec digRadix) (v : CircuitVals) (cin : CarryIn)
    (pos : Fin (2 ^ H_TOTAL)) : Prop :=
  cin.gate = (cc.split (gcNodeV v pos)).gate ∧
  cin.raw = (cc.split (gcNodeV v pos)).raw ∧
  cin.sq = (cc.split (gcNodeV v pos)).sq ∧
  cc.recomp (cc.split (gcNodeV v pos)) = some (gcNodeV v pos)

/-! ### 7. The backward argument (all four layers) -/

theorem verifyHtLoopK_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (dd : DenseDecoders) (cc : NodeCodec dd.digRadix) (ctrMax : Nat → Nat)
    (hctrMax : ∀ l, ctrMax l ≤ 2 ^ 24)
    (hrun : GoodVerificationRunK dd cc h v disclosed signedWots signedDigests)
    (p : ParsedSig) (cin : CarryIn) (hcin : cin.gate < cc.gateR ∧ cin.raw < cc.rawR ∧ cin.sq < cc.sqR)
    (pos : Fin (2 ^ H_TOTAL)) (hpos : pos.val < POS_LIMIT) (children : Node × Node) (topRoot : BitVec 256)
    (hver : evalWithAnswerFn h (verifyHtLoopK dd cc.recomp ctrMax p cin D_LAYERS pos.val children []) =
      some topRoot)
    (htop : pkRootOf topRoot = pkRootOf (v.av topRootSite)) :
    children = forestChildren v pos ∧
    TopOK cc v cin pos ∧
    ∀ l : Fin D_LAYERS, LayerOK dd cc h v signedWots p pos l := by
  have hcb : CircuitBind h v disclosed := hrun.circuitBind
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ D_LAYERS) (cur : Node × Node) (ds : List Nat),
      ds.length = D_LAYERS - rem →
      (∀ i, i < ds.length → ds.getD i 0 < dd.digRadix i) →
      evalWithAnswerFn h (verifyHtLoopK dd cc.recomp ctrMax p cin rem
        (pos.val / 2 ^ htBitOffset (D_LAYERS - rem)) cur ds) = some topRoot →
      cur = curPairK v pos rem hrem ∧
      (∃ rest, ds ++ rest = (cc.split (gcNodeV v pos)).digits) ∧
      TopOK cc v cin pos ∧
      ∀ i : Fin rem, LayerOK dd cc h v signedWots p pos
        ⟨D_LAYERS - rem + i.val, by unfold D_LAYERS at hrem ⊢; omega⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro _ cur ds _ _ heq
      simp [verifyHtLoopK] at heq
    | succ rem ih =>
      intro hrem cur ds hdsLen hdsR heq
      unfold verifyHtLoopK at heq
      rw [evalWithAnswerFn_bind] at heq
      set l : Fin D_LAYERS := ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS at *; omega⟩
      have hl_eq : l.val = D_LAYERS - (rem + 1) := rfl
      set w := wotsLeafOfPos l pos
      have htree_eq : (pos.val / 2 ^ htBitOffset l.val) / 2 ^ htHeight l.val = w.tree.val := by
        rw [ht_remPos_div]; rfl
      have hleaf_eq : (pos.val / 2 ^ htBitOffset l.val) % 2 ^ htHeight l.val = w.leaf.val := by
        rw [ht_remPos_mod]; rfl
      simp only [show D_LAYERS - (rem + 1) = l.val from rfl] at heq
      simp only [htree_eq, hleaf_eq] at heq
      split at heq
      · simp at heq
      · rename_i vHt d hres0
        -- the single probe: the full counter is in range and the pair decoder gave `(vHt, d)`
        obtain ⟨hctrLt, hdec⟩ := eval_probeK_some h dd ctrMax _ _ _ _ _ _ hres0
        have hvValid : wotsValid l.val vHt := dd.word_valid _ _ _ _ hdec
        have hdLt : d < dd.digRadix l.val := dd.digit_lt _ _ _ _ hdec
        have hds' : ∀ i, i < (ds ++ [d]).length → (ds ++ [d]).getD i 0 < dd.digRadix i := by
          intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < ds.length
          · rw [getD_append_leftK _ _ _ _ hlt]; exact hdsR i hlt
          · have hieq : i = ds.length := by omega
            rw [hieq, getD_append_rightK _ _ _ _ (le_refl _), Nat.sub_self]
            have hdl : ds.length = l.val := hdsLen
            rw [hdl]
            exact hdLt
        rw [evalWithAnswerFn_bind] at heq
        set chains := reconstructWotsChains l.val vHt (htStep1Of p l.val) (htOthersOf p l.val)
        set leafAns := evalWithAnswerFn h (verifyLeafM l.val w.tree.val w.leaf.val (htVf vHt) chains)
        have hchLen : chains.length = htL l.val :=
          length_reconstructWotsChains l.val vHt _ (length_htOthersOf p l.val)
        have hauthLen : (htAuthOf p l.val).length = htHeight l.val := length_htAuthOf p l.val
        have hhpos := htHeight_pos l.val
        -- the per-layer localization, from the layer's top; it also returns the digit prefix and the node facts
        -- established by the layers above (for layer 3: by its own root binding)
        have hlayerCore : authUsed p l.val (gcNodeV v pos) = htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl ∧
            chains = htSavedChains v l w.tree w.leaf vHt ∧
            (∀ ci : Fin (htL l.val), disclosed (htChainLabel l w.tree w.leaf ci
              (htW l.val - 1 - (vHt ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_24 l.val)⟩).val)
              (Nat.sub_le _ _))) ∧
            (∃ rest, ds ++ [d] ++ rest = (cc.split (gcNodeV v pos)).digits) ∧
            TopOK cc v cin pos ∧
            (0 < rem → ∃ (hrem' : rem ≤ D_LAYERS), ∀ i : Fin rem, LayerOK dd cc h v signedWots p pos
              ⟨D_LAYERS - rem + i.val, by unfold D_LAYERS at hrem' ⊢; omega⟩) := by
          by_cases hm : l.val < 3
          · have hmb : htMerged l.val = true := by simp [htMerged, hm]
            simp only [hmb, ↓reduceIte, evalWithAnswerFn_bind] at heq
            set top := evalWithAnswerFn h (authClimbM l.val w.tree.val 0 w.leaf.val
              ((htAuthOf p l.val).take (htHeight l.val - 1)) leafAns)
            have hrem0 : 0 < rem := by have : D_LAYERS = 4 := rfl; dsimp only [l] at hm; omega
            have htreeNext : w.tree.val = pos.val / 2 ^ htBitOffset (D_LAYERS - rem) := by
              have hsucc : l.val + 1 = D_LAYERS - rem := by dsimp only [l]; unfold D_LAYERS at hrem ⊢; omega
              change htTree l.val pos.val = pos.val / 2 ^ htBitOffset (D_LAYERS - rem)
              rw [← hsucc]
              exact ht_remPos_next l.val hm pos.val
            rw [htreeNext] at heq
            have hlen' : (ds ++ [d]).length = D_LAYERS - rem := by
              rw [List.length_append, List.length_singleton, hdsLen]; unfold D_LAYERS at hrem ⊢; omega
            -- the layers above first: their facts include the node equation and the digit prefix
            obtain ⟨hreqNext, hprefNext, htopNext, hlayersNext⟩ := ih (by omega) _ (ds ++ [d]) hlen' hds' heq
            have hne4 : rem ≠ D_LAYERS := by unfold D_LAYERS at hrem ⊢; omega
            have hcp : curPairK v pos rem (by omega) = htTreeChildren v l w.tree := by
              have hrem0' : rem ≠ 0 := by omega
              simp only [curPairK, hne4, hrem0', ↓reduceIte]
              exact htTreeChildren_congrK v pos _ _ (Fin.ext (by dsimp only [l]; unfold D_LAYERS at hrem ⊢; omega))
            rw [hcp] at hreqNext
            have hdivLt : w.leaf.val / 2 ^ (htHeight l.val - 1) < 2 := by
              apply Nat.div_lt_of_lt_mul
              rw [← pow_succ, show htHeight l.val - 1 + 1 = htHeight l.val by omega]; exact w.leaf.isLt
            have hfnT : ∀ (a b : Nat) (ha : a < 2 ^ (htHeight l.val - (htHeight l.val - 1)))
                (hb : b < 2 ^ (htHeight l.val - (htHeight l.val - 1))), a = b →
                htTreeLabel l w.tree (htHeight l.val - 1) a (Nat.sub_le _ _) ha =
                  htTreeLabel l w.tree (htHeight l.val - 1) b (Nat.sub_le _ _) hb := by rintro a _ _ _ rfl; rfl
            have hb1 : 1 < 2 ^ (htHeight l.val - (htHeight l.val - 1)) := by
              rw [show htHeight l.val - (htHeight l.val - 1) = 1 by omega]; decide
            have hts : merkleNodeOf top = labelNode v (.inr (htTreeLabel l w.tree (htHeight l.val - 1)
                  (w.leaf.val / 2 ^ (htHeight l.val - 1)) (Nat.sub_le _ _)
                  (by have := div_pow_ltK w.leaf.isLt (Nat.sub_le (htHeight l.val) 1); exact this))) ∧
                (htAuthOf p l.val).getD (htHeight l.val - 1) 0 = labelNode v (.inr (htTreeLabel l w.tree
                  (htHeight l.val - 1) (siblingIdx (w.leaf.val / 2 ^ (htHeight l.val - 1))) (Nat.sub_le _ _)
                  (siblingIdx_div_pow_lt w.leaf.isLt (by omega)))) := by
              unfold mergedChildren htTreeChildren at hreqNext
              have h01 : w.leaf.val / 2 ^ (htHeight l.val - 1) = 0 ∨ w.leaf.val / 2 ^ (htHeight l.val - 1) = 1 := by
                generalize w.leaf.val / 2 ^ (htHeight l.val - 1) = q at hdivLt ⊢; omega
              rcases h01 with h0 | h1
              · simp only [h0, Nat.zero_mod, ↓reduceIte, Prod.mk.injEq] at hreqNext
                refine ⟨hreqNext.1.trans (congrArg (fun x => labelNode v (.inr x)) (hfnT _ _ _ _ h0.symm)),
                  hreqNext.2.trans (congrArg (fun x => labelNode v (.inr x)) (hfnT _ _ _ _ ?_))⟩
                rw [h0]; rfl
              · simp only [h1, Nat.one_mod, one_ne_zero, ↓reduceIte, Prod.mk.injEq] at hreqNext
                refine ⟨hreqNext.2.trans (congrArg (fun x => labelNode v (.inr x)) (hfnT _ _ _ _ h1.symm)),
                  hreqNext.1.trans (congrArg (fun x => labelNode v (.inr x)) (hfnT _ _ _ _ ?_))⟩
                rw [h1]; rfl
            have hneT : htTreeLabel l w.tree (htHeight l.val - 1) (w.leaf.val / 2 ^ (htHeight l.val - 1))
                (Nat.sub_le _ _) (by have := div_pow_ltK w.leaf.isLt (Nat.sub_le (htHeight l.val) 1); exact this) ≠
                topRootSite := htTreeLabel_ne_top l w.tree _ _ _ _ (by omega)
            have hmatchTop : matchesSite v (htTreeLabel l w.tree (htHeight l.val - 1)
                (w.leaf.val / 2 ^ (htHeight l.val - 1)) (Nat.sub_le _ _)
                (by have := div_pow_ltK w.leaf.isLt (Nat.sub_le (htHeight l.val) 1); exact this)) top := by
              apply matchesSite_of_red hneT
              exact (congrFun (siteRed_htTreeLabel _ _ _ _ _ _) top).trans hts.1
            have hTakeLen : ((htAuthOf p l.val).take (htHeight l.val - 1)).length = htHeight l.val - 1 := by
              simp [hauthLen]
            obtain ⟨hauthT, hchEq, hdisc⟩ := verifyLeafClimb_ht_backwardK hcb l w.tree w.leaf
              (htLeaf_lt_htN_of_lt_posLimit pos.isLt hpos l) vHt hvValid chains
              _ (htHeight l.val - 1) (Nat.sub_le _ _) hchLen hTakeLen hmatchTop
            refine ⟨?_, hchEq, hdisc, hprefNext, htopNext, fun _ => ⟨by omega, hlayersNext⟩⟩
            · have hau : authUsed p l.val (gcNodeV v pos) = htAuthOf p l.val := by simp [authUsed, hmb]
              rw [hau]
              have hsplit : htAuthOf p l.val =
                  (htAuthOf p l.val).take (htHeight l.val - 1) ++ [(htAuthOf p l.val).getD (htHeight l.val - 1) 0] :=
                (take_append_getD_eqK _ _ _ (by rw [hauthLen]; omega)).symm
              have hfnA : ∀ (a b : Nat) (ha : a ≤ htHeight l.val) (hb : b ≤ htHeight l.val), a = b →
                  htAuthPath v l w.tree w.leaf a ha = htAuthPath v l w.tree w.leaf b hb := by rintro a _ _ _ rfl; rfl
              rw [hsplit, hauthT, hts.2, hfnA (htHeight l.val) (htHeight l.val - 1 + 1) le_rfl (by omega) (by omega)]
              refine Eq.trans ?_ (htAuthPath_succ v l w.tree w.leaf (htHeight l.val - 1) (by omega)).symm
              exact congrArg (fun x => _ ++ [x]) (labelNode_htTreeLabel _ _ _ _ _ _ _)
          · have hmb : htMerged l.val = false := by simp [htMerged, hm]
            simp only [hmb, Bool.false_eq_true, ↓reduceIte] at heq
            split at heq
            · simp at heq
            · rename_i node hnode
              simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.some.injEq] at heq
              have hl3 : l.val = 3 := by dsimp only [l] at hm ⊢; unfold D_LAYERS at hrem hm ⊢; omega
              have hrem0 : rem = 0 := by have : D_LAYERS = 4 := rfl; dsimp only [l] at hl3; omega
              have htree0 : w.tree.val = 0 := by
                change htTree l.val pos.val = 0
                rw [hl3]; exact htTree_three_eq_zero pos.isLt
              have hdiv0 : w.leaf.val / 2 ^ htHeight l.val = 0 := Nat.div_eq_of_lt w.leaf.isLt
              have htopL : htTreeLabel l w.tree (htHeight l.val) (w.leaf.val / 2 ^ htHeight l.val) le_rfl
                  (by have := div_pow_ltK w.leaf.isLt (le_refl (htHeight l.val)); exact this) = topRootSite := by
                have hfn : ∀ (l1 : Fin D_LAYERS) (t1 : Fin (2 ^ htTreeBits l1.val)) (b : Nat)
                    (hb : b < 2 ^ (htHeight l1.val - htHeight l1.val)),
                    l1 = ⟨3, by decide⟩ → t1.val = 0 → b = 0 →
                    htTreeLabel l1 t1 (htHeight l1.val) b le_rfl hb = topRootSite := by
                  intro l1 t1 b hb hl1 ht1 hb0
                  subst hl1 hb0
                  have ht1' : t1 = ⟨0, by decide⟩ := Fin.ext ht1
                  subst ht1'; rfl
                exact hfn l w.tree _ _ (Fin.ext hl3) htree0 hdiv0
              have hspLen : (spliceTop (htAuthOf p l.val) node).length = htHeight l.val := by
                unfold spliceTop
                rw [List.length_append, List.length_take, length_htAuthOf, List.length_singleton, hl3]
                decide
              -- the ROOT BINDING: the spliced layer-3 climb ends at the planted top root
              have hmatchTop : matchesSite v (htTreeLabel l w.tree (htHeight l.val) (w.leaf.val / 2 ^ htHeight l.val)
                  le_rfl (by have := div_pow_ltK w.leaf.isLt (le_refl (htHeight l.val)); exact this))
                  (evalWithAnswerFn h (authClimbM l.val w.tree.val 0 w.leaf.val
                    (spliceTop (htAuthOf p l.val) node) leafAns)) := by
                rw [htopL, heq]
                simp only [matchesSite, ↓reduceIte]
                exact htop
              obtain ⟨hauthT, hchEq, hdisc⟩ := verifyLeafClimb_ht_backwardK hcb l w.tree w.leaf
                (htLeaf_lt_htN_of_lt_posLimit pos.isLt hpos l) vHt hvValid chains
                _ (htHeight l.val) le_rfl hchLen hspLen hmatchTop
              -- THE NODE EQUATION (before any `wotsBind`): the recomposed node is the canonical `auth[3][8]`
              have hnodeEq : node = gcNodeV v pos :=
                node_eq_gcNodeV pos l hl3 (by rw [length_htAuthOf, hl3]; decide) hauthT
              -- codec injectivity: the four digits the verifier decoded are the canonical split's
              have hlen4 : (ds ++ [d]).length = D_LAYERS := by
                rw [List.length_append, List.length_singleton, hdsLen, hrem0]; decide
              have hsplit : cc.split node = ⟨cin.gate, cin.raw, ds ++ [d], cin.sq⟩ :=
                cc.split_recomp _ _ hnode ⟨hcin.1, hcin.2.1, hcin.2.2, hlen4, hds'⟩
              have hsplit' : cc.split (gcNodeV v pos) = ⟨cin.gate, cin.raw, ds ++ [d], cin.sq⟩ := by
                rw [← hnodeEq]; exact hsplit
              have hau : authUsed p l.val (gcNodeV v pos) = spliceTop (htAuthOf p l.val) (gcNodeV v pos) := by
                simp [authUsed, hmb]
              refine ⟨?_, hchEq, hdisc, ⟨[], ?_⟩, ?_, fun h' => absurd h' (by omega)⟩
              · rw [hau, ← hnodeEq]; exact hauthT
              · exact (List.append_nil _).trans (congrArg NodePieces.digits hsplit').symm
              · exact ⟨(congrArg NodePieces.gate hsplit').symm, (congrArg NodePieces.raw hsplit').symm,
                  (congrArg NodePieces.sq hsplit').symm, by rw [hsplit', ← hnodeEq]; exact hnode⟩
        obtain ⟨hauthEq, hchEq, hdiscAll, hpref, htopOK, hnext⟩ := hlayerCore
        have h0Lt : 0 < htL w.l.val := Scheme.htL_pos w.l.val
        obtain ⟨ctr0, cw0, hsw0, _⟩ := hrun.htDisclosed w ⟨0, h0Lt⟩ _ (Nat.sub_le _ _) (hdiscAll ⟨0, h0Lt⟩)
        have hcwValid : wotsValid l.val cw0 := hrun.signedWotsValid w ctr0 cw0 hsw0
        have hle : ∀ ci : Fin 24, (vHt ci).val ≤ (cw0 ci).val := by
          intro ci
          by_cases hlt : ci.val < htL l.val
          · obtain ⟨ctr0', cw0', hsw', hstepLe⟩ :=
              hrun.htDisclosed w ⟨ci.val, hlt⟩ _ (Nat.sub_le _ _) (hdiscAll ⟨ci.val, hlt⟩)
            rw [hsw0] at hsw'
            injection hsw' with hp
            have hcwEq : cw0 = cw0' := (Prod.mk.inj hp).2
            subst hcwEq
            have h1 := hvValid.1 ci
            have h2 := hcwValid.1 ci
            change htW l.val - 1 - (cw0 ci).val ≤ htW l.val - 1 - (vHt ci).val at hstepLe
            omega
          · have h0 : (vHt ci).val = 0 := hvValid.2.1 ci (by omega)
            omega
        have hvEq : cw0 = vHt := wots_incomparable l.val hcwValid hvValid hle
        subst hvEq
        -- THE DECISIVE STEP. The digit this layer decoded is the canonical one: the prefix fact came back from the
        -- layer-3 step (node equation + codec injectivity) through the induction, BEFORE this layer's `wotsBind`.
        have hdCanon : (cc.split (gcNodeV v pos)).digits.getD l.val 0 = d := by
          obtain ⟨rest, hrest⟩ := hpref
          have hdl : l.val = ds.length := hdsLen.symm
          rw [← hrest, hdl, List.append_assoc, getD_append_rightK _ _ _ _ (le_refl _), Nat.sub_self]
          rfl
        have hdT : d = topDigit cc v w := hdCanon.symm.trans (topDigit_wotsLeafOfPos cc v l pos).symm
        -- so the pair decode IS the target decode at the canonical digit
        have hdecT : dd.decodeTarget w.l.val (topDigit cc v w)
            (h (wireHWots w.l.val w.tree.val w.leaf.val (p.ctrsHt l) cur.1 cur.2)) = some cw0 := by
          rw [dd.target_iff, ← hdT]; exact hdec
        -- and the target-aware `wotsBind` alone makes the query the signer's
        obtain ⟨hctrMod, hcurEq⟩ := hrun.wotsBind w (p.ctrsHt l) cur.1 cur.2 ctr0 cw0 hsw0 hdecT
        have hctrLt' : p.ctrsHt l < 2 ^ 24 := lt_of_lt_of_le hctrLt (hctrMax _)
        have hctrEq : p.ctrsHt l = ctr0 := (Nat.mod_eq_of_lt hctrLt').symm.trans hctrMod
        have hdecHon : dd.decodePair l.val (h (wireHWots l.val w.tree.val w.leaf.val ctr0
            (honestMsgPair v w).1 (honestMsgPair v w).2)) = some (cw0, topDigit cc v w) := by
          rw [← hcurEq, ← hctrEq, ← hdT]; exact hdec
        have hlayerL : LayerOK dd cc h v signedWots p pos l :=
          ⟨ctr0, cw0, hsw0, hctrEq, hdecHon, hchEq, hauthEq⟩
        refine ⟨?_, ?_, htopOK, ?_⟩
        · rw [curPairK_succ v pos rem hrem]
          exact (Prod.ext rfl rfl : cur = (cur.1, cur.2)).trans hcurEq
        · obtain ⟨rest, hrest⟩ := hpref
          exact ⟨[d] ++ rest, by rw [← List.append_assoc]; exact hrest⟩
        · intro i
          by_cases hi : i.val = 0
          · have hle : (⟨D_LAYERS - (rem + 1) + i.val, by unfold D_LAYERS at hrem ⊢; omega⟩ : Fin D_LAYERS) = l :=
              Fin.ext (by dsimp only [l, D_LAYERS]; omega)
            rw [hle]; exact hlayerL
          · obtain ⟨hrem', hlayersNext⟩ := hnext (by omega)
            have hle : (⟨D_LAYERS - (rem + 1) + i.val, by unfold D_LAYERS at hrem ⊢; omega⟩ : Fin D_LAYERS) =
                ⟨D_LAYERS - rem + (i.val - 1), by unfold D_LAYERS at hrem ⊢; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hle]; exact hlayersNext ⟨i.val - 1, by omega⟩
  have h4 := hloop D_LAYERS le_rfl children [] (by simp) (by simp) (by
    simp only [Nat.sub_self, htBitOffset, pow_zero, Nat.div_one]
    exact hver)
  refine ⟨?_, h4.2.2.1, ?_⟩
  · simpa only [curPairK, ↓reduceIte] using h4.1
  · intro l
    have hl0 : (⟨D_LAYERS - D_LAYERS + l.val, by unfold D_LAYERS at *; omega⟩ : Fin D_LAYERS) = l :=
      Fin.ext (by dsimp only; omega)
    have hl := h4.2.2.2 l
    rw [hl0] at hl
    exact hl

#print axioms verifyHtLoopK_backward
#print axioms node_eq_gcNodeV
#print axioms topDigit_wotsLeafOfPos

end ShrincsGolfCandidate.Carry1
