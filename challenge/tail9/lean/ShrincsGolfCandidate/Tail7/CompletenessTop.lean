import ShrincsGolfCandidate.Tail7.SchemeLemmas

/-!
# Tail7 completeness: the parent's honest signature at the top layer (`HonestTop`)

Step 1 of completeness needs one fact of the parent alone: for the parent's honest signature `σ` under any oracle,
the parent's verifier, stopped after the top layer's eight-sibling climb (`topCurM`), computes one root child of
the top tree, and `σ`'s bits `23088..23095` (raw bits `88..95` of Merkle slot `39`, the ninth top-layer
authentication node; the signature's last byte) are `f7` of the other root child (`honestTop`). The parent's
signature has no pad bit (`BIT_PAD = 23096 = 8 · S_BYTES`), so the conjunct `σ.getLsbD BIT_PAD = false` holds
for every signature; it is kept so that the statements of the other packages line up.

The proof is the parent's own correctness proof (master #403, `8de4a048`, `Bgs4/Scheme.lean`) with the verifier
stopped one hash early:

* `signHtLoop_spec_cur` is `signHtLoop_spec` (Scheme.lean 3543) copied by a script, with the verifier conjunct
  restated for `verifyHtLoopCur`; the merged layers are unchanged, and the top layer closes by `topClimb8` (the
  first eight siblings of the cached auth path climb from the honest leaf to the root child above it,
  from `evalWithAnswerFn_treehashM_spec` at height `8`);
* `honest_topCur` is `honest_correct` (Scheme.lean 4333) with the key generation removed and the verifier tail
  replaced; the eight bits come from the codec (`sigBit_top7`, `getLsbD_auth38Strip_lt`).

The parent's private helpers the copied proof uses are copied verbatim (they are private there).
-/

namespace ShrincsGolfCandidate.Tail7.Completeness

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Tail7
open scoped BigOperators

/-! ### The verifier stopped before the top root hash -/

/-- The parent's `verifyHtLoop`, stopped one step short at the top layer: it returns the on-path root child it
    computes by climbing the first `hl - 1 = 8` siblings, before the root hash. -/
def verifyHtLoopCur (p : ParsedSig) : Nat → Nat → Node × Node → OracleComp HashSpec (Option (BitVec 256))
  | 0, _, _ => pure none
  | rem + 1, remPos, cur => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let ctrL := p.ctrsHt ⟨l, by dsimp only [l]; unfold D_LAYERS; omega⟩
      let wAns ← hQuery (wireHWots l tree leaf ctrL cur.1 cur.2)
      match decodeHWotsCarry l wAns with
      | none => pure none
      | some (vHt, carry) => do
          let rawAuth := htAuthOf p l
          match auth0Reconstruct l (rawAuth.getD 0 0) carry with
          | none => pure none
          | some auth0 => do
              let chains := reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)
              let leafAns ← verifyLeafM l tree leaf (htVf vHt) chains
              let auth := auth0 :: rawAuth.tail
              if htMerged l then do
                let top ← authClimbM l tree 0 leaf (auth.take (hl - 1)) leafAns
                verifyHtLoopCur p rem tree (mergedChildren (leaf / 2 ^ (hl - 1)) top (auth.getD (hl - 1) 0))
              else do
                let cur ← authClimbM l tree 0 leaf (auth.take (hl - 1)) leafAns
                pure (some cur)

/-- The parent's `verifyIdeal` on `(msg, sig)` up to the top layer's eighth sibling: the on-path root child it
    computes (no public key is read). -/
def topCurM (input : Message × Bytes S_BYTES) : OracleComp HashSpec (Option (BitVec 256)) := do
  let (msg, sig) := input
  match decodeSig sig with
  | none => pure none
  | some p => do
      let hAns ← hQuery (wireHMsg p.r msg)
      match decodeHMsgCarry hAns with
      | none => pure none
      | some (gd, carryMsg) => do
          match auth38Reconstruct (p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩) carryMsg with
          | none => pure none
          | some a38 => do
              let p' := withAuth38 p a38
              let children ← bgsVerifyFtsM gd (bgsNodesOf p')
              verifyHtLoopCur p' D_LAYERS gd.pos.toNat children

/-- Signature bits `23088..23095`: raw bits `88..95` of Merkle slot `39`, the last byte, which `dropByte`
    removes. -/
def top7 (t : Bytes S_BYTES) : BitVec 8 := t.extractLsb' 23088 8

/-- The parent's honest signature, at the top layer: "pad bit" zero (bit `BIT_PAD = 8 · S_BYTES` is past the end,
    so this is true of every signature); the verifier's eight-sibling climb gives one root child of the top tree;
    the eight dropped bits are `f7` of the other root child. -/
def HonestTop : Prop :=
  ∀ (h : Hash) (sk : SecretKey) (msg : Message) (σ : Bytes S_BYTES),
    evalWithAnswerFn h (signIdeal (sk, msg)) = some σ →
    σ.getLsbD BIT_PAD = false ∧
    ∃ cur, evalWithAnswerFn h (topCurM (msg, σ)) = some cur ∧
      ((merkleNodeOf cur = (evalWithAnswerFn h (buildL3CacheM (skSeedOf sk))).leftChild ∧
          top7 σ = f7 (evalWithAnswerFn h (buildL3CacheM (skSeedOf sk))).rightChild) ∨
        (merkleNodeOf cur = (evalWithAnswerFn h (buildL3CacheM (skSeedOf sk))).rightChild ∧
          top7 σ = f7 (evalWithAnswerFn h (buildL3CacheM (skSeedOf sk))).leftChild))

/-! ### The parent's private helpers (Scheme.lean, copied verbatim) -/

private theorem getD_append_left {α : Type} [Inhabited α] (l1 l2 : List α) (i : Nat) (d : α)
    (hi : i < l1.length) : (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type} [Inhabited α] (l1 l2 : List α) (i : Nat) (d : α)
    (hi : l1.length ≤ i) : (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem eq_three_of_htMerged_false {l : Nat} (hl4 : l < D_LAYERS) (hm : htMerged l ≠ true) : l = 3 := by
  have hnot : ¬ l < 3 := by
    intro h3; exact hm (by unfold htMerged; exact decide_eq_true h3)
  unfold D_LAYERS at hl4; omega

private theorem length_htAuthStrip (l : Nat) (xs : List Node) : (htAuthStrip l xs).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons a0 rest =>
    unfold htAuthStrip; dsimp only
    split_ifs
    · cases hdrop : rest.drop 7 with
      | nil =>
        have hle : rest.length ≤ 7 := List.drop_eq_nil_iff.mp hdrop
        simp only [List.length_cons, List.length_append, List.length_take, List.length_nil]
        omega
      | cons a8 tail =>
        have hlen := congrArg List.length (List.take_append_drop 7 rest)
        rw [hdrop, List.length_append, List.length_cons] at hlen
        simp only [List.length_cons, List.length_append, List.length_take] at hlen ⊢
        omega
    · rfl

private theorem getD_htAuthStrip (l : Nat) (xs : List Node) (j : Nat) (hlen : xs.length = htHeight l) :
    (htAuthStrip l xs).getD j 0 =
      if j = 0 then auth0Strip l (xs.getD 0 0)
      else if l = 3 ∧ j = 8 then auth38Strip (xs.getD 8 0)
      else xs.getD j 0 := by
  cases xs with
  | nil =>
    have : 0 < htHeight l := by match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htHeight]
    simp at hlen; omega
  | cons a0 rest =>
    unfold htAuthStrip; dsimp only
    by_cases hl3 : l = 3
    · subst hl3
      rw [if_pos rfl]
      have hrestLen : rest.length = 8 := by simp [htHeight] at hlen; omega
      have hdrop : rest.drop 7 = [rest[7]'(by omega)] := by
        apply List.ext_getElem (by simp [hrestLen])
        intro i hi1 hi2
        simp [show i = 0 by simp at hi2; omega]
      rw [hdrop]
      cases j with
      | zero => simp
      | succ j' =>
        simp only [List.getD_cons_succ, Nat.succ_ne_zero, ↓reduceIte, true_and]
        by_cases hj7 : j' < 7
        · rw [if_neg (by omega), getD_append_left _ _ j' 0 (by simp [List.length_take, hrestLen]; omega)]
          simp [List.getD_eq_getElem?_getD, List.getElem?_take, hj7]
        · by_cases hj7eq : j' = 7
          · subst hj7eq
            rw [if_pos rfl, getD_append_right _ _ 7 0 (by simp [List.length_take, hrestLen])]
            simp [List.length_take, hrestLen, List.getD_eq_getElem?_getD]
          · rw [if_neg (by omega), getD_append_right _ _ j' 0 (by simp [List.length_take, hrestLen]; omega)]
            simp [List.length_take, hrestLen, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by simp; omega : [auth38Strip (rest[7]'(by omega))].length ≤ j' - 7),
              List.getElem?_eq_none (by omega : rest.length ≤ j')]
    · rw [if_neg hl3]
      cases j with
      | zero => simp
      | succ j' => simp [hl3]

private theorem merkleCarryLayer_htAuthBase_add (l j : Nat) (hl : l < D_LAYERS) (hj : j < htHeight l) :
    merkleCarryLayer (htAuthBase l + j) = if j = 0 then some l else none := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    (simp only [htHeight, htAuthBase] at hj ⊢;
     by_cases hj0 : j = 0
     · subst hj0; rfl
     · rw [if_neg hj0]; unfold merkleCarryLayer; split <;> first | rfl | omega)

private theorem htAuthBase_add_eq_39 (l j : Nat) (hl : l < D_LAYERS) (hj : j < htHeight l) :
    htAuthBase l + j = HMSG_CARRY_SLOT ↔ l = 3 ∧ j = 8 := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> simp only [htAuthBase, htHeight, HMSG_CARRY_SLOT] at hj ⊢
  · exact ⟨fun h' => by omega, fun ⟨h1, _⟩ => by omega⟩
  · exact ⟨fun h' => by omega, fun ⟨h1, _⟩ => by omega⟩
  · exact ⟨fun h' => by omega, fun ⟨h1, _⟩ => by omega⟩
  · exact ⟨fun h' => ⟨trivial, by omega⟩, fun ⟨_, h2⟩ => by omega⟩

private def remPosBound : Nat → Nat
  | 0 => 1
  | 1 => 416
  | 2 => 416 * 2 ^ 10
  | 3 => 416 * 2 ^ 19
  | _ => 416 * 2 ^ 28

private theorem htOthBase_ge (l : Nat) (hl : l < D_LAYERS) : 48 ≤ htOthBase l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

private theorem htAuthBase_ge (l : Nat) (hl : l < D_LAYERS) : 3 ≤ htAuthBase l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

private theorem slice_eq {xs ys : List Node} {b n : Nat} (hlen : ys.length = n)
    (h : ∀ i < n, xs.getD (b + i) 0 = ys.getD i 0) :
    (List.range n).map (fun i => xs.getD (b + i) 0) = ys := by
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have hi : i < n := by simpa using h1
  rw [h i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rfl

/-! ### The eight-sibling climb of the top layer -/

theorem take_append_single {α : Type} : ∀ (xs : List α) (y : α), (xs ++ [y]).take xs.length = xs
  | [], _ => rfl
  | x :: xs, y => by
    show x :: (xs ++ [y]).take xs.length = x :: xs
    rw [take_append_single xs y]

/-- The first eight siblings of the cached top-layer auth path climb from the honest leaf answer to the root
    child above the leaf (the height-`8` subtree's root). -/
theorem topClimb8 (h : Hash) (seed : BitVec 128) (leaf : Nat) (vf : Nat → Nat) (hsv : validSaveV 3 (some vf))
    (hleaf : leaf < htN 3) :
    evalWithAnswerFn h (authClimbM 3 0 0 leaf
        (((evalWithAnswerFn h (buildL3CacheM seed)).authPath (htHeight 3) leaf).take 8)
        (evalWithAnswerFn h (verifyLeafM 3 0 leaf vf (evalWithAnswerFn h (leafSkipM seed 3 0 leaf vf))))) =
      (evalWithAnswerFn h (treehashM seed 3 0 none none 8 (leaf / 2 ^ 8))).1 := by
  have hb : leaf / 2 ^ 8 = 0 ∨ leaf / 2 ^ 8 = 1 := by change leaf < 416 at hleaf; omega
  have hsp := evalWithAnswerFn_treehashM_spec h seed 3 0 (some leaf) (some vf) hsv 8 (leaf / 2 ^ 8)
  obtain ⟨_, hla, hv, -, -, -⟩ := hsp.2 leaf vf rfl rfl rfl hleaf
  have hpath : (evalWithAnswerFn h (buildTreeCacheM seed 3 0 8 (leaf / 2 ^ 8))).authPath 8 leaf =
      (evalWithAnswerFn h (treehashM seed 3 0 (some leaf) (some vf) 8 (leaf / 2 ^ 8))).2.1 :=
    evalWithAnswerFn_buildTreeCacheM_authPath h seed 3 0 leaf vf hsv 8 _ rfl hleaf
  have hch : evalWithAnswerFn h (leafSkipM seed 3 0 leaf vf) =
      (evalWithAnswerFn h (treehashM seed 3 0 (some leaf) (some vf) 8 (leaf / 2 ^ 8))).2.2 :=
    evalWithAnswerFn_leafSkipM_eq_treehashM h seed 3 0 leaf vf hsv 8 _ rfl hleaf
  have hlen : ((evalWithAnswerFn h (buildTreeCacheM seed 3 0 8 (leaf / 2 ^ 8))).authPath 8 leaf).length = 8 := by
    rw [hpath]; exact hla
  have hnode : ∀ (v : BitVec 256) (Lt Rt : MerkleTree), (MerkleTree.node v Lt Rt).authPath (8 + 1) leaf =
      if (leaf / 2 ^ 8) % 2 = 0 then Lt.authPath 8 leaf ++ [merkleNodeOf Rt.root]
      else Rt.authPath 8 leaf ++ [merkleNodeOf Lt.root] := fun _ _ _ => rfl
  have htake : ((evalWithAnswerFn h (buildL3CacheM seed)).authPath (htHeight 3) leaf).take 8 =
      (evalWithAnswerFn h (buildTreeCacheM seed 3 0 8 (leaf / 2 ^ 8))).authPath 8 leaf := by
    rw [evalWithAnswerFn_buildL3CacheM_eq, show htHeight 3 = 8 + 1 from rfl, hnode]
    rcases hb with hb | hb
    · rw [if_pos (by omega)]
      have hX : ((l3Sub h seed 8 0).authPath 8 leaf).length = 8 := by rw [← hb]; exact hlen
      have hT := take_append_single ((l3Sub h seed 8 0).authPath 8 leaf) (merkleNodeOf (l3Sub h seed 8 1).root)
      rw [hX] at hT
      rw [hb]; exact hT
    · rw [if_neg (by omega)]
      have hX : ((l3Sub h seed 8 1).authPath 8 leaf).length = 8 := by rw [← hb]; exact hlen
      have hT := take_append_single ((l3Sub h seed 8 1).authPath 8 leaf) (merkleNodeOf (l3Sub h seed 8 0).root)
      rw [hX] at hT
      rw [hb]; exact hT
  rw [htake, hpath, hch, hv]
  exact hsp.1

/-! ### The parent's hypertree invariant, with the verifier stopped before the top root hash -/

/-- The parent's `signHtLoop_spec` (Scheme.lean 3543, copied), with its verifier conjunct for `verifyHtLoopCur`: the
    honest verification stopped before the top root hash returns the root child above the top-layer leaf. -/
theorem signHtLoop_spec_cur (h : Hash) (seed : BitVec 128) (l3Cache : MerkleTree)
    (hl3 : l3Cache = evalWithAnswerFn h (buildL3CacheM seed))
    (topRoot : BitVec 256)
    (htop : topRoot = (evalWithAnswerFn h (treehashM seed 3 0 none none (htHeight 3) 0)).1) :
    ∀ rem remPos (cur : Node × Node) (as1 aoth aauth : List Node) (actr : List Nat) res,
      rem ≤ D_LAYERS → remPos < remPosBound rem →
      as1.length = D_LAYERS - rem →
      aoth.length = htOthBase (D_LAYERS - rem) - 48 →
      aauth.length = htAuthBase (D_LAYERS - rem) - 3 →
      actr.length = D_LAYERS - rem →
      evalWithAnswerFn h (signHtLoop seed l3Cache rem remPos cur as1 aoth aauth actr) = some res →
      let leaf3 := if rem = 0 then 0 else remPos / 2 ^ (htBitOffset 3 - htBitOffset (D_LAYERS - rem))
      let a38 := if leaf3 < 256 then l3Cache.rightChild else l3Cache.leftChild
      (∀ i < as1.length, res.1.getD i 0 = as1.getD i 0) ∧
      (∀ i < aoth.length, res.2.1.getD i 0 = aoth.getD i 0) ∧
      (∀ i < aauth.length, res.2.2.1.getD i 0 = aauth.getD i 0) ∧
      (∀ i < actr.length, res.2.2.2.getD i 0 = actr.reverse.getD i 0) ∧
      res.1.length = D_LAYERS ∧ res.2.1.length = 80 ∧ res.2.2.1.length = 37 ∧
      res.2.2.2.length = D_LAYERS ∧
      ((∀ i < as1.length, InStep1 (as1.getD i 0)) → ∀ i < D_LAYERS, InStep1 (res.1.getD i 0)) ∧
      ((∀ i < aoth.length, InChain (aoth.getD i 0)) → ∀ i < 80, InChain (res.2.1.getD i 0)) ∧
      ((∀ i < aauth.length, InMerkleSlot (3 + i) (aauth.getD i 0)) →
        ∀ i < 37, InMerkleSlot (3 + i) (res.2.2.1.getD i 0)) ∧
      ((∀ i < actr.length, actr.reverse.getD i 0 < htMaxCtr i) →
        ∀ i < D_LAYERS, res.2.2.2.getD i 0 < htMaxCtr i) ∧
      (0 < rem → res.2.2.1.getD 36 0 = auth38Strip a38) ∧
      (∀ p : ParsedSig, (∀ l, D_LAYERS - rem ≤ l → l < D_LAYERS → HtAgree p res a38 l) → 0 < rem →
        evalWithAnswerFn h (verifyHtLoopCur p rem remPos cur) =
          some (evalWithAnswerFn h (treehashM seed 3 0 none none 8 (leaf3 / 2 ^ 8))).1) := by
  intro rem
  induction rem with
  | zero =>
    intro remPos cur as1 aoth aauth actr res _ _ hl1 hlo hla hlc hEq
    simp only [signHtLoop, evalWithAnswerFn_pure, Option.some.injEq] at hEq
    subst hEq
    simp only [Nat.sub_zero] at hl1 hlo hla hlc
    have hlo' : aoth.length = 80 := by rw [hlo]; decide
    have hla' : aauth.length = 37 := by rw [hla]; decide
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, hl1, hlo', hla',
      by simp [hlc], fun hacc i hi => hacc i (by omega), fun hacc i hi => hacc i (by omega),
      fun hacc i hi => hacc i (by omega),
      fun hacc i hi => hacc i (by unfold D_LAYERS at hi hlc; omega),
      fun h0 => absurd h0 (by omega), fun p _ h0 => absurd h0 (by omega)⟩
  | succ rem ih =>
    intro remPos cur as1 aoth aauth actr res hrem hposB hl1 hlo hla hlc hEq
    unfold signHtLoop at hEq
    rw [evalWithAnswerFn_bind] at hEq
    set l := D_LAYERS - (rem + 1) with hldef
    set hl := htHeight l
    set leaf := remPos % 2 ^ hl
    set tree := remPos / 2 ^ hl
    have hlLt : l < D_LAYERS := by rw [hldef]; unfold D_LAYERS at *; omega
    have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by unfold D_LAYERS at hrem; omega
    have hh1 : 1 ≤ hl := by
      rcases hcases with rfl | rfl | rfl | rfl <;> simp [hl, l, htHeight, D_LAYERS]
    have hleafPow : leaf < 2 ^ hl := Nat.mod_lt _ (by positivity)
    have hleafN : leaf < htN l := by
      rcases hcases with rfl | rfl | rfl | rfl
      · have hpb : remPos < 416 := by simpa [remPosBound] using hposB
        have : leaf = remPos := Nat.mod_eq_of_lt (by simp [hl, l, htHeight, D_LAYERS]; omega)
        rw [this]; simpa [l, htN, D_LAYERS] using hpb
      all_goals (simpa [l, htN, hl, htHeight, D_LAYERS] using hleafPow)
    have htreeB : tree < remPosBound rem := by
      have hle : remPosBound (rem + 1) ≤ 2 ^ hl * remPosBound rem := by
        rcases hcases with rfl | rfl | rfl | rfl <;>
          (simp only [remPosBound, hl, l, D_LAYERS, htHeight]; norm_num)
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hposB hle)
    have htree3 : l = 3 → tree = 0 := by
      intro hl3
      have hr0 : rem = 0 := by rw [hldef] at hl3; unfold D_LAYERS at hl3; omega
      have hb := htreeB; rw [hr0] at hb; simpa [remPosBound] using hb
    have hh2 : 2 ≤ hl := by
      rcases hcases with rfl | rfl | rfl | rfl <;> simp [hl, l, htHeight, D_LAYERS]
    have hsibEq := evalWithAnswerFn_sibNodeM h seed l3Cache hl3 l tree leaf hleafPow hleafN htree3 hlLt
    rw [hsibEq] at hEq
    set sibAns := evalWithAnswerFn h (leafM seed l tree (leaf ^^^ 1) none) with hsibDef
    set targetCarry := auth0Carry l (merkleNodeOf sibAns.1) with htcDef
    dsimp only at hEq
    rw [evalWithAnswerFn_bind] at hEq
    cases hs : evalWithAnswerFn h (searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2)
        (decodeHWotsTarget l targetCarry) (htMaxCtr l) 0) with
    | none => rw [hs] at hEq; simp at hEq
    | some pW =>
      rw [hs] at hEq
      rcases pW with ⟨ctrL, vHt⟩
      obtain ⟨_, hctrLt, hdecW⟩ := evalWithAnswerFn_searchLoop_some h _ _ (htMaxCtr l) 0 ctrL vHt hs
      dsimp only at hEq
      rw [evalWithAnswerFn_bind] at hEq
      have hvx := decodeHWotsTarget_validX hdecW
      set vf : Nat → Nat := htVf vHt
      have hsv : validSaveV l (some vf) := htVf_validSaveV hvx.1
      have hlay := evalWithAnswerFn_htLayerSignM_spec h seed l3Cache hl3 l tree leaf vf hsv hh1 hleafPow hleafN htree3 hlLt
      have hauth0Eq := evalWithAnswerFn_htLayerSignM_auth0 h seed l3Cache hl3 l tree leaf vf hsv hh2 hleafPow hleafN htree3 hlLt
      generalize hlayEq : evalWithAnswerFn h (htLayerSignM seed l3Cache l tree leaf vf) = lay at hEq hlay hauth0Eq
      rcases lay with ⟨next, authL, chainsL⟩
      obtain ⟨hlenCh, hlenAuth, hrngCh, hrngCh1, hrngAu, hverM, hverT⟩ := hlay
      dsimp only at hlenCh hlenAuth hrngCh hrngCh1 hrngAu hverM hverT hEq hauth0Eq
      have hi1 : step1Idx l vHt < htL l := step1Idx_lt l vHt
      have hLpos := htL_pos l
      have hsucc : l + 1 = D_LAYERS - rem := by rw [hldef]; unfold D_LAYERS at *; omega
      have hl1' : (as1 ++ [chainsL.getD (step1Idx l vHt) 0]).length = D_LAYERS - rem := by
        simp only [List.length_append, List.length_singleton, hl1]; unfold D_LAYERS at *; omega
      have hlo' : (aoth ++ removeAt (step1Idx l vHt) chainsL).length = htOthBase (D_LAYERS - rem) - 48 := by
        rw [List.length_append, length_removeAt (by omega), hlo, hlenCh, ← hsucc,
          ← htOthBase_step l hlLt]
        have := htOthBase_ge l hlLt
        omega
      have hla' : (aauth ++ htAuthStrip l authL).length = htAuthBase (D_LAYERS - rem) - 3 := by
        rw [List.length_append, length_htAuthStrip, hla, hlenAuth, ← hsucc, ← htAuthBase_step l hlLt]
        have := htAuthBase_ge l hlLt
        omega
      have hlc' : (ctrL :: actr).length = D_LAYERS - rem := by
        simp only [List.length_cons, hlc]; unfold D_LAYERS at *; omega
      obtain ⟨hp1, hpo, hpa, hpc, hL1, hLo, hLa, hLc, hR1, hRo, hRa, hRc, ha38_ih, hver⟩ :=
        ih tree next (as1 ++ [chainsL.getD (step1Idx l vHt) 0]) (aoth ++ removeAt (step1Idx l vHt) chainsL)
          (aauth ++ htAuthStrip l authL) (ctrL :: actr) res (by omega) htreeB hl1' hlo' hla' hlc' hEq
      have hleaf3Eq : 0 < rem →
          (if rem = 0 then 0 else tree / 2 ^ (htBitOffset 3 - htBitOffset (D_LAYERS - rem))) =
          (if rem + 1 = 0 then 0 else remPos / 2 ^ (htBitOffset 3 - htBitOffset (D_LAYERS - (rem + 1)))) := by
        intro hremPos
        rw [if_neg (by omega), if_neg (by omega)]
        rcases hcases with rfl | rfl | rfl | rfl
        · omega
        · simp [tree, hl, l, D_LAYERS, htHeight, htBitOffset]
        · simp [tree, hl, l, D_LAYERS, htHeight, htBitOffset, Nat.div_div_eq_div_mul]
        · simp [tree, hl, l, D_LAYERS, htHeight, htBitOffset, Nat.div_div_eq_div_mul]
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, hL1, hLo, hLa, hLc,
        fun hacc => hR1 (fun i hi => ?_), fun hacc => hRo (fun i hi => ?_), fun hacc => hRa (fun i hi => ?_),
        fun hacc => hRc (fun i hi => ?_), fun _ => ?_, fun p hagree _ => ?_⟩
      · rw [hp1 i (by simp; omega), getD_append_left _ _ i 0 hi]
      · rw [hpo i (by simp only [List.length_append]; omega), getD_append_left _ _ i 0 hi]
      · rw [hpa i (by simp only [List.length_append]; omega), getD_append_left _ _ i 0 hi]
      · rw [hpc i (by simp; omega), List.reverse_cons, getD_append_left _ _ i 0 (by simpa using hi)]
      · by_cases hia : i < as1.length
        · rw [getD_append_left _ _ i 0 hia]; exact hacc i hia
        · simp only [List.length_append, List.length_singleton] at hi
          rw [getD_append_right _ _ i 0 (by omega), show i - as1.length = 0 by omega, List.getD_cons_zero]
          exact hrngCh1 _ hi1
      · by_cases hia : i < aoth.length
        · rw [getD_append_left _ _ i 0 hia]; exact hacc i hia
        · have hlenR := length_removeAt (i := step1Idx l vHt) (xs := chainsL) (by omega)
          rw [List.length_append, hlenR] at hi
          rw [getD_append_right _ _ i 0 (by omega), getD_removeAt (by omega)]
          split_ifs with hji
          · exact hrngCh _ (by omega) (htVf_ne_of_ne_step1Idx hvx.2 (by omega) (by omega))
          · exact hrngCh _ (by omega) (htVf_ne_of_ne_step1Idx hvx.2 (by omega) (by omega))
      · by_cases hia : i < aauth.length
        · rw [getD_append_left _ _ i 0 hia]; exact hacc i hia
        · rw [List.length_append, length_htAuthStrip] at hi
          rw [getD_append_right _ _ i 0 (by omega), getD_htAuthStrip l authL _ hlenAuth]
          have hjlt : i - aauth.length < htHeight l := by omega
          have hslotEq : 3 + i = htAuthBase l + (i - aauth.length) := by
            have := htAuthBase_ge l hlLt; omega
          rw [hslotEq]
          have hcl := merkleCarryLayer_htAuthBase_add l (i - aauth.length) hlLt hjlt
          unfold InMerkleSlot; rw [hcl]
          by_cases hj0 : i - aauth.length = 0
          · simp only [hj0, ↓reduceIte]
            exact inCarried_auth0Strip (hrngAu 0 (by omega))
          · simp only [hj0, ↓reduceIte]
            by_cases h38 : l = 3 ∧ i - aauth.length = 8
            · rw [if_pos ((htAuthBase_add_eq_39 l (i - aauth.length) hlLt hjlt).mpr h38), if_pos h38]
              exact inHMsgCarried_auth38Strip (hrngAu 8 (by rw [hlenAuth, h38.1]; decide))
            · rw [if_neg (fun h => h38 ((htAuthBase_add_eq_39 l (i - aauth.length) hlLt hjlt).mp h)), if_neg h38]
              exact hrngAu _ (by omega)
      · rw [List.reverse_cons]
        by_cases hia : i < actr.length
        · rw [getD_append_left _ _ i 0 (by simpa using hia)]; exact hacc i hia
        · rw [getD_append_right _ _ i 0 (by simp; omega)]
          simp only [List.length_cons] at hi
          have hiEq : i = l := by rw [hlc] at hia hi; unfold D_LAYERS at *; omega
          rw [show i - actr.reverse.length = 0 by simp; omega, List.getD_cons_zero, hiEq]
          omega
      · -- `res.2.2.1.getD 36 0 = auth38Strip a38`
        by_cases hr0 : rem = 0
        · subst hr0
          have hlEq3 : l = 3 := rfl
          have htree0 : tree = 0 := htree3 rfl
          have hla28 : aauth.length = 28 := by rw [hla]; decide
          have hleafEq : remPos = leaf := by
            have hpb : remPos < 416 := by simpa [remPosBound] using hposB
            exact (Nat.mod_eq_of_lt (by simp [hl, l, htHeight, D_LAYERS]; omega)).symm
          have hlf3 : (if (0 + 1 : Nat) = 0 then 0 else remPos / 2 ^ (htBitOffset 3 - htBitOffset (D_LAYERS - (0 + 1)))) = leaf := by
            simp [D_LAYERS, htBitOffset, hleafEq]
          rw [hlf3]
          have hget36 := hpa 36 (by rw [List.length_append, length_htAuthStrip, hla28, hlenAuth]; simp [l, D_LAYERS, htHeight])
          rw [hget36, getD_append_right _ _ 36 0 (by omega), hla28, show 36 - 28 = 8 by decide,
            getD_htAuthStrip l authL 8 hlenAuth, if_neg (by decide), if_pos ⟨hlEq3, rfl⟩]
          have hauthL3 : authL = l3Cache.authPath (htHeight 3) leaf := by
            have h1 := congrArg (fun x => x.2.1) hlayEq
            have hmf3 : htMerged 3 = false := rfl
            simp only [hlEq3, htLayerSignM, hmf3, Bool.false_eq_true, ↓reduceIte,
              evalWithAnswerFn_bind, evalWithAnswerFn_pure] at h1
            exact h1.symm
          rw [hauthL3, hl3, (evalWithAnswerFn_buildL3CacheM_auth8 h seed (by simpa [l, D_LAYERS] using hleafN)).1, ← hl3]
        · have hremPos : 0 < rem := by omega
          rw [← hleaf3Eq hremPos]
          exact ha38_ih hremPos
      · -- verification of layer `l`
        simp only [verifyHtLoopCur]
        rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
        obtain ⟨hs1, hct, hoth, hau⟩ := hagree l (by omega) hlLt
        have hctrEq : p.ctrsHt ⟨l, hlLt⟩ = ctrL := by
          rw [hct hlLt, hpc l (by simp; omega), List.reverse_cons,
            getD_append_right _ _ l 0 (by simp; omega)]
          simp [hlc, hldef]
        have hdec' : decodeHWotsCarry l (h (wireHWots l tree leaf (p.ctrsHt ⟨l, hlLt⟩) cur.1 cur.2)) =
            some (vHt, targetCarry) := by
          rw [hctrEq]; exact (decodeHWotsTarget_some_iff l targetCarry _ vHt).mp hdecW
        rw [hdec']
        dsimp only
        have hs1' : htStep1Of p l = chainsL.getD (step1Idx l vHt) 0 := by
          rw [hs1, hp1 l (by simp; omega), getD_append_right _ _ l 0 (by omega),
            show l - as1.length = 0 by omega, List.getD_cons_zero]
        have hoth' : htOthersOf p l = removeAt (step1Idx l vHt) chainsL := by
          rw [hoth]
          apply slice_eq (by rw [length_removeAt (by omega), hlenCh])
          intro i hi
          rw [hpo _ (by rw [List.length_append, length_removeAt (by omega)]; omega),
            getD_append_right _ _ _ 0 (by omega)]
          congr 1; omega
        by_cases hm : htMerged l = true
        · have hne3 : l ≠ 3 := by unfold htMerged at hm; have := of_decide_eq_true hm; omega
          have hau' : htAuthOf p l = htAuthStrip l authL := by
            rw [hau, if_neg hne3]
            apply slice_eq (by rw [length_htAuthStrip, hlenAuth])
            intro i hi
            rw [hpa _ (by rw [List.length_append, length_htAuthStrip]; omega),
              getD_append_right _ _ _ 0 (by omega)]
            congr 1; omega
          have hrec : auth0Reconstruct l ((htAuthOf p l).getD 0 0) targetCarry = some (authL.getD 0 0) := by
            rw [hau', getD_htAuthStrip l authL 0 hlenAuth, if_pos rfl, htcDef, ← hauth0Eq]
            exact auth0Reconstruct_strip (hrngAu 0 (by omega))
          have hfull : authL.getD 0 0 :: (htAuthOf p l).tail = authL := by
            rw [hau']
            cases authL with
            | nil => simp at hlenAuth; omega
            | cons a0 rest => simp [htAuthStrip, hne3]
          rw [hrec]; dsimp only
          rw [hs1', hoth', reconstructWotsChains_split hlenCh, evalWithAnswerFn_bind, hfull, if_pos hm]
          simp only [evalWithAnswerFn_bind]
          rw [hverM hm]
          have hlt3 : l < 3 := by unfold htMerged at hm; exact of_decide_eq_true hm
          have hrem0 : 0 < rem := by rw [hldef] at hlt3; unfold D_LAYERS at hlt3; omega
          have hagree' : ∀ l', D_LAYERS - rem ≤ l' → l' < D_LAYERS →
              HtAgree p res (if (if rem = 0 then 0 else tree / 2 ^ (htBitOffset 3 - htBitOffset (D_LAYERS - rem))) < 256
                then l3Cache.rightChild else l3Cache.leftChild) l' := by
            intro l' h1 h2; rw [hleaf3Eq hrem0]; exact hagree l' (by omega) h2
          rw [← hleaf3Eq hrem0]
          exact hver p hagree' hrem0
        · have hmf : htMerged l = false := by simpa using hm
          have hlEq3 : l = 3 := eq_three_of_htMerged_false hlLt hm
          have hrem0 : rem = 0 := by rw [hldef] at hlEq3; unfold D_LAYERS at hlEq3; omega
          have htree0 : tree = 0 := htree3 hlEq3
          have hleafEq : remPos = leaf := by
            have hpb : remPos < 416 := by rw [hrem0] at hposB; simpa [remPosBound] using hposB
            exact (Nat.mod_eq_of_lt (by simp [hl, hlEq3, htHeight]; omega)).symm
          have hlf3 : (if rem + 1 = 0 then 0 else remPos / 2 ^ (htBitOffset 3 - htBitOffset (D_LAYERS - (rem + 1)))) = leaf := by
            rw [hrem0]; simp [D_LAYERS, htBitOffset, hleafEq]
          have hauthL3 : authL = l3Cache.authPath (htHeight 3) leaf := by
            have h1 := congrArg (fun x => x.2.1) hlayEq
            have hmf3 : htMerged 3 = false := rfl
            simp only [hlEq3, htLayerSignM, hmf3, Bool.false_eq_true, ↓reduceIte,
              evalWithAnswerFn_bind, evalWithAnswerFn_pure] at h1
            exact h1.symm
          have hau8 : authL.getD 8 0 = (if leaf < 256 then l3Cache.rightChild else l3Cache.leftChild) := by
            rw [hauthL3, hl3, (evalWithAnswerFn_buildL3CacheM_auth8 h seed (by simpa [hlEq3] using hleafN)).1, ← hl3]
          have hau' : htAuthOf p l = auth0Strip l (authL.getD 0 0) :: authL.tail := by
            rw [hau, if_pos hlEq3, hlf3, ← hau8]
            have hlen9 : authL.length = 9 := by rw [hlenAuth, hlEq3]; rfl
            apply List.ext_getElem
            · simp [hlen9]
            · intro i hi1 hi2
              have hi9 : i < 9 := by simpa [hlen9] using hi2
              by_cases hi8 : i < 8
              · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range]
                have hpa' := hpa (htAuthBase 3 - 3 + i) (by rw [List.length_append, length_htAuthStrip, hla, ← hlEq3, hlenAuth]; simp [hlEq3, htHeight]; omega)
                rw [hpa', getD_append_right _ _ _ 0 (by rw [hla, ← hlEq3]; omega),
                  show htAuthBase 3 - 3 + i - aauth.length = i by rw [hla, ← hlEq3]; omega,
                  getD_htAuthStrip l authL i hlenAuth]
                cases i with
                | zero => simp
                | succ i' =>
                  rw [if_neg (by omega), if_neg (by omega)]
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i' + 1 < authL.length)]
              · have hiEq8 : i = 8 := by omega
                subst hiEq8
                rw [List.getElem_append_right (by simp)]
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 8 < authL.length)]
          have hrec : auth0Reconstruct l ((htAuthOf p l).getD 0 0) targetCarry = some (authL.getD 0 0) := by
            rw [hau', List.getD_cons_zero, htcDef, ← hauth0Eq]
            exact auth0Reconstruct_strip (hrngAu 0 (by omega))
          have hfull : authL.getD 0 0 :: (htAuthOf p l).tail = authL := by
            rw [hau']
            cases authL with
            | nil => simp at hlenAuth; omega
            | cons a0 rest => rfl
          rw [hrec]; dsimp only
          rw [hs1', hoth', reconstructWotsChains_split hlenCh, evalWithAnswerFn_bind, hfull,
            if_neg (by rw [hmf]; decide)]
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
          have hchL3 : chainsL = evalWithAnswerFn h (leafSkipM seed 3 0 leaf vf) := by
            have h1 := congrArg (fun x => x.2.2) hlayEq
            have hmf3 : htMerged 3 = false := rfl
            simp only [hlEq3, htree0, htLayerSignM, hmf3, Bool.false_eq_true, ↓reduceIte,
              evalWithAnswerFn_bind, evalWithAnswerFn_pure] at h1
            exact h1.symm
          have hfin := topClimb8 h seed leaf vf (by rw [← hlEq3]; exact hsv) (by rw [← hlEq3]; exact hleafN)
          rw [← hl3, ← hauthL3, ← hchL3] at hfin
          have hfin' : evalWithAnswerFn h (authClimbM l tree 0 leaf (authL.take (htHeight l - 1))
              (evalWithAnswerFn h (verifyLeafM l tree leaf vf chainsL))) =
              (evalWithAnswerFn h (treehashM seed 3 0 none none 8 (leaf / 2 ^ 8))).1 := by
            rw [hlEq3, htree0]; exact hfin
          rw [hfin', hlf3]

/-! ### The eight bits in the codec -/

theorem getLsbD_auth38Strip_lt (x : Node) {i : Nat} (hi : i < 96) : (auth38Strip x).getLsbD i = x.getLsbD i := by
  unfold auth38Strip ofParts
  rw [BitVec.getLsbD_ofNat, show (x.setWidth HMSG_CARRY_RAW_BITS).toNat + auth38Sq x * 2 ^ HMSG_CARRY_RAW_BITS =
      2 ^ HMSG_CARRY_RAW_BITS * auth38Sq x + (x.setWidth HMSG_CARRY_RAW_BITS).toNat by ring,
    Nat.testBit_two_pow_mul_add _ (x.setWidth HMSG_CARRY_RAW_BITS).isLt]
  have h2 : i < HMSG_CARRY_RAW_BITS := by unfold HMSG_CARRY_RAW_BITS; omega
  have h1 : i < 129 := by omega
  rw [if_pos h2, BitVec.testBit_toNat, BitVec.getLsbD_setWidth]
  simp [h1, h2]

theorem sigBit_top7 (p : ParsedSig) (j : Nat) (hj : j < 8) :
    sigBit p (23088 + j) = (p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩).getLsbD (88 + j) := by
  have hoff : merkleBitOff 39 = 23000 := by decide
  have hslot : merkleSlotOfBit (23088 + j) = 39 := by
    unfold merkleSlotOfBit; split_ifs <;> omega
  have hk : merkleSlotOfBit (23088 + j) < MERKLE_SLOTS := by rw [hslot]; decide
  unfold sigBit
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  show (if hk' : merkleSlotOfBit (23088 + j) < MERKLE_SLOTS then
      (p.merkle ⟨merkleSlotOfBit (23088 + j), hk'⟩).getLsbD (23088 + j - merkleBitOff (merkleSlotOfBit (23088 + j)))
      else false) = _
  rw [dif_pos hk]
  have hidx : 23088 + j - merkleBitOff (merkleSlotOfBit (23088 + j)) = 88 + j := by rw [hslot, hoff]; omega
  rw [hidx]
  congr 2
  exact Fin.ext hslot

/-! ### The parent's honest signature at the top layer -/

/-- `honest_correct` (Scheme.lean 4333) with the verifier stopped before the top root hash. -/
theorem honest_topCur (h : Hash) (sk : SecretKey) (msg : Message) (sig : Bytes S_BYTES)
    (hsg : evalWithAnswerFn h (signIdeal (sk, msg)) = some sig) :
    ∃ leaf, leaf < htN 3 ∧
      evalWithAnswerFn h (topCurM (msg, sig)) =
        some (evalWithAnswerFn h (treehashM (skSeedOf sk) 3 0 none none 8 (leaf / 2 ^ 8))).1 ∧
      top7 sig = f7 (if leaf < 256 then (evalWithAnswerFn h (buildL3CacheM (skSeedOf sk))).rightChild
        else (evalWithAnswerFn h (buildL3CacheM (skSeedOf sk))).leftChild) ∧
      sig.getLsbD BIT_PAD = false := by
  replace hsg := evalWithAnswerFn_signIdeal_some h (sk, msg) sig hsg
  unfold signIdealPlain at hsg
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hsg
  set r0 := rOfAns (h (wirePrfMsg (skPrfOf sk) msg))
  set l3Cache := evalWithAnswerFn h (buildL3CacheM (skSeedOf sk)) with hl3Def
  cases hf : evalWithAnswerFn h (signTryLoop (skSeedOf sk) r0 msg l3Cache M_FTS 0) with
  | none => rw [hf] at hsg; simp at hsg
  | some res =>
    rw [hf] at hsg
    rcases res with ⟨r, fts, s1s, oths, auths, ctrsHt⟩
    simp only [evalWithAnswerFn_pure, Option.some.injEq] at hsg
    obtain ⟨j, gd, hr, hdecHMsg, hfts, hht⟩ :=
      evalWithAnswerFn_signTryLoop_some h (skSeedOf sk) r0 msg l3Cache M_FTS 0 _ hf
    dsimp only at hr hfts hht
    set ftsRes := evalWithAnswerFn h (bgsSignFtsM (skSeedOf sk) gd)
    set pSig := mkParsedSig r fts s1s oths auths ctrsHt with hpSig
    have hftsSpec := evalWithAnswerFn_bgsSignFtsM_spec h (skSeedOf sk) gd
    have hposB4 : gd.pos.toNat < remPosBound D_LAYERS := by
      have := gd.inRange
      simpa [remPosBound, D_LAYERS, POS_LIMIT, HT_INST] using this
    obtain ⟨_, _, _, _, _, _, _, _, hR1, hRo, hRa, hRc, ha38_eq, hver⟩ :=
      signHtLoop_spec_cur h (skSeedOf sk) l3Cache rfl _ rfl D_LAYERS gd.pos.toNat ftsRes.1 [] [] [] [] _ le_rfl
        hposB4 (by simp [D_LAYERS]) (by simp [D_LAYERS, htOthBase]) (by simp [D_LAYERS, htAuthBase])
        (by simp [D_LAYERS]) hht
    have hfits : Encodable pSig := by
      refine ⟨fun l => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
      · exact hRc (fun i hi => absurd hi (by simp)) l.val l.isLt
      · show InStep1 (if k.val < 8 then fts.getD (bgsLayerSigBase k.val + 6) 0 else s1s.getD (k.val - 8) 0)
        have hk := k.isLt
        unfold STEP1_SLOTS at hk
        split_ifs with hk8
        · rw [hfts]
          exact hftsSpec.2.2.2.1 _ (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
        · exact hR1 (fun i hi => absurd hi (by simp)) _ (by unfold D_LAYERS; omega)
      · show InChain (if k.val < 48 then fts.getD (bgsLayerSigBase (k.val / 6) + k.val % 6) 0
          else oths.getD (k.val - 48) 0)
        have hk := k.isLt
        unfold CHAIN_SLOTS at hk
        split_ifs with hk48
        · rw [hfts]
          exact hftsSpec.2.2.1 _ (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
            (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
        · exact hRo (fun i hi => absurd hi (by simp)) _ (by omega)
      · show InMerkleSlot k.val (if k.val < 3 then fts.getD (56 + k.val) 0 else auths.getD (k.val - 3) 0)
        have hk := k.isLt
        unfold MERKLE_SLOTS at hk
        split_ifs with hk3
        · have hcl : merkleCarryLayer k.val = none := by
            unfold merkleCarryLayer; split <;> first | rfl | omega
          have hne39 : k.val ≠ HMSG_CARRY_SLOT := by unfold HMSG_CARRY_SLOT; omega
          unfold InMerkleSlot; rw [hcl, if_neg hne39, hfts]
          exact hftsSpec.2.2.2.2.1 _ (by omega) (by omega)
        · have hres := hRa (fun i hi => absurd hi (by simp)) (k.val - 3) (by omega)
          rwa [show 3 + (k.val - 3) = k.val by omega] at hres
    subst hsg
    have hlf3Eq : (if D_LAYERS = 0 then 0 else gd.pos.toNat / 2 ^ (htBitOffset 3 - htBitOffset (D_LAYERS - D_LAYERS))) =
        htLeaf 3 gd.pos.toNat := by
      rw [htLeaf3_of_goodDigest gd]; simp [D_LAYERS, htBitOffset]
    set a38 := if htLeaf 3 gd.pos.toNat < 256 then l3Cache.rightChild else l3Cache.leftChild
    have hp39 : pSig.merkle ⟨HMSG_CARRY_SLOT, by decide⟩ = auth38Strip a38 := by
      show (if HMSG_CARRY_SLOT < 3 then fts.getD (56 + HMSG_CARRY_SLOT) 0 else auths.getD (HMSG_CARRY_SLOT - 3) 0) =
        auth38Strip a38
      rw [if_neg (by decide : ¬ HMSG_CARRY_SLOT < 3)]
      have ha38' := ha38_eq (by decide)
      rw [hlf3Eq] at ha38'
      exact ha38'
    have hlfLt : htLeaf 3 gd.pos.toNat < htN 3 := by rw [htLeaf3_of_goodDigest]; exact goodDigest_leaf3_lt gd
    refine ⟨htLeaf 3 gd.pos.toNat, hlfLt, ?_, ?_, ?_⟩
    · unfold topCurM
      simp only [decodeSig_encodeSig pSig hfits, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      have ha38InM : InMerkle a38 := by
        have hlfLt : htLeaf 3 gd.pos.toNat < htN 3 := by rw [htLeaf3_of_goodDigest]; exact goodDigest_leaf3_lt gd
        exact (evalWithAnswerFn_buildL3CacheM_auth8 h (skSeedOf sk) hlfLt).2
      have hdecHCarry : decodeHMsgCarry (h (wireHMsg pSig.r msg)) = some (gd, auth38Carry a38) := by
        show decodeHMsgCarry (h (wireHMsg r msg)) = some (gd, auth38Carry a38)
        rw [hr]
        have h1 := (decodeHMsgTarget_some_iff (l3CarryFn l3Cache) _ gd).mp hdecHMsg
        simpa only [l3CarryFn, l3TopCarryFn, a38] using h1
      rw [hdecHCarry]
      dsimp only
      rw [hp39, auth38Reconstruct_strip ha38InM]
      dsimp only
      set p' := withAuth38 pSig a38
      rw [evalWithAnswerFn_bind]
      have hftsNodes : ∀ k : Fin TOTAL_NODES, k.val < FTS_NODES → bgsNodesOf p' k = ftsRes.2.getD k.val 0 := by
        intro k hk
        rw [bgsNodesOf_withAuth38, ← hfts]
        exact bgsNodesOf_mk _ _ _ _ _ _ k (by unfold FTS_NODES at hk; exact hk)
      rw [hftsSpec.2.2.2.2.2 (bgsNodesOf p') hftsNodes]
      have hagree : ∀ l, D_LAYERS - D_LAYERS ≤ l → l < D_LAYERS →
          HtAgree p' (s1s, oths, auths, ctrsHt)
            (if (if D_LAYERS = 0 then 0 else gd.pos.toNat / 2 ^ (htBitOffset 3 - htBitOffset (D_LAYERS - D_LAYERS))) < 256
              then l3Cache.rightChild else l3Cache.leftChild) l := by
        intro l _ hl
        rw [hlf3Eq]
        refine ⟨by rw [htStep1Of_withAuth38, hpSig]; exact htStep1Of_mk _ _ _ _ _ _ hl, fun _ => rfl, ?_, ?_⟩
        · rw [htOthersOf_withAuth38]
          exact htOthersOf_mk _ _ _ _ _ _ hl (by simp) (fun i hi => by simp [hi])
        · by_cases hl3 : l = 3
          · subst hl3
            rw [if_pos rfl, htAuthOf_withAuth38_3]
            congr 1
          · rw [if_neg hl3, htAuthOf_withAuth38_lt3 pSig a38 (by unfold D_LAYERS at hl; omega)]
            exact htAuthOf_mk _ _ _ _ _ _ hl (by simp) (fun i hi => by simp [hi])
      rw [hver p' hagree (by decide), hlf3Eq]
    · apply BitVec.eq_of_getLsbD_eq
      intro j hj
      unfold top7 f7
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega),
        sigBit_top7 pSig j hj, hp39]
      exact congrArg (fun b => decide (j < 8) && b) (getLsbD_auth38Strip_lt a38 (by omega))
    · -- no pad bit: `BIT_PAD = 8 · S_BYTES` is past the last bit (as in the parent's `decodeSig_encodeSig`)
      exact BitVec.getLsbD_of_ge _ _ (by decide : 8 * S_BYTES ≤ BIT_PAD)

/-- **`HonestTop`**, proved from the parent's correctness argument. -/
theorem honestTop : HonestTop := by
  intro h sk msg σ hσ
  obtain ⟨leaf, hleaf, hcur, htop, hpad⟩ := honest_topCur h sk msg σ hσ
  refine ⟨hpad, _, hcur, ?_⟩
  have htEq := evalWithAnswerFn_buildL3CacheM_eq h (skSeedOf sk)
  have hroot : ∀ b, (evalWithAnswerFn h (treehashM (skSeedOf sk) 3 0 none none 8 b)).1 =
      (l3Sub h (skSeedOf sk) 8 b).root :=
    fun b => ((compBlocks_buildTreeCacheM h (skSeedOf sk) 3 0 8 b).2).symm
  rw [htEq] at htop ⊢
  simp only [MerkleTree.leftChild, MerkleTree.rightChild] at htop ⊢
  rw [hroot]
  by_cases h256 : leaf < 256
  · left
    rw [if_pos h256] at htop
    have hb : leaf / 2 ^ 8 = 0 := by omega
    exact ⟨by rw [hb], htop⟩
  · right
    rw [if_neg h256] at htop
    have hb : leaf / 2 ^ 8 = 1 := by change leaf < 416 at hleaf; omega
    exact ⟨by rw [hb], htop⟩

#print axioms honestTop

end ShrincsGolfCandidate.Tail7.Completeness
