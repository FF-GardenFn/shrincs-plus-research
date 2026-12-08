Working notes from the build of the 2,822-byte scheme and count interfaces; kept for their technical detail.

# SC interface: 2,822 bytes

These declarations record the source interface; they do not establish compilation. All names below live in
`ShrincsGolfCandidate.M167_2832.Scheme`, except for the indicated `SignLedger` subnamespace.
Load `SchemePadFacts` for the search, captures, heap and preamble; `SchemeCorrect` adds layer,
attempt and retry semantics; `SchemeCounts` adds both cost units. The last import brings in all four modules.

```lean
import ShrincsGolfCandidate.M167_2832.SchemeCounts
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open scoped BigOperators
```

**Budget and machine.** `fixedQueries_searchPadM` preserves order and duplicates. `padRows h l u i n start`
visits exactly `n` successive nonzero trials, starting at `start`. The keygen ledger prices the raw key hash
only on a winner. `compBlocks_signIdeal_ledger` unfolds to `memoBill false`, `attemptBill false` and
`layerBill false`. A layer charges its sibling and counter draws on a miss as well as on a hit. A hit
also pays for its walk (or top skip) and the stopped lower search, even when the search exhausts.
`signPadCharges` counts just the extra join frames in this same traversal. Build failure needs no
`PadGood` hypothesis.

**Security.** Use `padOutcome_found` / `padOutcome_exhausted` on enabled layers and
`padOutcome_disabled` otherwise. `PadFirst` describes the full winning path, its range, hit, and
all earlier misses. `frozenNode` is the label read **below** full height. Use `frozenRootRaw` for a
full root query; `htRoot3Raw` is its top instance. None of these lemmas changes the raw answer
which initially produced the XOR input. `fixedQueries_ordinarySpine` has separate top and lower
footprint clauses. `eval_htSubtreeCapM_spec` gives the full old output, ordered postorder captures,
and equality of the entire query lists. `eval_frozenPath_of_getD` works with an arbitrary reader;
`eval_frozenPath` instantiates it on the canonical authentication list.

**Correctness.** The successful strict run supplies the top and lower winners it traversed.
`LayerSpec` takes a full opening; the verifier runs on `normalizeOpening p`. `RunAgrees` couples
the result **and** the ordered trace of an admitted strict and plain attempt under `PadGood`.
The uncapped plain signer may return a signature after the strict signer has returned none.

**Kernel use.** Keep `padOutcome`, `padSuffix`, `ordinaryHeapEval`, and `htWotsOutcome` behind
their equations. Split on the named result after rewriting the common monadic scrutinee.
The signatures below reproduce the source types. The few structure and inductive declarations
also list their fields/constructors. No proof in this document needs to be imported.

## SchemeCorrectBgs

```lean
#check (@list_range_succ_zero : ∀ (n : Nat),
  List.range (n + 1) = 0 :: (List.range n).map (· + 1))

#check (@nat_xor_one : ∀ (n : Nat),
  n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1)

#check (@nat_xor_one_lt_two_mul : ∀ {n m : Nat} (h : n < 2 * m),
  n ^^^ 1 < 2 * m)

#check (@seedNode_inChain : ∀ (x : BitVec 128),
  InChain (seedNode x))

#check (@inStep1_of_inChain : ∀ {nd : Node} (h : InChain nd),
  InStep1 nd)

#check (@seedNode_inStep1 : ∀ (x : BitVec 128),
  InStep1 (seedNode x))

#check (@bgsGuardRed_inStep1 : ∀ (ri depth st : Nat) (a : BitVec 256),
  InStep1 (bgsGuardRed ri depth st a))

#check (@bgsGuardRed_inChain_of_ne : ∀ {ri depth st : Nat} (hne : ¬ (ri = 11 ∧ depth = 2 ∧ st = 0)) (a : BitVec 256),
  InChain (bgsGuardRed ri depth st a))

#check (@bgsGuardVal : ∀ (h : Hash) (pos ri owner depth nodeIdx : Nat),
  Nat → Nat → Node → Node)

#check (@eval_bgsGuardChainM : ∀ (h : Hash) (pos ri owner depth nodeIdx : Nat),
  ∀ steps start nd,
      evalWithAnswerFn h (bgsGuardChainM pos ri owner depth nodeIdx start steps nd) =
        bgsGuardVal h pos ri owner depth nodeIdx start steps nd)

#check (@bgsGuardVal_add : ∀ (h : Hash) (pos ri owner depth nodeIdx : Nat),
  ∀ s1 s2 start nd,
      bgsGuardVal h pos ri owner depth nodeIdx (start + s1) s2
        (bgsGuardVal h pos ri owner depth nodeIdx start s1 nd) =
      bgsGuardVal h pos ri owner depth nodeIdx start (s1 + s2) nd)

#check (@bgsGuardVal_inStep1 : ∀ (h : Hash) (pos ri owner depth nodeIdx : Nat),
  ∀ steps start nd, InStep1 nd →
      InStep1 (bgsGuardVal h pos ri owner depth nodeIdx start steps nd))

#check (@bgsGuardVal_inChain : ∀ (h : Hash) (pos ri owner depth nodeIdx : Nat) (hne : ¬ (ri = 11 ∧ depth = 2)),
  ∀ steps start nd, InChain nd →
      InChain (bgsGuardVal h pos ri owner depth nodeIdx start steps nd))

#check (@bgsGuardVal_end_inChain : ∀ (h : Hash) (pos ri owner depth nodeIdx : Nat),
  ∀ steps start nd, 1 ≤ steps → 1 ≤ start + steps - 1 →
      InChain (bgsGuardVal h pos ri owner depth nodeIdx start steps nd))

#check (@eval_bgsGuardWithSave : ∀ (h : Hash) (pos ri owner depth nodeIdx cap : Nat) (saveE : Option Nat) (nd : Node) (hsave : ∀ v, saveE = some v → v ≤ cap),
  let res := evalWithAnswerFn h (bgsGuardWithSave pos ri owner depth nodeIdx cap saveE nd)
    res.1 = bgsGuardVal h pos ri owner depth nodeIdx 0 cap nd ∧
    (saveE = none → res.2 = none) ∧
    (∀ v, saveE = some v → res.2 = some (bgsGuardVal h pos ri owner depth nodeIdx 0 (cap - v) nd)))

#check (@bgsR11Seed : ∀ (h : Hash) (skSeed : BitVec 128) (pos owner lf : Nat),
  Node)

#check (@bgsR11Leaf : ∀ (h : Hash) (skSeed : BitVec 128) (pos owner lf : Nat),
  Node)

#check (@bgsOwnerLayer : ∀ (h : Hash) (pos ri owner L : Nat) (leaves : List Node),
  Nat → List Node)

#check (@eval_bgsVerifyOwnerClimbM : ∀ (h : Hash) (pos ri owner L : Nat) (leaves : List Node) (hlen : leaves.length = 2 ^ L) (al : Nat) (hal : al < 2 ^ L) (eds : List Node) (ds : List Nat) (hds : ∀ d < L, ds.getD d 0 ≤ bgsRoundCap ri d) (heds : ∀ d < L, eds.getD d 0 = bgsGuardVal h pos ri owner d ((al / 2 ^ (L - 1 - d)) ^^^ 1) 0 (bgsRoundCap ri d - ds.getD d 0) ((bgsOwnerLayer h pos ri owner L leaves (L - 1 - d)).getD ((al / 2 ^ (L - 1 - d)) ^^^ 1) 0)),
  ∀ rem k, k + rem = L →
      evalWithAnswerFn h (bgsVerifyOwnerClimbM pos ri owner L eds ds rem k (al / 2 ^ k)
        ((bgsOwnerLayer h pos ri owner L leaves k).getD (al / 2 ^ k) 0)) =
      (bgsOwnerLayer h pos ri owner L leaves L).getD 0 0)

#check (@bgsRoundRoots : ∀ (h : Hash) (skSeed : BitVec 128) (pos : Nat),
  Nat → List Node)

#check (@bgsTopLevel : ∀ (h : Hash) (skSeed : BitVec 128) (pos : Nat),
  Nat → List Node)

#check (@bgsTopPair : ∀ (h : Hash) (skSeed : BitVec 128) (pos : Nat),
  Node × Node)

#check (@bgsRoundRoots_len : ∀ (h : Hash) (skSeed : BitVec 128) (pos : Nat) {s : Nat} (hs : s ≤ 11),
  (bgsRoundRoots h skSeed pos s).length = if s = 11 then 16 else 256)

#check (@bgsTopLevel_len : ∀ (h : Hash) (skSeed : BitVec 128) (pos : Nat),
  ∀ k ≤ 3, (bgsTopLevel h skSeed pos k).length = 2 ^ (4 - k))

#check (@gd_roundDigits_le : ∀ (gd : GoodDigest) (ri : Nat),
  ∀ d < bgsRoundL ri, (gd.roundDigits ri).getD d 0 ≤ bgsRoundCap ri d)

#check (@gd_round11_d2_le : ∀ (gd : GoodDigest),
  (gd.roundDigits 11).getD 2 0 ≤ capL 2)

#check (@bgsRoundLeavesOf : ∀ (h : Hash) (skSeed : BitVec 128) (pos ri ow : Nat),
  List Node)

#check (@bgsCanonEdges : ∀ (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) (ri : Nat),
  List Node)

#check (@gd_owner_lt : ∀ (gd : GoodDigest) (ri : Nat),
  gd.owner ri < if ri = 0 then 16 else 256)

#check (@gd_leaf_lt : ∀ (gd : GoodDigest) (ri : Nat),
  gd.leaf ri < 2 ^ bgsRoundL ri)

#check (@gd_owner_succ : ∀ (gd : GoodDigest) {ri : Nat} (hri : ri < 11),
  (gd.owner ri % 16) * 16 + gd.leaf ri = gd.owner (ri + 1))

#check (@eval_bgsSignFtsM_eq : ∀ (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest),
  evalWithAnswerFn h (bgsSignFtsM skSeed gd) =
      (bgsTopPair h skSeed gd.posNat,
       bgsGuardVal h gd.posNat 11 (gd.owner 11) 2 (gd.leaf 11) 0 (capL 2 - (gd.roundDigits 11).getD 2 0)
         (bgsR11Seed h skSeed gd.posNat (gd.owner 11) (gd.leaf 11)),
       (List.range 12).flatMap (fun ri => bgsCanonEdges h skSeed gd ri),
       ((List.range 3).map fun j => (bgsTopLevel h skSeed gd.posNat (0 + j)).getD ((gd.uInit.val / 2 ^ (0 + j)) ^^^ 1) 0) ++
         [(bgsTopLevel h skSeed gd.posNat 3).getD ((gd.uInit.val / 2 ^ 3) ^^^ 1) 0]))

#check (@eval_bgsSignFtsM_spec : ∀ (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest),
  let res := evalWithAnswerFn h (bgsSignFtsM skSeed gd)
    res.1 = bgsTopPair h skSeed gd.posNat ∧
    InStep1 res.2.1 ∧
    res.2.2.1.length = 46 ∧
    (∀ e ∈ res.2.2.1, InChain e) ∧
    res.2.2.2.length = 4 ∧
    (∀ m ∈ res.2.2.2, InMerkle m) ∧
    (∀ p : ParsedSig,
      p.step1 ⟨0, by decide⟩ = res.2.1 →
      sliceChains p 0 46 = res.2.2.1 →
      sliceMerkle p 0 4 = res.2.2.2 →
      evalWithAnswerFn h (bgsVerifyFtsM gd p) = bgsTopPair h skSeed gd.posNat))

#check (@sliceMerkle_normalize_of : ∀ (p : ParsedSig) (off len : Nat) (hn : ∀ (j : Fin N_MERKLE_UNCARRY), off ≤ j.val → j.val < off+len → ¬shortMerkle j),
  sliceMerkle (normalizeOpening p) off len = sliceMerkle p off len)

#check (@sliceMerkle_normalize_bgs : ∀ (p : ParsedSig),
  sliceMerkle (normalizeOpening p) 0 4 = sliceMerkle p 0 4)
```

## SchemePadFacts

```lean
#check (@nat_xor_one_self_ne : ∀ (n : Nat),
  n ^^^ 1 ≠ n)

#check (@nat_xor_one_eq : ∀ (n : Nat),
  n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1)

#check (@nat_xor_one_lt_even : ∀ {n m : Nat} (heven : m % 2 = 0) (hn : n < m),
  n ^^^ 1 < m)

#check (@filterMap_eq_map_of_some : ∀ {α β : Type} (l : List α) (f : α → Option β) (g : α → β) (h : ∀ x ∈ l, f x = some (g x)),
  l.filterMap f = l.map g)

#check (@evalWithAnswerFn_searchLoop_some : ∀ (h : Hash) {α : Type} (mkQ : Nat → Query) (dec : BitVec 256 → Option α),
  ∀ rem ctr res,
      evalWithAnswerFn h (searchLoop mkQ dec rem ctr) = some res →
      ctr ≤ res.1 ∧ res.1 < ctr + rem ∧ dec (h (mkQ res.1)) = some res.2)

#check (@wotsValidX_ne_step1Idx : ∀ {l : Nat} {v : WotsDigits} (hv : wotsValidX l v) {c : Nat} (hc : c < htL l) (hne : c ≠ step1Idx l v),
  wotsNat v c ≠ htW l - 2)

#check (@htChainVal : ∀ (h : Hash) (layer tree lf ch : Nat),
  Nat → Nat → Node → Node)

#check (@eval_htChainM : ∀ (h : Hash) (layer tree lf ch : Nat),
  ∀ steps start nd,
      evalWithAnswerFn h (htChainM layer tree lf ch start steps nd) =
        htChainVal h layer tree lf ch start steps nd)

#check (@htChainVal_add : ∀ (h : Hash) (layer tree lf ch : Nat),
  ∀ a b st nd,
      htChainVal h layer tree lf ch (st + a) b (htChainVal h layer tree lf ch st a nd) =
        htChainVal h layer tree lf ch st (a + b) nd)

#check (@htChainVal_inChain : ∀ (h : Hash) (layer tree lf ch : Nat),
  ∀ steps start nd, (steps = 0 → InChain nd) → (steps = 1 → start ≠ 0) →
      InChain (htChainVal h layer tree lf ch start steps nd))

#check (@htChainVal_inStep1 : ∀ (h : Hash) (layer tree lf ch : Nat),
  ∀ steps start nd, InStep1 nd → InStep1 (htChainVal h layer tree lf ch start steps nd))

#check (@htSeedVal : ∀ (h : Hash) (skSeed : BitVec 128) (layer tree lf ch : Nat),
  Node)

#check (@htLeafEnd : ∀ (h : Hash) (skSeed : BitVec 128) (layer tree lf ch : Nat),
  Node)

#check (@htLeafMid : ∀ (h : Hash) (skSeed : BitVec 128) (layer tree lf ch : Nat) (v : WotsDigits),
  Node)

#check (@htLeafRaw : ∀ (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat),
  BitVec 256)

#check (@htPadLeafRaw : ∀ (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat),
  BitVec 256)

#check (@htTreeNode : ∀ (h : Hash) (skSeed : BitVec 128) (layer tree : Nat),
  Nat → Nat → Node)

#check (@htTreeNode_inMerkle : ∀ (h : Hash) (skSeed : BitVec 128) (layer tree : Nat),
  ∀ k idx, InMerkle (htTreeNode h skSeed layer tree k idx))

#check (@eval_htLeafM_spec : ∀ (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) (digs : Option WotsDigits) (hdig : ∀ v, digs = some v → ∀ c < htL layer, wotsNat v c ≤ htW layer - 1),
  evalWithAnswerFn h (htLeafM skSeed layer tree lf digs) =
      (htLeafRaw h skSeed layer tree lf,
       match digs with
       | none => []
       | some v => (List.range (htL layer)).map fun c => htLeafMid h skSeed layer tree lf c v))

#check (@eval_htLeafSkipM_eq : ∀ (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) (v : WotsDigits),
  evalWithAnswerFn h (htLeafSkipM skSeed layer tree lf v) =
      (List.range (htL layer)).map fun c => htLeafMid h skSeed layer tree lf c v)

#check (@l3LevelList : ∀ (h : Hash) (skSeed : BitVec 128) (k : Nat),
  List Node)

#check (@ordinaryL3Heap : ∀ (h : Hash) (skSeed : BitVec 128),
  L3Heap)

#check (@ordinaryL3Heap_level_getD : ∀ (h : Hash) (skSeed : BitVec 128) {k idx : Nat} (hk : k ≤ 8) (hidx : idx < 2 ^ (9 - k)),
  ((ordinaryL3Heap h skSeed).level k).getD idx 0 = htTreeNode h skSeed 3 0 k idx)

#check (@eval_htSubtreeM_spec : ∀ (h : Hash) (skSeed : BitVec 128) (ly tree targetLf : Nat) (v : WotsDigits) (hv : wotsValidX ly v) (precompSib : Nat) (hnePre : targetLf ≠ precompSib) (htgtN : targetLf < htN ly),
  ∀ k base, base % 2 ^ k = 0 →
      evalWithAnswerFn h (htSubtreeM skSeed ly tree targetLf v precompSib
          (htTreeNode h skSeed ly tree 0 precompSib) k base) =
        (htTreeNode h skSeed ly tree k (base / 2 ^ k),
         if base ≤ targetLf ∧ targetLf < base + 2 ^ k then
           (List.range k).map fun j => htTreeNode h skSeed ly tree j ((targetLf / 2 ^ j) ^^^ 1)
         else [],
         if base ≤ targetLf ∧ targetLf < base + 2 ^ k then
           some ((List.range (htL ly)).map fun c => htLeafMid h skSeed ly tree targetLf c v)
         else none))

#check (@queryTrace : ∀ (h : Hash),
  {α : Type} → OracleComp HashSpec α → List Query)

#check (@queryTrace_pure : ∀ (h : Hash) {α : Type} (a : α),
  queryTrace h (pure a : OracleComp HashSpec α) = [])

#check (@queryTrace_hQuery : ∀ (h : Hash) (q : Query),
  queryTrace h (hQuery q) = [q])

#check (@queryTrace_bind : ∀ (h : Hash) {α β : Type} (oa : OracleComp HashSpec α) (ob : α → OracleComp HashSpec β),
  queryTrace h (oa >>= ob) = queryTrace h oa ++ queryTrace h (ob (evalWithAnswerFn h oa)))

#check (@compBlocks_eq_sum_queryTrace : ∀ (h : Hash) {α : Type} (p : OracleComp HashSpec α),
  compBlocks h p = ((queryTrace h p).map Query.blocks).sum)

#check (@fixedQueries : ∀ {α : Type} (h : Hash) (p : OracleComp HashSpec α),
  List Query)

#check (@fixedQueries_pure : ∀ (h : Hash) {α : Type} (x : α),
  fixedQueries h (pure x : OracleComp HashSpec α) = [])

#check (@fixedQueries_hQuery : ∀ (h : Hash) (q : Query), fixedQueries h (hQuery q) = [q])

#check (@fixedQueries_bind : ∀ (h : Hash) {α β : Type} (p : OracleComp HashSpec α)
  (f : α → OracleComp HashSpec β),
  fixedQueries h (p >>= f) = fixedQueries h p ++ fixedQueries h (f (evalWithAnswerFn h p)))

#check (@padNonzeroM_zero_eq : ∀ (l u : Nat) (i : PadInputs l) (s : Nat),
  padNonzeroM l u i 0 s = pure .exhausted)

#check (@padNonzeroM_succ_eq : ∀ (l u : Nat) (i : PadInputs l) (n s : Nat),
  padNonzeroM l u i (n+1) s = (do
      let p ← padPrefixM l u i s (padJoins l) le_rfl
      if padAgrees l i p then pure (.found ⟨s,p⟩) else padNonzeroM l u i n (s+1)))

#check (@searchPadM_eq : ∀ (l u : Nat) (i : PadInputs l),
  searchPadM l u i = if padAgrees l i i.basePath then pure (.found ⟨0,i.basePath⟩)
      else padNonzeroM l u i (PAD_TRIALS-1) 1)

#check (@padLabel : ∀ (h : Hash) (l u : Nat) (i : PadInputs l) (t : Nat),
  (n : Nat) → n ≤ padJoins l → Node)

#check (@padTrialQuery : ∀ (h : Hash) (l u : Nat) (i : PadInputs l) (t : Nat) (j : Fin (padJoins l)),
  Query)

#check (@padPrefixQueries : ∀ (h : Hash) (l u : Nat) (i : PadInputs l) (t : Nat),
  (n : Nat) → n ≤ padJoins l → List Query)

#check (@padPath : ∀ (h : Hash) (l u : Nat) (i : PadInputs l) (t : Nat),
  Fin (padJoins l + 1) → Node)

#check (@padCandidate : ∀ (h : Hash) (l u : Nat) (i : PadInputs l) (t : Nat),
  PadSpine l)

#check (@eval_padPrefixM : ∀ (h : Hash) (l u : Nat) (i : PadInputs l) (t n : Nat) (hn : n ≤ padJoins l),
  evalWithAnswerFn h (padPrefixM l u i t n hn) =
      fun j => padLabel h l u i t j.val (by omega))

#check (@fixedQueries_padPrefixM : ∀ (h : Hash) (l u : Nat) (i : PadInputs l) (t n : Nat) (hn : n ≤ padJoins l),
  fixedQueries h (padPrefixM l u i t n hn) = padPrefixQueries h l u i t n hn)

#check (@padSuffix : ∀ (h : Hash) (l u : Nat) (i : PadInputs l) (n s : Nat),
  PadResult (PadSpine l))

#check (@eval_padNonzeroM : ∀ (h : Hash) (l u : Nat) (i : PadInputs l) (n s : Nat),
  evalWithAnswerFn h (padNonzeroM l u i n s) = padSuffix h l u i n s)

#check (@padSuffix_zero : ∀ (h : Hash) (l u : Nat) (i : PadInputs l) (s : Nat),
  padSuffix h l u i 0 s = .exhausted)

#check (@padSuffix_succ : ∀ (h : Hash) (l u : Nat) (i : PadInputs l) (n s : Nat),
  padSuffix h l u i (n+1) s =
      if padAgrees l i (padPath h l u i s) then .found ⟨s,padPath h l u i s⟩
      else padSuffix h l u i n (s+1))

#check (@padPaid : ∀ {l : Nat},
  PadResult (PadSpine l) → Nat)

#check (@padCommit : ∀ {α : Type},
  PadResult α → Nat)

#check (@padRows : ∀ (h : Hash) (l u : Nat) (i : PadInputs l),
  Nat → Nat → List Query)

#check (@suffixPaid : ∀ {l : Nat} (n s : Nat),
  PadResult (PadSpine l) → Nat)

#check (@PadFirst : ∀ (h : Hash) (l u : Nat) (i : PadInputs l) (s n : Nat),
  PadResult (PadSpine l) → Prop)

#check (@fixedQueries_searchPadM : ∀ (h : Hash) (l u : Nat) (i : PadInputs l),
  fixedQueries h (searchPadM l u i) =
      padRows h l u i (padPaid (evalWithAnswerFn h (searchPadM l u i))) 1)

#check (@ordinaryPadInputs : ∀ (h : Hash) (seed : BitVec 128) (l tree : Nat),
  PadInputs l)

#check (@padOutcome : ∀ (h : Hash) (seed : BitVec 128) (l tree : Nat),
  PadResult (PadSpine l))

#check (@eval_searchPadM_ordinary : ∀ (h : Hash) (seed : BitVec 128) (l u : Nat) (he : padEnabled l = true),
  evalWithAnswerFn h (searchPadM l u (ordinaryPadInputs h seed l u)) = padOutcome h seed l u)

#check (@padOutcome_disabled : ∀ (h : Hash) (seed : BitVec 128) (l u : Nat) (he : padEnabled l = false),
  padOutcome h seed l u = .found ⟨0,(ordinaryPadInputs h seed l u).basePath⟩)

#check (@padOutcome_spec : ∀ (h : Hash) (seed : BitVec 128) (l u : Nat) (he : padEnabled l = true),
  PadFirst h l u (ordinaryPadInputs h seed l u) 0 PAD_TRIALS (padOutcome h seed l u))

#check (@padOutcome_first : ∀ (h : Hash) (seed : BitVec 128) (l u : Nat) (he : padEnabled l = true),
  let i := ordinaryPadInputs h seed l u
    (∀ w, padOutcome h seed l u = .found w ↔ PadFirst h l u i 0 PAD_TRIALS (.found w)) ∧
    (padOutcome h seed l u = .exhausted ↔ PadFirst h l u i 0 PAD_TRIALS .exhausted))

#check (@PadGood : ∀ (h : Hash) (sk : SecretKey),
  Prop)

#check (@padOutcome_found : ∀ {h : Hash} {s : BitVec 128} {l u : Nat} {w : PadSpine l} (en : padEnabled l = true) (hw : padOutcome h s l u = .found w),
  PadFirst h l u (ordinaryPadInputs h s l u) 0 PAD_TRIALS (.found w))

#check (@padOutcome_exhausted : ∀ {h : Hash} {s : BitVec 128} {l u : Nat} (en : padEnabled l = true) (hw : padOutcome h s l u = .exhausted),
  ∀ t < PAD_TRIALS, padAgrees l (ordinaryPadInputs h s l u)
      (padCandidate h l u (ordinaryPadInputs h s l u) t).path ≠ true)

#check (@nodeForResult : ∀ {l : Nat} (k j : Nat) (ordinary : Node),
  PadResult (PadSpine l) → Node)

#check (@frozenNode : ∀ (h : Hash) (seed : BitVec 128) (l tree k j : Nat),
  Node)

#check (@frozenNode_found : ∀ {h : Hash} {seed : BitVec 128} {l u : Nat} {w : PadSpine l} (hw : padOutcome h seed l u = .found w) (k j : Nat),
  frozenNode h seed l u k j = w.lookup k j (htTreeNode h seed l u k j))

#check (@frozenNode_exhausted : ∀ {h : Hash} {seed : BitVec 128} {l u : Nat} (he : padOutcome h seed l u = .exhausted) (k j : Nat),
  frozenNode h seed l u k j = htTreeNode h seed l u k j)

#check (@frozenNode_disabled : ∀ (h : Hash) (seed : BitVec 128) (l u k j : Nat) (hd : padEnabled l = false),
  frozenNode h seed l u k j = htTreeNode h seed l u k j)

#check (@frozenNode_off : ∀ (h : Hash) (seed : BitVec 128) (l u k j : Nat) (hoff : ¬ (padBase l ≤ k ∧ k-padBase l < padJoins l+1 ∧ j = padIndex l k)),
  frozenNode h seed l u k j = htTreeNode h seed l u k j)

#check (@frozenNode_leaf : ∀ (h : Hash) (seed : BitVec 128) (l u j : Nat),
  frozenNode h seed l u 0 j = htTreeNode h seed l u 0 j)

#check (@frozenNode_left : ∀ (h : Hash) (seed : BitVec 128) (l u : Nat),
  frozenNode h seed l u (htHeight l-1) 0 = htTreeNode h seed l u (htHeight l-1) 0)

#check (@frozenHalves_agree : ∀ {h : Hash} {seed : BitVec 128} {l u : Nat} {w : PadSpine l} (en : padEnabled l = true) (hw : padOutcome h seed l u = .found w),
  (frozenNode h seed l u (htHeight l-1) 0).toNat % padMod l =
    (frozenNode h seed l u (htHeight l-1) 1).toNat % padMod l)

#check (@frozenNode_inMerkle : ∀ (h : Hash) (seed : BitVec 128) (l u k j : Nat),
  InMerkle (frozenNode h seed l u k j))

#check (@frozenNode_parent : ∀ (h : Hash) (seed : BitVec 128) (l u k j : Nat) (hh : k+1 < htHeight l) (skip : padEnabled l = true → ¬ (k+1 = padBase l ∧ j = padIndex l (k+1))),
  frozenNode h seed l u (k+1) j = merkleNodeOf (h (wireH l u j k
      (frozenNode h seed l u k (2*j)) (frozenNode h seed l u k (2*j+1)))))

#check (@frozenAuth : ∀ (h : Hash) (seed : BitVec 128) (l u lf n : Nat),
  List Node)

#check (@frozenAuth_getD : ∀ (h : Hash) (seed : BitVec 128) {l u lf n k : Nat} (hk : k < n),
  (frozenAuth h seed l u lf n).getD k 0 = frozenNode h seed l u k ((lf / 2^k) ^^^ 1))

#check (@eval_frozenPath_of_getD : ∀ (h : Hash) (seed : BitVec 128) {l : Nat} (hl : l < 4) (u lf : Nat) (hf : lf < htN l) (auth : List Node) (ha : ∀ k < htHeight l-1, auth.getD k 0 = frozenNode h seed l u k ((lf / 2^k) ^^^ 1)) (lastRaw : BitVec 256),
  (evalWithAnswerFn h (htVerifyClimbM l u auth (htHeight l-1) 0 lf
      (htTreeNode h seed l u 0 lf) lastRaw)).1 =
      frozenNode h seed l u (htHeight l-1) (lf / 2^(htHeight l-1)))

#check (@eval_frozenPath : ∀ (h : Hash) (seed : BitVec 128) {l : Nat} (hl : l < 4) (u lf : Nat) (hf : lf < htN l) (lastRaw : BitVec 256),
  let k := htHeight l-1
    let auth := frozenAuth h seed l u lf (htHeight l)
    (∀ d < htHeight l, auth.getD d 0 = frozenNode h seed l u d ((lf/2^d) ^^^ 1)) ∧
    (evalWithAnswerFn h (htVerifyClimbM l u auth k 0 lf (htTreeNode h seed l u 0 lf) lastRaw)).1 =
      frozenNode h seed l u k (lf/2^k))

#check (@frozenRootRaw : ∀ (h : Hash) (seed : BitVec 128) (l u : Nat),
  BitVec 256)

#check (@htRoot3Raw : ∀ (h : Hash) (seed : BitVec 128),
  BitVec 256)

#check (@wantCapture : ∀ (l d j : Nat),
  Prop)

#check (@capturePlan : ∀ (l : Nat),
  Nat → Nat → List (Nat × Nat))

#check (@mem_capturePlan : ∀ (l k idx d j : Nat),
  (d,j) ∈ capturePlan l k idx ↔ wantCapture l d j ∧ d ≤ k ∧ j / 2^(k-d) = idx)

#check (@capturePlan_nodup : ∀ (l k idx : Nat),
  (capturePlan l k idx).Nodup)

#check (@capturedAt : ∀ (N : Nat → Nat → Node) (keys : List (Nat × Nat)),
  Captures)

#check (@eval_htSubtreeCapM_spec : ∀ (h : Hash) (seed : BitVec 128) (l u lf : Nat) (v : WotsDigits) (hv : wotsValidX l v) (sib : Nat) (hne : lf ≠ sib) (hLf : lf < htN l) (k base : Nat) (hal : base % 2^k = 0),
  let N := htTreeNode h seed l u
    let old := htSubtreeM seed l u lf v sib (N 0 sib) k base
    let cap := htSubtreeCapM seed l u lf v sib (N 0 sib) k base
    evalWithAnswerFn h cap = (evalWithAnswerFn h old, capturedAt N (capturePlan l k (base/2^k))) ∧
      fixedQueries h cap = fixedQueries h old)

#check (@captured_halves_inputs : ∀ (h : Hash) (seed : BitVec 128) (l u : Nat) (en : padEnabled l = true),
  let k := htHeight l-1
    let C := fun j => capturedAt (htTreeNode h seed l u) (capturePlan l k j)
    PadInputs.ofNodes l (fun d j => ((C 0 ++ C 1).lookup (d,j)).getD 0) = ordinaryPadInputs h seed l u)

#check (@ordinaryHeapEval : ∀ (h : Hash) (seed : BitVec 128),
  L3Heap)

#check (@eval_ordinaryL3HeapM : ∀ (h : Hash) (seed : BitVec 128),
  evalWithAnswerFn h (ordinaryL3HeapM seed) = ordinaryHeapEval h seed)

#check (@ordinaryHeapEval_eq : ∀ (h : Hash) (skSeed : BitVec 128),
  ordinaryHeapEval h skSeed = ordinaryL3Heap h skSeed)

#check (@eval_ordinaryL3HeapM_heap : ∀ (h : Hash) (seed : BitVec 128),
  evalWithAnswerFn h (ordinaryL3HeapM seed) = ordinaryL3Heap h seed)

#check (@mapIdx_getD_sc : ∀ {α β : Type} (f : Nat → α → β) (xs : List α) (i : Nat) (hi : i < xs.length) (a : α) (b : β),
  (xs.mapIdx f).getD i b = f i (xs.getD i a))

#check (@frozenL3Heap : ∀ (h : Hash) (seed : BitVec 128) (w : PadSpine 3),
  L3Heap)

#check (@frozenL3Heap_level_getD : ∀ (h : Hash) (seed : BitVec 128) (w : PadSpine 3) {k idx : Nat} (hk : k ≤ 8) (hi : idx < 2 ^ (9 - k)),
  ((frozenL3Heap h seed w).level k).getD idx 0 = w.lookup k idx (htTreeNode h seed 3 0 k idx))

#check (@heapForResult : ∀ (hp : L3Heap),
  PadResult (PadSpine 3) → L3Heap)

#check (@canonL3Heap : ∀ (h : Hash) (seed : BitVec 128),
  L3Heap)

#check (@canonL3Heap_of_found : ∀ {h : Hash} {seed : BitVec 128} {w : PadSpine 3} (hw : padOutcome h seed 3 0 = .found w),
  canonL3Heap h seed = frozenL3Heap h seed w)

#check (@canonL3Heap_of_exhausted : ∀ {h : Hash} {seed : BitVec 128} (hw : padOutcome h seed 3 0 = .exhausted),
  canonL3Heap h seed = ordinaryL3Heap h seed)

#check (@canonL3Heap_level_getD : ∀ (h : Hash) (seed : BitVec 128) {k idx : Nat} (hk : k ≤ 8) (hi : idx < 2^(9-k)),
  ((canonL3Heap h seed).level k).getD idx 0 = frozenNode h seed 3 0 k idx)

#check (@canonL3Heap_topLeft : ∀ (h : Hash) (seed : BitVec 128),
  (canonL3Heap h seed).topLeft = frozenNode h seed 3 0 8 0)

#check (@canonL3Heap_topRight : ∀ (h : Hash) (seed : BitVec 128),
  (canonL3Heap h seed).topRight = frozenNode h seed 3 0 8 1)

#check (@canonL3Heap_topSib : ∀ (h : Hash) (skSeed : BitVec 128) {lf3 : Nat} (hlf3 : lf3 < 512),
  (canonL3Heap h skSeed).topSib lf3 = frozenNode h skSeed 3 0 8 ((lf3 / 2 ^ 8) ^^^ 1))

#check (@heapInputs : ∀ (hp : L3Heap),
  PadInputs 3)

#check (@heapInputs_ordinary : ∀ (h : Hash) (seed : BitVec 128),
  heapInputs (ordinaryL3Heap h seed) = ordinaryPadInputs h seed 3 0)

#check (@finishL3 : ∀ (ordinary : L3Heap) (root : Bool),
  PadResult (PadSpine 3) → OracleComp HashSpec (PadResult (L3Heap × L3RootOutput root)))

#check (@buildL3HeapM_eq : ∀ (seed : BitVec 128) (root : Bool),
  buildL3HeapM seed root = ordinaryL3HeapM seed >>= fun hp =>
      searchPadM 3 0 (heapInputs hp) >>= finishL3 hp root)

#check (@eval_buildL3HeapM : ∀ (h : Hash) (s : BitVec 128) (root : Bool),
  evalWithAnswerFn h (buildL3HeapM s root) =
      evalWithAnswerFn h (finishL3 (ordinaryL3Heap h s) root (padOutcome h s 3 0)))

#check (@eval_finishL3_exhausted : ∀ (h : Hash) (ordinary : L3Heap) (root : Bool),
  evalWithAnswerFn h (finishL3 ordinary root .exhausted) = .exhausted)

#check (@eval_finishL3_found : ∀ (h : Hash) (ordinary : L3Heap) (root : Bool) (w : PadSpine 3),
  evalWithAnswerFn h (finishL3 ordinary root (.found w)) =
      .found (ordinary.freeze w, evalWithAnswerFn h (l3RootM (ordinary.freeze w) root)))

#check (@keyRootQueries : ∀ (hp : L3Heap) (root : Bool),
  PadResult (PadSpine 3) → List Query)

#check (@fixedQueries_finishL3 : ∀ (h : Hash) (hp : L3Heap) (root : Bool) (r : PadResult (PadSpine 3)),
  fixedQueries h (finishL3 hp root r) = keyRootQueries hp root r)

#check (@fixedQueries_buildL3HeapM : ∀ (h : Hash) (s : BitVec 128) (root : Bool),
  fixedQueries h (buildL3HeapM s root) = fixedQueries h (ordinaryL3HeapM s) ++
      (padRows h 3 0 (ordinaryPadInputs h s 3 0) (padPaid (padOutcome h s 3 0)) 1 ++
       keyRootQueries (ordinaryL3Heap h s) root (padOutcome h s 3 0)))

#check (@canonRootOutput : ∀ (h : Hash) (seed : BitVec 128),
  (b : Bool) → L3RootOutput b)

#check (@eval_buildL3HeapM_found : ∀ {h : Hash} {s : BitVec 128} {w : PadSpine 3} (hw : padOutcome h s 3 0 = .found w) (b : Bool),
  evalWithAnswerFn h (buildL3HeapM s b) = .found (canonL3Heap h s, canonRootOutput h s b))

#check (@eval_buildL3HeapM_exhausted : ∀ {h : Hash} {s : BitVec 128} (he : padOutcome h s 3 0 = .exhausted) (b : Bool),
  evalWithAnswerFn h (buildL3HeapM s b) = .exhausted)

#check (@eval_buildL3HeapM_spec : ∀ (h : Hash) (seed : BitVec 128) (b : Bool),
  evalWithAnswerFn h (buildL3HeapM seed b) =
      match padOutcome h seed 3 0 with
      | .exhausted => .exhausted
      | .found _ => .found (canonL3Heap h seed,canonRootOutput h seed b))

#check (@keyOutput : PadResult (L3Heap × L3RootOutput true) → OracleComp HashSpec (Option PublicKey))

#check (@keygenIdeal_eq : ∀ (sk : SecretKey),
  keygenIdeal sk = buildL3HeapM (skSeedOf sk) true >>= keyOutput)

#check (@eval_keyOutput_found : ∀ (hp : L3Heap) (raw : L3RootOutput true) (h : Hash),
  evalWithAnswerFn h (keyOutput (.found (hp, raw))) = some (pkRootOf raw))

#check (@eval_keygenIdeal : ∀ (h : Hash) (sk : SecretKey),
  evalWithAnswerFn h (keygenIdeal sk) = match padOutcome h (skSeedOf sk) 3 0 with
      | .exhausted => none
      | .found _ => some (pkRootOf (htRoot3Raw h (skSeedOf sk))))

#check (@eval_keygenIdeal_found : ∀ {h : Hash} {sk : SecretKey} {w : PadSpine 3} (hw : padOutcome h (skSeedOf sk) 3 0 = .found w),
  evalWithAnswerFn h (keygenIdeal sk) = some (pkRootOf (htRoot3Raw h (skSeedOf sk))))

#check (@eval_keygenIdeal_exhausted : ∀ {h : Hash} {sk : SecretKey} (hw : padOutcome h (skSeedOf sk) 3 0 = .exhausted),
  evalWithAnswerFn h (keygenIdeal sk) = none)

#check (@signingFinish : ∀ (sk : SecretKey) (msg : Message) (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)),
  PadResult (L3Heap × L3RootOutput false) → OracleComp HashSpec (Option CompactSig))

#check (@withSigningHeap_eq : ∀ (sk : SecretKey) (msg : Message) (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)),
  withSigningHeap sk msg run = buildL3HeapM (skSeedOf sk) false >>= signingFinish sk msg run)

#check (@eval_signing_found : ∀ (h : Hash) (sk : SecretKey) (m : Message) (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) {w : PadSpine 3} (hw : padOutcome h (skSeedOf sk) 3 0 = .found w),
  evalWithAnswerFn h (withSigningHeap sk m run) = evalWithAnswerFn h
      (run (canonL3Heap h (skSeedOf sk)) (rOfAns (h (wirePrfMsg (skPrfOf sk) m)))))

#check (@eval_signing_exhausted : ∀ (h : Hash) (sk : SecretKey) (m : Message) (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) (he : padOutcome h (skSeedOf sk) 3 0 = .exhausted),
  evalWithAnswerFn h (withSigningHeap sk m run) = none)

#check (@eval_signMemoWithFuel_found : ∀ (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat) {w : PadSpine 3} (hw : padOutcome h (skSeedOf sk) 3 0 = .found w),
  evalWithAnswerFn h (signIdealWithFuel fuel sk m) = evalWithAnswerFn h
      (signTryLoopMemo (skSeedOf sk) m (canonL3Heap h (skSeedOf sk))
        (rOfAns (h (wirePrfMsg (skPrfOf sk) m))) fuel 0 0 [] []))

#check (@eval_signMemoWithFuel_exhausted : ∀ (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat) (he : padOutcome h (skSeedOf sk) 3 0 = .exhausted),
  evalWithAnswerFn h (signIdealWithFuel fuel sk m) = none)

#check (@eval_signPlainWithFuel_found : ∀ (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat) {w : PadSpine 3} (hw : padOutcome h (skSeedOf sk) 3 0 = .found w),
  evalWithAnswerFn h (signIdealPlainWithFuel fuel sk m) = evalWithAnswerFn h
      (signTryLoopPlain (skSeedOf sk) m (canonL3Heap h (skSeedOf sk))
        (rOfAns (h (wirePrfMsg (skPrfOf sk) m))) fuel 0))

#check (@eval_signPlainWithFuel_exhausted : ∀ (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat) (he : padOutcome h (skSeedOf sk) 3 0 = .exhausted),
  evalWithAnswerFn h (signIdealPlainWithFuel fuel sk m) = none)

#check (@ordinaryL3_trace_sites : ∀ (h : Hash) (seed : BitVec 128) {k j : Nat} (hk : k < 8) (hj : j < 2^(8-k)) {a b : Node} (hq : wireH 3 0 j k a b ∈ fixedQueries h (ordinaryL3HeapM seed)),
  a = htTreeNode h seed 3 0 k (2*j) ∧ b = htTreeNode h seed 3 0 k (2*j+1))

#check (@fixedQueries_ordinarySpine : ∀ (h : Hash) (seed : BitVec 128),
  (∀ (d : Fin (padJoins 3)) (a b : Node), let k := padBase 3+d.val
      let j := padIndex 3 k/2
      wireH 3 0 j k a b ∈ fixedQueries h (ordinaryL3HeapM seed) →
        a = htTreeNode h seed 3 0 k (2*j) ∧ b = htTreeNode h seed 3 0 k (2*j+1)) ∧
    (∀ (l u lf : Nat) (ds : WotsDigits) (d : Fin (padJoins l)) (base : Nat) (a b : Node),
      l < 3 → lf < htN l → wotsValidX l ds →
      let k := htHeight l-1
      let child := padBase l+d.val
      let j := padIndex l child/2
      let sib := lf ^^^ 1
      (base = 0 ∨ base = 2^k) →
      wireH l u j child a b ∈ fixedQueries h (htSubtreeCapM seed l u lf ds sib
        (htTreeNode h seed l u 0 sib) k base) →
      a = htTreeNode h seed l u child (2*j) ∧ b = htTreeNode h seed l u child (2*j+1)))
```

## SchemeCorrect

```lean
#check (@htCanonCur : ∀ (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest),
  Nat → Node × Node)

#check (@htCanonAuth0 : ∀ (h : Hash) (skSeed : BitVec 128) (ly tree lf : Nat),
  Node)

#check (@htWotsProgram : ∀ (ly tree lf : Nat) (curL curR a0 : Node),
  OracleComp HashSpec (Option (Nat × WotsDigits)))

#check (@htWotsOutcome : ∀ (h : Hash) (seed : BitVec 128) (ly tree lf : Nat) (x y : Node),
  Option (Nat × WotsDigits))

#check (@eval_htWotsProgram : ∀ (h : Hash) (seed : BitVec 128) (ly tree lf : Nat) (x y : Node),
  evalWithAnswerFn h (htWotsProgram ly tree lf x y (htCanonAuth0 h seed ly tree lf)) =
      htWotsOutcome h seed ly tree lf x y)

#check (@htLayerFailsAt : ∀ (h : Hash) (skSeed : BitVec 128) (ly tree lf : Nat) (curL curR : Node),
  Prop)

#check (@htLayerFails3 : ∀ (h : Hash) (skSeed : BitVec 128) (lf3 : Nat),
  Prop)

#check (@htLayerFails2 : ∀ (h : Hash) (skSeed : BitVec 128) (lf3 lf2 : Nat),
  Prop)

#check (@gd_htTree_eq : ∀ (gd : GoodDigest),
  htTree 3 gd.posNat = 0 ∧
    htTree 2 gd.posNat = gd.lf3.val ∧
    htTree 1 gd.posNat = gd.lf2.val + 512 * gd.lf3.val)

#check (@gd_htLeafAt_lt : ∀ (gd : GoodDigest) {ly : Nat} (hly : ly < 4),
  gd.htLeafAt ly < htN ly)

#check (@htN_even : ∀ (ly : Nat),
  htN ly % 2 = 0)

#check (@htN_le_pow_height : ∀ {ly : Nat} (hly : ly < 4),
  htN ly ≤ 2 ^ htHeight ly)

#check (@htWotsOutcome_some : ∀ {h : Hash} {seed : BitVec 128} {l u lf : Nat} {x y : Node} {ctr : Nat} {ds : WotsDigits} (hw : htWotsOutcome h seed l u lf x y = some (ctr,ds)),
  ctr < htMaxCtr l ∧ decodeHWotsCarry l (h (wireHWots l u lf ctr x y)) =
      some (ds,(auth0Strip l (htCanonAuth0 h seed l u lf)).2) ∧ wotsValidX l ds)

#check (@htWotsOutcome_none : ∀ {h : Hash} {s : BitVec 128} {l u lf : Nat} {x y : Node} (hw : htWotsOutcome h s l u lf x y = none) (j : Nat) (hj : j < htMaxCtr l),
  decodeHWotsTarget l (auth0Strip l (htCanonAuth0 h s l u lf)).2 (h (wireHWots l u lf j x y)) = none)

#check (@htLayerFailsAt_iff : ∀ (h : Hash) (s : BitVec 128) (l u lf : Nat) (x y : Node),
  htLayerFailsAt h s l u lf x y ↔ ∀ j < htMaxCtr l,
      decodeHWotsTarget l (auth0Strip l (htCanonAuth0 h s l u lf)).2 (h (wireHWots l u lf j x y)) = none)

#check (@authTail : ∀ (h : Hash) (seed : BitVec 128) (l u lf : Nat),
  List Node)

#check (@layerOpening : ∀ (h : Hash) (seed : BitVec 128) (l u lf ctr : Nat) (ds : WotsDigits),
  HtOut)
```
```lean
/- inductive LayerChoice where
  | wotsMiss
  | usable (out : HtOut)
  | padMiss (ordinary : HtOut) -/
#check @LayerChoice
#check @LayerChoice.wotsMiss
#check @LayerChoice.usable
#check @LayerChoice.padMiss
```

```lean
#check (@LayerChoice.fold : ∀ {α : Type} (miss : α) (good exhausted : HtOut → α),
  LayerChoice → α)

#check (@layerChoiceM : ∀ (s : BitVec 128) (hp : L3Heap) (gd : GoodDigest) (l : Nat) (x y : Node),
  OracleComp HashSpec LayerChoice)

#check (@signHtLayerWith_eq : ∀ {α : Type} (miss : α) (good exhausted : HtOut → α) (s : BitVec 128) (hp : L3Heap) (gd : GoodDigest) (l : Nat) (x y : Node),
  signHtLayerWith miss good exhausted s hp gd l x y =
      layerChoiceM s hp gd l x y >>= fun z => pure (z.fold miss good exhausted))

#check (@layerWhenHit : ∀ (h : Hash) (s : BitVec 128) (l u lf ctr : Nat) (ds : WotsDigits) (r : PadResult (PadSpine l)),
  LayerChoice)

#check (@layerFromWots : ∀ (h : Hash) (s : BitVec 128) (l u lf : Nat),
  Option (Nat × WotsDigits) → LayerChoice)

#check (@layerChoice : ∀ (h : Hash) (s : BitVec 128) (gd : GoodDigest) (l : Nat) (x y : Node),
  LayerChoice)

#check (@auth0M : ∀ (s : BitVec 128) (hp : L3Heap) (l u lf : Nat),
  OracleComp HashSpec Node)

#check (@halfWalkM : ∀ (s : BitVec 128) (l u lf : Nat) (ds : WotsDigits) (a0 : Node) (base : Nat),
  OracleComp HashSpec (HtSubOut × Captures))

#check (@lowerFinish : ∀ (l lf ctr ar : Nat) (ds : WotsDigits) (p q : HtSubOut),
  PadResult (PadSpine l) → LayerChoice)

#check (@plainLowerOut : ∀ (l lf ctr ar : Nat) (ds : WotsDigits) (p q : HtSubOut),
  HtOut)

#check (@afterWalkM : ∀ (l u lf ctr ar : Nat) (ds : WotsDigits) (p q : HtSubOut × Captures),
  OracleComp HashSpec LayerChoice)

#check (@afterCounterM : ∀ (s : BitVec 128) (hp : L3Heap) (l u lf : Nat) (a0 : Node),
  Option (Nat × WotsDigits) → OracleComp HashSpec LayerChoice)

#check (@layerChoiceM_eq : ∀ (s : BitVec 128) (hp : L3Heap) (gd : GoodDigest) (l : Nat) (x y : Node),
  let u := htTree l gd.posNat
    let lf := gd.htLeafAt l
    layerChoiceM s hp gd l x y = (do
      let a ← auth0M s hp l u lf
      let c ← htWotsProgram l u lf x y a
      afterCounterM s hp l u lf a c))

#check (@eval_auth0M : ∀ (h : Hash) (s : BitVec 128) (gd : GoodDigest) {l : Nat} (hl : l < 4),
  evalWithAnswerFn h (auth0M s (canonL3Heap h s) l (htTree l gd.posNat) (gd.htLeafAt l)) =
      htCanonAuth0 h s l (htTree l gd.posNat) (gd.htLeafAt l))

#check (@halfOutput : ∀ (h : Hash) (s : BitVec 128) (l u lf : Nat) (ds : WotsDigits) (j : Nat),
  HtSubOut)

#check (@halfCaptures : ∀ (h : Hash) (s : BitVec 128) (l u j : Nat),
  Captures)

#check (@halfCaptures_inputs : ∀ (h : Hash) (s : BitVec 128) (l u : Nat) (en : padEnabled l = true),
  PadInputs.ofNodes l (fun d j =>
      ((halfCaptures h s l u 0 ++ halfCaptures h s l u 1).lookup (d,j)).getD 0) = ordinaryPadInputs h s l u)

#check (@eval_halfWalkM : ∀ (h : Hash) (s : BitVec 128) (l u lf : Nat) (ds : WotsDigits) (j : Nat) (hv : wotsValidX l ds) (hf : lf < htN l),
  evalWithAnswerFn h (halfWalkM s l u lf ds (htCanonAuth0 h s l u lf) (j*2^(htHeight l-1))) =
      (halfOutput h s l u lf ds j, halfCaptures h s l u j))

#check (@eval_afterWalkM : ∀ (h : Hash) (s : BitVec 128) (l u lf ctr : Nat) (ds : WotsDigits) (hl : l < 3) (hf : lf < htN l),
  let pq := fun j => (halfOutput h s l u lf ds j,halfCaptures h s l u j)
    evalWithAnswerFn h (afterWalkM l u lf ctr (auth0Strip l (htCanonAuth0 h s l u lf)).1 ds (pq 0) (pq 1)) =
      layerWhenHit h s l u lf ctr ds (padOutcome h s l u))

#check (@eval_layerChoiceM : ∀ (h : Hash) (s : BitVec 128) (gd : GoodDigest) {l : Nat} (hl : l < 4) (x y : Node),
  evalWithAnswerFn h (layerChoiceM s (canonL3Heap h s) gd l x y) = layerChoice h s gd l x y)

#check (@eval_signHtLayerWith : ∀ (h : Hash) (s : BitVec 128) (gd : GoodDigest) {l : Nat} (hl : l < 4) (x y : Node) {α : Type} (miss : α) (good bad : HtOut → α),
  evalWithAnswerFn h (signHtLayerWith miss good bad s (canonL3Heap h s) gd l x y) =
      (layerChoice h s gd l x y).fold miss good bad)

#check (@fixedQueries_signHtLayerWith : ∀ {α : Type} (h : Hash) (s : BitVec 128) (hp : L3Heap) (gd : GoodDigest) (l : Nat) (x y : Node) (miss : α) (good bad : HtOut → α),
  fixedQueries h (signHtLayerWith miss good bad s hp gd l x y) =
      fixedQueries h (layerChoiceM s hp gd l x y))

#check (@frozenTopRestore : ∀ {h : Hash} {s : BitVec 128} {w : PadSpine 3} (hw : padOutcome h s 3 0 = .found w) (lf : Nat) (hf : lf < 512),
  let y := (canonL3Heap h s).topSib lf
    restoreTop ((authTopStrip y).1 / 161) (frozenNode h s 3 0 8 (lf/256)) (authTopStrip y).2 = some y)

#check (@LayerSpec : ∀ (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) (ly : Nat) (hly : ly < 4) (curL curR : Node),
  PadResult (Option HtOut) → Prop)

#check (@eval_signHtLayerM_spec : ∀ (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) {ly : Nat} (hly : ly < 4) (curL curR : Node),
  ∀ res, evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd ly curL curR) = res →
      LayerSpec h skSeed gd ly hly curL curR res)

#check (@eval_signHtLayerM_pad_exhausted : ∀ {h : Hash} {s : BitVec 128} {gd : GoodDigest} {l : Nat} {x y : Node} {ctr : Nat} {ds : WotsDigits} (hl : l < 3) (en : padEnabled l = true) (hit : htWotsOutcome h s l (htTree l gd.posNat) (gd.htLeafAt l) x y = some (ctr,ds)) (hp : padOutcome h s l (htTree l gd.posNat) = .exhausted),
  evalWithAnswerFn h (signHtLayerM s (canonL3Heap h s) gd l x y) = .exhausted)

#check (@eval_signHtLayerM_usable_won : ∀ {h : Hash} {s : BitVec 128} {gd : GoodDigest} {l : Nat} {x y : Node} {out : HtOut} (hl : l < 3) (en : padEnabled l = true) (hs : evalWithAnswerFn h (signHtLayerM s (canonL3Heap h s) gd l x y) = .found (some out)),
  ∃ w, padOutcome h s l (htTree l gd.posNat) = .found w)

#check (@eval_signAttemptM_spec : ∀ (h : Hash) (skSeed : BitVec 128) (msg : Message) (r : RVal) (gd : GoodDigest),
  ∀ res, evalWithAnswerFn h (signAttemptM skSeed (canonL3Heap h skSeed) r gd) = res →
    match (generalizing := false) res with
    | .exhausted => True
    | .found (.inl failedLayer) =>
        (failedLayer = 3 → htLayerFails3 h skSeed gd.lf3.val) ∧
        (failedLayer = 2 → htLayerFails2 h skSeed gd.lf3.val gd.lf2.val)
    | .found (.inr sig) =>
        (¬ htLayerFails3 h skSeed gd.lf3.val ∧ ¬ htLayerFails2 h skSeed gd.lf3.val gd.lf2.val) ∧
        (decodeHMsgTarget (fun lf3 => (authTopStrip ((canonL3Heap h skSeed).topSib lf3)).2) (h (wireHMsg r msg)) = some gd →
          (∃ w, padOutcome h skSeed 3 0 = .found w) →
          evalWithAnswerFn h (verifyIdeal (pkRootOf (htRoot3Raw h skSeed)) msg sig) = true))

#check (@SeedPadGood : ∀ (h : Hash) (s : BitVec 128),
  Prop)
```
```lean
/- structure RunAgrees {α : Type} (h : Hash) (p : OracleComp HashSpec (PadResult α))
    (q : OracleComp HashSpec α) : Prop where
  result : evalWithAnswerFn h p = .found (evalWithAnswerFn h q)
  trace : fixedQueries h p = fixedQueries h q -/
#check @RunAgrees
#check @RunAgrees.result
#check @RunAgrees.trace
```

```lean
#check (@layer_agrees : ∀ (h : Hash) (s : BitVec 128) (hg : SeedPadGood h s) (gd : GoodDigest) {l : Nat} (hl : l < 4) (x y : Node),
  RunAgrees h (signHtLayerM s (canonL3Heap h s) gd l x y)
      (signHtLayerWith none some some s (canonL3Heap h s) gd l x y))

#check (@signAttempt_agrees : ∀ (h : Hash) (s : BitVec 128) (hg : SeedPadGood h s) (r : RVal) (gd : GoodDigest),
  RunAgrees h (signAttemptM s (canonL3Heap h s) r gd) (signAttemptTotalM s (canonL3Heap h s) r gd))

#check (@MemoSound : ∀ (h : Hash) (skSeed : BitVec 128) (badL3 : List Nat) (badL2 : List (Nat × Nat)),
  Prop)

#check (@eval_signTryLoopMemo_eq_plain : ∀ (h : Hash) (skSeed : BitVec 128) (msg : Message) (r0 : RVal) (hg : SeedPadGood h skSeed),
  ∀ fuel trial rejCnt badL3 badL2, MemoSound h skSeed badL3 badL2 →
      evalWithAnswerFn h (signTryLoopMemo skSeed msg (canonL3Heap h skSeed) r0 fuel trial rejCnt badL3 badL2) = none ∨
      evalWithAnswerFn h (signTryLoopMemo skSeed msg (canonL3Heap h skSeed) r0 fuel trial rejCnt badL3 badL2) =
        evalWithAnswerFn h (signTryLoopPlain skSeed msg (canonL3Heap h skSeed) r0 fuel trial))

#check (@queryTrace_signTryLoopMemo_sublist : ∀ (h : Hash) (skSeed : BitVec 128) (msg : Message) (r0 : RVal) (hg : SeedPadGood h skSeed),
  ∀ fuel trial rejCnt badL3 badL2, MemoSound h skSeed badL3 badL2 →
      (queryTrace h (signTryLoopMemo skSeed msg (canonL3Heap h skSeed) r0 fuel trial rejCnt badL3 badL2)).Sublist
        (queryTrace h (signTryLoopPlain skSeed msg (canonL3Heap h skSeed) r0 fuel trial)))

#check (@eval_signIdealWithFuel_eq_plain : ∀ (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat) (hg : PadGood h sk),
  evalWithAnswerFn h (signIdealWithFuel fuel sk m) = none ∨
    evalWithAnswerFn h (signIdealWithFuel fuel sk m) = evalWithAnswerFn h (signIdealPlainWithFuel fuel sk m))

#check (@eval_signIdeal_eq_plain : ∀ (h : Hash) (sk : SecretKey) (msg : Message) (hg : PadGood h sk),
  evalWithAnswerFn h (signIdeal sk msg) = none ∨
    evalWithAnswerFn h (signIdeal sk msg) = evalWithAnswerFn h (signIdealPlain sk msg))

#check (@queryTrace_signIdealWithFuel_sublist : ∀ (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat) (hg : PadGood h sk),
  (fixedQueries h (signIdealWithFuel fuel sk m)).Sublist (fixedQueries h (signIdealPlainWithFuel fuel sk m)))

#check (@compBlocks_signIdealWithFuel_le_plain : ∀ (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat) (hg : PadGood h sk),
  compBlocks h (signIdealWithFuel fuel sk m) ≤ compBlocks h (signIdealPlainWithFuel fuel sk m))

#check (@compBlocks_signIdeal_le_plain : ∀ (h : Hash) (sk : SecretKey) (msg : Message) (hg : PadGood h sk),
  compBlocks h (signIdeal sk msg) ≤ compBlocks h (signIdealPlain sk msg))

#check (@eval_signTryLoopPlain_verify : ∀ (h : Hash) (s : BitVec 128) (m : Message) (r0 : RVal) (hg : SeedPadGood h s) (fuel : Nat),
  ∀ tr sig, evalWithAnswerFn h (signTryLoopPlain s m (canonL3Heap h s) r0 fuel tr) = some sig →
      evalWithAnswerFn h (verifyIdeal (pkRootOf (htRoot3Raw h s)) m sig) = true)

#check (@eval_signIdealPlainWithFuel_verify : ∀ (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat) (sig : CompactSig) (hg : PadGood h sk) (hs : evalWithAnswerFn h (signIdealPlainWithFuel fuel sk m) = some sig),
  evalWithAnswerFn h (verifyIdeal (pkRootOf (htRoot3Raw h (skSeedOf sk))) m sig) = true)

#check (@honest_correct : ∀ (h : Hash) (sk : SecretKey) (m : Message) (s : CompactSig) (hs : evalWithAnswerFn h (signIdeal sk m) = some s),
  ∃ pk, evalWithAnswerFn h (keygenIdeal sk) = some pk ∧ evalWithAnswerFn h (verifyIdeal pk m s) = true)

#check (@honest_correct_of_keygen : ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey) (s : CompactSig) (hk : evalWithAnswerFn h (keygenIdeal sk) = some pk) (hs : evalWithAnswerFn h (signIdeal sk m) = some s),
  evalWithAnswerFn h (verifyIdeal pk m s) = true)
```

## SchemeCounts

```lean
#check (@queryPrice : ∀ (blocks : Bool) (n : Nat),
  Nat)

#check (@oracleCost : ∀ (m : Bool) (h : Hash) {α : Type} (p : OracleComp HashSpec α),
  Nat)

#check (@oracleCalls : ∀ (h : Hash) {α : Type} (p : OracleComp HashSpec α),
  Nat)

#check (@oracleCost_blocks : ∀ (h : Hash) {α : Type} (p : OracleComp HashSpec α),
  oracleCost true h p = compBlocks h p)

#check (@compBlocks_htLeafOneChainM_none : ∀ (h : Hash) (layer tree lf ch : Nat) (sd : Node),
  compBlocks h (htLeafOneChainM layer tree lf ch none sd) = htW layer - 1)

#check (@compBlocks_htLeafPairsM_none : ∀ (h : Hash) (skSeed : BitVec 128) (layer tree lf nPairs : Nat),
  ∀ rem endsAcc midsAcc,
      compBlocks h (htLeafPairsM skSeed layer tree lf nPairs none rem endsAcc midsAcc) =
        ∑ j ∈ Finset.range rem,
          let pair := nPairs - (rem - j)
          1 + (if 2 * pair < htL layer then htW layer - 1 else 0) +
              (if 2 * pair + 1 < htL layer then htW layer - 1 else 0))

#check (@compBlocks_htLeafM_none_3 : ∀ (h : Hash) (skSeed : BitVec 128) (tree lf : Nat),
  compBlocks h (htLeafM skSeed 3 tree lf none) = 941)

#check (@compBlocks_htPadLeafM : ∀ (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat),
  compBlocks h (htPadLeafM skSeed layer tree lf) = 7)

#check (@l3HeapBase : ∀ (blocks : Bool),
  Nat)

#check (@l3HeapBase_true : l3HeapBase true = 392638)

#check (@l3HeapBase_false : l3HeapBase false = 390078)

#check (@cost_ordinaryL3HeapM : ∀ (m : Bool) (h : Hash) (seed : BitVec 128),
  oracleCost m h (ordinaryL3HeapM seed) = l3HeapBase m)

#check (@compBlocks_ordinaryL3 : ∀ (h : Hash) (seed : BitVec 128),
  compBlocks h (ordinaryL3HeapM seed) = 392638)

#check (@cost_trace : ∀ (m : Bool) (h : Hash) {α : Type} (p : OracleComp HashSpec α),
  oracleCost m h p = ((fixedQueries h p).map (fun q => queryPrice m q.blocks)).sum)

#check (@oracleCalls_eq_length_fixedQueries : ∀ (h : Hash) {α : Type} (p : OracleComp HashSpec α),
  oracleCalls h p = (fixedQueries h p).length)

#check (@cost_searchPadM : ∀ (m : Bool) (h : Hash) (l u : Nat) (i : PadInputs l),
  oracleCost m h (searchPadM l u i) = padJoins l * padPaid (evalWithAnswerFn h (searchPadM l u i)))

#check (@compBlocks_searchPadM : ∀ (h : Hash) (l u : Nat) (i : PadInputs l),
  compBlocks h (searchPadM l u i) = padJoins l * padPaid (evalWithAnswerFn h (searchPadM l u i)))

#check (@oracleCalls_searchPadM : ∀ (h : Hash) (l u : Nat) (i : PadInputs l),
  oracleCalls h (searchPadM l u i) = padJoins l * padPaid (evalWithAnswerFn h (searchPadM l u i)))

#check (@cost_finishL3 : ∀ (m : Bool) (h : Hash) (ordinary : L3Heap) (root : Bool) (r : PadResult (PadSpine 3)),
  oracleCost m h (finishL3 ordinary root r) = if root then padCommit r else 0)

#check (@cost_buildL3HeapM : ∀ (m : Bool) (h : Hash) (seed : BitVec 128) (root : Bool),
  oracleCost m h (buildL3HeapM seed root) =
      l3HeapBase m + 2 * padPaid (padOutcome h seed 3 0) +
        (if root then padCommit (padOutcome h seed 3 0) else 0))

#check (@compBlocks_buildL3HeapM_false : ∀ (h : Hash) (skSeed : BitVec 128),
  compBlocks h (buildL3HeapM skSeed false) =
      392638 + 2 * padPaid (padOutcome h skSeed 3 0))

#check (@compBlocks_buildL3HeapM_true : ∀ (h : Hash) (skSeed : BitVec 128),
  compBlocks h (buildL3HeapM skSeed true) =
      392638 + 2 * padPaid (padOutcome h skSeed 3 0) + padCommit (padOutcome h skSeed 3 0))

#check (@compBlocks_buildL3HeapM_floor : ∀ (h : Hash) (s : BitVec 128) (root : Bool),
  392638 ≤ compBlocks h (buildL3HeapM s root))

#check (@cost_keygenIdeal : ∀ (m : Bool) (h : Hash) (sk : SecretKey),
  oracleCost m h (keygenIdeal sk) = l3HeapBase m +
      2 * padPaid (padOutcome h (skSeedOf sk) 3 0) + padCommit (padOutcome h (skSeedOf sk) 3 0))

#check (@compBlocks_keygenIdeal : ∀ (h : Hash) (sk : SecretKey),
  compBlocks h (keygenIdeal sk) = 392638 + 2 * padPaid (padOutcome h (skSeedOf sk) 3 0) +
      padCommit (padOutcome h (skSeedOf sk) 3 0))

#check (@oracleCalls_keygenIdeal : ∀ (h : Hash) (sk : SecretKey),
  oracleCalls h (keygenIdeal sk) = 390078 + 2 * padPaid (padOutcome h (skSeedOf sk) 3 0) +
      padCommit (padOutcome h (skSeedOf sk) 3 0))

#check (@keygenIdeal_exhausted_cost : ∀ (h : Hash) (sk : SecretKey) (he : padOutcome h (skSeedOf sk) 3 0 = .exhausted),
  compBlocks h (keygenIdeal sk) = 458172 ∧ oracleCalls h (keygenIdeal sk) = 455612)

#check (@afterBuild : ∀ (tail : (PadSpine 3) → Nat),
  PadResult (PadSpine 3) → Nat)

#check (@afterBuild_exhausted : ∀ (tail : (PadSpine 3) → Nat),
  afterBuild tail .exhausted = 0)

#check (@afterBuild_found : ∀ (tail : (PadSpine 3) → Nat) (w : (PadSpine 3)),
  afterBuild tail (.found w) = 1 + tail w)

#check (@cost_signingPreamble : ∀ (m : Bool) (h : Hash) (sk : SecretKey) (msg : Message) (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)),
  oracleCost m h (withSigningHeap sk msg run) =
      l3HeapBase m + 2 * padPaid (padOutcome h (skSeedOf sk) 3 0) +
        afterBuild (fun w => oracleCost m h (run ((ordinaryL3Heap h (skSeedOf sk)).freeze w)
          (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))))) (padOutcome h (skSeedOf sk) 3 0))

#check (@cost_signIdealWithFuel : ∀ (m : Bool) (h : Hash) (fuel : Nat) (sk : SecretKey) (msg : Message),
  oracleCost m h (signIdealWithFuel fuel sk msg) =
      l3HeapBase m + 2 * padPaid (padOutcome h (skSeedOf sk) 3 0) +
        afterBuild (fun w => oracleCost m h (signTryLoopMemo (skSeedOf sk) msg
          ((ordinaryL3Heap h (skSeedOf sk)).freeze w)
          (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) fuel 0 0 [] [])) (padOutcome h (skSeedOf sk) 3 0))

#check (@cost_signIdealPlainWithFuel : ∀ (m : Bool) (h : Hash) (fuel : Nat) (sk : SecretKey) (msg : Message),
  oracleCost m h (signIdealPlainWithFuel fuel sk msg) =
      l3HeapBase m + 2 * padPaid (padOutcome h (skSeedOf sk) 3 0) +
        afterBuild (fun w => oracleCost m h (signTryLoopPlain (skSeedOf sk) msg
          ((ordinaryL3Heap h (skSeedOf sk)).freeze w)
          (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) fuel 0)) (padOutcome h (skSeedOf sk) 3 0))

#check (@compBlocks_signIdeal : ∀ (h : Hash) (sk : SecretKey) (msg : Message),
  compBlocks h (signIdeal sk msg) = 392638 + 2 * padPaid (padOutcome h (skSeedOf sk) 3 0) +
      afterBuild (fun w => compBlocks h (signTryLoopMemo (skSeedOf sk) msg
        ((ordinaryL3Heap h (skSeedOf sk)).freeze w)
        (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) M_FTS 0 0 [] [])) (padOutcome h (skSeedOf sk) 3 0))

#check (@oracleCalls_signIdeal : ∀ (h : Hash) (sk : SecretKey) (msg : Message),
  oracleCalls h (signIdeal sk msg) = 390078 + 2 * padPaid (padOutcome h (skSeedOf sk) 3 0) +
      afterBuild (fun w => oracleCalls h (signTryLoopMemo (skSeedOf sk) msg
        ((ordinaryL3Heap h (skSeedOf sk)).freeze w)
        (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) M_FTS 0 0 [] [])) (padOutcome h (skSeedOf sk) 3 0))

#check (@signIdealWithFuel_exhausted_cost : ∀ (h : Hash) (sk : SecretKey) (msg : Message) (fuel : Nat) (he : padOutcome h (skSeedOf sk) 3 0 = .exhausted),
  compBlocks h (signIdealWithFuel fuel sk msg) = 458172 ∧
      oracleCalls h (signIdealWithFuel fuel sk msg) = 455612)

#check (@compBlocks_bgsVerifyOwnerClimbM : ∀ (h : Hash) (pos ri owner L : Nat) (eds : List Node) (ds : List Nat),
  ∀ rem k idx cur,
      compBlocks h (bgsVerifyOwnerClimbM pos ri owner L eds ds rem k idx cur) =
        ∑ j ∈ Finset.range rem, (bgsRoundCap ri (L - 1 - (k + j)) + ds.getD (L - 1 - (k + j)) 0 + 1))

#check (@compBlocks_bgsVerifyRoundM_11 : ∀ (h : Hash) (gd : GoodDigest) (p : ParsedSig) (childRoot : Node),
  compBlocks h (bgsVerifyRoundM gd p 11 childRoot) = 49)

#check (@compBlocks_bgsVerifyRoundM_mid : ∀ (h : Hash) (gd : GoodDigest) (p : ParsedSig) {ri : Nat} (h1 : 1 ≤ ri) (h10 : ri ≤ 10) (childRoot : Node),
  compBlocks h (bgsVerifyRoundM gd p ri childRoot) = 42)

#check (@compBlocks_bgsVerifyRoundM_0 : ∀ (h : Hash) (gd : GoodDigest) (p : ParsedSig) (childRoot : Node),
  compBlocks h (bgsVerifyRoundM gd p 0 childRoot) = 53)

#check (@compBlocks_bgsVerifyMerkleM : ∀ (h : Hash) (pos : Nat),
  ∀ auth k idx cur, compBlocks h (bgsVerifyMerkleM pos k idx auth cur) = auth.length)

#check (@compBlocks_bgsVerifyFtsM : ∀ (h : Hash) (gd : GoodDigest) (p : ParsedSig),
  compBlocks h (bgsVerifyFtsM gd p) = 525)

#check (@compBlocks_htVerifyChainsM : ∀ (h : Hash) (ly tree lf s1i chainOff : Nat) (wdigs : WotsDigits) (p : ParsedSig),
  ∀ rem c off acc,
      compBlocks h (htVerifyChainsM ly tree lf s1i chainOff wdigs p rem c off acc) =
        ∑ j ∈ Finset.range rem, wotsNat wdigs (c + j))

#check (@compBlocks_htVerifyClimbM : ∀ (h : Hash) (ly tree : Nat) (authList : List Node),
  ∀ rem k idx cur lastRaw,
      compBlocks h (htVerifyClimbM ly tree authList rem k idx cur lastRaw) = rem)

#check (@cost_verifyHtLayerM_le : ∀ (m : Bool) (h : Hash) (gd : GoodDigest) (p : ParsedSig) (topCarry : Nat) (ly : Nat) (hly : ly < 4) (curLeft curRight : Node),
  oracleCost m h (verifyHtLayerM gd p topCarry ly hly curLeft curRight) ≤
      1 + htV ly + queryPrice m WOTS_LEAF_BLOCKS + (if ly < 3 then htHeight ly - 1 else htHeight 3))

#check (@compBlocks_verifyHtLayerM_le : ∀ (h : Hash) (gd : GoodDigest) (p : ParsedSig) (topCarry : Nat) (ly : Nat) (hly : ly < 4) (curLeft curRight : Node),
  compBlocks h (verifyHtLayerM gd p topCarry ly hly curLeft curRight) ≤
      1 + htV ly + WOTS_LEAF_BLOCKS + (if ly < 3 then htHeight ly - 1 else htHeight 3))

#check (@cost_verifyIdeal_le : ∀ (m : Bool) (h : Hash) (pk : PublicKey) (msg : Message) (sig : CompactSig),
  oracleCost m h (verifyIdeal pk msg sig) ≤ 2290 + 4 * queryPrice m WOTS_LEAF_BLOCKS)

#check (@compBlocks_verifyIdeal_le : ∀ (h : Hash) (pk : PublicKey) (msg : Message) (raw : CompactSig),
  compBlocks h (verifyIdeal pk msg raw) ≤ VERIFY_COMPS)

#check (@oracleCalls_verifyIdeal_le : ∀ (h : Hash) (pk : PublicKey) (msg : Message) (sig : CompactSig),
  oracleCalls h (verifyIdeal pk msg sig) ≤ 2294)
```

Inside `namespace SignLedger`:

```lean
namespace ShrincsGolfCandidate.M167_2832.Scheme.SignLedger
```

```lean
#check (@BGS_SIGN_BLOCKS : Nat)

#check (@htLeafBlocks : Nat → Nat)

#check (@htSibCost : Nat → Nat)

#check (@htTreeCost : Nat → Nat)

#check (@compBlocks_bgsSignFtsM : ∀ (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest),
  compBlocks h (bgsSignFtsM skSeed gd) = BGS_SIGN_BLOCKS)

#check (@compBlocks_htLeafM : ∀ (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) (digs : Option WotsDigits) (hv : ∀ v, digs = some v → wotsValidX layer v),
  compBlocks h (htLeafM skSeed layer tree lf digs) = htLeafBlocks layer)

#check (@compBlocks_htLeafSkipM_3 : ∀ (h : Hash) (skSeed : BitVec 128) (tree lf : Nat) (digs : WotsDigits) (hv : wotsValidX 3 digs),
  compBlocks h (htLeafSkipM skSeed 3 tree lf digs) = htTreeCost 3)

#check (@compBlocks_htSubtreeM_pair : ∀ (h : Hash) (skSeed : BitVec 128) (layer tree targetLf : Nat) (hly : layer < 3) (digs : WotsDigits) (hv : wotsValidX layer digs) (precompSib : Nat) (hsib : precompSib < htN layer) (precompNode : Node),
  compBlocks h (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode (htHeight layer - 1) 0) +
      compBlocks h (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode (htHeight layer - 1) (2 ^ (htHeight layer - 1))) =
      htTreeCost layer)
```

```lean
end ShrincsGolfCandidate.M167_2832.Scheme.SignLedger
```

Back in `Scheme`:

```lean
#check (@padExtraBlocks : ∀ (l t : Nat),
  Nat)

#check (@padExtraCalls : ∀ (l t : Nat),
  Nat)

#check (@counterBill : ∀ (padOnly : Bool) (l t : Nat),
  Option (Nat × WotsDigits) → Nat)

#check (@layerBill : ∀ (padOnly : Bool) (h : Hash) (s : BitVec 128) (gd : GoodDigest) (l : Nat) (x y : Node),
  Nat)

#check (@compBlocks_signHtLayerM : ∀ (h : Hash) (s : BitVec 128) (gd : GoodDigest) {l : Nat} (hl : l < 4) (x y : Node),
  compBlocks h (signHtLayerM s (canonL3Heap h s) gd l x y) = layerBill false h s gd l x y)

#check (@reachedCharge : ∀ (next : Node → Node → Nat),
  LayerChoice → Nat)

#check (@stageBill : ∀ (padOnly : Bool) (h : Hash) (s : BitVec 128) (gd : GoodDigest) (l : Nat) (x y : Node) (next : Node → Node → Nat),
  Nat)

#check (@attemptBill : ∀ (padOnly : Bool) (h : Hash) (s : BitVec 128) (gd : GoodDigest),
  Nat)

#check (@compBlocks_signAttemptM : ∀ (h : Hash) (s : BitVec 128) (r : RVal) (gd : GoodDigest),
  compBlocks h (signAttemptM s (canonL3Heap h s) r gd) = attemptBill false h s gd)

#check (@attemptOutcome : ∀ (h : Hash) (s : BitVec 128) (r : RVal) (gd : GoodDigest),
  PadResult (Sum Nat CompactSig))

#check (@retryCharge : ∀ (rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) (gd : GoodDigest) (next : Nat → List Nat → List (Nat × Nat) → Nat),
  PadResult (Sum Nat CompactSig) → Nat)

#check (@memoBill : ∀ (padOnly : Bool) (h : Hash) (s : BitVec 128) (m : Message) (r0 : RVal),
  Nat → Nat → Nat → List Nat → List (Nat × Nat) → Nat)

#check (@compBlocks_signTryLoopMemo : ∀ (h : Hash) (s : BitVec 128) (m : Message) (r0 : RVal) (fuel tr rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)),
  compBlocks h (signTryLoopMemo s m (canonL3Heap h s) r0 fuel tr rej b3 b2) =
      memoBill false h s m r0 fuel tr rej b3 b2)

#check (@compBlocks_signIdeal_ledger : ∀ (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat),
  compBlocks h (signIdealWithFuel fuel sk m) =
      392638 + 2 * padPaid (padOutcome h (skSeedOf sk) 3 0) +
      afterBuild (fun _ => memoBill false h (skSeedOf sk) m (rOfAns (h (wirePrfMsg (skPrfOf sk) m))) fuel 0 0 [] [])
        (padOutcome h (skSeedOf sk) 3 0))

#check (@padPaid_le : ∀ (h : Hash) (s : BitVec 128) (l u : Nat),
  padPaid (padOutcome h s l u) ≤ PAD_TRIALS-1)

#check (@attemptPadLimit : Nat)

#check (@attemptBill_pad_le : ∀ (h : Hash) (s : BitVec 128) (gd : GoodDigest),
  attemptBill true h s gd ≤ attemptPadLimit)

#check (@memoBill_pad_le : ∀ (h : Hash) (s : BitVec 128) (m : Message) (r0 : RVal) (fuel tr rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) (hj : rej ≤ REJ_CAP),
  memoBill true h s m r0 fuel tr rej b3 b2 ≤ (REJ_CAP+1-rej) * attemptPadLimit)

#check (@signPadCharges : ∀ (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat),
  Nat)

#check (@signPadCharges_le : ∀ (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat),
  signPadCharges h sk m fuel ≤ 2*(PAD_TRIALS-1) + (REJ_CAP+1)*attemptPadLimit)

#check (@signPadCharges_limit : 2*(PAD_TRIALS-1) + (REJ_CAP+1)*attemptPadLimit =
      if padEnabled 1 then 5308254 else 2686894)

#check (@signPadCharges_le_limit : ∀ (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat),
  signPadCharges h sk m fuel ≤ if padEnabled 1 then 5308254 else 2686894)
```

## Predicate and ledger definitions

The typed declarations above give the consumer-facing interfaces. The source definitions below make the
least-trial, physical-path, retry and charging conventions explicit. The last block lists the equations made
by `irreducible_def`; prefer the branch lemmas in client proofs.

```lean
/-
abbrev fixedQueries {α : Type} (h : Hash) (p : OracleComp HashSpec α) : List Query := queryTrace h p
-/
```

```lean
/-
def padLabel (h : Hash) (l u : Nat) (i : PadInputs l) (t : Nat) :
    (n : Nat) → n ≤ padJoins l → Node
  | 0, _ => i.basePath ⟨0, by omega⟩ ^^^ BitVec.ofNat 129 t
  | n+1, hn =>
    let k := padBase l+n
    merkleNodeOf (h (wireH l u (padIndex l k / 2) k (i.sibling ⟨n,hn⟩)
      (padLabel h l u i t n (by omega))))
-/
```

```lean
/-
def padTrialQuery (h : Hash) (l u : Nat) (i : PadInputs l) (t : Nat) (j : Fin (padJoins l)) : Query :=
  let k := padBase l+j.val
  wireH l u (padIndex l k / 2) k (i.sibling j) (padLabel h l u i t j.val (by omega))
-/
```

```lean
/-
def padPrefixQueries (h : Hash) (l u : Nat) (i : PadInputs l) (t : Nat) :
    (n : Nat) → n ≤ padJoins l → List Query
  | 0, _ => []
  | n+1, hn => padPrefixQueries h l u i t n (by omega) ++ [padTrialQuery h l u i t ⟨n,hn⟩]
-/
```

```lean
/-
def padPath (h : Hash) (l u : Nat) (i : PadInputs l) (t : Nat) :
    Fin (padJoins l + 1) → Node := fun j => padLabel h l u i t j.val (by omega)
-/
```

```lean
/-
def padCandidate (h : Hash) (l u : Nat) (i : PadInputs l) (t : Nat) : PadSpine l :=
  ⟨t, if t = 0 then i.basePath else padPath h l u i t⟩
-/
```

```lean
/-
def padRows (h : Hash) (l u : Nat) (i : PadInputs l) : Nat → Nat → List Query
  | 0, _ => []
  | n+1, start => padPrefixQueries h l u i start (padJoins l) le_rfl ++ padRows h l u i n (start+1)
-/
```

```lean
/-
def padPaid {l : Nat} : PadResult (PadSpine l) → Nat
  | .exhausted => PAD_TRIALS-1
  | .found w => w.tweak
-/
```

```lean
/-
def PadFirst (h : Hash) (l u : Nat) (i : PadInputs l) (s n : Nat) :
    PadResult (PadSpine l) → Prop
  | .exhausted => ∀ j, s ≤ j → j < s+n → padAgrees l i (padCandidate h l u i j).path ≠ true
  | .found w => s ≤ w.tweak ∧ w.tweak < s+n ∧ w = padCandidate h l u i w.tweak ∧
      padAgrees l i w.path = true ∧
      ∀ j, s ≤ j → j < w.tweak → padAgrees l i (padCandidate h l u i j).path ≠ true
-/
```

```lean
/-
def ordinaryPadInputs (h : Hash) (seed : BitVec 128) (l tree : Nat) : PadInputs l :=
  PadInputs.ofNodes l (htTreeNode h seed l tree)
-/
```

```lean
/-
irreducible_def padOutcome (h : Hash) (seed : BitVec 128) (l tree : Nat) : PadResult (PadSpine l) :=
  let i := ordinaryPadInputs h seed l tree
  if padEnabled l then evalWithAnswerFn h (searchPadM l tree i) else .found ⟨0,i.basePath⟩
-/
```

```lean
/-
def PadGood (h : Hash) (sk : SecretKey) : Prop :=
  ∀ gd : GoodDigest, ∀ l : Fin D_LAYERS, padEnabled l.val = true →
    ∃ w, padOutcome h (skSeedOf sk) l.val (htTree l.val gd.posNat) = .found w
-/
```

```lean
/-
def nodeForResult {l : Nat} (k j : Nat) (ordinary : Node) : PadResult (PadSpine l) → Node
  | .exhausted => ordinary
  | .found w => w.lookup k j ordinary
-/
```

```lean
/-
def frozenNode (h : Hash) (seed : BitVec 128) (l tree k j : Nat) : Node :=
  nodeForResult k j (htTreeNode h seed l tree k j) (padOutcome h seed l tree)
-/
```

```lean
/-
def frozenRootRaw (h : Hash) (seed : BitVec 128) (l u : Nat) : BitVec 256 :=
  h (wireH l u 0 (htHeight l-1) (frozenNode h seed l u (htHeight l-1) 0)
    (frozenNode h seed l u (htHeight l-1) 1))
-/
```

```lean
/-
def capturePlan (l : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | k+1, idx => capturePlan l k (2*idx) ++ capturePlan l k (2*idx+1) ++
      (if wantCapture l (k+1) idx then [(k+1,idx)] else [])
-/
```

```lean
/-
def capturedAt (N : Nat → Nat → Node) (keys : List (Nat × Nat)) : Captures :=
  keys.map fun key => (key,N key.1 key.2)
-/
```

```lean
/-
def authTail (h : Hash) (seed : BitVec 128) (l u lf : Nat) : List Node :=
  (List.range (if l < 3 then htHeight l-1 else 7)).map fun j =>
    frozenNode h seed l u (j+1) ((lf/2^(j+1)) ^^^ 1)
-/
```

```lean
/-
def htCanonCur (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) : Nat → Node × Node
  | 0 => bgsTopPair h skSeed gd.posNat
  | ly + 1 =>
      (frozenNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 0,
       frozenNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 1)
-/
```

```lean
/-
def htCanonAuth0 (h : Hash) (skSeed : BitVec 128) (ly tree lf : Nat) : Node :=
  htTreeNode h skSeed ly tree 0 (lf ^^^ 1)
-/
```

```lean
/-
def htLayerFailsAt (h : Hash) (skSeed : BitVec 128) (ly tree lf : Nat) (curL curR : Node) : Prop :=
  htWotsOutcome h skSeed ly tree lf curL curR = none
-/
```

```lean
/-
def htLayerFails3 (h : Hash) (skSeed : BitVec 128) (lf3 : Nat) : Prop :=
  htLayerFailsAt h skSeed 3 0 lf3
    (frozenNode h skSeed 2 lf3 8 0) (frozenNode h skSeed 2 lf3 8 1)
-/
```

```lean
/-
def htLayerFails2 (h : Hash) (skSeed : BitVec 128) (lf3 lf2 : Nat) : Prop :=
  htLayerFailsAt h skSeed 2 lf3 lf2
    (frozenNode h skSeed 1 (lf2 + 512 * lf3) 9 0) (frozenNode h skSeed 1 (lf2 + 512 * lf3) 9 1)
-/
```

```lean
/-
def LayerSpec (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) (ly : Nat) (hly : ly < 4)
    (curL curR : Node) : PadResult (Option HtOut) → Prop
  | .exhausted => ly < 3 ∧ padEnabled ly = true ∧ padOutcome h skSeed ly (htTree ly gd.posNat) = .exhausted
  | .found none => htLayerFailsAt h skSeed ly (htTree ly gd.posNat) (gd.htLeafAt ly) curL curR
  | .found (some (rCtr,a0Rem,s1Nd,restChs,midAuth,nextL,nextR)) =>
        ¬ htLayerFailsAt h skSeed ly (htTree ly gd.posNat) (gd.htLeafAt ly) curL curR ∧
        rCtr < htMaxCtr ly ∧
        a0Rem < htAuth0HiRadix ly * 2 ^ 104 ∧
        InStep1 s1Nd ∧
        restChs.length = htL ly - 1 ∧
        (∀ x ∈ restChs, InChain x) ∧
        midAuth.length = (if ly < 3 then htHeight ly - 1 else 7) ∧
        (∀ x ∈ midAuth, InMerkle x) ∧
        (ly < 3 → nextL = frozenNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 0 ∧
                  nextR = frozenNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 1) ∧
        (∀ p : ParsedSig,
          p.rHt ⟨ly, hly⟩ = rCtr →
          p.auth0Rem ⟨ly, hly⟩ = a0Rem →
          p.step1 ⟨1 + ly, by unfold N_STEP1; omega⟩ = s1Nd →
          sliceChains p (htChainOff ly) (htL ly - 1) = restChs →
          sliceMerkle p (htMerkleOff ly) (if ly < 3 then htHeight ly - 1 else 7) = midAuth →
          (ly = 3 → p.authTopRem = (authTopStrip ((canonL3Heap h skSeed).topSib gd.lf3.val)).1 ∧
            ∃ w, padOutcome h skSeed 3 0 = .found w) →
          evalWithAnswerFn h (verifyHtLayerM gd (normalizeOpening p) (authTopStrip ((canonL3Heap h skSeed).topSib gd.lf3.val)).2 ly hly curL curR) =
            if ly < 3 then some ((nextL, nextR), 0) else some ((0, 0), htRoot3Raw h skSeed))
-/
```

```lean
/-
def afterBuild (tail : (PadSpine 3) → Nat) : PadResult (PadSpine 3) → Nat
  | .exhausted => 0
  | .found w => 1 + tail w
-/
```

```lean
/-
def padExtraBlocks (l t : Nat) : Nat := if l < 3 ∧ padEnabled l = true then padJoins l*t else 0
-/
```

```lean
/-
abbrev padExtraCalls (l t : Nat) : Nat := padExtraBlocks l t
-/
```

```lean
/-
def counterBill (padOnly : Bool) (l t : Nat) : Option (Nat × WotsDigits) → Nat
  | none => if padOnly then 0 else htMaxCtr l
  | some (ctr,_) => (if padOnly then 0 else ctr+1+SignLedger.htTreeCost l) + padExtraBlocks l t
-/
```

```lean
/-
def layerBill (padOnly : Bool) (h : Hash) (s : BitVec 128) (gd : GoodDigest) (l : Nat) (x y : Node) : Nat :=
  let u := htTree l gd.posNat
  (if padOnly then 0 else SignLedger.htSibCost l) +
    counterBill padOnly l (padPaid (padOutcome h s l u)) (htWotsOutcome h s l u (gd.htLeafAt l) x y)
-/
```

```lean
/-
def reachedCharge (next : Node → Node → Nat) : LayerChoice → Nat
  | .usable (_,_,_,_,_,x,y) => next x y
  | .padMiss _ | .wotsMiss => 0
-/
```

```lean
/-
def stageBill (padOnly : Bool) (h : Hash) (s : BitVec 128) (gd : GoodDigest)
    (l : Nat) (x y : Node) (next : Node → Node → Nat) : Nat :=
  layerBill padOnly h s gd l x y + reachedCharge next (layerChoice h s gd l x y)
-/
```

```lean
/-
def attemptBill (padOnly : Bool) (h : Hash) (s : BitVec 128) (gd : GoodDigest) : Nat :=
  let step := stageBill padOnly h s gd
  let b := bgsTopPair h s gd.posNat
  (if padOnly then 0 else SignLedger.BGS_SIGN_BLOCKS) +
    step 0 b.1 b.2 (fun x y => step 1 x y (fun x y => step 2 x y (fun x y => step 3 x y (fun _ _ => 0))))
-/
```

```lean
/-
def retryCharge (rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) (gd : GoodDigest)
    (next : Nat → List Nat → List (Nat × Nat) → Nat) : PadResult (Sum Nat CompactSig) → Nat
  | .exhausted | .found (.inr _) => 0
  | .found (.inl fl) => if rej+1 > REJ_CAP then 0 else next (rej+1)
      (if fl=3 then gd.lf3.val :: b3 else b3) (if fl=2 then (gd.lf3.val,gd.lf2.val) :: b2 else b2)
-/
```

```lean
/-
def memoBill (padOnly : Bool) (h : Hash) (s : BitVec 128) (m : Message) (r0 : RVal) :
    Nat → Nat → Nat → List Nat → List (Nat × Nat) → Nat
  | 0, _, _, _, _ => 0
  | n+1, tr, rej, b3, b2 =>
    let r := rAt r0 tr
    let next := memoBill padOnly h s m r0 n (tr+1)
    (if padOnly then 0 else 1) +
      match decodeHMsgTarget (fun lf => (authTopStrip ((canonL3Heap h s).topSib lf)).2) (h (wireHMsg r m)) with
      | none => next rej b3 b2
      | some gd => if b3.contains gd.lf3.val || b2.contains (gd.lf3.val,gd.lf2.val)
          then next rej b3 b2 else attemptBill padOnly h s gd +
            retryCharge rej b3 b2 gd next (attemptOutcome h s r gd)
-/
```

```lean
/-
def signPadCharges (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat) : Nat :=
  let s := skSeedOf sk
  let r := padOutcome h s 3 0
  2 * padPaid r + (match r with
    | .exhausted => 0
    | .found _ => memoBill true h s m (rOfAns (h (wirePrfMsg (skPrfOf sk) m))) fuel 0 0 [] [])
-/
```

```lean
/-
def attemptPadLimit : Nat := padExtraBlocks 0 (PAD_TRIALS-1) + (padExtraBlocks 1 (PAD_TRIALS-1) +
  (padExtraBlocks 2 (PAD_TRIALS-1) + padExtraBlocks 3 (PAD_TRIALS-1)))
-/
```

```lean
#check (@padSuffix_def : ∀ (h : Hash) (l u : Nat) (i : PadInputs l) (n s : Nat),
  padSuffix h l u i n s = evalWithAnswerFn h (padNonzeroM l u i n s))

#check (@padOutcome_def : ∀ (h : Hash) (s : BitVec 128) (l u : Nat),
  padOutcome h s l u = (let i := ordinaryPadInputs h s l u
    if padEnabled l then evalWithAnswerFn h (searchPadM l u i) else .found ⟨0,i.basePath⟩))

#check (@ordinaryHeapEval_def : ∀ (h : Hash) (seed : BitVec 128),
  ordinaryHeapEval h seed =
    ⟨evalWithAnswerFn h (buildL3LevelsM 8 0 (evalWithAnswerFn h (buildL3LeavesM seed 512 []))
      [evalWithAnswerFn h (buildL3LeavesM seed 512 [])])⟩)

#check (@htWotsOutcome_def : ∀ (h : Hash) (s : BitVec 128) (l u lf : Nat) (x y : Node),
  htWotsOutcome h s l u lf x y = evalWithAnswerFn h (htWotsProgram l u lf x y (htCanonAuth0 h s l u lf)))

#check (@attemptOutcome_def : ∀ (h : Hash) (s : BitVec 128) (r : RVal) (gd : GoodDigest),
  attemptOutcome h s r gd = evalWithAnswerFn h (signAttemptM s (canonL3Heap h s) r gd))
```
