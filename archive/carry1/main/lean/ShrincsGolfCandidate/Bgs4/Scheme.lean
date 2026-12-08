import ShrincsGolfCandidate.Bgs4.Params
import ShrincsGolfCandidate.Bgs4.Wire
import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.SchemeCodec
import ShrincsGolfCandidate.Bgs4.GateCarry
import ShrincsGolfCandidate.Carry1.DecodeC

/-!
# `S = 2,874 B` Functional Specification (`keygen`, `sign`, `verify`) — carry1 on the `2,881 B` leader

Derived from the accepted 2,881-byte leader's `Bgs4/Scheme.lean` (organizer repository, Apache License 2.0).

Ideal `OracleComp HashSpec` programs for the `9L5` butterfly ABI:
1. Site-exact hash → node reductions: `guardRed` (leaf-guard step `0` `step1NodeOf`, every other guard step
   `chainNodeOf`), `chainRed` (WOTS step `0` `step1NodeOf`, later steps `chainNodeOf`), BGS leaf / inner
   owner nodes `chainNodeOf`, owner roots / Merkle-type nodes `merkleNodeOf`, top `pkRoot`.
2. Forest `D180` (`d180Unrank`), `K = 1, L = 5, r = 9, b = 2, u = 4` (`O0 = 16, Omid = 128`, butterfly
   owner coupling `owner_{s+1} = leaf_s + 32 * (owner_s % 4)`), bottom forest leaf = guard top
   (no `wireBgsLeaf` on layer 8), forest root merged (its children feed layer 0's `wireHWots`).
3. Hypertree: merged roots on layers `0..2` (`treeTopM` / `mergedChildren`), EXT-PAD secret-pad leaves
   `418..511` of the 418-leaf top tree (`padLeafM`: PRF pair `0` → 2-endpoint `wireWotsLeaf`), `skip_top` in
   sign (`treehashSkipM`), `step1Idx` / `reconstructWotsChains`.
4. Raw 97-bit randomizer `R_i = (R_0 + i) mod 2^97` and path rejection (`signTryLoop`, frozen v1).
5. EXT-11: memoized path rejection on layers `2` and `3` (`signTryLoopMemo`, used by `signIdeal`), with the
   determinism fact `layerFails_congr`, the equivalence `evalWithAnswerFn_signTryLoopMemo_eq` /
   `evalWithAnswerFn_signIdeal_eq_plain` and the query relation `queryTrace_signTryLoopMemo_sublist`.
6. Gate carry (the leader's): the signer builds the top tree once (`topTableM`) before the `H_msg` loop and accepts
   at the position's gate target (`decodeHMsgT`); the verifier reads the `16` gate bits (`decodeHMsgLo`).
7. Carry1 layer carries: the four layer digests use the dense decoders of `Carry1/DecodeC.lean`
   (`H_wots` hit `474 · T_l · N_l / 2^136`). Layer `l`'s target digit is digit `l` of the top node `auth[3][8]`
   (`layerTgt`, a function of the top table and of the address bit `pos >> 36`); the signer takes the first counter
   whose answer decodes to that digit (`decodeTargetC`) and sends it in full (`HT_CANDS = 1`); Merkle slot `40` is
   stripped to its `42` raw bits and the radix-`64` quotient digit (`topStripSig`). The verifier makes one probe per
   layer (`probeHWots`: reject a counter `≥ htMaxCtr l`, decode word and digit by `decodePairC`), collects the
   digits in layer order, rebuilds `auth[3][8]` from the gate bits, the wire's raw bits and quotient digit and the
   four digits (`topRecomp`, rejecting a recomposed quotient `≥ 69 · 2^63`) and climbs layer `3` on the spliced path
   `topSpliceAuth` (the first `GC_LEVEL = 8` wire nodes, then the node), the shape of the binding lemma's
   `verifyHtLoopK` (`Carry1/BindTest.lean`).
-/

namespace ShrincsGolfCandidate.Bgs4.Scheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Carry1
open scoped BigOperators

/-! ### Core `OracleComp HashSpec` Helpers -/

def hQuery (q : Query) : OracleComp HashSpec (BitVec 256) := HashSpec.query q

/-- Generic fresh-counter search loop (exact match to RV64IM search loops). -/
def searchLoop {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β) :
    Nat → Nat → OracleComp HashSpec (Option (Nat × β))
  | 0, _ => pure none
  | fuel + 1, ctr => do
      let ans ← hQuery (inputs ctr)
      match decode ans with
      | some v => pure (some (ctr, v))
      | none => searchLoop inputs decode fuel (ctr + 1)

def sliceNodes (nodes : Fin TOTAL_NODES → Node) (start len : Nat) : List Node :=
  (List.range len).map fun i => if h : start + i < TOTAL_NODES then nodes ⟨start + i, h⟩ else 0

/-! ### Deterministic Compression Block Counter -/

/-- Exact total SHA-256 compression blocks spent by `oa` under deterministic hash function `h`. -/
def compBlocks (h : Hash) : {α : Type} → OracleComp HashSpec α → Nat
  | _, oa =>
    OracleComp.construct
      (fun _ => 0)
      (fun q _ k => q.blocks + k (h q))
      oa

@[simp] theorem compBlocks_pure (h : Hash) {α : Type} (a : α) :
    compBlocks h (pure a : OracleComp HashSpec α) = 0 := rfl

@[simp] theorem compBlocks_hQuery (h : Hash) (q : Query) :
    compBlocks h (hQuery q) = q.blocks := by
  change q.blocks + 0 = q.blocks; omega

theorem compBlocks_bind (h : Hash) {α β : Type} (oa : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) :
    compBlocks h (oa >>= f) = compBlocks h oa + compBlocks h (f (evalWithAnswerFn h oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [compBlocks]
  | query_bind q k ih =>
    change q.blocks + compBlocks h (k (h q) >>= f) =
      (q.blocks + compBlocks h (k (h q))) + compBlocks h (f (evalWithAnswerFn h (k (h q))))
    rw [ih (h q)]; omega

@[simp] theorem evalWithAnswerFn_hQuery (h : Hash) (q : Query) :
    evalWithAnswerFn h (hQuery q) = h q := rfl

/-! ### BGS-CC Ideal Primitives (`K = 1, L = 5, r = 9, b = 2, u = 4`, `D180`) -/

/-- Guard-step reduction: the leaf guard's (`depth = BGS_L`) step `st = 0` is a
    true-width step-1 node (`step1NodeOf`, `150·2^121`); every other guard step (edge guards, leaf-guard
    steps `st ≥ 1`, hence the bottom layer's guard top) reduces to `chainNodeOf` (`138·2^121`). -/
def guardRed (depth st : Nat) (ans : BitVec 256) : Node :=
  if depth = BGS_L ∧ st = 0 then step1NodeOf ans else chainNodeOf ans

/-- Apply `steps` BGS guard-chain steps starting from `start` on `nd`. -/
def bgsGuardChainM (pos layer owner depth nodeIdx : Nat) :
    Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, steps + 1, nd => do
      let ans ← hQuery (wireBgsGuard pos 0 layer owner depth nodeIdx start nd)
      bgsGuardChainM pos layer owner depth nodeIdx (start + 1) steps (guardRed depth start ans)

theorem bgsGuardChainM_add (pos layer owner depth nodeIdx : Nat) :
    ∀ s1 s2 start nd,
      (do let mid ← bgsGuardChainM pos layer owner depth nodeIdx start s1 nd
          bgsGuardChainM pos layer owner depth nodeIdx (start + s1) s2 mid) =
      bgsGuardChainM pos layer owner depth nodeIdx start (s1 + s2) nd := by
  intro s1
  induction s1 with
  | zero => intro s2 start nd; simp [bgsGuardChainM]
  | succ s1 ih =>
    intro s2 start nd
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]
    simp only [bgsGuardChainM, bind_assoc]
    congr 1; funext ans
    rw [show start + (s1 + 1) = (start + 1) + s1 by omega]
    exact ih s2 (start + 1) (guardRed depth start ans)

/-- Run a BGS guard chain of length `cap`, optionally saving the intermediate node at `cap - e`. -/
def bgsGuardWithSave (pos layer owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) : OracleComp HashSpec (Node × Option Node) :=
  match saveE with
  | none => do
      let e ← bgsGuardChainM pos layer owner depth nodeIdx 0 cap nd
      pure (e, none)
  | some v => do
      let pre := cap - v
      let mid ← bgsGuardChainM pos layer owner depth nodeIdx 0 pre nd
      let e ← bgsGuardChainM pos layer owner depth nodeIdx pre v mid
      pure (e, some mid)

/-- BGS leaf node of leaf `leaf ∈ 0..31` (as consumed by its depth-4 edge guard): the leaf guard
    (`depth = 5, cap = 8`), then `chainNodeOf (wireBgsLeaf …)` on layers `0..7` (`rNext = some _`, indexing
    `rNext` at butterfly owner `leaf + 32 * (owner % 4)`), or the guard top itself on layer 8 (`rNext = none`). -/
def bgsLeafOneM (pos layer owner leaf : Nat) (rNext : Option (List (BitVec 256)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sd : Node) :
    OracleComp HashSpec (Node × Option Node) := do
  let saveE := match targetLeaf, cw with
    | some tl, some d => if tl = leaf then some (d ⟨5, by decide⟩).val else none
    | _, _ => none
  let (gEnd, sv) ← bgsGuardWithSave pos layer owner BGS_L leaf (bgsCap BGS_L) saveE sd
  match rNext with
  | none => pure (gEnd, sv)
  | some rs => do
      let ans ← hQuery (wireBgsLeaf pos 0 layer owner leaf gEnd
        (some (merkleNodeOf (rs.getD (leaf + 32 * (owner % 4)) 0))))
      pure (chainNodeOf ans, sv)

/-- Merge two height-`h` children nodes (`2*base`, `2*base + 1`) at depth `j = 4 - h`, running both
    edge guard chains (left then right) and saving the sibling's intermediate guard node if
    `targetLeaf` lies inside this subtree. Returns the raw `wireBgsNode` answer. -/
def bgsMergeEdgeM (pos layer owner h base : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (left right : Node) (svL svR : List Node) : OracleComp HashSpec (BitVec 256 × List Node) := do
  let j := BGS_L - 1 - h
  let cap := bgsCap j
  let saveL := match targetLeaf, cw with
    | some tl, some d =>
        if hj : j < 6 then
          if tl / 2 ^ h = 2 * base + 1 then some (d ⟨j, hj⟩).val else none
        else none
    | _, _ => none
  let saveR := match targetLeaf, cw with
    | some tl, some d =>
        if hj : j < 6 then
          if tl / 2 ^ h = 2 * base then some (d ⟨j, hj⟩).val else none
        else none
    | _, _ => none
  let (gL, midL) ← bgsGuardWithSave pos layer owner j (2 * base) cap saveL left
  let (gR, midR) ← bgsGuardWithSave pos layer owner j (2 * base + 1) cap saveR right
  let ans ← hQuery (wireBgsNode pos 0 layer owner j base gL gR)
  let root := ans
  match targetLeaf with
  | none => pure (root, [])
  | some tl =>
      if tl / 2 ^ h = 2 * base then
        pure (root, (match midR with | some m => m :: svL | none => svL))
      else if tl / 2 ^ h = 2 * base + 1 then
        pure (root, (match midL with | some m => m :: svR | none => svR))
      else
        pure (root, [])

/-- Post-order recursive BGS owner subtree of height `k + 1` (`k = 0` is a 2-leaf pair calling
    one 2-in-1 `wireBgsPrf`; `k = 4, base = 0` is the full 32-leaf owner tree). Inner children are
    consumed as `chainNodeOf` (depth `1..4`). -/
def bgsOwnerSubtreeM (skSeed : BitVec 128) (pos layer owner : Nat) (rNext : Option (List (BitVec 256)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) :
    Nat → Nat → OracleComp HashSpec (BitVec 256 × List Node)
  | 0, pair => do
      let prfAns ← hQuery (wireBgsPrf pos 0 layer owner pair skSeed)
      let s0 := seedNode (prfAns.extractLsb' 0 128)
      let s1 := seedNode (prfAns.extractLsb' 128 128)
      let (lNd, lSv) ← bgsLeafOneM pos layer owner (2 * pair) rNext targetLeaf cw s0
      let (rNd, rSv) ← bgsLeafOneM pos layer owner (2 * pair + 1) rNext targetLeaf cw s1
      let svL := match lSv with | some m => [m] | none => []
      let svR := match rSv with | some m => [m] | none => []
      bgsMergeEdgeM pos layer owner 0 pair targetLeaf cw lNd rNd svL svR
  | k + 1, base => do
      let (lNd, svL) ← bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k (2 * base)
      let (rNd, svR) ← bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k (2 * base + 1)
      bgsMergeEdgeM pos layer owner (k + 1) base targetLeaf cw (chainNodeOf lNd) (chainNodeOf rNd) svL svR

/-- Full 32-leaf BGS owner tree (`k = 4, base = 0`); the raw answer is the owner root (`merkleNodeOf`). -/
def bgsOwnerTreeM (skSeed : BitVec 128) (pos layer owner : Nat) (rNext : Option (List (BitVec 256)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) : OracleComp HashSpec (BitVec 256 × List Node) :=
  bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw 4 0

/-- Build all `nOwners` owners of BGS layer `layer` in order, saving the 6 signature nodes of `openOwner`. -/
def bgsBuildLayerOwnersM (skSeed : BitVec 128) (pos layer : Nat) (rNext : Option (List (BitVec 256)))
    (openOwner : Nat) (targetLeaf : Nat) (cw : BgsDigits) (nOwners : Nat) :
    Nat → List (BitVec 256) → List Node → OracleComp HashSpec (List (BitVec 256) × List Node)
  | 0, roots, saved => pure (roots.reverse, saved)
  | rem + 1, roots, saved => do
      let owner := nOwners - (rem + 1)
      let res ← bgsOwnerTreeM skSeed pos layer owner rNext
        (if owner = openOwner then some targetLeaf else none)
        (if owner = openOwner then some cw else none)
      let saved' := if owner = openOwner then res.2 else saved
      bgsBuildLayerOwnersM skSeed pos layer rNext openOwner targetLeaf cw nOwners rem (res.1 :: roots) saved'

/-- Codeword of BGS layer `s` (`d180Unrank` of the unranked index). -/
def layerCw (gd : GoodDigest) (s : Nat) : BgsDigits :=
  if hsLt : s < BGS_R then d180Unrank (gd.ranks ⟨s, hsLt⟩) else d180Unrank ⟨0, by decide⟩

/-- Build BGS layers `s = rem - 1` down to `0` bottom-up (`rem = 9` builds layers `8 .. 0`). -/
def bgsSignLayersM (skSeed : BitVec 128) (gd : GoodDigest) :
    Nat → Option (List (BitVec 256)) → List Node → OracleComp HashSpec (List (BitVec 256) × List Node)
  | 0, rNext, sigNodes => pure (rNext.getD [], sigNodes)
  | rem + 1, rNext, sigNodes => do
      let s := rem
      let openOwner := openOwnerNat gd s
      let targetLeaf := if hsLt : s < BGS_R then (gd.leaves ⟨s, hsLt⟩).val else 0
      let cw := layerCw gd s
      let (roots, layerSaved) ←
        bgsBuildLayerOwnersM skSeed gd.pos.toNat s rNext openOwner targetLeaf cw
          (bgsLayerOwners s) (bgsLayerOwners s) [] []
      bgsSignLayersM skSeed gd rem (some roots) (sigNodes ++ layerSaved)

/-- Reduce one level of the layer-0 owner Merkle tree (pair adjacent raw answers left-to-right,
    each consumed as `merkleNodeOf`). -/
def bgsMerklePairM (pos h : Nat) :
    Nat → List (BitVec 256) → List (BitVec 256) → OracleComp HashSpec (List (BitVec 256))
  | _, [], acc => pure acc.reverse
  | _, [_], acc => pure acc.reverse
  | idx, a :: b :: rest, acc => do
      let ans ← hQuery (wireBgsMerkle pos 0 h idx (merkleNodeOf a) (merkleNodeOf b))
      bgsMerklePairM pos h (idx + 1) rest (ans :: acc)

/-- Reduce `2^(rem+1)` layer-0 owner root answers via `rem` binary Merkle levels, saving
    `merkleNodeOf cur[idx ^^^ 1]` at each level; returns the remaining raw answers (`2` of them). -/
def bgsMerkleReduceM (pos : Nat) :
    Nat → Nat → Nat → List (BitVec 256) → List Node → OracleComp HashSpec (List (BitVec 256) × List Node)
  | 0, _, _, cur, auth => pure (cur, auth.reverse)
  | rem + 1, h, idx, cur, auth => do
      let sib := merkleNodeOf (cur.getD (idx ^^^ 1) 0)
      let nxt ← bgsMerklePairM pos h 0 cur []
      bgsMerkleReduceM pos rem (h + 1) (idx / 2) nxt (sib :: auth)

/-- Full BGS-CC FTS signing (`704,158` blocks, `58` signature nodes). The forest root (height `u - 1 = 3`)
    is merged: its two children are returned for layer 0's `wireHWots`. -/
def bgsSignFtsM (skSeed : BitVec 128) (gd : GoodDigest) :
    OracleComp HashSpec ((Node × Node) × List Node) := do
  let (layer0Roots, layerSigNodes) ← bgsSignLayersM skSeed gd BGS_R none []
  let (top2, uAuth) ← bgsMerkleReduceM gd.pos.toNat (BGS_U - 1) 0 gd.uIdx.val layer0Roots []
  let idx2 := gd.uIdx.val / 2 ^ (BGS_U - 1)
  pure ((merkleNodeOf (top2.getD 0 0), merkleNodeOf (top2.getD 1 0)),
    layerSigNodes ++ uAuth ++ [merkleNodeOf (top2.getD (idx2 ^^^ 1) 0)])

/-- Verify `rem` levels of a BGS owner tree bottom-up from height `h0` (`j = 4 - h0`). The state is
    `(chain-type current node, raw answer of the last wireBgsNode)`. -/
def bgsVerifyOwnerClimbM (pos layer owner : Nat) (cw : BgsDigits) (sigLayer : List Node) :
    Nat → Nat → Nat → Node × BitVec 256 → OracleComp HashSpec (Node × BitVec 256)
  | 0, _, _, st => pure st
  | rem + 1, h0, idx, st => do
      let j := BGS_L - 1 - h0
      let cap := bgsCap j
      let e := if hj : j < 6 then (cw ⟨j, hj⟩).val else 0
      let sibIdx := idx ^^^ 1
      let sibSig := sigLayer.getD j 0
      let gCur ← bgsGuardChainM pos layer owner j idx 0 cap st.1
      let gSib ← bgsGuardChainM pos layer owner j sibIdx (cap - e) e sibSig
      let left := if idx % 2 = 0 then gCur else gSib
      let right := if idx % 2 = 0 then gSib else gCur
      let ans ← hQuery (wireBgsNode pos 0 layer owner j (idx / 2) left right)
      bgsVerifyOwnerClimbM pos layer owner cw sigLayer rem (h0 + 1) (idx / 2) (chainNodeOf ans, ans)

/-- Verifier leaf node: `chainNodeOf (wireBgsLeaf …)` on layers `0..7`, the guard top on the bottom layer. -/
def bgsVerifyLeafNodeM (pos layer owner leaf : Nat) (gEnd : Node) :
    Option (BitVec 256) → OracleComp HashSpec Node
  | none => pure gEnd
  | some cr => do
      let a ← hQuery (wireBgsLeaf pos 0 layer owner leaf gEnd (some (merkleNodeOf cr)))
      pure (chainNodeOf a)

/-- Verify one BGS layer (`s ∈ 0..8`) given `childRoot` (`none` at `s = 8`: the leaf is the guard top)
    and its 6 signature nodes `sigLayer`; returns the raw owner-root answer. -/
def bgsVerifyLayerM (pos layer owner leaf : Nat) (cw : BgsDigits)
    (childRoot : Option (BitVec 256)) (sigLayer : List Node) : OracleComp HashSpec (BitVec 256) := do
  let eLeaf := (cw ⟨5, by decide⟩).val
  let leafSig := sigLayer.getD BGS_L 0
  let gEnd ← bgsGuardChainM pos layer owner BGS_L leaf (bgsCap BGS_L - eLeaf) eLeaf leafSig
  let leafNd ← bgsVerifyLeafNodeM pos layer owner leaf gEnd childRoot
  let r ← bgsVerifyOwnerClimbM pos layer owner cw sigLayer BGS_L 0 leaf (leafNd, 0)
  pure r.2

/-- Verify BGS layers `s = rem - 1` down to `0` bottom-up (`rem = 9` verifies `8 .. 0`). -/
def bgsVerifyLayersM (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    Nat → Option (BitVec 256) → OracleComp HashSpec (BitVec 256)
  | 0, cur => pure (cur.getD 0)
  | rem + 1, childRoot => do
      let s := rem
      let owner := openOwnerNat gd s
      let leaf := if hsLt : s < BGS_R then (gd.leaves ⟨s, hsLt⟩).val else 0
      let cw := layerCw gd s
      let sigLayer := sliceNodes nodes (bgsLayerSigBase s) (BGS_L + 1)
      let nextRoot ← bgsVerifyLayerM gd.pos.toNat s owner leaf cw childRoot sigLayer
      bgsVerifyLayersM gd nodes rem (some nextRoot)

/-- Climb the layer-0 owner Merkle auth path bottom-up, hashing every level. -/
def bgsVerifyMerkleM (pos : Nat) :
    Nat → Nat → List Node → BitVec 256 → OracleComp HashSpec (BitVec 256)
  | _, _, [], cur => pure cur
  | h, idx, sib :: rest, cur => do
      let left := if idx % 2 = 0 then merkleNodeOf cur else sib
      let right := if idx % 2 = 0 then sib else merkleNodeOf cur
      let ans ← hQuery (wireBgsMerkle pos 0 h (idx / 2) left right)
      bgsVerifyMerkleM pos (h + 1) (idx / 2) rest ans

/-- Children `(left, right)` of a merged root from the path node `cur` (raw), its index and the top sibling. -/
def mergedChildren (idx : Nat) (cur : BitVec 256) (sib : Node) : Node × Node :=
  if idx % 2 = 0 then (merkleNodeOf cur, sib) else (sib, merkleNodeOf cur)

/-- Full BGS-CC FTS verification (`443` blocks): returns the forest root's two children (merged). -/
def bgsVerifyFtsM (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    OracleComp HashSpec (Node × Node) := do
  let owner0Root ← bgsVerifyLayersM gd nodes BGS_R none
  let uAuth := sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U
  let top ← bgsVerifyMerkleM gd.pos.toNat 0 gd.uIdx.val (uAuth.take (BGS_U - 1)) owner0Root
  pure (mergedChildren (gd.uIdx.val / 2 ^ (BGS_U - 1)) top (uAuth.getD (BGS_U - 1) 0))

/-! ### Hypertree WOTS+C Ideal Primitives (`d = 4, H = 37`, 0-Indexed `wireH` Height) -/

/-- WOTS chain-step reduction (`wireF`): step `0` is the true-width step-1 node (`step1NodeOf`),
    later steps reduce to `chainNodeOf` (`134·2^121`). -/
def chainRed (start : Nat) (ans : BitVec 256) : Node :=
  if start = 0 then step1NodeOf ans else chainNodeOf ans

/-- Apply `steps` HT WOTS chain steps starting from `start` on `nd`. -/
def chainM (layer tree leaf chain : Nat) :
    Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, steps + 1, nd => do
      let ans ← hQuery (wireF layer tree leaf chain start nd)
      chainM layer tree leaf chain (start + 1) steps (chainRed start ans)

theorem chainM_add (layer tree leaf chain : Nat) :
    ∀ s1 s2 start nd,
      (do let mid ← chainM layer tree leaf chain start s1 nd
          chainM layer tree leaf chain (start + s1) s2 mid) =
      chainM layer tree leaf chain start (s1 + s2) nd := by
  intro s1
  induction s1 with
  | zero => intro s2 start nd; simp [chainM]
  | succ s1 ih =>
    intro s2 start nd
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]
    simp only [chainM, bind_assoc]
    congr 1; funext ans
    rw [show start + (s1 + 1) = (start + 1) + s1 by omega]
    exact ih s2 (start + 1) (chainRed start ans)

/-- Run one HT chain and optionally save the intermediate node at step `maxStep - vf ci`. -/
def chainWithSave (layer tree leaf ci maxStep : Nat)
    (saveV : Option (Nat → Nat)) (s : Node) : OracleComp HashSpec (Node × Option Node) :=
  match saveV with
  | none => do
      let e ← chainM layer tree leaf ci 0 maxStep s
      pure (e, none)
  | some vf => do
      let v := vf ci
      let st := maxStep - v
      let mid ← chainM layer tree leaf ci 0 st s
      let e ← chainM layer tree leaf ci st v mid
      pure (e, some mid)

/-- Compute all `htL layer` chains of one HT leaf (2-in-1 PRF + `htWotsLeafBlocks layer`-block `wireWotsLeaf`). -/
def leafM (skSeed : BitVec 128) (layer tree leaf : Nat)
    (saveV : Option (Nat → Nat)) : OracleComp HashSpec (BitVec 256 × List Node) := do
  let L := htL layer
  let maxStep := htW layer - 1
  let numPairs := (L + 1) / 2
  let rec goPairs (pair : Nat) (rem : Nat) (ends saved : List Node) :
      OracleComp HashSpec (List Node × List Node) :=
    match rem with
    | 0 => pure (ends.reverse, saved.reverse)
    | rem + 1 => do
        let ans ← hQuery (wirePrfHt layer tree leaf pair skSeed)
        let s0 := seedNode (ans.extractLsb' 0 128)
        let s1 := seedNode (ans.extractLsb' 128 128)
        let (e0, sv0) ← chainWithSave layer tree leaf (2 * pair) maxStep saveV s0
        let ends1 := e0 :: ends
        let saved1 := match sv0 with | some nd => nd :: saved | none => saved
        if 2 * pair + 1 < L then do
          let (e1, sv1) ← chainWithSave layer tree leaf (2 * pair + 1) maxStep saveV s1
          let ends2 := e1 :: ends1
          let saved2 := match sv1 with | some nd => nd :: saved1 | none => saved1
          goPairs (pair + 1) rem ends2 saved2
        else
          goPairs (pair + 1) rem ends1 saved1
  let (endpoints, saved) ← goPairs 0 numPairs [] []
  let leafAns ← hQuery (wireWotsLeaf layer tree leaf endpoints)
  pure (leafAns, saved)

/-- `skip_top` target leaf (`CONTRACT_2899.md` §5.4): every chain runs only the `w - 1 - v_ci` steps up
    to its revealed node (saved); no tails, no `wireWotsLeaf`. -/
def leafSkipM (skSeed : BitVec 128) (layer tree leaf : Nat) (vf : Nat → Nat) :
    OracleComp HashSpec (List Node) := do
  let L := htL layer
  let maxStep := htW layer - 1
  let numPairs := (L + 1) / 2
  let rec goPairs (pair : Nat) (rem : Nat) (saved : List Node) : OracleComp HashSpec (List Node) :=
    match rem with
    | 0 => pure saved.reverse
    | rem + 1 => do
        let ans ← hQuery (wirePrfHt layer tree leaf pair skSeed)
        let s0 := seedNode (ans.extractLsb' 0 128)
        let s1 := seedNode (ans.extractLsb' 128 128)
        let m0 ← chainM layer tree leaf (2 * pair) 0 (maxStep - vf (2 * pair)) s0
        if 2 * pair + 1 < L then do
          let m1 ← chainM layer tree leaf (2 * pair + 1) 0 (maxStep - vf (2 * pair + 1)) s1
          goPairs (pair + 1) rem (m1 :: m0 :: saved)
        else
          goPairs (pair + 1) rem (m0 :: saved)
  goPairs 0 numPairs []

/-- EXT-PAD secret pad leaf (`leaf ≥ htN layer`: only layer `3`, leaves `416..511`). The pair-`0` PRF answer
    (disjoint from every present leaf's PRF query) is split into its two `128`-bit halves, which are hashed as a
    2-endpoint WOTS leaf (`Site.htLeaf layer tree leaf` with parents `Seed.ht … 0`, `Seed.ht … 1`). Raw answer;
    consumed through `merkleNodeOf` like every other HT leaf. Cost `1 + htWotsLeafBlocks layer` blocks. -/
def padLeafM (skSeed : BitVec 128) (layer tree leaf : Nat) : OracleComp HashSpec (BitVec 256) := do
  let ans ← hQuery (wirePrfHt layer tree leaf 0 skSeed)
  hQuery (wireWotsLeaf layer tree leaf [seedNode (ans.extractLsb' 0 128), seedNode (ans.extractLsb' 128 128)])

/-- Post-order recursive HT Merkle treehash over leaves `0 .. 2^h - 1` (0-indexed merge height); leaf
    `i ≥ htN layer` is the EXT-PAD secret pad leaf (`padLeafM`). Returns `(root, authPath, savedChains)`. -/
def treehashM (skSeed : BitVec 128) (layer tree : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) :
    Nat → Nat → OracleComp HashSpec (BitVec 256 × List Node × List Node)
  | 0, base => do
      if base < htN layer then do
        let sv := match targetLeaf with
          | some tl => if tl = base then saveV else none
          | none => none
        let (nd, saved) ← leafM skSeed layer tree base sv
        pure (nd, [], saved)
      else do
        let nd ← padLeafM skSeed layer tree base
        pure (nd, [], [])
  | h + 1, base => do
      let (left, authL, svL) ← treehashM skSeed layer tree targetLeaf saveV h (2 * base)
      let (right, authR, svR) ← treehashM skSeed layer tree targetLeaf saveV h (2 * base + 1)
      let ans ← hQuery (wireH layer tree base h (merkleNodeOf left) (merkleNodeOf right))
      let root := ans
      match targetLeaf with
      | none => pure (root, [], [])
      | some tl =>
          if tl / 2 ^ h = 2 * base then
            pure (root, authL ++ [merkleNodeOf right], svL)
          else if tl / 2 ^ h = 2 * base + 1 then
            pure (root, authR ++ [merkleNodeOf left], svR)
          else
            pure (root, [], [])

/-- Merged layer tree (`htMerged l`, layers `0..2`): the two height-`(h-1)` halves, root NOT hashed;
    returns the root's children, the auth path (`h` nodes, the last is the sibling half) and the saved chains. -/
def treeTopM (skSeed : BitVec 128) (layer tree : Nat) (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) :
    OracleComp HashSpec ((Node × Node) × List Node × List Node) := do
  let hl := htHeight layer
  let (left, authL, svL) ← treehashM skSeed layer tree targetLeaf saveV (hl - 1) 0
  let (right, authR, svR) ← treehashM skSeed layer tree targetLeaf saveV (hl - 1) 1
  let ch := (merkleNodeOf left, merkleNodeOf right)
  match targetLeaf with
  | none => pure (ch, [], [])
  | some tl =>
      if tl / 2 ^ (hl - 1) = 0 then pure (ch, authL ++ [merkleNodeOf right], svL)
      else pure (ch, authR ++ [merkleNodeOf left], svR)

/-- `skip_top` signer tree (layer 3): siblings of the target path are built in full (`treehashM`), the
    target leaf by `leafSkipM`, and no ancestor of the target is hashed. Returns `(authPath, savedChains)`. -/
def treehashSkipM (skSeed : BitVec 128) (layer tree tl : Nat) (vf : Nat → Nat) :
    Nat → Nat → OracleComp HashSpec (List Node × List Node)
  | 0, base => do
      let saved ← leafSkipM skSeed layer tree base vf
      pure ([], saved)
  | h + 1, base => do
      if tl / 2 ^ h = 2 * base then do
        let (authL, svL) ← treehashSkipM skSeed layer tree tl vf h (2 * base)
        let (right, _, _) ← treehashM skSeed layer tree none none h (2 * base + 1)
        pure (authL ++ [merkleNodeOf right], svL)
      else do
        let (left, _, _) ← treehashM skSeed layer tree none none h (2 * base)
        let (authR, svR) ← treehashSkipM skSeed layer tree tl vf h (2 * base + 1)
        pure (authR ++ [merkleNodeOf left], svR)

/-- Signer side of HT layer `l` at the target `(tree, leaf)` with step vector `vf`: merged layers return
    the root's children; the top layer (`skip_top`) returns dummy children. -/
def htLayerSignM (skSeed : BitVec 128) (layer tree leaf : Nat) (vf : Nat → Nat) :
    OracleComp HashSpec ((Node × Node) × List Node × List Node) :=
  if htMerged layer then treeTopM skSeed layer tree (some leaf) (some vf)
  else do
    let (auth, sv) ← treehashSkipM skSeed layer tree leaf vf (htHeight layer) 0
    pure ((0, 0), auth, sv)

/-! #### Gate carry: the top tree (`layer 3`, a single tree) is built once, before the `H_msg` loop -/

/-- Post-order top-tree treehash over the height-`H` subtree at `base`, recording every node: the same queries as
    `treehashM skSeed 3 0 none none H base`; `res.2 k j` is the raw answer of node `(k, j)` of the subtree. -/
def topTblM (skSeed : BitVec 128) : Nat → Nat → OracleComp HashSpec (BitVec 256 × (Nat → Nat → BitVec 256))
  | 0, base => do
      if base < htN 3 then do
        let r ← leafM skSeed 3 0 base none
        pure (r.1, fun _ _ => r.1)
      else do
        let nd ← padLeafM skSeed 3 0 base
        pure (nd, fun _ _ => nd)
  | H + 1, base => do
      let rl ← topTblM skSeed H (2 * base)
      let rr ← topTblM skSeed H (2 * base + 1)
      let ans ← hQuery (wireH 3 0 base H (merkleNodeOf rl.1) (merkleNodeOf rr.1))
      pure (ans, fun k j => if k = H + 1 then ans else if j / 2 ^ (H - k) = 2 * base then rl.2 k j else rr.2 k j)

/-- The full top-tree table below the (never hashed) root: the two height-`8` halves. -/
def topTableM (skSeed : BitVec 128) : OracleComp HashSpec (Nat → Nat → BitVec 256) := do
  let rl ← topTblM skSeed (htHeight 3 - 1) 0
  let rr ← topTblM skSeed (htHeight 3 - 1) 1
  pure (fun k j => if j / 2 ^ (htHeight 3 - 1 - k) = 0 then rl.2 k j else rr.2 k j)

/-- Top-tree auth path of leaf `tl`, read from the table (`htHeight 3` nodes, bottom-up). -/
def topAuthOf (tbl : Nat → Nat → BitVec 256) (tl : Nat) : List Node :=
  (List.range (htHeight 3)).map fun k => merkleNodeOf (tbl k ((tl / 2 ^ k) ^^^ 1))

/-- Signer side of HT layer `l` with the top table: merged layers as `htLayerSignM`; the top layer re-derives only
    the target leaf's revealed chain nodes (`leafSkipM`) and reads its auth path from the table. -/
def htLayerSignG (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (layer tree leaf : Nat) (vf : Nat → Nat) :
    OracleComp HashSpec ((Node × Node) × List Node × List Node) :=
  if htMerged layer then treeTopM skSeed layer tree (some leaf) (some vf)
  else do
    let sv ← leafSkipM skSeed layer tree leaf vf
    pure ((0, 0), topAuthOf tbl leaf, sv)

/-- Climb HT `auth` path bottom-to-top from `(h = 0, leafIdx, cur)` with 0-indexed `wireH` height. -/
def authClimbM (layer tree : Nat) :
    Nat → Nat → List Node → BitVec 256 → OracleComp HashSpec (BitVec 256)
  | _, _, [], cur => pure cur
  | h, idx, sib :: rest, cur => do
      let left := if idx % 2 = 0 then merkleNodeOf cur else sib
      let right := if idx % 2 = 0 then sib else merkleNodeOf cur
      let ans ← hQuery (wireH layer tree (idx / 2) h left right)
      authClimbM layer tree (h + 1) (idx / 2) rest ans

/-- Verify one HT leaf: reconstruct the `htL layer` chain ends and hash the WOTS leaf (raw answer). -/
def verifyLeafM (layer tree leaf : Nat) (vf : Nat → Nat) (chains : List Node) :
    OracleComp HashSpec (BitVec 256) := do
  let maxStep := htW layer - 1
  let rec goChains (ci : Nat) (cs : List Node) (acc : List Node) : OracleComp HashSpec (List Node) :=
    match cs with
    | [] => pure acc.reverse
    | c :: rest => do
        let v := vf ci
        let e ← chainM layer tree leaf ci (maxStep - v) v c
        goChains (ci + 1) rest (e :: acc)
  let endpoints ← goChains 0 chains []
  hQuery (wireWotsLeaf layer tree leaf endpoints)

/-! ### Top-Level Ideal Programs (`keygenIdeal`, `signIdeal`, `verifyIdeal`, `idealProgram`) -/

def skPrfOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 0 128
def skSeedOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 128 128

/-- Top public key `pkRoot`: the low `128` bits of the layer-3 root answer. -/
def pkRootOf (ans : BitVec 256) : PublicKey := ans.extractLsb' 0 128

def keygenIdeal (sk : SecretKey) : OracleComp HashSpec (Option PublicKey) := do
  let (root, _, _) ← treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0
  pure (some (pkRootOf root))

/-- Hypertree signing loop: accumulates the HT step-1 nodes, the non-step-1 chains, the auth nodes
    (layer order `0..3`) and the counters (reversed). Layer `l` takes the first counter whose `H_wots` answer
    decodes with the target digit `tg l` (`decodeTargetC`). `none` = some layer's PR counter range is exhausted. -/
def signHtLoop (skSeed : BitVec 128) (tg : Nat → Nat) :
    Nat → Nat → Node × Node → List Node → List Node → List Node → List Nat →
    OracleComp HashSpec (Option (List Node × List Node × List Node × List Nat))
  | 0, _, _, s1s, oths, auths, ctrs => pure (some (s1s, oths, auths, ctrs.reverse))
  | rem + 1, remPos, cur, s1s, oths, auths, ctrs => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let found ← searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2) (decodeTargetC l (tg l)) (htMaxCtr l) 0
      match found with
      | none => pure none
      | some (ctrL, vHt) => do
          let (next, authL, chainsL) ← htLayerSignM skSeed l tree leaf (htVf vHt)
          let i1 := step1Idx l vHt
          signHtLoop skSeed tg rem tree next (s1s ++ [chainsL.getD i1 0]) (oths ++ removeAt i1 chainsL)
            (auths ++ authL) (ctrL :: ctrs)

/-- `signHtLoop` with the top table (`htLayerSignG`). -/
def signHtLoopG (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (tg : Nat → Nat) :
    Nat → Nat → Node × Node → List Node → List Node → List Node → List Nat →
    OracleComp HashSpec (Option (List Node × List Node × List Node × List Nat))
  | 0, _, _, s1s, oths, auths, ctrs => pure (some (s1s, oths, auths, ctrs.reverse))
  | rem + 1, remPos, cur, s1s, oths, auths, ctrs => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let found ← searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2) (decodeTargetC l (tg l)) (htMaxCtr l) 0
      match found with
      | none => pure none
      | some (ctrL, vHt) => do
          let (next, authL, chainsL) ← htLayerSignG skSeed tbl l tree leaf (htVf vHt)
          let i1 := step1Idx l vHt
          signHtLoopG skSeed tbl tg rem tree next (s1s ++ [chainsL.getD i1 0]) (oths ++ removeAt i1 chainsL)
            (auths ++ authL) (ctrL :: ctrs)

/-- The top node `auth[3][8]` of position `pos`: the level-`8` sibling of top leaf `pos >> 28`, read from the top
    table (the half opposite to the target's, selected by the address bit `pos >> 36`). -/
def topNodeOf (tbl : Nat → Nat → BitVec 256) (pos : Nat) : Node :=
  merkleNodeOf (tbl GC_LEVEL ((pos / 2 ^ htBitOffset 3 / 2 ^ GC_LEVEL) ^^^ 1))

/-- Gate target of position `pos`: the low `16` bits of `auth[3][8]` (the level-`8` sibling of top leaf
    `pos >> 28`), read from the top table. -/
def gateTgt (tbl : Nat → Nat → BitVec 256) (pos : Nat) : Nat :=
  gcLow (merkleNodeOf (tbl GC_LEVEL ((pos / 2 ^ htBitOffset 3 / 2 ^ GC_LEVEL) ^^^ 1)))

theorem gateTgt_eq_topNodeOf (tbl : Nat → Nat → BitVec 256) (pos : Nat) :
    gateTgt tbl pos = gcLow (topNodeOf tbl pos) := rfl

/-- Carry1: the target digit of layer `l` at position `pos`, digit `l` of the top node `auth[3][8]`
    (`Carry1.nodeDigit`; layer order `0..3`). -/
def layerTgt (tbl : Nat → Nat → BitVec 256) (pos : Nat) (l : Nat) : Nat := nodeDigit l (topNodeOf tbl pos)

/-- The first `n` target digits, in layer order (the verifier's collected digits after `n` layers). -/
def tgPrefix (tg : Nat → Nat) (n : Nat) : List Nat := (List.range n).map tg

theorem tgPrefix_succ (tg : Nat → Nat) (n : Nat) : tgPrefix tg (n + 1) = tgPrefix tg n ++ [tg n] := by
  unfold tgPrefix; rw [List.range_succ, List.map_append]; rfl

theorem tgPrefix_zero (tg : Nat → Nat) : tgPrefix tg 0 = [] := rfl

theorem tgPrefix_four_layerTgt (tbl : Nat → Nat → BitVec 256) (pos : Nat) :
    tgPrefix (layerTgt tbl pos) 4 = topDigits (topNodeOf tbl pos) := rfl

/-- Signer-side `H_msg` decode (gate carry): the gate-carry bits must equal the position's gate target. -/
def decodeHMsgT (tbl : Nat → Nat → BitVec 256) (ans : BitVec 256) : Option GoodDigest :=
  decodeHMsg (gateXor (gateTgt tbl (extractPos ans).toNat) ans)

/-- Signer outcome of one accepted `R_i`: the randomizer, the `58` FTS nodes and the HT pieces. -/
abbrev SignRes := RVal × List Node × (List Node × List Node × List Node × List Nat)

/-- `H_msg` trial loop with path rejection (`CONTRACT_2899.md` §6) and the gate-carry test (`decodeHMsgT`):
    trial `i` uses `R_i = R_0 + i`; an accepted digest whose HT path exhausts a counter range is abandoned and
    the loop moves on to `i + 1`. -/
def signTryLoop (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (r0 : RVal) (msg : Message) :
    Nat → Nat → OracleComp HashSpec (Option SignRes)
  | 0, _ => pure none
  | fuel + 1, i => do
      let ans ← hQuery (wireHMsg (rAt r0 i) msg)
      match decodeHMsgT tbl ans with
      | none => signTryLoop skSeed tbl r0 msg fuel (i + 1)
      | some gd => do
          let (children, fts) ← bgsSignFtsM skSeed gd
          let htRes ← signHtLoopG skSeed tbl (layerTgt tbl gd.pos.toNat) D_LAYERS gd.pos.toNat children [] [] [] []
          match htRes with
          | none => signTryLoop skSeed tbl r0 msg fuel (i + 1)
          | some res => pure (some (rAt r0 i, fts, res))

/-! #### EXT-11: memoized path rejection on layers `2` and `3` (`CONTRACT_2899_DELTA_MEMO_L3.md`)

A failed layer-`l` counter search depends only on `(h, skSeed, l, pos >> htBitOffset l)` (`layerFails_congr`), so a
later accepted trial whose position lies under an already-failed layer-`2` / layer-`3` prefix would fail again
(`signTryLoop`, the frozen v1 signer, is kept unchanged under its name). `signTryLoopMemo` skips such a trial right
after `decodeHMsg` (its only cost is its `H_msg` compression); `evalWithAnswerFn_signTryLoopMemo_eq` proves both loops
return the same value for every oracle, and `queryTrace_signTryLoopMemo_sublist` that the memoized queries are a
sublist of the frozen signer's. -/

/-- `signHtLoop` that reports the failing layer: `Sum.inl l` iff layer `l`'s counter range is exhausted. -/
def signHtLoopE (skSeed : BitVec 128) (tg : Nat → Nat) :
    Nat → Nat → Node × Node → List Node → List Node → List Node → List Nat →
    OracleComp HashSpec (Sum Nat (List Node × List Node × List Node × List Nat))
  | 0, _, _, s1s, oths, auths, ctrs => pure (Sum.inr (s1s, oths, auths, ctrs.reverse))
  | rem + 1, remPos, cur, s1s, oths, auths, ctrs => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let found ← searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2) (decodeTargetC l (tg l)) (htMaxCtr l) 0
      match found with
      | none => pure (Sum.inl l)
      | some (ctrL, vHt) => do
          let (next, authL, chainsL) ← htLayerSignM skSeed l tree leaf (htVf vHt)
          let i1 := step1Idx l vHt
          signHtLoopE skSeed tg rem tree next (s1s ++ [chainsL.getD i1 0]) (oths ++ removeAt i1 chainsL)
            (auths ++ authL) (ctrL :: ctrs)

/-- `signHtLoopE` with the top table. -/
def signHtLoopEG (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (tg : Nat → Nat) :
    Nat → Nat → Node × Node → List Node → List Node → List Node → List Nat →
    OracleComp HashSpec (Sum Nat (List Node × List Node × List Node × List Nat))
  | 0, _, _, s1s, oths, auths, ctrs => pure (Sum.inr (s1s, oths, auths, ctrs.reverse))
  | rem + 1, remPos, cur, s1s, oths, auths, ctrs => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let found ← searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2) (decodeTargetC l (tg l)) (htMaxCtr l) 0
      match found with
      | none => pure (Sum.inl l)
      | some (ctrL, vHt) => do
          let (next, authL, chainsL) ← htLayerSignG skSeed tbl l tree leaf (htVf vHt)
          let i1 := step1Idx l vHt
          signHtLoopEG skSeed tbl tg rem tree next (s1s ++ [chainsL.getD i1 0]) (oths ++ removeAt i1 chainsL)
            (auths ++ authL) (ctrL :: ctrs)

/-- Memo of failed path prefixes inside one sign call: `b2` = failed layer-`2` prefixes `pos >> 18`
    (`< 418 · 2^10`), `b3` = failed layer-`3` leaves `pos >> 28` (`< 418`). The machine keeps them as the zero-initialised
    bitmaps `BAD_L2` / `BAD_L3`. -/
structure MemoPR where
  b2 : Finset Nat
  b3 : Finset Nat

def MemoPR.empty : MemoPR := ⟨∅, ∅⟩

/-- Layer-`l` position prefix `pos >> htBitOffset l` (`x2 = pos >> 18`, `leaf3 = pos >> 28`). -/
def memoIdx (l pos : Nat) : Nat := pos / 2 ^ htBitOffset l

/-- Skip an accepted digest whose position lies under a recorded failed prefix. -/
def memoSkip (m : MemoPR) (pos : Nat) : Bool :=
  decide (memoIdx 3 pos ∈ m.b3) || decide (memoIdx 2 pos ∈ m.b2)

/-- Record a path rejected at layer `l` (only layers `2` and `3` are memoized). -/
def memoAdd (m : MemoPR) (l pos : Nat) : MemoPR :=
  if l = 2 then { m with b2 := insert (memoIdx 2 pos) m.b2 }
  else if l = 3 then { m with b3 := insert (memoIdx 3 pos) m.b3 }
  else m

/-- SIGN-CAP: non-skipped path rejections tolerated per sign call; the `REJ_CAP + 1`-th one fails the call
    (machine: `REJ_CNT` at `0x1D038`, `rej_cap` stub). -/
def REJ_CAP : Nat := 14

/-- `H_msg` trial loop with MEMOIZED path rejection (EXT-11, replaces `CONTRACT_2899.md` §6 rejection): as
    `signTryLoop`, but an accepted digest under a recorded failed layer-`2` / layer-`3` prefix is skipped right after
    `decodeHMsg`, and a path rejected at layer `2` / `3` records its prefix. SIGN-CAP: `k` counts the non-skipped
    rejections so far; a rejection with `k = REJ_CAP` fails the call. -/
def signTryLoopMemo (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (r0 : RVal) (msg : Message) :
    Nat → Nat → MemoPR → Nat → OracleComp HashSpec (Option SignRes)
  | 0, _, _, _ => pure none
  | fuel + 1, i, m, k => do
      let ans ← hQuery (wireHMsg (rAt r0 i) msg)
      match decodeHMsgT tbl ans with
      | none => signTryLoopMemo skSeed tbl r0 msg fuel (i + 1) m k
      | some gd =>
          if memoSkip m gd.pos.toNat then signTryLoopMemo skSeed tbl r0 msg fuel (i + 1) m k
          else do
            let (children, fts) ← bgsSignFtsM skSeed gd
            let htRes ← signHtLoopEG skSeed tbl (layerTgt tbl gd.pos.toNat) D_LAYERS gd.pos.toNat children
              [] [] [] []
            match htRes with
            | Sum.inl l =>
                if k = REJ_CAP then pure none
                else signTryLoopMemo skSeed tbl r0 msg fuel (i + 1) (memoAdd m l gd.pos.toNat) (k + 1)
            | Sum.inr res => pure (some (rAt r0 i, fts, res))

/-- The sign program (EXT-11: memoized path rejection, memo empty at entry; gate and layer carries: the top table is
    built before the trial loop and slot `40` is stripped to its `42` raw bits and quotient digit, `topStripSig`). -/
def signIdeal (input : SecretKey × Message) : OracleComp HashSpec (Option (Bytes S_BYTES)) := do
  let (sk, msg) := input
  let rAns ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  let tbl ← topTableM (skSeedOf sk)
  let res ← signTryLoopMemo (skSeedOf sk) tbl (rOfAns rAns) msg M_FTS 0 MemoPR.empty 0
  match res with
  | none => pure none
  | some (r, fts, (s1s, oths, auths, ctrsHt)) =>
      pure (some (encodeSig (topStripSig (mkParsedSig r fts s1s oths auths ctrsHt))))

/-- The frozen `CONTRACT_2899.md` v1 sign program (un-memoized `signTryLoop`), kept for downstream transfer:
    `evalWithAnswerFn_signIdeal_eq_plain`. -/
def signIdealPlain (input : SecretKey × Message) : OracleComp HashSpec (Option (Bytes S_BYTES)) := do
  let (sk, msg) := input
  let rAns ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  let tbl ← topTableM (skSeedOf sk)
  let res ← signTryLoop (skSeedOf sk) tbl (rOfAns rAns) msg M_FTS 0
  match res with
  | none => pure none
  | some (r, fts, (s1s, oths, auths, ctrsHt)) =>
      pure (some (encodeSig (topStripSig (mkParsedSig r fts s1s oths auths ctrsHt))))

/-- Carry1: one-probe layer digest. The full counter `c` is checked below `htMaxCtr l`; its `H_wots` answer is
    decoded by the dense pair decoder (word, carried digit). -/
def probeHWots (l tree leaf c : Nat) (cur : Node × Node) : OracleComp HashSpec (Option (WotsDigits × Nat)) :=
  if c < htMaxCtr l then do
    let wAns ← hQuery (wireHWots l tree leaf c cur.1 cur.2)
    pure (decodePairC l wAns)
  else pure none

/-- Verifier hypertree loop (carry1; the shape of the binding lemma's `verifyHtLoopK`): one `H_wots` probe per layer
    with the full counter; the carried digits are collected in layer order (`ds`); merged layers hand the root's
    children to the next `H_wots`; the top layer rebuilds `auth[3][8]` from the gate bits, the wire's raw bits and
    quotient digit (`cin`) and the four digits (`topRecomp`, rejecting a recomposed quotient `≥ 69 · 2^63`) and
    climbs the spliced path `topSpliceAuth auth node` (the first `GC_LEVEL = 8` wire nodes, then the node). -/
def verifyHtLoop (p : ParsedSig) (cin : TopCarry) :
    Nat → Nat → Node × Node → List Nat → OracleComp HashSpec (Option (BitVec 256))
  | 0, _, _, _ => pure none
  | rem + 1, remPos, cur, ds => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let ctrL := p.ctrsHt ⟨l, by dsimp only [l]; unfold D_LAYERS; omega⟩
      let res ← probeHWots l tree leaf ctrL cur
      match res with
      | none => pure none
      | some (vHt, d) => do
          let chains := reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)
          let leafAns ← verifyLeafM l tree leaf (htVf vHt) chains
          let auth := htAuthOf p l
          if htMerged l then do
            let top ← authClimbM l tree 0 leaf (auth.take (hl - 1)) leafAns
            verifyHtLoop p cin rem tree
              (mergedChildren (leaf / 2 ^ (hl - 1)) top (auth.getD (hl - 1) 0)) (ds ++ [d])
          else
            match topRecomp ⟨cin.gate, cin.raw, ds ++ [d], cin.sq⟩ with
            | none => pure none
            | some node => do
                let top ← authClimbM l tree 0 leaf (topSpliceAuth auth node) leafAns
                pure (some top)

/-- The verifier after the signature decode (the shape of the binding lemma's `verifyCoreK`): the gate bits are read
    from the message digest answer (`gateC16`, not tested), the raw bits and quotient digit from the wire. -/
def verifyCore (msg : Message) (pk : PublicKey) (ws : WireSigC) : OracleComp HashSpec (Option Unit) := do
  let hAns ← hQuery (wireHMsg ws.p.r msg)
  match decodeHMsgLo hAns with
  | none => pure none
  | some gd => do
      let children ← bgsVerifyFtsM gd (bgsNodesOf ws.p)
      let topRes ← verifyHtLoop ws.p (carryOfW hAns ws) D_LAYERS gd.pos.toNat children []
      match topRes with
      | none => pure none
      | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none

/-- The verify program (the shape of the binding lemma's `verifyIdealK` at the wire decode `decodeSigW`). -/
def verifyIdeal (input : Message × PublicKey × Bytes S_BYTES) : OracleComp HashSpec (Option Unit) :=
  match decodeSigW input.2.2 with
  | none => pure none
  | some ws => verifyCore input.1 input.2.1 ws

def idealProgram : (p : Program) → Input bgs4Sizes p → OracleComp HashSpec (Option (Output bgs4Sizes p))
  | .keygen, sk => keygenIdeal sk
  | .sign, input => signIdeal input
  | .verify, input => verifyIdeal input

/-! ### Exact Compression Block Counts -/

theorem compBlocks_bgsGuardChainM (h : Hash) (pos layer owner depth nodeIdx : Nat) :
    ∀ steps start nd,
      compBlocks h (bgsGuardChainM pos layer owner depth nodeIdx start steps nd) = steps := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [bgsGuardChainM]
  | succ steps ih =>
    intro start nd
    unfold bgsGuardChainM
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireBgsGuard, evalWithAnswerFn_hQuery, ih]
    omega

theorem compBlocks_bgsGuardWithSave (h : Hash) (pos layer owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) (hle : ∀ v, saveE = some v → v ≤ cap) :
    compBlocks h (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd) = cap := by
  unfold bgsGuardWithSave
  cases saveE with
  | none => rw [compBlocks_bind, compBlocks_bgsGuardChainM, compBlocks_pure]; omega
  | some v =>
    have hv := hle v rfl
    rw [compBlocks_bind, compBlocks_bgsGuardChainM, compBlocks_bind, compBlocks_bgsGuardChainM,
      compBlocks_pure]
    omega

/-- Valid BGS codeword predicate (every `bgsUnrank r`, hence every `d180Unrank k`, satisfies this). -/
def validBgsCw (cw : Option BgsDigits) : Prop :=
  match cw with
  | none => True
  | some d => ∀ j : Fin 6, (d j).val ≤ bgsCap j.val

theorem validBgsCw_unrank (r : Fin BGS_N) : validBgsCw (some (bgsUnrank r)) :=
  fun j => bgsUnrank_cap r j

theorem validBgsCw_d180 (k : Fin BGS_NP) : validBgsCw (some (d180Unrank k)) :=
  fun j => d180Unrank_cap k j

theorem validBgsCw_layerCw (gd : GoodDigest) (s : Nat) : validBgsCw (some (layerCw gd s)) := by
  unfold layerCw; split_ifs <;> exact validBgsCw_d180 _

/-- `wireBgsLeaf` blocks of one leaf: `1` on layers `0..6`, `0` on the bottom layer (guard top). -/
def leafHashBlocks (rNext : Option (List (BitVec 256))) : Nat := if rNext.isSome then 1 else 0

theorem compBlocks_bgsLeafOneM (h : Hash) (pos layer owner leaf : Nat) (rNext : Option (List (BitVec 256)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw) (sd : Node) :
    compBlocks h (bgsLeafOneM pos layer owner leaf rNext targetLeaf cw sd) =
      bgsCap BGS_L + leafHashBlocks rNext := by
  unfold bgsLeafOneM
  rw [compBlocks_bind, compBlocks_bgsGuardWithSave]
  · cases rNext with
    | none => simp [leafHashBlocks]
    | some rs =>
      simp only [leafHashBlocks, Option.isSome_some, ↓reduceIte]
      rw [compBlocks_bind, compBlocks_hQuery, blocks_wireBgsLeaf, compBlocks_pure]
  · intro v hv
    cases targetLeaf <;> cases cw <;> simp at hv
    rcases hv with ⟨_, rfl⟩
    exact hcw ⟨5, by decide⟩

theorem compBlocks_bgsMergeEdgeM (h : Hash) (pos layer owner height base : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw)
    (left right : Node) (svL svR : List Node) :
    compBlocks h (bgsMergeEdgeM pos layer owner height base targetLeaf cw left right svL svR) =
      2 * bgsCap (BGS_L - 1 - height) + 1 := by
  unfold bgsMergeEdgeM
  rw [compBlocks_bind, compBlocks_bgsGuardWithSave, compBlocks_bind, compBlocks_bgsGuardWithSave,
    compBlocks_bind, compBlocks_hQuery, blocks_wireBgsNode]
  · have htail : ∀ (root : BitVec 256) (sv1 sv2 : List Node), compBlocks h (match targetLeaf with
        | none => pure (root, [])
        | some tl =>
            if tl / 2 ^ height = 2 * base then pure (root, sv1)
            else if tl / 2 ^ height = 2 * base + 1 then pure (root, sv2)
            else pure (root, [])) = 0 := by
      intro root _ _; cases targetLeaf with | none => rfl | some _ => dsimp only; split_ifs <;> rfl
    rw [htail]; omega
  · intro v hv
    cases targetLeaf <;> cases cw <;> simp at hv
    rcases hv with ⟨_, hj, rfl⟩
    exact hcw ⟨BGS_L - 1 - height, hj⟩
  · intro v hv
    cases targetLeaf <;> cases cw <;> simp at hv
    rcases hv with ⟨_, hj, rfl⟩
    exact hcw ⟨BGS_L - 1 - height, hj⟩

/-- Exact blocks of a BGS owner subtree of height `k + 1` (`lb` = `wireBgsLeaf` blocks per leaf). -/
def bgsSubtreeBlocks (lb : Nat) : Nat → Nat
  | 0 => 1 + 2 * (bgsCap BGS_L + lb) + 2 * bgsCap (BGS_L - 1) + 1
  | k + 1 => 2 * bgsSubtreeBlocks lb k + 2 * bgsCap (BGS_L - 1 - (k + 1)) + 1

theorem compBlocks_bgsOwnerSubtreeM (h : Hash) (skSeed : BitVec 128) (pos layer owner : Nat)
    (rNext : Option (List (BitVec 256))) (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (hcw : validBgsCw cw) :
    ∀ k base,
      compBlocks h (bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k base) =
        bgsSubtreeBlocks (leafHashBlocks rNext) k := by
  intro k
  induction k with
  | zero =>
    intro base
    unfold bgsOwnerSubtreeM
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireBgsPrf,
      compBlocks_bind, compBlocks_bgsLeafOneM _ _ _ _ _ _ _ _ hcw,
      compBlocks_bind, compBlocks_bgsLeafOneM _ _ _ _ _ _ _ _ hcw,
      compBlocks_bgsMergeEdgeM _ _ _ _ _ _ _ _ hcw]
    simp only [bgsSubtreeBlocks, Nat.sub_zero]; omega
  | succ k ih =>
    intro base
    unfold bgsOwnerSubtreeM
    rw [compBlocks_bind, ih (2 * base), compBlocks_bind, ih (2 * base + 1),
      compBlocks_bgsMergeEdgeM _ _ _ _ _ _ _ _ hcw]
    simp only [bgsSubtreeBlocks]; omega

/-- Owner-tree blocks: `681` on layers `0..7`, `649` on the bottom layer. -/
def ownerBlocks (rNext : Option (List (BitVec 256))) : Nat :=
  if rNext.isSome then BGS_OWNER_BLOCKS else BGS_OWNER7_BLOCKS

theorem compBlocks_bgsOwnerTreeM (h : Hash) (skSeed : BitVec 128) (pos layer owner : Nat)
    (rNext : Option (List (BitVec 256))) (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (hcw : validBgsCw cw) :
    compBlocks h (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw) = ownerBlocks rNext := by
  rw [bgsOwnerTreeM, compBlocks_bgsOwnerSubtreeM h skSeed pos layer owner rNext targetLeaf cw hcw 4 0]
  cases rNext <;>
    simp only [ownerBlocks, leafHashBlocks, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
      ↓reduceIte] <;> decide

theorem compBlocks_bgsBuildLayerOwnersM (h : Hash) (skSeed : BitVec 128) (pos layer : Nat)
    (rNext : Option (List (BitVec 256))) (openOwner targetLeaf : Nat) (cw : BgsDigits) (nOwners : Nat)
    (hcw : validBgsCw (some cw)) :
    ∀ rem roots saved,
      compBlocks h (bgsBuildLayerOwnersM skSeed pos layer rNext openOwner targetLeaf cw nOwners rem roots saved) =
        rem * ownerBlocks rNext := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsBuildLayerOwnersM]
  | succ rem ih =>
    intro roots saved
    unfold bgsBuildLayerOwnersM
    rw [compBlocks_bind, compBlocks_bgsOwnerTreeM h skSeed pos layer _ rNext _ _
      (by split_ifs; exact hcw; trivial), ih]
    ring

/-- Layers `0 .. rem - 1` built on top of a non-bottom child (`rNext = some _`). -/
theorem compBlocks_bgsSignLayersM_some (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem rs sigNodes,
      compBlocks h (bgsSignLayersM skSeed gd rem (some rs) sigNodes) =
        ∑ s ∈ Finset.range rem, bgsLayerOwners s * BGS_OWNER_BLOCKS := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsSignLayersM]
  | succ rem ih =>
    intro rs sigNodes
    unfold bgsSignLayersM
    dsimp only
    rw [compBlocks_bind, compBlocks_bgsBuildLayerOwnersM h skSeed gd.pos.toNat rem _ _ _ _ _
      (validBgsCw_layerCw gd rem), ih, Finset.sum_range_succ]
    simp only [ownerBlocks, Option.isSome_some, ↓reduceIte]
    ring

theorem compBlocks_bgsSignLayersM (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) (rem : Nat)
    (sigNodes : List Node) :
    compBlocks h (bgsSignLayersM skSeed gd (rem + 1) none sigNodes) =
      bgsLayerOwners rem * BGS_OWNER7_BLOCKS + ∑ s ∈ Finset.range rem, bgsLayerOwners s * BGS_OWNER_BLOCKS := by
  unfold bgsSignLayersM
  dsimp only
  rw [compBlocks_bind, compBlocks_bgsBuildLayerOwnersM h skSeed gd.pos.toNat rem _ _ _ _ _
    (validBgsCw_layerCw gd rem), compBlocks_bgsSignLayersM_some]
  simp [ownerBlocks]

theorem compBlocks_bgsMerklePairM (h : Hash) (pos height : Nat) :
    ∀ idx cur acc,
      compBlocks h (bgsMerklePairM pos height idx cur acc) = cur.length / 2 := by
  intro idx cur
  induction cur using List.twoStepInduction generalizing idx with
  | nil => intro _; simp [bgsMerklePairM]
  | singleton a => intro _; simp [bgsMerklePairM]
  | cons_cons a b rest ih =>
    intro acc
    unfold bgsMerklePairM
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireBgsMerkle, ih]
    simp only [List.length_cons]; omega

theorem length_bgsMerklePairM (h : Hash) (pos height : Nat) :
    ∀ idx cur acc,
      (evalWithAnswerFn h (bgsMerklePairM pos height idx cur acc)).length = acc.length + cur.length / 2 := by
  intro idx cur
  induction cur using List.twoStepInduction generalizing idx with
  | nil => intro _; simp [bgsMerklePairM]
  | singleton a => intro _; simp [bgsMerklePairM]
  | cons_cons a b rest ih =>
    intro acc
    unfold bgsMerklePairM
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, ih]
    simp only [List.length_cons]; omega

theorem compBlocks_bgsMerkleReduceM (h : Hash) (pos : Nat) :
    ∀ rem height idx cur auth, cur.length = 2 ^ (rem + 1) →
      compBlocks h (bgsMerkleReduceM pos rem height idx cur auth) = 2 ^ (rem + 1) - 2 := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _; simp [bgsMerkleReduceM]
  | succ rem ih =>
    intro height idx cur auth hlen
    unfold bgsMerkleReduceM
    rw [compBlocks_bind, compBlocks_bgsMerklePairM, hlen]
    have hlen' : (evalWithAnswerFn h (bgsMerklePairM pos height 0 cur [])).length = 2 ^ (rem + 1) := by
      rw [length_bgsMerklePairM, List.length_nil, Nat.zero_add, hlen, pow_succ]; omega
    rw [ih _ _ _ _ hlen', pow_succ, pow_succ]
    have hpos : 1 ≤ 2 ^ rem := Nat.one_le_two_pow
    omega

theorem length_bgsBuildLayerOwnersM (h : Hash) (skSeed : BitVec 128) (pos layer : Nat)
    (rNext : Option (List (BitVec 256))) (openOwner targetLeaf : Nat) (cw : BgsDigits) (nOwners : Nat) :
    ∀ rem roots saved,
      (evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed pos layer rNext openOwner targetLeaf cw nOwners rem roots saved)).1.length =
        roots.length + rem := by
  intro rem
  induction rem with
  | zero => intro roots _; simp [bgsBuildLayerOwnersM]
  | succ rem ih =>
    intro roots saved
    unfold bgsBuildLayerOwnersM
    rw [evalWithAnswerFn_bind, ih]
    simp only [List.length_cons]; omega

theorem length_bgsSignLayersM_fst (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem rNext sigNodes, rem > 0 →
      (evalWithAnswerFn h (bgsSignLayersM skSeed gd rem rNext sigNodes)).1.length = BGS_O := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ rem ih =>
    intro rNext sigNodes _
    unfold bgsSignLayersM
    dsimp only
    rw [evalWithAnswerFn_bind]
    cases rem with
    | zero =>
      simp only [bgsSignLayersM, evalWithAnswerFn_pure, Option.getD_some]
      simpa [bgsLayerOwners] using
        length_bgsBuildLayerOwnersM h skSeed gd.pos.toNat 0 rNext _ _ _ (bgsLayerOwners 0) (bgsLayerOwners 0) [] []
    | succ rem' =>
      exact ih _ _ (by omega)

theorem compBlocks_bgsSignFtsM (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    compBlocks h (bgsSignFtsM skSeed gd) = BGS_SIGN_BLOCKS := by
  unfold bgsSignFtsM
  rw [compBlocks_bind, show BGS_R = 8 + 1 from rfl, compBlocks_bgsSignLayersM]
  have hlen : (evalWithAnswerFn h (bgsSignLayersM skSeed gd (8 + 1) none [])).1.length = 2 ^ (BGS_U - 1 + 1) := by
    have := length_bgsSignLayersM_fst h skSeed gd (8 + 1) none [] (by decide)
    simpa [BGS_O, BGS_U] using this
  rw [compBlocks_bind, compBlocks_bgsMerkleReduceM h gd.pos.toNat (BGS_U - 1) 0 gd.uIdx.val _ [] hlen,
    compBlocks_pure]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bgsLayerOwners, BGS_O, BGS_O_MID,
    BGS_OWNER_BLOCKS, BGS_OWNER7_BLOCKS, BGS_U, BGS_SIGN_BLOCKS]
  norm_num

/-! ### Verify Block Counts (`bgsVerifyFtsM`, `verifyLeafM`, `verifyIdeal`) -/

theorem compBlocks_bgsVerifyOwnerClimbM (h : Hash) (pos layer owner : Nat)
    (cw : BgsDigits) (sigLayer : List Node) :
    ∀ rem h0 idx st, h0 + rem ≤ BGS_L →
      compBlocks h (bgsVerifyOwnerClimbM pos layer owner cw sigLayer rem h0 idx st) =
        ∑ k ∈ Finset.range rem,
          (bgsCap (BGS_L - 1 - (h0 + k)) + (cw ⟨BGS_L - 1 - (h0 + k), by unfold BGS_L at *; omega⟩).val + 1) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; simp [bgsVerifyOwnerClimbM]
  | succ rem ih =>
    intro h0 idx st hle
    unfold bgsVerifyOwnerClimbM
    dsimp only
    have hj : BGS_L - 1 - h0 < 6 := by unfold BGS_L at *; omega
    simp only [hj, ↓reduceDIte]
    rw [compBlocks_bind, compBlocks_bgsGuardChainM, compBlocks_bind, compBlocks_bgsGuardChainM,
      compBlocks_bind, compBlocks_hQuery, blocks_wireBgsNode, ih (h0 + 1) _ _ (by omega)]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have hshift : (∑ k ∈ Finset.range rem,
        (bgsCap (BGS_L - 1 - (h0 + 1 + k)) + (cw ⟨BGS_L - 1 - (h0 + 1 + k), by unfold BGS_L; omega⟩).val + 1)) =
        ∑ k ∈ Finset.range rem,
        (bgsCap (BGS_L - 1 - (h0 + (k + 1))) + (cw ⟨BGS_L - 1 - (h0 + (k + 1)), by unfold BGS_L; omega⟩).val + 1) := by
      apply Finset.sum_congr rfl; intro k _
      have heq : h0 + 1 + k = h0 + (k + 1) := by omega
      simp only [heq]
    rw [hshift]; omega

/-- `wireBgsLeaf` blocks on the verifier side. -/
def childLeafBlocks (childRoot : Option (BitVec 256)) : Nat := if childRoot.isSome then 1 else 0

theorem compBlocks_bgsVerifyLayerM (h : Hash) (pos layer owner leaf : Nat)
    (k : Fin BGS_NP) (childRoot : Option (BitVec 256)) (sigLayer : List Node) :
    compBlocks h (bgsVerifyLayerM pos layer owner leaf (d180Unrank k) childRoot sigLayer) =
      48 + childLeafBlocks childRoot := by
  unfold bgsVerifyLayerM
  have hleaf : ∀ g : Node, compBlocks h (bgsVerifyLeafNodeM pos layer owner leaf g childRoot) =
      childLeafBlocks childRoot := by
    intro g
    cases childRoot with
    | none => rfl
    | some cr =>
      simp only [childLeafBlocks, Option.isSome_some, ↓reduceIte, bgsVerifyLeafNodeM]
      rw [compBlocks_bind, compBlocks_hQuery, blocks_wireBgsLeaf, compBlocks_pure]
  rw [compBlocks_bind, compBlocks_bgsGuardChainM, compBlocks_bind, hleaf, compBlocks_bind,
    compBlocks_bgsVerifyOwnerClimbM _ _ _ _ _ _ BGS_L 0 _ _ (by omega), compBlocks_pure]
  have hsum : (d180Unrank k ⟨0, by decide⟩).val + (d180Unrank k ⟨1, by decide⟩).val +
      (d180Unrank k ⟨2, by decide⟩).val + (d180Unrank k ⟨3, by decide⟩).val +
      (d180Unrank k ⟨4, by decide⟩).val + (d180Unrank k ⟨5, by decide⟩).val = 14 := by
    have h0 : (∑ j : Fin 6, (d180Unrank k j).val) = BGS_E := bgsUnrank_sum _
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_one] at h0
    have h0' : (d180Unrank k ⟨0, by decide⟩).val + ((d180Unrank k ⟨1, by decide⟩).val +
        ((d180Unrank k ⟨2, by decide⟩).val + ((d180Unrank k ⟨3, by decide⟩).val +
        ((d180Unrank k ⟨4, by decide⟩).val + (d180Unrank k ⟨5, by decide⟩).val)))) = 14 := h0
    omega
  simp only [BGS_L, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.reduceAdd, Nat.reduceSub, bgsCap]
  omega

theorem compBlocks_bgsVerifyLayersM_some (h : Hash) (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    ∀ rem cr, rem ≤ BGS_R →
      compBlocks h (bgsVerifyLayersM gd nodes rem (some cr)) = 49 * rem := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsVerifyLayersM]
  | succ rem ih =>
    intro cr hrem
    unfold bgsVerifyLayersM
    dsimp only
    have hcw : layerCw gd rem = d180Unrank (gd.ranks ⟨rem, by omega⟩) := by
      simp [layerCw, show rem < BGS_R by omega]
    rw [hcw, compBlocks_bind, compBlocks_bgsVerifyLayerM, ih _ (by omega)]
    simp only [childLeafBlocks, Option.isSome_some, ↓reduceIte]
    omega

theorem compBlocks_bgsVerifyLayersM (h : Hash) (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    compBlocks h (bgsVerifyLayersM gd nodes BGS_R none) = 440 := by
  rw [show BGS_R = 8 + 1 from rfl]
  unfold bgsVerifyLayersM
  dsimp only
  have hcw : layerCw gd 8 = d180Unrank (gd.ranks ⟨8, by decide⟩) := by simp [layerCw, BGS_R]
  rw [hcw, compBlocks_bind, compBlocks_bgsVerifyLayerM, compBlocks_bgsVerifyLayersM_some _ _ _ 8 _ (by decide)]
  simp [childLeafBlocks]

theorem compBlocks_bgsVerifyMerkleM (h : Hash) (pos : Nat) :
    ∀ auth height idx cur, compBlocks h (bgsVerifyMerkleM pos height idx auth cur) = auth.length := by
  intro auth
  induction auth with
  | nil => intro _ _ _; simp [bgsVerifyMerkleM]
  | cons sib rest ih =>
    intro height idx cur
    unfold bgsVerifyMerkleM
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireBgsMerkle, ih]
    simp; omega

theorem compBlocks_bgsVerifyFtsM (h : Hash) (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    compBlocks h (bgsVerifyFtsM gd nodes) = BGS_VERIFY_BLOCKS := by
  unfold bgsVerifyFtsM
  rw [compBlocks_bind, compBlocks_bgsVerifyLayersM, compBlocks_bind, compBlocks_bgsVerifyMerkleM, compBlocks_pure]
  simp [sliceNodes, BGS_U, BGS_VERIFY_BLOCKS]

theorem compBlocks_chainM (h : Hash) (layer tree leaf chain : Nat) :
    ∀ steps start nd, compBlocks h (chainM layer tree leaf chain start steps nd) = steps := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [chainM]
  | succ steps ih =>
    intro start nd
    unfold chainM
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireF, evalWithAnswerFn_hQuery, ih]
    omega

theorem compBlocks_authClimbM (h : Hash) (layer tree : Nat) :
    ∀ auth height idx cur, compBlocks h (authClimbM layer tree height idx auth cur) = auth.length := by
  intro auth
  induction auth with
  | nil => intro _ _ _; simp [authClimbM]
  | cons sib rest ih =>
    intro height idx cur
    unfold authClimbM
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireH, ih]
    simp; omega

theorem compBlocks_verifyLeafM (h : Hash) (layer tree leaf : Nat) (vf : Nat → Nat) (chains : List Node) :
    compBlocks h (verifyLeafM layer tree leaf vf chains) =
      (∑ i ∈ Finset.range chains.length, vf i) + htWotsLeafBlocks layer := by
  unfold verifyLeafM
  rw [compBlocks_bind]
  have hgo : ∀ (cs : List Node) (ci : Nat) (acc : List Node),
      compBlocks h (verifyLeafM.goChains layer tree leaf vf (htW layer - 1) ci cs acc) =
        ∑ i ∈ Finset.range cs.length, vf (ci + i) := by
    intro cs
    induction cs with
    | nil => intro _ _; simp [verifyLeafM.goChains]
    | cons c rest ih =>
      intro ci acc
      unfold verifyLeafM.goChains
      rw [compBlocks_bind, compBlocks_chainM, ih (ci + 1), List.length_cons, Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hshift : (∑ i ∈ Finset.range rest.length, vf (ci + 1 + i)) =
          ∑ i ∈ Finset.range rest.length, vf (ci + (i + 1)) := by
        apply Finset.sum_congr rfl; intro i _; congr 1; omega
      rw [hshift]; omega
  rw [hgo chains 0 []]
  simp only [Nat.zero_add]
  rw [compBlocks_hQuery, blocks_wireWotsLeaf]

private theorem sum_range_dite_fin {n : Nat} (f : Fin n → Nat) :
    (∑ i ∈ Finset.range n, if h : i < n then f ⟨i, h⟩ else 0) = ∑ i : Fin n, f i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < n then f ⟨i, h⟩ else 0) n]
  simp

theorem htVf_sum_range24 (v : WotsDigits) : ∑ i ∈ Finset.range 24, htVf v i = wotsSum v := by
  unfold htVf wotsSum
  exact sum_range_dite_fin (fun i : Fin 24 => (v i).val)

private theorem sum_range_eq_of_zero_above (f : Nat → Nat) {m n : Nat} (hmn : m ≤ n)
    (hz : ∀ i, m ≤ i → i < n → f i = 0) :
    ∑ i ∈ Finset.range m, f i = ∑ i ∈ Finset.range n, f i := by
  have hsplit : n = m + (n - m) := by omega
  rw [hsplit, Finset.sum_range_add]
  have h0 : ∑ i ∈ Finset.range (n - m), f (m + i) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    exact hz (m + i) (by omega) (by have := Finset.mem_range.mp hi; omega)
  rw [h0, Nat.add_zero]

theorem htVf_sum {l : Nat} {v : WotsDigits} (hv : wotsValid l v) :
    ∑ i ∈ Finset.range (htL l), htVf v i = htV l := by
  obtain ⟨_, hz, hs⟩ := hv
  rw [← hs, ← htVf_sum_range24]
  have hle : htL l ≤ 24 := by unfold htL; split <;> decide
  refine sum_range_eq_of_zero_above (htVf v) hle fun i hi1 hi2 => ?_
  simp only [htVf, hi2, ↓reduceDIte]
  exact hz ⟨i, hi2⟩ hi1

theorem htVf_le {l : Nat} {v : WotsDigits} (hv : wotsValid l v) (ci : Nat) (hci : ci < htL l) :
    htVf v ci ≤ htW l - 1 := by
  have h24 : ci < 24 := by unfold htL at hci; split at hci <;> omega
  have := hv.1 ⟨ci, h24⟩
  simp only [htVf, h24, ↓reduceDIte]
  omega

/-- Cumulative verify blocks of the top `rem` HT layers (carry1: one `H_wots` probe per layer,
    `1 + htV l + htWotsLeafBlocks l + htHeight l - [l < 3]` per layer, top first: `418, 418, 536, 536`). -/
def htVerBound : Nat → Nat
  | 0 => 0
  | 1 => 418
  | 2 => 836
  | 3 => 1372
  | _ => 1908

theorem length_htOthersOf (p : ParsedSig) (l : Nat) : (htOthersOf p l).length = htL l - 1 := by
  simp [htOthersOf]

theorem length_htAuthOf (p : ParsedSig) (l : Nat) : (htAuthOf p l).length = htHeight l := by
  simp [htAuthOf]

theorem length_reconstructWotsChains (l : Nat) (v : WotsDigits) (s1 : Node) {o : List Node}
    (ho : o.length = htL l - 1) : (reconstructWotsChains l v s1 o).length = htL l := by
  have h1 := step1Idx_lt l v
  have h2 := htL_pos l
  unfold reconstructWotsChains insertAt
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

theorem evalWithAnswerFn_probeHWots (h : Hash) (l tree leaf c : Nat) (cur : Node × Node) :
    evalWithAnswerFn h (probeHWots l tree leaf c cur) =
      if c < htMaxCtr l then decodePairC l (h (wireHWots l tree leaf c cur.1 cur.2)) else none := by
  unfold probeHWots
  split_ifs
  · rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]; rfl
  · rfl

/-- A successful probe: the counter is in range and its answer decodes to the returned (word, digit). -/
theorem evalWithAnswerFn_probeHWots_some {h : Hash} {l tree leaf c : Nat} {cur : Node × Node}
    {v : WotsDigits} {d : Nat} (hw : evalWithAnswerFn h (probeHWots l tree leaf c cur) = some (v, d)) :
    c < htMaxCtr l ∧ decodePairC l (h (wireHWots l tree leaf c cur.1 cur.2)) = some (v, d) := by
  rw [evalWithAnswerFn_probeHWots] at hw
  split_ifs at hw with hc
  · exact ⟨hc, hw⟩

/-- The honest probe: a counter in range whose answer decodes to (word, digit). -/
theorem evalWithAnswerFn_probeHWots_of {h : Hash} {l tree leaf c : Nat} {cur : Node × Node}
    {v : WotsDigits} {d : Nat} (hc : c < htMaxCtr l)
    (hdec : decodePairC l (h (wireHWots l tree leaf c cur.1 cur.2)) = some (v, d)) :
    evalWithAnswerFn h (probeHWots l tree leaf c cur) = some (v, d) := by
  rw [evalWithAnswerFn_probeHWots, if_pos hc, hdec]

theorem compBlocks_probeHWots_le (h : Hash) (l tree leaf c : Nat) (cur : Node × Node) :
    compBlocks h (probeHWots l tree leaf c cur) ≤ 1 := by
  unfold probeHWots
  split_ifs
  · rw [compBlocks_bind, compBlocks_hQuery, blocks_wireHWots]; simp
  · simp

/-- The top layer's tail: the range-checked recomposition, then the spliced climb. -/
theorem compBlocks_topTail_le (h : Hash) (o : Option Node) (l tree leaf : Nat) (auth : List Node)
    (leafAns : BitVec 256) :
    compBlocks h (match o with
      | none => (pure none : OracleComp HashSpec (Option (BitVec 256)))
      | some node => do
          let top ← authClimbM l tree 0 leaf (topSpliceAuth auth node) leafAns
          pure (some top)) ≤ (auth.take GC_LEVEL).length + 1 := by
  cases o with
  | none => simp
  | some node =>
    show compBlocks h (authClimbM l tree 0 leaf (topSpliceAuth auth node) leafAns >>= fun top => pure (some top)) ≤ _
    rw [compBlocks_bind, compBlocks_authClimbM, compBlocks_pure]
    simp [topSpliceAuth]

theorem compBlocks_verifyHtLoop_le (h : Hash) (p : ParsedSig) (cin : TopCarry) :
    ∀ rem remPos cur ds, rem ≤ D_LAYERS →
      compBlocks h (verifyHtLoop p cin rem remPos cur ds) ≤ htVerBound rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; simp [verifyHtLoop, htVerBound]
  | succ rem ih =>
    intro remPos cur ds hrem
    have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by unfold D_LAYERS at hrem; omega
    simp only [verifyHtLoop]
    rw [compBlocks_bind]
    have hres := compBlocks_probeHWots_le h (D_LAYERS - (rem + 1))
      (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)))
      (p.ctrsHt ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS; omega⟩) cur
    split
    · simp only [compBlocks_pure]
      have : 1 ≤ htVerBound (rem + 1) := by rcases hcases with rfl | rfl | rfl | rfl <;> decide
      omega
    · rename_i vHt d hw
      obtain ⟨_, hw'⟩ := evalWithAnswerFn_probeHWots_some hw
      rw [compBlocks_bind, compBlocks_verifyLeafM,
        length_reconstructWotsChains _ _ _ (length_htOthersOf p _),
        htVf_sum (decodePairC_valid hw')]
      split
      · rename_i hm
        rw [compBlocks_bind, compBlocks_authClimbM, List.length_take, length_htAuthOf]
        have key : ∀ x, x ≤ htVerBound rem →
            1 + (htV (D_LAYERS - (rem + 1)) + htWotsLeafBlocks (D_LAYERS - (rem + 1)) +
              (min (htHeight (D_LAYERS - (rem + 1)) - 1) (htHeight (D_LAYERS - (rem + 1))) + x)) ≤
              htVerBound (rem + 1) := by
          intro x hx
          rcases hcases with rfl | rfl | rfl | rfl <;>
            simp_all [htMerged, D_LAYERS, htV, htWotsLeafBlocks, htHeight, htVerBound] <;> omega
        exact le_trans (Nat.add_le_add_right hres _) (key _ (ih _ _ _ (by omega)))
      · rename_i hm
        have htail := compBlocks_topTail_le h
          (topRecomp ⟨cin.gate, cin.raw, ds ++ [d], cin.sq⟩) (D_LAYERS - (rem + 1))
          (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)))
          (htAuthOf p (D_LAYERS - (rem + 1)))
          (evalWithAnswerFn h (verifyLeafM (D_LAYERS - (rem + 1)) (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)))
            (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1))) (htVf vHt)
            (reconstructWotsChains (D_LAYERS - (rem + 1)) vHt (htStep1Of p (D_LAYERS - (rem + 1)))
              (htOthersOf p (D_LAYERS - (rem + 1))))))
        rw [List.length_take, length_htAuthOf] at htail
        have key2 : ∀ x, x ≤ min GC_LEVEL (htHeight (D_LAYERS - (rem + 1))) + 1 →
            1 + (htV (D_LAYERS - (rem + 1)) + htWotsLeafBlocks (D_LAYERS - (rem + 1)) + x) ≤
              htVerBound (rem + 1) := by
          intro x hx
          rcases hcases with rfl | rfl | rfl | rfl <;>
            simp_all [htMerged, D_LAYERS, htV, htWotsLeafBlocks, htHeight, htVerBound, GC_LEVEL] <;> omega
        exact le_trans (Nat.add_le_add_right hres _) (key2 _ htail)

theorem compBlocks_verifyIdeal_le (h : Hash) (input : Message × PublicKey × Bytes S_BYTES) :
    compBlocks h (verifyIdeal input) ≤ VERIFY_MAX_BLOCKS := by
  rcases input with ⟨msg, pk, sig⟩
  unfold verifyIdeal
  dsimp only
  cases hdec : decodeSigW sig with
  | none => dsimp only; simp
  | some ws =>
    dsimp only
    unfold verifyCore
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireHMsg, evalWithAnswerFn_hQuery]
    cases hd : decodeHMsgLo (h (wireHMsg ws.p.r msg)) with
    | none => simp [VERIFY_MAX_BLOCKS]
    | some gd =>
      dsimp only
      rw [compBlocks_bind, compBlocks_bgsVerifyFtsM, compBlocks_bind]
      have hht4 := compBlocks_verifyHtLoop_le h ws.p (carryOfW (h (wireHMsg ws.p.r msg)) ws) D_LAYERS
        gd.pos.toNat (evalWithAnswerFn h (bgsVerifyFtsM gd (bgsNodesOf ws.p))) [] le_rfl
      have hend : ∀ res : Option (BitVec 256), compBlocks h (match res with
          | none => pure none
          | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none) = 0 := by
        intro res; cases res with | none => rfl | some tr => dsimp only; split_ifs <;> rfl
      rw [hend]
      simp only [D_LAYERS, BGS_VERIFY_BLOCKS, VERIFY_MAX_BLOCKS, htVerBound] at hht4 ⊢
      omega

/-! ### Exact Block Counts for `leafM`, `treehashM`, `keygenIdeal` -/

def validSaveV (layer : Nat) (saveV : Option (Nat → Nat)) : Prop :=
  match saveV with
  | none => True
  | some vf => ∀ i < htL layer, vf i ≤ htW layer - 1

/-- Exact compressions of one HT leaf: layers 0, 1: `10 + 20·64 + 6 = 1296`; layers 2, 3: `11 + 22·42 + 6 = 941`. -/
def htLeafBlocks : Nat → Nat
  | 0 => 1296
  | 1 => 1296
  | 2 => 941
  | _ => 941

theorem htVf_validSaveV {l : Nat} {v : WotsDigits} (hv : wotsValid l v) :
    validSaveV l (some (htVf v)) :=
  fun ci hci => htVf_le hv ci hci

theorem compBlocks_chainWithSave (h : Hash) (layer tree leaf ci maxStep : Nat)
    (saveV : Option (Nat → Nat)) (s : Node)
    (hle : ∀ vf, saveV = some vf → vf ci ≤ maxStep) :
    compBlocks h (chainWithSave layer tree leaf ci maxStep saveV s) = maxStep := by
  unfold chainWithSave
  cases saveV with
  | none => rw [compBlocks_bind, compBlocks_chainM, compBlocks_pure]; omega
  | some vf =>
    have hv := hle vf rfl
    rw [compBlocks_bind, compBlocks_chainM, compBlocks_bind, compBlocks_chainM, compBlocks_pure]
    omega

theorem compBlocks_leafM (h : Hash) (skSeed : BitVec 128) (layer tree leaf : Nat)
    (saveV : Option (Nat → Nat)) (hsv : validSaveV layer saveV) :
    compBlocks h (leafM skSeed layer tree leaf saveV) = htLeafBlocks layer := by
  unfold leafM
  dsimp only
  set L := htL layer
  set maxStep := htW layer - 1
  have hleOf : ∀ ci, ci < L → ∀ vf, saveV = some vf → vf ci ≤ maxStep := by
    intro ci hci vf hvf; subst hvf; exact hsv ci hci
  have hgo : ∀ rem pair ends saved,
      pair + rem = (L + 1) / 2 →
      compBlocks h (leafM.goPairs skSeed layer tree leaf saveV L maxStep pair rem ends saved) =
        rem + (L - 2 * pair) * maxStep := by
    intro rem
    induction rem with
    | zero =>
      intro pair ends saved hsum
      have hge : L ≤ 2 * pair := by omega
      simp [leafM.goPairs, Nat.sub_eq_zero_of_le hge]
    | succ rem ih =>
      intro pair ends saved hsum
      unfold leafM.goPairs
      have h0lt : 2 * pair < L := by omega
      rw [compBlocks_bind, compBlocks_hQuery, blocks_wirePrfHt,
        compBlocks_bind, compBlocks_chainWithSave _ _ _ _ _ _ _ _ (hleOf (2 * pair) h0lt)]
      dsimp only
      by_cases h1lt : 2 * pair + 1 < L
      · simp only [h1lt, ↓reduceIte]
        rw [compBlocks_bind, compBlocks_chainWithSave _ _ _ _ _ _ _ _ (hleOf (2 * pair + 1) h1lt)]
        rw [ih (pair + 1) _ _ (by omega)]
        have hsub : L - 2 * pair = (L - 2 * (pair + 1)) + 2 := by omega
        rw [hsub]; ring
      · simp only [h1lt, ↓reduceIte]
        rw [ih (pair + 1) _ _ (by omega)]
        have hsub1 : L - 2 * pair = 1 := by omega
        have hsub2 : L - 2 * (pair + 1) = 0 := by omega
        rw [hsub1, hsub2]; omega
  rw [compBlocks_bind, hgo ((L + 1) / 2) 0 [] [] (by omega),
    compBlocks_bind, compBlocks_hQuery, blocks_wireWotsLeaf, compBlocks_pure]
  simp only [L, maxStep, Nat.mul_zero, Nat.sub_zero]
  match layer with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | _ + 3 => simp only [htL, htW, htLeafBlocks, htWotsLeafBlocks]

/-- Present (non-zero) leaves of the height-`h` subtree `base` of layer `layer`. -/
def presentLeaves (layer h base : Nat) : Nat := min (2 ^ h) (htN layer - base * 2 ^ h)

/-- EXT-PAD secret pad leaves of the height-`h` subtree `base` of layer `layer`. -/
def padLeaves (layer h base : Nat) : Nat := 2 ^ h - presentLeaves layer h base

/-- Exact compressions of one EXT-PAD secret pad leaf: `1` PRF + `htWotsLeafBlocks layer`. -/
def htPadBlocks (layer : Nat) : Nat := 1 + htWotsLeafBlocks layer

theorem compBlocks_padLeafM (h : Hash) (skSeed : BitVec 128) (layer tree leaf : Nat) :
    compBlocks h (padLeafM skSeed layer tree leaf) = htPadBlocks layer := by
  unfold padLeafM htPadBlocks
  rw [compBlocks_bind, compBlocks_hQuery, blocks_wirePrfHt, compBlocks_hQuery, blocks_wireWotsLeaf]

/-- EXT-PAD keygen: `418 · 941` present leaves + `94 · 7` secret pad leaves + `511` internal nodes. -/
def KEYGEN_PAD_BLOCKS : Nat := 394507

theorem keygen_pad_blocks_le : KEYGEN_PAD_BLOCKS ≤ BUDGET_KEYGEN := by decide

theorem compBlocks_treehashM (h : Hash) (skSeed : BitVec 128) (layer tree : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (hsv : validSaveV layer saveV) :
    ∀ height base,
      compBlocks h (treehashM skSeed layer tree targetLeaf saveV height base) =
        presentLeaves layer height base * htLeafBlocks layer + padLeaves layer height base * htPadBlocks layer +
          (2 ^ height - 1) := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold treehashM
    split
    · rename_i hb
      rw [compBlocks_bind, compBlocks_pure, Nat.add_zero]
      have hsv' : validSaveV layer (match targetLeaf with | some tl => if tl = base then saveV else none | none => none) := by
        cases targetLeaf with
        | none => trivial
        | some tl =>
          by_cases heq : tl = base
          · simp only [heq, ↓reduceIte]; exact hsv
          · simp only [heq, ↓reduceIte]; trivial
      rw [compBlocks_leafM h skSeed layer tree base _ hsv']
      simp only [padLeaves, presentLeaves, pow_zero, Nat.mul_one, Nat.sub_self, Nat.add_zero]
      rw [show min 1 (htN layer - base) = 1 by omega, Nat.one_mul, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    · rename_i hb
      rw [compBlocks_bind, compBlocks_padLeafM, compBlocks_pure, Nat.add_zero]
      simp only [padLeaves, presentLeaves, pow_zero, Nat.mul_one, Nat.sub_self, Nat.add_zero]
      rw [show min 1 (htN layer - base) = 0 by omega, Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Nat.one_mul]
  | succ height ih =>
    intro base
    unfold treehashM
    rw [compBlocks_bind, ih (2 * base), compBlocks_bind, ih (2 * base + 1),
      compBlocks_bind, compBlocks_hQuery, blocks_wireH]
    have htail : ∀ (root left right : BitVec 256) (authL svL authR svR : List Node),
        compBlocks h (match targetLeaf with
          | none => pure (root, [], [])
          | some tl =>
              if tl / 2 ^ height = 2 * base then pure (root, authL ++ [merkleNodeOf right], svL)
              else if tl / 2 ^ height = 2 * base + 1 then pure (root, authR ++ [merkleNodeOf left], svR)
              else pure (root, [], [])) = 0 := by
      intro _ _ _ _ _ _ _; cases targetLeaf with | none => rfl | some _ => dsimp only; split_ifs <;> rfl
    rw [htail]
    have hP : presentLeaves layer (height + 1) base =
        presentLeaves layer height (2 * base) + presentLeaves layer height (2 * base + 1) := by
      unfold presentLeaves
      rw [pow_succ, show 2 * base * 2 ^ height = base * (2 ^ height * 2) by ring,
        show (2 * base + 1) * 2 ^ height = base * (2 ^ height * 2) + 2 ^ height by ring]
      generalize 2 ^ height = P
      generalize htN layer = N
      have : N - (base * (P * 2) + P) = N - base * (P * 2) - P := by omega
      rw [this]
      generalize N - base * (P * 2) = X
      omega
    have hPad : padLeaves layer (height + 1) base =
        padLeaves layer height (2 * base) + padLeaves layer height (2 * base + 1) := by
      have h1 : presentLeaves layer height (2 * base) ≤ 2 ^ height := by unfold presentLeaves; omega
      have h2 : presentLeaves layer height (2 * base + 1) ≤ 2 ^ height := by unfold presentLeaves; omega
      unfold padLeaves
      rw [hP, pow_succ]
      omega
    rw [hPad, hP, pow_succ]
    have hpos : 1 ≤ 2 ^ height := Nat.one_le_two_pow
    rw [Nat.add_mul, Nat.add_mul]
    omega

theorem compBlocks_keygenIdeal (h : Hash) (sk : SecretKey) :
    compBlocks h (keygenIdeal sk) = KEYGEN_PAD_BLOCKS := by
  unfold keygenIdeal
  rw [compBlocks_bind, compBlocks_treehashM h (skSeedOf sk) 3 0 none none trivial (htHeight 3) 0]
  generalize evalWithAnswerFn h (treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0) = res
  rcases res with ⟨root, a, s⟩
  simp only [compBlocks_pure, htHeight, htLeafBlocks, KEYGEN_PAD_BLOCKS, padLeaves, presentLeaves, htN,
    htPadBlocks, htWotsLeafBlocks]
  norm_num

/-! ### Functional Correctness (`signIdeal → verifyIdeal`) -/

theorem evalWithAnswerFn_searchLoop_some {β : Type} (h : Hash)
    (inputs : Nat → Query) (decode : BitVec 256 → Option β) :
    ∀ fuel ctr0 ctr v,
      evalWithAnswerFn h (searchLoop inputs decode fuel ctr0) = some (ctr, v) →
      ctr0 ≤ ctr ∧ ctr < ctr0 + fuel ∧ decode (h (inputs ctr)) = some v := by
  intro fuel
  induction fuel with
  | zero => intro ctr0 ctr v heq; simp [searchLoop] at heq
  | succ fuel ih =>
    intro ctr0 ctr v heq
    unfold searchLoop at heq
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    cases hd : decode (h (inputs ctr0)) with
    | some v0 =>
      rw [hd] at heq
      simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨le_rfl, by omega, hd⟩
    | none =>
      rw [hd] at heq
      obtain ⟨h1, h2, h3⟩ := ih (ctr0 + 1) ctr v heq
      exact ⟨by omega, by omega, h3⟩

/-- The search loop returns the first counter whose answer decodes. -/
theorem evalWithAnswerFn_searchLoop_first {β : Type} (h : Hash)
    (inputs : Nat → Query) (decode : BitVec 256 → Option β) :
    ∀ fuel ctr0 ctr v,
      evalWithAnswerFn h (searchLoop inputs decode fuel ctr0) = some (ctr, v) →
      ∀ c, ctr0 ≤ c → c < ctr → decode (h (inputs c)) = none := by
  intro fuel
  induction fuel with
  | zero => intro ctr0 ctr v heq; simp [searchLoop] at heq
  | succ fuel ih =>
    intro ctr0 ctr v heq c hlo hhi
    unfold searchLoop at heq
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    cases hd : decode (h (inputs ctr0)) with
    | some v0 =>
      rw [hd] at heq
      simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at heq
      omega
    | none =>
      rw [hd] at heq
      by_cases hc : c = ctr0
      · rw [hc]; exact hd
      · exact ih (ctr0 + 1) ctr v heq c (by omega) hhi

theorem sliceNodes_eq (nodes : Fin TOTAL_NODES → Node) (start len : Nat) (xs : List Node)
    (hlen : xs.length = len) (hbound : start + len ≤ TOTAL_NODES)
    (hget : ∀ i (hi : i < len), nodes ⟨start + i, by omega⟩ = xs.getD i 0) :
    sliceNodes nodes start len = xs := by
  apply List.ext_getElem
  · simp [sliceNodes, hlen]
  · intro i hi1 hi2
    have hilt : i < len := by simp [sliceNodes] at hi1; exact hi1
    simp only [sliceNodes, List.getElem_map, List.getElem_range]
    have hlt : start + i < TOTAL_NODES := by omega
    rw [dif_pos hlt, hget i hilt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    rfl

private theorem getD_append_left {α : Type} [Inhabited α] (l1 l2 : List α) (i : Nat) (d : α)
    (hi : i < l1.length) : (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type} [Inhabited α] (l1 l2 : List α) (i : Nat) (d : α)
    (hi : l1.length ≤ i) : (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

/-! #### BGS-CC Functional Correctness -/

theorem evalWithAnswerFn_bgsGuardWithSave (h : Hash) (pos layer owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) (hle : ∀ v, saveE = some v → v ≤ cap) :
    let res := evalWithAnswerFn h (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd)
    res.1 = evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx 0 cap nd) ∧
    (∀ v, saveE = some v → ∃ mid, res.2 = some mid ∧
      evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx (cap - v) v mid) = res.1) := by
  cases saveE with
  | none => simp [bgsGuardWithSave]
  | some v =>
    have hv := hle v rfl
    have hsplit : evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx (cap - v) v
        (evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx 0 (cap - v) nd))) =
        evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx 0 cap nd) := by
      have h1 := congrArg (evalWithAnswerFn h) (bgsGuardChainM_add pos layer owner depth nodeIdx (cap - v) v 0 nd)
      rw [evalWithAnswerFn_bind] at h1
      simpa [Nat.zero_add, Nat.sub_add_cancel hv] using h1
    refine ⟨by simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]; exact hsplit,
      fun v' hv' => by
        injection hv' with hveq; subst hveq
        refine ⟨evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx 0 (cap - v) nd), ?_, ?_⟩
        · simp [bgsGuardWithSave]
        · simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]⟩

private theorem two_mul_xor_one (n : Nat) : (2 * n) ^^^ 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    have h1 : (1 : Nat).testBit (i + 1) = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hgt : 1 < 2 ^ (i + 1) := by have := @Nat.one_le_two_pow i; rw [pow_succ]; omega
      simp [Nat.div_eq_of_lt hgt]
    rw [Nat.testBit_xor, h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
    congr 1; omega

private theorem two_mul_add_one_xor_one (n : Nat) : (2 * n + 1) ^^^ 1 = 2 * n := by
  rw [← two_mul_xor_one n, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem evalWithAnswerFn_bgsVerifyOwnerClimbM_add (h : Hash) (pos layer owner : Nat)
    (cw : BgsDigits) (sigLayer : List Node) :
    ∀ r1 r2 h0 idx st,
      evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner cw sigLayer (r1 + r2) h0 idx st) =
      evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner cw sigLayer r2 (h0 + r1) (idx / 2 ^ r1)
        (evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner cw sigLayer r1 h0 idx st))) := by
  intro r1
  induction r1 with
  | zero => intro r2 h0 idx st; simp [bgsVerifyOwnerClimbM]
  | succ r1 ih =>
    intro r2 h0 idx st
    rw [show r1 + 1 + r2 = (r1 + r2) + 1 by omega]
    simp only [bgsVerifyOwnerClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    rw [ih r2 (h0 + 1) (idx / 2), show h0 + 1 + r1 = h0 + (r1 + 1) by omega,
      Nat.div_div_eq_div_mul, show 2 * 2 ^ r1 = 2 ^ (r1 + 1) by rw [pow_succ]; ring]

/-- After at least one level the climb state is `(chainNodeOf ans, ans)`. -/
theorem evalWithAnswerFn_bgsVerifyOwnerClimbM_fst (h : Hash) (pos layer owner : Nat)
    (cw : BgsDigits) (sigLayer : List Node) (rem h0 idx : Nat) (st : Node × BitVec 256) :
    (evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner cw sigLayer (rem + 1) h0 idx st)).1 =
      chainNodeOf (evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner cw sigLayer (rem + 1) h0 idx st)).2 := by
  rw [evalWithAnswerFn_bgsVerifyOwnerClimbM_add h pos layer owner cw sigLayer rem 1]
  simp [bgsVerifyOwnerClimbM]

theorem evalWithAnswerFn_bgsLeafOneM_spec (h : Hash) (pos layer owner leaf : Nat)
    (rNext : Option (List (BitVec 256))) (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (hcw : validBgsCw cw) (sd : Node) :
    let res := evalWithAnswerFn h (bgsLeafOneM pos layer owner leaf rNext targetLeaf cw sd)
    res.1 = (evalWithAnswerFn h (bgsLeafOneM pos layer owner leaf rNext none none sd)).1 ∧
    (∀ tl d, targetLeaf = some tl → cw = some d → tl = leaf →
      ∃ mid, res.2 = some mid ∧
        evalWithAnswerFn h (bgsGuardChainM pos layer owner BGS_L leaf
          (bgsCap BGS_L - (d ⟨5, by decide⟩).val) (d ⟨5, by decide⟩).val mid) =
          evalWithAnswerFn h (bgsGuardChainM pos layer owner BGS_L leaf 0 (bgsCap BGS_L) sd)) := by
  have hsvLe : ∀ v, (match targetLeaf, cw with
      | some tl, some d => if tl = leaf then some (d ⟨5, by decide⟩).val else none
      | _, _ => none) = some v → v ≤ bgsCap BGS_L := by
    intro v hv
    cases targetLeaf <;> cases cw <;> simp at hv
    rcases hv with ⟨_, rfl⟩; exact hcw ⟨5, by decide⟩
  have hg := evalWithAnswerFn_bgsGuardWithSave h pos layer owner BGS_L leaf (bgsCap BGS_L) _ sd hsvLe
  have hgNone := (evalWithAnswerFn_bgsGuardWithSave h pos layer owner BGS_L leaf (bgsCap BGS_L)
    none sd (by intro _ h'; cases h')).1
  unfold bgsLeafOneM
  cases rNext with
  | none =>
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    refine ⟨by rw [hg.1, hgNone], fun tl d htl hcwEq hlf => ?_⟩
    subst htl hcwEq hlf
    obtain ⟨mid, hmid1, hmid2⟩ := hg.2 (d ⟨5, by decide⟩).val (by simp)
    exact ⟨mid, hmid1, hmid2.trans hg.1⟩
  | some rs =>
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    refine ⟨by rw [hg.1, hgNone], fun tl d htl hcwEq hlf => ?_⟩
    subst htl hcwEq hlf
    obtain ⟨mid, hmid1, hmid2⟩ := hg.2 (d ⟨5, by decide⟩).val (by simp)
    exact ⟨mid, hmid1, hmid2.trans hg.1⟩

/-- `bgsMergeEdgeM` root is independent of `(targetLeaf, cw)` and matches 1 step of `bgsVerifyOwnerClimbM`. -/
private theorem evalWithAnswerFn_bgsMergeEdgeM_spec (h : Hash) (pos layer owner height base : Nat)
    (hh : height < BGS_L) (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw)
    (left right : Node) (svL svR : List Node) :
    let res := evalWithAnswerFn h (bgsMergeEdgeM pos layer owner height base targetLeaf cw left right svL svR)
    res.1 = (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner height base none none left right [] [])).1 ∧
    (∀ tl d, targetLeaf = some tl → cw = some d → tl / 2 ^ (height + 1) = base →
      res.2.length = (if tl / 2 ^ height = 2 * base then svL.length else svR.length) + 1 ∧
      (∀ i < (if tl / 2 ^ height = 2 * base then svL.length else svR.length),
        res.2.getD (i + 1) 0 = (if tl / 2 ^ height = 2 * base then svL else svR).getD i 0) ∧
      ∀ (sigLayer : List Node) (x : BitVec 256), sigLayer.getD (BGS_L - 1 - height) 0 = res.2.getD 0 0 →
        (evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner d sigLayer 1 height (tl / 2 ^ height)
          ((if tl / 2 ^ height = 2 * base then left else right), x))).2 = res.1) := by
  have hj6 : BGS_L - 1 - height < 6 := by unfold BGS_L at hh ⊢; omega
  have hsaveL_le : ∀ v, (match targetLeaf, cw with
      | some tl, some d =>
          if hj : BGS_L - 1 - height < 6 then
            if tl / 2 ^ height = 2 * base + 1 then some (d ⟨BGS_L - 1 - height, hj⟩).val else none
          else none
      | _, _ => none) = some v → v ≤ bgsCap (BGS_L - 1 - height) := by
    intro v hv
    cases targetLeaf <;> cases cw <;> simp at hv
    rcases hv with ⟨_, hj, rfl⟩; exact hcw ⟨BGS_L - 1 - height, hj⟩
  have hsaveR_le : ∀ v, (match targetLeaf, cw with
      | some tl, some d =>
          if hj : BGS_L - 1 - height < 6 then
            if tl / 2 ^ height = 2 * base then some (d ⟨BGS_L - 1 - height, hj⟩).val else none
          else none
      | _, _ => none) = some v → v ≤ bgsCap (BGS_L - 1 - height) := by
    intro v hv
    cases targetLeaf <;> cases cw <;> simp at hv
    rcases hv with ⟨_, hj, rfl⟩; exact hcw ⟨BGS_L - 1 - height, hj⟩
  have hgL := evalWithAnswerFn_bgsGuardWithSave h pos layer owner (BGS_L - 1 - height) (2 * base)
    (bgsCap (BGS_L - 1 - height)) _ left hsaveL_le
  have hgR := evalWithAnswerFn_bgsGuardWithSave h pos layer owner (BGS_L - 1 - height) (2 * base + 1)
    (bgsCap (BGS_L - 1 - height)) _ right hsaveR_le
  have hgL0 := (evalWithAnswerFn_bgsGuardWithSave h pos layer owner (BGS_L - 1 - height) (2 * base)
    (bgsCap (BGS_L - 1 - height)) none left (by intro _ h'; cases h')).1
  have hgR0 := (evalWithAnswerFn_bgsGuardWithSave h pos layer owner (BGS_L - 1 - height) (2 * base + 1)
    (bgsCap (BGS_L - 1 - height)) none right (by intro _ h'; cases h')).1
  have hrootEq : (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner height base targetLeaf cw left right svL svR)).1 =
      h (wireBgsNode pos 0 layer owner (BGS_L - 1 - height) base
        (evalWithAnswerFn h (bgsGuardChainM pos layer owner (BGS_L - 1 - height) (2 * base) 0 (bgsCap (BGS_L - 1 - height)) left))
        (evalWithAnswerFn h (bgsGuardChainM pos layer owner (BGS_L - 1 - height) (2 * base + 1) 0 (bgsCap (BGS_L - 1 - height)) right))) := by
    unfold bgsMergeEdgeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hf : ∀ (root : BitVec 256) (s1 s2 : List Node), (evalWithAnswerFn h (match targetLeaf with
        | none => pure (root, [])
        | some tl =>
            if tl / 2 ^ height = 2 * base then pure (root, s1)
            else if tl / 2 ^ height = 2 * base + 1 then pure (root, s2)
            else pure (root, []))).1 = root := by
      intro root _ _; cases targetLeaf with | none => rfl | some _ => dsimp only; split_ifs <;> rfl
    rw [hf, hgL.1, hgR.1]
  have hrootNone : (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner height base none none left right [] [])).1 =
      h (wireBgsNode pos 0 layer owner (BGS_L - 1 - height) base
        (evalWithAnswerFn h (bgsGuardChainM pos layer owner (BGS_L - 1 - height) (2 * base) 0 (bgsCap (BGS_L - 1 - height)) left))
        (evalWithAnswerFn h (bgsGuardChainM pos layer owner (BGS_L - 1 - height) (2 * base + 1) 0 (bgsCap (BGS_L - 1 - height)) right))) := by
    unfold bgsMergeEdgeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    rw [hgL0, hgR0]
  refine ⟨hrootEq.trans hrootNone.symm, fun tl d htl hcwEq hdiv => ?_⟩
  subst htl hcwEq
  have hcases : tl / 2 ^ height = 2 * base ∨ tl / 2 ^ height = 2 * base + 1 := by
    have : tl / 2 ^ (height + 1) = (tl / 2 ^ height) / 2 := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
    omega
  rcases hcases with heven | hodd
  · obtain ⟨midR, hmidR1, hmidR2⟩ := hgR.2 (d ⟨BGS_L - 1 - height, hj6⟩).val (by simp [hj6, heven])
    have hsvEq : (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner height base (some tl) (some d) left right svL svR)).2 =
        midR :: svL := by
      unfold bgsMergeEdgeM
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      rw [if_pos heven]
      simp only [evalWithAnswerFn_pure]
      rw [hmidR1]
    refine ⟨by simp [heven, hsvEq], fun i hi => by simp [heven, hsvEq], fun sigLayer x hsig => ?_⟩
    rw [hrootEq]
    unfold bgsVerifyOwnerClimbM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, bgsVerifyOwnerClimbM, evalWithAnswerFn_pure]
    rw [hsig, hsvEq, List.getD_cons_zero, heven, two_mul_xor_one,
      show (2 * base) / 2 = base by omega, show (2 * base) % 2 = 0 by omega,
      dif_pos hj6, if_pos rfl, if_pos rfl, if_pos rfl]
    rw [hmidR2, hgR.1]
  · have hne : tl / 2 ^ height ≠ 2 * base := by omega
    obtain ⟨midL, hmidL1, hmidL2⟩ := hgL.2 (d ⟨BGS_L - 1 - height, hj6⟩).val (by simp [hj6, hodd])
    have hsvEq : (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner height base (some tl) (some d) left right svL svR)).2 =
        midL :: svR := by
      unfold bgsMergeEdgeM
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      rw [if_neg hne, if_pos hodd]
      simp only [evalWithAnswerFn_pure]
      rw [hmidL1]
    refine ⟨by simp [hne, hsvEq], fun i hi => by simp [hne, hsvEq], fun sigLayer x hsig => ?_⟩
    rw [hrootEq]
    unfold bgsVerifyOwnerClimbM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, bgsVerifyOwnerClimbM, evalWithAnswerFn_pure]
    rw [hsig, hsvEq, List.getD_cons_zero, hodd, two_mul_add_one_xor_one,
      show (2 * base + 1) / 2 = base by omega, dif_pos hj6,
      if_neg (show (2 * base + 1) % 2 ≠ 0 by omega),
      if_neg (show (2 * base + 1) % 2 ≠ 0 by omega),
      if_neg (show 2 * base + 1 ≠ 2 * base by omega)]
    rw [hmidL2, hgL.1]

/-- Leaf seed of leaf `tl` (2-in-1 `wireBgsPrf`). -/
def bgsLeafSeed (h : Hash) (skSeed : BitVec 128) (pos layer owner tl : Nat) : Node :=
  let prf := h (wireBgsPrf pos 0 layer owner (tl / 2) skSeed)
  if tl % 2 = 0 then seedNode (prf.extractLsb' 0 128) else seedNode (prf.extractLsb' 128 128)

theorem evalWithAnswerFn_bgsOwnerSubtreeM_spec (h : Hash) (skSeed : BitVec 128)
    (pos layer owner : Nat) (rNext : Option (List (BitVec 256)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw) :
    ∀ k base, k < BGS_L →
      let res := evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k base)
      res.1 = (evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext none none k base)).1 ∧
      (∀ tl d, targetLeaf = some tl → cw = some d → tl / 2 ^ (k + 1) = base →
        res.2.length = k + 2 ∧
        ∀ sigLayer : List Node,
          (∀ i < k + 2, sigLayer.getD (BGS_L - 1 - k + i) 0 = res.2.getD i 0) →
          let leafNd := (evalWithAnswerFn h (bgsLeafOneM pos layer owner tl rNext none none
            (bgsLeafSeed h skSeed pos layer owner tl))).1
          (evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner d sigLayer (k + 1) 0 tl (leafNd, 0))).2 = res.1) := by
  intro k
  induction k with
  | zero =>
    intro base _
    unfold bgsOwnerSubtreeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    set prf := h (wireBgsPrf pos 0 layer owner base skSeed)
    set s0 := seedNode (prf.extractLsb' 0 128)
    set s1 := seedNode (prf.extractLsb' 128 128)
    have hlSpec := evalWithAnswerFn_bgsLeafOneM_spec h pos layer owner (2 * base) rNext targetLeaf cw hcw s0
    have hrSpec := evalWithAnswerFn_bgsLeafOneM_spec h pos layer owner (2 * base + 1) rNext targetLeaf cw hcw s1
    set lRes := evalWithAnswerFn h (bgsLeafOneM pos layer owner (2 * base) rNext targetLeaf cw s0)
    set rRes := evalWithAnswerFn h (bgsLeafOneM pos layer owner (2 * base + 1) rNext targetLeaf cw s1)
    set svL := match lRes.2 with | some m => [m] | none => []
    set svR := match rRes.2 with | some m => [m] | none => []
    have hm := evalWithAnswerFn_bgsMergeEdgeM_spec h pos layer owner 0 base (by decide) targetLeaf cw hcw
      lRes.1 rRes.1 svL svR
    refine ⟨?_, fun tl d htl hcwEq hdiv => ?_⟩
    · rw [hm.1]
      dsimp only [lRes, rRes]
      rw [hlSpec.1, hrSpec.1]
      exact (evalWithAnswerFn_bgsMergeEdgeM_spec h pos layer owner 0 base (by decide) none none trivial _ _ _ _).1.symm
    · obtain ⟨hlen, htail, hver⟩ := hm.2 tl d htl hcwEq hdiv
      have hcases : tl = 2 * base ∨ tl = 2 * base + 1 := by simp at hdiv; omega
      have hsvLen : (if tl / 2 ^ 0 = 2 * base then svL.length else svR.length) = 1 := by
        rcases hcases with rfl | rfl
        · obtain ⟨mid, hmid, _⟩ := hlSpec.2 (2 * base) d htl hcwEq rfl
          simp [svL, hmid]
        · obtain ⟨mid, hmid, _⟩ := hrSpec.2 (2 * base + 1) d htl hcwEq rfl
          simp [svR, hmid]
      refine ⟨by rw [hlen, hsvLen], fun sigLayer hsig => ?_⟩
      have hsig0 : sigLayer.getD (BGS_L - 1 - 0) 0 =
          (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner 0 base targetLeaf cw lRes.1 rRes.1 svL svR)).2.getD 0 0 := by
        simpa using hsig 0 (by decide)
      have hver1 := hver sigLayer 0 hsig0
      rcases hcases with rfl | rfl
      · simp only [pow_zero, Nat.div_one, ↓reduceIte] at hver1
        have hseed : bgsLeafSeed h skSeed pos layer owner (2 * base) = s0 := by
          unfold bgsLeafSeed; dsimp only
          rw [show 2 * base / 2 = base by omega, if_pos (show 2 * base % 2 = 0 by omega)]
        try dsimp only
        rw [hseed, ← hlSpec.1]; exact hver1
      · simp only [pow_zero, Nat.div_one, show 2 * base + 1 ≠ 2 * base by omega, ↓reduceIte] at hver1
        have hseed : bgsLeafSeed h skSeed pos layer owner (2 * base + 1) = s1 := by
          unfold bgsLeafSeed; dsimp only
          rw [show (2 * base + 1) / 2 = base by omega, if_neg (show ¬ (2 * base + 1) % 2 = 0 by omega)]
        try dsimp only
        rw [hseed, ← hrSpec.1]; exact hver1
  | succ k ih =>
    intro base hk
    unfold bgsOwnerSubtreeM
    simp only [evalWithAnswerFn_bind]
    have hL := ih (2 * base) (by omega)
    have hR := ih (2 * base + 1) (by omega)
    set lRes := evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k (2 * base))
    set rRes := evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k (2 * base + 1))
    have hm := evalWithAnswerFn_bgsMergeEdgeM_spec h pos layer owner (k + 1) base hk targetLeaf cw hcw
      (chainNodeOf lRes.1) (chainNodeOf rRes.1) lRes.2 rRes.2
    refine ⟨?_, fun tl d htl hcwEq hdiv => ?_⟩
    · rw [hm.1]
      dsimp only [lRes, rRes]
      rw [hL.1, hR.1]
      exact (evalWithAnswerFn_bgsMergeEdgeM_spec h pos layer owner (k + 1) base hk none none trivial _ _ _ _).1.symm
    · obtain ⟨hlenM, htailM, hverM⟩ := hm.2 tl d htl hcwEq hdiv
      have hcases : tl / 2 ^ (k + 1) = 2 * base ∨ tl / 2 ^ (k + 1) = 2 * base + 1 := by
        have h1 : tl / 2 ^ (k + 1 + 1) = (tl / 2 ^ (k + 1)) / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
        rw [hdiv] at h1; omega
      rcases hcases with heven | hodd
      · obtain ⟨hlenL, hverL⟩ := hL.2 tl d htl hcwEq heven
        refine ⟨by rw [hlenM, if_pos heven, hlenL], fun sigLayer hsig => ?_⟩
        have hsigL : ∀ i < k + 2, sigLayer.getD (BGS_L - 1 - k + i) 0 = lRes.2.getD i 0 := by
          intro i hi
          have h1 := hsig (i + 1) (by omega)
          have h2 := htailM i (by rw [if_pos heven, hlenL]; exact hi)
          rw [if_pos heven] at h2
          rw [show BGS_L - 1 - k + i = BGS_L - 1 - (k + 1) + (i + 1) by omega, h1, h2]
        have hstate : evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner d sigLayer (k + 1) 0 tl
            ((evalWithAnswerFn h (bgsLeafOneM pos layer owner tl rNext none none
              (bgsLeafSeed h skSeed pos layer owner tl))).1, 0)) = (chainNodeOf lRes.1, lRes.1) := by
          apply Prod.ext
          · rw [evalWithAnswerFn_bgsVerifyOwnerClimbM_fst]; congr 1; exact hverL sigLayer hsigL
          · exact hverL sigLayer hsigL
        rw [show k + 1 + 1 = (k + 1) + 1 by omega,
          evalWithAnswerFn_bgsVerifyOwnerClimbM_add h pos layer owner d sigLayer (k + 1) 1 0 tl _, hstate]
        simp only [Nat.zero_add]
        have hsig0 : sigLayer.getD (BGS_L - 1 - (k + 1)) 0 =
            (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner (k + 1) base targetLeaf cw
              (chainNodeOf lRes.1) (chainNodeOf rRes.1) lRes.2 rRes.2)).2.getD 0 0 := by
          simpa using hsig 0 (by omega)
        simpa [heven] using hverM sigLayer lRes.1 hsig0
      · have hne : tl / 2 ^ (k + 1) ≠ 2 * base := by omega
        obtain ⟨hlenR, hverR⟩ := hR.2 tl d htl hcwEq hodd
        refine ⟨by rw [hlenM, if_neg hne, hlenR], fun sigLayer hsig => ?_⟩
        have hsigR : ∀ i < k + 2, sigLayer.getD (BGS_L - 1 - k + i) 0 = rRes.2.getD i 0 := by
          intro i hi
          have h1 := hsig (i + 1) (by omega)
          have h2 := htailM i (by rw [if_neg hne, hlenR]; exact hi)
          rw [if_neg hne] at h2
          rw [show BGS_L - 1 - k + i = BGS_L - 1 - (k + 1) + (i + 1) by omega, h1, h2]
        have hstate : evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner d sigLayer (k + 1) 0 tl
            ((evalWithAnswerFn h (bgsLeafOneM pos layer owner tl rNext none none
              (bgsLeafSeed h skSeed pos layer owner tl))).1, 0)) = (chainNodeOf rRes.1, rRes.1) := by
          apply Prod.ext
          · rw [evalWithAnswerFn_bgsVerifyOwnerClimbM_fst]; congr 1; exact hverR sigLayer hsigR
          · exact hverR sigLayer hsigR
        rw [show k + 1 + 1 = (k + 1) + 1 by omega,
          evalWithAnswerFn_bgsVerifyOwnerClimbM_add h pos layer owner d sigLayer (k + 1) 1 0 tl _, hstate]
        simp only [Nat.zero_add]
        have hsig0 : sigLayer.getD (BGS_L - 1 - (k + 1)) 0 =
            (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner (k + 1) base targetLeaf cw
              (chainNodeOf lRes.1) (chainNodeOf rRes.1) lRes.2 rRes.2)).2.getD 0 0 := by
          simpa using hsig 0 (by omega)
        simpa [hne] using hverM sigLayer rRes.1 hsig0

/-- Full BGS owner tree correctness: root is independent of `(targetLeaf, cw)`, saved list has
    length `6`, and `bgsVerifyLayerM` recovers the exact owner root. -/
theorem evalWithAnswerFn_bgsOwnerTreeM_spec (h : Hash) (skSeed : BitVec 128)
    (pos layer owner : Nat) (rNext : Option (List (BitVec 256)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw) :
    let res := evalWithAnswerFn h (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw)
    res.1 = (evalWithAnswerFn h (bgsOwnerTreeM skSeed pos layer owner rNext none none)).1 ∧
    (∀ tl d, targetLeaf = some tl → cw = some d → tl < BGS_T →
      res.2.length = 6 ∧
      evalWithAnswerFn h (bgsVerifyLayerM pos layer owner tl d
        (rNext.map fun rs => rs.getD (tl + 32 * (owner % 4)) 0) res.2) = res.1) := by
  have hsub := evalWithAnswerFn_bgsOwnerSubtreeM_spec h skSeed pos layer owner rNext targetLeaf cw hcw 4 0 (by decide)
  refine ⟨hsub.1, fun tl d htl hcwEq htlLt => ?_⟩
  have hdiv : tl / 2 ^ 5 = 0 := Nat.div_eq_of_lt (by simpa [BGS_T] using htlLt)
  obtain ⟨hlen, hver⟩ := hsub.2 tl d htl hcwEq hdiv
  refine ⟨hlen, ?_⟩
  have hleafMid : evalWithAnswerFn h (bgsGuardChainM pos layer owner BGS_L tl
      (bgsCap BGS_L - (d ⟨5, by decide⟩).val) (d ⟨5, by decide⟩).val
      ((evalWithAnswerFn h (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw)).2.getD BGS_L 0)) =
      evalWithAnswerFn h (bgsGuardChainM pos layer owner BGS_L tl 0 (bgsCap BGS_L)
        (bgsLeafSeed h skSeed pos layer owner tl)) := by
    have aux : ∀ k base, k < BGS_L → tl / 2 ^ (k + 1) = base →
        (evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext (some tl) (some d) k base)).2.getD (k + 1) 0 =
        (evalWithAnswerFn h (bgsLeafOneM pos layer owner tl rNext (some tl) (some d)
          (bgsLeafSeed h skSeed pos layer owner tl))).2.getD 0 := by
      intro k
      induction k with
      | zero =>
        intro base _ hbd
        unfold bgsOwnerSubtreeM
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
        set prf := h (wireBgsPrf pos 0 layer owner base skSeed)
        set s0 := seedNode (prf.extractLsb' 0 128)
        set s1 := seedNode (prf.extractLsb' 128 128)
        set lRes := evalWithAnswerFn h (bgsLeafOneM pos layer owner (2 * base) rNext (some tl) (some d) s0)
        set rRes := evalWithAnswerFn h (bgsLeafOneM pos layer owner (2 * base + 1) rNext (some tl) (some d) s1)
        set svL := match lRes.2 with | some m => [m] | none => []
        set svR := match rRes.2 with | some m => [m] | none => []
        have hcases : tl = 2 * base ∨ tl = 2 * base + 1 := by simp at hbd; omega
        have hm := evalWithAnswerFn_bgsMergeEdgeM_spec h pos layer owner 0 base (by decide) (some tl) (some d)
          (by simpa [hcwEq] using hcw) lRes.1 rRes.1 svL svR
        obtain ⟨_, htail, _⟩ := hm.2 tl d rfl rfl hbd
        rcases hcases with rfl | rfl
        · have hl := (evalWithAnswerFn_bgsLeafOneM_spec h pos layer owner (2 * base) rNext (some (2 * base)) (some d)
            (by simpa [hcwEq] using hcw) s0).2 (2 * base) d rfl rfl rfl
          obtain ⟨mid, hmid, _⟩ := hl
          have ht0 := htail 0 (by simp [svL, lRes, hmid])
          rw [ht0]
          have hseed : bgsLeafSeed h skSeed pos layer owner (2 * base) = s0 := by
            unfold bgsLeafSeed; dsimp only
            rw [show 2 * base / 2 = base by omega, if_pos (show 2 * base % 2 = 0 by omega)]
          rw [hseed]
          simp [svL, lRes, hmid]
        · have hr := (evalWithAnswerFn_bgsLeafOneM_spec h pos layer owner (2 * base + 1) rNext (some (2 * base + 1)) (some d)
            (by simpa [hcwEq] using hcw) s1).2 (2 * base + 1) d rfl rfl rfl
          obtain ⟨mid, hmid, _⟩ := hr
          have ht0 := htail 0 (by simp [svR, rRes, hmid])
          rw [ht0]
          have hseed : bgsLeafSeed h skSeed pos layer owner (2 * base + 1) = s1 := by
            unfold bgsLeafSeed; dsimp only
            rw [show (2 * base + 1) / 2 = base by omega, if_neg (show ¬ (2 * base + 1) % 2 = 0 by omega)]
          rw [hseed]
          simp [svR, rRes, hmid]
      | succ k ihk =>
        intro base hk hbd
        unfold bgsOwnerSubtreeM
        simp only [evalWithAnswerFn_bind]
        set lRes := evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext (some tl) (some d) k (2 * base))
        set rRes := evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext (some tl) (some d) k (2 * base + 1))
        have hcases : tl / 2 ^ (k + 1) = 2 * base ∨ tl / 2 ^ (k + 1) = 2 * base + 1 := by
          have h1 : tl / 2 ^ (k + 1 + 1) = (tl / 2 ^ (k + 1)) / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
          rw [hbd] at h1; omega
        have hm := evalWithAnswerFn_bgsMergeEdgeM_spec h pos layer owner (k + 1) base hk (some tl) (some d)
          (by simpa [hcwEq] using hcw) (chainNodeOf lRes.1) (chainNodeOf rRes.1) lRes.2 rRes.2
        obtain ⟨_, htail, _⟩ := hm.2 tl d rfl rfl hbd
        rcases hcases with heven | hodd
        · have hlenL := ((evalWithAnswerFn_bgsOwnerSubtreeM_spec h skSeed pos layer owner rNext (some tl) (some d)
            (by simpa [hcwEq] using hcw) k (2 * base) (by omega)).2 tl d rfl rfl heven).1
          have ht := htail (k + 1) (by rw [if_pos heven]; exact lt_of_lt_of_eq (by omega) hlenL.symm)
          rw [if_pos heven] at ht
          exact ht.trans (ihk (2 * base) (by omega) heven)
        · have hne : tl / 2 ^ (k + 1) ≠ 2 * base := by omega
          have hlenR := ((evalWithAnswerFn_bgsOwnerSubtreeM_spec h skSeed pos layer owner rNext (some tl) (some d)
            (by simpa [hcwEq] using hcw) k (2 * base + 1) (by omega)).2 tl d rfl rfl hodd).1
          have ht := htail (k + 1) (by rw [if_neg hne]; exact lt_of_lt_of_eq (by omega) hlenR.symm)
          rw [if_neg hne] at ht
          exact ht.trans (ihk (2 * base + 1) (by omega) hodd)
    subst htl hcwEq
    rw [bgsOwnerTreeM, BGS_L, aux 4 0 (by decide) hdiv]
    obtain ⟨mid, hmid1, hmid2⟩ := (evalWithAnswerFn_bgsLeafOneM_spec h pos layer owner tl rNext (some tl) (some d)
      hcw _).2 tl d rfl rfl rfl
    rw [hmid1]; exact hmid2
  unfold bgsVerifyLayerM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rw [hleafMid]
  have hleafEq : evalWithAnswerFn h (bgsVerifyLeafNodeM pos layer owner tl
      (evalWithAnswerFn h (bgsGuardChainM pos layer owner BGS_L tl 0 (bgsCap BGS_L)
        (bgsLeafSeed h skSeed pos layer owner tl))) (rNext.map fun rs => rs.getD (tl + 32 * (owner % 4)) 0)) =
      (evalWithAnswerFn h (bgsLeafOneM pos layer owner tl rNext none none
        (bgsLeafSeed h skSeed pos layer owner tl))).1 := by
    cases rNext <;>
      simp [bgsVerifyLeafNodeM, bgsLeafOneM, bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
        evalWithAnswerFn_pure]
  rw [hleafEq]
  exact hver _ (fun i _ => by simp only [BGS_L, Nat.reduceSub, Nat.zero_add]; rfl)

/-! #### FRAC range invariants of the saved BGS signature nodes -/

/-- Saved BGS nodes: all but the last are chain-range (edge-guard mids), all are step-1-range (the last is
    the leaf-guard mid: a seed, a step-1 node or a chain node). -/
def SavedOK (xs : List Node) : Prop :=
  (∀ j, j + 1 < xs.length → InChain (xs.getD j 0)) ∧ ∀ j < xs.length, InStep1 (xs.getD j 0)

theorem savedOK_nil : SavedOK [] := ⟨fun j hj => by simp at hj, fun j hj => by simp at hj⟩

theorem savedOK_single {m : Node} (hm : InStep1 m) : SavedOK [m] :=
  ⟨fun j hj => by simp at hj, fun j hj => by
    have : j = 0 := by simpa using hj
    subst this; simpa using hm⟩

theorem savedOK_cons {m : Node} {xs : List Node} (hm : InChain m) (hx : SavedOK xs) : SavedOK (m :: xs) :=
  ⟨fun j hj => by
    cases j with
    | zero => simpa using hm
    | succ j => simpa using hx.1 j (by simp at hj; omega),
   fun j hj => by
    cases j with
    | zero => simpa using inStep1_of_inChain hm
    | succ j => simpa using hx.2 j (by simp at hj; omega)⟩

theorem inStep1_bgsGuardChainM (h : Hash) (pos layer owner depth nodeIdx : Nat) :
    ∀ steps start nd, InStep1 nd →
      InStep1 (evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx start steps nd)) := by
  intro steps
  induction steps with
  | zero => intro start nd hnd; simpa [bgsGuardChainM] using hnd
  | succ steps ih =>
    intro start nd _
    simp only [bgsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    apply ih
    unfold guardRed; split_ifs
    · exact inStep1_step1NodeOf _
    · exact inStep1_of_inChain (inChain_chainNodeOf _)

theorem inChain_bgsGuardChainM (h : Hash) (pos layer owner depth nodeIdx : Nat) (hd : depth ≠ BGS_L) :
    ∀ steps start nd, InChain nd →
      InChain (evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx start steps nd)) := by
  intro steps
  induction steps with
  | zero => intro start nd hnd; simpa [bgsGuardChainM] using hnd
  | succ steps ih =>
    intro start nd _
    simp only [bgsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    apply ih
    simp only [guardRed, hd, false_and, ↓reduceIte]
    exact inChain_chainNodeOf _

/-- Guard steps with index `≥ 1` are chain-type on every depth. -/
theorem inChain_bgsGuardChainM_pos (h : Hash) (pos layer owner depth nodeIdx : Nat) :
    ∀ steps start nd, 1 ≤ start → InChain nd →
      InChain (evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx start steps nd)) := by
  intro steps
  induction steps with
  | zero => intro start nd _ hnd; simpa [bgsGuardChainM] using hnd
  | succ steps ih =>
    intro start nd hs _
    simp only [bgsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    apply ih (start + 1) _ (by omega)
    simp only [guardRed, show start ≠ 0 by omega, and_false, ↓reduceIte]
    exact inChain_chainNodeOf _

/-- A guard chain of `≥ 1` steps whose step indices are all `≥ 1` ends chain-range, whatever its input. -/
theorem inChain_bgsGuardChainM_succ_pos (h : Hash) (pos layer owner depth nodeIdx : Nat)
    (steps start : Nat) (nd : Node) (hs : 1 ≤ start) :
    InChain (evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx start (steps + 1) nd)) := by
  simp only [bgsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  apply inChain_bgsGuardChainM_pos h pos layer owner depth nodeIdx steps (start + 1) _ (by omega)
  simp only [guardRed, show start ≠ 0 by omega, and_false, ↓reduceIte]
  exact inChain_chainNodeOf _

theorem inStep1_bgsGuardWithSave_snd (h : Hash) (pos layer owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) (hnd : InStep1 nd) :
    ∀ m, (evalWithAnswerFn h (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd)).2 = some m →
      InStep1 m := by
  intro m hm
  cases saveE with
  | none => simp [bgsGuardWithSave] at hm
  | some v =>
    simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.some.injEq] at hm
    rw [← hm]
    exact inStep1_bgsGuardChainM h pos layer owner depth nodeIdx _ _ _ hnd

theorem inChain_bgsGuardWithSave_snd (h : Hash) (pos layer owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) (hd : depth ≠ BGS_L) (hnd : InChain nd) :
    ∀ m, (evalWithAnswerFn h (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd)).2 = some m →
      InChain m := by
  intro m hm
  cases saveE with
  | none => simp [bgsGuardWithSave] at hm
  | some v =>
    simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.some.injEq] at hm
    rw [← hm]
    exact inChain_bgsGuardChainM h pos layer owner depth nodeIdx hd _ _ _ hnd

/-- Every BGS leaf node is chain-range (the bottom-layer guard top's last step is `chainNodeOf`). -/
theorem inChain_bgsLeafOneM_fst (h : Hash) (pos layer owner leaf : Nat) (rNext : Option (List (BitVec 256)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw) (sd : Node) :
    InChain (evalWithAnswerFn h (bgsLeafOneM pos layer owner leaf rNext targetLeaf cw sd)).1 := by
  rw [(evalWithAnswerFn_bgsLeafOneM_spec h pos layer owner leaf rNext targetLeaf cw hcw sd).1]
  unfold bgsLeafOneM
  cases rNext with
  | some rs =>
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    exact inChain_chainNodeOf _
  | none =>
    simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hadd := congrArg (evalWithAnswerFn h) (bgsGuardChainM_add pos layer owner BGS_L leaf 1 7 0 sd)
    rw [evalWithAnswerFn_bind, Nat.zero_add] at hadd
    rw [show bgsCap BGS_L = 1 + 7 from rfl, ← hadd]
    exact inChain_bgsGuardChainM_succ_pos h pos layer owner BGS_L leaf 6 1 _ le_rfl

theorem savedOK_bgsMergeEdgeM (h : Hash) (pos layer owner height base : Nat) (hh : height < BGS_L)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (left right : Node) (svL svR : List Node)
    (hlc : InChain left) (hrc : InChain right) (hL : SavedOK svL) (hR : SavedOK svR) :
    SavedOK (evalWithAnswerFn h
      (bgsMergeEdgeM pos layer owner height base targetLeaf cw left right svL svR)).2 := by
  have hj : BGS_L - 1 - height ≠ BGS_L := by unfold BGS_L at *; omega
  unfold bgsMergeEdgeM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  cases targetLeaf with
  | none => exact savedOK_nil
  | some tl =>
    dsimp only
    by_cases h1 : tl / 2 ^ height = 2 * base
    · simp only [if_pos h1, evalWithAnswerFn_pure]
      split
      · next m hm =>
        exact savedOK_cons (inChain_bgsGuardWithSave_snd h _ _ _ _ _ _ _ _ hj hrc m hm) hL
      · exact hL
    · by_cases h2 : tl / 2 ^ height = 2 * base + 1
      · simp only [if_neg h1, if_pos h2, evalWithAnswerFn_pure]
        split
        · next m hm =>
          exact savedOK_cons (inChain_bgsGuardWithSave_snd h _ _ _ _ _ _ _ _ hj hlc m hm) hR
        · exact hR
      · simp only [if_neg h1, if_neg h2, evalWithAnswerFn_pure]
        exact savedOK_nil

theorem savedOK_bgsOwnerSubtreeM (h : Hash) (skSeed : BitVec 128) (pos layer owner : Nat)
    (rNext : Option (List (BitVec 256))) (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (hcw : validBgsCw cw) :
    ∀ k base, k < BGS_L →
      SavedOK (evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k base)).2 := by
  intro k
  induction k with
  | zero =>
    intro base hk
    unfold bgsOwnerSubtreeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hleafSv : ∀ (lf : Nat) (sd : Node), InStep1 sd →
        SavedOK (match (evalWithAnswerFn h (bgsLeafOneM pos layer owner lf rNext targetLeaf cw sd)).2 with
          | some m => [m] | none => []) := by
      intro lf sd hsd
      split
      · next m hm =>
        apply savedOK_single
        unfold bgsLeafOneM at hm
        cases rNext with
        | none =>
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hm
          exact inStep1_bgsGuardWithSave_snd h _ _ _ _ _ _ _ _ hsd m hm
        | some rs =>
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure] at hm
          exact inStep1_bgsGuardWithSave_snd h _ _ _ _ _ _ _ _ hsd m hm
      · exact savedOK_nil
    apply savedOK_bgsMergeEdgeM h _ _ _ 0 _ hk
    · exact inChain_bgsLeafOneM_fst h _ _ _ _ _ _ _ hcw _
    · exact inChain_bgsLeafOneM_fst h _ _ _ _ _ _ _ hcw _
    · exact hleafSv _ _ (inStep1_seedNode _)
    · exact hleafSv _ _ (inStep1_seedNode _)
  | succ k ih =>
    intro base hk
    unfold bgsOwnerSubtreeM
    simp only [evalWithAnswerFn_bind]
    exact savedOK_bgsMergeEdgeM h _ _ _ _ _ hk _ _ _ _ _ _ (inChain_chainNodeOf _) (inChain_chainNodeOf _)
      (ih _ (by omega)) (ih _ (by omega))

theorem savedOK_bgsBuildLayerOwnersM (h : Hash) (skSeed : BitVec 128) (pos layer : Nat)
    (rNext : Option (List (BitVec 256))) (openOwner targetLeaf : Nat) (cw : BgsDigits) (nOwners : Nat)
    (hcw : validBgsCw (some cw)) :
    ∀ rem roots saved, SavedOK saved →
      SavedOK (evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed pos layer rNext openOwner targetLeaf cw
        nOwners rem roots saved)).2 := by
  intro rem
  induction rem with
  | zero => intro roots saved hs; simpa [bgsBuildLayerOwnersM] using hs
  | succ rem ih =>
    intro roots saved hs
    unfold bgsBuildLayerOwnersM
    simp only [evalWithAnswerFn_bind]
    apply ih
    split_ifs
    · exact savedOK_bgsOwnerSubtreeM h skSeed pos layer _ rNext _ _ (by simpa using hcw) 4 0 (by decide)
    · exact hs

private theorem evalWithAnswerFn_bgsMerklePairM_getD (h : Hash) (pos height : Nat) :
    ∀ idx cur acc i, i < cur.length / 2 →
      (evalWithAnswerFn h (bgsMerklePairM pos height idx cur acc)).getD (acc.length + i) 0 =
        h (wireBgsMerkle pos 0 height (idx + i) (merkleNodeOf (cur.getD (2 * i) 0))
          (merkleNodeOf (cur.getD (2 * i + 1) 0))) := by
  intro idx cur
  induction cur using List.twoStepInduction generalizing idx with
  | nil => intro _ _ hi; simp at hi
  | singleton a => intro _ _ hi; simp at hi
  | cons_cons a b rest ih =>
    intro acc i hi
    unfold bgsMerklePairM
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    cases i with
    | zero =>
      have hpres : ∀ (idx' : Nat) (ys acc' : List (BitVec 256)) (k : Nat), k < acc'.length →
          (evalWithAnswerFn h (bgsMerklePairM pos height idx' ys acc')).getD k 0 =
            acc'.reverse.getD k 0 := by
        intro idx' ys
        induction ys using List.twoStepInduction generalizing idx' with
        | nil => intro _ _ _; simp [bgsMerklePairM]
        | singleton _ => intro _ _ _; simp [bgsMerklePairM]
        | cons_cons x y zs ihy =>
          intro acc' k hk
          unfold bgsMerklePairM
          rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, ihy (idx' + 1) _ k (by simp; omega)]
          rw [List.reverse_cons, getD_append_left _ _ _ _ (by simp; omega)]
      simp only [Nat.add_zero]
      rw [hpres (idx + 1) rest _ acc.length (by simp)]
      rw [List.reverse_cons, getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_reverse, Nat.sub_self, List.getD_cons_zero, Nat.mul_zero]
      rfl
    | succ i' =>
      have h1 := ih (idx + 1) (h (wireBgsMerkle pos 0 height idx (merkleNodeOf a) (merkleNodeOf b)) :: acc) i'
        (by simp at hi; omega)
      simp only [List.length_cons] at h1
      rw [show acc.length + (i' + 1) = acc.length + 1 + i' by omega, h1]
      rw [show idx + 1 + i' = idx + (i' + 1) by omega,
        show 2 * (i' + 1) = 2 * i' + 1 + 1 by omega]
      rfl

/-- One verify step of the layer-0 Merkle climb reproduces the signer's paired node. -/
theorem bgsMergePair_node_eq (h : Hash) (pos height : Nat) (cur : List (BitVec 256)) (idx : Nat)
    (hidx : idx / 2 < cur.length / 2) :
    (evalWithAnswerFn h (bgsMerklePairM pos height 0 cur [])).getD (idx / 2) 0 =
      h (wireBgsMerkle pos 0 height (idx / 2)
        (if idx % 2 = 0 then merkleNodeOf (cur.getD idx 0) else merkleNodeOf (cur.getD (idx ^^^ 1) 0))
        (if idx % 2 = 0 then merkleNodeOf (cur.getD (idx ^^^ 1) 0) else merkleNodeOf (cur.getD idx 0))) := by
  have hpair := evalWithAnswerFn_bgsMerklePairM_getD h pos height 0 cur [] (idx / 2) hidx
  simp only [List.length_nil, Nat.zero_add] at hpair
  have hL : (if idx % 2 = 0 then merkleNodeOf (cur.getD idx 0) else merkleNodeOf (cur.getD (idx ^^^ 1) 0)) =
      merkleNodeOf (cur.getD (2 * (idx / 2)) 0) := by
    by_cases hev : idx % 2 = 0
    · rw [if_pos hev, show 2 * (idx / 2) = idx by omega]
    · have h2 : 2 * (idx / 2) + 1 = idx := by omega
      have h1 : idx ^^^ 1 = 2 * (idx / 2) := by
        calc idx ^^^ 1 = (2 * (idx / 2) + 1) ^^^ 1 := by rw [h2]
          _ = 2 * (idx / 2) := two_mul_add_one_xor_one _
      rw [if_neg hev, h1]
  have hR : (if idx % 2 = 0 then merkleNodeOf (cur.getD (idx ^^^ 1) 0) else merkleNodeOf (cur.getD idx 0)) =
      merkleNodeOf (cur.getD (2 * (idx / 2) + 1) 0) := by
    by_cases hev : idx % 2 = 0
    · have h1 : 2 * (idx / 2) = idx := by omega
      have h2 : idx ^^^ 1 = 2 * (idx / 2) + 1 := by
        calc idx ^^^ 1 = (2 * (idx / 2)) ^^^ 1 := by rw [h1]
          _ = 2 * (idx / 2) + 1 := two_mul_xor_one _
      rw [if_pos hev, h2]
    · rw [if_neg hev, show 2 * (idx / 2) + 1 = idx by omega]
  rw [hL, hR, hpair, Nat.zero_add]

/-- Merged-root Merkle reduction: `rem` hashed levels from `2^(rem+1)` answers down to the root's `2`
    children (raw), and the verifier's climb over the `rem` saved siblings lands on child `idx / 2^rem`. -/
theorem evalWithAnswerFn_bgsMerkleReduceM_spec (h : Hash) (pos : Nat) :
    ∀ rem height idx cur auth, cur.length = 2 ^ (rem + 1) → idx < 2 ^ (rem + 1) →
      let res := evalWithAnswerFn h (bgsMerkleReduceM pos rem height idx cur auth)
      res.1 = (evalWithAnswerFn h (bgsMerkleReduceM pos rem height 0 cur [])).1 ∧
      res.1.length = 2 ∧
      res.2.length = auth.length + rem ∧
      (∀ i < auth.length, res.2.getD i 0 = auth.reverse.getD i 0) ∧
      evalWithAnswerFn h (bgsVerifyMerkleM pos height idx (res.2.drop auth.length) (cur.getD idx 0)) =
        res.1.getD (idx / 2 ^ rem) 0 := by
  intro rem
  induction rem with
  | zero =>
    intro height idx cur auth hlen hidx
    unfold bgsMerkleReduceM
    simp only [evalWithAnswerFn_pure]
    have hdrop : auth.reverse.drop auth.length = [] := by
      rw [List.drop_eq_nil_iff, List.length_reverse]
    refine ⟨trivial, by simpa using hlen, by simp, fun _ _ => trivial, ?_⟩
    rw [hdrop]; simp [bgsVerifyMerkleM]
  | succ rem ih =>
    intro height idx cur auth hlen hidx
    unfold bgsMerkleReduceM
    simp only [evalWithAnswerFn_bind]
    set nxt := evalWithAnswerFn h (bgsMerklePairM pos height 0 cur [])
    have hnxtLen : nxt.length = 2 ^ (rem + 1) := by
      rw [length_bgsMerklePairM, List.length_nil, Nat.zero_add, hlen, pow_succ]; omega
    have hidx2 : idx / 2 < 2 ^ (rem + 1) := by rw [pow_succ] at hidx; omega
    have hih := ih (height + 1) (idx / 2) nxt (merkleNodeOf (cur.getD (idx ^^^ 1) 0) :: auth) hnxtLen hidx2
    have hih0 := (ih (height + 1) 0 nxt [merkleNodeOf (cur.getD (0 ^^^ 1) 0)] hnxtLen (by positivity)).1
    have hlenRes : (evalWithAnswerFn h (bgsMerkleReduceM pos rem (height + 1) (idx / 2) nxt
        (merkleNodeOf (cur.getD (idx ^^^ 1) 0) :: auth))).2.length =
        auth.length + (rem + 1) := by
      have hlen2 := hih.2.2.1; simp only [List.length_cons] at hlen2; omega
    refine ⟨hih.1.trans hih0.symm, hih.2.1, hlenRes, fun i hi => ?_, ?_⟩
    · rw [hih.2.2.2.1 i (by simp; omega), List.reverse_cons, getD_append_left _ _ _ _ (by simp; omega)]
    · set res := evalWithAnswerFn h (bgsMerkleReduceM pos rem (height + 1) (idx / 2) nxt
        (merkleNodeOf (cur.getD (idx ^^^ 1) 0) :: auth))
      have hhead : res.2.drop auth.length = merkleNodeOf (cur.getD (idx ^^^ 1) 0) :: res.2.drop (auth.length + 1) := by
        have hlt : auth.length < res.2.length := by rw [hih.2.2.1]; simp; omega
        rw [List.drop_eq_getElem_cons hlt]
        congr 1
        have hget := hih.2.2.2.1 auth.length (by simp)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hget
        simpa [List.reverse_cons, getD_append_right] using hget
      rw [hhead]
      unfold bgsVerifyMerkleM
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      have hnodeEq : h (wireBgsMerkle pos 0 height (idx / 2)
          (if idx % 2 = 0 then merkleNodeOf (cur.getD idx 0) else merkleNodeOf (cur.getD (idx ^^^ 1) 0))
          (if idx % 2 = 0 then merkleNodeOf (cur.getD (idx ^^^ 1) 0) else merkleNodeOf (cur.getD idx 0))) =
          nxt.getD (idx / 2) 0 := by
        exact (bgsMergePair_node_eq h pos height cur idx (by rw [hlen, pow_succ]; omega)).symm
      rw [hnodeEq]
      have hv := hih.2.2.2.2
      simp only [List.length_cons] at hv
      rw [hv, Nat.div_div_eq_div_mul, show 2 * 2 ^ rem = 2 ^ (rem + 1) by rw [pow_succ]; ring]

theorem inMerkle_bgsMerkleReduceM_auth (h : Hash) (pos : Nat) :
    ∀ rem height idx cur auth, (∀ x ∈ auth, InMerkle x) →
      ∀ x ∈ (evalWithAnswerFn h (bgsMerkleReduceM pos rem height idx cur auth)).2, InMerkle x := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ auth ha x hx
    simp only [bgsMerkleReduceM, evalWithAnswerFn_pure, List.mem_reverse] at hx
    exact ha x hx
  | succ rem ih =>
    intro height idx cur auth ha
    unfold bgsMerkleReduceM
    simp only [evalWithAnswerFn_bind]
    apply ih
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact inMerkle_merkleNodeOf _
    · exact ha x hx

/-- Canonical BGS owner roots of layer `8 - k` (depends only on `skSeed, pos` and tags `0, 1`). -/
def canonBgsLayerRoots (h : Hash) (skSeed : BitVec 128) (pos : Nat) : Nat → List (BitVec 256)
  | 0 => (List.range BGS_O_MID).map fun owner =>
      (evalWithAnswerFn h (bgsOwnerTreeM skSeed pos 8 owner none none none)).1
  | k + 1 =>
      let prev := canonBgsLayerRoots h skSeed pos k
      (List.range (bgsLayerOwners (8 - (k + 1)))).map fun owner =>
        (evalWithAnswerFn h (bgsOwnerTreeM skSeed pos (8 - (k + 1)) owner (some prev) none none)).1

/-- Canonical top two forest nodes (raw answers at height `u - 1`). -/
def canonForestTop (h : Hash) (skSeed : BitVec 128) (pos : Nat) : List (BitVec 256) :=
  (evalWithAnswerFn h (bgsMerkleReduceM pos (BGS_U - 1) 0 0 (canonBgsLayerRoots h skSeed pos 8) [])).1

/-- Canonical children of the (merged, never hashed) forest root at global position `pos`. -/
def canonForestChildren (h : Hash) (skSeed : BitVec 128) (pos : Nat) : Node × Node :=
  (merkleNodeOf ((canonForestTop h skSeed pos).getD 0 0), merkleNodeOf ((canonForestTop h skSeed pos).getD 1 0))

theorem evalWithAnswerFn_bgsSignFtsM_spec (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    let res := evalWithAnswerFn h (bgsSignFtsM skSeed gd)
    res.1 = canonForestChildren h skSeed gd.pos.toNat ∧
    res.2.length = FTS_NODES ∧
    (∀ i < 54, i % 6 < 5 → InChain (res.2.getD i 0)) ∧
    (∀ i < 54, InStep1 (res.2.getD i 0)) ∧
    (∀ i, 54 ≤ i → i < 58 → InMerkle (res.2.getD i 0)) ∧
    ∀ nodes : Fin TOTAL_NODES → Node,
      (∀ k : Fin TOTAL_NODES, k.val < FTS_NODES → nodes k = res.2.getD k.val 0) →
      evalWithAnswerFn h (bgsVerifyFtsM gd nodes) = res.1 := by
  have hbuild : ∀ (layer : Nat) (rNext : Option (List (BitVec 256))) (openOwner targetLeaf : Nat)
      (cw : BgsDigits) (nOwn : Nat) (hcw : validBgsCw (some cw)) (ho : openOwner < nOwn) (htl : targetLeaf < BGS_T),
      let res := evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed gd.pos.toNat layer rNext openOwner targetLeaf cw nOwn nOwn [] [])
      res.1 = (List.range nOwn).map (fun owner =>
        (evalWithAnswerFn h (bgsOwnerTreeM skSeed gd.pos.toNat layer owner rNext none none)).1) ∧
      res.2.length = 6 ∧
      evalWithAnswerFn h (bgsVerifyLayerM gd.pos.toNat layer openOwner targetLeaf cw
        (rNext.map fun rs => rs.getD (targetLeaf + 32 * (openOwner % 4)) 0) res.2) = res.1.getD openOwner 0 := by
    intro layer rNext openOwner targetLeaf cw nOwn hcw ho htl
    have hinv : ∀ rem roots saved, rem ≤ nOwn →
        roots.length = nOwn - rem →
        (∀ i < roots.length, roots.reverse.getD i 0 =
          (evalWithAnswerFn h (bgsOwnerTreeM skSeed gd.pos.toNat layer i rNext none none)).1) →
        (openOwner < nOwn - rem → saved.length = 6 ∧
          evalWithAnswerFn h (bgsVerifyLayerM gd.pos.toNat layer openOwner targetLeaf cw
            (rNext.map fun rs => rs.getD (targetLeaf + 32 * (openOwner % 4)) 0) saved) =
            (evalWithAnswerFn h (bgsOwnerTreeM skSeed gd.pos.toNat layer openOwner rNext none none)).1) →
        let res := evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed gd.pos.toNat layer rNext openOwner targetLeaf cw nOwn rem roots saved)
        res.1 = (List.range nOwn).map (fun owner =>
          (evalWithAnswerFn h (bgsOwnerTreeM skSeed gd.pos.toNat layer owner rNext none none)).1) ∧
        res.2.length = 6 ∧
        evalWithAnswerFn h (bgsVerifyLayerM gd.pos.toNat layer openOwner targetLeaf cw
          (rNext.map fun rs => rs.getD (targetLeaf + 32 * (openOwner % 4)) 0) res.2) =
          (evalWithAnswerFn h (bgsOwnerTreeM skSeed gd.pos.toNat layer openOwner rNext none none)).1 := by
      intro rem
      induction rem with
      | zero =>
        intro roots saved _ hlen hroots hsaved
        simp only [bgsBuildLayerOwnersM, evalWithAnswerFn_pure, Nat.sub_zero] at hlen hsaved ⊢
        refine ⟨?_, (hsaved ho).1, (hsaved ho).2⟩
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 hi2
          have hilt : i < roots.length := by simpa using hi1
          have hg := hroots i hilt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1] at hg
          simpa using hg
      | succ rem ih =>
        intro roots saved hrem hlen hroots hsaved
        unfold bgsBuildLayerOwnersM
        simp only [evalWithAnswerFn_bind]
        set own := nOwn - (rem + 1)
        have hspec := evalWithAnswerFn_bgsOwnerTreeM_spec h skSeed gd.pos.toNat layer own rNext
          (if own = openOwner then some targetLeaf else none)
          (if own = openOwner then some cw else none)
          (by split_ifs; exact hcw; trivial)
        apply ih _ _ (by omega) (by simp [hlen]; omega)
        · intro i hi
          rw [List.reverse_cons]
          by_cases hlt : i < roots.length
          · rw [getD_append_left _ _ _ _ (by simpa using hlt)]
            exact hroots i hlt
          · have hiEq : i = own := by simp only [List.length_cons] at hi; omega
            rw [getD_append_right _ _ _ _ (by simp; omega)]
            have hsub0 : i - roots.reverse.length = 0 := by simp [hlen, own]; omega
            rw [hsub0, List.getD_cons_zero, hiEq, hspec.1]
        · intro hlt
          by_cases heq : own = openOwner
          · simp only [heq, ↓reduceIte]
            have hspec' := evalWithAnswerFn_bgsOwnerTreeM_spec h skSeed gd.pos.toNat layer openOwner rNext
              (some targetLeaf) (some cw) hcw
            obtain ⟨hl6, hv⟩ := hspec'.2 targetLeaf cw rfl rfl htl
            exact ⟨hl6, hv.trans hspec'.1⟩
          · simp only [heq, ↓reduceIte]
            exact hsaved (by omega)
    have h0 := hinv nOwn [] [] le_rfl (by simp) (by intro _ hi; simp at hi) (by intro h'; omega)
    refine ⟨h0.1, h0.2.1, ?_⟩
    rw [h0.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact ho)]
    simpa using h0.2.2
  -- Induction over the 9 BGS layers `rem = 9` down to `0`
  have hlayers : ∀ rem rNext accSig, rem ≤ BGS_R →
      accSig.length = (BGS_R - rem) * 6 →
      (rem = BGS_R → rNext = none) →
      (∀ (hremLt : rem < BGS_R), rNext = some (canonBgsLayerRoots h skSeed gd.pos.toNat (BGS_R - 1 - rem))) →
      let res := evalWithAnswerFn h (bgsSignLayersM skSeed gd rem rNext accSig)
      res.1 = canonBgsLayerRoots h skSeed gd.pos.toNat 8 ∧
      res.2.length = 54 ∧
      (∀ i < accSig.length, res.2.getD i 0 = accSig.getD i 0) ∧
      ((∀ i < accSig.length, i % 6 < 5 → InChain (accSig.getD i 0)) →
        ∀ i < 54, i % 6 < 5 → InChain (res.2.getD i 0)) ∧
      ((∀ i < accSig.length, InStep1 (accSig.getD i 0)) →
        ∀ i < 54, InStep1 (res.2.getD i 0)) ∧
      (∀ (nodes : Fin TOTAL_NODES → Node) (childOpt : Option (BitVec 256)),
        (∀ k : Fin TOTAL_NODES, k.val < 54 → nodes k = res.2.getD k.val 0) →
        (rem = BGS_R → childOpt = none) →
        (∀ (hremLt : rem < BGS_R),
          childOpt = some ((canonBgsLayerRoots h skSeed gd.pos.toNat (BGS_R - 1 - rem)).getD
            (openOwnerNat gd rem) 0)) →
        evalWithAnswerFn h (bgsVerifyLayersM gd nodes rem childOpt) =
          (canonBgsLayerRoots h skSeed gd.pos.toNat 8).getD gd.uIdx.val 0) := by
    intro rem
    induction rem with
    | zero =>
      intro rNext accSig _ hlen _ hrSome
      have h8 : BGS_R - 1 - 0 = 8 := by decide
      have hr8 := hrSome (by decide)
      rw [h8] at hr8
      unfold bgsSignLayersM
      simp only [evalWithAnswerFn_pure, hr8, Option.getD_some]
      refine ⟨trivial, by simpa [BGS_R] using hlen, fun _ _ => trivial,
        fun hacc i hi hi6 => hacc i (by simp [BGS_R] at hlen; omega) hi6,
        fun hacc i hi => hacc i (by simp [BGS_R] at hlen; omega), fun nodes childOpt _ _ hch => ?_⟩
      have hch0 := hch (by decide)
      rw [h8] at hch0
      simp only [bgsVerifyLayersM, evalWithAnswerFn_pure, hch0, Option.getD_some]
      rfl
    | succ rem ih =>
      intro rNext accSig hrem hlen hrTop hrSome
      unfold bgsSignLayersM
      dsimp only
      have hsLt : rem < BGS_R := by omega
      set openOwner := openOwnerNat gd rem
      set targetLeaf := (gd.leaves ⟨rem, hsLt⟩).val
      set cw := layerCw gd rem
      have hoLt : openOwner < bgsLayerOwners rem := by
        dsimp only [openOwner]
        cases rem with
        | zero => simpa [openOwnerNat, bgsLayerOwners] using gd.uIdx.isLt
        | succ rem' => simpa [bgsLayerOwners] using openOwnerNat_lt gd (rem' + 1)
      have htlLt : targetLeaf < BGS_T := (gd.leaves ⟨rem, hsLt⟩).isLt
      simp only [hsLt, ↓reduceDIte]
      rw [evalWithAnswerFn_bind]
      have hb := hbuild rem rNext openOwner targetLeaf cw (bgsLayerOwners rem) (validBgsCw_layerCw gd rem) hoLt htlLt
      generalize hbEq : evalWithAnswerFn h
        (bgsBuildLayerOwnersM skSeed gd.pos.toNat rem rNext openOwner targetLeaf cw
          (bgsLayerOwners rem) (bgsLayerOwners rem) [] []) = bRes at hb ⊢
      rcases bRes with ⟨roots, layerSaved⟩
      obtain ⟨hrootsEq, hsavedLen, hverLayer⟩ := hb
      dsimp only at hrootsEq hsavedLen hverLayer
      have hrootsCanon : roots = canonBgsLayerRoots h skSeed gd.pos.toNat (BGS_R - 1 - rem) := by
        rw [hrootsEq]
        by_cases htop : rem + 1 = BGS_R
        · have hrem8 : rem = 8 := by unfold BGS_R at htop; omega
          have hrNone : rNext = none := hrTop htop
          subst hrem8 hrNone
          rfl
        · have hremLt : rem + 1 < BGS_R := by omega
          have hrPrev := hrSome hremLt
          have hsub : BGS_R - 1 - rem = (BGS_R - 1 - (rem + 1)) + 1 := by unfold BGS_R at hrem hremLt ⊢; omega
          have h8sub : 8 - ((BGS_R - 1 - (rem + 1)) + 1) = rem := by unfold BGS_R at hrem hremLt ⊢; omega
          rw [hsub, canonBgsLayerRoots, h8sub, hrPrev]
      have hih := ih (some roots) (accSig ++ layerSaved) (by omega)
        (by rw [List.length_append, hlen, hsavedLen]; omega)
        (by intro hcon; omega)
        (by intro _; rw [hrootsCanon])
      have hSav : SavedOK layerSaved := by
        have := savedOK_bgsBuildLayerOwnersM h skSeed gd.pos.toNat rem rNext openOwner targetLeaf cw
          (bgsLayerOwners rem) (validBgsCw_layerCw gd rem) (bgsLayerOwners rem) [] [] savedOK_nil
        rw [hbEq] at this; exact this
      refine ⟨hih.1, hih.2.1, fun i hi => ?_, fun hacc => hih.2.2.2.1 (fun i hi hi6 => ?_),
        fun hacc => hih.2.2.2.2.1 (fun i hi => ?_), fun nodes childOpt hnodes hcTop hcSome => ?_⟩
      · rw [hih.2.2.1 i (by rw [List.length_append]; omega), getD_append_left _ _ i 0 hi]
      · by_cases hia : i < accSig.length
        · rw [getD_append_left _ _ i 0 hia]; exact hacc i hia hi6
        · rw [List.length_append, hsavedLen] at hi
          rw [getD_append_right _ _ i 0 (by omega)]
          apply hSav.1
          rw [hsavedLen]
          unfold BGS_R at hlen
          omega
      · by_cases hia : i < accSig.length
        · rw [getD_append_left _ _ i 0 hia]; exact hacc i hia
        · rw [List.length_append, hsavedLen] at hi
          rw [getD_append_right _ _ i 0 (by omega)]
          apply hSav.2
          rw [hsavedLen]
          omega
      · unfold bgsVerifyLayersM
        dsimp only
        rw [evalWithAnswerFn_bind]
        have hslice : sliceNodes nodes (bgsLayerSigBase rem) (BGS_L + 1) = layerSaved := by
          apply sliceNodes_eq nodes (bgsLayerSigBase rem) (BGS_L + 1) layerSaved
            (by simpa [BGS_L] using hsavedLen)
            (by unfold bgsLayerSigBase BGS_R BGS_L TOTAL_NODES; omega)
          intro i hi
          have hbase : bgsLayerSigBase rem = accSig.length := by
            rw [hlen]; unfold bgsLayerSigBase BGS_R BGS_L; omega
          have hlt54 : bgsLayerSigBase rem + i < 54 := by
            unfold BGS_L at hi; unfold bgsLayerSigBase BGS_R BGS_L; omega
          have hn := hnodes ⟨bgsLayerSigBase rem + i, by unfold TOTAL_NODES; omega⟩ hlt54
          dsimp only at hn
          rw [hn, hih.2.2.1 (bgsLayerSigBase rem + i) (by rw [List.length_append, hbase, hsavedLen]; unfold BGS_L at hi; omega)]
          rw [getD_append_right accSig layerSaved (bgsLayerSigBase rem + i) 0 (by omega)]
          rw [show bgsLayerSigBase rem + i - accSig.length = i by omega]
        have hchEq : childOpt = rNext.map (fun rs => rs.getD (targetLeaf + 32 * (openOwner % 4)) 0) := by
          by_cases htop : rem + 1 = BGS_R
          · rw [hcTop htop, hrTop htop]; rfl
          · have hremLt : rem + 1 < BGS_R := by omega
            rw [hcSome hremLt, hrSome hremLt]
            simp only [Option.map_some, openOwnerNat, hsLt, ↓reduceDIte, targetLeaf, openOwner]
        have hleafEq : (if hsLt : rem < BGS_R then (gd.leaves ⟨rem, hsLt⟩).val else 0) = targetLeaf := by
          simp [hsLt, targetLeaf]
        rw [hleafEq, hslice, hchEq, hverLayer, hrootsCanon]
        apply hih.2.2.2.2.2 nodes _ hnodes (by intro hcon; omega)
        intro _
        rfl
  unfold bgsSignFtsM bgsVerifyFtsM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  have hL := hlayers BGS_R none [] le_rfl (by simp) (fun _ => rfl) (fun h => by omega)
  set lRes := evalWithAnswerFn h (bgsSignLayersM skSeed gd BGS_R none [])
  have hlen16 : lRes.1.length = 2 ^ (BGS_U - 1 + 1) := by
    have := length_bgsSignLayersM_fst h skSeed gd BGS_R none [] (by decide)
    simpa [BGS_O, BGS_U] using this
  have huLt : gd.uIdx.val < 2 ^ (BGS_U - 1 + 1) := by simpa [BGS_U, BGS_O] using gd.uIdx.isLt
  have hM := evalWithAnswerFn_bgsMerkleReduceM_spec h gd.pos.toNat (BGS_U - 1) 0 gd.uIdx.val lRes.1 [] hlen16 huLt
  set mRes := evalWithAnswerFn h (bgsMerkleReduceM gd.pos.toNat (BGS_U - 1) 0 gd.uIdx.val lRes.1 [])
  have hlenM : mRes.2.length = 3 := by have := hM.2.2.1; simpa [BGS_U] using this
  have hidx2 : gd.uIdx.val / 2 ^ (BGS_U - 1) < 2 := by
    have h16 : gd.uIdx.val < 16 := gd.uIdx.isLt
    rw [show (2 : Nat) ^ (BGS_U - 1) = 8 from rfl]; omega
  set idx2 := gd.uIdx.val / 2 ^ (BGS_U - 1)
  have hLlen : lRes.2.length = 54 := hL.2.1
  refine ⟨?_, ?_, fun i hi hi6 => ?_, fun i hi => ?_, fun i h54 h58 => ?_, fun nodes hnodes => ?_⟩
  · unfold canonForestChildren canonForestTop; rw [hM.1, hL.1]
  · simp only [List.length_append, hLlen, hlenM, List.length_singleton]; decide
  · rw [List.append_assoc, getD_append_left lRes.2 _ i 0 (by rw [hLlen]; exact hi)]
    exact hL.2.2.2.1 (fun j hj => absurd hj (by simp)) i hi hi6
  · rw [List.append_assoc, getD_append_left lRes.2 _ i 0 (by rw [hLlen]; exact hi)]
    exact hL.2.2.2.2.1 (fun j hj => absurd hj (by simp)) i hi
  · rw [List.append_assoc, getD_append_right lRes.2 _ i 0 (by rw [hLlen]; exact h54)]
    rw [hLlen]
    by_cases h57 : i < 57
    · rw [getD_append_left _ _ _ 0 (by rw [hlenM]; omega)]
      have hmem : mRes.2.getD (i - 54) 0 ∈ mRes.2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenM]; omega)]
        exact List.getElem_mem _
      exact inMerkle_bgsMerkleReduceM_auth h _ _ _ _ _ [] (fun _ hx => absurd hx (by simp)) _ hmem
    · rw [getD_append_right _ _ _ 0 (by rw [hlenM]; omega), hlenM, show i - 54 - 3 = 0 by omega]
      exact inMerkle_merkleNodeOf _
  · have hnodes54 : ∀ k : Fin TOTAL_NODES, k.val < 54 → nodes k = lRes.2.getD k.val 0 := by
      intro k hk
      rw [hnodes k (by unfold FTS_NODES; omega), List.append_assoc]
      exact getD_append_left lRes.2 _ k.val 0 (by rw [hLlen]; exact hk)
    have hlayersVer := hL.2.2.2.2.2 nodes none hnodes54 (fun _ => rfl) (fun h => by omega)
    rw [hlayersVer, ← hL.1]
    have huAuth : sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U =
        mRes.2 ++ [merkleNodeOf (mRes.1.getD (idx2 ^^^ 1) 0)] := by
      apply sliceNodes_eq nodes BGS_OTREE_SIG_BASE BGS_U _ (by simp [hlenM, BGS_U]) (by decide)
      intro i hi
      have hn := hnodes ⟨BGS_OTREE_SIG_BASE + i, by unfold BGS_U at hi; unfold BGS_OTREE_SIG_BASE TOTAL_NODES; omega⟩
        (by dsimp only; unfold BGS_U at hi; unfold BGS_OTREE_SIG_BASE FTS_NODES; omega)
      dsimp only at hn
      rw [hn, List.append_assoc, getD_append_right lRes.2 _ (BGS_OTREE_SIG_BASE + i) 0
        (by rw [hLlen]; unfold BGS_OTREE_SIG_BASE; omega)]
      rw [show BGS_OTREE_SIG_BASE + i - lRes.2.length = i by rw [hLlen]; unfold BGS_OTREE_SIG_BASE; omega]
    rw [huAuth]
    have htake : (mRes.2 ++ [merkleNodeOf (mRes.1.getD (idx2 ^^^ 1) 0)]).take (BGS_U - 1) = mRes.2 := by
      rw [List.take_append_of_le_length (by rw [hlenM]; decide), List.take_of_length_le (by rw [hlenM]; decide)]
    have hsib : (mRes.2 ++ [merkleNodeOf (mRes.1.getD (idx2 ^^^ 1) 0)]).getD (BGS_U - 1) 0 =
        merkleNodeOf (mRes.1.getD (idx2 ^^^ 1) 0) := by
      rw [getD_append_right _ _ _ 0 (by rw [hlenM]; decide), hlenM]; rfl
    rw [htake, hsib]
    have hclimb := hM.2.2.2.2
    simp only [List.length_nil, List.drop_zero] at hclimb
    rw [hclimb]
    unfold mergedChildren
    have hc : idx2 = 0 ∨ idx2 = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hidx2)
    rcases hc with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp

/-! ### HT Functional Correctness (`leafM`, `treehashM`, `honest_correct`) -/

private theorem evalWithAnswerFn_authClimbM_append (h : Hash) (layer tree : Nat) :
    ∀ auth1 auth2 lvl nidx cur,
      evalWithAnswerFn h (authClimbM layer tree lvl nidx (auth1 ++ auth2) cur) =
        evalWithAnswerFn h (authClimbM layer tree (lvl + auth1.length) (nidx / 2 ^ auth1.length)
          auth2 (evalWithAnswerFn h (authClimbM layer tree lvl nidx auth1 cur))) := by
  intro auth1
  induction auth1 with
  | nil => intro auth2 lvl nidx cur; simp [authClimbM]
  | cons sib rest ih =>
    intro auth2 lvl nidx cur
    simp only [List.cons_append, authClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, List.length_cons]
    rw [ih auth2 (lvl + 1) (nidx / 2)]
    rw [show lvl + 1 + rest.length = lvl + (rest.length + 1) by omega]
    rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ rest.length = 2 ^ (rest.length + 1) by rw [pow_succ]; ring]

private theorem evalWithAnswerFn_goChains_append (h : Hash) (layer tree leaf maxStep : Nat)
    (vf : Nat → Nat) :
    ∀ cs1 cs2 ci acc,
      evalWithAnswerFn h (verifyLeafM.goChains layer tree leaf vf maxStep ci (cs1 ++ cs2) acc) =
        evalWithAnswerFn h (verifyLeafM.goChains layer tree leaf vf maxStep (ci + cs1.length) cs2
          ((evalWithAnswerFn h (verifyLeafM.goChains layer tree leaf vf maxStep ci cs1 acc)).reverse)) := by
  intro cs1
  induction cs1 with
  | nil => intro cs2 ci acc; simp [verifyLeafM.goChains]
  | cons nd rest ih =>
    intro cs2 ci acc
    simp only [List.cons_append, verifyLeafM.goChains, evalWithAnswerFn_bind, List.length_cons]
    rw [ih cs2 (ci + 1), show ci + 1 + rest.length = ci + (rest.length + 1) by omega]

/-! #### FRAC range invariants of the saved HT chain nodes -/

theorem inChain_chainM_pos (h : Hash) (layer tree leaf chain : Nat) :
    ∀ steps start nd, 1 ≤ start → InChain nd →
      InChain (evalWithAnswerFn h (chainM layer tree leaf chain start steps nd)) := by
  intro steps
  induction steps with
  | zero => intro start nd _ hnd; simpa [chainM] using hnd
  | succ steps ih =>
    intro start nd hs _
    simp only [chainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    apply ih (start + 1) _ (by omega)
    simp only [chainRed, show start ≠ 0 by omega, ↓reduceIte]
    exact inChain_chainNodeOf _

/-- A chain started at step `0` is chain-range after `n ≠ 1` steps (`n = 1` is the step-1 node). -/
theorem inChain_chainM_zero (h : Hash) (layer tree leaf chain n : Nat) (hn : n ≠ 1) (nd : Node)
    (hnd : InChain nd) : InChain (evalWithAnswerFn h (chainM layer tree leaf chain 0 n nd)) := by
  rcases n with _ | _ | k
  · simpa [chainM] using hnd
  · exact absurd rfl hn
  · simp only [chainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    exact inChain_chainM_pos h layer tree leaf chain k 2 _ (by omega)
      (by simp only [chainRed, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]; exact inChain_chainNodeOf _)

/-- Every chain value is step-1-range (seed, step-1 node or chain node). -/
theorem inStep1_chainM (h : Hash) (layer tree leaf chain : Nat) :
    ∀ steps start nd, InStep1 nd → InStep1 (evalWithAnswerFn h (chainM layer tree leaf chain start steps nd)) := by
  intro steps
  induction steps with
  | zero => intro start nd hnd; simpa [chainM] using hnd
  | succ steps ih =>
    intro start nd _
    simp only [chainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    apply ih
    unfold chainRed; split_ifs
    · exact inStep1_step1NodeOf _
    · exact inStep1_of_inChain (inChain_chainNodeOf _)

private theorem rev_cons_getD {m : Node} {xs : List Node} {i : Nat} :
    (m :: xs).reverse.getD i 0 = if i < xs.length then xs.reverse.getD i 0 else if i = xs.length then m else 0 := by
  rw [List.reverse_cons]
  split_ifs with h1 h2
  · exact getD_append_left _ _ _ _ (by simpa using h1)
  · rw [getD_append_right _ _ _ _ (by simp; omega)]; simp [h2]
  · rw [getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_reverse]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

private theorem inMerkle_append_merkleNodeOf {xs : List Node}
    (hx : ∀ i < xs.length, InMerkle (xs.getD i 0)) (a : BitVec 256) :
    ∀ i < (xs ++ [merkleNodeOf a]).length, InMerkle ((xs ++ [merkleNodeOf a]).getD i 0) := by
  intro i hi
  by_cases hil : i < xs.length
  · rw [getD_append_left _ _ _ _ hil]; exact hx i hil
  · simp only [List.length_append, List.length_singleton] at hi
    rw [getD_append_right _ _ _ _ (by omega), show i - xs.length = 0 by omega]
    exact inMerkle_merkleNodeOf a

theorem evalWithAnswerFn_leafM_spec (h : Hash) (skSeed : BitVec 128)
    (layer tree leaf : Nat) (saveV : Option (Nat → Nat)) (hsv : validSaveV layer saveV) :
    let res := evalWithAnswerFn h (leafM skSeed layer tree leaf saveV)
    res.1 = (evalWithAnswerFn h (leafM skSeed layer tree leaf none)).1 ∧
    (∀ vf, saveV = some vf →
      res.2.length = htL layer ∧
      evalWithAnswerFn h (verifyLeafM layer tree leaf vf res.2) = res.1 ∧
      (∀ ci < htL layer, vf ci ≠ htW layer - 2 → InChain (res.2.getD ci 0)) ∧
      (∀ ci < htL layer, InStep1 (res.2.getD ci 0))) := by
  set L := htL layer
  set maxStep := htW layer - 1
  have hsplit : ∀ (vf : Nat → Nat) ci s, ci < L → vf ci ≤ maxStep →
      let mid := evalWithAnswerFn h (chainM layer tree leaf ci 0 (maxStep - vf ci) s)
      let e := evalWithAnswerFn h (chainM layer tree leaf ci (maxStep - vf ci) (vf ci) mid)
      e = evalWithAnswerFn h (chainM layer tree leaf ci 0 maxStep s) := by
    intro vf ci s _ hvle
    have hadd := congrArg (evalWithAnswerFn h) (chainM_add layer tree leaf ci (maxStep - vf ci) (vf ci) 0 s)
    rw [evalWithAnswerFn_bind, Nat.zero_add, show maxStep - vf ci + vf ci = maxStep by omega] at hadd
    exact hadd
  have hgo : ∀ rem pair ends endsN saved,
      ends = endsN →
      2 * pair ≤ L → L ≤ 2 * (pair + rem) → 2 * (pair + rem) ≤ L + 1 →
      (∀ vf, saveV = some vf →
        saved.length = 2 * pair ∧
        evalWithAnswerFn h (verifyLeafM.goChains layer tree leaf vf maxStep 0 saved.reverse []) = ends.reverse ∧
        (∀ i < saved.length, vf i ≠ maxStep - 1 → InChain (saved.reverse.getD i 0)) ∧
        (∀ i < saved.length, InStep1 (saved.reverse.getD i 0))) →
      let r1 := evalWithAnswerFn h (leafM.goPairs skSeed layer tree leaf saveV L maxStep pair rem ends saved)
      let r0 := evalWithAnswerFn h (leafM.goPairs skSeed layer tree leaf none L maxStep pair rem endsN [])
      r1.1 = r0.1 ∧
      (∀ vf, saveV = some vf →
        r1.2.length = L ∧
        evalWithAnswerFn h (verifyLeafM.goChains layer tree leaf vf maxStep 0 r1.2 []) = r1.1 ∧
        (∀ i < L, vf i ≠ maxStep - 1 → InChain (r1.2.getD i 0)) ∧
        (∀ i < L, InStep1 (r1.2.getD i 0))) := by
    intro rem
    induction rem with
    | zero =>
      intro pair ends endsN saved heq h1 h2 _ hinv
      simp only [leafM.goPairs, evalWithAnswerFn_pure, heq, true_and]
      intro vf hvf
      obtain ⟨hlen, hch, hrng, hrng1⟩ := hinv vf hvf
      have hp : 2 * pair = L := by omega
      exact ⟨by simp [hlen, hp], by rw [hch, heq], fun i hi hv => hrng i (by omega) hv,
        fun i hi => hrng1 i (by omega)⟩
    | succ rem ih =>
      intro pair ends endsN saved heq h1 h2 h3 hinv
      unfold leafM.goPairs
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      set ans := h (wirePrfHt layer tree leaf pair skSeed)
      set s0 := seedNode (ans.extractLsb' 0 128)
      set s1 := seedNode (ans.extractLsb' 128 128)
      cases saveV with
      | none =>
        simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        by_cases hci1 : 2 * pair + 1 < L
        · simp only [hci1, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
          exact ih (pair + 1) _ _ _ (by simp [heq]) (by omega) (by omega) (by omega) (fun _ hc => by cases hc)
        · simp only [hci1, ↓reduceIte]
          have hrem0 : rem = 0 := by omega
          subst hrem0
          simp [leafM.goPairs, heq]
      | some vf =>
        simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        have he0 : evalWithAnswerFn h (chainM layer tree leaf (2 * pair) (maxStep - vf (2 * pair)) (vf (2 * pair))
            (evalWithAnswerFn h (chainM layer tree leaf (2 * pair) 0 (maxStep - vf (2 * pair)) s0))) =
            evalWithAnswerFn h (chainM layer tree leaf (2 * pair) 0 maxStep s0) :=
          hsplit vf (2 * pair) s0 (by omega) (hsv (2 * pair) (by omega))
        set mid0 := evalWithAnswerFn h (chainM layer tree leaf (2 * pair) 0 (maxStep - vf (2 * pair)) s0)
        set e0 := evalWithAnswerFn h (chainM layer tree leaf (2 * pair) 0 maxStep s0)
        rw [he0]
        obtain ⟨hlen, hch, hrng, hrng1⟩ := hinv vf rfl
        have hmid0 : vf (2 * pair) ≠ maxStep - 1 → InChain mid0 := fun hv =>
          inChain_chainM_zero h _ _ _ _ _
            (by have := hsv (2 * pair) (by omega); have hms : maxStep = htW layer - 1 := rfl; omega) _
            (inChain_seedNode _)
        have hmid0' : InStep1 mid0 := inStep1_chainM h _ _ _ _ _ _ _ (inStep1_seedNode _)
        have hch1 : evalWithAnswerFn h (verifyLeafM.goChains layer tree leaf vf maxStep 0 (mid0 :: saved).reverse []) =
            (e0 :: ends).reverse := by
          rw [List.reverse_cons, evalWithAnswerFn_goChains_append, hch, List.length_reverse, hlen]
          simp only [Nat.zero_add, verifyLeafM.goChains, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
            List.reverse_cons, List.reverse_reverse, he0]
        by_cases hci1 : 2 * pair + 1 < L
        · simp only [hci1, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
          have he1 : evalWithAnswerFn h (chainM layer tree leaf (2 * pair + 1) (maxStep - vf (2 * pair + 1)) (vf (2 * pair + 1))
              (evalWithAnswerFn h (chainM layer tree leaf (2 * pair + 1) 0 (maxStep - vf (2 * pair + 1)) s1))) =
              evalWithAnswerFn h (chainM layer tree leaf (2 * pair + 1) 0 maxStep s1) :=
            hsplit vf (2 * pair + 1) s1 hci1 (hsv (2 * pair + 1) hci1)
          set mid1 := evalWithAnswerFn h (chainM layer tree leaf (2 * pair + 1) 0 (maxStep - vf (2 * pair + 1)) s1)
          set e1 := evalWithAnswerFn h (chainM layer tree leaf (2 * pair + 1) 0 maxStep s1)
          rw [he1]
          have hmid1 : vf (2 * pair + 1) ≠ maxStep - 1 → InChain mid1 := fun hv =>
            inChain_chainM_zero h _ _ _ _ _
              (by have := hsv (2 * pair + 1) hci1; have hms : maxStep = htW layer - 1 := rfl; omega) _
              (inChain_seedNode _)
          have hmid1' : InStep1 mid1 := inStep1_chainM h _ _ _ _ _ _ _ (inStep1_seedNode _)
          have hch2 : evalWithAnswerFn h (verifyLeafM.goChains layer tree leaf vf maxStep 0 (mid1 :: mid0 :: saved).reverse []) =
              (e1 :: e0 :: ends).reverse := by
            rw [List.reverse_cons, evalWithAnswerFn_goChains_append, hch1, List.length_reverse, List.length_cons, hlen]
            simp only [Nat.zero_add, verifyLeafM.goChains, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
              List.reverse_cons, List.reverse_reverse, he1]
          exact ih (pair + 1) _ _ _ (by simp [heq]) (by omega) (by omega) (by omega) (fun vf' hvf' => by
            injection hvf' with hEq; subst hEq
            refine ⟨by simp [hlen]; omega, hch2, fun i hi hv => ?_, fun i hi => ?_⟩
            · rw [rev_cons_getD]
              simp only [List.length_cons] at hi
              split_ifs with hA hB
              · rw [rev_cons_getD]
                split_ifs with hC hD
                · exact hrng i hC hv
                · subst hD; rw [hlen] at hv; exact hmid0 hv
                · simp only [List.length_cons] at hA; omega
              · rw [hB] at hv; simp only [List.length_cons, hlen] at hv; exact hmid1 hv
              · simp only [List.length_cons] at hA hB; omega
            · rw [rev_cons_getD]
              simp only [List.length_cons] at hi
              split_ifs with hA hB
              · rw [rev_cons_getD]
                split_ifs with hC hD
                · exact hrng1 i hC
                · exact hmid0'
                · simp only [List.length_cons] at hA; omega
              · exact hmid1'
              · simp only [List.length_cons] at hA hB; omega)
        · simp only [hci1, ↓reduceIte]
          have hrem0 : rem = 0 := by omega
          subst hrem0
          have hL : 2 * pair + 1 = L := by omega
          simp only [leafM.goPairs, evalWithAnswerFn_pure, heq, true_and]
          intro vf' hvf'
          injection hvf' with hEq; subst hEq
          refine ⟨by simp [hlen, hL], by rw [hch1, heq], fun i hi hv => ?_, fun i hi => ?_⟩
          · rw [rev_cons_getD]
            split_ifs with hA hB
            · exact hrng i hA hv
            · subst hB; rw [hlen] at hv; exact hmid0 hv
            · omega
          · rw [rev_cons_getD]
            split_ifs with hA hB
            · exact hrng1 i hA
            · exact hmid0'
            · omega
  have hres := hgo ((L + 1) / 2) 0 [] [] [] rfl (by omega) (by omega) (by omega)
    (fun vf _ => ⟨rfl, by simp [verifyLeafM.goChains], fun i hi => absurd hi (by simp),
      fun i hi => absurd hi (by simp)⟩)
  unfold leafM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  constructor
  · rw [hres.1]
  · intro vf hvf
    obtain ⟨hlen, hch, hrng, hrng1⟩ := hres.2 vf hvf
    refine ⟨hlen, ?_, fun ci hci hv => hrng ci hci (by have hms : maxStep = htW layer - 1 := rfl; omega), hrng1⟩
    unfold verifyLeafM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    rw [hch]

/-- The `skip_top` leaf saves exactly the chains `leafM` saves. -/
theorem evalWithAnswerFn_leafSkipM (h : Hash) (skSeed : BitVec 128) (layer tree leaf : Nat)
    (vf : Nat → Nat) :
    evalWithAnswerFn h (leafSkipM skSeed layer tree leaf vf) =
      (evalWithAnswerFn h (leafM skSeed layer tree leaf (some vf))).2 := by
  set L := htL layer
  set maxStep := htW layer - 1
  have hgo : ∀ rem pair ends saved,
      evalWithAnswerFn h (leafSkipM.goPairs skSeed layer tree leaf vf L maxStep pair rem saved) =
        (evalWithAnswerFn h (leafM.goPairs skSeed layer tree leaf (some vf) L maxStep pair rem ends saved)).2 := by
    intro rem
    induction rem with
    | zero => intro pair ends saved; simp [leafSkipM.goPairs, leafM.goPairs]
    | succ rem ih =>
      intro pair ends saved
      unfold leafSkipM.goPairs leafM.goPairs
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, chainWithSave, evalWithAnswerFn_pure]
      split_ifs
      · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]; exact ih _ _ _
      · exact ih _ _ _
  unfold leafSkipM leafM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  exact hgo _ _ _ _

theorem evalWithAnswerFn_treehashM_spec (h : Hash) (skSeed : BitVec 128)
    (layer tree : Nat) (targetLeaf : Option Nat) (saveV : Option (Nat → Nat))
    (hsv : validSaveV layer saveV) :
    ∀ height base,
      let res := evalWithAnswerFn h (treehashM skSeed layer tree targetLeaf saveV height base)
      res.1 = (evalWithAnswerFn h (treehashM skSeed layer tree none none height base)).1 ∧
      (∀ tl vf, targetLeaf = some tl → saveV = some vf → tl / 2 ^ height = base → tl < htN layer →
        res.2.2.length = htL layer ∧
        res.2.1.length = height ∧
        evalWithAnswerFn h (authClimbM layer tree 0 tl res.2.1
          (evalWithAnswerFn h (verifyLeafM layer tree tl vf res.2.2))) = res.1 ∧
        (∀ ci < htL layer, vf ci ≠ htW layer - 2 → InChain (res.2.2.getD ci 0)) ∧
        (∀ ci < htL layer, InStep1 (res.2.2.getD ci 0)) ∧
        (∀ i < res.2.1.length, InMerkle (res.2.1.getD i 0))) := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold treehashM
    by_cases hb : base < htN layer
    · simp only [hb, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      have hsv' : validSaveV layer (match targetLeaf with | some tl => if tl = base then saveV else none | none => none) := by
        cases targetLeaf with
        | none => trivial
        | some tl =>
          by_cases heq : tl = base
          · simp only [heq, ↓reduceIte]; exact hsv
          · simp only [heq, ↓reduceIte]; trivial
      have hlf := evalWithAnswerFn_leafM_spec h skSeed layer tree base _ hsv'
      refine ⟨hlf.1, fun tl vf htl hvf hdiv _ => ?_⟩
      subst htl hvf
      simp only [pow_zero, Nat.div_one] at hdiv
      subst hdiv
      simp only [↓reduceIte] at hlf ⊢
      obtain ⟨hlen, hv, hrng, hrng1⟩ := hlf.2 vf rfl
      refine ⟨hlen, rfl, ?_, hrng, hrng1, fun i hi => absurd hi (by simp)⟩
      simp only [authClimbM, evalWithAnswerFn_pure]; exact hv
    · simp only [hb, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      refine ⟨trivial, fun tl vf _ _ hdiv htlN => ?_⟩
      simp only [pow_zero, Nat.div_one] at hdiv
      omega
  | succ height ih =>
    intro base
    unfold treehashM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have ihL := ih (2 * base)
    have ihR := ih (2 * base + 1)
    set resL := evalWithAnswerFn h (treehashM skSeed layer tree targetLeaf saveV height (2 * base))
    set resR := evalWithAnswerFn h (treehashM skSeed layer tree targetLeaf saveV height (2 * base + 1))
    set root := h (wireH layer tree base height (merkleNodeOf resL.1) (merkleNodeOf resR.1))
    refine ⟨?_, fun tl vf htl hvf hdiv htlN => ?_⟩
    · cases targetLeaf with
      | none => simp only [evalWithAnswerFn_pure, root]; rw [ihL.1, ihR.1]
      | some tl =>
        dsimp only
        split_ifs <;> (simp only [evalWithAnswerFn_pure, root]; rw [ihL.1, ihR.1])
    · subst htl hvf
      dsimp only
      have hcases : tl / 2 ^ height = 2 * base ∨ tl / 2 ^ height = 2 * base + 1 := by
        have h2 : (tl / 2 ^ height) / 2 = base := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hdiv
        omega
      rcases hcases with hL | hR
      · simp only [hL, ↓reduceIte, evalWithAnswerFn_pure]
        obtain ⟨hsvL, hlenL, hverL, hrngL, hrngL1, hauL⟩ := ihL.2 tl vf rfl rfl hL htlN
        refine ⟨hsvL, by simp [hlenL], ?_, hrngL, hrngL1, inMerkle_append_merkleNodeOf hauL _⟩
        rw [evalWithAnswerFn_authClimbM_append, hverL, hlenL, Nat.zero_add, hL]
        simp only [authClimbM, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
          evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, root]
      · have hne : ¬ (2 * base + 1 = 2 * base) := by omega
        simp only [hR, hne, ↓reduceIte, evalWithAnswerFn_pure]
        obtain ⟨hsvR, hlenR, hverR, hrngR, hrngR1, hauR⟩ := ihR.2 tl vf rfl rfl hR htlN
        refine ⟨hsvR, by simp [hlenR], ?_, hrngR, hrngR1, inMerkle_append_merkleNodeOf hauR _⟩
        rw [evalWithAnswerFn_authClimbM_append, hverR, hlenR, Nat.zero_add, hR]
        have hmod : (2 * base + 1) % 2 ≠ 0 := by omega
        have hdv : (2 * base + 1) / 2 = base := by omega
        simp only [authClimbM, hmod, ↓reduceIte, hdv,
          evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, root]

/-- Canonical children of a merged tree's (never hashed) root. -/
def canonTreeChildren (h : Hash) (skSeed : BitVec 128) (layer tree : Nat) : Node × Node :=
  (merkleNodeOf (evalWithAnswerFn h (treehashM skSeed layer tree none none (htHeight layer - 1) 0)).1,
   merkleNodeOf (evalWithAnswerFn h (treehashM skSeed layer tree none none (htHeight layer - 1) 1)).1)

theorem evalWithAnswerFn_treeTopM_spec (h : Hash) (skSeed : BitVec 128) (layer tree tl : Nat)
    (vf : Nat → Nat) (hsv : validSaveV layer (some vf)) (hhl : 1 ≤ htHeight layer)
    (htl : tl < 2 ^ htHeight layer) (htlN : tl < htN layer) :
    let res := evalWithAnswerFn h (treeTopM skSeed layer tree (some tl) (some vf))
    res.1 = canonTreeChildren h skSeed layer tree ∧
    res.2.2.length = htL layer ∧
    res.2.1.length = htHeight layer ∧
    mergedChildren (tl / 2 ^ (htHeight layer - 1))
      (evalWithAnswerFn h (authClimbM layer tree 0 tl (res.2.1.take (htHeight layer - 1))
        (evalWithAnswerFn h (verifyLeafM layer tree tl vf res.2.2))))
      (res.2.1.getD (htHeight layer - 1) 0) = res.1 ∧
    (∀ ci < htL layer, vf ci ≠ htW layer - 2 → InChain (res.2.2.getD ci 0)) ∧
    (∀ ci < htL layer, InStep1 (res.2.2.getD ci 0)) ∧
    (∀ i < res.2.1.length, InMerkle (res.2.1.getD i 0)) := by
  unfold treeTopM
  simp only [evalWithAnswerFn_bind]
  set hl := htHeight layer
  have ihL := evalWithAnswerFn_treehashM_spec h skSeed layer tree (some tl) (some vf) hsv (hl - 1) 0
  have ihR := evalWithAnswerFn_treehashM_spec h skSeed layer tree (some tl) (some vf) hsv (hl - 1) 1
  set resL := evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) (hl - 1) 0)
  set resR := evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) (hl - 1) 1)
  have hcanon : (merkleNodeOf resL.1, merkleNodeOf resR.1) = canonTreeChildren h skSeed layer tree := by
    unfold canonTreeChildren; rw [ihL.1, ihR.1]
  have hpow : 2 ^ hl = 2 * 2 ^ (hl - 1) := by rw [← pow_succ']; congr 1; omega
  have hc : tl / 2 ^ (hl - 1) = 0 ∨ tl / 2 ^ (hl - 1) = 1 := by
    have h2 : tl / 2 ^ (hl - 1) < 2 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow]; exact htl)
    exact Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp h2)
  rcases hc with h0 | h1
  · simp only [h0, ↓reduceIte, evalWithAnswerFn_pure]
    obtain ⟨hsvL, hlenL, hverL, hrngL, hrngL1, hauL⟩ := ihL.2 tl vf rfl rfl h0 htlN
    refine ⟨hcanon, hsvL, by simp [hlenL]; omega, ?_, hrngL, hrngL1, inMerkle_append_merkleNodeOf hauL _⟩
    rw [List.take_append_of_le_length (by rw [hlenL]), List.take_of_length_le (by rw [hlenL]),
      getD_append_right _ _ _ 0 (by rw [hlenL]), hlenL, Nat.sub_self, List.getD_cons_zero, hverL]
    simp [mergedChildren]
  · have hne : tl / 2 ^ (hl - 1) ≠ 0 := by rw [h1]; decide
    simp only [hne, ↓reduceIte, evalWithAnswerFn_pure]
    obtain ⟨hsvR, hlenR, hverR, hrngR, hrngR1, hauR⟩ := ihR.2 tl vf rfl rfl h1 htlN
    refine ⟨hcanon, hsvR, by simp [hlenR]; omega, ?_, hrngR, hrngR1, inMerkle_append_merkleNodeOf hauR _⟩
    rw [List.take_append_of_le_length (by rw [hlenR]), List.take_of_length_le (by rw [hlenR]),
      getD_append_right _ _ _ 0 (by rw [hlenR]), hlenR, Nat.sub_self, List.getD_cons_zero, hverR, h1]
    simp [mergedChildren]

/-- The `skip_top` signer tree returns exactly the auth path and saved chains of the full `treehashM`. -/
theorem evalWithAnswerFn_treehashSkipM (h : Hash) (skSeed : BitVec 128) (layer tree tl : Nat)
    (vf : Nat → Nat) (hsv : validSaveV layer (some vf)) :
    ∀ height base, tl / 2 ^ height = base → tl < htN layer →
      evalWithAnswerFn h (treehashSkipM skSeed layer tree tl vf height base) =
        ((evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) height base)).2.1,
         (evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) height base)).2.2) := by
  intro height
  induction height with
  | zero =>
    intro base hdiv htlN
    simp only [pow_zero, Nat.div_one] at hdiv
    subst hdiv
    unfold treehashSkipM treehashM
    simp only [htlN, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rw [evalWithAnswerFn_leafSkipM]
  | succ height ih =>
    intro base hdiv htlN
    have hcases : tl / 2 ^ height = 2 * base ∨ tl / 2 ^ height = 2 * base + 1 := by
      have h2 : (tl / 2 ^ height) / 2 = base := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hdiv
      omega
    simp only [treehashSkipM, treehashM]
    rcases hcases with hL | hR
    · simp only [hL, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
      rw [ih (2 * base) hL htlN]
      have hR1 := (evalWithAnswerFn_treehashM_spec h skSeed layer tree (some tl) (some vf) hsv height (2 * base + 1)).1
      rw [← hR1]
    · have hne : tl / 2 ^ height ≠ 2 * base := by omega
      simp only [hne, hR, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure,
        show ¬ (2 * base + 1 = 2 * base) by omega]
      rw [ih (2 * base + 1) hR htlN]
      have hL1 := (evalWithAnswerFn_treehashM_spec h skSeed layer tree (some tl) (some vf) hsv height (2 * base)).1
      rw [← hL1]

/-- One signer layer: merged layers hand back the root's children; the top layer (`skip_top`) yields the
    auth path and chains whose verifier climb reaches the full tree's root. -/
theorem evalWithAnswerFn_htLayerSignM_spec (h : Hash) (seed : BitVec 128) (l tree leaf : Nat)
    (vf : Nat → Nat) (hsv : validSaveV l (some vf)) (hl1 : 1 ≤ htHeight l)
    (hleaf : leaf < 2 ^ htHeight l) (hleafN : leaf < htN l) :
    let res := evalWithAnswerFn h (htLayerSignM seed l tree leaf vf)
    res.2.2.length = htL l ∧ res.2.1.length = htHeight l ∧
    (∀ ci < htL l, vf ci ≠ htW l - 2 → InChain (res.2.2.getD ci 0)) ∧
    (∀ ci < htL l, InStep1 (res.2.2.getD ci 0)) ∧
    (∀ i < res.2.1.length, InMerkle (res.2.1.getD i 0)) ∧
    (htMerged l = true → mergedChildren (leaf / 2 ^ (htHeight l - 1))
      (evalWithAnswerFn h (authClimbM l tree 0 leaf (res.2.1.take (htHeight l - 1))
        (evalWithAnswerFn h (verifyLeafM l tree leaf vf res.2.2))))
      (res.2.1.getD (htHeight l - 1) 0) = res.1) ∧
    (htMerged l = false → evalWithAnswerFn h (authClimbM l tree 0 leaf res.2.1
        (evalWithAnswerFn h (verifyLeafM l tree leaf vf res.2.2))) =
      (evalWithAnswerFn h (treehashM seed l tree none none (htHeight l) 0)).1) := by
  unfold htLayerSignM
  by_cases hm : htMerged l = true
  · simp only [hm, ↓reduceIte]
    obtain ⟨_, hlc, hla, hv, hr1, hr2, hr3⟩ := evalWithAnswerFn_treeTopM_spec h seed l tree leaf vf hsv hl1 hleaf hleafN
    exact ⟨hlc, hla, hr1, hr2, hr3, fun _ => hv, fun hf => by simp [hm] at hf⟩
  · have hmf : htMerged l = false := by simpa using hm
    simp only [hmf, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hdiv : leaf / 2 ^ htHeight l = 0 := Nat.div_eq_of_lt hleaf
    rw [evalWithAnswerFn_treehashSkipM h seed l tree leaf vf hsv (htHeight l) 0 hdiv hleafN]
    have hsp := evalWithAnswerFn_treehashM_spec h seed l tree (some leaf) (some vf) hsv (htHeight l) 0
    obtain ⟨hlc, hla, hv, hr1, hr2, hr3⟩ := hsp.2 leaf vf rfl rfl hdiv hleafN
    exact ⟨hlc, hla, hr1, hr2, hr3, fun ht => by simp [hmf] at ht, fun _ => hv.trans hsp.1⟩

/-- Bound on the remaining position bits before HT layer `D_LAYERS - rem` (`pos < 418·2^28`). -/
private theorem xor_one_eq (n : Nat) : n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  have h1 : n ^^^ 1 = (n / 2) * 2 + ((n % 2) ^^^ 1) := by
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero =>
      simp only [Nat.testBit_xor, Nat.testBit_zero, Nat.mul_add_mod_self_right, Nat.testBit_mod_two_pow]
      have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases h2 with h | h <;> simp [h]
    | succ i =>
      have h1tb : (1 : Nat).testBit (i + 1) = false := by rw [Nat.testBit_succ]; simp
      rw [Nat.testBit_xor, h1tb, Bool.xor_false]
      have hlt : (n % 2) ^^^ 1 < 2 := by
        have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases h2 with h | h <;> simp [h]
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.mul_comm (n / 2) 2,
        Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlt, Nat.zero_add]
  rw [h1]
  have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h2 with h | h <;> simp [h] <;> omega

private theorem sib_lt_htN {l leaf : Nat} (hleafN : leaf < htN l) : leaf ^^^ 1 < htN l := by
  rw [xor_one_eq]
  have heven : htN l % 2 = 0 := by
    match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htN]
  split_ifs <;> omega

/-! #### Gate carry: the top table is the canonical top tree; the table-based signer equals the old one -/

/-- Canonical raw answer of node `(k, j)` of the top tree (`layer 3`, `tree 0`). -/
def canonTop (h : Hash) (skSeed : BitVec 128) (k j : Nat) : BitVec 256 :=
  (evalWithAnswerFn h (treehashM skSeed 3 0 none none k j)).1

/-- A table holding the canonical top tree below its root. -/
def TopCanon (h : Hash) (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) : Prop :=
  ∀ k j, k < htHeight 3 → j < 2 ^ (htHeight 3 - k) → tbl k j = canonTop h skSeed k j

theorem evalWithAnswerFn_bind_congr {α β : Type} (h : Hash) {x y : OracleComp HashSpec α}
    {f g : α → OracleComp HashSpec β} (hxy : evalWithAnswerFn h x = evalWithAnswerFn h y)
    (hfg : ∀ a, evalWithAnswerFn h (f a) = evalWithAnswerFn h (g a)) :
    evalWithAnswerFn h (x >>= f) = evalWithAnswerFn h (y >>= g) := by
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, hxy, hfg]

theorem evalWithAnswerFn_bind_congr_fst {α β γ δ : Type} (h : Hash) {x : OracleComp HashSpec (α × β)}
    {y : OracleComp HashSpec (α × γ)} {f : α × β → OracleComp HashSpec δ} {g : α × γ → OracleComp HashSpec δ}
    (hxy : (evalWithAnswerFn h x).1 = (evalWithAnswerFn h y).1)
    (hfg : ∀ a b c, evalWithAnswerFn h (f (a, b)) = evalWithAnswerFn h (g (a, c))) :
    evalWithAnswerFn h (x >>= f) = evalWithAnswerFn h (y >>= g) := by
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind]
  have hh := hfg (evalWithAnswerFn h x).1 (evalWithAnswerFn h x).2 (evalWithAnswerFn h y).2
  have e1 : ((evalWithAnswerFn h x).1, (evalWithAnswerFn h x).2) = evalWithAnswerFn h x := rfl
  have e2 : ((evalWithAnswerFn h x).1, (evalWithAnswerFn h y).2) = evalWithAnswerFn h y := by rw [hxy]
  rw [e1, e2] at hh; exact hh

theorem evalWithAnswerFn_topTblM (h : Hash) (skSeed : BitVec 128) :
    ∀ H base, (evalWithAnswerFn h (topTblM skSeed H base)).1 = canonTop h skSeed H base ∧
      ∀ k j, k ≤ H → j / 2 ^ (H - k) = base →
        (evalWithAnswerFn h (topTblM skSeed H base)).2 k j = canonTop h skSeed k j := by
  intro H
  induction H with
  | zero =>
    intro base
    have hc : (evalWithAnswerFn h (topTblM skSeed 0 base)).1 = canonTop h skSeed 0 base := by
      unfold canonTop topTblM treehashM
      by_cases hb : base < htN 3
      · simp only [hb, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      · simp only [hb, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    refine ⟨hc, fun k j hk hj => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Nat.sub_zero, pow_zero, Nat.div_one] at hj
    subst hj
    rw [← hc]
    unfold topTblM
    by_cases hb : j < htN 3
    · simp only [hb, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    · simp only [hb, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  | succ H ih =>
    intro base
    have ihL := ih (2 * base)
    have ihR := ih (2 * base + 1)
    have hroot : (evalWithAnswerFn h (topTblM skSeed (H + 1) base)).1 = canonTop h skSeed (H + 1) base := by
      unfold canonTop
      conv_lhs => unfold topTblM
      conv_rhs => unfold treehashM
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
      rw [ihL.1, ihR.1]; rfl
    refine ⟨hroot, fun k j hk hj => ?_⟩
    by_cases hkH : k = H + 1
    · subst hkH
      simp only [Nat.sub_self, pow_zero, Nat.div_one] at hj
      subst hj
      rw [← hroot]
      unfold topTblM
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, ↓reduceIte]
    · have hk' : k ≤ H := by omega
      have hcases : j / 2 ^ (H - k) = 2 * base ∨ j / 2 ^ (H - k) = 2 * base + 1 := by
        have h2 : (j / 2 ^ (H - k)) / 2 = base := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ, show H - k + 1 = H + 1 - k by omega]; exact hj
        omega
      unfold topTblM
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, hkH, ↓reduceIte]
      rcases hcases with hL | hR
      · rw [if_pos hL]; exact ihL.2 k j hk' hL
      · rw [if_neg (by omega)]; exact ihR.2 k j hk' hR

theorem topTable_canon (h : Hash) (skSeed : BitVec 128) :
    TopCanon h skSeed (evalWithAnswerFn h (topTableM skSeed)) := by
  intro k j hk hj
  have h8 : htHeight 3 - 1 = 8 := rfl
  have h9 : htHeight 3 = 9 := rfl
  unfold topTableM
  rw [h8]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rw [h9] at hk hj
  have hlt : j / 2 ^ (8 - k) < 2 := by
    apply Nat.div_lt_of_lt_mul; rw [← pow_succ, show 8 - k + 1 = 9 - k by omega]; exact hj
  by_cases h0 : j / 2 ^ (8 - k) = 0
  · rw [if_pos h0]; exact (evalWithAnswerFn_topTblM h skSeed 8 0).2 k j (by omega) h0
  · rw [if_neg h0]
    have h1 : j / 2 ^ (8 - k) = 1 := by
      generalize j / 2 ^ (8 - k) = q at hlt h0 ⊢; omega
    exact (evalWithAnswerFn_topTblM h skSeed 8 1).2 k j (by omega) h1

/-- The `skip_top` tree returns the canonical sibling list and the target leaf's revealed chains. -/
theorem evalWithAnswerFn_treehashSkipM_canon (h : Hash) (skSeed : BitVec 128) (tl : Nat) (vf : Nat → Nat) :
    ∀ H base, tl / 2 ^ H = base →
      evalWithAnswerFn h (treehashSkipM skSeed 3 0 tl vf H base) =
        ((List.range H).map (fun k => merkleNodeOf (canonTop h skSeed k ((tl / 2 ^ k) ^^^ 1))),
         evalWithAnswerFn h (leafSkipM skSeed 3 0 tl vf)) := by
  intro H
  induction H with
  | zero =>
    intro base hdiv
    simp only [pow_zero, Nat.div_one] at hdiv
    subst hdiv
    unfold treehashSkipM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, List.range_zero, List.map_nil]
  | succ H ih =>
    intro base hdiv
    have hcases : tl / 2 ^ H = 2 * base ∨ tl / 2 ^ H = 2 * base + 1 := by
      have h2 : (tl / 2 ^ H) / 2 = base := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hdiv
      omega
    unfold treehashSkipM
    rcases hcases with hL | hR
    · simp only [hL, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
      rw [ih (2 * base) hL]
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, hL, two_mul_xor_one]
      rfl
    · have hne : tl / 2 ^ H ≠ 2 * base := by omega
      simp only [hne, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
      rw [ih (2 * base + 1) hR]
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, hR, two_mul_add_one_xor_one]
      rfl

private theorem layer3_of_not_merged {l : Nat} (hl : l < D_LAYERS) (hm : htMerged l = false) : l = 3 := by
  unfold htMerged at hm; unfold D_LAYERS at hl
  have : ¬ l < 3 := by simpa using hm
  omega

theorem evalWithAnswerFn_htLayerSignG (h : Hash) (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256)
    (htbl : TopCanon h skSeed tbl) (l tree leaf : Nat) (vf : Nat → Nat) (hl : l < D_LAYERS)
    (h3 : htMerged l = false → tree = 0 ∧ leaf < htN 3) :
    evalWithAnswerFn h (htLayerSignG skSeed tbl l tree leaf vf) =
      evalWithAnswerFn h (htLayerSignM skSeed l tree leaf vf) := by
  unfold htLayerSignG htLayerSignM
  by_cases hm : htMerged l = true
  · simp only [hm, ↓reduceIte]
  · have hmf : htMerged l = false := by simpa using hm
    obtain ⟨ht0, hlf⟩ := h3 hmf
    have hl3 := layer3_of_not_merged hl hmf
    subst hl3; subst ht0
    simp only [hmf, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hlt : leaf < 2 ^ htHeight 3 := by simp only [htN] at hlf; simp only [htHeight]; omega
    rw [evalWithAnswerFn_treehashSkipM_canon h skSeed leaf vf (htHeight 3) 0 (Nat.div_eq_of_lt hlt)]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show topAuthOf tbl leaf =
      (List.range (htHeight 3)).map (fun k => merkleNodeOf (canonTop h skSeed k ((leaf / 2 ^ k) ^^^ 1)))
    unfold topAuthOf
    apply List.map_congr_left
    intro k hk
    have hk' : k < htHeight 3 := List.mem_range.mp hk
    congr 1
    apply htbl k _ hk'
    have hq : leaf / 2 ^ k < 2 ^ (htHeight 3 - k) := by
      apply Nat.div_lt_of_lt_mul
      rw [← pow_add, show k + (htHeight 3 - k) = htHeight 3 by omega]; exact hlt
    have hev : 2 ^ (htHeight 3 - k) % 2 = 0 := by
      rw [show htHeight 3 - k = (htHeight 3 - k - 1) + 1 by omega, pow_succ]; simp
    rw [xor_one_eq]
    generalize leaf / 2 ^ k = q at hq ⊢
    generalize 2 ^ (htHeight 3 - k) = P at hq hev ⊢
    split_ifs <;> omega

private def remPosBound : Nat → Nat
  | 0 => 1
  | 1 => 418
  | 2 => 418 * 2 ^ 10
  | 3 => 418 * 2 ^ 19
  | _ => 418 * 2 ^ 28

/-- Layer-`l` agreement of a `ParsedSig` with the signer's accumulated HT lists
    (`res = (step-1 nodes, other chains, auth nodes, counters)`). -/
def HtAgree (p : ParsedSig) (res : List Node × List Node × List Node × List Nat) (l : Nat) : Prop :=
  htStep1Of p l = res.1.getD l 0 ∧
  (∀ hl : l < D_LAYERS, p.ctrsHt ⟨l, hl⟩ = res.2.2.2.getD l 0 % htWireRadix l) ∧
  htOthersOf p l = (List.range (htL l - 1)).map (fun i => res.2.1.getD (htOthBase l - 45 + i) 0) ∧
  htAuthOf p l = (List.range (htHeight l)).map (fun i => res.2.2.1.getD (htAuthBase l - 4 + i) 0)

private theorem htOthBase_ge (l : Nat) (hl : l < D_LAYERS) : 45 ≤ htOthBase l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

private theorem htAuthBase_ge (l : Nat) (hl : l < D_LAYERS) : 4 ≤ htAuthBase l := by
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

private theorem remPos_step {rem remPos : Nat} (hr : rem + 1 ≤ D_LAYERS) (hp : remPos < remPosBound (rem + 1)) :
    remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)) < remPosBound rem := by
  have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by unfold D_LAYERS at hr; omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp only [remPosBound, D_LAYERS, htHeight, Nat.reducePow, Nat.reduceMul, Nat.reduceSub,
      Nat.reduceAdd] at hp ⊢ <;> omega

private theorem top_layer_cond {rem remPos : Nat} (hr : rem + 1 ≤ D_LAYERS)
    (hp : remPos < remPosBound (rem + 1)) (hm : htMerged (D_LAYERS - (rem + 1)) = false) :
    remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)) = 0 ∧ remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)) < htN 3 ∧
      (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1))) ^^^ 1 < htN 3 := by
  have hl3 := layer3_of_not_merged (by unfold D_LAYERS at hr ⊢; omega) hm
  have hrem : rem = 0 := by unfold D_LAYERS at hl3 hr; omega
  subst hrem
  have hp' : remPos < 418 := by simpa [remPosBound] using hp
  have hlt : remPos % 2 ^ htHeight (D_LAYERS - (0 + 1)) < htN 3 := by
    simp only [D_LAYERS, htHeight, htN, Nat.reducePow, Nat.reduceSub, Nat.reduceAdd]; omega
  exact ⟨by simp only [D_LAYERS, htHeight, Nat.reducePow, Nat.reduceSub, Nat.reduceAdd]; omega, hlt,
    sib_lt_htN hlt⟩

/-- The table-based hypertree signer returns exactly what `signHtLoop` returns, on every oracle. -/
theorem evalWithAnswerFn_signHtLoopG (h : Hash) (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256)
    (htbl : TopCanon h skSeed tbl) (tg : Nat → Nat) :
    ∀ rem remPos cur s1s oths auths ctrs, rem ≤ D_LAYERS → remPos < remPosBound rem →
      evalWithAnswerFn h (signHtLoopG skSeed tbl tg rem remPos cur s1s oths auths ctrs) =
        evalWithAnswerFn h (signHtLoop skSeed tg rem remPos cur s1s oths auths ctrs) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _; rfl
  | succ rem ih =>
    intro remPos cur s1s oths auths ctrs hr hp
    have hc := fun hm => top_layer_cond hr hp hm
    unfold signHtLoopG signHtLoop
    dsimp only
    refine evalWithAnswerFn_bind_congr h rfl (fun found => ?_)
    rcases found with _ | ⟨ctrL, vHt⟩
    · rfl
    · dsimp only
      refine evalWithAnswerFn_bind_congr h
        (evalWithAnswerFn_htLayerSignG h skSeed tbl htbl _ _ _ _ (by omega) (fun hm => ⟨(hc hm).1, (hc hm).2.1⟩))
        (fun r => ?_)
      rcases r with ⟨next, authL, chainsL⟩
      exact ih _ _ _ _ _ _ (by omega) (remPos_step hr hp)

/-- Same for the failing-layer variant. -/
theorem evalWithAnswerFn_signHtLoopEG (h : Hash) (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256)
    (htbl : TopCanon h skSeed tbl) (tg : Nat → Nat) :
    ∀ rem remPos cur s1s oths auths ctrs, rem ≤ D_LAYERS → remPos < remPosBound rem →
      evalWithAnswerFn h (signHtLoopEG skSeed tbl tg rem remPos cur s1s oths auths ctrs) =
        evalWithAnswerFn h (signHtLoopE skSeed tg rem remPos cur s1s oths auths ctrs) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _; rfl
  | succ rem ih =>
    intro remPos cur s1s oths auths ctrs hr hp
    have hc := fun hm => top_layer_cond hr hp hm
    unfold signHtLoopEG signHtLoopE
    dsimp only
    refine evalWithAnswerFn_bind_congr h rfl (fun found => ?_)
    rcases found with _ | ⟨ctrL, vHt⟩
    · rfl
    · dsimp only
      refine evalWithAnswerFn_bind_congr h
        (evalWithAnswerFn_htLayerSignG h skSeed tbl htbl _ _ _ _ (by omega) (fun hm => ⟨(hc hm).1, (hc hm).2.1⟩))
        (fun r => ?_)
      rcases r with ⟨next, authL, chainsL⟩
      exact ih _ _ _ _ _ _ (by omega) (remPos_step hr hp)

/-- Position of the top-layer leaf after the remaining layers `D_LAYERS - rem .. 2`. -/
def topLeafOf (rem remPos : Nat) : Nat :=
  remPos / 2 ^ (htBitOffset 3 - htBitOffset (D_LAYERS - rem)) % 2 ^ htHeight 3

/-- The table-based signer ends its auth list with the stripped top-table auth path of the top leaf. -/
theorem signHtLoopG_auth_top (h : Hash) (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (tg : Nat → Nat) :
    ∀ rem remPos cur s1s oths auths ctrs res, 1 ≤ rem → rem ≤ D_LAYERS →
      evalWithAnswerFn h (signHtLoopG skSeed tbl tg rem remPos cur s1s oths auths ctrs) = some res →
      ∃ pre : List Node, res.2.2.1 = pre ++ topAuthOf tbl (topLeafOf rem remPos) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ h1; omega
  | succ rem ih =>
    intro remPos cur s1s oths auths ctrs res h1 hr hres
    unfold signHtLoopG at hres
    dsimp only at hres
    simp only [evalWithAnswerFn_bind] at hres
    split at hres
    · simp [evalWithAnswerFn_pure] at hres
    · rename_i ctrL vHt _
      simp only [evalWithAnswerFn_bind] at hres
      by_cases hr0 : rem = 0
      · subst hr0
        have hm : htMerged (D_LAYERS - (0 + 1)) = false := by decide
        unfold htLayerSignG at hres
        simp only [hm, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hres
        unfold signHtLoopG at hres
        simp only [evalWithAnswerFn_pure, Option.some.injEq] at hres
        subst hres
        refine ⟨auths, ?_⟩
        simp only [topLeafOf, Nat.sub_self, pow_zero, Nat.div_one, D_LAYERS, Nat.reduceAdd, Nat.reduceSub]
      · obtain ⟨pre, hpre⟩ := ih _ _ _ _ _ _ _ (by omega) (by omega) hres
        refine ⟨pre, ?_⟩
        rw [hpre]
        congr 2
        unfold topLeafOf
        have hcases : rem = 1 ∨ rem = 2 ∨ rem = 3 := by unfold D_LAYERS at hr; omega
        rcases hcases with rfl | rfl | rfl <;>
          simp only [D_LAYERS, htBitOffset, htHeight, Nat.reduceAdd, Nat.reduceSub, Nat.div_div_eq_div_mul,
            ← pow_add]

/-- Hypertree signing/verification invariant: prefix preservation, final lengths, FRAC ranges of the
    accumulated lists, counter ranges, and verification of every `ParsedSig` agreeing with the result. -/
theorem signHtLoop_spec (h : Hash) (seed : BitVec 128) (tg : Nat → Nat) (topRoot : BitVec 256)
    (htop : topRoot = (evalWithAnswerFn h (treehashM seed 3 0 none none (htHeight 3) 0)).1) :
    ∀ rem remPos (cur : Node × Node) (as1 aoth aauth : List Node) (actr : List Nat) res,
      rem ≤ D_LAYERS → remPos < remPosBound rem →
      as1.length = D_LAYERS - rem →
      aoth.length = htOthBase (D_LAYERS - rem) - 45 →
      aauth.length = htAuthBase (D_LAYERS - rem) - 4 →
      actr.length = D_LAYERS - rem →
      evalWithAnswerFn h (signHtLoop seed tg rem remPos cur as1 aoth aauth actr) = some res →
      (∀ i < as1.length, res.1.getD i 0 = as1.getD i 0) ∧
      (∀ i < aoth.length, res.2.1.getD i 0 = aoth.getD i 0) ∧
      (∀ i < aauth.length, res.2.2.1.getD i 0 = aauth.getD i 0) ∧
      (∀ i < actr.length, res.2.2.2.getD i 0 = actr.reverse.getD i 0) ∧
      res.1.length = D_LAYERS ∧ res.2.1.length = 80 ∧ res.2.2.1.length = 37 ∧
      res.2.2.2.length = D_LAYERS ∧
      ((∀ i < as1.length, InStep1 (as1.getD i 0)) → ∀ i < D_LAYERS, InStep1 (res.1.getD i 0)) ∧
      ((∀ i < aoth.length, InChain (aoth.getD i 0)) → ∀ i < 80, InChain (res.2.1.getD i 0)) ∧
      ((∀ i < aauth.length, InMerkle (aauth.getD i 0)) → ∀ i < 37, InMerkle (res.2.2.1.getD i 0)) ∧
      ((∀ i < actr.length, actr.reverse.getD i 0 < htMaxCtr i) →
        ∀ i < D_LAYERS, res.2.2.2.getD i 0 < htMaxCtr i) ∧
      (∀ (p : ParsedSig) (cin : TopCarry) (node : Node),
        (∀ l, D_LAYERS - rem ≤ l → l < D_LAYERS → HtAgree (topFillSig p node) res l) →
        topRecomp ⟨cin.gate, cin.raw, tgPrefix tg D_LAYERS, cin.sq⟩ = some node → 0 < rem →
        evalWithAnswerFn h (verifyHtLoop p cin rem remPos cur (tgPrefix tg (D_LAYERS - rem))) = some topRoot) := by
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
      fun hacc i hi => hacc i (by unfold D_LAYERS at hi hlc; omega), fun p _ _ _ _ h0 => absurd h0 (by omega)⟩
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
      · have hpb : remPos < 418 := by simpa [remPosBound] using hposB
        have : leaf = remPos := Nat.mod_eq_of_lt (by simp [hl, l, htHeight, D_LAYERS]; omega)
        rw [this]; simpa [l, htN, D_LAYERS] using hpb
      all_goals (simpa [l, htN, hl, htHeight, D_LAYERS] using hleafPow)
    have htreeB : tree < remPosBound rem := by
      have hle : remPosBound (rem + 1) ≤ 2 ^ hl * remPosBound rem := by
        rcases hcases with rfl | rfl | rfl | rfl <;>
          (simp only [remPosBound, hl, l, D_LAYERS, htHeight]; norm_num)
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hposB hle)
    cases hs : evalWithAnswerFn h (searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2)
        (decodeTargetC l (tg l)) (htMaxCtr l) 0) with
    | none => rw [hs] at hEq; simp at hEq
    | some pW =>
      rw [hs] at hEq
      rcases pW with ⟨ctrL, vHt⟩
      obtain ⟨_, hctrLt, hdecW⟩ := evalWithAnswerFn_searchLoop_some h _ _ (htMaxCtr l) 0 ctrL vHt hs
      have hctrLt' : ctrL < htMaxCtr l := by omega
      dsimp only at hEq
      rw [evalWithAnswerFn_bind] at hEq
      have hvx := decodeTargetC_validX hdecW
      set vf : Nat → Nat := htVf vHt
      have hsv : validSaveV l (some vf) := htVf_validSaveV hvx.1
      have hlay := evalWithAnswerFn_htLayerSignM_spec h seed l tree leaf vf hsv hh1 hleafPow hleafN
      generalize hlayEq : evalWithAnswerFn h (htLayerSignM seed l tree leaf vf) = lay at hEq hlay
      rcases lay with ⟨next, authL, chainsL⟩
      obtain ⟨hlenCh, hlenAuth, hrngCh, hrngCh1, hrngAu, hverM, hverT⟩ := hlay
      dsimp only at hlenCh hlenAuth hrngCh hrngCh1 hrngAu hverM hverT hEq
      have hi1 : step1Idx l vHt < htL l := step1Idx_lt l vHt
      have hLpos := htL_pos l
      have hsucc : l + 1 = D_LAYERS - rem := by rw [hldef]; unfold D_LAYERS at *; omega
      have hl1' : (as1 ++ [chainsL.getD (step1Idx l vHt) 0]).length = D_LAYERS - rem := by
        simp only [List.length_append, List.length_singleton, hl1]; unfold D_LAYERS at *; omega
      have hlo' : (aoth ++ removeAt (step1Idx l vHt) chainsL).length = htOthBase (D_LAYERS - rem) - 45 := by
        rw [List.length_append, length_removeAt (by omega), hlo, hlenCh, ← hsucc,
          ← htOthBase_step l hlLt]
        have := htOthBase_ge l hlLt
        omega
      have hla' : (aauth ++ authL).length = htAuthBase (D_LAYERS - rem) - 4 := by
        rw [List.length_append, hla, hlenAuth, ← hsucc, ← htAuthBase_step l hlLt]
        have := htAuthBase_ge l hlLt
        omega
      have hlc' : (ctrL :: actr).length = D_LAYERS - rem := by
        simp only [List.length_cons, hlc]; unfold D_LAYERS at *; omega
      obtain ⟨hp1, hpo, hpa, hpc, hL1, hLo, hLa, hLc, hR1, hRo, hRa, hRc, hver⟩ :=
        ih tree next (as1 ++ [chainsL.getD (step1Idx l vHt) 0]) (aoth ++ removeAt (step1Idx l vHt) chainsL)
          (aauth ++ authL) (ctrL :: actr) res (by omega) htreeB hl1' hlo' hla' hlc' hEq
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, hL1, hLo, hLa, hLc,
        fun hacc => hR1 (fun i hi => ?_), fun hacc => hRo (fun i hi => ?_), fun hacc => hRa (fun i hi => ?_),
        fun hacc => hRc (fun i hi => ?_), fun p cin node hagree hrec _ => ?_⟩
      · rw [hp1 i (by simp; omega), getD_append_left _ _ i 0 hi]
      · rw [hpo i (by simp only [List.length_append]; omega), getD_append_left _ _ i 0 hi]
      · rw [hpa i (by simp only [List.length_append]; omega), getD_append_left _ _ i 0 hi]
      · rw [hpc i (by simp; omega), List.reverse_cons, getD_append_left _ _ i 0 (by simpa using hi)]
      · -- step-1 node ranges
        by_cases hia : i < as1.length
        · rw [getD_append_left _ _ i 0 hia]; exact hacc i hia
        · simp only [List.length_append, List.length_singleton] at hi
          rw [getD_append_right _ _ i 0 (by omega), show i - as1.length = 0 by omega, List.getD_cons_zero]
          exact hrngCh1 _ hi1
      · -- other-chain ranges
        by_cases hia : i < aoth.length
        · rw [getD_append_left _ _ i 0 hia]; exact hacc i hia
        · have hlenR := length_removeAt (i := step1Idx l vHt) (xs := chainsL) (by omega)
          rw [List.length_append, hlenR] at hi
          rw [getD_append_right _ _ i 0 (by omega), getD_removeAt (by omega)]
          split_ifs with hji
          · exact hrngCh _ (by omega) (htVf_ne_of_ne_step1Idx hvx.2 (by omega) (by omega))
          · exact hrngCh _ (by omega) (htVf_ne_of_ne_step1Idx hvx.2 (by omega) (by omega))
      · -- auth ranges
        by_cases hia : i < aauth.length
        · rw [getD_append_left _ _ i 0 hia]; exact hacc i hia
        · rw [List.length_append] at hi
          rw [getD_append_right _ _ i 0 (by omega)]
          exact hrngAu _ (by omega)
      · -- counter ranges
        rw [List.reverse_cons]
        by_cases hia : i < actr.length
        · rw [getD_append_left _ _ i 0 (by simpa using hia)]; exact hacc i hia
        · rw [getD_append_right _ _ i 0 (by simp; omega)]
          simp only [List.length_cons] at hi
          have hiEq : i = l := by rw [hlc] at hia hi; unfold D_LAYERS at *; omega
          rw [show i - actr.reverse.length = 0 by simp; omega, List.getD_cons_zero, hiEq]
          omega
      · -- verification of layer `l`
        simp only [verifyHtLoop]
        rw [evalWithAnswerFn_bind]
        obtain ⟨hs1, hct, hoth, hau⟩ := hagree l (by omega) hlLt
        rw [htStep1Of_topFillSig] at hs1
        rw [htOthersOf_topFillSig] at hoth
        have hctrEq0 : (topFillSig p node).ctrsHt ⟨l, hlLt⟩ = ctrL % htWireRadix l := by
          rw [hct hlLt, hpc l (by simp; omega), List.reverse_cons,
            getD_append_right _ _ l 0 (by simp; omega)]
          simp [hlc, hldef]
        rw [topFillSig_ctrsHt] at hctrEq0
        have hctrEq : p.ctrsHt ⟨l, hlLt⟩ = ctrL := by
          rw [hctrEq0, htWireRadix_eq, Nat.mod_eq_of_lt hctrLt']
        have hdec' : evalWithAnswerFn h (probeHWots l tree leaf (p.ctrsHt ⟨l, hlLt⟩) cur) = some (vHt, tg l) := by
          rw [hctrEq]
          exact evalWithAnswerFn_probeHWots_of hctrLt' ((decodeTargetC_some_iff _ _ _ _).mp hdecW)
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
        have hau' : htAuthOf (topFillSig p node) l = authL := by
          rw [hau]
          apply slice_eq hlenAuth
          intro i hi
          rw [hpa _ (by rw [List.length_append]; omega), getD_append_right _ _ _ 0 (by omega)]
          congr 1; omega
        have hds : tgPrefix tg l ++ [tg l] = tgPrefix tg (D_LAYERS - rem) := by
          rw [← tgPrefix_succ, hsucc]
        rw [hs1', hoth', reconstructWotsChains_split hlenCh, evalWithAnswerFn_bind]
        by_cases hm : htMerged l = true
        · rw [if_pos hm]
          have hlt3 : l < 3 := by unfold htMerged at hm; exact of_decide_eq_true hm
          have hauM : htAuthOf p l = authL := by
            rw [← htAuthOf_topFillSig_of_lt3 hlt3 p node]; exact hau'
          rw [hauM]
          simp only [evalWithAnswerFn_bind]
          rw [hverM hm, hds]
          have hrem0 : 0 < rem := by rw [hldef] at hlt3; unfold D_LAYERS at hlt3; omega
          exact hver p cin node (fun l' hl' hl'4 => hagree l' (by omega) hl'4) hrec hrem0
        · have hmf : htMerged l = false := by simpa using hm
          rw [if_neg (by rw [hmf]; decide)]
          have hge3 : ¬ l < 3 := by unfold htMerged at hmf; exact of_decide_eq_false hmf
          have hl3 : l = 3 := by rw [hldef] at hge3 ⊢; unfold D_LAYERS at hge3 ⊢; omega
          have hrem0 : rem = 0 := by rw [hldef] at hl3; unfold D_LAYERS at hl3; omega
          have htree0 : tree = 0 := by
            have hb := htreeB
            rw [hrem0] at hb
            simpa [remPosBound] using hb
          have hds4 : tgPrefix tg (D_LAYERS - rem) = tgPrefix tg D_LAYERS := by rw [hrem0]; rfl
          rw [hds, hds4, hrec]
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
          have hauT : authL = topSpliceAuth (htAuthOf p l) node := by
            rw [← hau', hl3]
            exact htAuthOf_topFillSig_three p node
          rw [← hauT, hverT hmf, htop, hl3, htree0]

/-- A successful path-rejection loop returns an accepted trial `R_j` with its forest and HT results. -/
private theorem gd_pos_bound (gd : GoodDigest) : gd.pos.toNat < remPosBound D_LAYERS := by
  have := gd.inRange
  simpa [remPosBound, D_LAYERS, POS_LIMIT, HT_INST] using this

theorem evalWithAnswerFn_signTryLoop_some (h : Hash) (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256)
    (htbl : TopCanon h skSeed tbl) (r0 : RVal) (msg : Message) :
    ∀ fuel i res, evalWithAnswerFn h (signTryLoop skSeed tbl r0 msg fuel i) = some res →
      ∃ j gd, res.1 = rAt r0 j ∧ decodeHMsgT tbl (h (wireHMsg (rAt r0 j) msg)) = some gd ∧
        res.2.1 = (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).2 ∧
        evalWithAnswerFn h (signHtLoop skSeed (layerTgt tbl gd.pos.toNat) D_LAYERS gd.pos.toNat
          (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1 [] [] [] []) = some res.2.2 := by
  intro fuel
  induction fuel with
  | zero => intro i res heq; simp [signTryLoop] at heq
  | succ fuel ih =>
    intro i res heq
    unfold signTryLoop at heq
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    cases hd : decodeHMsgT tbl (h (wireHMsg (rAt r0 i) msg)) with
    | none => rw [hd] at heq; exact ih (i + 1) res heq
    | some gd =>
      rw [hd] at heq
      rw [evalWithAnswerFn_bind] at heq
      rcases hbgs : evalWithAnswerFn h (bgsSignFtsM skSeed gd) with ⟨children, fts⟩
      rw [hbgs] at heq
      dsimp only at heq
      simp only [evalWithAnswerFn_bind] at heq
      rw [evalWithAnswerFn_signHtLoopG h skSeed tbl htbl _ D_LAYERS gd.pos.toNat _ [] [] [] [] le_rfl
        (gd_pos_bound gd)] at heq
      cases hht : evalWithAnswerFn h (signHtLoop skSeed (layerTgt tbl gd.pos.toNat) D_LAYERS gd.pos.toNat children
          [] [] [] []) with
      | none => rw [hht] at heq; exact ih (i + 1) res heq
      | some r =>
        rw [hht] at heq
        simp only [evalWithAnswerFn_pure, Option.some.injEq] at heq
        subst heq
        refine ⟨i, gd, rfl, hd, ?_, ?_⟩
        · simp [hbgs]
        · simpa [hbgs] using hht

/-! ### EXT-11: memoized path rejection — determinism, equivalence with the frozen signer, query sublist -/

/-- `Sum.inr` projection (`Sum.inl` = failing layer). -/
def sumRight {α β : Type} : Sum α β → Option β
  | Sum.inl _ => none
  | Sum.inr b => some b

/-- `signHtLoop` is `signHtLoopE` with the failing layer forgotten (equality of programs, so every evaluation,
    block count and query trace transfers). -/
theorem signHtLoopE_map (skSeed : BitVec 128) (tg : Nat → Nat) :
    ∀ rem remPos cur s1s oths auths ctrs,
      sumRight <$> signHtLoopE skSeed tg rem remPos cur s1s oths auths ctrs =
        signHtLoop skSeed tg rem remPos cur s1s oths auths ctrs := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _; simp [signHtLoopE, signHtLoop, sumRight]
  | succ rem ih =>
    intro remPos cur s1s oths auths ctrs
    unfold signHtLoopE signHtLoop
    simp only [map_bind]
    congr 1; funext found
    rcases found with _ | ⟨ctrL, vHt⟩
    · simp [sumRight]
    · simp only [map_bind]
      congr 1; funext x
      rcases x with ⟨next, authL, chainsL⟩
      exact ih _ _ _ _ _ _

theorem signHtLoopEG_map (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (tg : Nat → Nat) :
    ∀ rem remPos cur s1s oths auths ctrs,
      sumRight <$> signHtLoopEG skSeed tbl tg rem remPos cur s1s oths auths ctrs =
        signHtLoopG skSeed tbl tg rem remPos cur s1s oths auths ctrs := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _; simp [signHtLoopEG, signHtLoopG, sumRight]
  | succ rem ih =>
    intro remPos cur s1s oths auths ctrs
    unfold signHtLoopEG signHtLoopG
    simp only [map_bind]
    congr 1; funext found
    rcases found with _ | ⟨ctrL, vHt⟩
    · simp [sumRight]
    · simp only [map_bind]
      congr 1; funext x
      rcases x with ⟨next, authL, chainsL⟩
      exact ih _ _ _ _ _ _

/-- Carry1: the canonical target digits of position `pos`, the layer digits of the canonical top node (the
    level-`8` node of the top tree opposite to the target's half). They depend on `pos` only through `pos >> 36`. -/
def canonTgt (h : Hash) (skSeed : BitVec 128) (pos : Nat) : Nat → Nat :=
  fun l => nodeDigit l (merkleNodeOf (canonTop h skSeed GC_LEVEL ((pos / 2 ^ htBitOffset 3 / 2 ^ GC_LEVEL) ^^^ 1)))

/-- With the canonical table, the signer's targets are the canonical targets. -/
theorem layerTgt_canon {h : Hash} {skSeed : BitVec 128} {tbl : Nat → Nat → BitVec 256}
    (htbl : TopCanon h skSeed tbl) {pos : Nat} (hpos : pos < 2 ^ 37) :
    layerTgt tbl pos = canonTgt h skSeed pos := by
  funext l
  unfold layerTgt topNodeOf canonTgt
  have h36 : pos / 2 ^ htBitOffset 3 / 2 ^ GC_LEVEL < 2 ^ 1 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    exact Nat.div_lt_of_lt_mul (by simpa [htBitOffset, GC_LEVEL] using hpos)
  have hj : (pos / 2 ^ htBitOffset 3 / 2 ^ GC_LEVEL) ^^^ 1 < 2 ^ (htHeight 3 - GC_LEVEL) :=
    Nat.xor_lt_two_pow h36 (by decide)
  rw [htbl GC_LEVEL _ (by decide) hj]

/-- Merged input children of HT layer `l` on the honest path of position `pos`: the forest root's children on
    layer `0`, the layer-`(l - 1)` tree root's children above (a function of `pos >> htBitOffset l` only). -/
def canonCur (h : Hash) (skSeed : BitVec 128) (l pos : Nat) : Node × Node :=
  if l = 0 then canonForestChildren h skSeed pos
  else canonTreeChildren h skSeed (l - 1) (pos / 2 ^ htBitOffset l)

/-- The honest layer-`l` counter search of position `pos` (carry1: towards the canonical target digit). -/
def canonSearchM (h : Hash) (skSeed : BitVec 128) (l pos : Nat) :
    OracleComp HashSpec (Option (Nat × WotsDigits)) :=
  searchLoop (fun c => wireHWots l (htTree l pos) (htLeaf l pos) c (canonCur h skSeed l pos).1
    (canonCur h skSeed l pos).2) (decodeTargetC l (canonTgt h skSeed pos l)) (htMaxCtr l) 0

/-- Path rejection at layer `l` on the honest path of `pos`: layer `l`'s whole counter range misses. -/
def layerFails (h : Hash) (skSeed : BitVec 128) (l pos : Nat) : Prop :=
  evalWithAnswerFn h (canonSearchM h skSeed l pos) = none

private theorem div_two_pow_add (n a b : Nat) : n / 2 ^ (a + b) = n / 2 ^ a / 2 ^ b := by
  rw [pow_add, Nat.div_div_eq_div_mul]

theorem htBitOffset_succ {l : Nat} (hl : l < D_LAYERS) : htBitOffset (l + 1) = htBitOffset l + htHeight l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> rfl

/-- **Determinism of a path rejection (EXT-11 soundness fact).** Whether layer `l`'s counter search fails on the
    honest path of `pos` depends on `(h, skSeed, l)` and the layer-`l` prefix `pos >> htBitOffset l` only. -/
theorem layerFails_congr (h : Hash) (skSeed : BitVec 128) {l pos pos' : Nat} (hl4 : l < D_LAYERS)
    (hx : pos / 2 ^ htBitOffset l = pos' / 2 ^ htBitOffset l) :
    layerFails h skSeed l pos ↔ layerFails h skSeed l pos' := by
  have hoff : htBitOffset 3 = htBitOffset l + (htBitOffset 3 - htBitOffset l) := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl4; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> rfl
  have h28 : pos / 2 ^ htBitOffset 3 = pos' / 2 ^ htBitOffset 3 := by
    rw [hoff, div_two_pow_add, div_two_pow_add, hx]
  have ht : canonTgt h skSeed pos = canonTgt h skSeed pos' := by unfold canonTgt; rw [h28]
  by_cases hl : l = 0
  · subst hl
    have hp : pos = pos' := by simpa [htBitOffset] using hx
    rw [hp]
  · have h1 : htTree l pos = htTree l pos' := by unfold htTree; rw [div_two_pow_add, div_two_pow_add, hx]
    have h2 : htLeaf l pos = htLeaf l pos' := by unfold htLeaf; rw [hx]
    have h3 : canonCur h skSeed l pos = canonCur h skSeed l pos' := by
      unfold canonCur; simp only [hl, ↓reduceIte, hx]
    unfold layerFails canonSearchM; rw [h1, h2, h3, ht]

/-- On a merged layer, the signer tree hands the canonical root children to the next layer. -/
theorem evalWithAnswerFn_htLayerSignM_fst (h : Hash) (seed : BitVec 128) {l : Nat} (tree leaf : Nat)
    (vf : Nat → Nat) (hsv : validSaveV l (some vf)) (hl3 : l < 3) (hleaf : leaf < 2 ^ htHeight l) :
    (evalWithAnswerFn h (htLayerSignM seed l tree leaf vf)).1 = canonTreeChildren h seed l tree := by
  have hm : htMerged l = true := by unfold htMerged; exact decide_eq_true hl3
  have hN : htN l = 2 ^ htHeight l := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> rfl
  have h1 : 1 ≤ htHeight l := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  unfold htLayerSignM
  simp only [hm, ↓reduceIte]
  exact (evalWithAnswerFn_treeTopM_spec h seed l tree leaf vf hsv h1 hleaf (hN ▸ hleaf)).1

/-- The failing-layer signer, evaluated on the honest path of `pos`, rejects exactly at a canonically failing layer:
    `Sum.inl l` ⇒ layer `l` fails (`layerFails`); `Sum.inr` ⇒ no remaining layer fails. -/
theorem evalWithAnswerFn_signHtLoopE_canon (h : Hash) (skSeed : BitVec 128) (pos : Nat) :
    ∀ rem remPos (cur : Node × Node) s1s oths auths ctrs, rem ≤ D_LAYERS →
      remPos = pos / 2 ^ htBitOffset (D_LAYERS - rem) →
      (0 < rem → cur = canonCur h skSeed (D_LAYERS - rem) pos) →
      match evalWithAnswerFn h (signHtLoopE skSeed (canonTgt h skSeed pos) rem remPos cur s1s oths auths ctrs) with
      | Sum.inl l => D_LAYERS - rem ≤ l ∧ l < D_LAYERS ∧ layerFails h skSeed l pos
      | Sum.inr _ => ∀ l, D_LAYERS - rem ≤ l → l < D_LAYERS → ¬ layerFails h skSeed l pos := by
  intro rem
  induction rem with
  | zero =>
    intro remPos cur s1s oths auths ctrs _ _ _
    simp only [signHtLoopE, evalWithAnswerFn_pure]
    intro l h1 h2; omega
  | succ rem ih =>
    intro remPos cur s1s oths auths ctrs hrem hpos hcur
    have hl4 : D_LAYERS - (rem + 1) < D_LAYERS := by unfold D_LAYERS at *; omega
    have hcur' : cur = canonCur h skSeed (D_LAYERS - (rem + 1)) pos := hcur (by omega)
    have htree : remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)) = htTree (D_LAYERS - (rem + 1)) pos := by
      rw [hpos]; unfold htTree; rw [div_two_pow_add]
    have hleaf : remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)) = htLeaf (D_LAYERS - (rem + 1)) pos := by
      rw [hpos]; rfl
    have hsrch : evalWithAnswerFn h (searchLoop (fun c => wireHWots (D_LAYERS - (rem + 1))
          (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1))) c
          cur.1 cur.2) (decodeTargetC (D_LAYERS - (rem + 1)) (canonTgt h skSeed pos (D_LAYERS - (rem + 1))))
          (htMaxCtr (D_LAYERS - (rem + 1))) 0) =
        evalWithAnswerFn h (canonSearchM h skSeed (D_LAYERS - (rem + 1)) pos) := by
      rw [htree, hleaf, hcur']; rfl
    unfold signHtLoopE
    simp only [evalWithAnswerFn_bind]
    rw [hsrch]
    cases hf : evalWithAnswerFn h (canonSearchM h skSeed (D_LAYERS - (rem + 1)) pos) with
    | none =>
      simp only [evalWithAnswerFn_pure]
      exact ⟨le_rfl, hl4, hf⟩
    | some p =>
      rcases p with ⟨ctrL, vHt⟩
      dsimp only
      simp only [evalWithAnswerFn_bind]
      have hdec : decodeTargetC (D_LAYERS - (rem + 1)) (canonTgt h skSeed pos (D_LAYERS - (rem + 1)))
          (h (wireHWots (D_LAYERS - (rem + 1))
          (htTree (D_LAYERS - (rem + 1)) pos) (htLeaf (D_LAYERS - (rem + 1)) pos) ctrL
          (canonCur h skSeed (D_LAYERS - (rem + 1)) pos).1 (canonCur h skSeed (D_LAYERS - (rem + 1)) pos).2)) =
          some vHt :=
        (evalWithAnswerFn_searchLoop_some h _ _ _ 0 ctrL vHt hf).2.2
      have hsv : validSaveV (D_LAYERS - (rem + 1)) (some (htVf vHt)) := htVf_validSaveV (decodeTargetC_valid hdec)
      have hnextPos : remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)) = pos / 2 ^ htBitOffset (D_LAYERS - rem) := by
        rw [htree]; unfold htTree
        have hs : D_LAYERS - rem = D_LAYERS - (rem + 1) + 1 := by unfold D_LAYERS at *; omega
        rw [hs, htBitOffset_succ hl4]
      have hfst : 0 < rem → (evalWithAnswerFn h (htLayerSignM skSeed (D_LAYERS - (rem + 1))
          (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)))
          (htVf vHt))).1 = canonCur h skSeed (D_LAYERS - rem) pos := by
        intro hr
        have hl3 : D_LAYERS - (rem + 1) < 3 := by unfold D_LAYERS at *; omega
        rw [evalWithAnswerFn_htLayerSignM_fst h skSeed _ _ _ hsv hl3 (Nat.mod_lt _ (by positivity)), hnextPos]
        have hne : D_LAYERS - rem ≠ 0 := by unfold D_LAYERS at *; omega
        have hs : D_LAYERS - rem - 1 = D_LAYERS - (rem + 1) := by unfold D_LAYERS at *; omega
        unfold canonCur; simp only [hne, ↓reduceIte, hs]
      generalize evalWithAnswerFn h (htLayerSignM skSeed (D_LAYERS - (rem + 1))
          (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)))
          (htVf vHt)) = res at hfst ⊢
      rcases res with ⟨next, authL, chainsL⟩
      dsimp only at hfst ⊢
      have hih := ih (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) next
        (s1s ++ [chainsL.getD (step1Idx (D_LAYERS - (rem + 1)) vHt) 0])
        (oths ++ removeAt (step1Idx (D_LAYERS - (rem + 1)) vHt) chainsL) (auths ++ authL) (ctrL :: ctrs)
        (by omega) hnextPos hfst
      cases hE : evalWithAnswerFn h (signHtLoopE skSeed (canonTgt h skSeed pos) rem
          (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) next
          (s1s ++ [chainsL.getD (step1Idx (D_LAYERS - (rem + 1)) vHt) 0])
          (oths ++ removeAt (step1Idx (D_LAYERS - (rem + 1)) vHt) chainsL) (auths ++ authL) (ctrL :: ctrs)) with
      | inl l =>
        rw [hE] at hih
        exact ⟨by omega, hih.2.1, hih.2.2⟩
      | inr r =>
        rw [hE] at hih
        intro l hl1 hl2 hfl
        by_cases hlEq : l = D_LAYERS - (rem + 1)
        · subst hlEq; rw [hfl] at hf; exact absurd hf (by simp)
        · exact hih l (by omega) hl2 hfl

/-- Attempt-level form: from the forest's canonical children, `Sum.inl l` ⇒ `layerFails l`, `Sum.inr` ⇒ no layer
    fails. -/
theorem signHtLoopE_root_canon (h : Hash) (skSeed : BitVec 128) (pos : Nat) (children : Node × Node)
    (hch : children = canonForestChildren h skSeed pos) :
    match evalWithAnswerFn h (signHtLoopE skSeed (canonTgt h skSeed pos) D_LAYERS pos children [] [] [] []) with
    | Sum.inl l => l < D_LAYERS ∧ layerFails h skSeed l pos
    | Sum.inr _ => ∀ l, l < D_LAYERS → ¬ layerFails h skSeed l pos := by
  have hc := evalWithAnswerFn_signHtLoopE_canon h skSeed pos D_LAYERS pos children [] [] [] [] le_rfl
    (by simp [htBitOffset]) (fun _ => by rw [hch]; simp [canonCur])
  cases hE : evalWithAnswerFn h (signHtLoopE skSeed (canonTgt h skSeed pos) D_LAYERS pos children [] [] [] []) with
  | inl l => rw [hE] at hc; exact ⟨hc.2.1, hc.2.2⟩
  | inr r => rw [hE] at hc; exact fun l hl => hc l (Nat.zero_le _) hl

/-- The memo only records prefixes whose layer search provably fails (`MemoSound`): every skipped position has a
    canonically failing layer, so the frozen signer would reject its path too. -/
def MemoSound (h : Hash) (skSeed : BitVec 128) (m : MemoPR) : Prop :=
  ∀ pos, memoSkip m pos = true → ∃ l, l < D_LAYERS ∧ layerFails h skSeed l pos

theorem memoSound_empty (h : Hash) (skSeed : BitVec 128) : MemoSound h skSeed MemoPR.empty := by
  intro pos hp
  simp [memoSkip, MemoPR.empty] at hp

theorem memoSkip_memoAdd {m : MemoPR} {l pos pos' : Nat} (hp : memoSkip (memoAdd m l pos) pos' = true) :
    memoSkip m pos' = true ∨ memoIdx l pos' = memoIdx l pos := by
  unfold memoAdd at hp
  split_ifs at hp with h2 h3
  · subst h2
    unfold memoSkip at hp ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert] at hp ⊢
    tauto
  · subst h3
    unfold memoSkip at hp ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert] at hp ⊢
    tauto
  · exact Or.inl hp

theorem memoSound_add {h : Hash} {skSeed : BitVec 128} {m : MemoPR} (hm : MemoSound h skSeed m) {l pos : Nat}
    (hl : l < D_LAYERS) (hf : layerFails h skSeed l pos) : MemoSound h skSeed (memoAdd m l pos) := by
  intro pos' hp
  rcases memoSkip_memoAdd hp with hp' | hx
  · exact hm pos' hp'
  · exact ⟨l, hl, (layerFails_congr h skSeed hl hx).mpr hf⟩

/-- The frozen loop's body with `signHtLoop` replaced by `signHtLoopE` (program equality). -/
private theorem signTryLoop_succ_eq (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (r0 : RVal)
    (msg : Message) (fuel i : Nat) :
    signTryLoop skSeed tbl r0 msg (fuel + 1) i = (do
      let ans ← hQuery (wireHMsg (rAt r0 i) msg)
      match decodeHMsgT tbl ans with
      | none => signTryLoop skSeed tbl r0 msg fuel (i + 1)
      | some gd => do
          let (children, fts) ← bgsSignFtsM skSeed gd
          let htRes ← signHtLoopEG skSeed tbl (layerTgt tbl gd.pos.toNat) D_LAYERS gd.pos.toNat children
            [] [] [] []
          match sumRight htRes with
          | none => signTryLoop skSeed tbl r0 msg fuel (i + 1)
          | some res => pure (some (rAt r0 i, fts, res))) := by
  rw [signTryLoop]
  refine congrArg (hQuery (wireHMsg (rAt r0 i) msg) >>= ·) (funext fun ans => ?_)
  cases decodeHMsgT tbl ans with
  | none => rfl
  | some gd =>
    dsimp only
    refine congrArg (bgsSignFtsM skSeed gd >>= ·) (funext fun x => ?_)
    rcases x with ⟨children, fts⟩
    dsimp only
    rw [← signHtLoopEG_map, bind_map_left]

theorem evalWithAnswerFn_signHtLoopG_gd (h : Hash) (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256)
    (htbl : TopCanon h skSeed tbl) (tg : Nat → Nat) (gd : GoodDigest) (cur : Node × Node) :
    evalWithAnswerFn h (signHtLoopG skSeed tbl tg D_LAYERS gd.pos.toNat cur [] [] [] []) =
      evalWithAnswerFn h (signHtLoop skSeed tg D_LAYERS gd.pos.toNat cur [] [] [] []) :=
  evalWithAnswerFn_signHtLoopG h skSeed tbl htbl tg D_LAYERS gd.pos.toNat cur [] [] [] [] le_rfl (gd_pos_bound gd)

theorem evalWithAnswerFn_signHtLoopEG_gd (h : Hash) (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256)
    (htbl : TopCanon h skSeed tbl) (tg : Nat → Nat) (gd : GoodDigest) (cur : Node × Node) :
    evalWithAnswerFn h (signHtLoopEG skSeed tbl tg D_LAYERS gd.pos.toNat cur [] [] [] []) =
      evalWithAnswerFn h (signHtLoopE skSeed tg D_LAYERS gd.pos.toNat cur [] [] [] []) :=
  evalWithAnswerFn_signHtLoopEG h skSeed tbl htbl tg D_LAYERS gd.pos.toNat cur [] [] [] [] le_rfl (gd_pos_bound gd)

/-- **Equivalence up to the cap (SIGN-CAP).** For every oracle, key, message, sound memo and rejection count, the
    capped memoized loop either fails or returns exactly what the frozen (un-memoized) `signTryLoop` returns. -/
theorem evalWithAnswerFn_signTryLoopMemo_eq (h : Hash) (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256)
    (htbl : TopCanon h skSeed tbl) (r0 : RVal) (msg : Message) :
    ∀ fuel i m k, MemoSound h skSeed m →
      evalWithAnswerFn h (signTryLoopMemo skSeed tbl r0 msg fuel i m k) = none ∨
      evalWithAnswerFn h (signTryLoopMemo skSeed tbl r0 msg fuel i m k) =
        evalWithAnswerFn h (signTryLoop skSeed tbl r0 msg fuel i) := by
  intro fuel
  induction fuel with
  | zero => intro i m k _; right; rfl
  | succ fuel ih =>
    intro i m k hm
    rw [signTryLoop_succ_eq]
    unfold signTryLoopMemo
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    cases hd : decodeHMsgT tbl (h (wireHMsg (rAt r0 i) msg)) with
    | none => exact ih (i + 1) m k hm
    | some gd =>
      dsimp only
      have hEG := fun children => evalWithAnswerFn_signHtLoopEG h skSeed tbl htbl (layerTgt tbl gd.pos.toNat)
        D_LAYERS gd.pos.toNat children [] [] [] [] le_rfl (gd_pos_bound gd)
      have htg : layerTgt tbl gd.pos.toNat = canonTgt h skSeed gd.pos.toNat := layerTgt_canon htbl gd.pos.isLt
      have hch := (evalWithAnswerFn_bgsSignFtsM_spec h skSeed gd).1
      by_cases hs : memoSkip m gd.pos.toNat = true
      · rw [if_pos hs]
        rcases ih (i + 1) m k hm with h0 | heq
        · exact Or.inl h0
        right
        rw [heq]
        obtain ⟨l, hl, hf⟩ := hm _ hs
        simp only [evalWithAnswerFn_bind]
        generalize evalWithAnswerFn h (bgsSignFtsM skSeed gd) = res at hch
        rcases res with ⟨children, fts⟩
        dsimp only at hch ⊢
        rw [hEG children, htg]
        have hc := signHtLoopE_root_canon h skSeed gd.pos.toNat children hch
        cases hE : evalWithAnswerFn h (signHtLoopE skSeed (canonTgt h skSeed gd.pos.toNat) D_LAYERS gd.pos.toNat
            children [] [] [] []) with
        | inl l' => rfl
        | inr r => rw [hE] at hc; exact absurd hf (hc l hl)
      · rw [if_neg hs]
        simp only [evalWithAnswerFn_bind]
        generalize evalWithAnswerFn h (bgsSignFtsM skSeed gd) = res at hch
        rcases res with ⟨children, fts⟩
        dsimp only at hch ⊢
        rw [hEG children, htg]
        have hc := signHtLoopE_root_canon h skSeed gd.pos.toNat children hch
        cases hE : evalWithAnswerFn h (signHtLoopE skSeed (canonTgt h skSeed gd.pos.toNat) D_LAYERS gd.pos.toNat
            children [] [] [] []) with
        | inl l =>
          rw [hE] at hc
          by_cases hk : k = REJ_CAP
          · left; simp only [hk, ↓reduceIte, evalWithAnswerFn_pure]
          · simp only [hk, ↓reduceIte]
            exact ih (i + 1) _ (k + 1) (memoSound_add hm hc.1 hc.2)
        | inr r => right; rfl

/-- Query trace of a program under a fixed oracle `h` (every query, in order). -/
def queryTrace (h : Hash) : {α : Type} → OracleComp HashSpec α → List Query
  | _, oa => OracleComp.construct (fun _ => []) (fun q _ k => q :: k (h q)) oa

@[simp] theorem queryTrace_pure (h : Hash) {α : Type} (a : α) :
    queryTrace h (pure a : OracleComp HashSpec α) = [] := rfl

theorem queryTrace_query_bind (h : Hash) {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α) :
    queryTrace h (hQuery q >>= k) = q :: queryTrace h (k (h q)) := rfl

theorem queryTrace_bind (h : Hash) {α β : Type} (oa : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) :
    queryTrace h (oa >>= f) = queryTrace h oa ++ queryTrace h (f (evalWithAnswerFn h oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [queryTrace]
  | query_bind q k ih =>
    change q :: queryTrace h (k (h q) >>= f) =
      (q :: queryTrace h (k (h q))) ++ queryTrace h (f (evalWithAnswerFn h (k (h q))))
    rw [ih (h q)]; rfl

theorem compBlocks_eq_sum_queryTrace (h : Hash) {α : Type} (oa : OracleComp HashSpec α) :
    compBlocks h oa = ((queryTrace h oa).map Query.blocks).sum := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q.blocks + compBlocks h (k (h q)) = ((q :: queryTrace h (k (h q))).map Query.blocks).sum
    rw [ih (h q)]; simp

private theorem sublist_sum_le {l₁ l₂ : List Nat} (hs : l₁.Sublist l₂) : l₁.sum ≤ l₂.sum := by
  induction hs with
  | slnil => exact le_rfl
  | cons a _ ih => simp only [List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.sum_cons]; omega

theorem queryTrace_bind_sublist (h : Hash) {α β : Type} (oa : OracleComp HashSpec α)
    {f g : α → OracleComp HashSpec β}
    (hfg : (queryTrace h (f (evalWithAnswerFn h oa))).Sublist (queryTrace h (g (evalWithAnswerFn h oa)))) :
    (queryTrace h (oa >>= f)).Sublist (queryTrace h (oa >>= g)) := by
  rw [queryTrace_bind, queryTrace_bind]
  exact List.Sublist.append (List.Sublist.refl _) hfg

theorem queryTrace_sublist_bind_right (h : Hash) {α β : Type} (oa : OracleComp HashSpec α)
    (g : α → OracleComp HashSpec β) {l : List Query}
    (hl : l.Sublist (queryTrace h (g (evalWithAnswerFn h oa)))) : l.Sublist (queryTrace h (oa >>= g)) := by
  rw [queryTrace_bind]
  exact hl.trans (List.sublist_append_right _ _)

/-- **Query relation (EXT-11, SIGN-CAP).** The capped memoized signer's query trace is a sublist of the frozen
    signer's: the frozen trace with the forest / HT queries of every skipped (provably failing) trial deleted, cut off
    at the `REJ_CAP + 1`-th rejection. -/
theorem queryTrace_signTryLoopMemo_sublist (h : Hash) (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256)
    (htbl : TopCanon h skSeed tbl) (r0 : RVal) (msg : Message) :
    ∀ fuel i m k, MemoSound h skSeed m →
      (queryTrace h (signTryLoopMemo skSeed tbl r0 msg fuel i m k)).Sublist
        (queryTrace h (signTryLoop skSeed tbl r0 msg fuel i)) := by
  intro fuel
  induction fuel with
  | zero => intro i m k _; exact List.Sublist.slnil
  | succ fuel ih =>
    intro i m k hm
    rw [signTryLoop_succ_eq]
    unfold signTryLoopMemo
    rw [queryTrace_query_bind, queryTrace_query_bind]
    refine List.Sublist.cons_cons _ ?_
    cases hd : decodeHMsgT tbl (h (wireHMsg (rAt r0 i) msg)) with
    | none => exact ih (i + 1) m k hm
    | some gd =>
      dsimp only
      have hch := (evalWithAnswerFn_bgsSignFtsM_spec h skSeed gd).1
      have hc := signHtLoopE_root_canon h skSeed gd.pos.toNat _ hch
      rw [← layerTgt_canon htbl gd.pos.isLt, ← evalWithAnswerFn_signHtLoopEG h skSeed tbl htbl _ D_LAYERS
        gd.pos.toNat _ [] [] [] [] le_rfl (gd_pos_bound gd)] at hc
      by_cases hs : memoSkip m gd.pos.toNat = true
      · rw [if_pos hs]
        obtain ⟨l, hl, hf⟩ := hm _ hs
        refine List.Sublist.trans (ih (i + 1) m k hm) (queryTrace_sublist_bind_right h _ _ ?_)
        refine queryTrace_sublist_bind_right h _ _ ?_
        cases hE : evalWithAnswerFn h (signHtLoopEG skSeed tbl (layerTgt tbl gd.pos.toNat) D_LAYERS gd.pos.toNat
            (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1 [] [] [] []) with
        | inl l' => exact List.Sublist.refl _
        | inr r => rw [hE] at hc; exact absurd hf (hc l hl)
      · rw [if_neg hs]
        refine queryTrace_bind_sublist h _ ?_
        refine queryTrace_bind_sublist h _ ?_
        cases hE : evalWithAnswerFn h (signHtLoopEG skSeed tbl (layerTgt tbl gd.pos.toNat) D_LAYERS gd.pos.toNat
            (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1 [] [] [] []) with
        | inl l =>
          rw [hE] at hc
          by_cases hk : k = REJ_CAP
          · simp only [hk, ↓reduceIte, queryTrace_pure]; exact List.nil_sublist _
          · simp only [hk, ↓reduceIte]
            exact ih (i + 1) _ (k + 1) (memoSound_add hm hc.1 hc.2)
        | inr r => exact List.Sublist.refl _

/-- Hence the memoized signer never spends more compressions than the frozen one, on every oracle. -/
theorem compBlocks_signTryLoopMemo_le (h : Hash) (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256)
    (htbl : TopCanon h skSeed tbl) (r0 : RVal) (msg : Message)
    (fuel i : Nat) (m : MemoPR) (k : Nat) (hm : MemoSound h skSeed m) :
    compBlocks h (signTryLoopMemo skSeed tbl r0 msg fuel i m k) ≤
      compBlocks h (signTryLoop skSeed tbl r0 msg fuel i) := by
  rw [compBlocks_eq_sum_queryTrace, compBlocks_eq_sum_queryTrace]
  exact sublist_sum_le ((queryTrace_signTryLoopMemo_sublist h skSeed tbl htbl r0 msg fuel i m k hm).map _)

/-- Successful memoized loops return an accepted trial exactly as the frozen loop does. -/
theorem evalWithAnswerFn_signTryLoopMemo_some (h : Hash) (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256)
    (htbl : TopCanon h skSeed tbl) (r0 : RVal) (msg : Message)
    (fuel i : Nat) (m : MemoPR) (k : Nat) (hm : MemoSound h skSeed m) (res : SignRes)
    (heq : evalWithAnswerFn h (signTryLoopMemo skSeed tbl r0 msg fuel i m k) = some res) :
    ∃ j gd, res.1 = rAt r0 j ∧ decodeHMsgT tbl (h (wireHMsg (rAt r0 j) msg)) = some gd ∧
      res.2.1 = (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).2 ∧
      evalWithAnswerFn h (signHtLoop skSeed (layerTgt tbl gd.pos.toNat) D_LAYERS gd.pos.toNat
        (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1 [] [] [] []) = some res.2.2 := by
  rcases evalWithAnswerFn_signTryLoopMemo_eq h skSeed tbl htbl r0 msg fuel i m k hm with h0 | he
  · rw [h0] at heq; cases heq
  · exact evalWithAnswerFn_signTryLoop_some h skSeed tbl htbl r0 msg fuel i res (he.symm.trans heq)

/-- **Transfer lemma for downstream proofs (SIGN-CAP).** The capped sign program either fails or returns exactly what
    the frozen v1 sign program returns, on every oracle. -/
theorem evalWithAnswerFn_signIdeal_eq_plain (h : Hash) (input : SecretKey × Message) :
    evalWithAnswerFn h (signIdeal input) = none ∨
      evalWithAnswerFn h (signIdeal input) = evalWithAnswerFn h (signIdealPlain input) := by
  rcases input with ⟨sk, msg⟩
  unfold signIdeal signIdealPlain
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  rcases evalWithAnswerFn_signTryLoopMemo_eq h (skSeedOf sk) _ (topTable_canon h (skSeedOf sk))
    (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg M_FTS 0 MemoPR.empty 0 (memoSound_empty h _) with h0 | he
  · left; rw [h0]; rfl
  · right; rw [he]

/-- A successful capped sign call returns the frozen v1 signature. -/
theorem evalWithAnswerFn_signIdeal_some (h : Hash) (input : SecretKey × Message) (sig : Bytes S_BYTES)
    (hs : evalWithAnswerFn h (signIdeal input) = some sig) :
    evalWithAnswerFn h (signIdealPlain input) = some sig := by
  rcases evalWithAnswerFn_signIdeal_eq_plain h input with h0 | he
  · rw [h0] at hs; cases hs
  · rw [← he]; exact hs

/-- The capped sign program never spends more compressions than the frozen one (`CompRefines` transfer). -/
theorem compBlocks_signIdeal_le_plain (h : Hash) (input : SecretKey × Message) :
    compBlocks h (signIdeal input) ≤ compBlocks h (signIdealPlain input) := by
  rcases input with ⟨sk, msg⟩
  unfold signIdeal signIdealPlain
  simp only [compBlocks_bind, compBlocks_hQuery, evalWithAnswerFn_hQuery]
  have := compBlocks_signTryLoopMemo_le h (skSeedOf sk) _ (topTable_canon h (skSeedOf sk))
    (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg M_FTS 0 MemoPR.empty 0 (memoSound_empty h _)
  generalize evalWithAnswerFn h (signTryLoopMemo (skSeedOf sk) (evalWithAnswerFn h (topTableM (skSeedOf sk)))
    (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg M_FTS 0 MemoPR.empty 0) = a at this ⊢
  generalize evalWithAnswerFn h (signTryLoop (skSeedOf sk) (evalWithAnswerFn h (topTableM (skSeedOf sk)))
    (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg M_FTS 0) = b at this ⊢
  rcases a with _ | ⟨_, _, _, _, _, _⟩ <;> rcases b with _ | ⟨_, _, _, _, _, _⟩ <;>
    simp only [compBlocks_pure] <;> omega

theorem honest_correct (h : Hash) (sk : SecretKey) (msg : Message)
    (pk : PublicKey) (sig : Bytes S_BYTES)
    (hkg : evalWithAnswerFn h (keygenIdeal sk) = some pk)
    (hsg : evalWithAnswerFn h (signIdeal (sk, msg)) = some sig) :
    evalWithAnswerFn h (verifyIdeal (msg, pk, sig)) = some () := by
  unfold keygenIdeal at hkg
  rw [evalWithAnswerFn_bind] at hkg
  generalize hkg_th : evalWithAnswerFn h (treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0) = kgRes at hkg
  rcases kgRes with ⟨topRoot, kgAuth, kgSv⟩
  simp only [evalWithAnswerFn_pure, Option.some.injEq] at hkg
  replace hsg := evalWithAnswerFn_signIdeal_some h (sk, msg) sig hsg
  unfold signIdealPlain at hsg
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hsg
  set r0 := rOfAns (h (wirePrfMsg (skPrfOf sk) msg))
  set tbl := evalWithAnswerFn h (topTableM (skSeedOf sk)) with htbl_def
  have htbl : TopCanon h (skSeedOf sk) tbl := topTable_canon h (skSeedOf sk)
  cases hf : evalWithAnswerFn h (signTryLoop (skSeedOf sk) tbl r0 msg M_FTS 0) with
  | none => rw [hf] at hsg; simp at hsg
  | some res =>
    rw [hf] at hsg
    rcases res with ⟨r, fts, s1s, oths, auths, ctrsHt⟩
    simp only [evalWithAnswerFn_pure, Option.some.injEq] at hsg
    obtain ⟨j, gd, hr, hdecHMsg, hfts, hht⟩ :=
      evalWithAnswerFn_signTryLoop_some h (skSeedOf sk) tbl htbl r0 msg M_FTS 0 _ hf
    dsimp only at hr hfts hht
    set tg := layerTgt tbl gd.pos.toNat with htg_def
    set ftsRes := evalWithAnswerFn h (bgsSignFtsM (skSeedOf sk) gd)
    set pSig := mkParsedSig r fts s1s oths auths ctrsHt with hpSig
    have hftsSpec := evalWithAnswerFn_bgsSignFtsM_spec h (skSeedOf sk) gd
    have htopEq0 : topRoot = (evalWithAnswerFn h (treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0)).1 := by
      rw [hkg_th]
    have hposB4 : gd.pos.toNat < remPosBound D_LAYERS := gd_pos_bound gd
    obtain ⟨_, _, _, _, _, _, hlenA, _, hR1, hRo, hRa, hRc, hver⟩ :=
      signHtLoop_spec h (skSeedOf sk) tg topRoot htopEq0 D_LAYERS gd.pos.toNat ftsRes.1 [] [] [] [] _ le_rfl
        hposB4 (by simp [D_LAYERS]) (by simp [D_LAYERS, htOthBase]) (by simp [D_LAYERS, htAuthBase])
        (by simp [D_LAYERS]) hht
    have hfitsF : EncodableFull pSig := by
      refine ⟨fun l => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
      · exact Nat.mod_lt _ (htWireRadix_pos _)
      · show InStep1 (if k.val < 9 then fts.getD (bgsLayerSigBase k.val + 5) 0 else s1s.getD (k.val - 9) 0)
        have hk := k.isLt
        unfold STEP1_SLOTS at hk
        split_ifs with hk9
        · rw [hfts]
          exact hftsSpec.2.2.2.1 _ (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
        · exact hR1 (fun i hi => absurd hi (by simp)) _ (by unfold D_LAYERS; omega)
      · show InChain (if k.val < 45 then fts.getD (bgsLayerSigBase (k.val / 5) + k.val % 5) 0
          else oths.getD (k.val - 45) 0)
        have hk := k.isLt
        unfold CHAIN_SLOTS at hk
        split_ifs with hk45
        · rw [hfts]
          exact hftsSpec.2.2.1 _ (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
            (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
        · exact hRo (fun i hi => absurd hi (by simp)) _ (by omega)
      · show InMerkle (if k.val < 4 then fts.getD (54 + k.val) 0 else auths.getD (k.val - 4) 0)
        have hk := k.isLt
        unfold MERKLE_SLOTS at hk
        split_ifs with hk4
        · rw [hfts]
          exact hftsSpec.2.2.2.2.1 _ (by omega) (by omega)
        · exact hRa (fun i hi => absurd hi (by simp)) _ (by omega)
    have hfits : Encodable (topStripSig pSig) := encodable_topStripSig hfitsF
    have h40in : InMerkle (pSig.merkle ⟨GC_SLOT, by decide⟩) := hfitsF.2.2.2 _
    -- the signer's slot-40 node is the top-table level-8 sibling of the top leaf
    have hhtG : evalWithAnswerFn h (signHtLoopG (skSeedOf sk) tbl tg D_LAYERS gd.pos.toNat ftsRes.1 [] [] [] []) =
        some (s1s, oths, auths, ctrsHt) := by
      rw [evalWithAnswerFn_signHtLoopG h (skSeedOf sk) tbl htbl tg D_LAYERS gd.pos.toNat _ [] [] [] [] le_rfl hposB4]
      exact hht
    obtain ⟨pre, hpre⟩ := signHtLoopG_auth_top h (skSeedOf sk) tbl tg D_LAYERS gd.pos.toNat _ [] [] [] [] _
      (by decide) le_rfl hhtG
    dsimp only at hpre
    have hlenTop : (topAuthOf tbl (topLeafOf D_LAYERS gd.pos.toNat)).length = 9 := by
      simp [topAuthOf, htHeight]
    have hlen37 : auths.length = 37 := hlenA
    have hpreLen : pre.length = 28 := by
      have := congrArg List.length hpre
      rw [List.length_append, hlenTop, hlen37] at this; omega
    have h40 : pSig.merkle ⟨GC_SLOT, by decide⟩ =
        merkleNodeOf (tbl GC_LEVEL ((topLeafOf D_LAYERS gd.pos.toNat / 2 ^ GC_LEVEL) ^^^ 1)) := by
      show (if (40 : Nat) < 4 then fts.getD (54 + 40) 0 else auths.getD (40 - 4) 0) = _
      rw [if_neg (by decide), hpre, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpreLen]
      simp only [show (40 - 4 - 28 : Nat) = 8 by decide, topAuthOf, GC_LEVEL]
      rw [List.getElem?_map, List.getElem?_range (by simp [htHeight])]
      rfl
    have hleafTop : topLeafOf D_LAYERS gd.pos.toNat = gd.pos.toNat / 2 ^ htBitOffset 3 := by
      have hp := gd.inRange
      simp only [POS_LIMIT, HT_INST] at hp
      simp only [topLeafOf, D_LAYERS, htBitOffset, htHeight, Nat.reduceSub, Nat.sub_zero, Nat.reducePow]
      omega
    have hnode : pSig.merkle ⟨GC_SLOT, by decide⟩ = topNodeOf tbl gd.pos.toNat := by
      rw [h40, hleafTop]; rfl
    have hgate : decodeHMsgLo (h (wireHMsg r msg)) = some gd ∧
        gateC16 (h (wireHMsg r msg)) = gcTargetOf pSig := by
      rw [hr]
      unfold decodeHMsgT at hdecHMsg
      obtain ⟨h1, h2⟩ := decodeHMsgLo_of_target (gcLow_lt _) hdecHMsg
      refine ⟨h1, h2.trans ?_⟩
      have hposEq : (extractPos (h (wireHMsg (rAt r0 j) msg))).toNat = gd.pos.toNat := by
        rw [decodeHMsg_pos hdecHMsg, extractPos_gateXor]
      try unfold gateTgt
      unfold gcTargetOf
      rw [hposEq, h40, hleafTop]
    -- the verifier's collected digits are the signer's layer targets, i.e. the layer digits of the node
    have htgs : tgPrefix tg D_LAYERS = topDigitsOf pSig := by
      unfold topDigitsOf
      rw [hnode, htg_def]
      exact tgPrefix_four_layerTgt tbl gd.pos.toNat
    set ws := wireOf (topStripSig pSig) with hws_def
    have hrec : topRecomp ⟨(carryOfW (h (wireHMsg r msg)) ws).gate, (carryOfW (h (wireHMsg r msg)) ws).raw,
        tgPrefix tg D_LAYERS, (carryOfW (h (wireHMsg r msg)) ws).sq⟩ = some (pSig.merkle ⟨GC_SLOT, by decide⟩) := by
      have h1 : (carryOfW (h (wireHMsg r msg)) ws).gate = gcTargetOf pSig := hgate.2
      rw [h1, htgs]
      exact topRecomp_topStripSig h40in
    rw [← hsg]
    unfold verifyIdeal
    dsimp only
    rw [decodeSigW_of_decodeSig (decodeSig_encodeSig _ hfits)]
    dsimp only
    unfold verifyCore
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hrS : (wireOf (topStripSig pSig)).p.r = r := rfl
    rw [hrS, hgate.1]
    simp only [evalWithAnswerFn_bind]
    have hpS : (wireOf (topStripSig pSig)).p = topStripSig pSig := rfl
    rw [hpS, bgsNodesOf_topStripSig]
    have hftsNodes : ∀ k : Fin TOTAL_NODES, k.val < FTS_NODES → bgsNodesOf pSig k = ftsRes.2.getD k.val 0 :=
      fun k hk => by rw [← hfts]; exact bgsNodesOf_mk _ _ _ _ _ _ k (by unfold FTS_NODES at hk; exact hk)
    rw [hftsSpec.2.2.2.2.2 (bgsNodesOf pSig) hftsNodes]
    have hagree : ∀ l, D_LAYERS - D_LAYERS ≤ l → l < D_LAYERS →
        HtAgree (topFillSig (topStripSig pSig) (pSig.merkle ⟨GC_SLOT, by decide⟩)) (s1s, oths, auths, ctrsHt) l := by
      intro l _ hl
      rw [topFillSig_strip]
      refine ⟨htStep1Of_mk _ _ _ _ _ _ hl, fun _ => rfl, ?_, ?_⟩
      · exact htOthersOf_mk _ _ _ _ _ _ hl (by simp) (fun i hi => by simp [hi])
      · exact htAuthOf_mk _ _ _ _ _ _ hl (by simp) (fun i hi => by simp [hi])
    have hv := hver (topStripSig pSig) (carryOfW (h (wireHMsg r msg)) ws) (pSig.merkle ⟨GC_SLOT, by decide⟩)
      hagree hrec (by decide)
    rw [Nat.sub_self, tgPrefix_zero] at hv
    change evalWithAnswerFn h (match evalWithAnswerFn h (verifyHtLoop (topStripSig pSig)
      (carryOfW (h (wireHMsg r msg)) ws) D_LAYERS gd.pos.toNat ftsRes.1 []) with
      | none => pure none
      | some tr => if pkRootOf tr = pk then pure (some ()) else pure none) = some ()
    rw [hv]
    simp only [evalWithAnswerFn_pure, hkg, ↓reduceIte]

/-! ### The honest verifier's digits (for the security port)

On an honest run the verifier's probe at layer `l` decodes the signer's counter to the signer's word and the
target digit `layerTgt tbl pos l` (digit `l` of `auth[3][8]`), so the collected digits are `topDigitsOf` of the
signer's full view and the recomposition rebuilds `auth[3][8]` exactly (`topRecomp_topStripSig`). -/

theorem probeHWots_target {h : Hash} {l tree leaf c t : Nat} {cur : Node × Node} {v : WotsDigits}
    (hc : c < htMaxCtr l) (hdec : decodeTargetC l t (h (wireHWots l tree leaf c cur.1 cur.2)) = some v) :
    evalWithAnswerFn h (probeHWots l tree leaf c cur) = some (v, t) :=
  evalWithAnswerFn_probeHWots_of hc ((decodeTargetC_some_iff _ _ _ _).mp hdec)

end ShrincsGolfCandidate.Bgs4.Scheme
