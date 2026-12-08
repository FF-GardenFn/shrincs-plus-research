-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.Params
import ShrincsGolfCandidate.M167_2832.Wire
import ShrincsGolfCandidate.M167_2832.BgsCode
import ShrincsGolfCandidate.M167_2832.HMsgCode
import ShrincsGolfCandidate.M167_2832.WotsCode
import ShrincsGolfCandidate.M167_2832.Codec

/-!
# `M167_2832` Ideal Functional Specification (`Scheme.lean`)

Pilot `OracleComp HashSpec` functional specification (2,831-byte wire):
- Keygen: build the ordinary 512-leaf L3 tree to its two halves. Search the fixed right
  padding interval, then return the low 128 bits of the final hash, or fail on exhaustion.
- BGS-CC FTS (`u = 16`, `R = 12` rounds): `r = 11` `L = 2` guarded+`lgt` (4 leaves, 2 PRFs, guard depth 2
  cap 20, `st = 0` → `step1NodeOf`), `r = 0..10` `L = 4` guardless (`wireBgsLeafGL` with Sparse De Bruijn
  `baseChild = (ow % 16) * 16 + lf`), `r = 0` root `merkleNodeOf`, 4-level binary Merkle tree with merged root.
- Hypertree (`D = 4`, `H = [10, 10, 9, 9]`, `N = [992, 992, 512, 416]`): upfront frozen L3 heap (392,638 baseline blocks plus two per nonzero trial),
  `H_msg` top-tree gate carry (`T_msg = 83,531`), full-capacity `C = 1` unranked WOTS+C carry
  (`T_l = [52410, 52410, 39270, 52410]`), `MemoPR` (`badL3`, `badL2`) with `REJ_CAP = 19` and
  `HMSG_MAX_TRIALS = 2^26`, and a verifier costing at most 2,322 compressions (`verifyIdeal`).
-/

namespace ShrincsGolfCandidate.M167_2832.Scheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open scoped BigOperators

/-! ### Core `OracleComp HashSpec` Primitives & Compression Counter -/

def hQuery (q : Query) : OracleComp HashSpec (BitVec 256) := HashSpec.query q

def searchLoop {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β) :
    Nat → Nat → OracleComp HashSpec (Option (Nat × β))
  | 0, _ => pure none
  | fuel + 1, ctr => do
      let ans ← hQuery (inputs ctr)
      match decode ans with
      | some v => pure (some (ctr, v))
      | none => searchLoop inputs decode fuel (ctr + 1)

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

/-! ### BGS-CC Guard Chains & Ideal Owner Trees (`u = 16`, `R = 12`) -/

/-- Guard-step reduction: ONLY `ri = 11, depth = 2, st = 0` produces a `step1NodeOf` (`M_1 = 241·2^121`);
    every other guard step reduces to `chainNodeOf` (`M_c = 167·2^121`). -/
def bgsGuardRed (ri depth st : Nat) (ans : BitVec 256) : Node :=
  if ri = 11 ∧ depth = 2 ∧ st = 0 then step1NodeOf ans else chainNodeOf ans

/-- Apply `steps` BGS guard-chain steps starting from `start` on `nd`. -/
def bgsGuardChainM (pos ri owner depth nodeIdx : Nat) :
    Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, steps + 1, nd => do
      let ans ← hQuery (wireBgsGuard pos ri owner depth nodeIdx start nd)
      bgsGuardChainM pos ri owner depth nodeIdx (start + 1) steps (bgsGuardRed ri depth start ans)

theorem bgsGuardChainM_add (pos ri owner depth nodeIdx : Nat) :
    ∀ s1 s2 start nd,
      (do let mid ← bgsGuardChainM pos ri owner depth nodeIdx start s1 nd
          bgsGuardChainM pos ri owner depth nodeIdx (start + s1) s2 mid) =
      bgsGuardChainM pos ri owner depth nodeIdx start (s1 + s2) nd := by
  intro s1
  induction s1 with
  | zero => intro s2 start nd; simp [bgsGuardChainM]
  | succ s1 ih =>
    intro s2 start nd
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]
    simp only [bgsGuardChainM, bind_assoc]
    congr 1; funext ans
    rw [show start + (s1 + 1) = (start + 1) + s1 by omega]
    exact ih s2 (start + 1) (bgsGuardRed ri depth start ans)

theorem compBlocks_bgsGuardChainM (h : Hash) (pos ri owner depth nodeIdx : Nat) :
    ∀ steps start nd,
      compBlocks h (bgsGuardChainM pos ri owner depth nodeIdx start steps nd) = steps := by
  intro steps
  induction steps with
  | zero => intro start nd; rfl
  | succ steps ih =>
    intro start nd
    rw [bgsGuardChainM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsGuard, ih]
    omega

/-- Run a BGS guard chain of length `cap`, optionally saving the intermediate node at `cap - e`. -/
def bgsGuardWithSave (pos ri owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) : OracleComp HashSpec (Node × Option Node) :=
  match saveE with
  | none => do
      let e ← bgsGuardChainM pos ri owner depth nodeIdx 0 cap nd
      pure (e, none)
  | some v => do
      let pre := cap - v
      let mid ← bgsGuardChainM pos ri owner depth nodeIdx 0 pre nd
      let e ← bgsGuardChainM pos ri owner depth nodeIdx pre v mid
      pure (e, some mid)

/-- Build the 4 leaves of a round-11 (`L = 2` G+`lgt`) owner via 2 PRF calls + depth-2 guard chains. -/
def bgsRound11LeavesM (skSeed : BitVec 128) (pos owner : Nat)
    (activeLeaf : Option Nat) (d2 : Nat) :
    Nat → List Node → Option Node → OracleComp HashSpec (List Node × Option Node)
  | 0, acc, sv => pure (acc.reverse, sv)
  | rem + 1, acc, sv => do
      let p := 2 - (rem + 1)
      let prf ← hQuery (wireBgsPrf pos 11 owner p skSeed)
      let s0 := seedNode (prf.extractLsb' 0 128)
      let s1 := seedNode (prf.extractLsb' 128 128)
      let lf0 := 2 * p
      let lf1 := 2 * p + 1
      let save0 := if activeLeaf = some lf0 then some d2 else none
      let (e0, g0) ← bgsGuardWithSave pos 11 owner 2 lf0 (capL 2) save0 s0
      let save1 := if activeLeaf = some lf1 then some d2 else none
      let (e1, g1) ← bgsGuardWithSave pos 11 owner 2 lf1 (capL 2) save1 s1
      let sv' := g1.orElse (fun _ => g0.orElse (fun _ => sv))
      bgsRound11LeavesM skSeed pos owner activeLeaf d2 rem (e1 :: e0 :: acc) sv'

/-- Build the 16 guardless leaves of a round `ri ∈ 0..10` (`L = 4` GL) owner using Sparse De Bruijn
    child roots `nextRoots[(owner % 16) * 16 + lf]`. -/
def bgsRoundGLLeavesM (pos ri owner : Nat) (nextRoots : List Node) :
    Nat → List Node → OracleComp HashSpec (List Node)
  | 0, acc => pure acc.reverse
  | rem + 1, acc => do
      let lf := 16 - (rem + 1)
      let baseChild := (owner % 16) * 16
      let nr := nextRoots.getD (baseChild + lf) 0
      let ans ← hQuery (wireBgsLeafGL pos ri owner lf nr)
      bgsRoundGLLeavesM pos ri owner nextRoots rem (chainNodeOf ans :: acc)

/-- Guard every node at level `d` of a BGS owner tree left-to-right, saving the sibling `sibPos`. -/
def bgsEdgeGuardListM (pos ri owner d cap : Nat) (sibPos : Option Nat) (ed : Nat) :
    Nat → List Node → List Node → Option Node → OracleComp HashSpec (List Node × Option Node)
  | _, [], acc, sv => pure (acc.reverse, sv)
  | j, nd :: rest, acc, sv => do
      let saveE := if sibPos = some j then some ed else none
      let (e, mid) ← bgsGuardWithSave pos ri owner d j cap saveE nd
      bgsEdgeGuardListM pos ri owner d cap sibPos ed (j + 1) rest (e :: acc) (mid.orElse (fun _ => sv))

/-- Merge adjacent guarded nodes at level `d` into `wireBgsNode` parents (`merkleNodeOf` iff `ri = 0 ∧ d = 0`). -/
def bgsNodeMergeListM (pos ri owner d : Nat) :
    Nat → List Node → List Node → OracleComp HashSpec (List Node)
  | _, [], acc => pure acc.reverse
  | _, [_], acc => pure acc.reverse
  | p, l :: r :: rest, acc => do
      let mh ← hQuery (wireBgsNode pos ri owner d p l r)
      let nd := if ri = 0 ∧ d = 0 then merkleNodeOf mh else chainNodeOf mh
      bgsNodeMergeListM pos ri owner d (p + 1) rest (nd :: acc)

/-- Climb `rem` levels of a BGS owner tree bottom-up (`k` from `0` to `L - 1`, `d = L - 1 - k`).
    Returns `(topNodes, edges)` with `edges` ordered by depth `d = 0, 1, ..., L - 1`. -/
def bgsClimbOwnerM (pos ri owner L : Nat) (activeLeaf : Option Nat) (digs : List Nat) :
    Nat → Nat → List Node → List Node → OracleComp HashSpec (List Node × List Node)
  | 0, _, cur, edges => pure (cur, edges)
  | rem + 1, k, cur, edges => do
      let d := L - 1 - k
      let cap := bgsRoundCap ri d
      let sibPos := activeLeaf.map (fun al => (al / 2 ^ k) ^^^ 1)
      let ed := digs.getD d 0
      let (edgeOut, saved) ← bgsEdgeGuardListM pos ri owner d cap sibPos ed 0 cur [] none
      let nxt ← bgsNodeMergeListM pos ri owner d 0 edgeOut []
      bgsClimbOwnerM pos ri owner L activeLeaf digs rem (k + 1) nxt (saved.getD 0 :: edges)

/-- Full BGS owner build (`ri = 11`: `L = 2` G+`lgt`; `ri ∈ 0..10`: `L = 4` GL).
    Returns `(root, outGuard, outEdges)` where `outEdges` has length `L` ordered by `d = 0..L-1`. -/
def bgsBuildOwnerM (skSeed : BitVec 128) (pos ri owner : Nat) (nextRoots : List Node)
    (activeLeaf : Option Nat) (digs : List Nat) :
    OracleComp HashSpec (Node × Option Node × List Node) := do
  let L := bgsRoundL ri
  let (cur, outGuard) ←
    if ri = 11 then
      bgsRound11LeavesM skSeed pos owner activeLeaf (digs.getD 2 0) 2 [] none
    else do
      let leaves ← bgsRoundGLLeavesM pos ri owner nextRoots 16 []
      pure (leaves, none)
  let (top, outEdges) ← bgsClimbOwnerM pos ri owner L activeLeaf digs L 0 cur []
  pure (top.getD 0 0, outGuard, outEdges)

/-- Build all `nOwners` owners of BGS round `ri` in order `0 .. nOwners - 1`. -/
def bgsBuildRoundOwnersM (skSeed : BitVec 128) (pos ri nOwners openOwner targetLeaf : Nat)
    (nextRoots : List Node) (digs : List Nat) :
    Nat → List Node → Option Node → List Node →
      OracleComp HashSpec (List Node × Option Node × List Node)
  | 0, roots, gd, eds => pure (roots.reverse, gd, eds)
  | rem + 1, roots, gd, eds => do
      let ow := nOwners - (rem + 1)
      let act := if ow = openOwner then some targetLeaf else none
      let (rt, owGd, owEds) ← bgsBuildOwnerM skSeed pos ri ow nextRoots act digs
      let gd' := if ow = openOwner then owGd else gd
      let eds' := if ow = openOwner then owEds else eds
      bgsBuildRoundOwnersM skSeed pos ri nOwners openOwner targetLeaf nextRoots digs rem (rt :: roots) gd' eds'

/-- Build middle BGS rounds `ri = 10` down to `1` bottom-up (`rem = 10` builds `10, 9, ..., 1`). -/
def bgsBuildMiddleRoundsM (skSeed : BitVec 128) (gd : GoodDigest) :
    Nat → List Node → List Node → OracleComp HashSpec (List Node × List Node)
  | 0, nextRoots, edgesAcc => pure (nextRoots, edgesAcc)
  | rem + 1, nextRoots, edgesAcc => do
      let ri := rem + 1
      let digs := gd.roundDigits ri
      let (curRoots, _, eds) ←
        bgsBuildRoundOwnersM skSeed gd.posNat ri 256 (gd.owner ri) (gd.leaf ri) nextRoots digs 256 [] none []
      bgsBuildMiddleRoundsM skSeed gd rem curRoots (eds ++ edgesAcc)

/-- Pairwise Merkle merge of BGS top-level owner roots (`wireBgsMerkle`). -/
def bgsMerklePairM (pos k : Nat) :
    Nat → List Node → List Node → OracleComp HashSpec (List Node)
  | _, [], acc => pure acc.reverse
  | _, [_], acc => pure acc.reverse
  | p, l :: r :: rest, acc => do
      let ans ← hQuery (wireBgsMerkle pos k p l r)
      bgsMerklePairM pos k (p + 1) rest (merkleNodeOf ans :: acc)

/-- Reduce `16` layer-0 BGS owner roots through `3` binary Merkle levels (`k = 0, 1, 2`),
    returning `(top2, auth3)` where `top2` has length 2 and `auth3` has length 3. -/
def bgsMerkleReduceM (pos : Nat) :
    Nat → Nat → Nat → List Node → List Node → OracleComp HashSpec (List Node × List Node)
  | 0, _, _, cur, auth => pure (cur, auth.reverse)
  | rem + 1, k, idx, cur, auth => do
      let sib := cur.getD (idx ^^^ 1) 0
      let nxt ← bgsMerklePairM pos k 0 cur []
      bgsMerkleReduceM pos rem (k + 1) (idx / 2) nxt (sib :: auth)

/-- Full BGS-CC FTS signing (`r = 11` down to `0` + 4-level top Merkle with merged root).
    Returns `((curLeft, curRight), step1Guard, bgsEdges46, bgsMerkle4)`. -/
def bgsSignFtsM (skSeed : BitVec 128) (gd : GoodDigest) :
    OracleComp HashSpec ((Node × Node) × Node × List Node × List Node) := do
  let (roots11, gd11, eds11) ←
    bgsBuildRoundOwnersM skSeed gd.posNat 11 256 (gd.owner 11) (gd.leaf 11) [] (gd.roundDigits 11) 256 [] none []
  let (roots1, edsMid) ← bgsBuildMiddleRoundsM skSeed gd 10 roots11 eds11
  let (roots0, _, eds0) ←
    bgsBuildRoundOwnersM skSeed gd.posNat 0 16 gd.uInit.val (gd.leaf 0) roots1 (gd.roundDigits 0) 16 [] none []
  let (top2, auth3) ← bgsMerkleReduceM gd.posNat (BGS_U_LOG - 1) 0 gd.uInit.val roots0 []
  let topSib := top2.getD ((gd.uInit.val / 2 ^ (BGS_U_LOG - 1)) ^^^ 1) 0
  pure ((top2.getD 0 0, top2.getD 1 0), gd11.getD 0, eds0 ++ edsMid, auth3 ++ [topSib])

/-! ### BGS-CC FTS Verification -/

/-- Slice `len` entries starting at `off` from `p.chains`. -/
def sliceChains (p : ParsedSig) (off len : Nat) : List Node :=
  (List.range len).map fun i =>
    if h : off + i < N_CHAINS then p.chains ⟨off + i, h⟩ else 0

/-- Slice `len` entries starting at `off` from `p.merkle`. -/
def sliceMerkle (p : ParsedSig) (off len : Nat) : List Node :=
  (List.range len).map fun i =>
    if h : off + i < N_MERKLE_UNCARRY then p.merkle ⟨off + i, h⟩ else 0

/-- Edge slice offset in `p.chains` (`0..45`) for BGS round `ri ∈ 0..11`. -/
def bgsRoundEdgeOff (ri : Nat) : Nat :=
  if ri = 0 then 0 else if ri = 11 then 44 else 4 + 4 * (ri - 1)

/-- Verify `rem` levels of a BGS owner tree bottom-up (`k = 0..L-1`, `d = L - 1 - k`). -/
def bgsVerifyOwnerClimbM (pos ri owner L : Nat) (eds : List Node) (ds : List Nat) :
    Nat → Nat → Nat → Node → OracleComp HashSpec Node
  | 0, _, _, cur => pure cur
  | rem + 1, k, idx, cur => do
      let d := L - 1 - k
      let cap := bgsRoundCap ri d
      let ed := ds.getD d 0
      let sibIdx := idx ^^^ 1
      let gCur ← bgsGuardChainM pos ri owner d idx 0 cap cur
      let gSib ← bgsGuardChainM pos ri owner d sibIdx (cap - ed) ed (eds.getD d 0)
      let left := if idx % 2 = 0 then gCur else gSib
      let right := if idx % 2 = 0 then gSib else gCur
      let mh ← hQuery (wireBgsNode pos ri owner d (idx / 2) left right)
      let nxt := if ri = 0 ∧ d = 0 then merkleNodeOf mh else chainNodeOf mh
      bgsVerifyOwnerClimbM pos ri owner L eds ds rem (k + 1) (idx / 2) nxt

/-- Verify one BGS round `ri ∈ 0..11` given `childRoot` (unused at `ri = 11`). -/
def bgsVerifyRoundM (gd : GoodDigest) (p : ParsedSig) (ri : Nat) (childRoot : Node) :
    OracleComp HashSpec Node := do
  let L := bgsRoundL ri
  let ds := gd.roundDigits ri
  let ow := gd.owner ri
  let lf := gd.leaf ri
  let eds := sliceChains p (bgsRoundEdgeOff ri) L
  let leafNd ←
    if ri = 11 then
      let d2 := ds.getD 2 0
      bgsGuardChainM gd.posNat 11 ow 2 lf (capL 2 - d2) d2 (p.step1 ⟨0, by decide⟩)
    else do
      let ans ← hQuery (wireBgsLeafGL gd.posNat ri ow lf childRoot)
      pure (chainNodeOf ans)
  bgsVerifyOwnerClimbM gd.posNat ri ow L eds ds L 0 lf leafNd

/-- Verify BGS rounds `rem - 1` down to `0` (`rem = 12` verifies `11, 10, ..., 0`). -/
def bgsVerifyRoundsM (gd : GoodDigest) (p : ParsedSig) :
    Nat → Node → OracleComp HashSpec Node
  | 0, cur => pure cur
  | rem + 1, childRoot => do
      let nxt ← bgsVerifyRoundM gd p rem childRoot
      bgsVerifyRoundsM gd p rem nxt

/-- Climb the 3 hashed levels of the layer-0 BGS Merkle tree (`k = 0, 1, 2`). -/
def bgsVerifyMerkleM (pos : Nat) :
    Nat → Nat → List Node → Node → OracleComp HashSpec Node
  | _, _, [], cur => pure cur
  | k, idx, sib :: rest, cur => do
      let left := if idx % 2 = 0 then cur else sib
      let right := if idx % 2 = 0 then sib else cur
      let ans ← hQuery (wireBgsMerkle pos k (idx / 2) left right)
      bgsVerifyMerkleM pos (k + 1) (idx / 2) rest (merkleNodeOf ans)

/-- Full BGS-CC FTS verification (`544` blocks): returns merged `(curLeft, curRight)`. -/
def bgsVerifyFtsM (gd : GoodDigest) (p : ParsedSig) : OracleComp HashSpec (Node × Node) := do
  let owner0Root ← bgsVerifyRoundsM gd p BGS_ROUNDS 0
  let auth3 := sliceMerkle p 0 (BGS_U_LOG - 1)
  let curM ← bgsVerifyMerkleM gd.posNat 0 gd.uInit.val auth3 owner0Root
  let topSib := p.merkle ⟨BGS_U_LOG - 1, by decide⟩
  let uTopBit := (gd.uInit.val / 2 ^ (BGS_U_LOG - 1)) % 2
  pure (if uTopBit = 0 then (curM, topSib) else (topSib, curM))

/-! ### Hypertree WOTS+C Primitives (`D = 4`, `H = [10,10,9,9]`, `N = [992,992,512,416]`) -/

/-- HT WOTS chain-step reduction: step `0` → `step1NodeOf` (`M_1`), later steps → `chainNodeOf` (`M_c`). -/
def chainRed (st : Nat) (ans : BitVec 256) : Node :=
  if st = 0 then step1NodeOf ans else chainNodeOf ans

/-- Apply `steps` HT WOTS chain steps starting from `start` on `nd`. -/
def htChainM (layer tree leaf ch : Nat) : Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, steps + 1, nd => do
      let ans ← hQuery (wireF layer tree leaf ch start nd)
      htChainM layer tree leaf ch (start + 1) steps (chainRed start ans)

theorem htChainM_add (layer tree leaf ch : Nat) :
    ∀ s1 s2 start nd,
      (do let mid ← htChainM layer tree leaf ch start s1 nd
          htChainM layer tree leaf ch (start + s1) s2 mid) =
      htChainM layer tree leaf ch start (s1 + s2) nd := by
  intro s1
  induction s1 with
  | zero => intro s2 start nd; simp [htChainM]
  | succ s1 ih =>
    intro s2 start nd
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]
    simp only [htChainM, bind_assoc]
    congr 1; funext ans
    rw [show start + (s1 + 1) = (start + 1) + s1 by omega]
    exact ih s2 (start + 1) (chainRed start ans)

theorem compBlocks_htChainM (h : Hash) (layer tree leaf ch : Nat) :
    ∀ steps start nd,
      compBlocks h (htChainM layer tree leaf ch start steps nd) = steps := by
  intro steps
  induction steps with
  | zero => intro start nd; rfl
  | succ steps ih =>
    intro start nd
    rw [htChainM, compBlocks_bind, compBlocks_hQuery, blocks_wireF, ih]
    omega

/-- Compute one chain in `htLeafM`: full `W - 1` steps, optionally saving intermediate node at `(W - 1) - d`. -/
def htLeafOneChainM (layer tree lf ch : Nat) (digs : Option WotsDigits) (sd : Node) :
    OracleComp HashSpec (Node × Option Node) := do
  let maxStep := htW layer - 1
  match digs with
  | none => do
      let e ← htChainM layer tree lf ch 0 maxStep sd
      pure (e, none)
  | some v => do
      let d := wotsNat v ch
      let pre := maxStep - d
      let mid ← htChainM layer tree lf ch 0 pre sd
      let e ← htChainM layer tree lf ch pre d mid
      pure (e, some mid)

/-- Compute all chain pairs `pair = 0 .. nPairs - 1` of a WOTS+C leaf. -/
def htLeafPairsM (skSeed : BitVec 128) (layer tree lf nPairs : Nat) (digs : Option WotsDigits) :
    Nat → List Node → List Node → OracleComp HashSpec (List Node × List Node)
  | 0, endsAcc, midsAcc => pure (endsAcc.reverse, midsAcc.reverse)
  | rem + 1, endsAcc, midsAcc => do
      let pair := nPairs - (rem + 1)
      let prf ← hQuery (wirePrfHt layer tree lf pair skSeed)
      let s0 := seedNode (prf.extractLsb' 0 128)
      let s1 := seedNode (prf.extractLsb' 128 128)
      let c0 := 2 * pair
      let c1 := 2 * pair + 1
      let (e0, m0) ←
        if c0 < htL layer then htLeafOneChainM layer tree lf c0 digs s0 else pure (0, none)
      let ends1 := if c0 < htL layer then e0 :: endsAcc else endsAcc
      let mids1 := if c0 < htL layer then (match m0 with | some m => m :: midsAcc | none => midsAcc) else midsAcc
      let (e1, m1) ←
        if c1 < htL layer then htLeafOneChainM layer tree lf c1 digs s1 else pure (0, none)
      let ends2 := if c1 < htL layer then e1 :: ends1 else ends1
      let mids2 := if c1 < htL layer then (match m1 with | some m => m :: mids1 | none => mids1) else mids1
      htLeafPairsM skSeed layer tree lf nPairs digs rem ends2 mids2

/-- Full WOTS+C leaf (`ht_leaf`): returns `(rawLeafHash, mids)`. -/
def htLeafM (skSeed : BitVec 128) (layer tree lf : Nat) (digs : Option WotsDigits) :
    OracleComp HashSpec (BitVec 256 × List Node) := do
  let nPairs := (htL layer + 1) / 2
  let (ends, mids) ← htLeafPairsM skSeed layer tree lf nPairs digs nPairs [] []
  let raw ← hQuery (wireWotsLeaf layer tree lf ends)
  pure (raw, mids)

/-- L3 signing shortcut (`ht_leaf_skip`): computes only the `pre = (W - 1) - digs[c]` chain prefixes
    for the target leaf (no remaining steps, no `wireWotsLeaf`). -/
def htLeafSkipPairsM (skSeed : BitVec 128) (layer tree lf nPairs : Nat) (digs : WotsDigits) :
    Nat → List Node → OracleComp HashSpec (List Node)
  | 0, midsAcc => pure midsAcc.reverse
  | rem + 1, midsAcc => do
      let pair := nPairs - (rem + 1)
      let prf ← hQuery (wirePrfHt layer tree lf pair skSeed)
      let s0 := seedNode (prf.extractLsb' 0 128)
      let s1 := seedNode (prf.extractLsb' 128 128)
      let c0 := 2 * pair
      let c1 := 2 * pair + 1
      let maxStep := htW layer - 1
      let mids1 ←
        if c0 < htL layer then do
          let m0 ← htChainM layer tree lf c0 0 (maxStep - wotsNat digs c0) s0
          pure (m0 :: midsAcc)
        else pure midsAcc
      let mids2 ←
        if c1 < htL layer then do
          let m1 ← htChainM layer tree lf c1 0 (maxStep - wotsNat digs c1) s1
          pure (m1 :: mids1)
        else pure mids1
      htLeafSkipPairsM skSeed layer tree lf nPairs digs rem mids2

def htLeafSkipM (skSeed : BitVec 128) (layer tree lf : Nat) (digs : WotsDigits) :
    OracleComp HashSpec (List Node) :=
  let nPairs := (htL layer + 1) / 2
  htLeafSkipPairsM skSeed layer tree lf nPairs digs nPairs []

/-- Secret-pad leaf (`ht_pad_leaf`, for `lf ≥ htN layer`): 1 PRF call → 2-endpoint `wireWotsLeaf`. -/
def htPadLeafM (skSeed : BitVec 128) (layer tree lf : Nat) : OracleComp HashSpec (BitVec 256) := do
  let prf ← hQuery (wirePrfHt layer tree lf 0 skSeed)
  let s0 := seedNode (prf.extractLsb' 0 128)
  let s1 := seedNode (prf.extractLsb' 128 128)
  hQuery (wireWotsLeaf layer tree lf [s0, s1])

/-! ### Upfront L3 Heap (`build_l3_heap`) & Keygen -/

/-- Level-by-level L3 Merkle heap: `levels[0]` = 512 leaves, ..., `levels[8]` = `[heap[2], heap[3]]`. -/
structure L3Heap where
  levels : List (List Node)

def L3Heap.level (hp : L3Heap) (k : Nat) : List Node := hp.levels.getD k []
def L3Heap.topLeft (hp : L3Heap) : Node := (hp.level 8).getD 0 0
def L3Heap.topRight (hp : L3Heap) : Node := (hp.level 8).getD 1 0
def L3Heap.topSib (hp : L3Heap) (lf3 : Nat) : Node :=
  if lf3 / 256 = 0 then hp.topRight else hp.topLeft
def L3Heap.auth0 (hp : L3Heap) (lf3 : Nat) : Node := (hp.level 0).getD (lf3 ^^^ 1) 0
def L3Heap.authMid (hp : L3Heap) (lf3 : Nat) : List Node :=
  (List.range 7).map fun j =>
    let k := j + 1
    (hp.level k).getD ((lf3 / 2 ^ k) ^^^ 1) 0

/-- Build all 512 leaves of layer 3 (`0..415` WOTS+C leaves, `416..511` pad leaves). -/
def buildL3LeavesM (skSeed : BitVec 128) : Nat → List Node → OracleComp HashSpec (List Node)
  | 0, acc => pure acc.reverse
  | rem + 1, acc => do
      let i := 512 - (rem + 1)
      let raw ←
        if i < htN 3 then do let (r, _) ← htLeafM skSeed 3 0 i none; pure r
        else htPadLeafM skSeed 3 0 i
      buildL3LeavesM skSeed rem (merkleNodeOf raw :: acc)

/-- Pairwise Merkle reduction at HT layer `3`, tree `0`, height `h`. -/
def htMerklePairL3M (h : Nat) : Nat → List Node → List Node → OracleComp HashSpec (List Node)
  | _, [], acc => pure acc.reverse
  | _, [_], acc => pure acc.reverse
  | idx, l :: r :: rest, acc => do
      let ans ← hQuery (wireH 3 0 idx h l r)
      htMerklePairL3M h (idx + 1) rest (merkleNodeOf ans :: acc)

/-- Reduce L3 heap through `rem` heights starting at `h` (`rem = 8, h = 0` builds levels `1..8`). -/
def buildL3LevelsM : Nat → Nat → List Node → List (List Node) → OracleComp HashSpec (List (List Node))
  | 0, _, _, acc => pure acc.reverse
  | rem + 1, h, cur, acc => do
      let nxt ← htMerklePairL3M h 0 cur []
      buildL3LevelsM rem (h + 1) nxt (nxt :: acc)

/-- Exhausting the structural search is terminal. It is not a rejected message or WOTS draw. -/
inductive PadResult (α : Type) where
  | exhausted
  | found (value : α)

/-- The three labels that change together when the right half wins. -/
structure L3Spine where
  tweak : Nat
  interval : Node  -- height 6, index 7: output of [448,512)
  parent : Node    -- height 7, index 3
  right : Node     -- height 8, index 1

/-- Frozen lookup, also usable with an ordinary `htTreeNode` in the correctness model. -/
def L3Spine.lookup (w : L3Spine) : Nat → Nat → Node → Node
  | 6, 7, _ => w.interval
  | 7, 3, _ => w.parent
  | 8, 1, _ => w.right
  | _, _, ordinary => ordinary

/-- Store the winners in the heap itself: paths, opposite halves and keygen share one view. -/
def L3Heap.freeze (hp : L3Heap) (w : L3Spine) : L3Heap :=
  ⟨hp.levels.mapIdx fun k row =>
    if k < 6 then row else row.mapIdx (w.lookup k)⟩

/-- Try `fuel` consecutive nonzero tweaks starting at `t`. Every trial starts from
    the ordinary interval label and uses the same two ordinary left siblings. -/
def searchL3NonzeroM (d left6 left7 : Node) (wanted : Nat) :
    Nat → Nat → OracleComp HashSpec (PadResult L3Spine)
  | 0, _ => pure .exhausted
  | fuel + 1, t => do
      let interval := d ^^^ BitVec.ofNat 129 t
      let parent := merkleNodeOf (← hQuery (wireH 3 0 3 6 left6 interval))
      let right := merkleNodeOf (← hQuery (wireH 3 0 1 7 left7 parent))
      if right.toNat % 256 = wanted then
        pure (.found ⟨t, interval, parent, right⟩)
      else searchL3NonzeroM d left6 left7 wanted fuel (t + 1)

/-- Test the paid-for baseline first; only trials 1 through 32,767 issue new queries. -/
def searchL3SpineM (hp : L3Heap) : OracleComp HashSpec (PadResult L3Spine) :=
  let d := (hp.level 6).getD 7 0
  let wanted := hp.topLeft.toNat % 256
  if hp.topRight.toNat % 256 = wanted then
    pure (.found ⟨0, d, (hp.level 7).getD 3 0, hp.topRight⟩)
  else
    searchL3NonzeroM d ((hp.level 6).getD 6 0) ((hp.level 7).getD 2 0) wanted
      (TOP_TRIALS - 1) 1

/-- A successful signing build requests no final hash; a successful keygen build must have one. -/
def L3RootOutput : Bool → Type
  | false => Unit
  | true => BitVec 256

def l3RootM (hp : L3Heap) : (computeRoot : Bool) → OracleComp HashSpec (L3RootOutput computeRoot)
  | false => pure ()
  | true => hQuery (wireH 3 0 0 8 hp.topLeft hp.topRight)

/-- Build to the ordinary half-roots, freeze the first hit, and only then service the root request. -/
def buildL3HeapM (skSeed : BitVec 128) (computeRoot : Bool) :
    OracleComp HashSpec (PadResult (L3Heap × L3RootOutput computeRoot)) := do
  let lvl0 ← buildL3LeavesM skSeed 512 []
  let lvls ← buildL3LevelsM 8 0 lvl0 [lvl0]
  let ordinary : L3Heap := ⟨lvls⟩
  match ← searchL3SpineM ordinary with
  | .exhausted => pure .exhausted
  | .found w =>
      let hp := ordinary.freeze w
      let root ← l3RootM hp computeRoot
      pure (.found (hp, root))

/-- Ideal key generation: exhaustion yields no key, even if zero would be a valid public key. -/
def keygenIdeal (sk : SecretKey) : OracleComp HashSpec (Option PublicKey) := do
  match ← buildL3HeapM (skSeedOf sk) true with
  | .exhausted => pure none
  | .found (_, raw) => pure (some (pkRootOf raw))

/-! ### HT Subtree Computation for Layers `0..2` in `sign` -/

/-- Post-order recursive HT subtree (`ht_subtree_node`): skips `precompSib` (reusing `precompNode`),
    collects `auth` bottom-up (`k = 0 .. h - 1`) and `chains` for `targetLf`. -/
def htSubtreeM (skSeed : BitVec 128) (layer tree targetLf : Nat) (digs : WotsDigits)
    (precompSib : Nat) (precompNode : Node) :
    Nat → Nat → OracleComp HashSpec (Node × List Node × Option (List Node))
  | 0, base => do
      if base = precompSib then
        pure (precompNode, [], none)
      else if base < htN layer then
        if base = targetLf then do
          let (raw, chs) ← htLeafM skSeed layer tree base (some digs)
          pure (merkleNodeOf raw, [], some chs)
        else do
          let (raw, _) ← htLeafM skSeed layer tree base none
          pure (merkleNodeOf raw, [], none)
      else do
        let raw ← htPadLeafM skSeed layer tree base
        pure (merkleNodeOf raw, [], none)
  | h + 1, base => do
      let half := 2 ^ h
      let (lNd, lAuth, lCh) ← htSubtreeM skSeed layer tree targetLf digs precompSib precompNode h base
      let (rNd, rAuth, rCh) ← htSubtreeM skSeed layer tree targetLf digs precompSib precompNode h (base + half)
      let raw ← hQuery (wireH layer tree (base / 2 ^ (h + 1)) h lNd rNd)
      let nd := merkleNodeOf raw
      if base ≤ targetLf ∧ targetLf < base + 2 * half then
        if targetLf < base + half then
          pure (nd, lAuth ++ [rNd], lCh)
        else
          pure (nd, rAuth ++ [lNd], rCh)
      else
        pure (nd, [], none)

/-- Split `L` WOTS+C chain nodes into `(step1Node, restChains)` using `s1i = step1Idx ly wdigs`. -/
def splitStep1Chain (ly : Nat) (wdigs : WotsDigits) (chs : List Node) : Node × List Node :=
  let s1i := step1Idx ly wdigs
  let s1 := chs.getD s1i 0
  let rest := (chs.zipIdx).filterMap (fun (nd, c) => if c = s1i then none else some nd)
  (s1, rest)

/-! ### Ideal Signing (`signIdeal` with `MemoPR` + `REJ_CAP = 19` and `signIdealPlain`) -/

/-- Sign one HT layer `ly ∈ 0..3`, returning either `none` (layer failed within `htMaxCtr ly`) or
    `some (rCtr, auth0Rem, step1Nd, restChains, midAuth, nextLeft, nextRight)`. -/
def signHtLayerM (skSeed : BitVec 128) (l3Heap : L3Heap) (gd : GoodDigest) (ly : Nat)
    (curLeft curRight : Node) :
    OracleComp HashSpec (Option (Nat × Nat × Node × List Node × List Node × Node × Node)) := do
  let tree := htTree ly gd.posNat
  let lf := gd.htLeafAt ly
  let sib := lf ^^^ 1
  let auth0 ←
    if ly = 3 then pure (l3Heap.auth0 lf)
    else do
      let (raw, _) ← htLeafM skSeed ly tree sib none
      pure (merkleNodeOf raw)
  let (a0Rem, targetT) := auth0Strip ly auth0
  let found ← searchLoop
    (fun ctr => wireHWots ly tree lf ctr curLeft curRight)
    (decodeHWotsTarget ly targetT)
    (htMaxCtr ly) 0
  match found with
  | none => pure none
  | some (ctr, wdigs) => do
      if ly < 3 then do
        let h := htHeight ly
        let half := 2 ^ (h - 1)
        let (lTop, lAuth, lCh) ← htSubtreeM skSeed ly tree lf wdigs sib auth0 (h - 1) 0
        let (rTop, rAuth, rCh) ← htSubtreeM skSeed ly tree lf wdigs sib auth0 (h - 1) half
        let layerAuth := (if lf < half then lAuth else rAuth) ++ [if lf < half then rTop else lTop]
        let layerChs := (if lf < half then lCh else rCh).getD []
        let (s1Nd, restChs) := splitStep1Chain ly wdigs layerChs
        pure (some (ctr, a0Rem, s1Nd, restChs, layerAuth.drop 1, lTop, rTop))
      else do
        let layerChs ← htLeafSkipM skSeed 3 0 lf wdigs
        let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
        pure (some (ctr, a0Rem, s1Nd, restChs, l3Heap.authMid lf, 0, 0))

/-- Assemble a `ParsedSig` from the signing outputs of all components. -/
def mkParsedSig (r : RVal) (rHtList : List Nat) (authTopRem : Nat) (auth0RemList : List Nat)
    (step1List chainsList merkleList : List Node) : ParsedSig :=
  { r := r
    rHt := fun l => rHtList.getD l.val 0
    authTopRem := authTopRem
    auth0Rem := fun l => auth0RemList.getD l.val 0
    step1 := fun i => step1List.getD i.val 0
    chains := fun i => chainsList.getD i.val 0
    merkle := fun j => merkleList.getD j.val 0 }

/-- Execute one signing attempt (BGS FTS + bottom-up HT layers `0..3`) for an accepted `GoodDigest`.
    Returns `Sum.inr sig` on success or `Sum.inl failedLayer` on path rejection (`0..3`). -/
def signAttemptM (skSeed : BitVec 128) (l3Heap : L3Heap) (r : RVal) (gd : GoodDigest) :
    OracleComp HashSpec (Sum Nat CompactSig) := do
  let topSib := l3Heap.topSib gd.lf3.val
  let authTopRem := (authTopStrip topSib).1
  let ((bgsL, bgsR), step1Guard, bgsEdges, bgsMerkle) ← bgsSignFtsM skSeed gd
  match ← signHtLayerM skSeed l3Heap gd 0 bgsL bgsR with
  | none => pure (Sum.inl 0)
  | some (r0, a0, s0, c0, m0, l0, r0n) =>
    match ← signHtLayerM skSeed l3Heap gd 1 l0 r0n with
    | none => pure (Sum.inl 1)
    | some (r1, a1, s1, c1, m1, l1, r1n) =>
      match ← signHtLayerM skSeed l3Heap gd 2 l1 r1n with
      | none => pure (Sum.inl 2)
      | some (r2, a2, s2, c2, m2, l2, r2n) =>
        match ← signHtLayerM skSeed l3Heap gd 3 l2 r2n with
        | none => pure (Sum.inl 3)
        | some (r3, a3, s3, c3, m3, _, _) =>
          let ps := mkParsedSig r [r0, r1, r2, r3] authTopRem [a0, a1, a2, a3]
            [step1Guard, s0, s1, s2, s3]
            (bgsEdges ++ c0 ++ c1 ++ c2 ++ c3)
            (bgsMerkle ++ m0 ++ m1 ++ m2 ++ m3)
          pure (Sum.inr (encodeCompactSig ps))

/-- Memoized & capped signing loop (`MemoPR` on `badL3`, `badL2`, with `REJ_CAP = 19`). -/
def signTryLoopMemo (skSeed : BitVec 128) (msg : Message) (l3Heap : L3Heap) (r0 : RVal) :
    Nat → Nat → Nat → List Nat → List (Nat × Nat) → OracleComp HashSpec (Option CompactSig)
  | 0, _, _, _, _ => pure none
  | fuel + 1, trial, rejCnt, badL3, badL2 => do
      let r := rAt r0 trial
      let hAns ← hQuery (wireHMsg r msg)
      let targetFn : Nat → Nat := fun lf3 => (authTopStrip (l3Heap.topSib lf3)).2
      match decodeHMsgTarget targetFn hAns with
      | none => signTryLoopMemo skSeed msg l3Heap r0 fuel (trial + 1) rejCnt badL3 badL2
      | some gd =>
          let lf3 := gd.lf3.val
          let lf2 := gd.lf2.val
          if badL3.contains lf3 || badL2.contains (lf3, lf2) then
            signTryLoopMemo skSeed msg l3Heap r0 fuel (trial + 1) rejCnt badL3 badL2
          else
            match ← signAttemptM skSeed l3Heap r gd with
            | Sum.inr sig => pure (some sig)
            | Sum.inl failedLayer =>
                let badL3' := if failedLayer = 3 then lf3 :: badL3 else badL3
                let badL2' := if failedLayer = 2 then (lf3, lf2) :: badL2 else badL2
                let rejCnt' := rejCnt + 1
                if rejCnt' > REJ_CAP then pure none
                else signTryLoopMemo skSeed msg l3Heap r0 fuel (trial + 1) rejCnt' badL3' badL2'

/-- Un-memoized, uncapped signing loop (for `CapReduce` & `Budgets` analysis). -/
def signTryLoopPlain (skSeed : BitVec 128) (msg : Message) (l3Heap : L3Heap) (r0 : RVal) :
    Nat → Nat → OracleComp HashSpec (Option CompactSig)
  | 0, _ => pure none
  | fuel + 1, trial => do
      let r := rAt r0 trial
      let hAns ← hQuery (wireHMsg r msg)
      let targetFn : Nat → Nat := fun lf3 => (authTopStrip (l3Heap.topSib lf3)).2
      match decodeHMsgTarget targetFn hAns with
      | none => signTryLoopPlain skSeed msg l3Heap r0 fuel (trial + 1)
      | some gd =>
          match ← signAttemptM skSeed l3Heap r gd with
          | Sum.inr sig => pure (some sig)
          | Sum.inl _ => signTryLoopPlain skSeed msg l3Heap r0 fuel (trial + 1)

/-- Preserve the failure reason through the signing run: `.exhausted` is the terminal
    top search; `.found none` is a failure of the ordinary signing loop. No salt is
    drawn before the frozen heap is available. -/
def withSigningHeap (sk : SecretKey) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) :
    OracleComp HashSpec (PadResult (Option CompactSig)) := do
  match ← buildL3HeapM (skSeedOf sk) false with
  | .exhausted => pure .exhausted
  | .found (hp, _) =>
      let prfR ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      let result ← run hp (rOfAns prfR)
      pure (.found result)

/-- At the external signing interface both failure reasons return no signature. -/
def signingOutput : PadResult (Option CompactSig) → Option CompactSig
  | .exhausted => none
  | .found result => result

/-- Ideal memoized signing algorithm parameterized by message-draw fuel. -/
def signIdealWithFuel (fuel : Nat) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option CompactSig) :=
  signingOutput <$> withSigningHeap sk msg (fun hp r0 =>
    signTryLoopMemo (skSeedOf sk) msg hp r0 fuel 0 0 [] [])

/-- Plain analysis variant; deterministically rebuilds the same frozen heap. -/
def signIdealPlainWithFuel (fuel : Nat) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option CompactSig) :=
  signingOutput <$> withSigningHeap sk msg (fun hp r0 =>
    signTryLoopPlain (skSeedOf sk) msg hp r0 fuel 0)

/-- Ideal pilot signing algorithm. -/
def signIdeal (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option CompactSig) :=
  signIdealWithFuel M_FTS sk msg

/-- Un-memoized, uncapped variant (`signIdealPlain`) for budget/completeness analysis. -/
def signIdealPlain (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option CompactSig) :=
  signIdealPlainWithFuel M_FTS sk msg

/-! ### Ideal Verification (`verifyIdeal`, at most `2,322` compressions) -/

/-- Starting offset in `p.chains` for HT layer `ly`'s non-step-1 chains (`46 + ...`). -/
def htChainOff : Nat → Nat
  | 0 => 46
  | 1 => 67
  | 2 => 88
  | _ => 108

/-- Starting offset in `p.merkle` for HT layer `ly`'s uncarried auth nodes (`4 + ...`). -/
def htMerkleOff : Nat → Nat
  | 0 => 4
  | 1 => 13
  | 2 => 22
  | _ => 30

/-- Reconstruct all `htL ly` WOTS+C chain endpoints during verification. -/
def htVerifyChainsM (ly tree lf s1i chainOff : Nat) (wdigs : WotsDigits) (p : ParsedSig) :
    Nat → Nat → Nat → List Node → OracleComp HashSpec (List Node)
  | 0, _, _, acc => pure acc.reverse
  | rem + 1, c, off, acc => do
      let (mid, off') :=
        if c = s1i then
          (if hly : 1 + ly < N_STEP1 then p.step1 ⟨1 + ly, hly⟩ else 0, off)
        else
          (if h : off < N_CHAINS then p.chains ⟨off, h⟩ else 0, off + 1)
      let d := wotsNat wdigs c
      let pre := (htW ly - 1) - d
      let e ← htChainM ly tree lf c pre d mid
      htVerifyChainsM ly tree lf s1i chainOff wdigs p rem (c + 1) off' (e :: acc)

/-- Climb `rem` hashed levels of an HT Merkle tree (`wireH`), returning `(curMerkle, lastRaw)`. -/
def htVerifyClimbM (ly tree : Nat) (authList : List Node) :
    Nat → Nat → Nat → Node → BitVec 256 → OracleComp HashSpec (Node × BitVec 256)
  | 0, _, _, cur, lastRaw => pure (cur, lastRaw)
  | rem + 1, k, idx, cur, _ => do
      let sib := authList.getD k 0
      let left := if idx % 2 = 0 then cur else sib
      let right := if idx % 2 = 0 then sib else cur
      let hv ← hQuery (wireH ly tree (idx / 2) k left right)
      htVerifyClimbM ly tree authList rem (k + 1) (idx / 2) (merkleNodeOf hv) hv

/-- Verify HT layer `ly ∈ 0..3` (for `ly < 3`, returns merged `(nextLeft, nextRight)`; for `ly = 3`,
    returns final 256-bit root hash). -/
def verifyHtLayerM (gd : GoodDigest) (p : ParsedSig) (topCarry : Nat) (ly : Nat) (hly : ly < 4)
    (curLeft curRight : Node) : OracleComp HashSpec (Option ((Node × Node) × BitVec 256)) := do
  let tree := htTree ly gd.posNat
  let lf := gd.htLeafAt ly
  let rCtr := p.rHt ⟨ly, hly⟩
  let wa ← hQuery (wireHWots ly tree lf rCtr curLeft curRight)
  match decodeHWotsCarry ly wa with
  | none => pure none
  | some (wdigs, tDec) =>
      match auth0Reconstruct ly (p.auth0Rem ⟨ly, hly⟩) tDec with
      | none => pure none
      | some auth0 => do
          let s1i := step1Idx ly wdigs
          let ends ← htVerifyChainsM ly tree lf s1i (htChainOff ly) wdigs p (htL ly) 0 (htChainOff ly) []
          let leafRaw ← hQuery (wireWotsLeaf ly tree lf ends)
          let leafM := merkleNodeOf leafRaw
          if ly < 3 then do
            let h := htHeight ly
            let midAuth := sliceMerkle p (htMerkleOff ly) (h - 2)
            let authList := auth0 :: midAuth
            let (curH, _) ← htVerifyClimbM ly tree authList (h - 1) 0 lf leafM 0
            let topIdx := htMerkleOff ly + (h - 2)
            let topS := if ht : topIdx < N_MERKLE_UNCARRY then p.merkle ⟨topIdx, ht⟩ else 0
            let topBit := (lf / 2 ^ (h - 1)) % 2
            let pair := if topBit = 0 then (curH, topS) else (topS, curH)
            pure (some (pair, 0))
          else do
            let midAuth := sliceMerkle p (htMerkleOff 3) 7
            let (x, _) ← htVerifyClimbM 3 0 (auth0 :: midAuth) 8 0 lf leafM 0
            match authTopRestore p.authTopRem topCarry x with
            | none => pure none
            | some y =>
                let (left, right) := if lf / 256 = 0 then (x, y) else (y, x)
                let finalRaw ← hQuery (wireH 3 0 0 8 left right)
                pure (some ((0, 0), finalRaw))

/-- Ideal pilot verification. Keep the message residue until the computed top half is known. -/
def verifyIdeal (pk : PublicKey) (msg : Message) (sig : CompactSig) : OracleComp HashSpec Bool := do
  match decodeCompactSig sig with
  | none => pure false
  | some p => do
      let hAns ← hQuery (wireHMsg p.r msg)
      match decodeHMsgCarry hAns with
      | none => pure false
      | some (gd, carryMsg) =>
          let (bgsL, bgsR) ← bgsVerifyFtsM gd p
          match ← verifyHtLayerM gd p carryMsg 0 (by decide) bgsL bgsR with
          | none => pure false
          | some ((l0, r0), _) =>
            match ← verifyHtLayerM gd p carryMsg 1 (by decide) l0 r0 with
            | none => pure false
            | some ((l1, r1), _) =>
              match ← verifyHtLayerM gd p carryMsg 2 (by decide) l1 r1 with
              | none => pure false
              | some ((l2, r2), _) =>
                match ← verifyHtLayerM gd p carryMsg 3 (by decide) l2 r2 with
                | none => pure false
                | some (_, finalRaw) => pure (pkRootOf finalRaw == pk)

end ShrincsGolfCandidate.M167_2832.Scheme
