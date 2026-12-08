import ShrincsGolfCandidate.Bgs4.Scheme

/-!
# Tail7 on the 2,887-byte parent: ideal programs of the 2,886-byte variant (definitions)

The parent is the organizer's master `8de4a048` (2,887 bytes; `ShrincsGolfCandidate.Bgs4.Scheme`). The names keep
the label `7` of the first version (seven agreed bits on the 2,888-byte parent); here the agreed field has
eight bits, node bits `88..95`, which are the last byte of the parent's signature (the 96 raw bits of Merkle
slot 39 are its last 96 bits, and there is no pad bit). Three changes and nothing else (`tail8/SPEC.md`):

1. The two children of the layer-3 top tree's root are made to agree on node bits `88..95` (`f7`). The
   search (`matchLoop`) re-hashes the root of the pad-only subtree (leaves `448..511`, node `7` at height
   field `5`) with a counter `c` in the 64-bit tree word of its frame, then its parent (node `3`, height
   field `6`) and the right root child (node `1`, height field `7`), until bits `88..95` of the right root
   child equal those of the left one. Counter `0` repeats the parent's own queries.
2. The signature drops its last byte (`dropByte`); the verifier reads it as a zero byte (`padByte`).
3. In the top layer the verifier climbs eight siblings, copies bits `88..95` of the child it computed
   into the last sibling (`copy7`), then hashes the root (`topClimb7`).

Query order is part of the definition: the parent's post-order cache build, then per trial the three
frames in the order above. The lemmas are in `Tail7/SchemeLemmas.lean`.
-/

namespace ShrincsGolfCandidate.Tail7

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme

/-! ### Constants -/

/-- Signature size: the parent's `S_BYTES = 2887` less its last byte. -/
def S7_BYTES : Nat := 2886

/-- Trial cap of the search: miss probability `(255/256)^28672 = 2^-161.9` in the ideal model. -/
def SEARCH_CAP : Nat := 28672

def sizes7 : Sizes := ⟨S7_BYTES⟩

/-! ### The agreed field and the verifier's copy -/

/-- The agreed field: node bits `88..95` (answer bits `88..95`, kept verbatim by `merkleNodeOf`). -/
def f7 (x : Node) : BitVec 8 := x.extractLsb' 88 8

/-- Mask of node bits `88..95`. -/
def mask7 : Node := BitVec.ofNat 129 255 <<< 88

/-- `dst` with bits `88..95` replaced by those of `src`. -/
def copy7 (src dst : Node) : Node := (dst &&& ~~~mask7) ||| (src &&& mask7)

/-! ### Byte maps between the parent's 2,887-byte and the 2,886-byte signatures -/

/-- Keep the low `8 * 2886` bits (bytes `0..2885`): the last byte is dropped. -/
def dropByte (t : Bytes S_BYTES) : Bytes S7_BYTES := t.setWidth (8 * S7_BYTES)

/-- Zero-extend: the signature followed by one zero byte. -/
def padByte (s : Bytes S7_BYTES) : Bytes S_BYTES := s.setWidth (8 * S_BYTES)

/-! ### The right spine of the top tree -/

/-- The five inputs of the search, read from the top tree built by `buildL3CacheM`:
    `kl`, `kr` the two children of the handle (nodes `14`, `15` at height field `4`), `s6` node `6` at height
    field `5` (leaves `384..447`), `s7` node `2` at height field `6` (leaves `256..383`), `xL` the left root
    child (node `0` at height field `7`). All are `merkleNodeOf` of stored values. -/
structure Spine where
  kl : Node
  kr : Node
  s6 : Node
  s7 : Node
  xL : Node

/-- Read the spine: root `= .node _ L R`, `R = .node _ R0 R1`, `R1 = .node _ R10 R11`,
    `R11 = .node _ K0 K1` (the handle). `none` when the tree does not have this shape. -/
def spineOf : MerkleTree → Option Spine
  | .leaf _ => none
  | .node _ L R =>
    match R with
    | .leaf _ => none
    | .node _ R0 R1 =>
      match R1 with
      | .leaf _ => none
      | .node _ R10 R11 =>
        match R11 with
        | .leaf _ => none
        | .node _ K0 K1 =>
          some ⟨merkleNodeOf K0.root, merkleNodeOf K1.root, merkleNodeOf R10.root,
            merkleNodeOf R0.root, merkleNodeOf L.root⟩

/-- Replace the stored values of the handle `R11`, of `R1` and of `R` by `a`, `b`, `y`; the root value and
    every other subtree are untouched. Identity on a tree without the spine shape. -/
def setSpine (a b y : BitVec 256) : MerkleTree → MerkleTree
  | .leaf v => .leaf v
  | .node v L R =>
    match R with
    | .leaf w => .node v L (.leaf w)
    | .node yv R0 R1 =>
      match R1 with
      | .leaf w => .node v L (.node yv R0 (.leaf w))
      | .node bv R10 R11 =>
        match R11 with
        | .leaf w => .node v L (.node yv R0 (.node bv R10 (.leaf w)))
        | .node _ K0 K1 => .node v L (.node y R0 (.node b R10 (.node a K0 K1)))

/-! ### The search -/

/-- One trial per counter `c`: the handle with `c` in its tree word, its parent, the right root child; stop
    when bits `88..95` of the right root child equal those of `xL`. -/
def matchLoop (kl kr s6 s7 xL : Node) :
    Nat → Nat → OracleComp HashSpec (Option (BitVec 256 × BitVec 256 × BitVec 256))
  | 0, _ => pure none
  | fuel + 1, c => do
      let a ← hQuery (wireH 3 c 7 5 kl kr)
      let b ← hQuery (wireH 3 0 3 6 s6 (merkleNodeOf a))
      let y ← hQuery (wireH 3 0 1 7 s7 (merkleNodeOf b))
      if f7 (merkleNodeOf y) = f7 xL then pure (some (a, b, y))
      else matchLoop kl kr s6 s7 xL fuel (c + 1)

/-- The search on a built top tree: on the spine shape run `matchLoop … SEARCH_CAP 0` and write the winning
    values into the spine; `none` on a wrong shape or at the cap. -/
def matchSearch (t : MerkleTree) : OracleComp HashSpec (Option MerkleTree) :=
  match spineOf t with
  | none => pure none
  | some sp => do
      let r ← matchLoop sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0
      match r with
      | none => pure none
      | some (a, b, y) => pure (some (setSpine a b y t))

/-! ### The three programs -/

/-- Key generation: the parent's cache build (`392,639` blocks), the search, the root hash from the two
    children. Fails only at the cap. -/
def keygenIdeal7 (sk : SecretKey) : OracleComp HashSpec (Option PublicKey) := do
  let t0 ← buildL3CacheM (skSeedOf sk)
  let found ← matchSearch t0
  match found with
  | none => pure none
  | some t => do
      let root ← hQuery (wireH 3 0 0 8 t.leftChild t.rightChild)
      pure (some (pkRootOf root))

/-- Signing: the parent's `signIdeal` with the search inserted right after the cache build; the trial loop
    runs on the updated cache, and the encoded signature loses its last byte. -/
def signIdeal7 (input : SecretKey × Message) : OracleComp HashSpec (Option (Bytes S7_BYTES)) := do
  let (sk, msg) := input
  let rAns ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  let t0 ← buildL3CacheM (skSeedOf sk)
  let found ← matchSearch t0
  match found with
  | none => pure none
  | some l3Cache => do
      let res ← signTryLoopMemo (skSeedOf sk) (rOfAns rAns) msg l3Cache M_FTS 0 MemoPR.empty 0
      match res with
      | none => pure none
      | some (r, fts, (s1s, oths, auths, ctrsHt)) =>
          pure (some (dropByte (encodeSig (mkParsedSig r fts s1s oths auths ctrsHt))))

/-- The top layer's climb: eight siblings to the on-path root child `cur`, then the last sibling with bits
    `88..95` copied from `cur`, then the root hash (`wireH l tree (idx / 2) (hl - 1)`). -/
def topClimb7 (l tree leaf : Nat) (auth : List Node) (leafAns : BitVec 256) :
    OracleComp HashSpec (BitVec 256) := do
  let hl := htHeight l
  let cur ← authClimbM l tree 0 leaf (auth.take (hl - 1)) leafAns
  let idx := leaf / 2 ^ (hl - 1)
  let sib := copy7 (merkleNodeOf cur) (auth.getD (hl - 1) 0)
  let left := if idx % 2 = 0 then merkleNodeOf cur else sib
  let right := if idx % 2 = 0 then sib else merkleNodeOf cur
  hQuery (wireH l tree (idx / 2) (hl - 1) left right)

/-- The parent's `verifyHtLoop` with one change: the top (non-merged) layer climbs by `topClimb7`. -/
def verifyHtLoop7 (p : ParsedSig) : Nat → Nat → Node × Node → OracleComp HashSpec (Option (BitVec 256))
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
                verifyHtLoop7 p rem tree (mergedChildren (leaf / 2 ^ (hl - 1)) top (auth.getD (hl - 1) 0))
              else do
                let top ← topClimb7 l tree leaf auth leafAns
                pure (some top)

/-- Verification: the parent's `verifyIdeal` on the signature followed by one zero byte, with
    `verifyHtLoop7` in place of `verifyHtLoop`. -/
def verifyIdeal7 (input : Message × PublicKey × Bytes S7_BYTES) : OracleComp HashSpec (Option Unit) := do
  let (msg, pk, sig) := input
  match decodeSig (padByte sig) with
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
              let topRes ← verifyHtLoop7 p' D_LAYERS gd.pos.toNat children
              match topRes with
              | none => pure none
              | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none

def idealProgram7 : (p : Program) → Input sizes7 p → OracleComp HashSpec (Option (Output sizes7 p))
  | .keygen, sk => keygenIdeal7 sk
  | .sign, input => signIdeal7 input
  | .verify, input => verifyIdeal7 input

end ShrincsGolfCandidate.Tail7
