import ShrincsGolfCandidate.Bgs4.Scheme

/-!
# Tail7 on the carry scheme (2,874 → 2,873 bytes): the ideal programs (definitions)

Derived from the earlier tail versions of this project (`tail8/…/Tail7/Scheme.lean`, on an accepted parent of the
organizer's repository, Apache License 2.0) and built on the carry scheme `Bgs4/Scheme.lean` (frozen core). Names
keep the label `7`.

Design choices (`carry1/SPEC.md` §2, §4; `tail9/SPEC.md` §1 for the coordinates):

1. **Coordinates.** The top table of the carry signer (`topTableM`: entry `tbl k j` = raw answer of the top-tree node
   of height `k` and index `j`, leaves at `k = 0`) holds the five search inputs: `kl = tbl 5 14`, `kr = tbl 5 15`
   (leaves `448..479`, `480..511`: pad only, `htN 3 = 418`), `s6 = tbl 6 6` (leaves `384..447`), `s7 = tbl 7 2`
   (leaves `256..383`), `xL = tbl 8 0` (leaves `0..255`), each read through `merkleNodeOf` (`spineOf`).
2. **Search** (`matchLoop`, unchanged from the earlier versions): trial `c` queries the handle frame
   `wireH 3 c 7 5 kl kr` (counter `c` in the 64-bit tree word), its parent `wireH 3 0 3 6 s6 a`, the right root
   child `wireH 3 0 1 7 s7 b`; it stops at the first `c < SEARCH_CAP = 12288` whose right root child agrees with
   `xL` on the AGREED FIELD `f7` = node bits `51..57`. Trial `0` repeats the table's own three queries.
3. **Agreed field.** Node bits `51..57` of `auth[3][8]` are its raw wire bits `35..41` (raw = node bits `16..57`,
   `Carry1.topRaw`), i.e. signature bits `22984..22990`; with the pad bit `22991` they are the signature's last
   byte. They are plain answer bits under `merkleNodeOf` (bits below `120` are kept verbatim): hit `1/128`.
4. **Signer.** The carry signer (`Scheme.signIdeal`) with the search inserted right after its table build: the
   three winning values are written into the table (`setSpine`: entries `(6, 7)`, `(7, 3)`, `(8, 1)` on the range)
   before anything reads it, so the gate target, the four layer targets (`topNodeOf`, `layerTgt`) and the top auth
   path (`topAuthOf`) are those of the SEARCHED tree. `signWithTable` is the carry signer's continuation after its
   table build (`signIdeal = PRF_msg; topTableM; signWithTable`, `signIdeal_eq` in `SchemeLemmas`). The encoded
   signature loses its last byte (`dropByte`).
5. **Key generation.** The same table build (the carry signer's, equivalent to the leader's tree build minus the
   root hash), the search, then the root hash from the two root children of the searched table. It fails only at
   the cap. (The leader's key generation builds the tree by `treehashM … 9 0`; the table build is used here so that
   key generation and signer search on the same table, as the carry signer already builds it.)
6. **Verifier.** The carry verifier (`verifyCore`, `verifyHtLoop`) on the signature padded back by one zero byte
   (`padByte`), with ONE change at the top layer: after the range-checked recomposition of `auth[3][8]`
   (`topRecomp`, unchanged and before the climb), the climb is split at level `GC_LEVEL = 8` (`topTail7`): the
   first eight levels, then the seven agreed bits of the recomposed node are copied from the root child just
   computed (`copy7`), then the root hash. The copy cannot fail. Block count unchanged (`≤ 2,352`).

Query order is part of the definition: the carry signer's table build (post-order), then per trial the three
frames in the order above. The lemmas are in `Tail7/SchemeLemmas.lean`.
-/

namespace ShrincsGolfCandidate.Tail7

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Carry1 (TopCarry topRecomp)

/-! ### Constants -/

/-- Signature size: the carry scheme's `S_BYTES = 2874` less its last byte (`22,984` bits, no pad bit). -/
def S7_BYTES : Nat := 2873

/-- Trial cap of the search: miss probability `(127/128)^12288 ≈ 2^-139` in the ideal model. -/
def SEARCH_CAP : Nat := 12288

def sizes7 : Sizes := ⟨S7_BYTES⟩

/-- Verifier cycle limit at `2,873` bytes (`200` cycles a byte). -/
def C7_LIMIT : Nat := 574600

/-! ### The agreed field and the verifier's copy -/

/-- The agreed field: node bits `51..57` (raw bits `35..41` of the top node; plain answer bits). -/
def f7 (x : Node) : BitVec 7 := x.extractLsb' 51 7

/-- Mask of node bits `51..57`. -/
def mask7 : Node := BitVec.ofNat 129 127 <<< 51

/-- `dst` with bits `51..57` replaced by those of `src`. -/
def copy7 (src dst : Node) : Node := (dst &&& ~~~mask7) ||| (src &&& mask7)

/-! ### Byte maps between the carry scheme's 2,874-byte and the 2,873-byte signatures -/

/-- Keep the low `8 · 2873` bits: the last byte is dropped. -/
def dropByte (t : Bytes S_BYTES) : Bytes S7_BYTES := t.setWidth (8 * S7_BYTES)

/-- Zero-extend: the signature followed by one zero byte. -/
def padByte (s : Bytes S7_BYTES) : Bytes S_BYTES := s.setWidth (8 * S_BYTES)

/-! ### The right spine of the top table -/

/-- A top table (`topTableM`'s coordinates: height `k`, index `j`). -/
abbrev TopTbl := Nat → Nat → BitVec 256

/-- The five inputs of the search. -/
structure Spine where
  kl : Node
  kr : Node
  s6 : Node
  s7 : Node
  xL : Node

/-- Read the spine from a top table. -/
def spineOf (tbl : TopTbl) : Spine :=
  ⟨merkleNodeOf (tbl 5 14), merkleNodeOf (tbl 5 15), merkleNodeOf (tbl 6 6), merkleNodeOf (tbl 7 2),
    merkleNodeOf (tbl 8 0)⟩

/-- Write the three searched values: the handle (height `6`, index `7`), its parent (`7`, `3`), the right root child
    (`8`, `1`). On the table's own range (`j < 2 ^ (9 - k)`) these are the three entries `(6, 7)`, `(7, 3)`, `(8, 1)`;
    the written index ranges `j ≥ 7`, `j ≥ 3`, `j ≥ 1` are exactly the indices that `topTableM`'s table resolves to
    those three nodes (past the range it reads the last node of the level on the right spine), so the searched table
    is meant to be, as a function, the table `topTableM` builds under the oracle whose handle points `c` and `0` are
    swapped (`TableSwap`, `SchemeStatic.lean`; its proof is open). Every other entry is unchanged. -/
def setSpine (a b y : BitVec 256) (tbl : TopTbl) : TopTbl :=
  fun k j => if k = 6 ∧ 7 ≤ j then a else if k = 7 ∧ 3 ≤ j then b else if k = 8 ∧ 1 ≤ j then y else tbl k j

/-! ### The search -/

/-- One trial per counter `c`: the handle with `c` in its tree word, its parent, the right root child; stop
    when the agreed field of the right root child equals that of `xL`. -/
def matchLoop (kl kr s6 s7 xL : Node) :
    Nat → Nat → OracleComp HashSpec (Option (BitVec 256 × BitVec 256 × BitVec 256))
  | 0, _ => pure none
  | fuel + 1, c => do
      let a ← hQuery (wireH 3 c 7 5 kl kr)
      let b ← hQuery (wireH 3 0 3 6 s6 (merkleNodeOf a))
      let y ← hQuery (wireH 3 0 1 7 s7 (merkleNodeOf b))
      if f7 (merkleNodeOf y) = f7 xL then pure (some (a, b, y))
      else matchLoop kl kr s6 s7 xL fuel (c + 1)

/-- The search on a top table: run `matchLoop … SEARCH_CAP 0` on its spine and write the winning values back;
    `none` at the cap. -/
def matchSearch (tbl : TopTbl) : OracleComp HashSpec (Option TopTbl) := do
  let sp := spineOf tbl
  let r ← matchLoop sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0
  match r with
  | none => pure none
  | some (a, b, y) => pure (some (setSpine a b y tbl))

/-! ### Key generation and signing -/

/-- Key generation: the top table, the search, the root hash from the two root children of the searched table. -/
def keygenIdeal7 (sk : SecretKey) : OracleComp HashSpec (Option PublicKey) := do
  let tbl0 ← topTableM (skSeedOf sk)
  let found ← matchSearch tbl0
  match found with
  | none => pure none
  | some tbl => do
      let root ← hQuery (wireH 3 0 0 8 (merkleNodeOf (tbl 8 0)) (merkleNodeOf (tbl 8 1)))
      pure (some (pkRootOf root))

/-- The carry signer after its table build, on a given table (the continuation of `Scheme.signIdeal`). -/
def signWithTable (sk : SecretKey) (msg : Message) (rAns : BitVec 256) (tbl : TopTbl) :
    OracleComp HashSpec (Option (Bytes S_BYTES)) := do
  let res ← signTryLoopMemo (skSeedOf sk) tbl (rOfAns rAns) msg M_FTS 0 MemoPR.empty 0
  match res with
  | none => pure none
  | some (r, fts, (s1s, oths, auths, ctrsHt)) =>
      pure (some (encodeSig (topStripSig (mkParsedSig r fts s1s oths auths ctrsHt))))

/-- Signing: the carry signer with the search inserted right after its table build; the encoded signature loses its
    last byte. -/
def signIdeal7 (input : SecretKey × Message) : OracleComp HashSpec (Option (Bytes S7_BYTES)) := do
  let (sk, msg) := input
  let rAns ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  let tbl0 ← topTableM (skSeedOf sk)
  let found ← matchSearch tbl0
  match found with
  | none => pure none
  | some tbl => do
      let res ← signWithTable sk msg rAns tbl
      pure (res.map dropByte)

/-! ### Verification -/

/-- The top layer after the range-checked recomposition of `auth[3][8]`: the first `GC_LEVEL = 8` climb levels to the
    on-path root child `mid`, the agreed field of the node copied from `mid`, the root hash. -/
def topTail7 (l tree leaf : Nat) (auth : List Node) (node : Node) (leafAns : BitVec 256) :
    OracleComp HashSpec (BitVec 256) := do
  let mid ← authClimbM l tree 0 leaf (auth.take GC_LEVEL) leafAns
  authClimbM l tree GC_LEVEL (leaf / 2 ^ GC_LEVEL) [copy7 (merkleNodeOf mid) node] mid

/-- The carry verifier's hypertree loop with one change: the top layer climbs by `topTail7`. -/
def verifyHtLoop7 (p : ParsedSig) (cin : TopCarry) :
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
            verifyHtLoop7 p cin rem tree
              (mergedChildren (leaf / 2 ^ (hl - 1)) top (auth.getD (hl - 1) 0)) (ds ++ [d])
          else
            match topRecomp ⟨cin.gate, cin.raw, ds ++ [d], cin.sq⟩ with
            | none => pure none
            | some node => do
                let top ← topTail7 l tree leaf auth node leafAns
                pure (some top)

/-- The carry verifier after the signature decode (`verifyCore`) with `verifyHtLoop7`. -/
def verifyCore7 (msg : Message) (pk : PublicKey) (ws : WireSigC) : OracleComp HashSpec (Option Unit) := do
  let hAns ← hQuery (wireHMsg ws.p.r msg)
  match decodeHMsgLo hAns with
  | none => pure none
  | some gd => do
      let children ← bgsVerifyFtsM gd (bgsNodesOf ws.p)
      let topRes ← verifyHtLoop7 ws.p (carryOfW hAns ws) D_LAYERS gd.pos.toNat children []
      match topRes with
      | none => pure none
      | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none

/-- Verification: the carry verifier on the signature followed by one zero byte, with the copy at the top layer. -/
def verifyIdeal7 (input : Message × PublicKey × Bytes S7_BYTES) : OracleComp HashSpec (Option Unit) :=
  match decodeSigW (padByte input.2.2) with
  | none => pure none
  | some ws => verifyCore7 input.1 input.2.1 ws

def idealProgram7 : (p : Program) → Input sizes7 p → OracleComp HashSpec (Option (Output sizes7 p))
  | .keygen, sk => keygenIdeal7 sk
  | .sign, input => signIdeal7 input
  | .verify, input => verifyIdeal7 input

end ShrincsGolfCandidate.Tail7
