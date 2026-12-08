import ShrincsGolfCandidate.M167_2832.SecPadRecord

/-!
# `M167_2832` Exact Query Framing & Planted Circuit Overlay (`SecFrame.lean`)

Fast per-kind decidable decoders (`frame`, `prfFrame`, `prfMsgFrame`, `hMsgFrame`, `wotsFrame`),
`circuitOverlay`, `AgreesOnCircuit`, and `agreesOnCircuit_overlay`.
-/

namespace ShrincsGolfCandidate.M167_2832.SecFrame

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.SecCircuit

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. Payload Extraction & Header Bit Arithmetic -/

def mkNodeWords (lo0 lo1 : BitVec 64) (hi : Bool) : Node :=
  BitVec.cast (by decide) ((BitVec.ofBool hi) ++ (lo1 ++ lo0))

theorem mkNodeWords_extract (nd : Node) :
    mkNodeWords (nodeLo0 nd) (nodeLo1 nd) (nd.getLsbD 128) = nd := sorry

def extractPayloadNode (q : Query) (hiMask i : Nat) : Node :=
  mkNodeWords (unpackWord q.2 (2 + 2 * i)) (unpackWord q.2 (2 + 2 * i + 1))
    (decide ((hiMask / 2 ^ i) % 2 = 1))

def extractPayloadNodes (q : Query) (hiMask n : Nat) : List Node :=
  (List.range n).map (extractPayloadNode q hiMask)

private theorem nodeHiBit_eq_decide (nd : Node) : decide (nodeHiBit nd = 1) = nd.getLsbD 128 := sorry

private theorem hiMaskOf_lt_pow24 {ns : List Node} (h : ns.length ≤ 24) : hiMaskOf ns < 2 ^ 24 := sorry

private theorem extractPayloadNode_wireCircuit (b : Nat) (hb : 1 ≤ b)
    (kind lay w1 i1 i2 st : Nat) (ns : List Node) (hbnd : 2 + 2 * ns.length ≤ 8 * b)
    (i : Nat) (hi : i < ns.length) :
    extractPayloadNode (wireCircuit b hb kind lay w1 i1 i2 st ns) (hiMaskOf ns) i = ns[i] := sorry

private theorem extractPayloadNodes_wireCircuit (b : Nat) (hb : 1 ≤ b)
    (kind lay w1 i1 i2 st : Nat) (ns : List Node) (hbnd : 2 + 2 * ns.length ≤ 8 * b) :
    extractPayloadNodes (wireCircuit b hb kind lay w1 i1 i2 st ns) (hiMaskOf ns) ns.length = ns := sorry

private theorem unpackWord0_wireCircuit (b : Nat) (hb : 1 ≤ b)
    (kind lay w1 i1 i2 st : Nat) (ns : List Node) :
    unpackWord (wireCircuit b hb kind lay w1 i1 i2 st ns).2 0 =
      packHdr0 TAG_CIRCUIT kind lay i1 i2 st (hiMaskOf ns) := sorry

private theorem unpackWord1_wireCircuit (b : Nat) (hb : 1 ≤ b)
    (kind lay w1 i1 i2 st : Nat) (ns : List Node) :
    unpackWord (wireCircuit b hb kind lay w1 i1 i2 st ns).2 1 = BitVec.ofNat 64 w1 := sorry

attribute [local irreducible] wireCircuit

theorem packHdr0_fields_extract (t k l i j s h : Nat)
    (ht : t < 256) (hk : k < 16) (hl : l < 16) (hi : i < 4096)
    (hj : j < 32) (hs : s < 128) (hh : h < 2 ^ 24) :
    let w := (packHdr0 t k l i j s h).toNat
    (w / 2 ^ 8) % 16 = k ∧
    (w / 2 ^ 12) % 16 = l ∧
    (w / 2 ^ 16) % 4096 = i ∧
    (w / 2 ^ 28) % 32 = j ∧
    (w / 2 ^ 33) % 128 = s ∧
    w / 2 ^ 40 = h := sorry

theorem bgsWord1_of_fields {pos owner : Nat} (hp : pos < 2 ^ H_TOTAL) (ho : owner < 256) :
    bgsWord1 pos 0 owner < 2 ^ 64 ∧
    bgsWord1 pos 0 owner % 2 ^ 40 = pos ∧
    (bgsWord1 pos 0 owner / 2 ^ 40) % 2 ^ 8 = 0 ∧
    bgsWord1 pos 0 owner / 2 ^ 48 = owner := sorry

/-! ### 2. Per-Kind Circuit Framing (`frame`) -/

def frameHtF (q : Query) (layer w1 idx1 idx2 step hiMask : Nat) : Option (Site × List Node) :=
  if hl : layer < D_LAYERS then
    if htr : w1 < 2 ^ htTreeBits layer then
      if hlf : idx1 < 2 ^ htHeight layer then
        if hci : idx2 < htL layer then
          if hst : step < htW layer - 1 then
            let s : Site := .htF ⟨layer, hl⟩ ⟨w1, htr⟩ ⟨idx1, hlf⟩ ⟨idx2, hci⟩ ⟨step, hst⟩
            let nd := extractPayloadNode q hiMask 0
            if q = siteQuery s [nd] then some (s, [nd]) else none
          else none
        else none
      else none
    else none
  else none

def frameHtLeaf (q : Query) (layer w1 idx1 hiMask : Nat) : Option (Site × List Node) :=
  if hl : layer < D_LAYERS then
    if htr : w1 < 2 ^ htTreeBits layer then
      if hlf : idx1 < 2 ^ htHeight layer then
        let s : Site := .htLeaf ⟨layer, hl⟩ ⟨w1, htr⟩ ⟨idx1, hlf⟩
        let xs := extractPayloadNodes q hiMask (htLeafArity layer idx1)
        if q = siteQuery s xs then some (s, xs) else none
      else none
    else none
  else none

def frameHtH (q : Query) (layer w1 idx1 idx2 hiMask : Nat) : Option (Site × List Node) :=
  if hl : layer < D_LAYERS then
    if htr : w1 < 2 ^ htTreeBits layer then
      if hh : idx2 < htHeight layer then
        if hidx : idx1 < 2 ^ (htHeight layer - 1 - idx2) then
          let s : Site := .htH ⟨layer, hl⟩ ⟨w1, htr⟩ ⟨idx2, hh⟩ ⟨idx1, hidx⟩
          let n0 := extractPayloadNode q hiMask 0
          let n1 := extractPayloadNode q hiMask 1
          if q = siteQuery s [n0, n1] then some (s, [n0, n1]) else none
        else none
      else none
    else none
  else none

def frameBgsGuard (q : Query) (layer w1 idx1 idx2 step hiMask : Nat) : Option (Site × List Node) :=
  let pos := w1 % 2 ^ 40
  let bkt := (w1 / 2 ^ 40) % 2 ^ 8
  let owner := w1 / 2 ^ 48
  if hpos : pos < 2 ^ H_TOTAL then
    if _hbkt : bkt = 0 then
      if hlay : layer < BGS_ROUNDS then
        if hown : owner < bgsNumOwners layer then
          let nd := extractPayloadNode q hiMask 0
          if h11d2 : layer = 11 ∧ idx2 = 2 then
            if hlf : idx1 < 4 then
              if hst : step < capL 2 then
                let s : Site := .bgsLeaf11 ⟨pos, hpos⟩
                  ⟨owner, lt_of_lt_of_eq hown (by simp [bgsNumOwners, h11d2.1])⟩
                  ⟨idx1, hlf⟩ ⟨step, hst⟩
                if q = siteQuery s [nd] then some (s, [nd]) else none
              else none
            else none
          else
            if hd : idx2 < bgsRoundL layer then
              if hni : idx1 < 2 ^ (idx2 + 1) then
                if hst : step < bgsRoundCap layer idx2 then
                  let s : Site := .bgsEdge ⟨pos, hpos⟩ ⟨layer, hlay⟩ ⟨owner, hown⟩
                    ⟨idx2, hd⟩ ⟨idx1, hni⟩ ⟨step, hst⟩
                  if q = siteQuery s [nd] then some (s, [nd]) else none
                else none
              else none
            else none
        else none
      else none
    else none
  else none

def frameBgsLeaf (q : Query) (layer w1 idx1 hiMask : Nat) : Option (Site × List Node) :=
  let pos := w1 % 2 ^ 40
  let bkt := (w1 / 2 ^ 40) % 2 ^ 8
  let owner := w1 / 2 ^ 48
  if hpos : pos < 2 ^ H_TOTAL then
    if _hbkt : bkt = 0 then
      if hlay : layer < 11 then
        if hown : owner < bgsNumOwners layer then
          if hlf : idx1 < 16 then
            let s : Site := .bgsLeafGL ⟨pos, hpos⟩ ⟨layer, hlay⟩ ⟨owner, hown⟩ ⟨idx1, hlf⟩
            let nr := extractPayloadNode q hiMask 1
            if q = siteQuery s [nr] then some (s, [nr]) else none
          else none
        else none
      else none
    else none
  else none

def frameBgsNode (q : Query) (layer w1 idx1 idx2 hiMask : Nat) : Option (Site × List Node) :=
  let pos := w1 % 2 ^ 40
  let bkt := (w1 / 2 ^ 40) % 2 ^ 8
  let owner := w1 / 2 ^ 48
  if hpos : pos < 2 ^ H_TOTAL then
    if _hbkt : bkt = 0 then
      if hlay : layer < BGS_ROUNDS then
        if hown : owner < bgsNumOwners layer then
          if hd : idx2 < bgsRoundL layer then
            if hidx : idx1 < 2 ^ idx2 then
              let s : Site := .bgsNode ⟨pos, hpos⟩ ⟨layer, hlay⟩ ⟨owner, hown⟩ ⟨idx2, hd⟩ ⟨idx1, hidx⟩
              let n0 := extractPayloadNode q hiMask 0
              let n1 := extractPayloadNode q hiMask 1
              if q = siteQuery s [n0, n1] then some (s, [n0, n1]) else none
            else none
          else none
        else none
      else none
    else none
  else none

def frameBgsMerkle (q : Query) (w1 idx1 idx2 hiMask : Nat) : Option (Site × List Node) :=
  let pos := w1 % 2 ^ 40
  let bkt := (w1 / 2 ^ 40) % 2 ^ 8
  let owner := w1 / 2 ^ 48
  if hpos : pos < 2 ^ H_TOTAL then
    if _hbkt : bkt = 0 ∧ owner = 0 then
      if hh : idx2 < BGS_U_LOG - 1 then
        if hidx : idx1 < 2 ^ (BGS_U_LOG - 1 - idx2) then
          let s : Site := .bgsMerkle ⟨pos, hpos⟩ ⟨idx2, hh⟩ ⟨idx1, hidx⟩
          let n0 := extractPayloadNode q hiMask 0
          let n1 := extractPayloadNode q hiMask 1
          if q = siteQuery s [n0, n1] then some (s, [n0, n1]) else none
        else none
      else none
    else none
  else none

def frameFromFields (q : Query) (kind layer w1 idx1 idx2 step hiMask : Nat) :
    Option (Site × List Node) :=
  match kind with
  | 0 => frameHtF q layer w1 idx1 idx2 step hiMask
  | 1 => frameHtLeaf q layer w1 idx1 hiMask
  | 2 => frameHtH q layer w1 idx1 idx2 hiMask
  | 3 => frameBgsGuard q layer w1 idx1 idx2 step hiMask
  | 4 => frameBgsLeaf q layer w1 idx1 hiMask
  | 5 => frameBgsNode q layer w1 idx1 idx2 hiMask
  | 6 => frameBgsMerkle q w1 idx1 idx2 hiMask
  | _ => none

def frame (q : Query) : Option (Site × List Node) :=
  let w0 := (unpackWord q.2 0).toNat
  let w1 := (unpackWord q.2 1).toNat
  frameFromFields q ((w0 / 2 ^ 8) % 16) ((w0 / 2 ^ 12) % 16) w1
    ((w0 / 2 ^ 16) % 4096) ((w0 / 2 ^ 28) % 32) ((w0 / 2 ^ 33) % 128) (w0 / 2 ^ 40)

private theorem of_dite_some {p : Prop} [Decidable p] {α : Type*} {f : p → Option α} {v : α}
    (h : (if hp : p then f hp else none) = some v) : ∃ hp : p, f hp = some v := sorry

private theorem of_ite_some {p : Prop} [Decidable p] {α : Type*} {x : Option α} {v : α}
    (h : (if p then x else none) = some v) : p ∧ x = some v := sorry

private theorem of_frameHtF {q layer w1 i1 i2 st hm s xs}
    (h : frameHtF q layer w1 i1 i2 st hm = some (s, xs)) :
    q = siteQuery s xs ∧ xs.length = (parents s).length := sorry

private theorem of_frameHtLeaf {q layer w1 i1 hm s xs}
    (h : frameHtLeaf q layer w1 i1 hm = some (s, xs)) :
    q = siteQuery s xs ∧ xs.length = (parents s).length := sorry

private theorem of_frameHtH {q layer w1 i1 i2 hm s xs}
    (h : frameHtH q layer w1 i1 i2 hm = some (s, xs)) :
    q = siteQuery s xs ∧ xs.length = (parents s).length := sorry

private theorem of_frameBgsGuard {q layer w1 i1 i2 st hm s xs}
    (h : frameBgsGuard q layer w1 i1 i2 st hm = some (s, xs)) :
    q = siteQuery s xs ∧ xs.length = (parents s).length := sorry

private theorem of_frameBgsLeaf {q layer w1 i1 hm s xs}
    (h : frameBgsLeaf q layer w1 i1 hm = some (s, xs)) :
    q = siteQuery s xs ∧ xs.length = (parents s).length := sorry

private theorem of_frameBgsNode {q layer w1 i1 i2 hm s xs}
    (h : frameBgsNode q layer w1 i1 i2 hm = some (s, xs)) :
    q = siteQuery s xs ∧ xs.length = (parents s).length := sorry

private theorem of_frameBgsMerkle {q w1 i1 i2 hm s xs}
    (h : frameBgsMerkle q w1 i1 i2 hm = some (s, xs)) :
    q = siteQuery s xs ∧ xs.length = (parents s).length := sorry

theorem siteQuery_of_frame {q : Query} {s : Site} {xs : List Node}
    (hf : frame q = some (s, xs)) :
    q = siteQuery s xs ∧ xs.length = (parents s).length := sorry

theorem queryTag_eq_zero_of_frame {q : Query} {res : Site × List Node}
    (hf : frame q = some res) : queryTag q = TAG_CIRCUIT := sorry

private theorem lt_4096_of_lt_pow {a k : Nat} (ha : a < 2 ^ k) (hk : k ≤ 12) : a < 4096 := sorry

theorem frame_siteQuery (s : Site) (xs : List Node) (hlen : xs.length = (parents s).length) :
    frame (siteQuery s xs) = some (s, xs) := sorry

/-! ### 3. PRF, `PRF_MSG`, `H_msg`, and `H_wots` Framing -/

def combinePrfAns (lo hi : BitVec 128) : BitVec 256 := hi ++ lo

@[simp] theorem extractLo_combinePrfAns (lo hi : BitVec 128) :
    (combinePrfAns lo hi).extractLsb' 0 128 = lo := sorry

@[simp] theorem extractHi_combinePrfAns (lo hi : BitVec 128) :
    (combinePrfAns lo hi).extractLsb' 128 128 = hi := sorry

def seedPrfQuery (skSeed : BitVec 128) : Seed → Query
  | .bgs11 pos owner leaf => wireBgsPrf pos.val 11 owner.val (leaf.val / 2) skSeed
  | .ht l tree leaf ci => wirePrfHt l.val tree.val leaf.val (ci.val / 2) skSeed

def prfFrameBgs (skSeed : BitVec 128) (q : Query) (layer word1 idx1 : Nat) :
    Option (Seed × Option Seed) :=
  let pos := word1 % 2 ^ 40
  let bkt := (word1 / 2 ^ 40) % 2 ^ 8
  let owner := word1 / 2 ^ 48
  if _ : layer = 11 then
    if hpos : pos < 2 ^ H_TOTAL then
      if _ : bkt = 0 then
        if hown : owner < 256 then
          if hp : idx1 < 2 then
            if q = wireBgsPrf pos 11 owner idx1 skSeed then
              some (.bgs11 ⟨pos, hpos⟩ ⟨owner, hown⟩ ⟨2 * idx1, by omega⟩,
                some (.bgs11 ⟨pos, hpos⟩ ⟨owner, hown⟩ ⟨2 * idx1 + 1, by omega⟩))
            else none
          else none
        else none
      else none
    else none
  else none

def prfFrameHt (skSeed : BitVec 128) (q : Query) (layer word1 idx1 idx2 : Nat) :
    Option (Seed × Option Seed) :=
  if hl : layer < D_LAYERS then
    if htr : word1 < 2 ^ htTreeBits layer then
      if hlf : idx1 < 2 ^ htHeight layer then
        if hp : idx2 < (htL layer + 1) / 2 then
          if q = wirePrfHt layer word1 idx1 idx2 skSeed then
            let s0 : Seed := .ht ⟨layer, hl⟩ ⟨word1, htr⟩ ⟨idx1, hlf⟩ ⟨2 * idx2, by dsimp only; have := htL_pos layer; omega⟩
            let s1 : Option Seed :=
              if h1 : 2 * idx2 + 1 < htL layer then
                some (.ht ⟨layer, hl⟩ ⟨word1, htr⟩ ⟨idx1, hlf⟩ ⟨2 * idx2 + 1, h1⟩)
              else none
            some (s0, s1)
          else none
        else none
      else none
    else none
  else none

def prfFrame (skSeed : BitVec 128) (q : Query) : Option (Seed × Option Seed) :=
  let w0 := (unpackWord q.2 0).toNat
  let w1 := (unpackWord q.2 1).toNat
  match (w0 / 2 ^ 8) % 16 with
  | 0 => prfFrameHt skSeed q ((w0 / 2 ^ 12) % 16) w1 ((w0 / 2 ^ 16) % 4096) ((w0 / 2 ^ 28) % 32)
  | 1 => prfFrameBgs skSeed q ((w0 / 2 ^ 12) % 16) w1 ((w0 / 2 ^ 16) % 4096)
  | _ => none

theorem prfFrame_wireBgsPrf (skSeed : BitVec 128)
    (pos : Fin (2 ^ H_TOTAL)) (owner : Fin 256) (pair : Fin 2) :
    prfFrame skSeed (wireBgsPrf pos.val 11 owner.val pair.val skSeed) =
      some (.bgs11 pos owner ⟨2 * pair.val, by omega⟩,
        some (.bgs11 pos owner ⟨2 * pair.val + 1, by omega⟩)) := sorry

theorem prfFrame_wirePrfHt (skSeed : BitVec 128)
    (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val))
    (pair : Fin ((htL l.val + 1) / 2)) :
    prfFrame skSeed (wirePrfHt l.val tr.val lf.val pair.val skSeed) =
      some (.ht l tr lf ⟨2 * pair.val, by have := htL_pos l.val; omega⟩,
        if h1 : 2 * pair.val + 1 < htL l.val then
          some (.ht l tr lf ⟨2 * pair.val + 1, h1⟩)
        else none) := sorry

theorem wirePrf_of_prfFrame {skSeed : BitVec 128} {q : Query} {s0 : Seed} {os1 : Option Seed}
    (hf : prfFrame skSeed q = some (s0, os1)) :
    q = seedPrfQuery skSeed s0 ∧ (∀ s1, os1 = some s1 → q = seedPrfQuery skSeed s1) := sorry

theorem queryTag_eq_prf_of_prfFrame {skSeed : BitVec 128} {q : Query} {res : Seed × Option Seed}
    (hf : prfFrame skSeed q = some res) : queryTag q = TAG_PRF := sorry

def pack2Words (w0 w1 : BitVec 64) : BitVec 128 := w1 ++ w0
def pack4Words (w0 w1 w2 w3 : BitVec 64) : Message := BitVec.cast (by decide) ((w3 ++ w2) ++ (w1 ++ w0))

theorem pack2Words_extract (x : BitVec 128) :
    pack2Words (x.extractLsb' 0 64) (x.extractLsb' 64 64) = x := sorry

theorem pack4Words_extract (m : Message) :
    pack4Words (m.extractLsb' 0 64) (m.extractLsb' 64 64)
      (m.extractLsb' 128 64) (m.extractLsb' 192 64) = m := sorry

def extractSkSeed (q : Query) : BitVec 128 := pack2Words (unpackWord q.2 2) (unpackWord q.2 3)
def extractSkPrf (q : Query) : BitVec 128 := pack2Words (unpackWord q.2 1) (unpackWord q.2 2)
def extractMsg36 (q : Query) : Message :=
  pack4Words (unpackWord q.2 3) (unpackWord q.2 4) (unpackWord q.2 5) (unpackWord q.2 6)

theorem extractSkSeed_wirePrf (isBgs : Bool) (l w1 i1 i2 : Nat) (skSeed : BitVec 128) :
    extractSkSeed (wirePrf isBgs l w1 i1 i2 skSeed) = skSeed := sorry

theorem extractSkSeed_of_prfFrame {skSeed : BitVec 128} {q : Query} {res : Seed × Option Seed}
    (hf : prfFrame skSeed q = some res) :
    queryTag q = TAG_PRF ∧ extractSkSeed q = skSeed := sorry

/-- All seeds referenced by a `TAG_PRF` query regardless of `skSeed`. -/
def prfSeedsOfQuery (q : Query) : List Seed :=
  match prfFrame (extractSkSeed q) q with
  | none => []
  | some (s0, none) => [s0]
  | some (s0, some s1) => [s0, s1]

theorem prfSeedsOfQuery_mem_of_prfFrame {skSeed : BitVec 128} {q : Query} {s0 : Seed} {os1 : Option Seed}
    (hf : prfFrame skSeed q = some (s0, os1)) :
    s0 ∈ prfSeedsOfQuery q ∧ (∀ s1, os1 = some s1 → s1 ∈ prfSeedsOfQuery q) := sorry

theorem extractSkPrf_wirePrfMsg (skPrf : BitVec 128) (msg : Message) :
    extractSkPrf (wirePrfMsg skPrf msg) = skPrf := sorry

theorem extractMsg36_wirePrfMsg (skPrf : BitVec 128) (msg : Message) :
    extractMsg36 (wirePrfMsg skPrf msg) = msg := sorry

def prfMsgFrame (skPrf : BitVec 128) (q : Query) : Option Message :=
  let msg := extractMsg36 q
  if q = wirePrfMsg skPrf msg then some msg else none

theorem prfMsgFrame_wirePrfMsg (skPrf : BitVec 128) (msg : Message) :
    prfMsgFrame skPrf (wirePrfMsg skPrf msg) = some msg := sorry

theorem wirePrfMsg_of_prfMsgFrame {skPrf : BitVec 128} {q : Query} {msg : Message}
    (hf : prfMsgFrame skPrf q = some msg) : q = wirePrfMsg skPrf msg := sorry

theorem queryTag_of_prfMsgFrame {skPrf : BitVec 128} {q : Query} {msg : Message}
    (hf : prfMsgFrame skPrf q = some msg) :
    queryTag q = TAG_PRF_MSG ∧ extractSkPrf q = skPrf := sorry

def rOfWords (w1 w2 : BitVec 64) : RVal := BitVec.cast (by decide) (w2.extractLsb' 0 32 ++ w1)

theorem rOfWords_extract (r : RVal) :
    rOfWords (r.extractLsb' 0 64) ((r.extractLsb' 64 32).setWidth 64) = r := sorry

def hMsgFrame (q : Query) : Option (RVal × Message) :=
  let r := rOfWords (unpackWord q.2 1) (unpackWord q.2 2)
  let msg := extractMsg36 q
  if q = wireHMsg r msg then some (r, msg) else none

theorem hMsgFrame_wireHMsg (r : RVal) (msg : Message) :
    hMsgFrame (wireHMsg r msg) = some (r, msg) := sorry

theorem wireHMsg_of_hMsgFrame {q : Query} {r : RVal} {msg : Message}
    (hf : hMsgFrame q = some (r, msg)) : q = wireHMsg r msg := sorry

theorem queryTag_of_hMsgFrame {q : Query} {res : RVal × Message}
    (hf : hMsgFrame q = some res) : queryTag q = TAG_H_MSG := sorry

def wotsFrame (q : Query) : Option (WotsLeaf × Nat × Node × Node) :=
  let w0 := (unpackWord q.2 0).toNat
  let l := (w0 / 2 ^ 8) % 16
  let leaf := (w0 / 2 ^ 12) % 4096
  let ctr := (w0 / 2 ^ 24) % 2 ^ 24
  let tree := (unpackWord q.2 1).toNat
  let lt := mkNodeWords (unpackWord q.2 2) (unpackWord q.2 3) (decide ((w0 / 2 ^ 48) % 2 = 1))
  let rt := mkNodeWords (unpackWord q.2 4) (unpackWord q.2 5) (decide ((w0 / 2 ^ 49) % 2 = 1))
  if hl : l < D_LAYERS then
    if htr : tree < 2 ^ htTreeBits l then
      if hlf : leaf < 2 ^ htHeight l then
        if q = wireHWots l tree leaf ctr lt rt then
          some (⟨⟨l, hl⟩, ⟨tree, htr⟩, ⟨leaf, hlf⟩⟩, ctr, lt, rt)
        else none
      else none
    else none
  else none

theorem wotsFrame_wireHWots (w : WotsLeaf) (ctr : Nat) (lt rt : Node) :
    wotsFrame (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt) =
      some (w, ctr % 2 ^ 24, lt, rt) := sorry

theorem wireHWots_of_wotsFrame {q : Query} {w : WotsLeaf} {c : Nat} {lt rt : Node}
    (hf : wotsFrame q = some (w, c, lt, rt)) :
    q = wireHWots w.l.val w.tree.val w.leaf.val c lt rt ∧ c < 2 ^ 24 := sorry

theorem queryTag_of_wotsFrame {q : Query} {res : WotsLeaf × Nat × Node × Node}
    (hf : wotsFrame q = some res) : queryTag q = TAG_H_WOTS := sorry

/-! ### 4. Planted Circuit Overlay & `AgreesOnCircuit` -/

def ordinaryCircuitOverlay (h_base : Hash) (skSeed : BitVec 128) (v : CircuitVals) : Hash :=
  fun q =>
    match frame q with
    | some (s, xs) => if xs = (parents s).map (labelNode v) then v.av s else h_base q
    | none =>
      match prfFrame skSeed q with
      | some (s0, some s1) => combinePrfAns (v.sv s0) (v.sv s1)
      | some (s0, none) => combinePrfAns (v.sv s0) ((h_base q).extractLsb' 128 128)
      | none => h_base q

structure AgreesOnCircuit (h : Hash) (skSeed : BitVec 128) (v : CircuitVals) : Prop where
  site : ∀ s : Site, (∀ k, ¬ ReservedRoot s k) → h (canonicalQuery v s) = v.av s
  prfBgsLo : ∀ (pos : Fin (2 ^ H_TOTAL)) (owner : Fin 256) (pair : Fin 2),
    (h (wireBgsPrf pos.val 11 owner.val pair.val skSeed)).extractLsb' 0 128 =
      v.sv (.bgs11 pos owner ⟨2 * pair.val, by omega⟩)
  prfBgsHi : ∀ (pos : Fin (2 ^ H_TOTAL)) (owner : Fin 256) (pair : Fin 2),
    (h (wireBgsPrf pos.val 11 owner.val pair.val skSeed)).extractLsb' 128 128 =
      v.sv (.bgs11 pos owner ⟨2 * pair.val + 1, by omega⟩)
  prfHtLo : ∀ (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val))
      (pair : Fin ((htL l.val + 1) / 2)),
    (h (wirePrfHt l.val tr.val lf.val pair.val skSeed)).extractLsb' 0 128 =
      v.sv (.ht l tr lf ⟨2 * pair.val, by have := htL_pos l.val; omega⟩)
  prfHtHi : ∀ (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val))
      (pair : Fin ((htL l.val + 1) / 2)) (h1 : 2 * pair.val + 1 < htL l.val),
    (h (wirePrfHt l.val tr.val lf.val pair.val skSeed)).extractLsb' 128 128 =
      v.sv (.ht l tr lf ⟨2 * pair.val + 1, h1⟩)

theorem frame_eq_none_of_queryTag_ne {q : Query} (h : queryTag q ≠ TAG_CIRCUIT) : frame q = none := sorry

theorem ordinaryCircuitOverlay_of_prf_pair (h_base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    {q : Query} {s0 s1 : Seed} (hf : frame q = none) (hp : prfFrame skSeed q = some (s0, some s1)) :
    ordinaryCircuitOverlay h_base skSeed v q = combinePrfAns (v.sv s0) (v.sv s1) := sorry

theorem ordinaryCircuitOverlay_of_prf_single (h_base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    {q : Query} {s0 : Seed} (hf : frame q = none) (hp : prfFrame skSeed q = some (s0, none)) :
    ordinaryCircuitOverlay h_base skSeed v q = combinePrfAns (v.sv s0) ((h_base q).extractLsb' 128 128) := sorry

theorem ordinaryCircuitOverlay_agrees (h_base : Hash) (skSeed : BitVec 128) (v : CircuitVals) :
    AgreesOnCircuit (ordinaryCircuitOverlay h_base skSeed v) skSeed v := sorry

/-! A searched column is identified by its physical frame, not by its counter.
Reserve the synthetic full root (and the PK) for one ordered pair only. -/

theorem frame_joinZ (k : TreeKey) (j : Col k) (s z : Node) :
    frame (joinZ k j s z) = some (colSite k j,[s,z]) := sorry

theorem joinZ_eq_iff {k k' : TreeKey} {j : Col k} {j' : Col k'} {s z s' z' : Node} :
    joinZ k j s z = joinZ k' j' s' z' ↔ colSite k j = colSite k' j' ∧ s = s' ∧ z = z' := sorry

theorem joinZ_header {k k' : TreeKey} {j : Col k} {j' : Col k'} {s z s' z' : Node}
    (eq : joinZ k j s z = joinZ k' j' s' z') : k = k' ∧ j.val = j'.val := sorry

theorem frame_canonicalQuery (v : CircuitVals) (s : Site) :
    frame (canonicalQuery v s) = some (s,(parents s).map (labelNode v)) := sorry

theorem frame_openingQuery (v : CircuitVals) (f : ForestZ) (s : Site) :
    frame (openingQuery v f s) = some (s,(parents s).map (openingLabel v f)) := sorry

open PadRows

def joinCell (k : TreeKey) (x : Col k × (Node × Node)) : Query :=
  joinZ k x.1 x.2.1 x.2.2

theorem joinCell_injective (k : TreeKey) : Function.Injective (joinCell k) := sorry

noncomputable def columnsHash (k : TreeKey) (g : PadTable.Cols Node (Depth k)) : Hash := by
  classical
  exact fun q => if he : ∃ x, joinCell k x = q then
    PadTable.coord (level he.choose.1) g he.choose.2 else 0

theorem columnsHash_cell (k : TreeKey) (g : PadTable.Cols Node (Depth k))
    (x : Col k × (Node × Node)) :
    columnsHash k g (joinCell k x) = PadTable.coord (level x.1) g x.2 := sorry

theorem columns_columnsHash (k : TreeKey) (g : PadTable.Cols Node (Depth k)) :
    columns k (columnsHash k g) = g := sorry

theorem complete_witness {k : TreeKey} {i : PadInputs k.1.val} {init : Tape k} {r : PadRecord k}
    (hv : ValidRecord i init r) : ∃ h, CompletesRecord r h := sorry

end ShrincsGolfCandidate.M167_2832.SecFrame

namespace ShrincsGolfCandidate.M167_2832.SecCircuit
open ShrincsGolf OracleComp OracleSpec Scheme SecFrame PadRows

theorem recordReplay_consistent {k : TreeKey} {i : PadInputs k.1.val} {init : Tape k} {r : PadRecord k}
    (hv : ValidRecord i init r) {a : TriedRow} (ha : a ∈ r.rows) :
    recordReplay r (a.key k) = some a.raw := sorry

theorem ValidRecord.visited {k : TreeKey} {i : PadInputs k.1.val} {init : Tape k} {r : PadRecord k}
    (hv : ValidRecord i init r) {h : Hash} (hc : CompletesRecord r h) {q : Query}
    (hq : recordReplay r q ≠ none) : q ∈ queryTrace h (scanM (k := k) i PAD_TRIALS 0) := sorry

theorem ValidRecord.executed {k : TreeKey} {i : PadInputs k.1.val} {init : Tape k} {r : PadRecord k}
    (hv : ValidRecord i init r) {h : Hash} (hc : CompletesRecord r h) {q : Query}
    (hq : q ∈ queryTrace h (scanM (k := k) i PAD_TRIALS 0)) : recordReplay r q = some (h q) := sorry

theorem ValidRecord.initial {k : TreeKey} {i : PadInputs k.1.val} {init : Tape k} {r : PadRecord k}
    (hv : ValidRecord i init r) {a : TriedRow} (hm : a ∈ initialRowStream k i init) : a ∈ r.rows := sorry

theorem initial_row_canonical (v : CircuitVals) (k : TreeKey) (j : Col k) :
    let a := row k (0,zeroPath (k := k) (inputsOfVals v k) (initialTape v k)) j
    a.key k = canonicalQuery v (colSite k j) ∧ a.raw = v.av (colSite k j) := sorry

theorem ValidRecord.baseline {k : TreeKey} {v : CircuitVals} {r : PadRecord k}
    (hv : ValidRecord (inputsOfVals v k) (initialTape v k) r) (j : Col k) :
    recordReplay r (canonicalQuery v (colSite k j)) = some (v.av (colSite k j)) := sorry

theorem authRawZ_winner {v : CircuitVals} {f : ForestZ} {k : TreeKey} (hs : searched k)
    (valid : ValidRecord (inputsOfVals v k) (initialTape v k) (f k))
    {w : PadSpine k.1.val} (win : (f k).outcome = .found w) (j : Col k) :
    merkleNodeOf (authRawZ v f (colSite k j)) = w.path j.succ := sorry

theorem ValidRecord.framed {k : TreeKey} {i : PadInputs k.1.val} {init : Tape k} {r : PadRecord k}
    (hv : ValidRecord i init r) {a : TriedRow} (ha : a ∈ r.rows) :
    ∃ j : Col k, frame (a.key k) = some (colSite k j,[a.left,a.right]) := sorry

end ShrincsGolfCandidate.M167_2832.SecCircuit

namespace ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open Wire Scheme SecCircuit

attribute [local instance 10] Classical.propDecidable

noncomputable def searchKey? (s : Site) : Option TreeKey := by
  classical exact (siteTree? s).bind fun k => if SearchSite s k then some k else none

noncomputable def rootKey? (s : Site) : Option TreeKey := by
  classical exact (siteTree? s).bind fun k => if ReservedRoot s k then some k else none

noncomputable def padRole (s : Site) : Option (TreeKey ⊕ TreeKey) :=
  match searchKey? s with
  | some k => some (.inl k)
  | none => (rootKey? s).map Sum.inr

def selectedRootQuery {k : TreeKey} (r : PadRecord k) : Option Query :=
  let addr := fun y => wireH k.1.val k.2.val 0 (htHeight k.1.val - 1) r.inputs.left y
  match r.outcome with
  | .found w => some (addr (w.path (Fin.last _)))
  | .exhausted => if k.1.val = 3 then none else some (addr (r.inputs.basePath (Fin.last _)))

theorem searchKey_col {k : TreeKey} (hs : searched k) (j : Col k) : searchKey? (colSite k j) = some k := sorry

theorem searchKey_iff {s : Site} {k : TreeKey} : searchKey? s = some k ↔ SearchSite s k := sorry

theorem rootKey_iff {s : Site} {k : TreeKey} : rootKey? s = some k ↔ ReservedRoot s k := sorry

theorem searchKey_root (k : TreeKey) : searchKey? (rootSite k) = none := sorry

/-- The top root is absent on exhaustion. The unused lower full root has a
single selected address, also on the totalized analysis branch. -/
def RootActive (k : TreeKey) (r : PadRecord k) : Prop :=
  k.1.val ≠ 3 ∨ ∃ w, r.outcome = .found w

noncomputable def circuitOverlay (base : Hash) (seed : BitVec 128) (v : CircuitVals) (f : ForestZ) :
    Hash := by
  classical
  exact fun q => match frame q with
    | none => ordinaryCircuitOverlay base seed v q
    | some (s,_) =>
      match searchKey? s with
      | some k => (recordReplay (f k) q).getD (base q)
      | none =>
        match rootKey? s with
        | some k => if RootActive k (f k) ∧ q = openingQuery v f s then v.av s else base q
        | none => ordinaryCircuitOverlay base seed v q

structure AgreesOnSearchZ (h : Hash) (seed : BitVec 128) (v : CircuitVals) (f : ForestZ) : Prop where
  ordinary : AgreesOnCircuit h seed v
  complete : ∀ k, searched k → CompletesRecord (f k) h
  scan : ∀ k, searched k → evalWithAnswerFn h (searchPadM k.1.val k.2.val (inputsOfVals v k)) = (f k).outcome
  root : ∀ k, searched k → RootActive k (f k) → h (openingQuery v f (rootSite k)) = v.av (rootSite k)

theorem circuitOverlay_of_search_frame (base : Hash) (seed : BitVec 128) (v : CircuitVals) (f : ForestZ)
    {k : TreeKey} {q : Query} {s : Site} {xs : List Node} (hf : frame q = some (s,xs))
    (hs : SearchSite s k) : circuitOverlay base seed v f q = (recordReplay (f k) q).getD (base q) := sorry

theorem circuitOverlay_of_root_frame (base : Hash) (seed : BitVec 128) (v : CircuitVals) (f : ForestZ)
    {k : TreeKey} {q : Query} {xs : List Node} (hf : frame q = some (rootSite k,xs)) (hs : searched k) :
    circuitOverlay base seed v f q =
      if RootActive k (f k) ∧ q = openingQuery v f (rootSite k) then v.av (rootSite k) else base q := sorry

theorem circuitOverlay_off (base : Hash) (seed : BitVec 128) (v : CircuitVals) (f : ForestZ)
    {q : Query} (hf : frame q = none) : circuitOverlay base seed v f q = ordinaryCircuitOverlay base seed v q := sorry

theorem circuitOverlay_of_prf_pair (base : Hash) (seed : BitVec 128) (v : CircuitVals) (f : ForestZ)
    {q : Query} {s0 s1 : Seed} (hf : frame q = none) (hp : prfFrame seed q = some (s0,some s1)) :
    circuitOverlay base seed v f q = combinePrfAns (v.sv s0) (v.sv s1) := sorry

theorem circuitOverlay_of_prf_single (base : Hash) (seed : BitVec 128) (v : CircuitVals) (f : ForestZ)
    {q : Query} {s0 : Seed} (hf : frame q = none) (hp : prfFrame seed q = some (s0,none)) :
    circuitOverlay base seed v f q = combinePrfAns (v.sv s0) ((base q).extractLsb' 128 128) := sorry

theorem circuitOverlay_agrees (base : Hash) (seed : BitVec 128) {v : CircuitVals} {f : ForestZ}
    (hv : ValidForest v f) : AgreesOnSearchZ (circuitOverlay base seed v f) seed v f := sorry

end ShrincsGolfCandidate.M167_2832.SecFrame
