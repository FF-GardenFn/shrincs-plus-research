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
    mkNodeWords (nodeLo0 nd) (nodeLo1 nd) (nd.getLsbD 128) = nd := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [mkNodeWords, nodeLo0, nodeLo1, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp [h64, show i < 128 by omega]
  · by_cases h128 : i < 128
    · simp [h64, h128, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
    · have hi128 : i = 128 := by omega
      subst hi128
      simp

def extractPayloadNode (q : Query) (hiMask i : Nat) : Node :=
  mkNodeWords (unpackWord q.2 (2 + 2 * i)) (unpackWord q.2 (2 + 2 * i + 1))
    (decide ((hiMask / 2 ^ i) % 2 = 1))

def extractPayloadNodes (q : Query) (hiMask n : Nat) : List Node :=
  (List.range n).map (extractPayloadNode q hiMask)

private theorem nodeHiBit_eq_decide (nd : Node) : decide (nodeHiBit nd = 1) = nd.getLsbD 128 := by
  unfold nodeHiBit; cases nd.getLsbD 128 <;> decide

private theorem hiMaskOf_lt_pow24 {ns : List Node} (h : ns.length ≤ 24) : hiMaskOf ns < 2 ^ 24 := by
  have aux : ∀ (l : List Node) (base acc : Nat),
      acc < 2 ^ base →
      (l.zipIdx base).foldl (fun a (nd, i) => a + nodeHiBit nd * 2 ^ i) acc < 2 ^ (base + l.length) := by
    intro l
    induction l with
    | nil => intro base acc hacc; simpa using hacc
    | cons x xs ih =>
      intro base acc hacc
      simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
      have hb : nodeHiBit x * 2 ^ base ≤ 2 ^ base := by unfold nodeHiBit; split <;> simp
      have hstep : acc + nodeHiBit x * 2 ^ base < 2 ^ (base + 1) := by rw [pow_succ]; omega
      have := ih (base + 1) (acc + nodeHiBit x * 2 ^ base) hstep
      rwa [show base + 1 + xs.length = base + (xs.length + 1) by omega] at this
  have hlt : hiMaskOf ns < 2 ^ ns.length := by unfold hiMaskOf; simpa using aux ns 0 0 (by norm_num)
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) h)

private theorem extractPayloadNode_wireCircuit (b : Nat) (hb : 1 ≤ b)
    (kind lay w1 i1 i2 st : Nat) (ns : List Node) (hbnd : 2 + 2 * ns.length ≤ 8 * b)
    (i : Nat) (hi : i < ns.length) :
    extractPayloadNode (wireCircuit b hb kind lay w1 i1 i2 st ns) (hiMaskOf ns) i = ns[i] := by
  unfold extractPayloadNode
  have hw0 := query_word b hb (fun w =>
    if w = 0 then packHdr0 TAG_CIRCUIT kind lay i1 i2 st (hiMaskOf ns)
    else if w = 1 then BitVec.ofNat 64 w1
    else nodesPayloadWord ns (w - 2)) (j := 2 + 2 * i) (by omega)
  have hw1 := query_word b hb (fun w =>
    if w = 0 then packHdr0 TAG_CIRCUIT kind lay i1 i2 st (hiMaskOf ns)
    else if w = 1 then BitVec.ofNat 64 w1
    else nodesPayloadWord ns (w - 2)) (j := 2 + 2 * i + 1) (by omega)
  change mkNodeWords (unpackWord (wireCircuit b hb kind lay w1 i1 i2 st ns).2 (2 + 2 * i))
      (unpackWord (wireCircuit b hb kind lay w1 i1 i2 st ns).2 (2 + 2 * i + 1))
      (decide ((hiMaskOf ns / 2 ^ i) % 2 = 1)) = ns[i]
  rw [wireCircuit, hw0, hw1]
  simp only [show 2 + 2 * i ≠ 0 by omega, show 2 + 2 * i ≠ 1 by omega,
    show 2 + 2 * i + 1 ≠ 0 by omega, show 2 + 2 * i + 1 ≠ 1 by omega, ↓reduceIte,
    nodesPayloadWord, show 2 + 2 * i - 2 = 2 * i by omega,
    show 2 + 2 * i + 1 - 2 = 2 * i + 1 by omega,
    show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega,
    show 2 * i % 2 = 0 by omega, show (2 * i + 1) % 2 ≠ 0 by omega,
    List.getElem?_eq_getElem hi, hiMaskOf_bit ns hi, nodeHiBit_eq_decide]
  exact mkNodeWords_extract ns[i]

private theorem extractPayloadNodes_wireCircuit (b : Nat) (hb : 1 ≤ b)
    (kind lay w1 i1 i2 st : Nat) (ns : List Node) (hbnd : 2 + 2 * ns.length ≤ 8 * b) :
    extractPayloadNodes (wireCircuit b hb kind lay w1 i1 i2 st ns) (hiMaskOf ns) ns.length = ns := by
  apply List.ext_getElem
  · simp [extractPayloadNodes]
  · intro i _ hi2
    simp only [extractPayloadNodes, List.getElem_map, List.getElem_range]
    exact extractPayloadNode_wireCircuit b hb kind lay w1 i1 i2 st ns hbnd i hi2

private theorem unpackWord0_wireCircuit (b : Nat) (hb : 1 ≤ b)
    (kind lay w1 i1 i2 st : Nat) (ns : List Node) :
    unpackWord (wireCircuit b hb kind lay w1 i1 i2 st ns).2 0 =
      packHdr0 TAG_CIRCUIT kind lay i1 i2 st (hiMaskOf ns) := by
  rw [wireCircuit, query_word b hb _ (by omega)]; rfl

private theorem unpackWord1_wireCircuit (b : Nat) (hb : 1 ≤ b)
    (kind lay w1 i1 i2 st : Nat) (ns : List Node) :
    unpackWord (wireCircuit b hb kind lay w1 i1 i2 st ns).2 1 = BitVec.ofNat 64 w1 := by
  rw [wireCircuit, query_word b hb _ (by omega)]; rfl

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
    w / 2 ^ 40 = h := by
  have hlt : t + k * 2 ^ 8 + l * 2 ^ 12 + i * 2 ^ 16 + j * 2 ^ 28 + s * 2 ^ 33 + h * 2 ^ 40 < 2 ^ 64 := by
    have : t + k * 2 ^ 8 + l * 2 ^ 12 + i * 2 ^ 16 + j * 2 ^ 28 + s * 2 ^ 33 + h * 2 ^ 40 ≤
        255 + 15 * 2 ^ 8 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 31 * 2 ^ 28 + 127 * 2 ^ 33 + (2 ^ 24 - 1) * 2 ^ 40 := by
      gcongr <;> omega
    exact lt_of_le_of_lt this (by norm_num)
  have hw : (packHdr0 t k l i j s h).toNat =
      t + k * 2 ^ 8 + l * 2 ^ 12 + i * 2 ^ 16 + j * 2 ^ 28 + s * 2 ^ 33 + h * 2 ^ 40 := by
    simp only [packHdr0, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hh]
    exact Nat.mod_eq_of_lt hlt
  dsimp only; rw [hw]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem bgsWord1_of_fields {pos owner : Nat} (hp : pos < 2 ^ H_TOTAL) (ho : owner < 256) :
    bgsWord1 pos 0 owner < 2 ^ 64 ∧
    bgsWord1 pos 0 owner % 2 ^ 40 = pos ∧
    (bgsWord1 pos 0 owner / 2 ^ 40) % 2 ^ 8 = 0 ∧
    bgsWord1 pos 0 owner / 2 ^ 48 = owner := by
  have hp40 : pos < 2 ^ 40 := lt_trans hp (by decide)
  have ho16 : owner < 2 ^ 16 := lt_trans ho (by decide)
  have hbw : bgsWord1 pos 0 owner = pos + owner * 2 ^ 48 := by
    unfold bgsWord1
    rw [Nat.mod_eq_of_lt hp40, Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt ho16]
  rw [hbw]
  refine ⟨by omega, by omega, by omega, by omega⟩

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
    (h : (if hp : p then f hp else none) = some v) : ∃ hp : p, f hp = some v := by
  by_cases hp : p
  · rw [dif_pos hp] at h; exact ⟨hp, h⟩
  · rw [dif_neg hp] at h; cases h

private theorem of_ite_some {p : Prop} [Decidable p] {α : Type*} {x : Option α} {v : α}
    (h : (if p then x else none) = some v) : p ∧ x = some v := by
  by_cases hp : p
  · rw [if_pos hp] at h; exact ⟨hp, h⟩
  · rw [if_neg hp] at h; cases h

private theorem of_frameHtF {q layer w1 i1 i2 st hm s xs}
    (h : frameHtF q layer w1 i1 i2 st hm = some (s, xs)) :
    q = siteQuery s xs ∧ xs.length = (parents s).length := by
  unfold frameHtF at h
  obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨_, h⟩ := of_dite_some h
  obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨_, h⟩ := of_dite_some h
  obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨hq, h⟩ := of_ite_some h
  cases h; exact ⟨hq, rfl⟩

private theorem of_frameHtLeaf {q layer w1 i1 hm s xs}
    (h : frameHtLeaf q layer w1 i1 hm = some (s, xs)) :
    q = siteQuery s xs ∧ xs.length = (parents s).length := by
  unfold frameHtLeaf at h
  obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨_, h⟩ := of_dite_some h
  obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨hq, h⟩ := of_ite_some h
  cases h; exact ⟨hq, by simp [extractPayloadNodes]⟩

private theorem of_frameHtH {q layer w1 i1 i2 hm s xs}
    (h : frameHtH q layer w1 i1 i2 hm = some (s, xs)) :
    q = siteQuery s xs ∧ xs.length = (parents s).length := by
  unfold frameHtH at h
  obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨_, h⟩ := of_dite_some h
  obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨_, h⟩ := of_dite_some h
  obtain ⟨hq, h⟩ := of_ite_some h; cases h; exact ⟨hq, rfl⟩

private theorem of_frameBgsGuard {q layer w1 i1 i2 st hm s xs}
    (h : frameBgsGuard q layer w1 i1 i2 st hm = some (s, xs)) :
    q = siteQuery s xs ∧ xs.length = (parents s).length := by
  unfold frameBgsGuard at h; dsimp only at h
  obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨_, h⟩ := of_dite_some h
  obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨_, h⟩ := of_dite_some h
  by_cases h11 : layer = 11 ∧ i2 = 2
  · rw [dif_pos h11] at h
    obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨_, h⟩ := of_dite_some h
    obtain ⟨hq, h⟩ := of_ite_some h; cases h; exact ⟨hq, rfl⟩
  · rw [dif_neg h11] at h
    obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨_, h⟩ := of_dite_some h
    obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨hq, h⟩ := of_ite_some h
    cases h; exact ⟨hq, rfl⟩

private theorem of_frameBgsLeaf {q layer w1 i1 hm s xs}
    (h : frameBgsLeaf q layer w1 i1 hm = some (s, xs)) :
    q = siteQuery s xs ∧ xs.length = (parents s).length := by
  unfold frameBgsLeaf at h; dsimp only at h
  obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨_, h⟩ := of_dite_some h
  obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨_, h⟩ := of_dite_some h
  obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨hq, h⟩ := of_ite_some h
  cases h; exact ⟨hq, rfl⟩

private theorem of_frameBgsNode {q layer w1 i1 i2 hm s xs}
    (h : frameBgsNode q layer w1 i1 i2 hm = some (s, xs)) :
    q = siteQuery s xs ∧ xs.length = (parents s).length := by
  unfold frameBgsNode at h; dsimp only at h
  obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨_, h⟩ := of_dite_some h
  obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨_, h⟩ := of_dite_some h
  obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨_, h⟩ := of_dite_some h
  obtain ⟨hq, h⟩ := of_ite_some h; cases h; exact ⟨hq, rfl⟩

private theorem of_frameBgsMerkle {q w1 i1 i2 hm s xs}
    (h : frameBgsMerkle q w1 i1 i2 hm = some (s, xs)) :
    q = siteQuery s xs ∧ xs.length = (parents s).length := by
  unfold frameBgsMerkle at h; dsimp only at h
  obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨_, h⟩ := of_dite_some h
  obtain ⟨_, h⟩ := of_dite_some h; obtain ⟨_, h⟩ := of_dite_some h
  obtain ⟨hq, h⟩ := of_ite_some h; cases h; exact ⟨hq, rfl⟩

theorem siteQuery_of_frame {q : Query} {s : Site} {xs : List Node}
    (hf : frame q = some (s, xs)) :
    q = siteQuery s xs ∧ xs.length = (parents s).length := by
  unfold frame frameFromFields at hf
  dsimp only at hf
  generalize ((unpackWord q.2 0).toNat / 2 ^ 8) % 16 = k at hf
  match k with
  | 0 => exact of_frameHtF hf
  | 1 => exact of_frameHtLeaf hf
  | 2 => exact of_frameHtH hf
  | 3 => exact of_frameBgsGuard hf
  | 4 => exact of_frameBgsLeaf hf
  | 5 => exact of_frameBgsNode hf
  | 6 => exact of_frameBgsMerkle hf
  | _ + 7 => cases hf

theorem queryTag_eq_zero_of_frame {q : Query} {res : Site × List Node}
    (hf : frame q = some res) : queryTag q = TAG_CIRCUIT := by
  rcases res with ⟨s, xs⟩
  rw [(siteQuery_of_frame hf).1]
  exact queryTag_siteQuery s xs

private theorem lt_4096_of_lt_pow {a k : Nat} (ha : a < 2 ^ k) (hk : k ≤ 12) : a < 4096 :=
  lt_of_lt_of_le ha (le_trans (Nat.pow_le_pow_right (by decide) hk) (by decide))

theorem frame_siteQuery (s : Site) (xs : List Node) (hlen : xs.length = (parents s).length) :
    frame (siteQuery s xs) = some (s, xs) := by
  cases s with
  | bgsLeaf11 pos ow lf st =>
    rcases xs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    simp only [siteQuery, List.getD_cons_zero]
    generalize hq : wireBgsGuard pos.val 11 ow.val 2 lf.val st.val x = q
    have hw0 : unpackWord q.2 0 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD 11 lf.val 2 st.val (hiMaskOf [x]) := by
      rw [← hq, wireBgsGuard]; exact unpackWord0_wireCircuit ..
    have hbw := bgsWord1_of_fields pos.isLt ow.isLt
    have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 ow.val := by
      rw [← hq, wireBgsGuard, unpackWord1_wireCircuit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbw.1]
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_BGS_GUARD 11 lf.val 2 st.val (hiMaskOf [x])
      (by decide) (by decide) (by decide) (lt_trans lf.isLt (by decide)) (by decide)
      (lt_trans st.isLt (by decide)) (hiMaskOf_lt_pow24 (by simp))
    have hnd : extractPayloadNode q (hiMaskOf [x]) 0 = x := by
      rw [← hq, wireBgsGuard]
      exact extractPayloadNode_wireCircuit 1 (by decide) KIND_BGS_GUARD 11 (bgsWord1 pos.val 0 ow.val) lf.val 2 st.val [x] (by simp) 0 (by simp)
    unfold frame; dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    dsimp only [frameFromFields]
    unfold frameBgsGuard; dsimp only
    have hown : ow.val < bgsNumOwners 11 := by simp [bgsNumOwners, ow.isLt]
    simp only [hbw.2.1, hbw.2.2.1, hbw.2.2.2, hnd, pos.isLt, hown, lf.isLt, st.isLt,
      show (11 : Nat) < BGS_ROUNDS by decide, siteQuery, List.getD_cons_zero, hq,
      ↓reduceDIte, ↓reduceIte, Fin.eta, and_self]
  | bgsLeafGL pos lay ow lf =>
    rcases xs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    simp only [siteQuery, List.getD_cons_zero]
    generalize hq : wireBgsLeafGL pos.val lay.val ow.val lf.val x = q
    have hw0 : unpackWord q.2 0 = packHdr0 TAG_CIRCUIT KIND_BGS_LEAF lay.val lf.val 0 0 (hiMaskOf [0#129, x]) := by
      rw [← hq, wireBgsLeafGL]; exact unpackWord0_wireCircuit ..
    have hbw := bgsWord1_of_fields pos.isLt (lt_of_lt_of_le ow.isLt (bgsNumOwners_le_256 lay.val))
    have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 ow.val := by
      rw [← hq, wireBgsLeafGL, unpackWord1_wireCircuit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbw.1]
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_BGS_LEAF lay.val lf.val 0 0 (hiMaskOf [0#129, x])
      (by decide) (by decide) (lt_trans lay.isLt (by decide)) (lt_trans lf.isLt (by decide))
      (by decide) (by decide) (hiMaskOf_lt_pow24 (by simp))
    have hnd : extractPayloadNode q (hiMaskOf [0#129, x]) 1 = x := by
      rw [← hq, wireBgsLeafGL]
      exact extractPayloadNode_wireCircuit 1 (by decide) KIND_BGS_LEAF lay.val (bgsWord1 pos.val 0 ow.val) lf.val 0 0 [0#129, x] (by simp) 1 (by simp)
    unfold frame; dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    dsimp only [frameFromFields]
    unfold frameBgsLeaf; dsimp only
    simp only [hbw.2.1, hbw.2.2.1, hbw.2.2.2, hnd, pos.isLt, lay.isLt, ow.isLt, lf.isLt,
      siteQuery, List.getD_cons_zero, hq, ↓reduceDIte, ↓reduceIte, Fin.eta]
  | bgsEdge pos lay ow d ni st =>
    rcases xs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    simp only [siteQuery, List.getD_cons_zero]
    generalize hq : wireBgsGuard pos.val lay.val ow.val d.val ni.val st.val x = q
    have hw0 : unpackWord q.2 0 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD lay.val ni.val d.val st.val (hiMaskOf [x]) := by
      rw [← hq, wireBgsGuard]; exact unpackWord0_wireCircuit ..
    have hbw := bgsWord1_of_fields pos.isLt (lt_of_lt_of_le ow.isLt (bgsNumOwners_le_256 lay.val))
    have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 ow.val := by
      rw [← hq, wireBgsGuard, unpackWord1_wireCircuit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbw.1]
    have hni4096 : ni.val < 4096 :=
      lt_4096_of_lt_pow ni.isLt (by have := d.isLt; have := bgsRoundL_le_4 lay.val; omega)
    have hd32 : d.val < 32 := lt_of_lt_of_le d.isLt (le_trans (bgsRoundL_le_4 lay.val) (by decide))
    have hst128 : st.val < 128 := lt_of_lt_of_le st.isLt (le_trans (bgsRoundCap_le_16 d.isLt) (by decide))
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_BGS_GUARD lay.val ni.val d.val st.val (hiMaskOf [x])
      (by decide) (by decide) (lt_trans lay.isLt (by decide)) hni4096 hd32 hst128 (hiMaskOf_lt_pow24 (by simp))
    have hnd : extractPayloadNode q (hiMaskOf [x]) 0 = x := by
      rw [← hq, wireBgsGuard]
      exact extractPayloadNode_wireCircuit 1 (by decide) KIND_BGS_GUARD lay.val (bgsWord1 pos.val 0 ow.val) ni.val d.val st.val [x] (by simp) 0 (by simp)
    have hnot11d2 : ¬ (lay.val = 11 ∧ d.val = 2) := by
      rintro ⟨h1, h2⟩; have := d.isLt; have h11 : bgsRoundL lay.val = 2 := by simp [bgsRoundL, h1]
      omega
    unfold frame; dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    dsimp only [frameFromFields]
    unfold frameBgsGuard; dsimp only
    simp only [hbw.2.1, hbw.2.2.1, hbw.2.2.2, hnd, pos.isLt, lay.isLt, ow.isLt, hnot11d2,
      d.isLt, ni.isLt, st.isLt, siteQuery, List.getD_cons_zero, hq, ↓reduceDIte, ↓reduceIte, Fin.eta]
  | bgsNode pos lay ow d idx =>
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
    simp only [siteQuery, List.getD_cons_zero, List.getD_cons_succ]
    generalize hq : wireBgsNode pos.val lay.val ow.val d.val idx.val x0 x1 = q
    have hw0 : unpackWord q.2 0 = packHdr0 TAG_CIRCUIT KIND_BGS_NODE lay.val idx.val d.val 0 (hiMaskOf [x0, x1]) := by
      rw [← hq, wireBgsNode]; exact unpackWord0_wireCircuit ..
    have hbw := bgsWord1_of_fields pos.isLt (lt_of_lt_of_le ow.isLt (bgsNumOwners_le_256 lay.val))
    have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 ow.val := by
      rw [← hq, wireBgsNode, unpackWord1_wireCircuit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbw.1]
    have hidx4096 : idx.val < 4096 :=
      lt_4096_of_lt_pow idx.isLt (by have := d.isLt; have := bgsRoundL_le_4 lay.val; omega)
    have hd32 : d.val < 32 := lt_of_lt_of_le d.isLt (le_trans (bgsRoundL_le_4 lay.val) (by decide))
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_BGS_NODE lay.val idx.val d.val 0 (hiMaskOf [x0, x1])
      (by decide) (by decide) (lt_trans lay.isLt (by decide)) hidx4096 hd32 (by decide) (hiMaskOf_lt_pow24 (by simp))
    have hn0 : extractPayloadNode q (hiMaskOf [x0, x1]) 0 = x0 := by
      rw [← hq, wireBgsNode]
      exact extractPayloadNode_wireCircuit 1 (by decide) KIND_BGS_NODE lay.val (bgsWord1 pos.val 0 ow.val) idx.val d.val 0 [x0, x1] (by simp) 0 (by simp)
    have hn1 : extractPayloadNode q (hiMaskOf [x0, x1]) 1 = x1 := by
      rw [← hq, wireBgsNode]
      exact extractPayloadNode_wireCircuit 1 (by decide) KIND_BGS_NODE lay.val (bgsWord1 pos.val 0 ow.val) idx.val d.val 0 [x0, x1] (by simp) 1 (by simp)
    unfold frame; dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    dsimp only [frameFromFields]
    unfold frameBgsNode; dsimp only
    simp only [hbw.2.1, hbw.2.2.1, hbw.2.2.2, hn0, hn1, pos.isLt, lay.isLt, ow.isLt,
      d.isLt, idx.isLt, siteQuery, List.getD_cons_zero, List.getD_cons_succ, hq,
      ↓reduceDIte, ↓reduceIte, Fin.eta]
  | bgsMerkle pos h idx =>
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
    simp only [siteQuery, List.getD_cons_zero, List.getD_cons_succ]
    generalize hq : wireBgsMerkle pos.val h.val idx.val x0 x1 = q
    have hw0 : unpackWord q.2 0 = packHdr0 TAG_CIRCUIT KIND_BGS_MERKLE 0 idx.val h.val 0 (hiMaskOf [x0, x1]) := by
      rw [← hq, wireBgsMerkle]; exact unpackWord0_wireCircuit ..
    have hbw := bgsWord1_of_fields pos.isLt (by decide : 0 < 256)
    have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 0 := by
      rw [← hq, wireBgsMerkle, unpackWord1_wireCircuit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbw.1]
    have hidx4096 : idx.val < 4096 :=
      lt_4096_of_lt_pow idx.isLt (by unfold BGS_U_LOG; omega)
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_BGS_MERKLE 0 idx.val h.val 0 (hiMaskOf [x0, x1])
      (by decide) (by decide) (by decide) hidx4096 (lt_trans h.isLt (by decide)) (by decide) (hiMaskOf_lt_pow24 (by simp))
    have hn0 : extractPayloadNode q (hiMaskOf [x0, x1]) 0 = x0 := by
      rw [← hq, wireBgsMerkle]
      exact extractPayloadNode_wireCircuit 1 (by decide) KIND_BGS_MERKLE 0 (bgsWord1 pos.val 0 0) idx.val h.val 0 [x0, x1] (by simp) 0 (by simp)
    have hn1 : extractPayloadNode q (hiMaskOf [x0, x1]) 1 = x1 := by
      rw [← hq, wireBgsMerkle]
      exact extractPayloadNode_wireCircuit 1 (by decide) KIND_BGS_MERKLE 0 (bgsWord1 pos.val 0 0) idx.val h.val 0 [x0, x1] (by simp) 1 (by simp)
    unfold frame; dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    dsimp only [frameFromFields]
    unfold frameBgsMerkle; dsimp only
    simp only [hbw.2.1, hbw.2.2.1, hbw.2.2.2, hn0, hn1, pos.isLt, h.isLt, idx.isLt,
      siteQuery, List.getD_cons_zero, List.getD_cons_succ, hq, ↓reduceDIte, ↓reduceIte, Fin.eta, and_self]
  | htF l tr lf ci st =>
    rcases xs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    simp only [siteQuery, List.getD_cons_zero]
    generalize hq : wireF l.val tr.val lf.val ci.val st.val x = q
    have hw0 : unpackWord q.2 0 = packHdr0 TAG_CIRCUIT KIND_F_HT l.val lf.val ci.val st.val (hiMaskOf [x]) := by
      rw [← hq, wireF]; exact unpackWord0_wireCircuit ..
    have htr64 : tr.val < 2 ^ 64 := lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide) (le_trans (htTreeBits_le_28 l.val) (by decide)))
    have hw1 : (unpackWord q.2 1).toNat = tr.val := by
      rw [← hq, wireF, unpackWord1_wireCircuit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htr64]
    have hlf4096 : lf.val < 4096 := lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide) (htHeight_le_ten l.val)) (by decide))
    have hci32 : ci.val < 32 := lt_of_lt_of_le ci.isLt (le_trans (htL_le_22 l.val) (by decide))
    have hst128 : st.val < 128 := lt_of_lt_of_le st.isLt (le_trans (htW_sub_one_le_53 l.val) (by decide))
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_F_HT l.val lf.val ci.val st.val (hiMaskOf [x])
      (by decide) (by decide) (lt_trans l.isLt (by decide)) hlf4096 hci32 hst128 (hiMaskOf_lt_pow24 (by simp))
    have hnd : extractPayloadNode q (hiMaskOf [x]) 0 = x := by
      rw [← hq, wireF]
      exact extractPayloadNode_wireCircuit 1 (by decide) KIND_F_HT l.val tr.val lf.val ci.val st.val [x] (by simp) 0 (by simp)
    unfold frame; dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    dsimp only [frameFromFields]
    unfold frameHtF; dsimp only
    simp only [hnd, l.isLt, tr.isLt, lf.isLt, ci.isLt, st.isLt,
      siteQuery, List.getD_cons_zero, hq, ↓reduceDIte, ↓reduceIte, Fin.eta]
  | htLeaf l tr lf =>
    simp only [parents_length_htLeaf] at hlen
    simp only [siteQuery]
    generalize hq : wireWotsLeaf l.val tr.val lf.val xs = q
    have hxs22 : xs.length ≤ 22 := by
      have := htLeafArity_le_htL l.val lf.val; have := htL_le_22 l.val; omega
    have hw0 : unpackWord q.2 0 = packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF l.val lf.val 0 0 (hiMaskOf xs) := by
      rw [← hq, wireWotsLeaf]; exact unpackWord0_wireCircuit ..
    have htr64 : tr.val < 2 ^ 64 := lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide) (le_trans (htTreeBits_le_28 l.val) (by decide)))
    have hw1 : (unpackWord q.2 1).toNat = tr.val := by
      rw [← hq, wireWotsLeaf, unpackWord1_wireCircuit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htr64]
    have hlf4096 : lf.val < 4096 := lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide) (htHeight_le_ten l.val)) (by decide))
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_WOTS_LEAF l.val lf.val 0 0 (hiMaskOf xs)
      (by decide) (by decide) (lt_trans l.isLt (by decide)) hlf4096 (by decide) (by decide) (hiMaskOf_lt_pow24 (by omega))
    have hnds : extractPayloadNodes q (hiMaskOf xs) (htLeafArity l.val lf.val) = xs := by
      rw [← hlen, ← hq, wireWotsLeaf]
      exact extractPayloadNodes_wireCircuit WOTS_LEAF_BLOCKS (by decide) KIND_WOTS_LEAF l.val tr.val lf.val 0 0 xs (by unfold WOTS_LEAF_BLOCKS; omega)
    unfold frame; dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    dsimp only [frameFromFields]
    unfold frameHtLeaf; dsimp only
    simp only [hnds, l.isLt, tr.isLt, lf.isLt, siteQuery, hq, ↓reduceDIte, ↓reduceIte, Fin.eta]
  | htH l tr h idx =>
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
    simp only [siteQuery, List.getD_cons_zero, List.getD_cons_succ]
    generalize hq : wireH l.val tr.val idx.val h.val x0 x1 = q
    have hw0 : unpackWord q.2 0 = packHdr0 TAG_CIRCUIT KIND_H_HT l.val idx.val h.val 0 (hiMaskOf [x0, x1]) := by
      rw [← hq, wireH]; exact unpackWord0_wireCircuit ..
    have htr64 : tr.val < 2 ^ 64 := lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide) (le_trans (htTreeBits_le_28 l.val) (by decide)))
    have hw1 : (unpackWord q.2 1).toNat = tr.val := by
      rw [← hq, wireH, unpackWord1_wireCircuit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htr64]
    have hidx4096 : idx.val < 4096 :=
      lt_4096_of_lt_pow idx.isLt (by have := htHeight_le_ten l.val; omega)
    have hh32 : h.val < 32 := lt_of_lt_of_le h.isLt (le_trans (htHeight_le_ten l.val) (by decide))
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_H_HT l.val idx.val h.val 0 (hiMaskOf [x0, x1])
      (by decide) (by decide) (lt_trans l.isLt (by decide)) hidx4096 hh32 (by decide) (hiMaskOf_lt_pow24 (by simp))
    have hn0 : extractPayloadNode q (hiMaskOf [x0, x1]) 0 = x0 := by
      rw [← hq, wireH]
      exact extractPayloadNode_wireCircuit 1 (by decide) KIND_H_HT l.val tr.val idx.val h.val 0 [x0, x1] (by simp) 0 (by simp)
    have hn1 : extractPayloadNode q (hiMaskOf [x0, x1]) 1 = x1 := by
      rw [← hq, wireH]
      exact extractPayloadNode_wireCircuit 1 (by decide) KIND_H_HT l.val tr.val idx.val h.val 0 [x0, x1] (by simp) 1 (by simp)
    unfold frame; dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    dsimp only [frameFromFields]
    unfold frameHtH; dsimp only
    simp only [hn0, hn1, l.isLt, tr.isLt, h.isLt, idx.isLt,
      siteQuery, List.getD_cons_zero, List.getD_cons_succ, hq, ↓reduceDIte, ↓reduceIte, Fin.eta]

/-! ### 3. PRF, `PRF_MSG`, `H_msg`, and `H_wots` Framing -/

def combinePrfAns (lo hi : BitVec 128) : BitVec 256 := hi ++ lo

@[simp] theorem extractLo_combinePrfAns (lo hi : BitVec 128) :
    (combinePrfAns lo hi).extractLsb' 0 128 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [combinePrfAns, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    Nat.zero_add, hi', decide_true, Bool.true_and, ↓reduceIte]

@[simp] theorem extractHi_combinePrfAns (lo hi : BitVec 128) :
    (combinePrfAns lo hi).extractLsb' 128 128 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [combinePrfAns, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    hi', decide_true, Bool.true_and, show ¬ (128 + i < 128) by omega, ↓reduceIte,
    show 128 + i - 128 = i by omega]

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
        some (.bgs11 pos owner ⟨2 * pair.val + 1, by omega⟩)) := by
  generalize hq : wireBgsPrf pos.val 11 owner.val pair.val skSeed = q
  have hw0 : unpackWord q.2 0 = packHdr0 TAG_PRF 1 11 pair.val 0 0 0 := by
    rw [← hq, wireBgsPrf, wirePrf, query_word 1 (by decide) _ (by decide)]; rfl
  have hbw := bgsWord1_of_fields pos.isLt owner.isLt
  have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 owner.val := by
    rw [← hq, wireBgsPrf, wirePrf, query_word 1 (by decide) _ (by decide)]
    simp only [Nat.one_ne_zero, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbw.1]
  have hf := packHdr0_fields_extract TAG_PRF 1 11 pair.val 0 0 0
    (by decide) (by decide) (by decide) (lt_trans pair.isLt (by decide)) (by decide) (by decide) (by decide)
  unfold prfFrame; dsimp only at hf ⊢
  rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1]
  unfold prfFrameBgs; dsimp only
  simp only [hbw.2.1, hbw.2.2.1, hbw.2.2.2, pos.isLt, owner.isLt, pair.isLt,
    hq, ↓reduceDIte, ↓reduceIte, Fin.eta]

theorem prfFrame_wirePrfHt (skSeed : BitVec 128)
    (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val))
    (pair : Fin ((htL l.val + 1) / 2)) :
    prfFrame skSeed (wirePrfHt l.val tr.val lf.val pair.val skSeed) =
      some (.ht l tr lf ⟨2 * pair.val, by have := htL_pos l.val; omega⟩,
        if h1 : 2 * pair.val + 1 < htL l.val then
          some (.ht l tr lf ⟨2 * pair.val + 1, h1⟩)
        else none) := by
  generalize hq : wirePrfHt l.val tr.val lf.val pair.val skSeed = q
  have hw0 : unpackWord q.2 0 = packHdr0 TAG_PRF 0 l.val lf.val pair.val 0 0 := by
    rw [← hq, wirePrfHt, wirePrf, query_word 1 (by decide) _ (by decide)]; rfl
  have htr64 : tr.val < 2 ^ 64 := lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide) (le_trans (htTreeBits_le_28 l.val) (by decide)))
  have hw1 : (unpackWord q.2 1).toNat = tr.val := by
    rw [← hq, wirePrfHt, wirePrf, query_word 1 (by decide) _ (by decide)]
    simp only [Nat.one_ne_zero, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htr64]
  have hlf4096 : lf.val < 4096 := lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide) (htHeight_le_ten l.val)) (by decide))
  have hp32 : pair.val < 32 := by have := pair.isLt; have := htL_le_22 l.val; omega
  have hf := packHdr0_fields_extract TAG_PRF 0 l.val lf.val pair.val 0 0
    (by decide) (by decide) (lt_trans l.isLt (by decide)) hlf4096 hp32 (by decide) (by decide)
  unfold prfFrame; dsimp only at hf ⊢
  rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1]
  unfold prfFrameHt; dsimp only
  simp only [l.isLt, tr.isLt, lf.isLt, pair.isLt, hq, ↓reduceDIte, ↓reduceIte, Fin.eta]

theorem wirePrf_of_prfFrame {skSeed : BitVec 128} {q : Query} {s0 : Seed} {os1 : Option Seed}
    (hf : prfFrame skSeed q = some (s0, os1)) :
    q = seedPrfQuery skSeed s0 ∧ (∀ s1, os1 = some s1 → q = seedPrfQuery skSeed s1) := by
  unfold prfFrame at hf; dsimp only at hf
  generalize ((unpackWord q.2 0).toNat / 2 ^ 8) % 16 = k at hf
  match k with
  | 0 =>
    unfold prfFrameHt at hf
    obtain ⟨_, hf⟩ := of_dite_some hf; obtain ⟨_, hf⟩ := of_dite_some hf
    obtain ⟨_, hf⟩ := of_dite_some hf; obtain ⟨_, hf⟩ := of_dite_some hf
    obtain ⟨hq, hf⟩ := of_ite_some hf; cases hf
    set idx2 := ((unpackWord q.2 0).toNat / 2 ^ 28) % 32
    refine ⟨by simp only [seedPrfQuery]; rwa [show 2 * idx2 / 2 = idx2 by omega], fun s1 hs1 => ?_⟩
    obtain ⟨_, hs1⟩ := of_dite_some hs1; cases hs1
    simp only [seedPrfQuery]; rwa [show (2 * idx2 + 1) / 2 = idx2 by omega]
  | 1 =>
    unfold prfFrameBgs at hf; dsimp only at hf
    obtain ⟨_, hf⟩ := of_dite_some hf; obtain ⟨_, hf⟩ := of_dite_some hf
    obtain ⟨_, hf⟩ := of_dite_some hf; obtain ⟨_, hf⟩ := of_dite_some hf
    obtain ⟨_, hf⟩ := of_dite_some hf; obtain ⟨hq, hf⟩ := of_ite_some hf; cases hf
    set idx1 := ((unpackWord q.2 0).toNat / 2 ^ 16) % 4096
    refine ⟨by simp only [seedPrfQuery]; rwa [show 2 * idx1 / 2 = idx1 by omega], fun s1 hs1 => ?_⟩
    cases hs1
    simp only [seedPrfQuery]; rwa [show (2 * idx1 + 1) / 2 = idx1 by omega]
  | _ + 2 => cases hf

theorem queryTag_eq_prf_of_prfFrame {skSeed : BitVec 128} {q : Query} {res : Seed × Option Seed}
    (hf : prfFrame skSeed q = some res) : queryTag q = TAG_PRF := by
  rcases res with ⟨s0, _⟩
  rw [(wirePrf_of_prfFrame hf).1]
  cases s0 <;> simp only [seedPrfQuery, wireBgsPrf, wirePrfHt, queryTag_wirePrf]

def pack2Words (w0 w1 : BitVec 64) : BitVec 128 := w1 ++ w0
def pack4Words (w0 w1 w2 w3 : BitVec 64) : Message := BitVec.cast (by decide) ((w3 ++ w2) ++ (w1 ++ w0))

theorem pack2Words_extract (x : BitVec 128) :
    pack2Words (x.extractLsb' 0 64) (x.extractLsb' 64 64) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pack2Words, BitVec.getLsbD_append]
  by_cases hlt : i < 64
  · simp [hlt]
  · simp [hlt, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem pack4Words_extract (m : Message) :
    pack4Words (m.extractLsb' 0 64) (m.extractLsb' 64 64)
      (m.extractLsb' 128 64) (m.extractLsb' 192 64) = m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pack4Words, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp [h64, show i < 128 by omega]
  · by_cases h128 : i < 128
    · simp [h64, h128, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
    · by_cases h192 : i < 192
      · simp [h128, show i - 128 < 64 by omega, show 128 + (i - 128) = i by omega]
      · simp [h128, show ¬ (i - 128 < 64) by omega, show i - 128 - 64 < 64 by omega,
          show 192 + (i - 128 - 64) = i by omega]

def extractSkSeed (q : Query) : BitVec 128 := pack2Words (unpackWord q.2 2) (unpackWord q.2 3)
def extractSkPrf (q : Query) : BitVec 128 := pack2Words (unpackWord q.2 1) (unpackWord q.2 2)
def extractMsg36 (q : Query) : Message :=
  pack4Words (unpackWord q.2 3) (unpackWord q.2 4) (unpackWord q.2 5) (unpackWord q.2 6)

theorem extractSkSeed_wirePrf (isBgs : Bool) (l w1 i1 i2 : Nat) (skSeed : BitVec 128) :
    extractSkSeed (wirePrf isBgs l w1 i1 i2 skSeed) = skSeed := by
  unfold extractSkSeed wirePrf
  rw [query_word 1 (by decide) _ (by decide), query_word 1 (by decide) _ (by decide)]
  simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
    show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
  exact pack2Words_extract skSeed

theorem extractSkSeed_of_prfFrame {skSeed : BitVec 128} {q : Query} {res : Seed × Option Seed}
    (hf : prfFrame skSeed q = some res) :
    queryTag q = TAG_PRF ∧ extractSkSeed q = skSeed := by
  refine ⟨queryTag_eq_prf_of_prfFrame hf, ?_⟩
  rcases res with ⟨s0, _⟩
  rw [(wirePrf_of_prfFrame hf).1]
  cases s0 <;> simp only [seedPrfQuery, wireBgsPrf, wirePrfHt, extractSkSeed_wirePrf]

/-- All seeds referenced by a `TAG_PRF` query regardless of `skSeed`. -/
def prfSeedsOfQuery (q : Query) : List Seed :=
  match prfFrame (extractSkSeed q) q with
  | none => []
  | some (s0, none) => [s0]
  | some (s0, some s1) => [s0, s1]

theorem prfSeedsOfQuery_mem_of_prfFrame {skSeed : BitVec 128} {q : Query} {s0 : Seed} {os1 : Option Seed}
    (hf : prfFrame skSeed q = some (s0, os1)) :
    s0 ∈ prfSeedsOfQuery q ∧ (∀ s1, os1 = some s1 → s1 ∈ prfSeedsOfQuery q) := by
  have heq := (extractSkSeed_of_prfFrame hf).2
  unfold prfSeedsOfQuery; rw [heq, hf]
  cases os1 with
  | none => exact ⟨List.mem_singleton_self _, fun _ h => by cases h⟩
  | some s1 => exact ⟨List.mem_cons_self, fun s h => by injection h with h'; subst h'; simp⟩

theorem extractSkPrf_wirePrfMsg (skPrf : BitVec 128) (msg : Message) :
    extractSkPrf (wirePrfMsg skPrf msg) = skPrf := by
  unfold extractSkPrf wirePrfMsg
  rw [query_word 1 (by decide) _ (by decide), query_word 1 (by decide) _ (by decide)]
  simp only [show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
  exact pack2Words_extract skPrf

theorem extractMsg36_wirePrfMsg (skPrf : BitVec 128) (msg : Message) :
    extractMsg36 (wirePrfMsg skPrf msg) = msg := by
  unfold extractMsg36 wirePrfMsg
  rw [query_word 1 (by decide) _ (by decide), query_word 1 (by decide) _ (by decide),
      query_word 1 (by decide) _ (by decide), query_word 1 (by decide) _ (by decide)]
  simp only [show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
    show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide,
    show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide,
    show (6 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 1 by decide, show (6 : Nat) ≠ 2 by decide, show (6 : Nat) ≠ 3 by decide, show (6 : Nat) ≠ 4 by decide, show (6 : Nat) ≠ 5 by decide,
    ↓reduceIte]
  exact pack4Words_extract msg

def prfMsgFrame (skPrf : BitVec 128) (q : Query) : Option Message :=
  let msg := extractMsg36 q
  if q = wirePrfMsg skPrf msg then some msg else none

theorem prfMsgFrame_wirePrfMsg (skPrf : BitVec 128) (msg : Message) :
    prfMsgFrame skPrf (wirePrfMsg skPrf msg) = some msg := by
  unfold prfMsgFrame; rw [extractMsg36_wirePrfMsg, if_pos rfl]

theorem wirePrfMsg_of_prfMsgFrame {skPrf : BitVec 128} {q : Query} {msg : Message}
    (hf : prfMsgFrame skPrf q = some msg) : q = wirePrfMsg skPrf msg := by
  unfold prfMsgFrame at hf; dsimp only at hf
  obtain ⟨hq, hm⟩ := of_ite_some hf; cases hm; exact hq

theorem queryTag_of_prfMsgFrame {skPrf : BitVec 128} {q : Query} {msg : Message}
    (hf : prfMsgFrame skPrf q = some msg) :
    queryTag q = TAG_PRF_MSG ∧ extractSkPrf q = skPrf := by
  rw [wirePrfMsg_of_prfMsgFrame hf]
  exact ⟨queryTag_wirePrfMsg skPrf msg, extractSkPrf_wirePrfMsg skPrf msg⟩

def rOfWords (w1 w2 : BitVec 64) : RVal := BitVec.cast (by decide) (w2.extractLsb' 0 32 ++ w1)

theorem rOfWords_extract (r : RVal) :
    rOfWords (r.extractLsb' 0 64) ((r.extractLsb' 64 32).setWidth 64) = r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold R_BITS at hi
  simp only [rOfWords, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases hlt : i < 64
  · simp [hlt]
  · simp [hlt, show i - 64 < 32 by omega, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

def hMsgFrame (q : Query) : Option (RVal × Message) :=
  let r := rOfWords (unpackWord q.2 1) (unpackWord q.2 2)
  let msg := extractMsg36 q
  if q = wireHMsg r msg then some (r, msg) else none

theorem hMsgFrame_wireHMsg (r : RVal) (msg : Message) :
    hMsgFrame (wireHMsg r msg) = some (r, msg) := by
  unfold hMsgFrame
  have hw : ∀ j, j < 8 → unpackWord (wireHMsg r msg).2 j =
      (if j = 0 then BitVec.ofNat 64 TAG_H_MSG
      else if j = 1 then r.extractLsb' 0 64
      else if j = 2 then (r.extractLsb' 64 32).setWidth 64
      else if j = 3 then msg.extractLsb' 0 64
      else if j = 4 then msg.extractLsb' 64 64
      else if j = 5 then msg.extractLsb' 128 64
      else if j = 6 then msg.extractLsb' 192 64
      else 0) := fun j hj => by rw [wireHMsg, query_word 1 (by decide) _ (by omega)]
  have hr : rOfWords (unpackWord (wireHMsg r msg).2 1) (unpackWord (wireHMsg r msg).2 2) = r := by
    rw [hw 1 (by decide), hw 2 (by decide)]
    simp only [show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
    exact rOfWords_extract r
  have hm : extractMsg36 (wireHMsg r msg) = msg := by
    unfold extractMsg36
    rw [hw 3 (by decide), hw 4 (by decide), hw 5 (by decide), hw 6 (by decide)]
    exact pack4Words_extract msg
  dsimp only; rw [hr, hm, if_pos rfl]

theorem wireHMsg_of_hMsgFrame {q : Query} {r : RVal} {msg : Message}
    (hf : hMsgFrame q = some (r, msg)) : q = wireHMsg r msg := by
  unfold hMsgFrame at hf; dsimp only at hf
  obtain ⟨hq, hm⟩ := of_ite_some hf; cases hm; exact hq

theorem queryTag_of_hMsgFrame {q : Query} {res : RVal × Message}
    (hf : hMsgFrame q = some res) : queryTag q = TAG_H_MSG := by
  rcases res with ⟨r, m⟩; rw [wireHMsg_of_hMsgFrame hf]; exact queryTag_wireHMsg r m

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
      some (w, ctr % 2 ^ 24, lt, rt) := by
  generalize hq : wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt = q
  have hlt1 : w.l.val < 16 := lt_trans w.l.isLt (by decide)
  have hlf1 : w.leaf.val < 4096 := lt_of_lt_of_le w.leaf.isLt (le_trans (Nat.pow_le_pow_right (by decide) (htHeight_le_ten w.l.val)) (by decide))
  have hc1 : ctr % 2 ^ 24 < 2 ^ 24 := Nat.mod_lt _ (by decide)
  have hbl : nodeHiBit lt ≤ 1 := by unfold nodeHiBit; split <;> omega
  have hbr : nodeHiBit rt ≤ 1 := by unfold nodeHiBit; split <;> omega
  have hsum : TAG_H_WOTS + w.l.val * 2 ^ 8 + w.leaf.val * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit lt * 2 ^ 48 + nodeHiBit rt * 2 ^ 49 < 2 ^ 64 := by
    have : TAG_H_WOTS + w.l.val * 2 ^ 8 + w.leaf.val * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 +
        nodeHiBit lt * 2 ^ 48 + nodeHiBit rt * 2 ^ 49 ≤
        4 + 15 * 2 ^ 8 + 4095 * 2 ^ 12 + (2 ^ 24 - 1) * 2 ^ 24 + 1 * 2 ^ 48 + 1 * 2 ^ 49 := by
      gcongr <;> omega
    exact lt_of_le_of_lt this (by norm_num)
  have hw : ∀ j, j < 8 → unpackWord q.2 j =
      (if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + (w.l.val % 16) * 2 ^ 8 + (w.leaf.val % 4096) * 2 ^ 12 +
          (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit lt * 2 ^ 48 + nodeHiBit rt * 2 ^ 49)
      else if j = 1 then BitVec.ofNat 64 w.tree.val
      else if j = 2 then nodeLo0 lt
      else if j = 3 then nodeLo1 lt
      else if j = 4 then nodeLo0 rt
      else if j = 5 then nodeLo1 rt
      else 0) := fun j hj => by rw [← hq, wireHWots, query_word 1 (by decide) _ (by omega)]
  have hw0 : (unpackWord q.2 0).toNat = TAG_H_WOTS + w.l.val * 2 ^ 8 + w.leaf.val * 2 ^ 12 +
      (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit lt * 2 ^ 48 + nodeHiBit rt * 2 ^ 49 := by
    rw [hw 0 (by decide)]
    simp only [↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlf1]
    exact Nat.mod_eq_of_lt hsum
  have htr64 : w.tree.val < 2 ^ 64 := lt_of_lt_of_le w.tree.isLt (Nat.pow_le_pow_right (by decide) (le_trans (htTreeBits_le_28 w.l.val) (by decide)))
  have hw1 : (unpackWord q.2 1).toNat = w.tree.val := by
    rw [hw 1 (by decide)]
    simp only [Nat.one_ne_zero, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htr64]
  have hltRec : mkNodeWords (unpackWord q.2 2) (unpackWord q.2 3) (decide ((unpackWord q.2 0).toNat / 2 ^ 48 % 2 = 1)) = lt := by
    rw [hw 2 (by decide), hw 3 (by decide), hw0]
    have hbit : (TAG_H_WOTS + w.l.val * 2 ^ 8 + w.leaf.val * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 +
        nodeHiBit lt * 2 ^ 48 + nodeHiBit rt * 2 ^ 49) / 2 ^ 48 % 2 = nodeHiBit lt := by
      set c24 := ctr % 2 ^ 24; unfold TAG_H_WOTS; omega
    rw [hbit, nodeHiBit_eq_decide]
    simpa only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte] using
      mkNodeWords_extract lt
  have hrtRec : mkNodeWords (unpackWord q.2 4) (unpackWord q.2 5) (decide ((unpackWord q.2 0).toNat / 2 ^ 49 % 2 = 1)) = rt := by
    rw [hw 4 (by decide), hw 5 (by decide), hw0]
    have hbit : (TAG_H_WOTS + w.l.val * 2 ^ 8 + w.leaf.val * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 +
        nodeHiBit lt * 2 ^ 48 + nodeHiBit rt * 2 ^ 49) / 2 ^ 49 % 2 = nodeHiBit rt := by
      set c24 := ctr % 2 ^ 24; unfold TAG_H_WOTS; omega
    rw [hbit, nodeHiBit_eq_decide]
    simpa only [show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide,
      show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide,
      ↓reduceIte] using mkNodeWords_extract rt
  have hqmod : wireHWots w.l.val w.tree.val w.leaf.val (ctr % 2 ^ 24) lt rt = q := by
    rw [← hq]; unfold wireHWots; simp only [Nat.mod_mod]
  unfold wotsFrame; dsimp only
  rw [hltRec, hrtRec, hw1, hw0]
  have hf1 : (TAG_H_WOTS + w.l.val * 2 ^ 8 + w.leaf.val * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit lt * 2 ^ 48 + nodeHiBit rt * 2 ^ 49) / 2 ^ 8 % 16 = w.l.val := by
    set c24 := ctr % 2 ^ 24; unfold TAG_H_WOTS; omega
  have hf2 : (TAG_H_WOTS + w.l.val * 2 ^ 8 + w.leaf.val * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit lt * 2 ^ 48 + nodeHiBit rt * 2 ^ 49) / 2 ^ 12 % 4096 = w.leaf.val := by
    set c24 := ctr % 2 ^ 24; unfold TAG_H_WOTS; omega
  have hf3 : (TAG_H_WOTS + w.l.val * 2 ^ 8 + w.leaf.val * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit lt * 2 ^ 48 + nodeHiBit rt * 2 ^ 49) / 2 ^ 24 % 2 ^ 24 = ctr % 2 ^ 24 := by
    set c24 := ctr % 2 ^ 24; unfold TAG_H_WOTS; omega
  rw [hf1, hf2, hf3, dif_pos w.l.isLt, dif_pos w.tree.isLt, dif_pos w.leaf.isLt, hqmod, if_pos rfl]

theorem wireHWots_of_wotsFrame {q : Query} {w : WotsLeaf} {c : Nat} {lt rt : Node}
    (hf : wotsFrame q = some (w, c, lt, rt)) :
    q = wireHWots w.l.val w.tree.val w.leaf.val c lt rt ∧ c < 2 ^ 24 := by
  unfold wotsFrame at hf; dsimp only at hf
  obtain ⟨_, hf⟩ := of_dite_some hf; obtain ⟨_, hf⟩ := of_dite_some hf
  obtain ⟨_, hf⟩ := of_dite_some hf; obtain ⟨hq, hf⟩ := of_ite_some hf
  have h1 := Option.some.inj hf
  have hw := (Prod.mk.inj h1).1
  have h2 := (Prod.mk.inj h1).2
  have hc := (Prod.mk.inj h2).1
  have h3 := (Prod.mk.inj h2).2
  have hlt := (Prod.mk.inj h3).1
  have hrt := (Prod.mk.inj h3).2
  have hl' : ((unpackWord q.2 0).toNat / 2 ^ 8) % 16 = w.l.val :=
    congrArg (fun x : WotsLeaf => x.l.val) hw
  have htr' : (unpackWord q.2 1).toNat = w.tree.val :=
    congrArg (fun x : WotsLeaf => x.tree.val) hw
  have hlf' : ((unpackWord q.2 0).toNat / 2 ^ 12) % 4096 = w.leaf.val :=
    congrArg (fun x : WotsLeaf => x.leaf.val) hw
  rw [hl', htr', hlf', hc, hlt, hrt] at hq
  exact ⟨hq, by rw [← hc]; exact Nat.mod_lt _ (by decide)⟩

theorem queryTag_of_wotsFrame {q : Query} {res : WotsLeaf × Nat × Node × Node}
    (hf : wotsFrame q = some res) : queryTag q = TAG_H_WOTS := by
  rcases res with ⟨w, c, lt, rt⟩
  rw [(wireHWots_of_wotsFrame hf).1]
  exact queryTag_wireHWots _ _ _ _ _ _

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

theorem frame_eq_none_of_queryTag_ne {q : Query} (h : queryTag q ≠ TAG_CIRCUIT) : frame q = none := by
  cases hf : frame q with
  | none => rfl
  | some r => exact absurd (queryTag_eq_zero_of_frame hf) h

theorem ordinaryCircuitOverlay_of_prf_pair (h_base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    {q : Query} {s0 s1 : Seed} (hf : frame q = none) (hp : prfFrame skSeed q = some (s0, some s1)) :
    ordinaryCircuitOverlay h_base skSeed v q = combinePrfAns (v.sv s0) (v.sv s1) := by
  unfold ordinaryCircuitOverlay; rw [hf, hp]

theorem ordinaryCircuitOverlay_of_prf_single (h_base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    {q : Query} {s0 : Seed} (hf : frame q = none) (hp : prfFrame skSeed q = some (s0, none)) :
    ordinaryCircuitOverlay h_base skSeed v q = combinePrfAns (v.sv s0) ((h_base q).extractLsb' 128 128) := by
  unfold ordinaryCircuitOverlay; rw [hf, hp]

theorem ordinaryCircuitOverlay_agrees (h_base : Hash) (skSeed : BitVec 128) (v : CircuitVals) :
    AgreesOnCircuit (ordinaryCircuitOverlay h_base skSeed v) skSeed v := by
  have hfrPrfBgs : ∀ pos owner pair, frame (wireBgsPrf pos 11 owner pair skSeed) = none :=
    fun pos owner pair => frame_eq_none_of_queryTag_ne (by rw [wireBgsPrf, queryTag_wirePrf]; decide)
  have hfrPrfHt : ∀ l tr lf pair, frame (wirePrfHt l tr lf pair skSeed) = none :=
    fun l tr lf pair => frame_eq_none_of_queryTag_ne (by rw [wirePrfHt, queryTag_wirePrf]; decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s _
    unfold ordinaryCircuitOverlay canonicalQuery
    rw [frame_siteQuery s _ (List.length_map _)]
    dsimp only
    rw [if_pos rfl]
  · intro pos owner pair
    rw [ordinaryCircuitOverlay_of_prf_pair h_base skSeed v (hfrPrfBgs _ _ _) (prfFrame_wireBgsPrf skSeed pos owner pair)]
    exact extractLo_combinePrfAns _ _
  · intro pos owner pair
    rw [ordinaryCircuitOverlay_of_prf_pair h_base skSeed v (hfrPrfBgs _ _ _) (prfFrame_wireBgsPrf skSeed pos owner pair)]
    exact extractHi_combinePrfAns _ _
  · intro l tr lf pair
    by_cases h1 : 2 * pair.val + 1 < htL l.val
    · have hp := prfFrame_wirePrfHt skSeed l tr lf pair
      rw [dif_pos h1] at hp
      rw [ordinaryCircuitOverlay_of_prf_pair h_base skSeed v (hfrPrfHt _ _ _ _) hp]
      exact extractLo_combinePrfAns _ _
    · have hp := prfFrame_wirePrfHt skSeed l tr lf pair
      rw [dif_neg h1] at hp
      rw [ordinaryCircuitOverlay_of_prf_single h_base skSeed v (hfrPrfHt _ _ _ _) hp]
      exact extractLo_combinePrfAns _ _
  · intro l tr lf pair h1
    have hp := prfFrame_wirePrfHt skSeed l tr lf pair
    rw [dif_pos h1] at hp
    rw [ordinaryCircuitOverlay_of_prf_pair h_base skSeed v (hfrPrfHt _ _ _ _) hp]
    exact extractHi_combinePrfAns _ _

/-! A searched column is identified by its physical frame, not by its counter.
Reserve the synthetic full root (and the PK) for one ordered pair only. -/

private theorem joinZ_eq_siteQuery (k : TreeKey) (j : Col k) (s z : Node) :
    joinZ k j s z = siteQuery (colSite k j) [s,z] := rfl

theorem frame_joinZ (k : TreeKey) (j : Col k) (s z : Node) :
    frame (joinZ k j s z) = some (colSite k j,[s,z]) :=
  (congrArg frame (joinZ_eq_siteQuery k j s z)).trans
    (frame_siteQuery (colSite k j) [s,z] (congrArg List.length (parents_colSite k j)).symm)

theorem joinZ_eq_iff {k k' : TreeKey} {j : Col k} {j' : Col k'} {s z s' z' : Node} :
    joinZ k j s z = joinZ k' j' s' z' ↔ colSite k j = colSite k' j' ∧ s = s' ∧ z = z' := by
  constructor
  · intro he
    have hh := (frame_joinZ k j s z).symm.trans ((congrArg frame he).trans (frame_joinZ k' j' s' z'))
    have pair := Option.some.inj hh
    have xs := List.cons.inj (congrArg Prod.snd pair)
    exact ⟨congrArg Prod.fst pair, xs.1, (List.cons.inj xs.2).1⟩
  · rintro ⟨hs,hl,hr⟩
    subst s'; subst z'
    exact (joinZ_eq_siteQuery k j s z).trans
      ((congrArg (fun site => siteQuery site [s,z]) hs).trans (joinZ_eq_siteQuery k' j' s z).symm)

theorem joinZ_header {k k' : TreeKey} {j : Col k} {j' : Col k'} {s z s' z' : Node}
    (eq : joinZ k j s z = joinZ k' j' s' z') : k = k' ∧ j.val = j'.val := by
  have hs := (joinZ_eq_iff.mp eq).1
  have hk := Option.some.inj (show some k = some k' from congrArg siteTree? hs)
  subst k'
  exact ⟨rfl,congrArg Fin.val (colSite_injective k hs)⟩

theorem frame_canonicalQuery (v : CircuitVals) (s : Site) :
    frame (canonicalQuery v s) = some (s,(parents s).map (labelNode v)) :=
  frame_siteQuery _ _ (List.length_map _)

theorem canonicalQuery_colSite (v : CircuitVals) (k : TreeKey) (j : Col k) :
    canonicalQuery v (colSite k j) =
      joinZ k j ((inputsOfVals v k).sibling j) ((inputsOfVals v k).basePath j.castSucc) := by
  have labels : (parents (colSite k j)).map (labelNode v) =
      [(inputsOfVals v k).sibling j, (inputsOfVals v k).basePath j.castSucc] :=
    congrArg (List.map (labelNode v)) (parents_colSite k j)
  exact (congrArg (siteQuery (colSite k j)) labels).trans
    (joinZ_eq_siteQuery k j ((inputsOfVals v k).sibling j) ((inputsOfVals v k).basePath j.castSucc)).symm

theorem frame_openingQuery (v : CircuitVals) (f : ForestZ) (s : Site) :
    frame (openingQuery v f s) = some (s,(parents s).map (openingLabel v f)) :=
  frame_siteQuery _ _ (List.length_map _)

open PadRows

attribute [local irreducible] PadRows.counters PadRows.runHistory

def joinCell (k : TreeKey) (x : Col k × (Node × Node)) : Query :=
  joinZ k x.1 x.2.1 x.2.2

theorem joinCell_injective (k : TreeKey) : Function.Injective (joinCell k) := by
  rintro ⟨j,s,z⟩ ⟨j',s',z'⟩ he
  change joinZ k j s z = joinZ k j' s' z' at he
  obtain ⟨hs,hl,hr⟩ := joinZ_eq_iff.mp he
  subst s'; subst z'
  exact congrArg (fun c => (c,s,z)) (colSite_injective k hs)

noncomputable def columnsHash (k : TreeKey) (g : PadTable.Cols Node (Depth k)) : Hash := by
  classical
  exact fun q => if he : ∃ x, joinCell k x = q then
    PadTable.coord (level he.choose.1) g he.choose.2 else 0

theorem columnsHash_cell (k : TreeKey) (g : PadTable.Cols Node (Depth k))
    (x : Col k × (Node × Node)) :
    columnsHash k g (joinCell k x) = PadTable.coord (level x.1) g x.2 := by
  classical
  let he : ∃ y, joinCell k y = joinCell k x := ⟨x,rfl⟩
  unfold columnsHash
  rw [dif_pos he,joinCell_injective k he.choose_spec]

theorem columns_columnsHash (k : TreeKey) (g : PadTable.Cols Node (Depth k)) :
    columns k (columnsHash k g) = g := by
  have cells : (fun (e : PadTable.Level (Depth k)) (uv : Node × Node) =>
      columnsHash k g (joinZ k (offset e) uv.1 uv.2)) = (fun e => PadTable.coord e g) := by
    funext e uv
    exact (columnsHash_cell k g (offset e,uv)).trans
      (congrArg (fun j : PadTable.Level (Depth k) => PadTable.coord j g uv) (level_offset e))
  exact (congrArg (PadTable.tabulate (Depth k)) cells).trans (PadTable.tabulate_coord (Depth k) g)

theorem complete_witness {k : TreeKey} {i : PadInputs k.1.val} {init : Tape k} {r : PadRecord k}
    (hv : ValidRecord i init r) : ∃ h, CompletesRecord r h := by
  obtain ⟨g,_,he⟩ := hv.source
  refine ⟨columnsHash k g,?_⟩
  rw [he,completes_pack_iff,columns_columnsHash]
  exact runHistory_completes k i g

end ShrincsGolfCandidate.M167_2832.SecFrame

namespace ShrincsGolfCandidate.M167_2832.SecCircuit
open ShrincsGolf OracleComp OracleSpec Scheme SecFrame PadRows

attribute [local irreducible] PadRows.counters PadRows.runHistory Scheme.padNonzeroM

theorem recordReplay_consistent {k : TreeKey} {i : PadInputs k.1.val} {init : Tape k} {r : PadRecord k}
    (hv : ValidRecord i init r) {a : TriedRow} (ha : a ∈ r.rows) :
    recordReplay r (a.key k) = some a.raw := by
  obtain ⟨_,hc⟩ := complete_witness hv
  exact replayRows_of_complete hc ha

theorem ValidRecord.visited {k : TreeKey} {i : PadInputs k.1.val} {init : Tape k} {r : PadRecord k}
    (hv : ValidRecord i init r) {h : Hash} (hc : CompletesRecord r h) {q : Query}
    (hq : recordReplay r q ≠ none) : q ∈ queryTrace h (scanM (k := k) i PAD_TRIALS 0) := by
  cases eq : recordReplay r q with
  | none => exact (hq eq).elim
  | some a =>
    obtain ⟨u,hu,he,_⟩ := replayRows_source eq
    exact (hv.trace_iff h hc q).mpr ⟨u,hu,he⟩

theorem ValidRecord.executed {k : TreeKey} {i : PadInputs k.1.val} {init : Tape k} {r : PadRecord k}
    (hv : ValidRecord i init r) {h : Hash} (hc : CompletesRecord r h) {q : Query}
    (hq : q ∈ queryTrace h (scanM (k := k) i PAD_TRIALS 0)) : recordReplay r q = some (h q) := by
  obtain ⟨a,ha,rfl⟩ := (hv.trace_iff h hc q).mp hq
  rw [recordReplay_consistent hv ha,hc a ha]

theorem ValidRecord.initial {k : TreeKey} {i : PadInputs k.1.val} {init : Tape k} {r : PadRecord k}
    (hv : ValidRecord i init r) {a : TriedRow} (hm : a ∈ initialRowStream k i init) : a ∈ r.rows := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
  obtain ⟨g,hz,hr⟩ := hv.source
  rw [hr]
  exact row_mem_pack i (runHistory k i g) _ (mem_runHistory_zero k i g hz) j

theorem initial_row_canonical (v : CircuitVals) (k : TreeKey) (j : Col k) :
    let a := row k (0,zeroPath (k := k) (inputsOfVals v k) (initialTape v k)) j
    a.key k = canonicalQuery v (colSite k j) ∧ a.raw = v.av (colSite k j) := by
  let i := inputsOfVals v k
  let p := zeroPath (k := k) i (initialTape v k)
  let tape := PadTable.tabulate (Depth k) (fun e => initialTape v k (offset e))
  have raw : PadTable.coord (level j) tape = initialTape v k j :=
    (PadTable.coord_tabulate (level j) (fun e => initialTape v k (offset e))).trans
      (congrArg (initialTape v k) (offset_level j))
  have pathEq : nodeAt p = i.basePath := zeroPath_inputs v k
  have he := tape_cell (level j) (sibs (k := k) i) tape (start i 0)
  change PadTable.coord (level j) p =
    ((PadTable.coord (level j) (sibs (k := k) i), nodeAt p (offset (level j)).castSucc),
      PadTable.coord (level j) tape) at he
  rw [sibs_level,raw,offset_level,pathEq] at he
  constructor
  · have key := row_key_of_inputs k (0,p) j (i.sibling j) (i.basePath j.castSucc) (congrArg Prod.fst he)
    exact key.trans (canonicalQuery_colSite v k j).symm
  · exact congrArg Prod.snd he

theorem ValidRecord.baseline {k : TreeKey} {v : CircuitVals} {r : PadRecord k}
    (hv : ValidRecord (inputsOfVals v k) (initialTape v k) r) (j : Col k) :
    recordReplay r (canonicalQuery v (colSite k j)) = some (v.av (colSite k j)) := by
  obtain ⟨key,raw⟩ := initial_row_canonical v k j
  rw [← key,← raw]
  exact recordReplay_consistent hv (hv.initial (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩))

theorem authRawZ_winner {v : CircuitVals} {f : ForestZ} {k : TreeKey} (hs : searched k)
    (valid : ValidRecord (inputsOfVals v k) (initialTape v k) (f k))
    {w : PadSpine k.1.val} (win : (f k).outcome = .found w) (j : Col k) :
    merkleNodeOf (authRawZ v f (colSite k j)) = w.path j.succ := by
  classical
  obtain ⟨a,ha,key,red⟩ := valid.winner_row win j
  have cached := recordReplay_consistent valid ha
  rw [key] at cached
  have atCol : SearchSite (colSite k j) k := ⟨hs,j,rfl⟩
  have idx : padBase k.1.val + j.val - padBase k.1.val = j.val := by omega
  have bound : padBase k.1.val + j.val - padBase k.1.val < padJoins k.1.val := by rw [idx]; exact j.isLt
  have same : (⟨_,bound⟩ : Col k) = j := Fin.ext idx
  let readCol (c : Col k) := (recordReplay (f k)
    (joinZ k c ((f k).inputs.sibling c) (w.path c.castSucc))).getD (v.av (colSite k j))
  have recorded : readCol j = a.raw := by
    unfold readCol
    rw [valid.inputs_eq, cached, Option.getD_some]
  have raw : authRawZ v f (colSite k j) = a.raw := by
    change (if SearchSite (colSite k j) k then _ else v.av (colSite k j)) = a.raw
    rw [if_pos atCol, win]
    change (if h : padBase k.1.val + j.val - padBase k.1.val < padJoins k.1.val then
      readCol ⟨_, h⟩ else v.av (colSite k j)) = a.raw
    rw [dif_pos bound]
    exact (congrArg readCol same).trans recorded
  exact (congrArg merkleNodeOf raw).trans red

theorem ValidRecord.framed {k : TreeKey} {i : PadInputs k.1.val} {init : Tape k} {r : PadRecord k}
    (hv : ValidRecord i init r) {a : TriedRow} (ha : a ∈ r.rows) :
    ∃ j : Col k, frame (a.key k) = some (colSite k j,[a.left,a.right]) := by
  obtain ⟨_,_,hr⟩ := hv.source
  rw [hr] at ha
  obtain ⟨u,_,j,rfl⟩ := mem_pack ha
  exact ⟨j,frame_joinZ ..⟩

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

theorem searchKey_col {k : TreeKey} (hs : searched k) (j : Col k) : searchKey? (colSite k j) = some k := by
  unfold searchKey?; rw [colSite_tree]
  exact if_pos ⟨hs,j,rfl⟩

private theorem pred_of_key_lookup (p : TreeKey → Prop) [DecidablePred p]
    (o : Option TreeKey) {k : TreeKey}
    (hit : (o.bind fun u => if p u then some u else none) = some k) : p k := by
  obtain ⟨u, _, atKey⟩ := Option.bind_eq_some_iff.mp hit
  by_cases hu : p u
  · have same : some u = some k := (if_pos hu).symm.trans atKey
    exact Option.some.inj same ▸ hu
  · have absent : none = some k := (if_neg hu).symm.trans atKey
    cases absent

theorem searchKey_iff {s : Site} {k : TreeKey} : searchKey? s = some k ↔ SearchSite s k := by
  constructor
  · intro he
    exact pred_of_key_lookup (SearchSite s) (siteTree? s) he
  · rintro ⟨hk,j,rfl⟩; exact searchKey_col hk j

theorem rootKey_iff {s : Site} {k : TreeKey} : rootKey? s = some k ↔ ReservedRoot s k := by
  constructor
  · intro he
    exact pred_of_key_lookup (ReservedRoot s) (siteTree? s) he
  · rintro ⟨hk,rfl⟩
    unfold rootKey?; rw [rootSite_tree]
    exact if_pos ⟨hk,rfl⟩

theorem searchKey_root (k : TreeKey) : searchKey? (rootSite k) = none := by
  cases he : searchKey? (rootSite k) with
  | none => rfl
  | some u =>
    obtain ⟨_,j,hs⟩ := searchKey_iff.mp he
    have hu : k = u := Option.some.inj (show some k = some u from congrArg siteTree? hs)
    subst u; exact (colSite_ne_rootSite k j hs.symm).elim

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
    (hs : SearchSite s k) : circuitOverlay base seed v f q = (recordReplay (f k) q).getD (base q) := by
  unfold circuitOverlay
  rw [hf]
  dsimp only
  rw [searchKey_iff.mpr hs]

theorem circuitOverlay_of_root_frame (base : Hash) (seed : BitVec 128) (v : CircuitVals) (f : ForestZ)
    {k : TreeKey} {q : Query} {xs : List Node} (hf : frame q = some (rootSite k,xs)) (hs : searched k) :
    circuitOverlay base seed v f q =
      if RootActive k (f k) ∧ q = openingQuery v f (rootSite k) then v.av (rootSite k) else base q := by
  classical
  unfold circuitOverlay
  rw [hf]
  dsimp only
  rw [searchKey_root]
  dsimp only
  rw [rootKey_iff.mpr (show ReservedRoot (rootSite k) k from ⟨hs,rfl⟩)]

private theorem circuitOverlay_of_ordinary_frame (base : Hash) (seed : BitVec 128) (v : CircuitVals)
    (f : ForestZ) {q : Query} {s : Site} {xs : List Node} (hf : frame q = some (s,xs))
    (hs : searchKey? s = none) (hr : rootKey? s = none) :
    circuitOverlay base seed v f q = ordinaryCircuitOverlay base seed v q := by
  unfold circuitOverlay
  rw [hf]
  dsimp only
  rw [hs]
  dsimp only
  rw [hr]

theorem circuitOverlay_off (base : Hash) (seed : BitVec 128) (v : CircuitVals) (f : ForestZ)
    {q : Query} (hf : frame q = none) : circuitOverlay base seed v f q = ordinaryCircuitOverlay base seed v q := by
  unfold circuitOverlay; rw [hf]

theorem circuitOverlay_of_prf_pair (base : Hash) (seed : BitVec 128) (v : CircuitVals) (f : ForestZ)
    {q : Query} {s0 s1 : Seed} (hf : frame q = none) (hp : prfFrame seed q = some (s0,some s1)) :
    circuitOverlay base seed v f q = combinePrfAns (v.sv s0) (v.sv s1) :=
  (circuitOverlay_off base seed v f hf).trans (ordinaryCircuitOverlay_of_prf_pair base seed v hf hp)

theorem circuitOverlay_of_prf_single (base : Hash) (seed : BitVec 128) (v : CircuitVals) (f : ForestZ)
    {q : Query} {s0 : Seed} (hf : frame q = none) (hp : prfFrame seed q = some (s0,none)) :
    circuitOverlay base seed v f q = combinePrfAns (v.sv s0) ((base q).extractLsb' 128 128) :=
  (circuitOverlay_off base seed v f hf).trans (ordinaryCircuitOverlay_of_prf_single base seed v hf hp)

theorem circuitOverlay_agrees (base : Hash) (seed : BitVec 128) {v : CircuitVals} {f : ForestZ}
    (hv : ValidForest v f) : AgreesOnSearchZ (circuitOverlay base seed v f) seed v f := by
  have old := ordinaryCircuitOverlay_agrees base seed v
  have off (q : Query) (h : queryTag q ≠ TAG_CIRCUIT) :=
    circuitOverlay_off base seed v f (frame_eq_none_of_queryTag_ne h)
  have complete (k : TreeKey) (hs : searched k) : CompletesRecord (f k) (circuitOverlay base seed v f) := by
    intro a ha
    have ok := (hv k).1 hs
    obtain ⟨j,hj⟩ := ok.framed ha
    rw [circuitOverlay_of_search_frame base seed v f hj ⟨hs,j,rfl⟩,recordReplay_consistent ok ha,
      Option.getD_some]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,complete,fun k hs => ((hv k).1 hs).search _ (complete k hs),?_⟩
  · intro s hn
    have hf := frame_canonicalQuery v s
    cases he : searchKey? s with
    | some k =>
      obtain ⟨hs,j,rfl⟩ := searchKey_iff.mp he
      rw [circuitOverlay_of_search_frame base seed v f hf ⟨hs,j,rfl⟩,
        ((hv k).1 hs).baseline j,Option.getD_some]
    | none =>
      have root : rootKey? s = none := by
        cases hr : rootKey? s with
        | none => rfl
        | some k => exact (hn k (rootKey_iff.mp hr)).elim
      exact (circuitOverlay_of_ordinary_frame base seed v f hf he root).trans (old.site s hn)
  · intro pos ow pair
    rw [off _ (by rw [wireBgsPrf,queryTag_wirePrf]; decide)]; exact old.prfBgsLo pos ow pair
  · intro pos ow pair
    rw [off _ (by rw [wireBgsPrf,queryTag_wirePrf]; decide)]; exact old.prfBgsHi pos ow pair
  · intro l tr lf pair
    rw [off _ (by rw [wirePrfHt,queryTag_wirePrf]; decide)]; exact old.prfHtLo l tr lf pair
  · intro l tr lf pair hi
    rw [off _ (by rw [wirePrfHt,queryTag_wirePrf]; decide)]; exact old.prfHtHi l tr lf pair hi
  · intro k hs ha
    rw [circuitOverlay_of_root_frame base seed v f (frame_openingQuery ..) hs,if_pos ⟨ha,rfl⟩]

end ShrincsGolfCandidate.M167_2832.SecFrame
