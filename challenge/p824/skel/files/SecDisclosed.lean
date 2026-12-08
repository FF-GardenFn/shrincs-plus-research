import ShrincsGolfCandidate.M167_2832.SecHonest
import ShrincsGolfCandidate.M167_2832.OccComplete

/-!
# `M167_2832` Disclosure Predicate, Upward Closure, `HalfCasc2`, and Pair-Site All-or-None (`SecDisclosed.lean`)

Provides:
1. `histAt`, `ownerOf`, `SubtreeKnown`, `Disclosed`, `SignedConsistent`, `disclosed_mono`.
2. `disclosed_of_parents`: unconditional upward closure of `Disclosed` across the entire circuit DAG
   (including guardless Sparse De Bruijn bottom-up cascades via `KnownList` and Mode-3 `lgt` at round 11).
3. `not_disclosed_honestMsgChild`: unsigned WOTS leaf inputs are never disclosed.
4. `HalfCasc2` and `BadHalfCasc` with exact deterministic bounds:
   - `not_halfCasc2_of_length_le_71`: `H.length ≤ 71 → ¬ HalfCasc2 H`.
   - `halfCasc2_imp_direct_row`: `HalfCasc2 H → ∃ r ≥ 2, ∃ a, ∀ y, ∃ b ∈ H, bgsOwner b r = ⟨a, y⟩`.
5. `merklePairSite_all_or_none` and `merklePairSite_undisclosed_ne_one`: for every Merkle/PK-output
   multi-parent site (`bgsNode` at `(0, 0)`, `bgsMerkle`, `htLeaf`, `htH`), under `¬ BadHalfCasc sd`,
   its parents are either all disclosed or all undisclosed.
-/

namespace ShrincsGolfCandidate.M167_2832.SecDisclosed

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccComplete
open ShrincsGolfCandidate.M167_2832.SecCircuit
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecHonest

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. Same-Position History & Owner Address Bridge -/

/-- Same-position list of `BgsChoice` values extracted from `sd : List GoodDigest`. -/
def histAt (sd : List GoodDigest) (pos : Nat) : List BgsChoice :=
  (sd.filter fun gd => decide (gd.posNat = pos)).map GoodDigest.bgs

theorem mem_histAt_iff {sd : List GoodDigest} {pos : Nat} {b : BgsChoice} :
    b ∈ histAt sd pos ↔ ∃ gd ∈ sd, gd.posNat = pos ∧ gd.bgs = b := sorry

theorem histAt_mono {sd₁ sd₂ : List GoodDigest} (hsub : ∀ gd ∈ sd₁, gd ∈ sd₂) (pos : Nat) :
    ∀ b ∈ histAt sd₁ pos, b ∈ histAt sd₂ pos := sorry

/-- `OccOwner.Owner` corresponding to circuit index `(layer, ow)`. -/
def ownerOf (layer : Fin BGS_ROUNDS) (ow : Fin (bgsNumOwners layer.val)) : Owner :=
  if h0 : layer.val = 0 then
    Owner.initial ⟨ow.val, lt_of_lt_of_eq ow.isLt (by simp [bgsNumOwners, h0])⟩
  else
    ⟨⟨ow.val / 16, by have := ow.isLt; simp only [bgsNumOwners, h0, ↓reduceIte] at this; omega⟩,
     ⟨ow.val % 16, Nat.mod_lt _ (by decide)⟩⟩

theorem ownerOf_addr (layer : Fin BGS_ROUNDS) (ow : Fin (bgsNumOwners layer.val)) :
    (ownerOf layer ow).addr = ow.val := sorry

theorem ownerOf_zero (ow : Fin (bgsNumOwners 0)) :
    ownerOf ⟨0, by decide⟩ ow = Owner.initial ⟨ow.val, ow.isLt⟩ := sorry

theorem ownerOf_shift (layer : Fin 11) (ow : Fin (bgsNumOwners layer.val)) (lf : Fin 16) :
    (ownerOf ⟨layer.val, by have := layer.isLt; unfold BGS_ROUNDS; omega⟩ ow).shift lf =
      ownerOf ⟨layer.val + 1, by have := layer.isLt; unfold BGS_ROUNDS; omega⟩
        ⟨(ow.val % 16) * 16 + lf.val, by
          have h1 : ow.val % 16 < 16 := Nat.mod_lt _ (by decide)
          have h2 := lf.isLt
          simp only [bgsNumOwners, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; omega⟩ := sorry

theorem bgsOwner_eq_ownerOf (gd : GoodDigest) (layer : Fin BGS_ROUNDS) :
    bgsOwner gd.bgs layer = ownerOf layer ⟨gd.owner layer.val, gd_owner_lt_bgsNumOwners gd layer.val⟩ := sorry

theorem knownList_11 (H : List BgsChoice) (ow : Owner) :
    KnownList H ⟨11, by decide⟩ ow ↔ ∃ b ∈ H, bgsOwner b ⟨11, by decide⟩ = ow := sorry

theorem knownList_step (H : List BgsChoice) (r : Fin 11) (ow : Owner) :
    KnownList H ⟨r.val, by have := r.isLt; unfold BGS_ROUNDS; omega⟩ ow ↔
      (∃ b ∈ H, bgsOwner b ⟨r.val, by have := r.isLt; unfold BGS_ROUNDS; omega⟩ = ow) ∨
      (∀ y : Nibble, KnownList H ⟨r.val + 1, by have := r.isLt; unfold BGS_ROUNDS; omega⟩ (ow.shift y)) := sorry

theorem not_knownRevList_nil : ∀ k ow, ¬ KnownRevList [] k ow
  | 0, _, ⟨_, h, _⟩ => List.not_mem_nil h
  | k + 1, ow, hk => by
    unfold KnownRevList at hk
    split_ifs at hk with hle
    · rcases hk with ⟨_, h, _⟩ | hall
      · exact List.not_mem_nil h
      · exact not_knownRevList_nil k (ow.shift ⟨0, by decide⟩) (hall ⟨0, by decide⟩)

theorem not_knownList_nil (r : Rounds) (ow : Owner) : ¬ KnownList [] r ow := sorry

/-! ### 2. `SubtreeKnown`, `Disclosed`, and `SignedConsistent` -/

/-- All leaves `x : Fin 16` in the `(k, idx)` subtree of `(layer, ow)` have known child owners at `layer + 1`. -/
def SubtreeKnown (H : List BgsChoice) (layer : Fin 11) (ow : Fin (bgsNumOwners layer.val))
    (k idx : Nat) : Prop :=
  ∀ x : Fin 16, x.val / 2 ^ k = idx →
    KnownList H ⟨layer.val + 1, by have := layer.isLt; unfold BGS_ROUNDS; omega⟩
      ((ownerOf ⟨layer.val, by have := layer.isLt; unfold BGS_ROUNDS; omega⟩ ow).shift x)

theorem subtreeKnown_mono {H₁ H₂ : List BgsChoice} (hsub : ∀ b ∈ H₁, b ∈ H₂)
    (layer : Fin 11) (ow : Fin (bgsNumOwners layer.val)) (k idx : Nat) :
    SubtreeKnown H₁ layer ow k idx → SubtreeKnown H₂ layer ow k idx := sorry

/-- Upfront disclosure, in the htH frame's child-height coordinates. Heights
5 and 6 disclose a *pair* of adjacent labels: D and its left sibling, then the
intermediate parent and its left sibling. Neither child's preimage is opened. -/
def topPublic (h idx : Nat) : Prop :=
  7 ≤ h ∨ (h = 6 ∧ idx / 2 = 1) ∨ (h = 5 ∧ idx / 2 = 3)

instance (h idx : Nat) : Decidable (topPublic h idx) :=
  inferInstanceAs (Decidable (7 ≤ h ∨ (h = 6 ∧ idx / 2 = 1) ∨ (h = 5 ∧ idx / 2 = 3)))

private theorem topPublic_pair (h j : Nat) :
    topPublic h (2 * j) ↔ topPublic h (2 * j + 1) := sorry

private theorem topPublic_parent {h j : Nat} (hp : topPublic h (2 * j)) :
    topPublic (h + 1) j := sorry

/-- The test is on the *producing frame's child height*. Each clause releases
a sibling pair, including the ordinary pad and the input to the first join. -/
def lowPublic (h i : Nat) : Prop :=
  8 ≤ h ∨ (h = 7 ∧ i / 2 = 1) ∨ (h = 6 ∧ i / 2 = 3) ∨
    (h = 5 ∧ i / 2 = 7) ∨ (h = 4 ∧ i / 2 = 15)

theorem lowPublic_pair (h i : Nat) : lowPublic h (2*i) ↔ lowPublic h (2*i+1) := sorry

theorem lowPublic_parent {h i : Nat} (hp : lowPublic h (2*i)) : lowPublic (h+1) i := sorry

def searchedLower (b : TreeKey) : Prop :=
  b.1.val < 2 ∧ padEnabled b.1.val = true ∧ ∃ p : HTPos, htTree b.1.val (htPosToNat p) = b.2.val

def Opened (sw : WotsLeaf → Option (Nat × WotsDigits)) (b : TreeKey) : Prop :=
  ∃ lf : Fin (2 ^ htHeight b.1.val), (sw ⟨b.1, b.2, lf⟩).isSome

def blockSite (b : TreeKey) : Site → Prop
  | .htH l tr h i => (⟨l,tr⟩ : TreeKey) = b ∧ searchedLower b ∧ lowPublic h.val i.val
  | _ => False

def bundlePublic (sw : WotsLeaf → Option (Nat × WotsDigits))
    (b : TreeKey) (h i : Nat) : Prop :=
  (b.1.val = 3 ∧ topPublic h i) ∨ (searchedLower b ∧ Opened sw b ∧ lowPublic h i)

private theorem bundlePublic_mono {sw sw' : WotsLeaf → Option (Nat × WotsDigits)}
    (hs : ∀ w, (sw w).isSome → (sw' w).isSome) {b h i} :
    bundlePublic sw b h i → bundlePublic sw' b h i := sorry

private theorem bundlePublic_pair (sw b h i) :
    bundlePublic sw b h (2*i) ↔ bundlePublic sw b h (2*i+1) := sorry

private theorem bundlePublic_parent {sw b h i} (hp : bundlePublic sw b h (2*i)) :
    bundlePublic sw b (h+1) i := sorry

/-- Exact circuit disclosure predicate for `M167_2832` (Sparse De Bruijn guardless `0..10` + Mode-3 `lgt` `11`
    + upfront L3 top-tree disclosure + WOTS+C HT chains). -/
def Disclosed (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) : Label → Prop
  | .inl (.bgs11 pos ow lf) =>
      ∃ b ∈ histAt sd pos.val, bgsOwner b ⟨11, by decide⟩ = ownerOf ⟨11, by decide⟩ ow ∧
        b.leaf11 = lf ∧ bgsWordL b ⟨2, by decide⟩ = capL 2
  | .inr (.bgsLeaf11 pos ow lf st) =>
      ∃ b ∈ histAt sd pos.val, bgsOwner b ⟨11, by decide⟩ = ownerOf ⟨11, by decide⟩ ow ∧
        if st.val = capL 2 - 1 then
          b.leaf11 = lf ∨ (siblingIdx b.leaf11.val = lf.val ∧ bgsWordL b ⟨1, by decide⟩ = capL 1)
        else
          b.leaf11 = lf ∧ capL 2 - bgsWordL b ⟨2, by decide⟩ ≤ st.val + 1
  | .inr (.bgsLeafGL pos lay ow lf) =>
      let layR : Fin BGS_ROUNDS := ⟨lay.val, by have := lay.isLt; unfold BGS_ROUNDS; omega⟩
      (∃ b ∈ histAt sd pos.val, bgsOwner b layR = ownerOf layR ow ∧
        (b.leaves0 lay = lf ∨
          (siblingIdx (b.leaves0 lay).val = lf.val ∧ bgsWordGL b lay ⟨3, by decide⟩ = bgsRoundCap lay.val 3))) ∨
      KnownList (histAt sd pos.val) ⟨lay.val + 1, by have := lay.isLt; unfold BGS_ROUNDS; omega⟩
        ((ownerOf layR ow).shift lf)
  | .inr (.bgsEdge pos lay ow d ni st) =>
      if h11 : lay.val = 11 then
        have hd2 : d.val < 2 := by have := d.isLt; simp [bgsRoundL, h11] at this; omega
        ∃ b ∈ histAt sd pos.val, bgsOwner b lay = ownerOf lay ow ∧
          (b.leaf11.val / 2 ^ (1 - d.val) = ni.val ∨
            (siblingIdx (b.leaf11.val / 2 ^ (1 - d.val)) = ni.val ∧
              capL d.val - bgsWordL b ⟨d.val, by omega⟩ ≤ st.val + 1))
      else
        have hl11 : lay.val < 11 := by have := lay.isLt; unfold BGS_ROUNDS at this; omega
        have hd4 : d.val < 4 := by have := d.isLt; simp [bgsRoundL, h11] at this; exact this
        let lay11 : Fin 11 := ⟨lay.val, hl11⟩
        (∃ b ∈ histAt sd pos.val, bgsOwner b lay = ownerOf lay ow ∧
          ((b.leaves0 lay11).val / 2 ^ (3 - d.val) = ni.val ∨
            (siblingIdx ((b.leaves0 lay11).val / 2 ^ (3 - d.val)) = ni.val ∧
              bgsRoundCap lay.val d.val - bgsWordGL b lay11 ⟨d.val, hd4⟩ ≤ st.val + 1))) ∨
        SubtreeKnown (histAt sd pos.val) lay11 ow (3 - d.val) ni.val
  | .inr (.bgsNode pos lay ow d idx) =>
      if h11 : lay.val = 11 then
        if d.val = 0 then
          ∃ b ∈ histAt sd pos.val, bgsOwner b lay = ownerOf lay ow
        else
          ∃ b ∈ histAt sd pos.val, bgsOwner b lay = ownerOf lay ow ∧
            (b.leaf11.val / 2 = idx.val ∨
              (siblingIdx (b.leaf11.val / 2) = idx.val ∧ bgsWordL b ⟨0, by decide⟩ = capL 0))
      else
        have hl11 : lay.val < 11 := by have := lay.isLt; unfold BGS_ROUNDS at this; omega
        have hd4 : d.val < 4 := by have := d.isLt; simp [bgsRoundL, h11] at this; exact this
        let lay11 : Fin 11 := ⟨lay.val, hl11⟩
        if d.val = 0 then
          if lay.val = 0 then
            (∃ b ∈ histAt sd pos.val, b.uInit.val = ow.val ∨ siblingIdx b.uInit.val = ow.val) ∨
            SubtreeKnown (histAt sd pos.val) lay11 ow 4 0
          else
            KnownList (histAt sd pos.val) lay (ownerOf lay ow)
        else
          (∃ b ∈ histAt sd pos.val, bgsOwner b lay = ownerOf lay ow ∧
            ((b.leaves0 lay11).val / 2 ^ (4 - d.val) = idx.val ∨
              (siblingIdx ((b.leaves0 lay11).val / 2 ^ (4 - d.val)) = idx.val ∧
                bgsWordGL b lay11 ⟨d.val - 1, by omega⟩ = bgsRoundCap lay.val (d.val - 1)))) ∨
          SubtreeKnown (histAt sd pos.val) lay11 ow (4 - d.val) idx.val
  | .inr (.bgsMerkle pos h idx) =>
      (∃ b ∈ histAt sd pos.val,
        b.uInit.val / 2 ^ (h.val + 1) = idx.val ∨ siblingIdx (b.uInit.val / 2 ^ (h.val + 1)) = idx.val) ∨
      (∀ u : Fin 16, u.val / 2 ^ (h.val + 1) = idx.val →
        ∀ x : Fin 16, KnownList (histAt sd pos.val) ⟨1, by decide⟩ ⟨u, x⟩)
  | .inl (.ht l tr lf ci) =>
      ∃ ctr0 cw0, sw ⟨l, tr, lf⟩ = some (ctr0, cw0) ∧ htW l.val - 1 ≤ wotsNat cw0 ci.val
  | .inr (.htF l tr lf ci st) =>
      ∃ ctr0 cw0, sw ⟨l, tr, lf⟩ = some (ctr0, cw0) ∧ htW l.val - 1 - wotsNat cw0 ci.val ≤ st.val + 1
  | .inr (.htLeaf l tr lf) =>
      ∃ lf' : Fin (2 ^ htHeight l.val), (sw ⟨l, tr, lf'⟩).isSome ∧ (lf'.val = lf.val ∨ siblingIdx lf'.val = lf.val)
  | .inr (.htH l tr h idx) =>
      bundlePublic sw ⟨l,tr⟩ h.val idx.val ∨
      ∃ lf' : Fin (2 ^ htHeight l.val), (sw ⟨l, tr, lf'⟩).isSome ∧
        (lf'.val / 2 ^ (h.val + 1) = idx.val ∨
          (h.val + 1 < htHeight l.val ∧ siblingIdx (lf'.val / 2 ^ (h.val + 1)) = idx.val))

theorem disclosed_topRootSite (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) :
    Disclosed sd sw (.inr topRootSite) := sorry

theorem disclosed_l3Top0Site (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) :
    Disclosed sd sw (.inr l3Top0Site) := sorry

theorem disclosed_l3Top1Site (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) :
    Disclosed sd sw (.inr l3Top1Site) := sorry

/-- A searched physical column, or the reserved full root immediately above
the last column. Heights here are *input* heights of wireH. -/
def spineSite (b : TreeKey) : Site → Prop
  | .htH l tr h i => (⟨l,tr⟩ : TreeKey) = b ∧ padBase l.val ≤ h.val ∧
      i.val = padIndex l.val (h.val+1)
  | _ => False

theorem disclosed_search_parents (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (b : TreeKey) (ho : b.1.val = 3 ∨ searchedLower b ∧ Opened sw b) {s : Site} (hs : spineSite b s) :
    ∀ u ∈ parents s, Disclosed sd sw u := sorry

/-- The full root is a distinct PK row (top) or a synthetic, unused row
(lower). The stopped dictionary contains only joins below that root. -/
def searchColumn (b : TreeKey) (s : Site) : Prop := spineSite b s ∧
  match s with
  | .htH l _ h _ => h.val + 1 < htHeight l.val
  | _ => False

/-- A replay identifies a *complete query*, including the two operands. Look
up its provenance before using first-hit separation: zero is in the same
stopped list as every other trial, and different misses may share a key. -/
theorem binding_cached_queryZ {v : CircuitVals} {f : PadRecords} {b : TreeKey}
    (hv : ValidRecord (inputsOfVals v b) (initialTape v b) (f b))
    (reachable : ∃ p : HTPos, htTree b.1.val (htPosToNat p) = b.2.val)
    (enabled : padEnabled b.1.val = true) {w : PadSpine b.1.val} (win : (f b).outcome = .found w)
    {q : Query} {s : Site} {xs : List Node} {y : BitVec 256}
    (join : searchColumn b s) (hf : frame q = some (s,xs)) (hd : recordReplay (f b) q = some y)
    (hm : matchesOpeningSiteZ v f s y) :
    xs = (parents s).map (openingLabel v f) := sorry

theorem disclosed_mono {sd₁ sd₂ : List GoodDigest} {sw₁ sw₂ : WotsLeaf → Option (Nat × WotsDigits)}
    (hsd : ∀ gd ∈ sd₁, gd ∈ sd₂) (hsw : ∀ w p, sw₁ w = some p → sw₂ w = some p) :
    ∀ u, Disclosed sd₁ sw₁ u → Disclosed sd₂ sw₂ u := sorry

/-- Consistency between `signedDigests` and `signedWots`. -/
structure SignedConsistent (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) : Prop where
  ofDigest : ∀ gd ∈ sd, ∀ l : Fin D_LAYERS, (sw (wotsLeafOfPos l (htPosToFin gd.htPos))).isSome
  toDigest : ∀ w, (sw w).isSome → ∃ gd ∈ sd, w = wotsLeafOfPos w.l (htPosToFin gd.htPos)
  validWots : ∀ w ctr0 cw0, sw w = some (ctr0, cw0) → wotsValidX w.l.val cw0

/-- The signed-leaf mask and the returned-digest mask agree in non-top trees.
At the top the digest mask is already open before the first request. -/
theorem opened_iff_digest {sd sw} (hc : SignedConsistent sd sw) (b : TreeKey) :
    Opened sw b ↔ ∃ gd ∈ sd, htTree b.1.val gd.posNat = b.2.val := sorry

theorem opened_iff_opened {sd sw} (hc : SignedConsistent sd sw) (b : TreeKey) (hl : b.1.val ≠ 3) :
    Opened sw b ↔ opened sd b := sorry

/-- This is the literal function used by SecDetachedB.updateSw4. Stating it as
a lambda keeps disclosure below the detached game in the import graph. -/
theorem opened_updateSw4_iff (sw : WotsLeaf → Option (Nat × WotsDigits))
    (pos : Fin (2^H_TOTAL)) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits)
    (b : TreeKey) :
    Opened (fun w => if w = wotsLeafOfPos w.l pos then some (ctrs w.l,cws w.l) else sw w) b ↔
      Opened sw b ∨ htTree b.1.val pos.val = b.2.val := sorry

/-- Physical parent address: split the child header at the width of the
*next* layer. The top has no parent and is excluded by the height witness. -/
def ownerAbove (b : TreeKey) (hb : b.1.val < 3) : WotsLeaf :=
  let l : Fin D_LAYERS := ⟨b.1.val+1, by unfold D_LAYERS; omega⟩
  let width := 2 ^ htHeight l.val
  ⟨l, ⟨b.2.val / width, sorry⟩, ⟨b.2.val % width, Nat.mod_lt _ (by dsimp [width]; positivity)⟩⟩

private theorem ownerAbove_eq_iff (b : TreeKey) (hb : b.1.val < 3) (pos : Fin (2^H_TOTAL)) :
    ownerAbove b hb = wotsLeafOfPos (ownerAbove b hb).l pos ↔ htTree b.1.val pos.val = b.2.val := sorry

theorem opened_iff_owner {sd sw} (hc : SignedConsistent sd sw) (b : TreeKey) (hb : b.1.val < 3) :
    Opened sw b ↔ (sw (ownerAbove b hb)).isSome := sorry

theorem disclosed_block_iff {sd sw b s} (hb : blockSite b s) :
    Disclosed sd sw (.inr s) ↔ Opened sw b := sorry

theorem signedConsistent_leaf_lt_htN {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hcons : SignedConsistent sd sw) {w : WotsLeaf} (hw : (sw w).isSome) : w.leaf.val < htN w.l.val := sorry

/-! ### 3. Unconditional Upward Closure (`disclosed_of_parents`) -/

theorem disclosed_htChainLabel {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (w : WotsLeaf) (ci : Fin (htL w.l.val)) (st : Nat) (hst : st ≤ htW w.l.val - 1)
    (hd : Disclosed sd sw (htChainLabel w.l w.tree w.leaf ci st hst)) :
    ∃ ctr0 cw0, sw w = some (ctr0, cw0) ∧ htW w.l.val - 1 - wotsNat cw0 ci.val ≤ st := sorry

theorem disclosed_bgsLeafLabel11 {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (pos : Fin (2 ^ H_TOTAL)) (ow : Fin 256) (lf : Fin 4) (st : Nat) (hst : st ≤ capL 2)
    (hd : Disclosed sd sw (bgsLeafLabel11 pos ow lf st hst)) :
    ∃ b ∈ histAt sd pos.val, bgsOwner b ⟨11, by decide⟩ = ownerOf ⟨11, by decide⟩ ow ∧
      if st = capL 2 then
        b.leaf11 = lf ∨ (siblingIdx b.leaf11.val = lf.val ∧ bgsWordL b ⟨1, by decide⟩ = capL 1)
      else
        b.leaf11 = lf ∧ capL 2 - bgsWordL b ⟨2, by decide⟩ ≤ st := sorry

theorem disclosed_bgsEdgeLabel_11 {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (pos : Fin (2 ^ H_TOTAL)) (ow : Fin (bgsNumOwners 11)) (d : Fin (bgsRoundL 11))
    (ni : Fin (2 ^ (d.val + 1))) (st : Nat) (hst : st ≤ bgsRoundCap 11 d.val)
    (hd : Disclosed sd sw (bgsEdgeLabel pos ⟨11, by decide⟩ ow d ni st hst)) :
    have hd2 : d.val < 2 := d.isLt
    ∃ b ∈ histAt sd pos.val, bgsOwner b ⟨11, by decide⟩ = ownerOf ⟨11, by decide⟩ ow ∧
      (b.leaf11.val / 2 ^ (1 - d.val) = ni.val ∨
        (siblingIdx (b.leaf11.val / 2 ^ (1 - d.val)) = ni.val ∧
          capL d.val - bgsWordL b ⟨d.val, by omega⟩ ≤ st)) := sorry

theorem disclosed_bgsEdgeLabel_gl {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (pos : Fin (2 ^ H_TOTAL)) (lay : Fin 11) (ow : Fin (bgsNumOwners lay.val))
    (d : Fin (bgsRoundL lay.val)) (ni : Fin (2 ^ (d.val + 1))) (st : Nat)
    (hst : st ≤ bgsRoundCap lay.val d.val)
    (hd : Disclosed sd sw (bgsEdgeLabel pos ⟨lay.val, by have := lay.isLt; unfold BGS_ROUNDS; omega⟩ ow d ni st hst)) :
    let layR : Fin BGS_ROUNDS := ⟨lay.val, by have := lay.isLt; unfold BGS_ROUNDS; omega⟩
    have hd4 : d.val < 4 := by have := d.isLt; simp [bgsRoundL, show lay.val ≠ 11 by have := lay.isLt; omega] at this; exact this
    (∃ b ∈ histAt sd pos.val, bgsOwner b layR = ownerOf layR ow ∧
      ((b.leaves0 lay).val / 2 ^ (3 - d.val) = ni.val ∨
        (siblingIdx ((b.leaves0 lay).val / 2 ^ (3 - d.val)) = ni.val ∧
          bgsRoundCap lay.val d.val - bgsWordGL b lay ⟨d.val, hd4⟩ ≤ st))) ∨
    SubtreeKnown (histAt sd pos.val) lay ow (3 - d.val) ni.val := sorry

private theorem disclosed_bgsOwnerRootSite_imp_knownList {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (pos : Fin (2 ^ H_TOTAL))
    (r : Fin BGS_ROUNDS) (hr0 : r.val ≠ 0) (ow : Fin (bgsNumOwners r.val))
    (h0 : Disclosed sd sw (.inr (bgsOwnerRootSite pos r ow))) :
    KnownList (histAt sd pos.val) r (ownerOf r ow) := sorry

/-- **Unconditional upward closure**: if every parent of site `s` is disclosed, then `s` is disclosed. -/
theorem disclosed_of_parents (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (s : Site) (hp : ∀ u ∈ parents s, Disclosed sd sw u) :
    Disclosed sd sw (.inr s) := sorry

/-! ### 4. Unsigned WOTS Inputs Never Disclosed -/

theorem disclosed_bgsMerkle_pos {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {pos : Fin (2 ^ H_TOTAL)} {h : Fin (BGS_U_LOG - 1)} {idx : Fin (2 ^ (BGS_U_LOG - 1 - h.val))}
    (hd : Disclosed sd sw (.inr (.bgsMerkle pos h idx))) :
    ∃ gd ∈ sd, gd.posNat = pos.val := sorry

theorem disclosed_htTreeLabel_signed {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {l : Fin D_LAYERS} {tr : Fin (2 ^ htTreeBits l.val)} {lvl idx : Nat}
    {hl : lvl ≤ htHeight l.val} {hi : idx < 2 ^ (htHeight l.val - lvl)} (hl3 : l.val < 3)
    (hd : Disclosed sd sw (.inr (htTreeLabel l tr lvl idx hl hi))) :
    ∃ lf' : Fin (2 ^ htHeight l.val), (sw ⟨l, tr, lf'⟩).isSome := sorry

private theorem ownerAbove_repacked (b : TreeKey) (hb : b.1.val < 3) (w : WotsLeaf)
    (next : b.1.val + 1 = w.l.val)
    (packed : b.2.val = w.tree.val * 2^htHeight w.l.val + w.leaf.val) :
    ownerAbove b hb = w := sorry

theorem not_disclosed_honestMsgChild {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hcons : SignedConsistent sd sw) {w : WotsLeaf} (hnone : sw w = none) (b : Fin 2) :
    ¬ Disclosed sd sw (.inr (honestMsgChild w b)) := sorry

/-! ### 5. `HalfCasc2` Bad-Tape Event & Deterministic Row Lemmas -/

/-- Half of all round-2 owners (`8 × 16 = 128` owners) known in history `H`. -/
def HalfCasc2 (H : List BgsChoice) : Prop :=
  (∀ x : Fin 8, ∀ y : Fin 16, KnownList H ⟨2, by decide⟩ ⟨⟨x.val, by omega⟩, y⟩) ∨
  (∀ x : Fin 8, ∀ y : Fin 16, KnownList H ⟨2, by decide⟩ ⟨⟨x.val + 8, by omega⟩, y⟩)

/-- Bad-tape event: some position has `HalfCasc2` on its history. -/
def BadHalfCasc (sd : List GoodDigest) : Prop :=
  ∃ pos : Fin (2 ^ H_TOTAL), HalfCasc2 (histAt sd pos.val)

theorem badHalfCasc_iff_htPos (sd : List GoodDigest) :
    BadHalfCasc sd ↔ ∃ pos : HTPos, HalfCasc2 (histAt sd (htPosToNat pos)) := sorry

open Classical in
/-- Number of full rows `x : Fin 16` (`∀ y, KnownList H r ⟨x, y⟩`) at round `r`. -/
noncomputable def fullRowSet (H : List BgsChoice) (r : Rounds) : Finset Nibble :=
  Finset.univ.filter fun x => ∀ y : Nibble, KnownList H r ⟨x, y⟩

open Classical in
theorem fullRowSet_card_ge_8_of_halfCasc2 {H : List BgsChoice} (hh : HalfCasc2 H) :
    8 ≤ (fullRowSet H ⟨2, by decide⟩).card := sorry

open Classical in
private theorem card_direct_hits_le_length (H : List BgsChoice) (r : Rounds) (S : Finset Owner)
    (hS : ∀ ow ∈ S, ∃ b ∈ H, bgsOwner b r = ow) : S.card ≤ H.length := sorry

open Classical in
/-- Deterministic bound: `HalfCasc2 H` requires at least `72` same-position signatures (`|H| ≤ 71 → ¬ HalfCasc2 H`). -/
theorem not_halfCasc2_of_length_le_71 {H : List BgsChoice} (hlen : H.length ≤ 71) : ¬ HalfCasc2 H := sorry

/-- Any `HalfCasc2 H` implies some full 16-owner row is directly hit by `H` at some round `r ∈ 2..11`. -/
theorem halfCasc2_imp_direct_row {H : List BgsChoice} (hh : HalfCasc2 H) :
    ∃ r : Rounds, 2 ≤ r.val ∧ ∃ a : Nibble, ∀ y : Nibble, ∃ b ∈ H, bgsOwner b r = ⟨a, y⟩ := sorry

/-! ### 6. Pair-Site All-or-None for Merkle/PK-Output Sites Under `¬ BadHalfCasc` -/

/-- Sites whose output reduction is `merkleNodeOf` or `pkRootOf` (costing `1/M_a` or `2^-128`) and
    which therefore require `pair_site_all_or_none` (0 or ≥ 2 undisclosed parents). -/
def MerklePairSite : Site → Prop
  | .bgsNode _ layer _ depth _ => layer.val = 0 ∧ depth.val = 0
  | .bgsMerkle .. => True
  | .htLeaf .. => True
  | .htH .. => True
  | _ => False

private theorem sib_pair_iff (i x : Nat) :
    (x = 2 * i ∨ siblingIdx x = 2 * i) ↔ (x = 2 * i + 1 ∨ siblingIdx x = 2 * i + 1) := sorry

private theorem htW_gt_one (l : Nat) : 1 < htW l := sorry

private theorem htChainLabel_top_eq (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val))
    (lf : Fin (2 ^ htHeight l.val)) (c : Fin (htL l.val)) :
    htChainLabel l tr lf c (htW l.val - 1) le_rfl =
      .inr (.htF l tr lf c ⟨htW l.val - 2, by have := htW_gt_one l.val; omega⟩) := sorry

/-- Under `¬ HalfCasc2 H`, if NO `b ∈ H` has `b.uInit = ow`, then neither half (`x ∈ 0..7` or `x ∈ 8..15`)
    can have all its round-1 children `⟨ow, x⟩` known. -/
private theorem not_subtreeKnown_half_of_no_uInit {H : List BgsChoice} (hnoHC : ¬ HalfCasc2 H)
    (ow : Fin (bgsNumOwners 0)) (hnoU : ∀ b ∈ H, b.uInit.val ≠ ow.val) (bIdx : Fin 2) :
    ¬ SubtreeKnown H ⟨0, by decide⟩ ow 3 bIdx.val := sorry

/-- **All-or-none lemma for Merkle/PK-output sites under `¬ BadHalfCasc sd`**:
    every `MerklePairSite` has either all parents disclosed or all parents undisclosed. -/
theorem merklePairSite_all_or_none {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hsw : ∀ w : WotsLeaf, (sw w).isSome → w.leaf.val < htN w.l.val)
    (hnoHC : ¬ BadHalfCasc sd) (s : Site) (hs : MerklePairSite s) :
    (∀ u ∈ parents s, Disclosed sd sw u) ∨ (∀ u ∈ parents s, ¬ Disclosed sd sw u) := sorry

theorem merklePairSite_parents_ge_two (s : Site) (hs : MerklePairSite s) : 2 ≤ (parents s).length := sorry

open Classical in
theorem merklePairSite_undisclosed_ne_one {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hsw : ∀ w : WotsLeaf, (sw w).isSome → w.leaf.val < htN w.l.val)
    (hnoHC : ¬ BadHalfCasc sd) (s : Site) (hs : MerklePairSite s) :
    ((parents s).filter (fun u => ¬ Disclosed sd sw u)).length ≠ 1 := sorry

abbrev DisclosedZ := Disclosed
alias disclosed_monoZ := disclosed_mono
alias disclosed_of_parentsZ := disclosed_of_parents
alias not_disclosed_honestMsgChildZ := not_disclosed_honestMsgChild
alias merklePairSite_all_or_noneZ := merklePairSite_all_or_none

end ShrincsGolfCandidate.M167_2832.SecDisclosed
