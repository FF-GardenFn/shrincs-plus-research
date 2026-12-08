-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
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
    b ∈ histAt sd pos ↔ ∃ gd ∈ sd, gd.posNat = pos ∧ gd.bgs = b := by
  simp only [histAt, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨gd, ⟨hm, hp⟩, hb⟩ => ⟨gd, hm, hp, hb⟩, fun ⟨gd, hm, hp, hb⟩ => ⟨gd, ⟨hm, hp⟩, hb⟩⟩

theorem histAt_mono {sd₁ sd₂ : List GoodDigest} (hsub : ∀ gd ∈ sd₁, gd ∈ sd₂) (pos : Nat) :
    ∀ b ∈ histAt sd₁ pos, b ∈ histAt sd₂ pos := by
  intro b hb
  obtain ⟨gd, hm, hp, rfl⟩ := mem_histAt_iff.mp hb
  exact mem_histAt_iff.mpr ⟨gd, hsub gd hm, hp, rfl⟩

/-- `OccOwner.Owner` corresponding to circuit index `(layer, ow)`. -/
def ownerOf (layer : Fin BGS_ROUNDS) (ow : Fin (bgsNumOwners layer.val)) : Owner :=
  if h0 : layer.val = 0 then
    Owner.initial ⟨ow.val, lt_of_lt_of_eq ow.isLt (by simp [bgsNumOwners, h0])⟩
  else
    ⟨⟨ow.val / 16, by have := ow.isLt; simp only [bgsNumOwners, h0, ↓reduceIte] at this; omega⟩,
     ⟨ow.val % 16, Nat.mod_lt _ (by decide)⟩⟩

theorem ownerOf_addr (layer : Fin BGS_ROUNDS) (ow : Fin (bgsNumOwners layer.val)) :
    (ownerOf layer ow).addr = ow.val := by
  unfold ownerOf
  split_ifs with h0
  · exact Owner.initial_addr _
  · unfold Owner.addr; dsimp only; omega

theorem ownerOf_zero (ow : Fin (bgsNumOwners 0)) :
    ownerOf ⟨0, by decide⟩ ow = Owner.initial ⟨ow.val, ow.isLt⟩ := rfl

theorem ownerOf_shift (layer : Fin 11) (ow : Fin (bgsNumOwners layer.val)) (lf : Fin 16) :
    (ownerOf ⟨layer.val, by have := layer.isLt; unfold BGS_ROUNDS; omega⟩ ow).shift lf =
      ownerOf ⟨layer.val + 1, by have := layer.isLt; unfold BGS_ROUNDS; omega⟩
        ⟨(ow.val % 16) * 16 + lf.val, by
          have h1 : ow.val % 16 < 16 := Nat.mod_lt _ (by decide)
          have h2 := lf.isLt
          simp only [bgsNumOwners, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; omega⟩ := by
  apply Owner.addr_injective
  rw [Owner.shift_addr, ownerOf_addr, ownerOf_addr]

theorem bgsOwner_eq_ownerOf (gd : GoodDigest) (layer : Fin BGS_ROUNDS) :
    bgsOwner gd.bgs layer = ownerOf layer ⟨gd.owner layer.val, gd_owner_lt_bgsNumOwners gd layer.val⟩ := by
  apply Owner.addr_injective
  rw [bgsOwner_addr_eq, ownerOf_addr]; rfl

theorem knownList_11 (H : List BgsChoice) (ow : Owner) :
    KnownList H ⟨11, by decide⟩ ow ↔ ∃ b ∈ H, bgsOwner b ⟨11, by decide⟩ = ow := Iff.rfl

theorem knownList_step (H : List BgsChoice) (r : Fin 11) (ow : Owner) :
    KnownList H ⟨r.val, by have := r.isLt; unfold BGS_ROUNDS; omega⟩ ow ↔
      (∃ b ∈ H, bgsOwner b ⟨r.val, by have := r.isLt; unfold BGS_ROUNDS; omega⟩ = ow) ∨
      (∀ y : Nibble, KnownList H ⟨r.val + 1, by have := r.isLt; unfold BGS_ROUNDS; omega⟩ (ow.shift y)) := by
  unfold KnownList
  have hsub : 11 - r.val = (11 - (r.val + 1)) + 1 := by have := r.isLt; omega
  have hle : (11 - (r.val + 1)) + 1 ≤ 11 := by have := r.isLt; omega
  have hback : 11 - ((11 - (r.val + 1)) + 1) = r.val := by have := r.isLt; omega
  rw [hsub]; simp only [KnownRevList, hle, ↓reduceDIte, hback]

theorem not_knownRevList_nil : ∀ k ow, ¬ KnownRevList [] k ow
  | 0, _, ⟨_, h, _⟩ => List.not_mem_nil h
  | k + 1, ow, hk => by
    unfold KnownRevList at hk
    split_ifs at hk with hle
    · rcases hk with ⟨_, h, _⟩ | hall
      · exact List.not_mem_nil h
      · exact not_knownRevList_nil k (ow.shift ⟨0, by decide⟩) (hall ⟨0, by decide⟩)

theorem not_knownList_nil (r : Rounds) (ow : Owner) : ¬ KnownList [] r ow :=
  not_knownRevList_nil (11 - r.val) ow

/-! ### 2. `SubtreeKnown`, `Disclosed`, and `SignedConsistent` -/

/-- All leaves `x : Fin 16` in the `(k, idx)` subtree of `(layer, ow)` have known child owners at `layer + 1`. -/
def SubtreeKnown (H : List BgsChoice) (layer : Fin 11) (ow : Fin (bgsNumOwners layer.val))
    (k idx : Nat) : Prop :=
  ∀ x : Fin 16, x.val / 2 ^ k = idx →
    KnownList H ⟨layer.val + 1, by have := layer.isLt; unfold BGS_ROUNDS; omega⟩
      ((ownerOf ⟨layer.val, by have := layer.isLt; unfold BGS_ROUNDS; omega⟩ ow).shift x)

theorem subtreeKnown_mono {H₁ H₂ : List BgsChoice} (hsub : ∀ b ∈ H₁, b ∈ H₂)
    (layer : Fin 11) (ow : Fin (bgsNumOwners layer.val)) (k idx : Nat) :
    SubtreeKnown H₁ layer ow k idx → SubtreeKnown H₂ layer ow k idx :=
  fun h x hx => knownRevList_mono hsub _ _ (h x hx)

/-- Upfront disclosure, in the htH frame's child-height coordinates. Heights
5 and 6 disclose a *pair* of adjacent labels: D and its left sibling, then the
intermediate parent and its left sibling. Neither child's preimage is opened. -/
def topPublic (h idx : Nat) : Prop :=
  7 ≤ h ∨ (h = 6 ∧ idx / 2 = 1) ∨ (h = 5 ∧ idx / 2 = 3)

instance (h idx : Nat) : Decidable (topPublic h idx) :=
  inferInstanceAs (Decidable (7 ≤ h ∨ (h = 6 ∧ idx / 2 = 1) ∨ (h = 5 ∧ idx / 2 = 3)))

private theorem topPublic_pair (h j : Nat) :
    topPublic h (2 * j) ↔ topPublic h (2 * j + 1) := by unfold topPublic; omega

private theorem topPublic_parent {h j : Nat} (hp : topPublic h (2 * j)) :
    topPublic (h + 1) j := by unfold topPublic at *; omega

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
      (l.val = 3 ∧ topPublic h.val idx.val) ∨
      ∃ lf' : Fin (2 ^ htHeight l.val), (sw ⟨l, tr, lf'⟩).isSome ∧
        (lf'.val / 2 ^ (h.val + 1) = idx.val ∨
          (h.val + 1 < htHeight l.val ∧ siblingIdx (lf'.val / 2 ^ (h.val + 1)) = idx.val))

theorem disclosed_topRootSite (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) :
    Disclosed sd sw (.inr topRootSite) := Or.inl ⟨rfl, by decide⟩

theorem disclosed_l3Top0Site (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) :
    Disclosed sd sw (.inr l3Top0Site) := Or.inl ⟨rfl, by decide⟩

theorem disclosed_l3Top1Site (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) :
    Disclosed sd sw (.inr l3Top1Site) := Or.inl ⟨rfl, by decide⟩

theorem disclosed_search_parents (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    {s : Site} (hs : s = l3ParentSite ∨ s = l3Top1Site ∨ s = topRootSite) :
    ∀ u ∈ parents s, Disclosed sd sw u := by
  rcases hs with rfl | rfl | rfl <;> intro u hu <;>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false,
      l3ParentSite, l3Top1Site, topRootSite] at hu <;>
    rcases hu with rfl | rfl <;> exact Or.inl ⟨rfl, by decide⟩

/-- All searched rows may be replayed at top disclosure. At either physical
site a rejected row contributes zero to an authenticated output match. This
is pointwise for the entire history, including any number of rebuilds. -/
theorem rejected_row_not_binding {h : Hash} {seed : BitVec 128} {v : CircuitVals}
    {r : TopRecord} {w : TopTrial} (ag : AgreesOnSearch h seed v r)
    (hw : r.outcome = .found w) {j : Nat} (hj : j < w.tweak) :
    let a := (TopInputs.ofVals v).trial h j
    ¬ matchesOpeningSite v w l3ParentSite a.parentRaw ∧
      ¬ matchesOpeningSite v w l3Top1Site a.rightRaw := by
  intro a
  have ne := topTrialsM_miss_ne_winner h (.ofVals v) (ag.scan.trans hw) (Nat.zero_le j) hj
  refine ⟨fun hm => ne.1 ?_, fun hm => ne.2 ?_⟩
  · unfold matchesOpeningSite TopTrial.authRaw at hm
    rw [if_neg (Ne.symm topRootSite_ne_l3ParentSite), if_pos rfl] at hm
    exact hm
  · unfold matchesOpeningSite TopTrial.authRaw at hm
    rw [if_neg (Ne.symm topRootSite_ne_l3Top1Site), if_neg (Ne.symm l3ParentSite_ne_l3Top1Site),
      if_pos rfl] at hm
    exact hm

/-- All cached rows came from this run or from trial zero. If their raw answer
binds to the winner, the complete query must be the winner's designated input.
This also covers an upper input reused by several misses. -/
theorem binding_cached_query {v : CircuitVals} {r : TopRecord} {w : TopTrial}
    (ok : ValidTopRecord v r) (win : r.outcome = .found w)
    {q : Query} {s : Site} {xs : List Node} {raw : BitVec 256}
    (cell : r.rows q = some raw) (hf : frame q = some (s,xs))
    (matchWin : matchesOpeningSite v w s raw) :
    q = canonicalQuery v s (some (w.spine (.ofVals v))) := by
  let i := TopInputs.ofVals v
  let h := r.read (fun _ => 0)
  have complete : Completes r.rows h := completes_read r _
  have run : evalWithAnswerFn h (topTrialsM i TOP_TRIALS 0) = .found w := (ok.replay h complete).trans win
  have row := complete q raw cell
  have initial := ok.initial h complete
  have first0 : h (i.first 0) = v.av l3ParentSite := initial _ _ (initialTopRows_first v)
  have visited : ∃ j, j ≤ w.tweak ∧ (q = i.first j ∨ q = i.last (merkleNodeOf (i.trial h j).parentRaw)) := by
    by_cases z : q = i.first 0
    · exact ⟨0, Nat.zero_le _, Or.inl z⟩
    by_cases y : q = i.last (merkleNodeOf (v.av l3ParentSite))
    · exact ⟨0, Nat.zero_le _, Or.inr (by simpa only [TopInputs.trial, first0] using y)⟩
    have empty : initialTopRows v q = none := by
      unfold initialTopRows
      rw [QueryCache.cacheQuery_of_ne _ _ y, QueryCache.cacheQuery_of_ne _ _ z]; rfl
    have mem := ok.visited h complete q empty (by rw [cell]; intro e; cases e)
    obtain ⟨j, _, hi, which⟩ := topTrace_found TOP_TRIALS 0 w run q mem
    exact ⟨j, hi, which⟩
  obtain ⟨j,hi,first | last⟩ := visited
  · have site : l3ParentSite = s := congrArg Prod.fst (Option.some.inj ((frame_topFirst i j).symm.trans (first ▸ hf)))
    subst s
    have rawEq : (i.trial h j).parentRaw = raw := by
      show h (i.first j) = raw
      rw [← first]; exact row
    by_cases eq : j = w.tweak
    · rw [first, eq, canonicalQuery_topParent]
    · have no := (topTrialsM_miss_ne_winner h i run (Nat.zero_le j) (by omega : j < w.tweak)).1
      exact (no (by simpa only [rawEq] using
        (show merkleNodeOf raw = merkleNodeOf w.parentRaw from matchWin))).elim
  · have site : l3Top1Site = s := congrArg Prod.fst (Option.some.inj
        ((frame_topLast i (merkleNodeOf (i.trial h j).parentRaw)).symm.trans (last ▸ hf)))
    subst s
    have rawEq : (i.trial h j).rightRaw = raw := by
      show h (i.last (merkleNodeOf (i.trial h j).parentRaw)) = raw
      rw [← last]; exact row
    by_cases eq : j = w.tweak
    · have winner := (topTrialsM_found h i run).2.2.1
      have parent : (i.trial h j).parentRaw = w.parentRaw := by rw [eq]; exact congrArg TopTrial.parentRaw winner.symm
      rw [last, parent, canonicalQuery_topRight]
    · have no := (topTrialsM_miss_ne_winner h i run (Nat.zero_le j) (by omega : j < w.tweak)).2
      exact (no (by simpa only [rawEq] using
        (show merkleNodeOf raw = merkleNodeOf w.rightRaw from matchWin))).elim

theorem disclosed_mono {sd₁ sd₂ : List GoodDigest} {sw₁ sw₂ : WotsLeaf → Option (Nat × WotsDigits)}
    (hsd : ∀ gd ∈ sd₁, gd ∈ sd₂) (hsw : ∀ w p, sw₁ w = some p → sw₂ w = some p) :
    ∀ u, Disclosed sd₁ sw₁ u → Disclosed sd₂ sw₂ u := by
  have hswIs : ∀ w, (sw₁ w).isSome → (sw₂ w).isSome := fun w h => by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h; rw [hsw w p hp]; rfl
  rintro (s | s) hd
  · cases s with
    | bgs11 pos ow lf =>
      rcases hd with ⟨b, hb, h1, h2, h3⟩; exact ⟨b, histAt_mono hsd _ _ hb, h1, h2, h3⟩
    | ht l tr lf ci =>
      rcases hd with ⟨c, w, h1, h2⟩; exact ⟨c, w, hsw _ _ h1, h2⟩
  · cases s with
    | bgsLeaf11 pos ow lf st =>
      rcases hd with ⟨b, hb, h1, h2⟩; exact ⟨b, histAt_mono hsd _ _ hb, h1, h2⟩
    | bgsLeafGL pos lay ow lf =>
      rcases hd with ⟨b, hb, h1, h2⟩ | hk
      · exact Or.inl ⟨b, histAt_mono hsd _ _ hb, h1, h2⟩
      · exact Or.inr (knownRevList_mono (histAt_mono hsd _) _ _ hk)
    | bgsEdge pos lay ow d ni st =>
      dsimp only [Disclosed] at hd ⊢
      split_ifs at hd ⊢ with h11
      · rcases hd with ⟨b, hb, h1, h2⟩; exact ⟨b, histAt_mono hsd _ _ hb, h1, h2⟩
      · rcases hd with ⟨b, hb, h1, h2⟩ | hst
        · exact Or.inl ⟨b, histAt_mono hsd _ _ hb, h1, h2⟩
        · exact Or.inr (subtreeKnown_mono (histAt_mono hsd _) _ _ _ _ hst)
    | bgsNode pos lay ow d idx =>
      dsimp only [Disclosed] at hd ⊢
      split_ifs at hd ⊢ with h11 hd0 hd0' hl0
      · rcases hd with ⟨b, hb, h1⟩; exact ⟨b, histAt_mono hsd _ _ hb, h1⟩
      · rcases hd with ⟨b, hb, h1, h2⟩; exact ⟨b, histAt_mono hsd _ _ hb, h1, h2⟩
      · rcases hd with ⟨b, hb, h1⟩ | hst
        · exact Or.inl ⟨b, histAt_mono hsd _ _ hb, h1⟩
        · exact Or.inr (subtreeKnown_mono (histAt_mono hsd _) _ _ _ _ hst)
      · exact knownRevList_mono (histAt_mono hsd _) _ _ hd
      · rcases hd with ⟨b, hb, h1, h2⟩ | hst
        · exact Or.inl ⟨b, histAt_mono hsd _ _ hb, h1, h2⟩
        · exact Or.inr (subtreeKnown_mono (histAt_mono hsd _) _ _ _ _ hst)
    | bgsMerkle pos h idx =>
      rcases hd with ⟨b, hb, h1⟩ | hall
      · exact Or.inl ⟨b, histAt_mono hsd _ _ hb, h1⟩
      · exact Or.inr fun u hu x => knownRevList_mono (histAt_mono hsd _) _ _ (hall u hu x)
    | htF l tr lf ci st =>
      rcases hd with ⟨c, w, h1, h2⟩; exact ⟨c, w, hsw _ _ h1, h2⟩
    | htLeaf l tr lf =>
      rcases hd with ⟨lf', h1, h2⟩; exact ⟨lf', hswIs _ h1, h2⟩
    | htH l tr h idx =>
      rcases hd with htop | ⟨lf', h1, h2⟩
      · exact Or.inl htop
      · exact Or.inr ⟨lf', hswIs _ h1, h2⟩

/-- Consistency between `signedDigests` and `signedWots`. -/
structure SignedConsistent (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) : Prop where
  ofDigest : ∀ gd ∈ sd, ∀ l : Fin D_LAYERS, (sw (wotsLeafOfPos l (htPosToFin gd.htPos))).isSome
  toDigest : ∀ w, (sw w).isSome → ∃ gd ∈ sd, w = wotsLeafOfPos w.l (htPosToFin gd.htPos)
  validWots : ∀ w ctr0 cw0, sw w = some (ctr0, cw0) → wotsValidX w.l.val cw0

theorem signedConsistent_leaf_lt_htN {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hcons : SignedConsistent sd sw) {w : WotsLeaf} (hw : (sw w).isSome) : w.leaf.val < htN w.l.val := by
  obtain ⟨gd, _, heq⟩ := hcons.toDigest w hw
  have hlf : w.leaf.val = htLeaf w.l.val gd.posNat := congrArg (fun x : WotsLeaf => x.leaf.val) heq
  rw [hlf, ← gd_htLeafAt_eq_htLeaf gd w.l.isLt]
  exact gd_htLeafAt_lt gd w.l.isLt

/-! ### 3. Unconditional Upward Closure (`disclosed_of_parents`) -/

theorem disclosed_htChainLabel {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (w : WotsLeaf) (ci : Fin (htL w.l.val)) (st : Nat) (hst : st ≤ htW w.l.val - 1)
    (hd : Disclosed sd sw (htChainLabel w.l w.tree w.leaf ci st hst)) :
    ∃ ctr0 cw0, sw w = some (ctr0, cw0) ∧ htW w.l.val - 1 - wotsNat cw0 ci.val ≤ st := by
  cases st with
  | zero =>
    rcases hd with ⟨c, cw, h1, h2⟩; exact ⟨c, cw, h1, by omega⟩
  | succ k =>
    rcases hd with ⟨c, cw, h1, h2⟩; exact ⟨c, cw, h1, h2⟩

theorem disclosed_bgsLeafLabel11 {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (pos : Fin (2 ^ H_TOTAL)) (ow : Fin 256) (lf : Fin 4) (st : Nat) (hst : st ≤ capL 2)
    (hd : Disclosed sd sw (bgsLeafLabel11 pos ow lf st hst)) :
    ∃ b ∈ histAt sd pos.val, bgsOwner b ⟨11, by decide⟩ = ownerOf ⟨11, by decide⟩ ow ∧
      if st = capL 2 then
        b.leaf11 = lf ∨ (siblingIdx b.leaf11.val = lf.val ∧ bgsWordL b ⟨1, by decide⟩ = capL 1)
      else
        b.leaf11 = lf ∧ capL 2 - bgsWordL b ⟨2, by decide⟩ ≤ st := by
  cases st with
  | zero =>
    rcases hd with ⟨b, hb, ho, hl, hw⟩
    refine ⟨b, hb, ho, ?_⟩; rw [if_neg (by decide)]; exact ⟨hl, by omega⟩
  | succ k =>
    rcases hd with ⟨b, hb, ho, hbody⟩
    refine ⟨b, hb, ho, ?_⟩
    have hcap2 : capL 2 = 20 := rfl
    by_cases hk : k = capL 2 - 1
    · rw [if_pos hk] at hbody; rw [if_pos (by omega)]; exact hbody
    · rw [if_neg hk] at hbody; rw [if_neg (by omega)]; exact hbody

theorem disclosed_bgsEdgeLabel_11 {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (pos : Fin (2 ^ H_TOTAL)) (ow : Fin (bgsNumOwners 11)) (d : Fin (bgsRoundL 11))
    (ni : Fin (2 ^ (d.val + 1))) (st : Nat) (hst : st ≤ bgsRoundCap 11 d.val)
    (hd : Disclosed sd sw (bgsEdgeLabel pos ⟨11, by decide⟩ ow d ni st hst)) :
    have hd2 : d.val < 2 := d.isLt
    ∃ b ∈ histAt sd pos.val, bgsOwner b ⟨11, by decide⟩ = ownerOf ⟨11, by decide⟩ ow ∧
      (b.leaf11.val / 2 ^ (1 - d.val) = ni.val ∨
        (siblingIdx (b.leaf11.val / 2 ^ (1 - d.val)) = ni.val ∧
          capL d.val - bgsWordL b ⟨d.val, by omega⟩ ≤ st)) := by
  have hd2 : d.val < 2 := d.isLt
  cases st with
  | zero =>
    unfold bgsEdgeLabel at hd; dsimp only at hd
    by_cases hbot : d.val + 1 = bgsRoundL 11
    · have hd1 : d.val = 1 := by simp [bgsRoundL] at hbot; omega
      rw [dif_pos hbot, dif_pos rfl] at hd
      rcases hd with ⟨b, hb, ho, hbody⟩
      rw [if_pos rfl] at hbody
      refine ⟨b, hb, ho, ?_⟩
      rcases hbody with hl | ⟨hs, hw⟩
      · left; simp [hd1, congrArg Fin.val hl]
      · right; refine ⟨by simpa [hd1] using hs, ?_⟩
        have hfin : (⟨d.val, by omega⟩ : Fin 3) = ⟨1, by decide⟩ := Fin.ext hd1
        rw [hfin, hw, hd1, Nat.sub_self]
    · have hd0 : d.val = 0 := by simp [bgsRoundL] at hbot; omega
      rw [dif_neg hbot] at hd
      simp only [Disclosed, ↓reduceDIte, show d.val + 1 ≠ 0 by omega, ↓reduceIte] at hd
      rcases hd with ⟨b, hb, ho, hl | ⟨hs, hw⟩⟩
      · exact ⟨b, hb, ho, Or.inl (by simpa [hd0] using hl)⟩
      · refine ⟨b, hb, ho, Or.inr ⟨by simpa [hd0] using hs, ?_⟩⟩
        have hfin : (⟨d.val, by omega⟩ : Fin 3) = ⟨0, by decide⟩ := Fin.ext hd0
        rw [hfin, hw, hd0, Nat.sub_self]
  | succ k =>
    simp only [bgsEdgeLabel, Disclosed, ↓reduceDIte] at hd
    exact hd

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
    SubtreeKnown (histAt sd pos.val) lay ow (3 - d.val) ni.val := by
  have hne11 : lay.val ≠ 11 := by have := lay.isLt; omega
  have hL4 : bgsRoundL lay.val = 4 := by unfold bgsRoundL; simp [hne11]
  have hd4 : d.val < 4 := by have := d.isLt; omega
  cases st with
  | zero =>
    unfold bgsEdgeLabel at hd; dsimp only at hd
    by_cases hbot : d.val + 1 = bgsRoundL lay.val
    · have hd3 : d.val = 3 := by omega
      rw [dif_pos hbot, dif_neg hne11] at hd
      rcases hd with ⟨b, hb, ho, hl | ⟨hs, hw⟩⟩ | hk
      · left; exact ⟨b, hb, ho, Or.inl (by simp [hd3, congrArg Fin.val hl])⟩
      · left; refine ⟨b, hb, ho, Or.inr ⟨by simpa [hd3] using hs, ?_⟩⟩
        have hfin : (⟨d.val, hd4⟩ : Fin 4) = ⟨3, by decide⟩ := Fin.ext hd3
        rw [hfin, hw, hd3, Nat.sub_self]
      · right; intro x hx
        have hxe : x = ⟨ni.val, lt_of_lt_of_eq ni.isLt (by rw [hd3]; decide)⟩ := Fin.ext (by simp [hd3] at hx; exact hx)
        rw [hxe]; exact hk
    · rw [dif_neg hbot] at hd
      simp only [Disclosed, dif_neg hne11, show d.val + 1 ≠ 0 by omega, ↓reduceIte] at hd
      rcases hd with ⟨b, hb, ho, hl | ⟨hs, hw⟩⟩ | hst
      · left; exact ⟨b, hb, ho, Or.inl (by simpa [show 4 - (d.val + 1) = 3 - d.val by omega] using hl)⟩
      · left; refine ⟨b, hb, ho, Or.inr ⟨by simpa [show 4 - (d.val + 1) = 3 - d.val by omega] using hs, ?_⟩⟩
        have hfin : (⟨d.val + 1 - 1, by omega⟩ : Fin 4) = ⟨d.val, hd4⟩ := Fin.ext (by simp)
        rw [hfin] at hw; simp only [Nat.add_sub_cancel] at hw
        rw [hw, Nat.sub_self]
      · right; simpa [show 4 - (d.val + 1) = 3 - d.val by omega] using hst
  | succ k =>
    simp only [bgsEdgeLabel, Disclosed, dif_neg hne11] at hd
    exact hd

private theorem disclosed_bgsOwnerRootSite_imp_knownList {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (pos : Fin (2 ^ H_TOTAL))
    (r : Fin BGS_ROUNDS) (hr0 : r.val ≠ 0) (ow : Fin (bgsNumOwners r.val))
    (h0 : Disclosed sd sw (.inr (bgsOwnerRootSite pos r ow))) :
    KnownList (histAt sd pos.val) r (ownerOf r ow) := by
  by_cases h11 : r.val = 11
  · have hr11 : r = ⟨11, by decide⟩ := Fin.ext h11
    subst hr11
    dsimp only [bgsOwnerRootSite, Disclosed] at h0
    simp only [↓reduceDIte, ↓reduceIte] at h0
    exact (knownList_11 _ _).mpr h0
  · dsimp only [bgsOwnerRootSite, Disclosed] at h0
    simp only [h11, hr0, ↓reduceDIte, ↓reduceIte] at h0
    exact h0

/-- **Unconditional upward closure**: if every parent of site `s` is disclosed, then `s` is disclosed. -/
theorem disclosed_of_parents (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (s : Site) (hp : ∀ u ∈ parents s, Disclosed sd sw u) :
    Disclosed sd sw (.inr s) := by
  cases s with
  | bgsLeaf11 pos ow lf st =>
    have h0 := hp (bgsLeafLabel11 pos ow lf st.val (Nat.le_of_lt st.isLt)) (by simp [parents])
    obtain ⟨b, hb, ho, hbody⟩ := disclosed_bgsLeafLabel11 pos ow lf st.val (Nat.le_of_lt st.isLt) h0
    have hlt20 : st.val < capL 2 := st.isLt
    rw [if_neg (by omega)] at hbody
    refine ⟨b, hb, ho, ?_⟩
    split_ifs with h19
    · exact Or.inl hbody.1
    · exact ⟨hbody.1, by omega⟩
  | bgsLeafGL pos lay ow lf =>
    let nextR : Fin BGS_ROUNDS := ⟨lay.val + 1, by have := lay.isLt; unfold BGS_ROUNDS; omega⟩
    let nextOw : Fin (bgsNumOwners (lay.val + 1)) := ⟨(ow.val % 16) * 16 + lf.val, by
      have h1 : ow.val % 16 < 16 := Nat.mod_lt _ (by decide)
      have h2 := lf.isLt
      simp only [bgsNumOwners, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; omega⟩
    have h0 := hp (.inr (bgsOwnerRootSite pos nextR nextOw)) (by simp [parents, nextR, nextOw])
    right
    rw [ownerOf_shift lay ow lf]
    exact disclosed_bgsOwnerRootSite_imp_knownList pos nextR (Nat.succ_ne_zero _) nextOw h0
  | bgsEdge pos lay ow d ni st =>
    have h0 := hp (bgsEdgeLabel pos lay ow d ni st.val (Nat.le_of_lt st.isLt)) (by simp [parents])
    dsimp only [Disclosed]
    by_cases h11 : lay.val = 11
    · rw [dif_pos h11]
      have hlay : lay = ⟨11, by decide⟩ := Fin.ext h11
      subst hlay
      obtain ⟨b, hb, ho, hl | ⟨hs, hw⟩⟩ := disclosed_bgsEdgeLabel_11 pos ow d ni st.val (Nat.le_of_lt st.isLt) h0
      · exact ⟨b, hb, ho, Or.inl hl⟩
      · exact ⟨b, hb, ho, Or.inr ⟨hs, by omega⟩⟩
    · rw [dif_neg h11]
      have hl11 : lay.val < 11 := by have := lay.isLt; unfold BGS_ROUNDS at this; omega
      let lay11 : Fin 11 := ⟨lay.val, hl11⟩
      rcases disclosed_bgsEdgeLabel_gl pos lay11 ow d ni st.val (Nat.le_of_lt st.isLt) h0 with
        ⟨b, hb, ho, hl | ⟨hs, hw⟩⟩ | hst
      · exact Or.inl ⟨b, hb, ho, Or.inl hl⟩
      · exact Or.inl ⟨b, hb, ho, Or.inr ⟨hs, by dsimp only [lay11] at hw; omega⟩⟩
      · exact Or.inr hst
  | bgsNode pos lay ow d idx =>
    have hcap := bgsRoundCap_pos d.isLt
    let cap1 : Fin (bgsRoundCap lay.val d.val) := ⟨bgsRoundCap lay.val d.val - 1, by omega⟩
    have h20 : 2 * idx.val < 2 ^ (d.val + 1) := by have := idx.isLt; rw [pow_succ]; omega
    have h21 : 2 * idx.val + 1 < 2 ^ (d.val + 1) := by have := idx.isLt; rw [pow_succ]; omega
    have hp0 := hp (.inr (.bgsEdge pos lay ow d ⟨2 * idx.val, h20⟩ cap1)) (by simp [parents, cap1])
    have hp1 := hp (.inr (.bgsEdge pos lay ow d ⟨2 * idx.val + 1, h21⟩ cap1)) (by simp [parents, cap1])
    dsimp only [Disclosed]
    by_cases h11 : lay.val = 11
    · rw [dif_pos h11]
      have hd2 : d.val < 2 := by have := d.isLt; simp [bgsRoundL, h11] at this; omega
      simp only [Disclosed, dif_pos h11] at hp0
      rcases hp0 with ⟨b, hb, ho, hdir⟩
      by_cases hd0 : d.val = 0
      · rw [if_pos hd0]; exact ⟨b, hb, ho⟩
      · rw [if_neg hd0]
        have hd1 : d.val = 1 := by omega
        refine ⟨b, hb, ho, Or.inl ?_⟩
        rcases hdir with heq | ⟨hsib, _⟩
        · simp only [hd1, Nat.sub_self, pow_zero, Nat.div_one] at heq; omega
        · have hdiv := congrArg (· / 2) hsib; rw [siblingIdx_div_two] at hdiv
          simp only [hd1, Nat.sub_self, pow_zero, Nat.div_one] at hdiv; omega
    · rw [dif_neg h11]
      have hl11 : lay.val < 11 := by have := lay.isLt; unfold BGS_ROUNDS at this; omega
      have hd4 : d.val < 4 := by have := d.isLt; simp [bgsRoundL, h11] at this; exact this
      let lay11 : Fin 11 := ⟨lay.val, hl11⟩
      simp only [Disclosed, dif_neg h11] at hp0 hp1
      have hdivStep : ∀ x : Nat, x / 2 ^ (3 - d.val) = 2 * idx.val ∨ siblingIdx (x / 2 ^ (3 - d.val)) = 2 * idx.val →
          x / 2 ^ (4 - d.val) = idx.val := by
        intro x hx
        have hpow : 2 ^ (4 - d.val) = 2 ^ (3 - d.val) * 2 := by rw [show 4 - d.val = (3 - d.val) + 1 by omega, pow_succ]
        rw [hpow, ← Nat.div_div_eq_div_mul]
        rcases hx with heq | hsib
        · omega
        · have h := congrArg (· / 2) hsib; rw [siblingIdx_div_two] at h; omega
      have hcombineSub : SubtreeKnown (histAt sd pos.val) lay11 ow (3 - d.val) (2 * idx.val) →
          SubtreeKnown (histAt sd pos.val) lay11 ow (3 - d.val) (2 * idx.val + 1) →
          SubtreeKnown (histAt sd pos.val) lay11 ow (4 - d.val) idx.val := by
        intro hs0 hs1 x hx
        have hpow : 2 ^ (4 - d.val) = 2 ^ (3 - d.val) * 2 := by rw [show 4 - d.val = (3 - d.val) + 1 by omega, pow_succ]
        rw [hpow, ← Nat.div_div_eq_div_mul] at hx
        have h2 : x.val / 2 ^ (3 - d.val) = 2 * idx.val ∨ x.val / 2 ^ (3 - d.val) = 2 * idx.val + 1 := by omega
        rcases h2 with h2l | h2r
        · exact hs0 x h2l
        · exact hs1 x h2r
      by_cases hd0 : d.val = 0
      · rw [if_pos hd0]
        by_cases hl0 : lay.val = 0
        · rw [if_pos hl0]
          rcases hp0 with ⟨b, hb, ho, _⟩ | hs0
          · left; refine ⟨b, hb, Or.inl ?_⟩
            have ha := congrArg Owner.addr ho
            rw [bgsOwner_addr_eq, ownerOf_addr] at ha
            have : bgsOwnerOf b.uInit b.leaves0 lay.val = b.uInit.val := by rw [hl0]; rfl
            omega
          · rcases hp1 with ⟨b, hb, ho, _⟩ | hs1
            · left; refine ⟨b, hb, Or.inl ?_⟩
              have ha := congrArg Owner.addr ho
              rw [bgsOwner_addr_eq, ownerOf_addr] at ha
              have : bgsOwnerOf b.uInit b.leaves0 lay.val = b.uInit.val := by rw [hl0]; rfl
              omega
            · right
              have hidx0 : idx.val = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq idx.isLt (by rw [hd0, pow_zero]))
              have hc := hcombineSub hs0 hs1
              simpa only [hd0, Nat.sub_zero, hidx0] using hc
        · rw [if_neg hl0]
          rw [knownList_step (histAt sd pos.val) lay11 (ownerOf lay ow)]
          rcases hp0 with ⟨b, hb, ho, _⟩ | hs0
          · exact Or.inl ⟨b, hb, ho⟩
          · rcases hp1 with ⟨b, hb, ho, _⟩ | hs1
            · exact Or.inl ⟨b, hb, ho⟩
            · right; intro y
              have hidx0 : idx.val = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq idx.isLt (by rw [hd0, pow_zero]))
              have hc := hcombineSub hs0 hs1
              have hy0 : y.val / 2 ^ (4 - d.val) = idx.val := by
                rw [hidx0, show 4 - d.val = 4 by omega]; exact Nat.div_eq_of_lt y.isLt
              exact hc y hy0
      · rw [if_neg hd0]
        rcases hp0 with ⟨b, hb, ho, heq | ⟨hsib, _⟩⟩ | hs0
        · exact Or.inl ⟨b, hb, ho, Or.inl (hdivStep _ (Or.inl heq))⟩
        · exact Or.inl ⟨b, hb, ho, Or.inl (hdivStep _ (Or.inr hsib))⟩
        · rcases hp1 with ⟨b, hb, ho, heq | ⟨hsib, _⟩⟩ | hs1
          · left; refine ⟨b, hb, ho, Or.inl ?_⟩
            have hpow : 2 ^ (4 - d.val) = 2 ^ (3 - d.val) * 2 := by rw [show 4 - d.val = (3 - d.val) + 1 by omega, pow_succ]
            rw [hpow, ← Nat.div_div_eq_div_mul, heq]; omega
          · left; refine ⟨b, hb, ho, Or.inl ?_⟩
            have hpow : 2 ^ (4 - d.val) = 2 ^ (3 - d.val) * 2 := by rw [show 4 - d.val = (3 - d.val) + 1 by omega, pow_succ]
            have h := congrArg (· / 2) hsib; rw [siblingIdx_div_two] at h
            rw [hpow, ← Nat.div_div_eq_div_mul]; omega
          · exact Or.inr (hcombineSub hs0 hs1)
  | bgsMerkle pos h idx =>
    have h21 : 2 * idx.val + 1 < 2 ^ (BGS_U_LOG - h.val) := by
      have := idx.isLt; have := h.isLt
      rw [show BGS_U_LOG - h.val = (BGS_U_LOG - 1 - h.val) + 1 by unfold BGS_U_LOG at *; omega, pow_succ]; omega
    have hp0 := hp (.inr (bgsMerkleSite pos h.val (2 * idx.val) (Nat.le_of_lt h.isLt) (Nat.lt_of_succ_lt h21))) (by simp [parents])
    have hp1 := hp (.inr (bgsMerkleSite pos h.val (2 * idx.val + 1) (Nat.le_of_lt h.isLt) h21)) (by simp [parents])
    rcases h with ⟨hv, hlt⟩
    cases hv with
    | zero =>
      simp only [bgsMerkleSite, bgsOwnerRootSite, Disclosed, ↓reduceIte] at hp0 hp1 ⊢
      rcases hp0 with ⟨b, hb, heq | hsib⟩ | hs0
      · exact Or.inl ⟨b, hb, Or.inl (by omega)⟩
      · have h := congrArg (· / 2) hsib; rw [siblingIdx_div_two] at h
        exact Or.inl ⟨b, hb, Or.inl (by omega)⟩
      · rcases hp1 with ⟨b, hb, heq | hsib⟩ | hs1
        · exact Or.inl ⟨b, hb, Or.inl (by omega)⟩
        · have h := congrArg (· / 2) hsib; rw [siblingIdx_div_two] at h
          exact Or.inl ⟨b, hb, Or.inl (by omega)⟩
        · right; intro u hu x
          have h01 : u.val = 2 * idx.val ∨ u.val = 2 * idx.val + 1 := by omega
          rcases h01 with hu0 | hu1
          · have hsk := hs0 x (Nat.div_eq_of_lt x.isLt)
            have hoeq : (ownerOf ⟨0, by decide⟩ ⟨2 * idx.val, Nat.lt_of_succ_lt h21⟩).shift x = ⟨u, x⟩ := by
              apply Owner.addr_injective; rw [Owner.shift_addr, ownerOf_addr]; unfold Owner.addr; dsimp; omega
            rwa [← hoeq]
          · have hsk := hs1 x (Nat.div_eq_of_lt x.isLt)
            have hoeq : (ownerOf ⟨0, by decide⟩ ⟨2 * idx.val + 1, h21⟩).shift x = ⟨u, x⟩ := by
              apply Owner.addr_injective; rw [Owner.shift_addr, ownerOf_addr]; unfold Owner.addr; dsimp; omega
            rwa [← hoeq]
    | succ k =>
      simp only [bgsMerkleSite, Disclosed] at hp0 hp1 ⊢
      rcases hp0 with ⟨b, hb, heq | hsib⟩ | hs0
      · left; refine ⟨b, hb, Or.inl ?_⟩
        rw [pow_succ, ← Nat.div_div_eq_div_mul, heq]; omega
      · left; refine ⟨b, hb, Or.inl ?_⟩
        have h := congrArg (· / 2) hsib; rw [siblingIdx_div_two] at h
        rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
      · rcases hp1 with ⟨b, hb, heq | hsib⟩ | hs1
        · left; refine ⟨b, hb, Or.inl ?_⟩
          rw [pow_succ, ← Nat.div_div_eq_div_mul, heq]; omega
        · left; refine ⟨b, hb, Or.inl ?_⟩
          have h := congrArg (· / 2) hsib; rw [siblingIdx_div_two] at h
          rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
        · right; intro u hu x
          rw [pow_succ, ← Nat.div_div_eq_div_mul] at hu
          have h01 : u.val / 2 ^ (k + 1) = 2 * idx.val ∨ u.val / 2 ^ (k + 1) = 2 * idx.val + 1 := by omega
          rcases h01 with h0 | h1
          · exact hs0 u h0 x
          · exact hs1 u h1 x
  | htF l tr lf ci st =>
    have h0 := hp (htChainLabel l tr lf ci st.val (Nat.le_of_lt st.isLt)) (by simp [parents])
    obtain ⟨c, w, hsw, hle⟩ := disclosed_htChainLabel ⟨l, tr, lf⟩ ci st.val (Nat.le_of_lt st.isLt) h0
    dsimp only at hle
    exact ⟨c, w, hsw, by omega⟩
  | htLeaf l tr lf =>
    have h0Lt := htL_pos l.val
    by_cases hlt : lf.val < htN l.val
    · have h0 := hp (htChainLabel l tr lf ⟨0, h0Lt⟩ (htW l.val - 1) le_rfl)
        (by simp only [parents, if_pos hlt, List.mem_map]; exact ⟨⟨0, h0Lt⟩, List.mem_finRange _, rfl⟩)
      obtain ⟨c, w, hsw, _⟩ := disclosed_htChainLabel ⟨l, tr, lf⟩ ⟨0, h0Lt⟩ (htW l.val - 1) le_rfl h0
      exact ⟨lf, by simp [hsw], Or.inl rfl⟩
    · have h0 := hp (.inl (.ht l tr lf ⟨0, h0Lt⟩)) (by simp only [parents, if_neg hlt]; exact List.mem_cons_self)
      rcases h0 with ⟨c, w, hsw, _⟩
      exact ⟨lf, by simp [hsw], Or.inl rfl⟩
  | htH l tr h idx =>
    have h2lt : 2 * idx.val < 2 ^ (htHeight l.val - h.val) := by
      have := idx.isLt; have := h.isLt
      rw [show htHeight l.val - h.val = (htHeight l.val - 1 - h.val) + 1 by omega, pow_succ]; omega
    have h0 := hp (.inr (htTreeLabel l tr h.val (2 * idx.val) (Nat.le_of_lt h.isLt) h2lt)) (by simp [parents])
    rcases h with ⟨hv, hlt⟩
    cases hv with
    | zero =>
      right
      simp only [htTreeLabel, Disclosed] at h0
      rcases h0 with ⟨lf', hsw, heq | hsib⟩
      · exact ⟨lf', hsw, Or.inl (by simp; omega)⟩
      · have h := congrArg (· / 2) hsib; rw [siblingIdx_div_two] at h
        exact ⟨lf', hsw, Or.inl (by simp; omega)⟩
    | succ k =>
      simp only [htTreeLabel, Disclosed] at h0
      rcases h0 with ⟨hl3, hpub⟩ | ⟨lf', hsw, heq | ⟨_, hsib⟩⟩
      · exact Or.inl ⟨hl3, topPublic_parent hpub⟩
      · right; refine ⟨lf', hsw, Or.inl ?_⟩
        dsimp only; rw [pow_succ, ← Nat.div_div_eq_div_mul, heq]; omega
      · right; refine ⟨lf', hsw, Or.inl ?_⟩
        have h := congrArg (· / 2) hsib; rw [siblingIdx_div_two] at h
        dsimp only; rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega

/-! ### 4. Unsigned WOTS Inputs Never Disclosed -/

theorem disclosed_bgsMerkle_pos {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {pos : Fin (2 ^ H_TOTAL)} {h : Fin (BGS_U_LOG - 1)} {idx : Fin (2 ^ (BGS_U_LOG - 1 - h.val))}
    (hd : Disclosed sd sw (.inr (.bgsMerkle pos h idx))) :
    ∃ gd ∈ sd, gd.posNat = pos.val := by
  rcases hd with ⟨b, hb, _⟩ | hall
  · obtain ⟨gd, hm, hp, _⟩ := mem_histAt_iff.mp hb
    exact ⟨gd, hm, hp⟩
  · have hlt : idx.val * 2 ^ (h.val + 1) < 16 := by
      have hi := idx.isLt; have hh := h.isLt; unfold BGS_U_LOG at hi hh
      calc idx.val * 2 ^ (h.val + 1)
          < 2 ^ (4 - 1 - h.val) * 2 ^ (h.val + 1) := Nat.mul_lt_mul_of_pos_right hi (by positivity)
        _ = 2 ^ (4 - 1 - h.val + (h.val + 1)) := (pow_add _ _ _).symm
        _ = 16 := by rw [show 4 - 1 - h.val + (h.val + 1) = 4 by omega]; decide
    have hk := hall ⟨idx.val * 2 ^ (h.val + 1), hlt⟩ (Nat.mul_div_cancel _ (by positivity)) ⟨0, by decide⟩
    cases hhist : histAt sd pos.val with
    | nil => rw [hhist] at hk; exact absurd hk (not_knownList_nil _ _)
    | cons b bs =>
      have hb : b ∈ histAt sd pos.val := by rw [hhist]; exact List.mem_cons_self
      obtain ⟨gd, hm, hp, _⟩ := mem_histAt_iff.mp hb
      exact ⟨gd, hm, hp⟩

theorem disclosed_htTreeLabel_signed {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {l : Fin D_LAYERS} {tr : Fin (2 ^ htTreeBits l.val)} {lvl idx : Nat}
    {hl : lvl ≤ htHeight l.val} {hi : idx < 2 ^ (htHeight l.val - lvl)} (hl3 : l.val < 3)
    (hd : Disclosed sd sw (.inr (htTreeLabel l tr lvl idx hl hi))) :
    ∃ lf' : Fin (2 ^ htHeight l.val), (sw ⟨l, tr, lf'⟩).isSome := by
  cases lvl with
  | zero => rcases hd with ⟨lf', hsw, _⟩; exact ⟨lf', hsw⟩
  | succ k =>
    rcases hd with ⟨h3, _⟩ | ⟨lf', hsw, _⟩
    · omega
    · exact ⟨lf', hsw⟩

theorem not_disclosed_honestMsgChild {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hcons : SignedConsistent sd sw) {w : WotsLeaf} (hnone : sw w = none) (b : Fin 2) :
    ¬ Disclosed sd sw (.inr (honestMsgChild w b)) := by
  intro hd
  unfold honestMsgChild at hd
  split_ifs at hd with h0
  · obtain ⟨gd, hmem, hpos⟩ := disclosed_bgsMerkle_pos hd
    have his := hcons.ofDigest gd hmem ⟨0, by decide⟩
    have hwEq : wotsLeafOfPos ⟨0, by decide⟩ (htPosToFin gd.htPos) = w := by
      rcases w with ⟨⟨l, hl⟩, ⟨tr, htr⟩, ⟨lf, hlf⟩⟩
      dsimp only at h0 hpos; subst h0
      have hlfLt : lf < 1024 := by simpa [htHeight] using hlf
      have hdiv := htTree_zero_mul_add_leaf gd.posNat
      have hlf2 : htLeaf 0 gd.posNat < 1024 := by simpa [htHeight] using htLeaf_lt_pow 0 gd.posNat
      have hposEq : (htPosToFin gd.htPos).val = gd.posNat := rfl
      simp only [htHeight] at hdiv hpos
      unfold wotsLeafOfPos; congr 1
      · exact Fin.ext (by dsimp; rw [hposEq]; omega)
      · exact Fin.ext (by dsimp; rw [hposEq]; omega)
    rw [hwEq, hnone] at his; cases his
  · obtain ⟨lf', hsw'⟩ := disclosed_htTreeLabel_signed
      (by dsimp only; have := w.l.isLt; unfold D_LAYERS at this; omega) hd
    obtain ⟨gd, hmem, hwEq'⟩ := hcons.toDigest _ hsw'
    have his := hcons.ofDigest gd hmem w.l
    have hwEq : wotsLeafOfPos w.l (htPosToFin gd.htPos) = w := by
      have htrEq : htTree (w.l.val - 1) gd.posNat = w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val :=
        (congrArg (fun x : WotsLeaf => x.tree.val) hwEq').symm
      have hsucc := htTree_succ_mul_add_leaf (l := w.l.val - 1)
        (by have := w.l.isLt; unfold D_LAYERS at *; omega) gd.posNat
      rw [show w.l.val - 1 + 1 = w.l.val by omega, htrEq] at hsucc
      have hlt1 := htLeaf_lt_pow w.l.val gd.posNat
      have hlt2 := w.leaf.isLt
      have hpos2 : 0 < 2 ^ htHeight w.l.val := by positivity
      have htr' : htTree w.l.val gd.posNat = w.tree.val := by
        have hd1 := congrArg (· / 2 ^ htHeight w.l.val) hsucc
        rw [Nat.mul_comm (htTree w.l.val gd.posNat), Nat.mul_comm w.tree.val,
            Nat.mul_add_div hpos2, Nat.div_eq_of_lt hlt1, Nat.add_zero,
            Nat.mul_add_div hpos2, Nat.div_eq_of_lt hlt2, Nat.add_zero] at hd1
        exact hd1
      have hlf' : htLeaf w.l.val gd.posNat = w.leaf.val := by
        have hm1 := congrArg (· % 2 ^ htHeight w.l.val) hsucc
        rw [Nat.mul_comm (htTree w.l.val gd.posNat), Nat.mul_comm w.tree.val,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2] at hm1
        exact hm1
      rcases w with ⟨l, tr, lf⟩
      unfold wotsLeafOfPos; congr 1
      · exact Fin.ext htr'
      · exact Fin.ext hlf'
    rw [hwEq, hnone] at his; cases his

/-! ### 5. `HalfCasc2` Bad-Tape Event & Deterministic Row Lemmas -/

/-- Half of all round-2 owners (`8 × 16 = 128` owners) known in history `H`. -/
def HalfCasc2 (H : List BgsChoice) : Prop :=
  (∀ x : Fin 8, ∀ y : Fin 16, KnownList H ⟨2, by decide⟩ ⟨⟨x.val, by omega⟩, y⟩) ∨
  (∀ x : Fin 8, ∀ y : Fin 16, KnownList H ⟨2, by decide⟩ ⟨⟨x.val + 8, by omega⟩, y⟩)

/-- Bad-tape event: some position has `HalfCasc2` on its history. -/
def BadHalfCasc (sd : List GoodDigest) : Prop :=
  ∃ pos : Fin (2 ^ H_TOTAL), HalfCasc2 (histAt sd pos.val)

theorem badHalfCasc_iff_htPos (sd : List GoodDigest) :
    BadHalfCasc sd ↔ ∃ pos : HTPos, HalfCasc2 (histAt sd (htPosToNat pos)) := by
  constructor
  · rintro ⟨pos, hhc⟩
    cases hhist : histAt sd pos.val with
    | nil =>
      rw [hhist] at hhc
      rcases hhc with hl | hr
      · exact absurd (hl ⟨0, by decide⟩ ⟨0, by decide⟩) (not_knownList_nil _ _)
      · exact absurd (hr ⟨0, by decide⟩ ⟨0, by decide⟩) (not_knownList_nil _ _)
    | cons b bs =>
      have hb : b ∈ histAt sd pos.val := by rw [hhist]; exact List.mem_cons_self
      obtain ⟨gd, _, hp, _⟩ := mem_histAt_iff.mp hb
      exact ⟨gd.htPos, by rwa [← hp] at hhc⟩
  · rintro ⟨pos, hhc⟩
    exact ⟨htPosToFin pos, hhc⟩

open Classical in
/-- Number of full rows `x : Fin 16` (`∀ y, KnownList H r ⟨x, y⟩`) at round `r`. -/
noncomputable def fullRowSet (H : List BgsChoice) (r : Rounds) : Finset Nibble :=
  Finset.univ.filter fun x => ∀ y : Nibble, KnownList H r ⟨x, y⟩

open Classical in
theorem fullRowSet_card_ge_8_of_halfCasc2 {H : List BgsChoice} (hh : HalfCasc2 H) :
    8 ≤ (fullRowSet H ⟨2, by decide⟩).card := by
  rcases hh with hl | hr
  · let f : Fin 8 ↪ Nibble := ⟨fun x => ⟨x.val, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
    calc 8 = (Finset.univ.map f).card := by simp
      _ ≤ (fullRowSet H ⟨2, by decide⟩).card := Finset.card_le_card fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl i⟩
  · let f : Fin 8 ↪ Nibble := ⟨fun x => ⟨x.val + 8, by omega⟩, fun a b h => Fin.ext (by have := Fin.mk.inj h; omega)⟩
    calc 8 = (Finset.univ.map f).card := by simp
      _ ≤ (fullRowSet H ⟨2, by decide⟩).card := Finset.card_le_card fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr i⟩

open Classical in
private theorem card_direct_hits_le_length (H : List BgsChoice) (r : Rounds) (S : Finset Owner)
    (hS : ∀ ow ∈ S, ∃ b ∈ H, bgsOwner b r = ow) : S.card ≤ H.length := by
  have hsub : S ⊆ H.toFinset.image (fun b => bgsOwner b r) := by
    intro ow how
    obtain ⟨b, hb, rfl⟩ := hS ow how
    exact Finset.mem_image.mpr ⟨b, List.mem_toFinset.mpr hb, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (List.toFinset_card_le H))

open Classical in
/-- Deterministic bound: `HalfCasc2 H` requires at least `72` same-position signatures (`|H| ≤ 71 → ¬ HalfCasc2 H`). -/
theorem not_halfCasc2_of_length_le_71 {H : List BgsChoice} (hlen : H.length ≤ 71) : ¬ HalfCasc2 H := by
  intro hh
  have h11 : (fullRowSet H ⟨11, by decide⟩).card ≤ 7 := by
    let S : Finset Owner := (fullRowSet H ⟨11, by decide⟩).biUnion fun x =>
      Finset.univ.map ⟨fun y => Owner.mk x y, fun a b h => by cases h; rfl⟩
    have hcard : S.card = (fullRowSet H ⟨11, by decide⟩).card * 16 := by
      rw [Finset.card_biUnion]
      · simp [Finset.sum_const, smul_eq_mul]
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ow h1 h2
        obtain ⟨y₁, _, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨y₂, _, hEq⟩ := Finset.mem_map.mp h2
        exact hne (by cases hEq; rfl)
    have hhit : ∀ ow ∈ S, ∃ b ∈ H, bgsOwner b ⟨11, by decide⟩ = ow := by
      intro ow how
      obtain ⟨x, hx, how'⟩ := Finset.mem_biUnion.mp how
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp how'
      exact (knownList_11 H ⟨x, y⟩).mp ((Finset.mem_filter.mp hx).2 y)
    have hle := card_direct_hits_le_length H ⟨11, by decide⟩ S hhit
    rw [hcard] at hle; omega
  have hstep : ∀ (r : Fin 11),
      (fullRowSet H ⟨r.val + 1, by have := r.isLt; unfold BGS_ROUNDS; omega⟩).card ≤ 7 →
      (fullRowSet H ⟨r.val, by have := r.isLt; unfold BGS_ROUNDS; omega⟩).card ≤ 7 := by
    intro r hr1
    let rR : Rounds := ⟨r.val, by have := r.isLt; unfold BGS_ROUNDS; omega⟩
    let rN : Rounds := ⟨r.val + 1, by have := r.isLt; unfold BGS_ROUNDS; omega⟩
    let badY : Finset Nibble := Finset.univ \ fullRowSet H rN
    let S : Finset Owner := (fullRowSet H rR).biUnion fun x =>
      badY.map ⟨fun y => Owner.mk x y, fun a b h => by cases h; rfl⟩
    have hcard : S.card = (fullRowSet H rR).card * badY.card := by
      rw [Finset.card_biUnion]
      · simp [Finset.sum_const, smul_eq_mul]
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ow h1 h2
        obtain ⟨y₁, _, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨y₂, _, hEq⟩ := Finset.mem_map.mp h2
        exact hne (by cases hEq; rfl)
    have hbadCard : 9 ≤ badY.card := by
      have hs : (fullRowSet H rN) ⊆ Finset.univ := Finset.subset_univ _
      have hc : badY.card = (Finset.univ : Finset Nibble).card - (fullRowSet H rN).card := by
        dsimp only [badY]
        rw [Finset.card_sdiff, Finset.inter_univ]
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      dsimp only [rN] at hc; omega
    have hhit : ∀ ow ∈ S, ∃ b ∈ H, bgsOwner b rR = ow := by
      intro ow how
      obtain ⟨x, hx, how'⟩ := Finset.mem_biUnion.mp how
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp how'
      have hkn := (knownList_step H r ⟨x, y⟩).mp ((Finset.mem_filter.mp hx).2 y)
      rcases hkn with hdir | hall
      · exact hdir
      · exfalso
        have hnot : y ∉ fullRowSet H rN := (Finset.mem_sdiff.mp hy).2
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z => hall z⟩)
    have hle := card_direct_hits_le_length H rR S hhit
    rw [hcard] at hle
    have h9 : (fullRowSet H rR).card * 9 ≤ 71 :=
      le_trans (Nat.mul_le_mul_left _ hbadCard) (hle.trans hlen)
    dsimp only [rR] at h9; omega
  have h10 := hstep ⟨10, by decide⟩ h11
  have h9 := hstep ⟨9, by decide⟩ h10
  have h8 := hstep ⟨8, by decide⟩ h9
  have h7 := hstep ⟨7, by decide⟩ h8
  have h6 := hstep ⟨6, by decide⟩ h7
  have h5 := hstep ⟨5, by decide⟩ h6
  have h4 := hstep ⟨4, by decide⟩ h5
  have h3 := hstep ⟨3, by decide⟩ h4
  have h2 := hstep ⟨2, by decide⟩ h3
  have hge := fullRowSet_card_ge_8_of_halfCasc2 hh
  have h2' : (fullRowSet H ⟨2, by decide⟩).card ≤ 7 := h2
  omega

/-- Any `HalfCasc2 H` implies some full 16-owner row is directly hit by `H` at some round `r ∈ 2..11`. -/
theorem halfCasc2_imp_direct_row {H : List BgsChoice} (hh : HalfCasc2 H) :
    ∃ r : Rounds, 2 ≤ r.val ∧ ∃ a : Nibble, ∀ y : Nibble, ∃ b ∈ H, bgsOwner b r = ⟨a, y⟩ := by
  have hne2 : ∃ a : Nibble, ∀ y : Nibble, KnownList H ⟨2, by decide⟩ ⟨a, y⟩ := by
    rcases hh with hl | hr
    · exact ⟨⟨0, by decide⟩, hl ⟨0, by decide⟩⟩
    · exact ⟨⟨8, by decide⟩, hr ⟨0, by decide⟩⟩
  suffices h : ∀ k : Nat, k ≤ 9 →
      (∃ a : Nibble, ∀ y : Nibble, KnownList H ⟨11 - k, by unfold BGS_ROUNDS; omega⟩ ⟨a, y⟩) →
      ∃ r : Rounds, 11 - k ≤ r.val ∧ ∃ a : Nibble, ∀ y : Nibble, ∃ b ∈ H, bgsOwner b r = ⟨a, y⟩ by
    obtain ⟨r, hr, a, ha⟩ := h 9 le_rfl hne2
    exact ⟨r, by omega, a, ha⟩
  intro k
  induction k with
  | zero =>
    rintro _ ⟨a, ha⟩
    exact ⟨⟨11, by decide⟩, le_rfl, a, fun y => (knownList_11 H ⟨a, y⟩).mp (ha y)⟩
  | succ k ih =>
    intro hk ⟨a, ha⟩
    by_cases hnext : ∃ a' : Nibble, ∀ z : Nibble, KnownList H ⟨11 - k, by unfold BGS_ROUNDS; omega⟩ ⟨a', z⟩
    · obtain ⟨r, hr, a', ha'⟩ := ih (by omega) hnext
      exact ⟨r, by omega, a', ha'⟩
    · push Not at hnext
      refine ⟨⟨11 - (k + 1), by unfold BGS_ROUNDS; omega⟩, le_rfl, a, fun y => ?_⟩
      have hstep := (knownList_step H ⟨11 - (k + 1), by omega⟩ ⟨a, y⟩).mp (ha y)
      rcases hstep with hdir | hall
      · exact hdir
      · exfalso
        obtain ⟨z, hz⟩ := hnext y
        have hsub : 11 - (k + 1) + 1 = 11 - k := by omega
        have hz' := hall z
        have hEq : (⟨11 - (k + 1) + 1, by unfold BGS_ROUNDS; omega⟩ : Rounds) = ⟨11 - k, by unfold BGS_ROUNDS; omega⟩ :=
          Fin.ext hsub
        rw [hEq] at hz'
        exact hz hz'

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
    (x = 2 * i ∨ siblingIdx x = 2 * i) ↔ (x = 2 * i + 1 ∨ siblingIdx x = 2 * i + 1) := by
  rw [siblingIdx_eq_ite]; split_ifs <;> omega

private theorem htW_gt_one (l : Nat) : 1 < htW l := by
  rcases l with _ | _ | _ | _ | n <;> simp [htW]

private theorem htChainLabel_top_eq (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val))
    (lf : Fin (2 ^ htHeight l.val)) (c : Fin (htL l.val)) :
    htChainLabel l tr lf c (htW l.val - 1) le_rfl =
      .inr (.htF l tr lf c ⟨htW l.val - 2, by have := htW_gt_one l.val; omega⟩) := by
  have h2 := htW_gt_one l.val
  have hfn : ∀ st (hst : st ≤ htW l.val - 1) (k : Nat) (hk : k < htW l.val - 1), st = k + 1 →
      htChainLabel l tr lf c st hst = .inr (.htF l tr lf c ⟨k, hk⟩) := by
    rintro st hst k hk rfl; rfl
  exact hfn _ _ _ _ (by omega)

/-- Under `¬ HalfCasc2 H`, if NO `b ∈ H` has `b.uInit = ow`, then neither half (`x ∈ 0..7` or `x ∈ 8..15`)
    can have all its round-1 children `⟨ow, x⟩` known. -/
private theorem not_subtreeKnown_half_of_no_uInit {H : List BgsChoice} (hnoHC : ¬ HalfCasc2 H)
    (ow : Fin (bgsNumOwners 0)) (hnoU : ∀ b ∈ H, b.uInit.val ≠ ow.val) (bIdx : Fin 2) :
    ¬ SubtreeKnown H ⟨0, by decide⟩ ow 3 bIdx.val := by
  intro hsk
  apply hnoHC
  have hknow2 : ∀ x : Nibble, x.val / 8 = bIdx.val → ∀ y : Nibble, KnownList H ⟨2, by decide⟩ ⟨x, y⟩ := by
    intro x hx
    have hk1 := hsk x hx
    have hshift : (ownerOf ⟨0, by decide⟩ ow).shift x = ⟨⟨ow.val, ow.isLt⟩, x⟩ := rfl
    rw [hshift] at hk1
    have hst := (knownList_step H ⟨1, by decide⟩ ⟨⟨ow.val, ow.isLt⟩, x⟩).mp hk1
    rcases hst with ⟨b, hb, hbo⟩ | hall
    · exfalso
      have hu : b.uInit.val = ow.val := congrArg (fun o : Owner => o.older.val) hbo
      exact hnoU b hb hu
    · exact hall
  have hb01 : bIdx.val = 0 ∨ bIdx.val = 1 := by have := bIdx.isLt; omega
  rcases hb01 with hb0 | hb1
  · left; intro x y; exact hknow2 ⟨x.val, by omega⟩ (by rw [hb0]; exact Nat.div_eq_of_lt x.isLt) y
  · right; intro x y; exact hknow2 ⟨x.val + 8, by omega⟩ (by have := x.isLt; rw [hb1]; dsimp only; omega) y

/-- **All-or-none lemma for Merkle/PK-output sites under `¬ BadHalfCasc sd`**:
    every `MerklePairSite` has either all parents disclosed or all parents undisclosed. -/
theorem merklePairSite_all_or_none {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hsw : ∀ w : WotsLeaf, (sw w).isSome → w.leaf.val < htN w.l.val)
    (hnoHC : ¬ BadHalfCasc sd) (s : Site) (hs : MerklePairSite s) :
    (∀ u ∈ parents s, Disclosed sd sw u) ∨ (∀ u ∈ parents s, ¬ Disclosed sd sw u) := by
  cases s with
  | bgsNode pos lay ow d idx =>
    rcases hs with ⟨hl0, hd0⟩
    have hlay : lay = ⟨0, by decide⟩ := Fin.ext hl0
    subst hlay
    have hd : d = ⟨0, by decide⟩ := Fin.ext hd0
    subst hd
    have hidx0 : idx = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp idx.isLt)
    subst hidx0
    have hnoPos : ¬ HalfCasc2 (histAt sd pos.val) := fun hc => hnoHC ⟨pos, hc⟩
    by_cases hhit : ∃ b ∈ histAt sd pos.val, b.uInit.val = ow.val
    · left
      obtain ⟨b, hb, hu⟩ := hhit
      intro u huMem
      simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at huMem
      have hbo : bgsOwner b ⟨0, by decide⟩ = ownerOf ⟨0, by decide⟩ ow := by
        apply Owner.addr_injective; rw [bgsOwner_addr_eq, ownerOf_addr]; exact hu
      have hcap00 : 0 < bgsRoundCap 0 0 := bgsRoundCap_pos (ri := 0) (d := 0) (by decide)
      have h16 : (b.leaves0 ⟨0, by decide⟩).val < 16 := (b.leaves0 ⟨0, by decide⟩).isLt
      rcases huMem with rfl | rfl
      · left; refine ⟨b, hb, hbo, ?_⟩
        have h01 : (b.leaves0 ⟨0, by decide⟩).val / 8 = 0 ∨ (b.leaves0 ⟨0, by decide⟩).val / 8 = 1 := by omega
        rcases h01 with h0 | h1
        · exact Or.inl (by simpa using h0)
        · right; refine ⟨by dsimp only; rw [show 2 ^ (3 - 0) = 8 by decide, h1]; decide, by dsimp only; omega⟩
      · left; refine ⟨b, hb, hbo, ?_⟩
        have h01 : (b.leaves0 ⟨0, by decide⟩).val / 8 = 0 ∨ (b.leaves0 ⟨0, by decide⟩).val / 8 = 1 := by omega
        rcases h01 with h0 | h1
        · right; refine ⟨by dsimp only; rw [show 2 ^ (3 - 0) = 8 by decide, h0]; decide, by dsimp only; omega⟩
        · exact Or.inl (by simpa using h1)
    · right
      push Not at hhit
      intro u huMem hD
      simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at huMem
      rcases huMem with rfl | rfl
      · simp only [Disclosed, show (0 : Nat) ≠ 11 by decide, ↓reduceDIte] at hD
        rcases hD with ⟨b, hb, hbo, _⟩ | hsk
        · have ha := congrArg Owner.addr hbo; rw [bgsOwner_addr_eq, ownerOf_addr] at ha
          exact hhit b hb ha
        · exact not_subtreeKnown_half_of_no_uInit hnoPos ow hhit ⟨0, by decide⟩ hsk
      · simp only [Disclosed, show (0 : Nat) ≠ 11 by decide, ↓reduceDIte] at hD
        rcases hD with ⟨b, hb, hbo, _⟩ | hsk
        · have ha := congrArg Owner.addr hbo; rw [bgsOwner_addr_eq, ownerOf_addr] at ha
          exact hhit b hb ha
        · exact not_subtreeKnown_half_of_no_uInit hnoPos ow hhit ⟨1, by decide⟩ hsk
  | bgsMerkle pos h idx =>
    have hnoPos : ¬ HalfCasc2 (histAt sd pos.val) := fun hc => hnoHC ⟨pos, hc⟩
    rcases h with ⟨_ | k, hk⟩
    · have hidx8 : idx.val < 8 := by have := idx.isLt; dsimp only at this; unfold BGS_U_LOG at this; exact this
      have hkey : Disclosed sd sw (.inr (bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨2 * idx.val, by simp [bgsNumOwners]; omega⟩)) ↔
          ∃ b ∈ histAt sd pos.val, b.uInit.val = 2 * idx.val ∨ siblingIdx b.uInit.val = 2 * idx.val := by
        simp only [bgsOwnerRootSite, Disclosed, ↓reduceIte]
        constructor
        · rintro (h | hsk)
          · exact h
          · by_cases hu : ∃ b ∈ histAt sd pos.val, b.uInit.val = 2 * idx.val
            · obtain ⟨b, hb, hbu⟩ := hu; exact ⟨b, hb, Or.inl hbu⟩
            · push Not at hu; exfalso
              exact not_subtreeKnown_half_of_no_uInit hnoPos ⟨2 * idx.val, by simp [bgsNumOwners]; omega⟩ hu ⟨0, by decide⟩
                (fun x _ => hsk x (Nat.div_eq_of_lt x.isLt))
        · exact Or.inl
      have hkey1 : Disclosed sd sw (.inr (bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨2 * idx.val + 1, by simp [bgsNumOwners]; omega⟩)) ↔
          ∃ b ∈ histAt sd pos.val, b.uInit.val = 2 * idx.val + 1 ∨ siblingIdx b.uInit.val = 2 * idx.val + 1 := by
        simp only [bgsOwnerRootSite, Disclosed, ↓reduceIte]
        constructor
        · rintro (h | hsk)
          · exact h
          · by_cases hu : ∃ b ∈ histAt sd pos.val, b.uInit.val = 2 * idx.val + 1
            · obtain ⟨b, hb, hbu⟩ := hu; exact ⟨b, hb, Or.inl hbu⟩
            · push Not at hu
              exfalso
              exact not_subtreeKnown_half_of_no_uInit hnoPos ⟨2 * idx.val + 1, by simp [bgsNumOwners]; omega⟩ hu ⟨0, by decide⟩
                (fun x _ => hsk x (Nat.div_eq_of_lt x.isLt))
        · exact Or.inl
      have hequiv : (∃ b ∈ histAt sd pos.val, b.uInit.val = 2 * idx.val ∨ siblingIdx b.uInit.val = 2 * idx.val) ↔
          (∃ b ∈ histAt sd pos.val, b.uInit.val = 2 * idx.val + 1 ∨ siblingIdx b.uInit.val = 2 * idx.val + 1) := by
        constructor
        · rintro ⟨b, hb, hx⟩; exact ⟨b, hb, (sib_pair_iff idx.val _).mp hx⟩
        · rintro ⟨b, hb, hx⟩; exact ⟨b, hb, (sib_pair_iff idx.val _).mpr hx⟩
      by_cases hD : ∃ b ∈ histAt sd pos.val, b.uInit.val = 2 * idx.val ∨ siblingIdx b.uInit.val = 2 * idx.val
      · left; intro u hu
        simp only [parents, bgsMerkleSite, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hkey.mpr hD
        · exact hkey1.mpr (hequiv.mp hD)
      · right; intro u hu
        simp only [parents, bgsMerkleSite, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact fun h => hD (hkey.mp h)
        · exact fun h => hD (hequiv.mpr (hkey1.mp h))
    · have hidx2 : 2 * idx.val + 1 < 2 ^ (BGS_U_LOG - 1 - k) := by
        have := idx.isLt; dsimp only at this; unfold BGS_U_LOG at hk this ⊢
        rw [show 4 - 1 - k = (4 - 1 - (k + 1)) + 1 by omega, pow_succ]; omega
      have hclean : ∀ j (hj : j < 2 ^ (BGS_U_LOG - 1 - k)),
          Disclosed sd sw (.inr (.bgsMerkle pos ⟨k, by omega⟩ ⟨j, hj⟩)) ↔
            ∃ b ∈ histAt sd pos.val, b.uInit.val / 2 ^ (k + 1) = j ∨ siblingIdx (b.uInit.val / 2 ^ (k + 1)) = j := by
        intro j hj
        simp only [Disclosed]
        constructor
        · rintro (h | hall)
          · exact h
          · have hj16 : j * 2 ^ (k + 1) < 16 := by
              unfold BGS_U_LOG at hj hk
              calc j * 2 ^ (k + 1)
                  < 2 ^ (4 - 1 - k) * 2 ^ (k + 1) := Nat.mul_lt_mul_of_pos_right hj (by positivity)
                _ = 2 ^ (4 - 1 - k + (k + 1)) := (pow_add _ _ _).symm
                _ = 16 := by rw [show 4 - 1 - k + (k + 1) = 4 by omega]; decide
            let u0 : Fin 16 := ⟨j * 2 ^ (k + 1), hj16⟩
            by_cases hu : ∃ b ∈ histAt sd pos.val, b.uInit.val = u0.val
            · obtain ⟨b, hb, hbu⟩ := hu
              exact ⟨b, hb, Or.inl (by rw [hbu]; exact Nat.mul_div_cancel _ (by positivity))⟩
            · push Not at hu; exfalso
              exact not_subtreeKnown_half_of_no_uInit hnoPos u0 hu ⟨0, by decide⟩
                (fun x _ => hall u0 (Nat.mul_div_cancel _ (by positivity)) x)
        · exact Or.inl
      have hequiv : (∃ b ∈ histAt sd pos.val, b.uInit.val / 2 ^ (k + 1) = 2 * idx.val ∨ siblingIdx (b.uInit.val / 2 ^ (k + 1)) = 2 * idx.val) ↔
          (∃ b ∈ histAt sd pos.val, b.uInit.val / 2 ^ (k + 1) = 2 * idx.val + 1 ∨ siblingIdx (b.uInit.val / 2 ^ (k + 1)) = 2 * idx.val + 1) := by
        constructor
        · rintro ⟨b, hb, hx⟩; exact ⟨b, hb, (sib_pair_iff idx.val _).mp hx⟩
        · rintro ⟨b, hb, hx⟩; exact ⟨b, hb, (sib_pair_iff idx.val _).mpr hx⟩
      by_cases hD : ∃ b ∈ histAt sd pos.val, b.uInit.val / 2 ^ (k + 1) = 2 * idx.val ∨ siblingIdx (b.uInit.val / 2 ^ (k + 1)) = 2 * idx.val
      · left; intro u hu
        simp only [parents, bgsMerkleSite, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact (hclean _ _).mpr hD
        · exact (hclean _ _).mpr (hequiv.mp hD)
      · right; intro u hu
        simp only [parents, bgsMerkleSite, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact fun h => hD ((hclean _ _).mp h)
        · exact fun h => hD (hequiv.mpr ((hclean _ _).mp h))
  | htLeaf l tr lf =>
    have h2 := htW_gt_one l.val
    have hiff : ∀ c : Fin (htL l.val), Disclosed sd sw (htChainLabel l tr lf c (htW l.val - 1) le_rfl) ↔ (sw ⟨l, tr, lf⟩).isSome := by
      intro c; rw [htChainLabel_top_eq]; simp only [Disclosed]
      constructor
      · rintro ⟨_, _, hs, _⟩; rw [hs]; rfl
      · intro hs; obtain ⟨⟨c0, w0⟩, hp⟩ := Option.isSome_iff_exists.mp hs
        exact ⟨c0, w0, hp, by omega⟩
    by_cases hpres : lf.val < htN l.val
    · by_cases hS : (sw ⟨l, tr, lf⟩).isSome
      · left; intro u hu
        simp only [parents, if_pos hpres, List.mem_map] at hu
        obtain ⟨c, _, rfl⟩ := hu; exact (hiff c).mpr hS
      · right; intro u hu
        simp only [parents, if_pos hpres, List.mem_map] at hu
        obtain ⟨c, _, rfl⟩ := hu; exact fun h => hS ((hiff c).mp h)
    · right; intro u hu
      have hnone : sw ⟨l, tr, lf⟩ = none := by
        cases hw : sw ⟨l, tr, lf⟩ with
        | none => rfl
        | some _ => exact absurd (hsw ⟨l, tr, lf⟩ (by simp [hw])) hpres
      simp only [parents, if_neg hpres, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> simp [Disclosed, hnone]
  | htH l tr h idx =>
    rcases h with ⟨_ | k, hk⟩
    · have key : Disclosed sd sw (.inr (.htLeaf l tr ⟨2 * idx.val, by
            have := idx.isLt; simp only [Nat.sub_zero] at this
            have hp : 2 ^ htHeight l.val = 2 * 2 ^ (htHeight l.val - 1) := by
              rw [← pow_succ']; congr 1; have := htHeight_pos l.val; omega
            omega⟩)) ↔
          Disclosed sd sw (.inr (.htLeaf l tr ⟨2 * idx.val + 1, by
            have := idx.isLt; simp only [Nat.sub_zero] at this
            have hp : 2 ^ htHeight l.val = 2 * 2 ^ (htHeight l.val - 1) := by
              rw [← pow_succ']; congr 1; have := htHeight_pos l.val; omega
            omega⟩)) := by
        simp only [Disclosed]
        constructor
        · rintro ⟨lf, hs, hx⟩; exact ⟨lf, hs, (sib_pair_iff idx.val _).mp hx⟩
        · rintro ⟨lf, hs, hx⟩; exact ⟨lf, hs, (sib_pair_iff idx.val _).mpr hx⟩
      by_cases hD : Disclosed sd sw (.inr (.htLeaf l tr ⟨2 * idx.val, by
            have := idx.isLt; simp only [Nat.sub_zero] at this
            have hp : 2 ^ htHeight l.val = 2 * 2 ^ (htHeight l.val - 1) := by
              rw [← pow_succ']; congr 1; have := htHeight_pos l.val; omega
            omega⟩))
      · left; intro u hu
        simp only [parents, htTreeLabel, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl; exact hD; exact key.mp hD
      · right; intro u hu
        simp only [parents, htTreeLabel, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl; exact hD; exact fun h => hD (key.mpr h)
    · have hkH : k + 1 < htHeight l.val := hk
      have hidx2 : 2 * idx.val + 1 < 2 ^ (htHeight l.val - 1 - k) := by
        have := idx.isLt; dsimp only at this
        rw [show htHeight l.val - 1 - k = (htHeight l.val - 1 - (k + 1)) + 1 by omega, pow_succ]; omega
      have key : Disclosed sd sw (.inr (.htH l tr ⟨k, by omega⟩ ⟨2 * idx.val, Nat.lt_of_succ_lt hidx2⟩)) ↔
          Disclosed sd sw (.inr (.htH l tr ⟨k, by omega⟩ ⟨2 * idx.val + 1, hidx2⟩)) := by
        simp only [Disclosed]
        constructor
        · rintro (htop | ⟨lf, hs, hx⟩)
          · exact Or.inl ⟨htop.1, (topPublic_pair k idx.val).mp htop.2⟩
          · right; refine ⟨lf, hs, ?_⟩
            have hx' : lf.val / 2 ^ (k + 1) = 2 * idx.val ∨ siblingIdx (lf.val / 2 ^ (k + 1)) = 2 * idx.val := by
              rcases hx with h | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
            rcases (sib_pair_iff idx.val _).mp hx' with h | h
            · exact Or.inl h
            · exact Or.inr ⟨hkH, h⟩
        · rintro (htop | ⟨lf, hs, hx⟩)
          · exact Or.inl ⟨htop.1, (topPublic_pair k idx.val).mpr htop.2⟩
          · right; refine ⟨lf, hs, ?_⟩
            have hx' : lf.val / 2 ^ (k + 1) = 2 * idx.val + 1 ∨ siblingIdx (lf.val / 2 ^ (k + 1)) = 2 * idx.val + 1 := by
              rcases hx with h | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
            rcases (sib_pair_iff idx.val _).mpr hx' with h | h
            · exact Or.inl h
            · exact Or.inr ⟨hkH, h⟩
      by_cases hD : Disclosed sd sw (.inr (.htH l tr ⟨k, by omega⟩ ⟨2 * idx.val, Nat.lt_of_succ_lt hidx2⟩))
      · left; intro u hu
        simp only [parents, htTreeLabel, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl; exact hD; exact key.mp hD
      · right; intro u hu
        simp only [parents, htTreeLabel, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl; exact hD; exact fun h => hD (key.mpr h)
  | _ => exact absurd hs (by simp [MerklePairSite])

theorem merklePairSite_parents_ge_two (s : Site) (hs : MerklePairSite s) : 2 ≤ (parents s).length := by
  cases s with
  | htLeaf l _ lf =>
    rw [parents_length_htLeaf]; unfold htLeafArity; split_ifs
    · have := one_lt_htL l.val; omega
    · exact le_rfl
  | bgsNode => simp
  | bgsMerkle => simp
  | htH => simp
  | _ => exact absurd hs (by simp [MerklePairSite])

open Classical in
theorem merklePairSite_undisclosed_ne_one {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hsw : ∀ w : WotsLeaf, (sw w).isSome → w.leaf.val < htN w.l.val)
    (hnoHC : ¬ BadHalfCasc sd) (s : Site) (hs : MerklePairSite s) :
    ((parents s).filter (fun u => ¬ Disclosed sd sw u)).length ≠ 1 := by
  rcases merklePairSite_all_or_none hsw hnoHC s hs with hall | hnone
  · rw [List.filter_eq_nil_iff.mpr (fun u hu => by simpa using hall u hu)]; simp
  · rw [List.filter_eq_self.mpr (fun u hu => by simpa using hnone u hu)]
    have := merklePairSite_parents_ge_two s hs; omega

end ShrincsGolfCandidate.M167_2832.SecDisclosed
