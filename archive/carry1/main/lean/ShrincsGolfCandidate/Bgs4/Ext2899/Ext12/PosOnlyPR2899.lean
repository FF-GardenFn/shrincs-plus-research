import ShrincsGolfCandidate.Bgs4.Scheme

/-!
# EXT-12 · `PosOnlyPR2899`: path rejection depends only on the position (`9L5-2883` Butterfly `Scheme`)

Derived from the accepted 2,881-byte leader's file (organizer repository, Apache License 2.0). Carry1 change: the
hypertree searches aim at the target digits of `auth[3][8]`; `pathOK` runs the signer's loop with the CANONICAL
targets `canonTgt h skSeed pos` (a function of the oracle, the key and the position), which the table-based signer
uses under `TopCanon` (`layerTgt_canon`), so the verdict still depends on the digest only through its position.

EXT-6's signer (`Scheme.signTryLoop`) accepts an `H_msg` trial `R_i` iff `decodeHMsg` accepts its answer (the 40-bit
gate, the two rank words and the position range) **and** `signHtLoop skSeed D_LAYERS gd.pos.toNat children …` succeeds,
where `children` is the first component of `bgsSignFtsM skSeed gd`.  The body (`uIdx`, `leaves`, `ranks`) enters
`bgsSignFtsM` only through which owner/leaf is *opened* (the saved signature nodes), never through the forest root.

For every deterministic hash function `h` (the ideal random oracle, fixed):

* `ftsChildren_pos_only` : `(evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1` depends only on `gd.pos`;
* `pathOK_pos_only`      : the path-rejection verdict `pathOK h skSeed gd` depends only on `gd.pos`;
* `signTryLoop_reject` / `signTryLoop_accept` : the signer's trial loop rejects exactly the decoded digests with
  `pathOK = false` (and moves to `R_{i+1}`), and returns the trial `R_i` otherwise.

So for a fixed key and oracle the set of surviving positions `S(h, sk) = {pos | pathOK}` is well defined, and the
rejection event is a function of the position alone: the decoded digest of an accepted trial is a uniform `GoodDigest`
(EXT-9 `coverageDensity_eq_factor` / `sum_decodeHMsg_eq`, the 40-bit gate included) conditioned on a position-only
event, i.e. uniform on `S × Body` (EXT-4 `PathRejection.retry_some` / `retry_some_eq_of_eq`).

The one non-trivial step: when the opened leaf saves an intermediate guard node, the guard chain is split as
`chain(0, cap − v) ; chain(cap − v, v)`; this equals the unsplit `chain(0, cap)` (`bgsGuardChainM_add`) **because the
saved digit satisfies `v ≤ cap`** (`d180Unrank_cap`).  No `sorry`, `admit`, `native_decide` or `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.PosOnly

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme

variable (h : Hash)

/-- An optional codeword whose digits respect the caps. -/
def ValidCw (cw : Option BgsDigits) : Prop := ∀ d, cw = some d → ∀ j : Fin 6, (d j).val ≤ bgsCap j.val

theorem validCw_none : ValidCw none := fun _ hd => by cases hd

theorem validCw_some {d : BgsDigits} (hd : ∀ j : Fin 6, (d j).val ≤ bgsCap j.val) : ValidCw (some d) := by
  intro d' h'; cases h'; exact hd

/-! ### 1. Guard chains with an optional save -/

theorem guard_fst (pos layer owner depth nodeIdx cap : Nat) (saveE : Option Nat) (nd : Node)
    (hv : ∀ v, saveE = some v → v ≤ cap) :
    (evalWithAnswerFn h (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd)).1 =
      evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx 0 cap nd) := by
  cases saveE with
  | none => simp [bgsGuardWithSave]
  | some v =>
    have hvc := hv v rfl
    have hadd := congrArg (evalWithAnswerFn h)
      (bgsGuardChainM_add pos layer owner depth nodeIdx (cap - v) v 0 nd)
    rw [evalWithAnswerFn_bind, Nat.zero_add, Nat.sub_add_cancel hvc] at hadd
    simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    exact hadd

theorem guard_fst' {pos layer owner depth nodeIdx cap : Nat} {saveE : Option Nat} {nd : Node}
    {p : Node × Option Node}
    (hp : evalWithAnswerFn h (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd) = p)
    (hv : ∀ v, saveE = some v → v ≤ cap) :
    p.1 = evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx 0 cap nd) := by
  rw [← hp]; exact guard_fst h pos layer owner depth nodeIdx cap saveE nd hv

/-! ### 2. Leaves and edge merges: closed forms of the node component -/

/-- The node a leaf contributes (independent of what is opened). -/
def leafK (pos layer owner leaf : Nat) (rNext : Option (List (BitVec 256))) (sd : Node) : Node :=
  match rNext with
  | none => evalWithAnswerFn h (bgsGuardChainM pos layer owner BGS_L leaf 0 (bgsCap BGS_L) sd)
  | some rs => chainNodeOf (h (wireBgsLeaf pos 0 layer owner leaf
      (evalWithAnswerFn h (bgsGuardChainM pos layer owner BGS_L leaf 0 (bgsCap BGS_L) sd))
      (some (merkleNodeOf (rs.getD (leaf + 32 * (owner % 4)) 0)))))

theorem leaf_fst (pos layer owner leaf : Nat) (rNext : Option (List (BitVec 256)))
    (tl : Option Nat) (cw : Option BgsDigits) (hcw : ValidCw cw) (sd : Node) :
    (evalWithAnswerFn h (bgsLeafOneM pos layer owner leaf rNext tl cw sd)).1 =
      leafK h pos layer owner leaf rNext sd := by
  unfold bgsLeafOneM
  simp only [evalWithAnswerFn_bind]
  rw [guard_fst h pos layer owner BGS_L leaf (bgsCap BGS_L) _ sd ?hv]
  · cases rNext <;> simp only [leafK, evalWithAnswerFn_bind, evalWithAnswerFn_pure, evalWithAnswerFn_hQuery]
  · intro v hv
    rcases tl with _ | t <;> rcases cw with _ | d
    · exact absurd hv (by simp)
    · exact absurd hv (by simp)
    · exact absurd hv (by simp)
    · simp only at hv
      split_ifs at hv with ht
      simp only [Option.some.injEq] at hv
      subst hv
      exact hcw d rfl ⟨5, by decide⟩

/-- The raw answer an edge merge returns (independent of what is opened). -/
def mergeK (pos layer owner hh base : Nat) (left right : Node) : BitVec 256 :=
  h (wireBgsNode pos 0 layer owner (BGS_L - 1 - hh) base
    (evalWithAnswerFn h (bgsGuardChainM pos layer owner (BGS_L - 1 - hh) (2 * base) 0 (bgsCap (BGS_L - 1 - hh)) left))
    (evalWithAnswerFn h
      (bgsGuardChainM pos layer owner (BGS_L - 1 - hh) (2 * base + 1) 0 (bgsCap (BGS_L - 1 - hh)) right)))

theorem merge_fst (pos layer owner hh base : Nat) (tl : Option Nat) (cw : Option BgsDigits) (hcw : ValidCw cw)
    (left right : Node) (svL svR : List Node) :
    (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner hh base tl cw left right svL svR)).1 =
      mergeK h pos layer owner hh base left right := by
  unfold bgsMergeEdgeM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  rw [guard_fst h pos layer owner (BGS_L - 1 - hh) (2 * base) (bgsCap (BGS_L - 1 - hh)) _ left ?hvL,
    guard_fst h pos layer owner (BGS_L - 1 - hh) (2 * base + 1) (bgsCap (BGS_L - 1 - hh)) _ right ?hvR]
  · rcases tl with _ | t
    · simp [mergeK]
    · simp only
      split_ifs <;> simp [mergeK]
  all_goals
    intro v hv
    rcases tl with _ | t <;> rcases cw with _ | d
    · exact absurd hv (by simp)
    · exact absurd hv (by simp)
    · exact absurd hv (by simp)
    · simp only at hv
      split_ifs at hv with hj hb
      simp only [Option.some.injEq] at hv
      subst hv
      exact hcw d rfl ⟨_, hj⟩

/-! ### 3. Owner subtrees, owner trees and layers: the root component is independent of the opening -/

theorem sub_fst (skSeed : BitVec 128) (pos layer owner : Nat) (rNext : Option (List (BitVec 256))) :
    ∀ (k base : Nat) (tl : Option Nat) (cw : Option BgsDigits), ValidCw cw →
      (evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext tl cw k base)).1 =
        (evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext none none k base)).1 := by
  intro k
  induction k with
  | zero =>
    intro base tl cw hcw
    simp only [bgsOwnerSubtreeM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    rw [merge_fst h pos layer owner 0 base tl cw hcw, merge_fst h pos layer owner 0 base none none validCw_none,
      leaf_fst h pos layer owner (2 * base) rNext tl cw hcw,
      leaf_fst h pos layer owner (2 * base + 1) rNext tl cw hcw,
      leaf_fst h pos layer owner (2 * base) rNext none none validCw_none,
      leaf_fst h pos layer owner (2 * base + 1) rNext none none validCw_none]
  | succ k ih =>
    intro base tl cw hcw
    simp only [bgsOwnerSubtreeM, evalWithAnswerFn_bind]
    rw [merge_fst h pos layer owner (k + 1) base tl cw hcw,
      merge_fst h pos layer owner (k + 1) base none none validCw_none,
      ih (2 * base) tl cw hcw, ih (2 * base + 1) tl cw hcw]

theorem build_fst (skSeed : BitVec 128) (pos layer : Nat) (rNext : Option (List (BitVec 256)))
    (oo1 oo2 tl1 tl2 : Nat) (cw1 cw2 : BgsDigits)
    (h1 : ∀ j : Fin 6, (cw1 j).val ≤ bgsCap j.val) (h2 : ∀ j : Fin 6, (cw2 j).val ≤ bgsCap j.val)
    (nOwners : Nat) :
    ∀ (rem : Nat) (roots : List (BitVec 256)) (s1 s2 : List Node),
      (evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed pos layer rNext oo1 tl1 cw1 nOwners rem roots s1)).1 =
        (evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed pos layer rNext oo2 tl2 cw2 nOwners rem roots s2)).1 := by
  intro rem
  induction rem with
  | zero => intro roots s1 s2; simp [bgsBuildLayerOwnersM]
  | succ rem ih =>
    intro roots s1 s2
    simp only [bgsBuildLayerOwnersM, evalWithAnswerFn_bind]
    have hv1 : ValidCw (if nOwners - (rem + 1) = oo1 then some cw1 else none) := by
      split_ifs
      · exact validCw_some h1
      · exact validCw_none
    have hv2 : ValidCw (if nOwners - (rem + 1) = oo2 then some cw2 else none) := by
      split_ifs
      · exact validCw_some h2
      · exact validCw_none
    unfold bgsOwnerTreeM
    rw [sub_fst h skSeed pos layer (nOwners - (rem + 1)) rNext 4 0 _ _ hv1,
      ← sub_fst h skSeed pos layer (nOwners - (rem + 1)) rNext 4 0 _ _ hv2]
    exact ih _ _ _

theorem layerCw_cap (gd : GoodDigest) (s : Nat) (j : Fin 6) : (layerCw gd s j).val ≤ bgsCap j.val := by
  unfold layerCw
  split_ifs
  · exact d180Unrank_cap _ j
  · exact d180Unrank_cap _ j

theorem layers_fst (skSeed : BitVec 128) (gd1 gd2 : GoodDigest) (hp : gd1.pos = gd2.pos) :
    ∀ (rem : Nat) (rNext : Option (List (BitVec 256))) (s1 s2 : List Node),
      (evalWithAnswerFn h (bgsSignLayersM skSeed gd1 rem rNext s1)).1 =
        (evalWithAnswerFn h (bgsSignLayersM skSeed gd2 rem rNext s2)).1 := by
  intro rem
  induction rem with
  | zero => intro rNext s1 s2; simp [bgsSignLayersM]
  | succ rem ih =>
    intro rNext s1 s2
    simp only [bgsSignLayersM, evalWithAnswerFn_bind]
    rw [hp, build_fst h skSeed gd2.pos.toNat rem rNext _ _ _ _ _ _ (layerCw_cap gd1 rem) (layerCw_cap gd2 rem)
      (bgsLayerOwners rem) (bgsLayerOwners rem) [] [] []]
    exact ih _ _ _

theorem merkle_fst (pos : Nat) :
    ∀ (rem hgt idx1 idx2 : Nat) (cur : List (BitVec 256)) (a1 a2 : List Node),
      (evalWithAnswerFn h (bgsMerkleReduceM pos rem hgt idx1 cur a1)).1 =
        (evalWithAnswerFn h (bgsMerkleReduceM pos rem hgt idx2 cur a2)).1 := by
  intro rem
  induction rem with
  | zero => intro hgt idx1 idx2 cur a1 a2; simp [bgsMerkleReduceM]
  | succ rem ih =>
    intro hgt idx1 idx2 cur a1 a2
    simp only [bgsMerkleReduceM, evalWithAnswerFn_bind]
    exact ih _ _ _ _ _ _

/-! ### 4. The forest root and the path-rejection verdict -/

/-- **The forest-root children handed to layer 0's `H_wots` depend only on the position.** -/
theorem ftsChildren_pos_only (skSeed : BitVec 128) (gd1 gd2 : GoodDigest) (hp : gd1.pos = gd2.pos) :
    (evalWithAnswerFn h (bgsSignFtsM skSeed gd1)).1 = (evalWithAnswerFn h (bgsSignFtsM skSeed gd2)).1 := by
  simp only [bgsSignFtsM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rw [layers_fst h skSeed gd1 gd2 hp BGS_R none [] [], hp,
    merkle_fst h gd2.pos.toNat (BGS_U - 1) 0 gd1.uIdx.val gd2.uIdx.val _ [] []]

/-- The signer's path-rejection verdict for a decoded digest (`true` = the hypertree path passes). -/
def pathOK (skSeed : BitVec 128) (gd : GoodDigest) : Bool :=
  (evalWithAnswerFn h (signHtLoop skSeed (canonTgt h skSeed gd.pos.toNat) D_LAYERS gd.pos.toNat
    (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1 [] [] [] [])).isSome

/-- **Correction 4.**  Path rejection depends on the digest only through its position. -/
theorem pathOK_pos_only (skSeed : BitVec 128) (gd1 gd2 : GoodDigest) (hp : gd1.pos = gd2.pos) :
    pathOK h skSeed gd1 = pathOK h skSeed gd2 := by
  unfold pathOK
  rw [ftsChildren_pos_only h skSeed gd1 gd2 hp, hp]

/-- The trial loop rejects a decoded digest exactly when `pathOK` is `false`, and moves on to `R_{i+1}`. -/
theorem signTryLoop_reject (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (htbl : TopCanon h skSeed tbl)
    (r0 : RVal) (msg : Message) (fuel i : Nat) (gd : GoodDigest)
    (hdec : decodeHMsgT tbl (h (wireHMsg (rAt r0 i) msg)) = some gd) (hrej : pathOK h skSeed gd = false) :
    evalWithAnswerFn h (signTryLoop skSeed tbl r0 msg (fuel + 1) i) =
      evalWithAnswerFn h (signTryLoop skSeed tbl r0 msg fuel (i + 1)) := by
  simp only [signTryLoop, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hdec]
  rw [evalWithAnswerFn_signHtLoopG_gd h skSeed tbl htbl _ gd, layerTgt_canon htbl gd.pos.isLt]
  split
  · rfl
  · rename_i _ res heq
    unfold pathOK at hrej
    rw [heq] at hrej
    simp at hrej

/-- …and returns trial `R_i` when `pathOK` is `true`. -/
theorem signTryLoop_accept (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (htbl : TopCanon h skSeed tbl)
    (r0 : RVal) (msg : Message) (fuel i : Nat) (gd : GoodDigest)
    (hdec : decodeHMsgT tbl (h (wireHMsg (rAt r0 i) msg)) = some gd) (hacc : pathOK h skSeed gd = true) :
    (evalWithAnswerFn h (signTryLoop skSeed tbl r0 msg (fuel + 1) i)).map (·.1) = some (rAt r0 i) := by
  simp only [signTryLoop, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hdec]
  rw [evalWithAnswerFn_signHtLoopG_gd h skSeed tbl htbl _ gd, layerTgt_canon htbl gd.pos.isLt]
  split
  · rename_i heq
    unfold pathOK at hacc
    rw [heq] at hacc
    simp at hacc
  · simp

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.PosOnly
