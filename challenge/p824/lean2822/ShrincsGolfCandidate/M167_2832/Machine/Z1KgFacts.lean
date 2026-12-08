-- New file of the 2,822-byte entry (Apache 2.0). Lane MK: the facts about the definition lane's top-tree
-- search (`Scheme.searchPadM` at layer 3) that the key generation proof needs. Each is listed in the lane's
-- NEEDS.md as a duplicate of lane SC's corresponding lemma, should SC export one.
import ShrincsGolfCandidate.M167_2832.Scheme

/-! Layer-3 instances only: the search is read through `l3PadInputs`, a nonzero trial through
`trialIdeal` (two joins), and its spine through `prefixPath`, which is `padPrefixM`'s own function. -/

namespace ShrincsGolfCandidate.M167_2832.Machine.Z1KgFacts

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme

theorem padJoins_three : padJoins 3 = 2 := by decide
theorem padBase_three : padBase 3 = 6 := by decide
theorem padEnabled_three : padEnabled 3 = true := by decide

/-- Spine positions (heights 6, 7, 8 at indices 7, 3, 1) and fixed left siblings (heights 6, 7). -/
def pI0 : Fin (padJoins 3 + 1) := ⟨0, by decide⟩
def pI1 : Fin (padJoins 3 + 1) := ⟨1, by decide⟩
def pI2 : Fin (padJoins 3 + 1) := ⟨2, by decide⟩
def pS0 : Fin (padJoins 3) := ⟨0, by decide⟩
def pS1 : Fin (padJoins 3) := ⟨1, by decide⟩

/-- The top search inputs as `Scheme.buildL3HeapM` reads them from a heap. -/
def l3PadInputs (hp : L3Heap) : PadInputs 3 := PadInputs.ofNodes 3 (fun k j => (hp.level k).getD j 0)

theorem l3PadInputs_left (hp : L3Heap) : (l3PadInputs hp).left = hp.topLeft := rfl
theorem l3PadInputs_base0 (hp : L3Heap) : (l3PadInputs hp).basePath pI0 = (hp.level 6).getD 7 0 := rfl
theorem l3PadInputs_base1 (hp : L3Heap) : (l3PadInputs hp).basePath pI1 = (hp.level 7).getD 3 0 := rfl
theorem l3PadInputs_base2 (hp : L3Heap) : (l3PadInputs hp).basePath pI2 = hp.topRight := rfl
theorem l3PadInputs_sib0 (hp : L3Heap) : (l3PadInputs hp).sibling pS0 = (hp.level 6).getD 6 0 := rfl
theorem l3PadInputs_sib1 (hp : L3Heap) : (l3PadInputs hp).sibling pS1 = (hp.level 7).getD 2 0 := rfl

/-- One nonzero trial's two queries: `P` from the height-6 join, `Y` from the height-7 join. -/
def trialIdeal (d l6 l7 : Node) (t : Nat) : OracleComp HashSpec (BitVec 256 × BitVec 256) := do
  let a1 ← hQuery (wireH 3 0 3 6 l6 (d ^^^ BitVec.ofNat 129 t))
  let a2 ← hQuery (wireH 3 0 1 7 l7 (merkleNodeOf a1))
  pure (a1, a2)

/-- The spine function `padPrefixM 3` returns, written out (definitionally its own). -/
def prefixPath (x : Node) (a1 a2 : BitVec 256) : Fin (padJoins 3 + 1) → Node :=
  fun j => if hj : j.val < 1 + 1 then (if hj' : j.val < 0 + 1 then x else merkleNodeOf a1) else merkleNodeOf a2

theorem prefixPath_0 (x : Node) (a1 a2 : BitVec 256) : prefixPath x a1 a2 pI0 = x := rfl
theorem prefixPath_1 (x : Node) (a1 a2 : BitVec 256) : prefixPath x a1 a2 pI1 = merkleNodeOf a1 := rfl
theorem prefixPath_2 (x : Node) (a1 a2 : BitVec 256) : prefixPath x a1 a2 pI2 = merkleNodeOf a2 := rfl

/-- The three-step prefix at layer 3 is the two joins of one trial. -/
theorem padPrefixM_three (i : PadInputs 3) (t : Nat) :
    padPrefixM 3 0 i t (padJoins 3) (Nat.le_refl _) =
      trialIdeal (i.basePath pI0) (i.sibling pS0) (i.sibling pS1) t >>= fun p =>
        pure (prefixPath (i.basePath pI0 ^^^ BitVec.ofNat 129 t) p.1 p.2) := by
  show padPrefixM 3 0 i t 2 (by decide) = _
  first
    | (simp only [padPrefixM, trialIdeal, bind_assoc, pure_bind]; rfl)
    | (unfold padPrefixM; dsimp only; unfold padPrefixM; dsimp only; unfold padPrefixM; dsimp only
       simp only [trialIdeal, bind_assoc, pure_bind]; rfl)
    | rfl

/-- The agreement test on a spine reads its top entry modulo 161. -/
theorem padAgrees_iff (i : PadInputs 3) (path : Fin (padJoins 3 + 1) → Node) :
    padAgrees 3 i path = true ↔ (path pI2).toNat % 161 = i.left.toNat % 161 := by
  unfold padAgrees
  rw [beq_iff_eq]
  exact Iff.rfl

/-- Variable-fuel equations (duplicates of SC's `padNonzeroM_zero_eq` / `_succ_eq` at layer 3). -/
theorem padNonzeroM_zero3 (i : PadInputs 3) (t : Nat) : padNonzeroM 3 0 i 0 t = pure .exhausted := rfl

theorem padNonzeroM_succ3 (i : PadInputs 3) (n t : Nat) :
    padNonzeroM 3 0 i (n + 1) t =
      trialIdeal (i.basePath pI0) (i.sibling pS0) (i.sibling pS1) t >>= fun p =>
        if (merkleNodeOf p.2).toNat % 161 = i.left.toNat % 161 then
          pure (PadResult.found ⟨t, prefixPath (i.basePath pI0 ^^^ BitVec.ofNat 129 t) p.1 p.2⟩)
        else padNonzeroM 3 0 i n (t + 1) := by
  show (padPrefixM 3 0 i t (padJoins 3) (Nat.le_refl _) >>= fun path =>
      if padAgrees 3 i path then
        (pure (PadResult.found (PadSpine.mk t path)) : OracleComp HashSpec (PadResult (PadSpine 3)))
      else padNonzeroM 3 0 i n (t + 1)) = _
  rw [padPrefixM_three, bind_assoc]
  apply congrArg (Bind.bind _)
  funext p
  rw [pure_bind]
  by_cases h : (merkleNodeOf p.2).toNat % 161 = i.left.toNat % 161
  · rw [if_pos ((padAgrees_iff i (prefixPath (i.basePath pI0 ^^^ BitVec.ofNat 129 t) p.1 p.2)).mpr h),
      if_pos h]
  · rw [if_neg (fun h' => h ((padAgrees_iff i (prefixPath (i.basePath pI0 ^^^ BitVec.ofNat 129 t) p.1 p.2)).mp h')),
      if_neg h]

/-- The whole search at layer 3: the free baseline test, then tweaks `1 .. 32767`. -/
theorem searchPadM_eq3 (i : PadInputs 3) :
    searchPadM 3 0 i =
      if (i.basePath pI2).toNat % 161 = i.left.toNat % 161 then pure (PadResult.found ⟨0, i.basePath⟩)
      else padNonzeroM 3 0 i (PAD_TRIALS - 1) 1 := by
  unfold searchPadM
  by_cases h : (i.basePath pI2).toNat % 161 = i.left.toNat % 161
  · rw [if_pos ((padAgrees_iff i i.basePath).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((padAgrees_iff i i.basePath).mp h')), if_neg h]

/-- `padNonzeroM 3 0` read through its inputs: interval label `d`, the two fixed left siblings, and the
    wanted residue. The machine's trial loop is proved against this form (`padNonzeroM_eq_top`). -/
def topNonzeroM (d l6 l7 : Node) (wanted : Nat) :
    Nat → Nat → OracleComp HashSpec (PadResult (PadSpine 3))
  | 0, _ => pure .exhausted
  | fuel + 1, t => trialIdeal d l6 l7 t >>= fun p =>
      if (merkleNodeOf p.2).toNat % 161 = wanted then
        pure (PadResult.found ⟨t, prefixPath (d ^^^ BitVec.ofNat 129 t) p.1 p.2⟩)
      else topNonzeroM d l6 l7 wanted fuel (t + 1)

theorem topNonzeroM_zero (d l6 l7 : Node) (wanted t : Nat) :
    topNonzeroM d l6 l7 wanted 0 t = pure .exhausted := by
  rw [topNonzeroM]

theorem topNonzeroM_succ (d l6 l7 : Node) (wanted n t : Nat) :
    topNonzeroM d l6 l7 wanted (n + 1) t =
      trialIdeal d l6 l7 t >>= fun p =>
        if (merkleNodeOf p.2).toNat % 161 = wanted then
          pure (PadResult.found ⟨t, prefixPath (d ^^^ BitVec.ofNat 129 t) p.1 p.2⟩)
        else topNonzeroM d l6 l7 wanted n (t + 1) := by
  rw [topNonzeroM]

theorem padNonzeroM_eq_top (i : PadInputs 3) : ∀ fuel t,
    padNonzeroM 3 0 i fuel t =
      topNonzeroM (i.basePath pI0) (i.sibling pS0) (i.sibling pS1) (i.left.toNat % 161) fuel t
  | 0, t => by rw [padNonzeroM_zero3, topNonzeroM_zero]
  | n + 1, t => by rw [padNonzeroM_succ3, topNonzeroM_succ, padNonzeroM_eq_top i n (t + 1)]

/-- The search on a heap: the free test of the ordinary halves, then tweaks `1 .. 32767`. -/
theorem searchPadM_l3 (hp : L3Heap) :
    searchPadM 3 0 (l3PadInputs hp) =
      if hp.topRight.toNat % 161 = hp.topLeft.toNat % 161 then
        pure (PadResult.found ⟨0, (l3PadInputs hp).basePath⟩)
      else topNonzeroM ((hp.level 6).getD 7 0) ((hp.level 6).getD 6 0) ((hp.level 7).getD 2 0)
        (hp.topLeft.toNat % 161) (PAD_TRIALS - 1) 1 := by
  rw [searchPadM_eq3, padNonzeroM_eq_top]
  rfl

/-- Spine reads of a found trial (`.found ⟨t, prefixPath x a1 a2⟩`), stated on the constructor. -/
theorem spine_path0 (t : Nat) (x : Node) (a1 a2 : BitVec 256) :
    (PadSpine.mk t (prefixPath x a1 a2) : PadSpine 3).path pI0 = x := rfl
theorem spine_path1 (t : Nat) (x : Node) (a1 a2 : BitVec 256) :
    (PadSpine.mk t (prefixPath x a1 a2) : PadSpine 3).path pI1 = merkleNodeOf a1 := rfl
theorem spine_path2 (t : Nat) (x : Node) (a1 a2 : BitVec 256) :
    (PadSpine.mk t (prefixPath x a1 a2) : PadSpine 3).path pI2 = merkleNodeOf a2 := rfl

end ShrincsGolfCandidate.M167_2832.Machine.Z1KgFacts
