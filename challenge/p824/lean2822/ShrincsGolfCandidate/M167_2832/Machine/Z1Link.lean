-- New file of the 2,822-byte entry (Apache 2.0), lane IM (SPEC z1 section 8).
import ShrincsGolfCandidate.M167_2832.Params

/-! The z1 linker: an image is the live word list with some words replaced at OLD word indices
    `(pc - 0x1000) / 4`, then a tail appended at the old end. Code only; no proofs import this. -/
namespace ShrincsGolfCandidate.M167_2832.Machine.Z1Link

/-- Replace each listed old word index by its new word, in list order. -/
def applyPatch (code : List (BitVec 32)) : List (Nat × BitVec 32) → List (BitVec 32)
  | [] => code
  | (i, w) :: ps => applyPatch (code.set i w) ps

/-- `linkZ1 old patch tail`: replace exactly the patched indices, then append the tail. -/
def linkZ1 (old : List (BitVec 32)) (patch : List (Nat × BitVec 32)) (tail : List (BitVec 32)) :
    List (BitVec 32) :=
  applyPatch old patch ++ tail

/-- A patch list is admissible for an image of `n` old words: indices distinct and below `n`. -/
def PatchOk (n : Nat) (patch : List (Nat × BitVec 32)) : Bool :=
  decide ((patch.map Prod.fst).Nodup) && patch.all (fun p => decide (p.1 < n))

theorem applyPatch_length (code : List (BitVec 32)) :
    ∀ patch, (applyPatch code patch).length = code.length := by
  intro patch
  induction patch generalizing code with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨i, w⟩ := p
    simp only [applyPatch, ih, List.length_set]

theorem linkZ1_length (old : List (BitVec 32)) (patch : List (Nat × BitVec 32)) (tail : List (BitVec 32)) :
    (linkZ1 old patch tail).length = old.length + tail.length := by
  rw [linkZ1, List.length_append, applyPatch_length]

end ShrincsGolfCandidate.M167_2832.Machine.Z1Link
