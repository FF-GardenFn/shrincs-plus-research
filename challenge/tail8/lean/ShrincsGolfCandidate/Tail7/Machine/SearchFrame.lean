import ShrincsGolfCandidate.Tail7.Machine.SearchStmt

/-!
# Tail7 `match_search`: frame helpers for callers (package M-search)

Light (imports only the statement): turns the `MemEqOutside matchSearchMem` of `MatchSearchSpec`'s Post into
the frames the callers compose with, in particular `HighMemEqOutside (htBuildL3CacheMem sp)`, the frame of
`htBuildL3CacheGen_spec`.
-/

namespace ShrincsGolfCandidate.Tail7.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BuildTree
open ShrincsGolfCandidate.Bgs4.Machine.BuildL3Cache

/-- Widen the frame of `match_search` to any list of ranges covering `matchSearchMem`. -/
theorem MemEqOutside.of_matchSearch {s t : MachineState} {ranges : List (Nat × Nat)}
    (h : MemEqOutside matchSearchMem s t)
    (hsub : ∀ r₁ ∈ matchSearchMem, ∃ r₂ ∈ ranges, r₂.1 ≤ r₁.1 ∧ r₁.2 ≤ r₂.2) :
    MemEqOutside ranges s t := fun a ha => h a (fun r₁ hr₁ => by
  obtain ⟨r₂, hr₂, h1, h2⟩ := hsub r₁ hr₁
  have := ha r₂ hr₂
  omega)

/-- Every range of `matchSearchMem` lies inside `htBuildL3CacheMem sp` (the frame of the cache build). -/
theorem matchSearchMem_sub_htBuildL3CacheMem (sp : Word) :
    ∀ r₁ ∈ matchSearchMem, ∃ r₂ ∈ htBuildL3CacheMem sp, r₂.1 ≤ r₁.1 ∧ r₁.2 ≤ r₂.2 := by
  intro r₁ hr₁
  simp only [matchSearchMem, List.mem_cons, List.not_mem_nil, or_false] at hr₁
  rcases hr₁ with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0x1000, 0x11c0), by simp [htBuildL3CacheMem, htBuildTreeMem], by decide, by decide⟩
  · exact ⟨(0x1200, 0x1220), by simp [htBuildL3CacheMem, htBuildTreeMem], by decide, by decide⟩
  · exact ⟨(0x80000, 0x88000), by simp [htBuildL3CacheMem], by decide, by decide⟩
  · exact ⟨(0x80000, 0x88000), by simp [htBuildL3CacheMem], by decide, by decide⟩
  · exact ⟨(0x80000, 0x88000), by simp [htBuildL3CacheMem], by decide, by decide⟩

/-- `match_search`'s frame as the cache build's frame, ready for `HighMemEqOutside.trans`. -/
theorem highMemEqOutside_of_matchSearch {s t : MachineState} (sp : Word)
    (h : MemEqOutside matchSearchMem s t) : HighMemEqOutside (htBuildL3CacheMem sp) s t :=
  HighMemEqOutside.of_memEqOutside (MemEqOutside.of_matchSearch h (matchSearchMem_sub_htBuildL3CacheMem sp))

end ShrincsGolfCandidate.Tail7.Machine
