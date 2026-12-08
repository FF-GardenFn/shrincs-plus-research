import ShrincsGolfCandidate.Bgs4.Scheme

/-! Pipeline check for the Tail7 overlay, and the fact that moved the search handle:
the pair-index field of a PRF frame is 5 bits wide, so counters 32 and 0 are the same query. -/

namespace ShrincsGolfCandidate.Tail7.Smoke

open ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Wire ShrincsGolfCandidate.Bgs4.Scheme

#check @buildL3CacheM
#check @wireH
#print axioms buildL3CacheM

theorem packHdr0_pair32 (tag kind layer idx1 step hiMask : Nat) :
    packHdr0 tag kind layer idx1 32 step hiMask = packHdr0 tag kind layer idx1 0 step hiMask := by
  simp [packHdr0]

end ShrincsGolfCandidate.Tail7.Smoke
