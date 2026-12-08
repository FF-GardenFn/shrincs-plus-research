import ShrincsGolfCandidate.Tail7.Machine.Search
import ShrincsGolfCandidate.Tail7.Machine.SearchFrame

/-! Axiom check of package M-search (scratch; not imported by anything). -/

open ShrincsGolfCandidate.Tail7.Machine

#print axioms matchSearch_spec
#print axioms ms_loop
#print axioms ms_l3CacheAt_setSpine
#print axioms msTest_eq_zero_iff
#print axioms ms_hashInput_wireH
#print axioms msSetup_spec
#print axioms msBlkF_spec
#print axioms highMemEqOutside_of_matchSearch

example : MatchSearchSpec := matchSearch_spec
