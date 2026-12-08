import ShrincsGolfCandidate.SparseJoint.Counters
namespace ShrincsGolfCandidate.SparseJoint
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

theorem top_count : prior ws 61=14141216285305 := by decide +kernel
theorem num_ranks : prior ws 61*87945*112646*94753*94753=1257765363967199054041152215430150 := by
  rw [top_count]
theorem encoded_fits {g : Groups} {n : Nat} (h : encodeCounters g=some n) : n<2^110 := by
  unfold encodeCounters at h
  split at h
  next hv =>
    cases h
    change mix (lo g.x) (shapeRank (shape g))<_
    apply Nat.lt_trans (mix_lt (lo_small _) (shape_bounds hv).2.2.2)
    rw [num_ranks];decide
  next => contradiction
theorem all_mids_fit : 61*94753≤2^23 ∧ 57*94753≤2^23 ∧ 52*112646≤2^23 ∧ 47*87945≤2^22 := by decide
theorem no_extra_hash_room : 5024*2400≤4121*2927 ∧ 4121*2927<5024*2401 := by decide
theorem cycle_limit : 2927*200=585400 := by decide

/-- Sufficient integer inequalities for three half-lives using the parent's log(2) bound. -/
theorem unit_exponents :
    3*6931471808≤10*258605*8041 ∧ 3*6931471808≤10*94753*21946 ∧
    3*6931471808≤10*112646*18460 ∧ 3*6931471808≤10*87945*23645 := by decide
/-- Counts of the minimal nonnegative suffix witnesses, from stars and bars. -/
theorem witness_counts :
    64*63*62/6=41664 ∧ 59*58/2=1711 ∧ 53=53 ∧
    141*140*139*138/24=15777195 := by decide
theorem witness_budgets :
    41664*2^(36+131)≤2^(3*61) ∧ 1711*2^(27+131)≤2^(3*57) ∧
    53*2^(18+131)≤2^(3*52) ∧ 2^(8+131)≤2^(3*47) ∧
    (141*140*139*138/24)*2^(256+131)≤2^(3*137) := by decide
theorem failure_arithmetic : 2+5≤(8:Nat) := by decide

end ShrincsGolfCandidate.SparseJoint
