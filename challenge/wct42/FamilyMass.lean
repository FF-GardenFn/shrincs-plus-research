import ShrincsGolfCandidate.CounterRank.SignGood
import ShrincsGolfCandidate.CounterRank.TailNumbers
import ShrincsGolfCandidate.Wct5.Budgets
namespace ShrincsGolfCandidate.CounterRank
open ShrincsGolf ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Codebook ShrincsGolfCandidate.Wct5.Budgets
open scoped ENNReal

/-- Integer power proof → scaled finite random-oracle failure mass. Keeping the powers
symbolic matters: normalization of a 49-millionth power is neither needed nor feasible. -/
theorem scale_mass42 {n d k m pop : Nat} (hd : 0<d) (hi : pop+132≤k) (cert : PowerClaim n d k m) :
    (2 : ENNReal)^pop*((n : ENNReal)/d)^m ≤ 1/2^132 := by
  have hpos : (0:ℝ)<d := by exact_mod_cast hd
  have small : (2:Nat)^(pop+132)*n^m ≤ d^m :=
    (Nat.mul_le_mul_right (n^m) (Nat.pow_le_pow_right (by decide : 0<2) hi)).trans cert
  have cast : (2:ℝ)^(pop+132)*(n:ℝ)^m ≤ (d:ℝ)^m := by exact_mod_cast small
  have real : (2:ℝ)^pop*((n:ℝ)/d)^m ≤ 1/2^132 := by
    rw [div_pow,←mul_div_assoc,div_le_div_iff₀ (pow_pos hpos m) (by positivity)]
    rw [pow_add] at cast
    simpa only [one_mul,mul_assoc,mul_left_comm,mul_comm] using cast
  have lift := ENNReal.ofReal_le_ofReal real
  simpa only [ENNReal.ofReal_mul (by positivity : (0:ℝ)≤2^pop),
    ENNReal.ofReal_pow (by positivity : (0:ℝ)≤2),
    ENNReal.ofReal_pow (by positivity : (0:ℝ)≤(n:ℝ)/d), ENNReal.ofReal_div_of_pos hpos,
    ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ)<2^132),
    ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat,ENNReal.ofReal_one] using lift

theorem fts_mass42 : (2:ENNReal)^256*failMass decodeHMsg^ftsCap ≤ 1/2^132 := by
  rw [failMass_decodeHMsg]
  have hd : (ftsD : ENNReal)=(2 : ENNReal)^99 := by
    change ((2^99 : Nat) : ENNReal)=_; rw [Nat.cast_pow,Nat.cast_ofNat]
  rw [←hd]
  exact @scale_mass42 ftsN ftsD 417 ftsCap 256 (by decide) (by decide) family0_tail

theorem ht_mass42 (l : Fin 5) :
    (htRemPosBound l.val : ENNReal)*failMass decodeWots^(htCap l.val) ≤ 1/2^132 := by
  rw [failMass_decodeWots]
  have hd : (htD : ENNReal)=(2 : ENNReal)^128 := by
    change ((2^128 : Nat) : ENNReal)=_; rw [Nat.cast_pow,Nat.cast_ofNat]
  rw [←hd]
  fin_cases l
  all_goals simp only [htRemPosBound,Nat.cast_pow,Nat.cast_ofNat]
  · exact @scale_mass42 htN htD 184 (htCap 0) 42 (by decide) (by decide) family1_tail
  · exact @scale_mass42 htN htD 184 (htCap 1) 33 (by decide) (by decide) family2_tail
  · exact @scale_mass42 htN htD 161 (htCap 2) 24 (by decide) (by decide) family3_tail
  · exact @scale_mass42 htN htD 161 (htCap 3) 16 (by decide) (by decide) family4_tail
  · exact @scale_mass42 htN htD 161 (htCap 4) 8 (by decide) (by decide) family5_tail
end ShrincsGolfCandidate.CounterRank
