import AlphabetCount
import VectorFiber
namespace ShrincsGolfCandidate.Enum15.Language
open ShrincsGolfCandidate.Enum15
set_option maxRecDepth 8192

abbrev nEarly : Nat := 3322680921384263066808867597085975
abbrev nLate : Nat := 3361878186677697584292042842708536

theorem early_count : count 65 20 524 1 = nEarly := by
  rw [count_eq_digit (2^192) 65 20 524 1 (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem late_count : count 43 22 402 1 = nLate := by
  rw [count_eq_digit (2^192) 43 22 402 1 (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

/-- The admission gate uses the exact integer parameter committed in the RV image. -/
def candidateDigits (w n s limit : Nat) (t : Carry) (q : Answer) :=
  (select limit t q).bind (unrank w n s 1)

def earlyVectorFiber (v : List Nat) (hv : Legal 65 20 524 1 v) (t : Carry) :
    Iso (High × Fin 489) {q : Answer // candidateDigits 65 20 524 nEarly t q=some v} := by
  unfold candidateDigits
  rw [← early_count]
  exact vectorFiber v hv (by rw [early_count];decide) t

def lateVectorFiber (v : List Nat) (hv : Legal 43 22 402 1 v) (t : Carry) :
    Iso (High × Fin 489) {q : Answer // candidateDigits 43 22 402 nLate t q=some v} := by
  unfold candidateDigits
  rw [← late_count]
  exact vectorFiber v hv (by rw [late_count];decide) t

end ShrincsGolfCandidate.Enum15.Language
