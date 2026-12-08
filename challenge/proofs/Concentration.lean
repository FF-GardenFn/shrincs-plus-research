prelude
import Init.Data.Nat.Basic

/- Independent integer cross-multiplications of the concentration constants for
   the (45,16,8) ideal signing history. No probabilistic claim about RV programs. -/
namespace FixedSumCoverage
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

def caps : Nat → Nat
  | 1 => 2^40 | 2 => 28257035616 | 3 => 292122104 | 4 => 2249267 | 5 => 13973
  | 6 => 185 | 7 => 21 | 8 => 9 | 9 => 5 | 10 => 4 | 11 => 3 | 12 | 13 => 2
  | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 => 1 | _ => 0

def B : Nat := 2^45
def fact : Nat → Nat | 0 => 1 | n+1 => (n+1)*fact n
def weight (j : Nat) : Nat := j^8-(j-1)^8
def denom (j : Nat) : Nat := 32^j*fact j
def total : Nat → Nat | 0 => 0 | i+1 => total i + weight (i+1)*caps (i+1)

def largeBin (j : Nat) : Bool := decide
  (weight j*B^180*2^139 ≤ B*(denom j)^180*180*(caps j+1-179)^179)
def smallBin (j : Nat) : Bool := decide
  (weight j*B^(caps j+1)*2^139 ≤ B*(denom j)^(caps j+1)*fact (caps j+1))

def allFrom (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && allFrom f n (i+1)

theorem threshold_cost : total 22 ≤ B := by decide
theorem large_bins : allFrom largeBin 4 2 = true := by decide
theorem small_bins : allFrom smallBin 17 6 = true := by decide
theorem tail_start : 23^8*2^143 ≤ denom 23 := by decide
theorem tail_ratio : 24^8 ≤ 2*23^8 ∧ 2*24^8 ≤ 23^8*32*24 := by decide
theorem clipped_mean_arithmetic : 22*2^4+2 ≤ 2^(143-133) := by decide
theorem density_exponents : 45+128=173 ∧ 173+133-45=261 ∧ 127+127≤261 := by decide

end FixedSumCoverage
#print axioms FixedSumCoverage.threshold_cost
#print axioms FixedSumCoverage.large_bins
#print axioms FixedSumCoverage.small_bins
#print axioms FixedSumCoverage.tail_start
#print axioms FixedSumCoverage.tail_ratio
#print axioms FixedSumCoverage.clipped_mean_arithmetic
#print axioms FixedSumCoverage.density_exponents
