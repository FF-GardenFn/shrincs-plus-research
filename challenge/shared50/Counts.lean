import Init.Omega
namespace ShrincsGolfCandidate.Shared50
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def bin (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => bin n k * (n-k) / (k+1)

def boxed (d w v : Nat) : Int :=
  if d=0 then (if v=0 then 1 else 0)
  else ((List.range (v/w+1)).map fun i =>
    let n : Int := (bin d i * bin (v-i*w+d-1) (d-1) : Nat)
    if i%2=0 then n else -n).sum

/-- Inclusion/exclusion for zero or one digit equal to w-2 (independent of the Python DP). -/
def countIE (d w v : Nat) : Int :=
  boxed d w v + ((List.range (v/(w-2)+1)).map fun j =>
    if j<2 then 0 else
      let vj : Int := ((j-1)*bin d j : Nat) * boxed (d-j) w (v-j*(w-2))
      if j%2=0 then -vj else vj).sum

def valid0 : Nat := 3576779703567398708934991308155425
def valid2 : Nat := 3248604555607524564820468934921955
def valid3 : Nat := 3305254072270103251735460963374380

theorem counts_agree :
    countIE 20 67 512=valid0 ∧ countIE 22 43 400=valid2 ∧ countIE 22 43 401=valid3 := by decide +kernel

def exponentOK (n r : Nat) := 30*6931471808*2^136 ≤ 496*n*r*10^10
theorem prefix_tail_numbers :
    exponentOK valid0 1021063 ∧ exponentOK valid2 1124211 ∧ exponentOK valid3 1104943 := by
  unfold exponentOK; decide +kernel

end ShrincsGolfCandidate.Shared50
