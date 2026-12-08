import ShrincsGolfCandidate.BgsCompact190.Wire
import Init.Data.BitVec.Lemmas
import Init.Omega

namespace ShrincsGolfCandidate.BgsCompact190
set_option maxRecDepth 8192

/-- The three LBU results shifted by the verifier immediately before its only rank guard. -/
def loadedBits (a b c : BitVec 8) : BitVec 64 :=
  ((a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 8)) ||| (c.zeroExtend 64 <<< 16)) >>> 7

theorem loaded_is_slice (a b c : BitVec 8) :
    loadedBits a b c = (((c ++ (b ++ a)).extractLsb' 7 17).zeroExtend 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [loadedBits,BitVec.zeroExtend,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append]
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨ i=39 ∨ i=40 ∨ i=41 ∨ i=42 ∨ i=43 ∨ i=44 ∨ i=45 ∨ i=46 ∨ i=47 ∨ i=48 ∨ i=49 ∨ i=50 ∨ i=51 ∨ i=52 ∨ i=53 ∨ i=54 ∨ i=55 ∨ i=56 ∨ i=57 ∨ i=58 ∨ i=59 ∨ i=60 ∨ i=61 ∨ i=62 ∨ i=63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp (disch := decide) [BitVec.getLsbD_of_ge]

theorem rank_of_three_bytes (x : Short) :
    loadedBits (x.extractLsb' 23824 8) (x.extractLsb' 23832 8) (x.extractLsb' 23840 8) =
      (smallFields.to x).1.zeroExtend 64 := by
  have mid : x.extractLsb' 23832 8 ++ x.extractLsb' 23824 8 = x.extractLsb' 23824 16 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)
  have high : x.extractLsb' 23840 8 ++ x.extractLsb' 23824 16 = x.extractLsb' 23824 24 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)
  have pieces := (congrArg (fun y : BitVec 16 => x.extractLsb' 23840 8 ++ y) mid).trans high
  refine (loaded_is_slice _ _ _).trans ((congrArg (fun y : BitVec 24 => (y.extractLsb' 7 17).zeroExtend 64) pieces).trans ?_)
  change ((x.extractLsb' 23824 24).extractLsb' 7 17).zeroExtend 64 = (x.extractLsb' 23831 17).zeroExtend 64
  apply congrArg (BitVec.zeroExtend 64)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h24 : 7+i<24 := by omega
  simp only [BitVec.getLsbD_extractLsb',hi,h24,decide_true,Bool.true_and,←Nat.add_assoc]

end ShrincsGolfCandidate.BgsCompact190
