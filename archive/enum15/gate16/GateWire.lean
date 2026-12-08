import Init.Data.BitVec.Lemmas
import Init.Omega
namespace ShrincsGolfCandidate.Enum15.Full.Gate16
abbrev Parts := BitVec 107 × BitVec 16 × BitVec 23005
def chop (x : BitVec 23128) : Parts :=
  let z := x.extractLsb' 0 23021
  (x.extractLsb' 23021 107, z.extractLsb' 23005 16, z.extractLsb' 0 23005)
def whole (p : Parts) : BitVec 23128 := p.1 ++ (p.2.1 ++ p.2.2)
def strip (x : BitVec 23128) : BitVec 23112 := (chop x).1 ++ (chop x).2.2
def omitted (x : BitVec 23128) : BitVec 16 := (chop x).2.1
def restore (y : BitVec 23112) (c : BitVec 16) : BitVec 23128 :=
  whole (y.extractLsb' 23005 107, c, y.extractLsb' 0 23005)

theorem chop_whole (p : Parts) : chop (whole p) = p := by
  obtain ⟨h,c,l⟩ := p
  simp only [whole,chop,BitVec.extractLsb'_append_eq_left,BitVec.extractLsb'_append_eq_right]
theorem whole_chop (x : BitVec 23128) : whole (chop x) = x := by
  simp only [whole,chop,BitVec.extractLsb'_append_extractLsb']
theorem restore_strip (x : BitVec 23128) : restore (strip x) (omitted x) = x := by
  rw [← whole_chop x]
  simp only [restore, strip, omitted, chop_whole, BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right]
theorem strip_restore (y : BitVec 23112) (c : BitVec 16) :
    strip (restore y c) = y ∧ omitted (restore y c) = c := by
  simp only [strip,restore,omitted,chop_whole,BitVec.extractLsb'_append_extractLsb',and_self]
theorem preserved_prefix (x : BitVec 23128) : (strip x).extractLsb' 0 23005 = (chop x).2.2 := by
  exact BitVec.extractLsb'_append_eq_right
theorem node_parts (x : Nat) :
    (x/65536)/2^105 = x/2^121 ∧ 65536*(x/65536)+x%65536 = x := by
  constructor
  · rw [Nat.div_div_eq_div_mul]
  · exact Nat.div_add_mod x 65536
theorem separate_slot :
    (180 ≠ 144 ∧ 180 ≠ 153 ∧ 180 ≠ 162 ∧ 180 ≠ 172) ∧
    1184 + 12*121 + 94 + 128*122 + 35*121 + 4*106 = 23005 ∧
    107+16+23005 = 2891*8 ∧ 107+23005 = 2889*8 ∧
    2889*200 = 577800 ∧ 4121*2889/5024 = 2369 := by decide +kernel

end ShrincsGolfCandidate.Enum15.Full.Gate16
