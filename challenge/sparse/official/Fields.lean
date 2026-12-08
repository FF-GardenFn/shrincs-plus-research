import ShrincsGolfCandidate.Sparse.Wire

namespace ShrincsGolfCandidate.Sparse
open BitVec

theorem pack_bit (y : BitVec (8*4228)) (i : Nat) (hi : i<8*4226) :
    (pack y).getLsbD i = y.getLsbD (SparseWire.srcE i) := by
  have eq := congrFun (bits_word (SparseWire.E (bits y))) ⟨i,hi⟩
  exact eq.trans (at_bits y _)

theorem fill_bit (x : BitVec (8*4226)) (l : BitVec 5) (i : Nat) (hi : i<8*4228) :
    (fill x l).getLsbD i = SparseWire.fill x.getLsbD l.getLsbD i := by
  have eq := congrFun (bits_word (SparseWire.D (bits x) l.getLsbD)) ⟨i,hi⟩
  change (fill x l).getLsbD i = SparseWire.fill (SparseWire.atBit (bits x)) l.getLsbD i at eq
  rwa [show SparseWire.atBit (bits x)=x.getLsbD from funext (at_bits x)] at eq

theorem nonce_source (i : Nat) (h : i<136) : SparseWire.srcE i=i := by
  cases test : SparseWire.present i SparseWire.touched with
  | false => simp [SparseWire.srcE,test]
  | true =>
    have checked : SparseWire.all (fun j => decide (136≤j)) SparseWire.touched=true := by decide
    have bad := of_decide_eq_true (SparseWire.all_mem _ _ _ checked test)
    omega

theorem pack_nonce (y : BitVec (8*4228)) :
    (pack y).extractLsb' 0 136 = y.extractLsb' 0 136 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,Nat.zero_add]
  rw [pack_bit y i (by omega),nonce_source i hi]

theorem low_selector (k : Nat) (h : k<5) : SparseWire.srcD (136+k)=.low k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | _+5 => omega

theorem low_slot {i k : Nat} (h : SparseWire.srcD i=.low k) : 136+k=i := by
  cases test : SparseWire.present i SparseWire.touched with
  | false => simp [SparseWire.srcD,test] at h
  | true =>
    have hit := SparseWire.all_mem _ _ _ SparseWire.checked_left test
    unfold SparseWire.leftTest at hit
    rw [h] at hit
    exact of_decide_eq_true hit

theorem fill_low (x : BitVec (8*4226)) (l : BitVec 5) :
    (fill x l).extractLsb' 136 5=l := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
  rw [fill_bit x l _ (by omega),SparseWire.fill,low_selector i hi]

theorem fill_high (x : BitVec (8*4226)) (l t : BitVec 5) :
    (fill x l).extractLsb' 141 27 = (fill x t).extractLsb' 141 27 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
  have small : 141+i<8*4228 := by omega
  rw [fill_bit x l _ small, fill_bit x t _ small]
  unfold SparseWire.fill
  cases h : SparseWire.srcD (141+i) with
  | zero => rfl
  | wire k => rfl
  | low k =>
    have := low_slot h
    have := SparseWire.selectorLow h
    omega

/-- The actual 32-bit counter field, as a Nat. -/
def powField (y : BitVec (8*4228)) : Nat := (y.extractLsb' 136 32).toNat

theorem low_of_field (y : BitVec (8*4228)) :
    (y.extractLsb' 136 5).toNat=powField y % 32 := by
  have eq : (y.extractLsb' 136 32).extractLsb' 0 5 = y.extractLsb' 136 5 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' : i<32 := by omega
    simp [hi,hi']
  rw [←eq,BitVec.extractLsb'_toNat]
  rfl

theorem high_of_field (y : BitVec (8*4228)) :
    (y.extractLsb' 141 27).toNat=powField y / 32 := by
  have eq : (y.extractLsb' 136 32).extractLsb' 5 27 = y.extractLsb' 141 27 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' : 5+i<32 := by omega
    simp [hi,hi',←Nat.add_assoc]
  have n : powField y < 4294967296 := (y.extractLsb' 136 32).isLt
  have bound : powField y / 32 < 2^27 := by omega
  rw [←eq,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt bound

/-- The *actual decoder field* is an aligned start, and the original natural
    counter is in its 32-element interval. Valid even for maximum honest values. -/
theorem honest_block_range (y : BitVec (8*4228)) (sm : SparseWire.small y.getLsbD) :
    let b := powField (fill (pack y) 0#5)
    b % 32 = 0 ∧ b ≤ powField y ∧ powField y < b+32 := by
  dsimp only
  let l := y.extractLsb' 136 5
  have fix : fill (pack y) l = y := fill_pack_original_low y sm
  have hh := congrArg BitVec.toNat (fill_high (pack y) 0#5 l)
  rw [fix,high_of_field,high_of_field] at hh
  have hl := congrArg BitVec.toNat (fill_low (pack y) 0#5)
  rw [low_of_field] at hl
  change powField (fill (pack y) 0#5) % 32=0 at hl
  omega

theorem original_low_of_nat (y : BitVec (8*4228)) :
    BitVec.ofNat 5 (powField y)=y.extractLsb' 136 5 := by
  apply BitVec.eq_of_toNat_eq
  exact (low_of_field y).symm

end ShrincsGolfCandidate.Sparse
