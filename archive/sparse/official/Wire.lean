import Init.Data.BitVec.Lemmas
import Init.Data.List.OfFn
import ShrincsGolfCandidate.Sparse.WireRules

/- The challenge's Bytes n is definitionally BitVec (8*n). This module uses only
   Lean's own BitVec and the proved sparse routing table: it has no VCVio, machine,
   or probabilistic assumptions. No vector is enumerated during these proofs. -/
namespace ShrincsGolfCandidate.Sparse
def bits {n : Nat} (x : BitVec n) : SparseWire.Word n := fun i => x.getLsbD i.val
def word {n : Nat} (f : SparseWire.Word n) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem bits_word {n : Nat} (f : SparseWire.Word n) : bits (word f) = f := by
  funext i
  change ((BitVec.ofBoolListLE (List.ofFn f)).cast _).getLsbD i.val = f i
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  have hi : i.val < (List.ofFn f).length := List.length_ofFn ▸ i.isLt
  rw [List.getElem?_eq_getElem hi]
  exact List.getElem_ofFn hi

theorem word_bits {n : Nat} (x : BitVec n) : word (bits x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact congrFun (bits_word (bits x)) ⟨i,hi⟩

theorem at_bits {n : Nat} (x : BitVec n) (i : Nat) :
    SparseWire.atBit (bits x) i = x.getLsbD i := by
  by_cases h : i<n
  · simp [SparseWire.atBit,bits,h]
  · simp [SparseWire.atBit,h,BitVec.getLsbD_of_ge x i (Nat.le_of_not_gt h)]

def pack (y : BitVec (8*4228)) : BitVec (8*4226) := word (SparseWire.E (bits y))
def fill (x : BitVec (8*4226)) (low : BitVec 5) : BitVec (8*4228) :=
  word (SparseWire.D (bits x) low.getLsbD)

theorem pack_fill (x : BitVec (8*4226)) (low : BitVec 5) : pack (fill x low)=x := by
  unfold pack fill
  rw [bits_word, SparseWire.E_D, word_bits]

theorem fill_pack (y : BitVec (8*4228)) (low : BitVec 5)
    (sm : SparseWire.small y.getLsbD)
    (hl : ∀ k, k<5 → low.getLsbD k = y.getLsbD (136+k)) :
    fill (pack y) low = y := by
  have hw : SparseWire.atBit (bits y)=y.getLsbD := funext (at_bits y)
  have sm' : SparseWire.small (SparseWire.atBit (bits y)) := hw ▸ sm
  have hl' : ∀ k, k<5 → low.getLsbD k = SparseWire.lowBits (SparseWire.atBit (bits y)) k := by
    intro k h
    rw [SparseWire.lowBits,hw]
    exact hl k h
  unfold fill pack
  rw [bits_word,SparseWire.D_E (bits y) low.getLsbD sm' hl',word_bits]

theorem fill_pack_original_low (y : BitVec (8*4228)) (sm : SparseWire.small y.getLsbD) :
    fill (pack y) (y.extractLsb' 136 5) = y := by
  apply fill_pack y _ sm
  intro k h
  simp [h]

end ShrincsGolfCandidate.Sparse
