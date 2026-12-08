import ShrincsGolfCandidate.F5_2871.Machine.Base

/-!
# F5d · the dense tables in machine memory (`DenseAt`)

Part of the dense layer labels on submission ecf9306b (F5_2871 tree). Apache 2.0. It imports the patched
`Machine.Base` (which brings `Machine.Images`, `Machine.AutoLayout` and the ranking package `F5d.DenseRank`). Every
layout number is a generated name (`Machine.Base`: `DENSE_LO`, `DENSE_HI`, `DENSE_TABLES_BYTES`, `DENSE_GAP_BYTES`,
`denseCountBase`, `denseSplitBase`; `Machine.AutoLayout`'s labels).

* `DenseAt s`: each row descriptor, its folded counts, and each stored split prefix
  `splitPrefix l u` (`splitLo l ≤ u < splitHi l`, two words, low first) is in memory at the addresses of
  the generated layout (`denseCountBase`, `denseSplitBase`, defined in `Machine.Base`).
* It holds in the initial state of the sign and verify images (`denseAt_initial_sign`, `denseAt_initial_verify`).
* It is preserved by any change of memory outside the tables `[DENSE_LO, DENSE_HI)` (Base: the generated layout's
  first table byte and the first byte past the tables): `DenseAt.of_memEq` takes the original frame predicate
  `MemEqOutside ranges s t` and a check that each range lies below `DENSE_LO` or at or above `DENSE_HI`;
  `DenseAt.of_getMem_eq`, `DenseAt.setReg`, `DenseAt.setPC`, `DenseAt.writeBytesAsWords_below` are the other entry
  points.
* The entry shims (`sign_entry_shim`, `verify_entry_shim`): from pc `0x1000` the images reach the first word of
  the original word-0 callee (`gc_tb`, `unpack_sig`) with `ra = 0x1004` and `sp = DATA_BASE` (the loader's `sp` is
  the image data base `IMAGE_DATA_BASE`).

How the initial state is proved (`denseAt_writeBytesAsWords_denseData`), with no evaluation of the table list
and no kernel decision on it: `Machine.Base.getMem_writeBytesAsWords_word` reads an aligned word of the loader's
write as `bytesToWordLE` of eight bytes of the list; `DenseList` cuts windows out of appends and out of `flatMap`s
over `List.range` at fixed or prefix-sum offsets (Images' `denseCountRow`, `denseCountBlock`, `denseSplitBlock`, by
the lengths `Images` proves from the shape of the definitions); `bytesToWordLE_leBytes_window` reassembles a
little-endian word of `leBytes`. The tables are built in `Images` from the ranking package's own `cnt` and
`splitPrefix`, so no link lemma is needed. The only decisions are on the layer constants (`denseLayer_facts`).

Kernel cost (measured with `trace.profiler`): the kernel settles a comparison of two different closed terms that
hold the data, or a decision procedure's certificate over such terms, by evaluating the table bytes (one to two
minutes each). So the loader lemma is stated over a variable list (`loader_word`, instantiated once by
`denseTables_word`), the per-layer windows take their offsets as lengths of prefixes and never run `omega` on a
block length, and the numerals of `Images.denseLayerBlock_length_*` enter only by structural length rewrites.
-/

namespace ShrincsGolfCandidate.F5d

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base

set_option maxRecDepth 8000

/-! ### The predicate -/

/-- Only physical words: four descriptor fields per nonempty row, the payload up to its
midpoint, and both words of each nonterminal prefix. -/
def DenseAt (s : MachineState) : Prop :=
  ∀ l : Fin 4,
    (∀ i : Nat, 1 ≤ i → i ≤ denseB l →
      (∀ f : Nat, f < 4 →
        s.getMem (BitVec.ofNat 64 (denseCountBase l + (32 * (i - 1) + 8 * f))) =
          BitVec.ofNat 64 (foldField l i f)) ∧
      (∀ j : Nat, j < foldCols l i →
        s.getMem (BitVec.ofNat 64 (foldRowAddr l i + 8 * j)) =
          BitVec.ofNat 64 (cnt (htW l) i j))) ∧
    (∀ u : Nat, splitLo l ≤ u → u < splitHi l →
      s.getMem (BitVec.ofNat 64 (denseSplitBase l + 16 * (u - splitLo l))) =
          BitVec.ofNat 64 (splitPrefix l u) ∧
        s.getMem (BitVec.ofNat 64 (denseSplitBase l + 16 * (u - splitLo l) + 8)) =
          BitVec.ofNat 64 (splitPrefix l u / 2 ^ 64))

/-! ### Layout constants (small kernel decisions on the layer constants only) -/

/-- The layout's bounds are below `2^64` (one decision on the generated constants). -/
theorem dense_bounds : DENSE_LO ≤ DENSE_HI ∧ DENSE_HI < 2 ^ 64 := by decide

/-- The tables start at the image data base. -/
theorem denseCountBase_ge (l : Fin 4) : DENSE_LO ≤ denseCountBase l := by
  fin_cases l <;> decide

/-- Each count table ends where the layer's split table starts. -/
theorem denseCount_end (l : Fin 4) :
    denseCountBase l + foldCountBytes l = denseSplitBase l := by
  fin_cases l <;> decide

/-- Each split table ends at or below the end of the tables. -/
theorem denseSplit_end (l : Fin 4) :
    denseSplitBase l + 16 * (splitHi l - splitLo l) ≤ DENSE_HI := by
  fin_cases l <;> decide

theorem denseSplitLo_le_splitHi (l : Fin 4) : splitLo l ≤ splitHi l := by
  fin_cases l <;> decide

theorem foldBase_eq (l : Fin 4) : foldTableBase l = denseCountBase l := by
  fin_cases l <;> decide

theorem foldWords_mono (l : Fin 4) : Monotone (foldWords l) :=
  monotone_nat_of_le_succ fun n => Nat.le_add_right _ _

theorem foldWords_row_end (l : Fin 4) {i : Nat} (h1 : 1 ≤ i) (hi : i ≤ denseB l) :
    foldWords l (i - 1) + foldCols l i ≤ foldWords l (denseB l) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simpa only [Nat.add_sub_cancel, foldWords] using (foldWords_mono l hi)

/-- Offset, including the complete word, inside the count block. -/
theorem foldRowOff_bound (l : Fin 4) {i j : Nat} (h1 : 1 ≤ i) (hi : i ≤ denseB l)
    (hj : j < foldCols l i) : foldRowOff l i + 8 * j + 8 ≤ foldCountBytes l := by
  have := foldWords_row_end l h1 hi
  unfold foldRowOff foldCountBytes
  omega

theorem descAddr_bounds (l : Fin 4) {i f : Nat} (h1 : 1 ≤ i) (hi : i ≤ denseB l) (hf : f < 4) :
    DENSE_LO ≤ denseCountBase l + (32 * (i - 1) + 8 * f) ∧
      denseCountBase l + (32 * (i - 1) + 8 * f) + 8 ≤ DENSE_HI := by
  have hc := denseCount_end l
  have hs := denseSplit_end l
  have hb := denseCountBase_ge l
  unfold foldCountBytes at hc
  constructor <;> omega

/-- A physical count word fits entirely inside the tables. -/
theorem countAddr_bounds (l : Fin 4) {i j : Nat} (h1 : 1 ≤ i) (hi : i ≤ denseB l)
    (hj : j < foldCols l i) :
    DENSE_LO ≤ foldRowAddr l i + 8 * j ∧ foldRowAddr l i + 8 * j + 8 ≤ DENSE_HI := by
  have := foldRowOff_bound l h1 hi hj
  have := denseCount_end l
  have := denseSplit_end l
  have := denseCountBase_ge l
  rw [foldRowAddr, foldBase_eq]
  constructor <;> omega

/-- A split entry's sixteen bytes lie inside the tables. -/
theorem splitAddr_bounds (l : Fin 4) {u : Nat} (h1 : splitLo l ≤ u) (h2 : u < splitHi l) :
    DENSE_LO ≤ denseSplitBase l + 16 * (u - splitLo l) ∧
      denseSplitBase l + 16 * (u - splitLo l) + 16 ≤ DENSE_HI := by
  have h3 := denseCount_end l
  have h4 := denseSplit_end l
  have h5 := denseCountBase_ge l
  constructor <;> omega

/-! ### Preservation -/

/-- `DenseAt` depends only on the memory words in `[DENSE_LO, DENSE_HI)`. -/
theorem DenseAt.of_getMem_eq {s t : MachineState} (h : DenseAt s)
    (heq : ∀ a : Word, DENSE_LO ≤ a.toNat → a.toNat < DENSE_HI → t.getMem a = s.getMem a) :
    DenseAt t := by
  have hB := dense_bounds
  intro l
  obtain ⟨hc, hs⟩ := h l
  have keep (p v : Nat) (hb : DENSE_LO ≤ p ∧ p + 8 ≤ DENSE_HI)
      (hp : s.getMem (BitVec.ofNat 64 p) = BitVec.ofNat 64 v) :
      t.getMem (BitVec.ofNat 64 p) = BitVec.ofNat 64 v := by
    have h64 : (BitVec.ofNat 64 p).toNat = p := bv_ofNat_toNat_of_lt (by omega)
    exact (heq (BitVec.ofNat 64 p) (by rw [h64]; exact hb.1) (by rw [h64]; omega)).trans hp
  refine ⟨fun i h1 hi => ?_, fun u h1 h2 => ?_⟩
  · obtain ⟨hd, hp⟩ := hc i h1 hi
    exact ⟨fun f hf => keep _ _ (descAddr_bounds l h1 hi hf) (hd f hf),
      fun j hj => keep _ _ (countAddr_bounds l h1 hi hj) (hp j hj)⟩
  · obtain ⟨b1, b2⟩ := splitAddr_bounds l h1 h2
    obtain ⟨hlo, hhi⟩ := hs u h1 h2
    refine ⟨?_, ?_⟩
    · rw [heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact hlo
    · rw [heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact hhi

/-- **Frame rule.** `DenseAt` survives any state change whose memory is equal outside `ranges`, when each range
lies below the tables or at or above their end (the routine specs conclude `MemEqOutside ranges s t`; the
check is a comparison of concrete numbers). -/
theorem DenseAt.of_memEq {ranges : List (Nat × Nat)} {s t : MachineState} (h : DenseAt s)
    (hm : MemEqOutside ranges s t) (hr : ∀ rng ∈ ranges, rng.2 ≤ DENSE_LO ∨ DENSE_HI ≤ rng.1) :
    DenseAt t :=
  h.of_getMem_eq fun a h1 h2 => hm a fun rng hrng => by
    rcases hr rng hrng with h | h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

theorem DenseAt.setReg {s : MachineState} (h : DenseAt s) (r : Reg) (v : Word) :
    DenseAt (s.setReg r v) := h.of_getMem_eq fun _ _ _ => MachineState.getMem_setReg

theorem DenseAt.setPC {s : MachineState} (h : DenseAt s) (p : Word) :
    DenseAt (s.setPC p) := h.of_getMem_eq fun _ _ _ => MachineState.getMem_setPC

/-- Writing a byte list that ends at or below the tables keeps them. -/
theorem DenseAt.writeBytesAsWords_below {s : MachineState} (h : DenseAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ DENSE_LO) :
    DenseAt (s.writeBytesAsWords base bs) := by
  have hB := dense_bounds
  refine h.of_getMem_eq fun a ha _ => getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at h1
  omega

/-! ### Lists: windows of appends and of fixed- and variable-width pieces -/

namespace DenseList

theorem take_append_le {α : Type _} : ∀ (A B : List α) (c : Nat), c ≤ A.length → (A ++ B).take c = A.take c
  | _, _, 0, _ => by simp
  | [], _, _ + 1, h => by simp at h
  | a :: A, B, c + 1, h => by
    simp only [List.cons_append, List.take_succ_cons]
    rw [take_append_le A B c (by simp at h; omega)]

theorem drop_append_le {α : Type _} : ∀ (A B : List α) (o : Nat), o ≤ A.length →
    (A ++ B).drop o = A.drop o ++ B
  | _, _, 0, _ => by simp
  | [], _, _ + 1, h => by simp at h
  | a :: A, B, o + 1, h => by
    simp only [List.cons_append, List.drop_succ_cons]
    exact drop_append_le A B o (by simp at h; omega)

theorem drop_append_ge {α : Type _} : ∀ (A B : List α) (o : Nat), A.length ≤ o →
    (A ++ B).drop o = B.drop (o - A.length)
  | [], B, o, _ => by simp
  | _ :: _, _, 0, h => by simp at h
  | a :: A, B, o + 1, h => by
    simp only [List.cons_append, List.drop_succ_cons, List.length_cons]
    rw [drop_append_ge A B o (by simp at h; omega)]
    congr 1
    omega

/-- A window inside the left part of an append. -/
theorem take_drop_append_left {α : Type _} (A B : List α) {o c : Nat} (h : o + c ≤ A.length) :
    ((A ++ B).drop o).take c = (A.drop o).take c := by
  rw [drop_append_le A B o (by omega), take_append_le _ _ c (by simp; omega)]

/-- A window starting in the right part of an append. -/
theorem take_drop_append_right {α : Type _} (A B : List α) {o c : Nat} (h : A.length ≤ o) :
    ((A ++ B).drop o).take c = (B.drop (o - A.length)).take c := by
  rw [drop_append_ge A B o h]

/-- `n ≤ A.length` gives `n ≤ (A ++ B).length`, with no arithmetic decision (the lengths met below are closed
terms that the kernel would evaluate inside a decision procedure's certificate). -/
theorem le_length_append {α : Type _} {A B : List α} {n : Nat} (h : n ≤ A.length) : n ≤ (A ++ B).length := by
  rw [List.length_append]; exact Nat.le_trans h (Nat.le_add_right _ _)

theorem add_le_length_append {α : Type _} {A B : List α} {o c : Nat} (h : o + c ≤ B.length) :
    A.length + o + c ≤ (A ++ B).length := by
  rw [List.length_append, Nat.add_assoc]; exact Nat.add_le_add_left h _

/-- A window inside piece `k` of a `flatMap` over `range n` whose pieces all have length `m`. -/
theorem flatMap_range_window {α : Type _} (f : Nat → List α) (m : Nat) (hf : ∀ k, (f k).length = m) :
    ∀ (n k r c : Nat), k < n → r + c ≤ m →
      (((List.range n).flatMap f).drop (m * k + r)).take c = ((f k).drop r).take c
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, r, c, hk, hrc => by
    have hlen : ((List.range n).flatMap f).length = n * m := by
      rw [length_flatMap_const _ f m hf, List.length_range]
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_ge k n with h | h
    · have h1 : m * k + m ≤ m * n := by
        have := Nat.mul_le_mul_left m (show k + 1 ≤ n by omega)
        rw [Nat.mul_succ] at this; exact this
      rw [take_drop_append_left _ _ (by rw [hlen, Nat.mul_comm n m]; omega)]
      exact flatMap_range_window f m hf n k r c h hrc
    · have hk' : k = n := by omega
      rw [hk']
      rw [take_drop_append_right _ _ (by rw [hlen, Nat.mul_comm n m]; omega), hlen, Nat.mul_comm n m,
        Nat.add_sub_cancel_left]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- Window at an offset inside a variable-width piece. Arithmetic is over the supplied
prefix offsets; neither the proof nor its clients need to reduce any piece. -/
theorem flatMap_range_window_var {α : Type _} (row : Nat → List α) (off : Nat → Nat)
    (h0 : off 0 = 0) (hs : ∀ k, off k + (row k).length = off (k + 1)) :
    ∀ (n k r c : Nat), k < n → r + c ≤ (row k).length →
      (((List.range n).flatMap row).drop (off k + r)).take c = ((row k).drop r).take c
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, r, c, hk, hr => by
    have hlen := length_flatMap_range_offset row off h0 hs n
    have hmono : Monotone off := monotone_nat_of_le_succ fun x => by
      have := hs x
      omega
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_ge k n with h | h
    · have hnext := hmono (show k + 1 ≤ n from h)
      have := hs k
      rw [take_drop_append_left _ _ (by rw [hlen]; omega)]
      exact flatMap_range_window_var row off h0 hs n k r c h hr
    · have he : k = n := by omega
      subst k
      rw [take_drop_append_right _ _ (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

end DenseList

/-! ### Little-endian words of `leBytes` -/

theorem denseLeBytes_getElem? (k x i : Nat) (hi : i < k) :
    (leBytes k x)[i]? = some (BitVec.ofNat 8 (x / 2 ^ (8 * i))) := by
  simp [leBytes, List.getElem?_range hi]

theorem denseLeBytes_window_getElem? (k x r j : Nat) (hj : j < 8) (hr : r + 8 ≤ k) :
    (((leBytes k x).drop r).take 8)[j]? = some (BitVec.ofNat 8 (x / 2 ^ (8 * (r + j)))) := by
  rw [List.getElem?_take_of_lt hj, List.getElem?_drop, denseLeBytes_getElem? k x (r + j) (by omega)]

/-- The word of bytes `r .. r + 7` of `leBytes k x` is `x / 2^(8 r)` modulo `2^64`. -/
theorem bytesToWordLE_leBytes_window (k x r : Nat) (hr : r + 8 ≤ k) :
    bytesToWordLE (((leBytes k x).drop r).take 8) = BitVec.ofNat 64 (x / 2 ^ (8 * r)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  have hb : n / 8 < 8 := by omega
  have hbyte := extractByte_bytesToWordLE (((leBytes k x).drop r).take 8) (n / 8) hb
  rw [denseLeBytes_window_getElem? k x r (n / 8) hb hr, Option.getD_some] at hbyte
  have hbit := congrArg (fun b : BitVec 8 => b.getLsbD (n % 8)) hbyte
  simp only [extractByte_getLsbD, show n % 8 < 8 from Nat.mod_lt _ (by decide), decide_true,
    Bool.true_and, show n / 8 * 8 + n % 8 = n by omega, BitVec.getLsbD_ofNat] at hbit
  rw [hbit, BitVec.getLsbD_ofNat]
  simp only [hn, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
  congr 1
  omega

/-! ### Where each layer's block sits in the tables -/

/-- Byte offset of layer `l`'s block (counts, then splits) in `denseTables`, from the generated layout. -/
def denseLayerOff (l : Fin 4) : Nat := denseCountBase l - DENSE_LO

theorem dense_fin4_cases : ∀ l : Fin 4, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by decide

/-- The table addresses of the generated layout against the offsets of the blocks (small numbers only). -/
theorem denseLayer_facts : ∀ l : Fin 4,
    denseCountBase l = DENSE_LO + denseLayerOff l ∧
    denseSplitBase l = DENSE_LO + denseLayerOff l + foldCountBytes l ∧
    denseLayerOff l + (foldCountBytes l + 16 * (splitHi l - splitLo l)) ≤
      DENSE_TABLES_BYTES ∧
    denseLayerOff l % 8 = 0 := by
  decide

/- Cut the four-way append over variable lists. The specializations below pass the structural
length certificates; numerical decisions see only offsets and layer sizes. -/
private theorem denseTables_window_0 (A B C D : List Byte) (o c : Nat) (h : o + c ≤ A.length) :
    ((A ++ B ++ C ++ D).drop o).take c = (A.drop o).take c := by
  rw [DenseList.take_drop_append_left _ _ (DenseList.le_length_append (B := C)
        (DenseList.le_length_append (B := B) h)),
    DenseList.take_drop_append_left _ _ (DenseList.le_length_append (B := B) h),
    DenseList.take_drop_append_left _ _ h]

private theorem denseTables_window_1 (A B C D : List Byte) (o c : Nat) (h : o + c ≤ B.length) :
    ((A ++ B ++ C ++ D).drop (A.length + o)).take c = (B.drop o).take c := by
  have h01 := DenseList.add_le_length_append (A := A) h
  rw [DenseList.take_drop_append_left _ _ (DenseList.le_length_append (B := C) h01),
    DenseList.take_drop_append_left _ _ h01,
    DenseList.take_drop_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem denseTables_window_2 (A B C D : List Byte) (o c : Nat) (h : o + c ≤ C.length) :
    ((A ++ B ++ C ++ D).drop ((A ++ B).length + o)).take c = (C.drop o).take c := by
  rw [DenseList.take_drop_append_left _ _ (DenseList.add_le_length_append (A := A ++ B) h),
    DenseList.take_drop_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem denseTables_window_3 (A B C D : List Byte) (o c : Nat) :
    ((A ++ B ++ C ++ D).drop ((A ++ B ++ C).length + o)).take c = (D.drop o).take c := by
  rw [DenseList.take_drop_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- A window wholly inside layer l. -/
theorem denseTables_window (l : Fin 4) (o c : Nat) (h : o + c ≤ (denseLayerBlock l).length) :
    (denseTables.drop (denseLayerOff l + o)).take c = ((denseLayerBlock l).drop o).take c := by
  rcases dense_fin4_cases l with rfl | rfl | rfl | rfl
  · have e : denseLayerOff 0 = 0 := by decide
    simpa only [denseTables, e, Nat.zero_add] using
      denseTables_window_0 (denseLayerBlock 0) (denseLayerBlock 1) (denseLayerBlock 2) (denseLayerBlock 3) o c h
  · have e : denseLayerOff 1 = 17120 := by decide
    simpa only [denseTables, e, denseLayerBlock_length_0] using
      denseTables_window_1 (denseLayerBlock 0) (denseLayerBlock 1) (denseLayerBlock 2) (denseLayerBlock 3) o c h
  · have e : denseLayerOff 2 = 17120 + 17768 := by decide
    simpa only [denseTables, e, List.length_append, denseLayerBlock_length_0, denseLayerBlock_length_1] using
      denseTables_window_2 (denseLayerBlock 0) (denseLayerBlock 1) (denseLayerBlock 2) (denseLayerBlock 3) o c h
  · have e : denseLayerOff 3 = 17120 + 17768 + 21032 := by decide
    simpa only [denseTables, e, List.length_append, denseLayerBlock_length_0, denseLayerBlock_length_1,
      denseLayerBlock_length_2] using
      denseTables_window_3 (denseLayerBlock 0) (denseLayerBlock 1) (denseLayerBlock 2) (denseLayerBlock 3) o c

/-- A descriptor field of row i, at its offset in the count block. -/
theorem denseDescBlock_window (l : Fin 4) {i f : Nat} (h1 : 1 ≤ i) (hi : i ≤ denseB l) (hf : f < 4) :
    ((denseCountBlock l).drop (32 * (i - 1) + 8 * f)).take 8 =
      ((leBytes 8 (foldField l i f)).drop 0).take 8 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel, denseCountBlock]
  rw [DenseList.take_drop_append_left _ _ (by rw [denseDescBlock_length]; omega), denseDescBlock,
    DenseList.flatMap_range_window (fun k => denseDescRow l (k + 1)) 32
      (fun k => denseDescRow_length l (k + 1)) (denseB l) k (8 * f) 8 (by omega) (by omega)]
  exact DenseList.flatMap_range_window (fun f => leBytes 8 (foldField l (k + 1) f)) 8
    (fun _ => leBytes_length _ _) 4 f 0 8 hf (by decide)

/-- The eight physical bytes of a stored count. -/
theorem denseCountBlock_window (l : Fin 4) {i j : Nat} (h1 : 1 ≤ i) (hi : i ≤ denseB l)
    (hj : j < foldCols l i) :
    ((denseCountBlock l).drop (foldRowOff l i + 8 * j)).take 8 =
      ((leBytes 8 (cnt (htW l) i j)).drop 0).take 8 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [denseCountBlock, foldRowOff, Nat.add_sub_cancel]
  rw [DenseList.take_drop_append_right _ _ (by rw [denseDescBlock_length]; omega), denseDescBlock_length,
    show 32 * denseB l + 8 * foldWords l k + 8 * j - 32 * denseB l = 8 * foldWords l k + 8 * j by omega,
    DenseList.flatMap_range_window_var (fun k => denseCountRow l (k + 1)) (fun k => 8 * foldWords l k)
      (by rfl) (foldOffset_step l) (denseB l) k (8 * j) 8 (by omega) (by rw [denseCountRow_length]; omega)]
  exact DenseList.flatMap_range_window (fun j => leBytes 8 (cnt (htW l) (k + 1) j)) 8
    (fun _ => leBytes_length _ _) (foldCols l (k + 1)) j 0 8 hj (by decide)

/-- The eight bytes at `r` (`r = 0` or `8`) of split entry `splitLo l + k` in layer `l`'s split block. -/
theorem denseSplitBlock_window (l : Fin 4) {k r : Nat} (hk : k < splitHi l - splitLo l) (hr : r + 8 ≤ 16) :
    ((denseSplitBlock l).drop (16 * k + r)).take 8 =
      ((leBytes 16 (splitPrefix l (splitLo l + k))).drop r).take 8 := by
  rw [denseSplitBlock]
  exact DenseList.flatMap_range_window (fun k => leBytes 16 (splitPrefix l (splitLo l + k))) 16
    (fun _ => leBytes_length _ _) (splitHi l - splitLo l) k r 8 hk hr

/-- The word at table offset `off` (a multiple of 8) after the loader wrote `T ++ Z ++ rodataBytes`, for any `T` of
the tables' length and any `Z` of the gap's. Stated over variable lists: the kernel then never meets a closed term
holding the table bytes in a comparison it could settle by evaluating them (it did, about two minutes a theorem). -/
theorem loader_word (s : MachineState) (T Z : List Byte) (hT : T.length = DENSE_TABLES_BYTES)
    (hZ : Z.length = DENSE_GAP_BYTES) (off : Nat) (h8 : off % 8 = 0) (hoff : off + 8 ≤ DENSE_TABLES_BYTES) :
    (s.writeBytesAsWords IMAGE_DATA_BASE (T ++ Z ++ rodataBytes)).getMem (BitVec.ofNat 64 (DENSE_LO + off)) =
      bytesToWordLE ((T.drop off).take 8) := by
  obtain ⟨hI, hTB, hGAP, hTOP, -, -, -, -⟩ := dense_layout_facts
  have hlen : (T ++ Z ++ rodataBytes).length = DENSE_TABLES_BYTES + DENSE_GAP_BYTES + 1200 := by
    rw [List.length_append, List.length_append, hT, hZ, rodataBytes_length]
  have hk := getMem_writeBytesAsWords_word s IMAGE_DATA_BASE (T ++ Z ++ rodataBytes)
    (by rw [hI, hlen]; omega) (off / 8) (by rw [hlen]; omega)
  have haddr : IMAGE_DATA_BASE + BitVec.ofNat 64 (8 * (off / 8)) = BitVec.ofNat 64 (DENSE_LO + off) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hI, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hoff8 : 8 * (off / 8) = off := by omega
  rw [haddr, hoff8] at hk
  rw [hk, DenseList.take_drop_append_left _ _ (by rw [List.length_append, hT, hZ]; omega),
    DenseList.take_drop_append_left _ _ (by rw [hT]; omega)]

/-- The word at table offset `off` (a multiple of 8) after the loader wrote the image data. -/
theorem denseTables_word (s : MachineState) (off : Nat) (h8 : off % 8 = 0) (hoff : off + 8 ≤ DENSE_TABLES_BYTES) :
    (s.writeBytesAsWords IMAGE_DATA_BASE denseData).getMem (BitVec.ofNat 64 (DENSE_LO + off)) =
      bytesToWordLE ((denseTables.drop off).take 8) := by
  unfold denseData
  exact loader_word s _ _ denseTables_length_eq (by rw [List.length_replicate]; decide) off h8 hoff

/-! ### The loader writes the tables -/

/-- Decode the aligned words of a variable byte list with the prescribed layer windows. -/
private theorem denseAt_of_table_words (s : MachineState) (T : List Byte)
    (getWord : ∀ off : Nat, off % 8 = 0 → off + 8 ≤ DENSE_TABLES_BYTES →
      s.getMem (BitVec.ofNat 64 (DENSE_LO + off)) = bytesToWordLE ((T.drop off).take 8))
    (window : ∀ (l : Fin 4) (o c : Nat), o + c ≤ (denseLayerBlock l).length →
      (T.drop (denseLayerOff l + o)).take c = ((denseLayerBlock l).drop o).take c) :
    DenseAt s := by
  intro l
  obtain ⟨hcb, hsb, hend, hal⟩ := denseLayer_facts l
  have hca : foldCountBytes l % 8 = 0 := by unfold foldCountBytes; omega
  have hcbl := denseCountBlock_length l
  have hlbl := denseLayerBlock_length l
  have countWord (off val : Nat) (h8 : off % 8 = 0) (hin : off + 8 ≤ foldCountBytes l)
      (hwnd : ((denseCountBlock l).drop off).take 8 = ((leBytes 8 val).drop 0).take 8) :
      s.getMem (BitVec.ofNat 64 (denseCountBase l + off)) =
        BitVec.ofNat 64 val := by
    have ha : denseCountBase l + off = DENSE_LO + (denseLayerOff l + off) := by omega
    have hw := getWord (denseLayerOff l + off) (by omega) (by omega)
    have hwL := window l off 8 (by rw [hlbl]; omega)
    have hwin := DenseList.take_drop_append_left (denseCountBlock l) (denseSplitBlock l)
      (o := off) (c := 8) (by rw [hcbl]; exact hin)
    simp only [ha, hw, hwL, denseLayerBlock, hwin, hwnd, bytesToWordLE_leBytes_window 8 val 0 (by decide),
      Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  refine ⟨fun i h1 hi => ?_, fun u h1 h2 => ?_⟩
  · constructor
    · intro f hf
      exact countWord (32 * (i - 1) + 8 * f) (foldField l i f) (by omega)
        (by unfold foldCountBytes; omega) (denseDescBlock_window l h1 hi hf)
    · intro j hj
      have hw := countWord (foldRowOff l i + 8 * j) (cnt (htW l) i j)
        (by unfold foldRowOff; omega) (foldRowOff_bound l h1 hi hj) (denseCountBlock_window l h1 hi hj)
      simpa only [foldRowAddr, foldBase_eq, Nat.add_assoc] using hw
  · -- a split entry, both words
    have hk : u - splitLo l < splitHi l - splitLo l := by omega
    have hoff : ∀ r : Nat, r % 8 = 0 → r + 8 ≤ 16 →
        s.getMem
          (BitVec.ofNat 64 (denseSplitBase l + 16 * (u - splitLo l) + r)) =
        BitVec.ofNat 64 (splitPrefix l u / 2 ^ (8 * r)) := by
      intro r hr8 hr
      have haddr : denseSplitBase l + 16 * (u - splitLo l) + r =
          DENSE_LO + (denseLayerOff l + ((denseCountBlock l).length + (16 * (u - splitLo l) + r))) := by
        rw [hcbl]; omega
      have hw := getWord (denseLayerOff l + ((denseCountBlock l).length + (16 * (u - splitLo l) + r)))
        (by rw [hcbl]; omega) (by rw [hcbl]; omega)
      have hwin := window l ((denseCountBlock l).length + (16 * (u - splitLo l) + r)) 8
        (by rw [hlbl, hcbl]; omega)
      rw [haddr, hw, hwin, denseLayerBlock,
        DenseList.take_drop_append_right _ _ (Nat.le_add_right (denseCountBlock l).length _),
        Nat.add_sub_cancel_left, denseSplitBlock_window l hk hr,
        bytesToWordLE_leBytes_window 16 _ r (by omega), Nat.add_sub_cancel' h1]
    refine ⟨?_, ?_⟩
    · have h0 := hoff 0 (by decide) (by decide)
      rw [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h0
      exact h0
    · exact hoff 8 (by decide) (by decide)

/-- The loader's write of the image data puts every table word at its physical address. -/
theorem denseAt_writeBytesAsWords_denseData (s : MachineState) :
    DenseAt (s.writeBytesAsWords IMAGE_DATA_BASE denseData) :=
  denseAt_of_table_words _ denseTables (denseTables_word s) denseTables_window

/-- `DenseAt` in the sign image's initial state. -/
theorem denseAt_initial_sign (sk : SecretKey) (msg : Message) :
    DenseAt (initialState submission .sign (sk, msg)) := by
  rw [initialState_sign_eq]
  have h1 := denseAt_writeBytesAsWords_denseData Riscv.initialMachine
  have h2 := h1.writeBytesAsWords_below 0#64 (bytes sk)
    (by rw [show (bytes sk).length = 32 by simp [bytes]]; decide)
  have h3 := h2.writeBytesAsWords_below 48#64 (bytes msg)
    (by rw [show (bytes msg).length = 32 by simp [bytes]]; decide)
  exact h3.setReg .x2 IMAGE_DATA_BASE

/-- `DenseAt` in the verify image's initial state. -/
theorem denseAt_initial_verify (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    DenseAt (initialState submission .verify (msg, pk, raw)) := by
  rw [initialState_verify_eq]
  have h1 := denseAt_writeBytesAsWords_denseData Riscv.initialMachine
  have h2 := h1.writeBytesAsWords_below 48#64 (bytes msg)
    (by rw [show (bytes msg).length = 32 by simp [bytes]]; decide)
  have h3 := h2.writeBytesAsWords_below 32#64 (bytes pk)
    (by rw [show (bytes pk).length = 16 by simp [bytes]]; decide)
  have h4 := h3.writeBytesAsWords_below 80#64 (bytes raw)
    (by rw [show (bytes raw).length = SIG_BYTES by simp [bytes]]; decide)
  exact h4.setReg .x2 IMAGE_DATA_BASE

/-! ### The entry shims

The loader starts `sp` at the image data base `IMAGE_DATA_BASE`; the original code expects `sp = DATA_BASE =
0xfffb50`. In submission ecf9306b word 0 of both images is a call: sign `jal ra, gc_tb` (the gate-carry table build,
which uses the stack), verify `jal ra, unpack_sig`. Each image's word 0 now calls its shim instead (`jal ra, shim`),
which sets `sp` (`lui sp, 0x1000; addi sp, sp, DATA_BASE - 2^24`) and tail-jumps to the original callee
(`jal zero, callee`); the callee returns to `0x1004` through `ra`, as in the original. The two lemmas give the state
at the callee's first word: the original state after its word 0, with `sp = DATA_BASE`. -/

/-- The shims' immediates, from the generated labels: word 0's call to the shim, the shim's jump to the original
callee, and the `addi` that takes `0x1000000` (from `lui sp, 0x1000`) down to `DATA_BASE`. -/
abbrev sgCallOff : BitVec 21 := BitVec.ofNat 21 (SG_PC_sg_entry_shim.toNat - 0x1000)
abbrev sgJumpOff : BitVec 21 := BitVec.ofNat 21 (SG_PC_gc_tb.toNat - (SG_PC_sg_entry_shim.toNat + 8))
abbrev vfCallOff : BitVec 21 := BitVec.ofNat 21 (VF_PC_vf_entry_shim.toNat - 0x1000)
abbrev vfJumpOff : BitVec 21 := BitVec.ofNat 21 (VF_PC_unpack_sig.toNat - (VF_PC_vf_entry_shim.toNat + 8))
abbrev spAdjust : BitVec 12 := BitVec.ofNat 12 (DATA_BASE.toNat + 4096 - 2 ^ 24)

private theorem shim_step {image : Image} {s : MachineState} {i : Instr}
    (hf : fetch image s = some (.base i)) (hs : ordinaryStep s (.base i) = some (execInstrBr s i))
    (hc : instructionCycles (.base i) = 1) :
    Steps image s 1 1 (execInstrBr s i) :=
  Steps.of_eq (Steps.step hf hs (Steps.refl _)) rfl (by rw [hc])

private theorem getReg_jal (t : MachineState) (rd : Reg) (off : BitVec 21) (r : Reg) (h : rd ≠ r) :
    (execInstrBr t (.JAL rd off)).getReg r = t.getReg r := by
  show ((t.setReg rd (t.pc + 4)).setPC (t.pc + signExtend21 off)).getReg r = _
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h]

private theorem getReg_jal_x0 (t : MachineState) (off : BitVec 21) (r : Reg) :
    (execInstrBr t (.JAL .x0 off)).getReg r = t.getReg r := by
  show ((t.setReg .x0 (t.pc + 4)).setPC (t.pc + signExtend21 off)).getReg r = _
  rw [MachineState.getReg_setPC]; rfl

private theorem getReg_jal_self (t : MachineState) (rd : Reg) (off : BitVec 21) (h : rd ≠ .x0) :
    (execInstrBr t (.JAL rd off)).getReg rd = t.pc + 4 := by
  show ((t.setReg rd (t.pc + 4)).setPC (t.pc + signExtend21 off)).getReg rd = _
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq h]

private theorem getReg_lui (t : MachineState) (rd : Reg) (imm : BitVec 20) (r : Reg) (h : rd ≠ r) :
    (execInstrBr t (.LUI rd imm)).getReg r = t.getReg r := by
  show ((t.setReg rd ((imm.zeroExtend 32 <<< 12 : BitVec 32).signExtend 64)).setPC (t.pc + 4)).getReg r = _
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h]

private theorem getReg_lui_self (t : MachineState) (rd : Reg) (imm : BitVec 20) (h : rd ≠ .x0) :
    (execInstrBr t (.LUI rd imm)).getReg rd = (imm.zeroExtend 32 <<< 12 : BitVec 32).signExtend 64 := by
  show ((t.setReg rd ((imm.zeroExtend 32 <<< 12 : BitVec 32).signExtend 64)).setPC (t.pc + 4)).getReg rd = _
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq h]

private theorem getReg_addi (t : MachineState) (rd rs : Reg) (imm : BitVec 12) (r : Reg) (h : rd ≠ r) :
    (execInstrBr t (.ADDI rd rs imm)).getReg r = t.getReg r := by
  show ((t.setReg rd (t.getReg rs + signExtend12 imm)).setPC (t.pc + 4)).getReg r = _
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h]

private theorem getReg_addi_self (t : MachineState) (rd rs : Reg) (imm : BitVec 12) (h : rd ≠ .x0) :
    (execInstrBr t (.ADDI rd rs imm)).getReg rd = t.getReg rs + signExtend12 imm := by
  show ((t.setReg rd (t.getReg rs + signExtend12 imm)).setPC (t.pc + 4)).getReg rd = _
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq h]

/-- The sign image's entry shim: from pc `0x1000`, four instructions (four cycles) reach `gc_tb` with
`ra = 0x1004` and `sp = DATA_BASE`, the original state after its word 0 (`jal ra, gc_tb`); no other register and no
memory word changes. -/
theorem sign_entry_shim (s : MachineState) (hpc : s.pc = 0x1000#64) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = SG_PC_gc_tb ∧ t.getReg .x1 = 0x1004#64 ∧
      t.getReg .x2 = DATA_BASE ∧ RegsPreserved [.x1, .x2] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hp1 : (execInstrBr s (.JAL .x1 sgCallOff)).pc = SG_PC_sg_entry_shim + BitVec.ofNat 64 (4 * 0) := by
    show s.pc + signExtend21 sgCallOff = _; rw [hpc]; decide
  have hp2 : (execInstrBr (execInstrBr s (.JAL .x1 sgCallOff)) (.LUI .x2 0x1000#20)).pc =
      SG_PC_sg_entry_shim + BitVec.ofNat 64 (4 * 1) := by
    show s.pc + signExtend21 sgCallOff + 4 = _; rw [hpc]; decide
  have hp3 : (execInstrBr (execInstrBr (execInstrBr s (.JAL .x1 sgCallOff)) (.LUI .x2 0x1000#20))
      (.ADDI .x2 .x2 spAdjust)).pc = SG_PC_sg_entry_shim + BitVec.ofNat 64 (4 * 2) := by
    show s.pc + signExtend21 sgCallOff + 4 + 4 = _; rw [hpc]; decide
  have h1 := shim_step (image := signImage) (s := s) (i := .JAL .x1 sgCallOff) (by
    rw [CodeAt.fetch_at codeAt_SG_start 0 _ rfl s (by rw [hpc]; decide)]; rfl) rfl rfl
  have h2 := shim_step (image := signImage) (i := .LUI .x2 0x1000#20) (by
    rw [CodeAt.fetch_at codeAt_SG_sg_entry_shim 0 _ rfl _ hp1]; rfl) rfl rfl
  have h3 := shim_step (image := signImage) (i := .ADDI .x2 .x2 spAdjust) (by
    rw [CodeAt.fetch_at codeAt_SG_sg_entry_shim 1 _ rfl _ hp2]; rfl) rfl rfl
  have h4 := shim_step (image := signImage) (i := .JAL .x0 sgJumpOff) (by
    rw [CodeAt.fetch_at codeAt_SG_sg_entry_shim 2 _ rfl _ hp3]; rfl) rfl rfl
  refine ⟨_, Steps.of_eq (h1.trans (h2.trans (h3.trans h4))) rfl rfl, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · show s.pc + signExtend21 sgCallOff + 4 + 4 + signExtend21 sgJumpOff = _; rw [hpc]; decide
  · rw [getReg_jal_x0, getReg_addi _ _ _ _ _ (by decide), getReg_lui _ _ _ _ (by decide),
      getReg_jal_self _ _ _ (by decide), hpc]
    decide
  · rw [getReg_jal_x0, getReg_addi_self _ _ _ _ (by decide), getReg_lui_self _ _ _ (by decide)]
    decide
  · intro r hr
    have h1 : Reg.x1 ≠ r := fun h => hr (by simp [← h])
    have h2 : Reg.x2 ≠ r := fun h => hr (by simp [← h])
    rw [getReg_jal_x0, getReg_addi _ _ _ _ _ h2, getReg_lui _ _ _ _ h2, getReg_jal _ _ _ _ h1]

/-- The verify image's entry shim: from pc `0x1000`, four instructions (four cycles) reach `unpack_sig`
(`VF_PC_unpack_sig`) with `ra = 0x1004` and `sp = DATA_BASE`, the original state after its word 0
(`jal ra, unpack_sig`); no other register and no memory word changes. -/
theorem verify_entry_shim (s : MachineState) (hpc : s.pc = 0x1000#64) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = VF_PC_unpack_sig ∧ t.getReg .x1 = 0x1004#64 ∧
      t.getReg .x2 = DATA_BASE ∧ RegsPreserved [.x1, .x2] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hp1 : (execInstrBr s (.JAL .x1 vfCallOff)).pc = VF_PC_vf_entry_shim + BitVec.ofNat 64 (4 * 0) := by
    show s.pc + signExtend21 vfCallOff = _; rw [hpc]; decide
  have hp2 : (execInstrBr (execInstrBr s (.JAL .x1 vfCallOff)) (.LUI .x2 0x1000#20)).pc =
      VF_PC_vf_entry_shim + BitVec.ofNat 64 (4 * 1) := by
    show s.pc + signExtend21 vfCallOff + 4 = _; rw [hpc]; decide
  have hp3 : (execInstrBr (execInstrBr (execInstrBr s (.JAL .x1 vfCallOff)) (.LUI .x2 0x1000#20))
      (.ADDI .x2 .x2 spAdjust)).pc = VF_PC_vf_entry_shim + BitVec.ofNat 64 (4 * 2) := by
    show s.pc + signExtend21 vfCallOff + 4 + 4 = _; rw [hpc]; decide
  have h1 := shim_step (image := verifyImage) (s := s) (i := .JAL .x1 vfCallOff) (by
    rw [CodeAt.fetch_at codeAt_VF_start 0 _ rfl s (by rw [hpc]; decide)]; rfl) rfl rfl
  have h2 := shim_step (image := verifyImage) (i := .LUI .x2 0x1000#20) (by
    rw [CodeAt.fetch_at codeAt_VF_vf_entry_shim 0 _ rfl _ hp1]; rfl) rfl rfl
  have h3 := shim_step (image := verifyImage) (i := .ADDI .x2 .x2 spAdjust) (by
    rw [CodeAt.fetch_at codeAt_VF_vf_entry_shim 1 _ rfl _ hp2]; rfl) rfl rfl
  have h4 := shim_step (image := verifyImage) (i := .JAL .x0 vfJumpOff) (by
    rw [CodeAt.fetch_at codeAt_VF_vf_entry_shim 2 _ rfl _ hp3]; rfl) rfl rfl
  refine ⟨_, Steps.of_eq (h1.trans (h2.trans (h3.trans h4))) rfl rfl, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · show s.pc + signExtend21 vfCallOff + 4 + 4 + signExtend21 vfJumpOff = _; rw [hpc]; decide
  · rw [getReg_jal_x0, getReg_addi _ _ _ _ _ (by decide), getReg_lui _ _ _ _ (by decide),
      getReg_jal_self _ _ _ (by decide), hpc]
    decide
  · rw [getReg_jal_x0, getReg_addi_self _ _ _ _ (by decide), getReg_lui_self _ _ _ (by decide)]
    decide
  · intro r hr
    have h1 : Reg.x1 ≠ r := fun h => hr (by simp [← h])
    have h2 : Reg.x2 ≠ r := fun h => hr (by simp [← h])
    rw [getReg_jal_x0, getReg_addi _ _ _ _ _ h2, getReg_lui _ _ _ _ h2, getReg_jal _ _ _ _ h1]

end ShrincsGolfCandidate.F5d

#print axioms ShrincsGolfCandidate.F5d.denseAt_writeBytesAsWords_denseData
#print axioms ShrincsGolfCandidate.F5d.denseAt_initial_sign
#print axioms ShrincsGolfCandidate.F5d.denseAt_initial_verify
#print axioms ShrincsGolfCandidate.F5d.DenseAt.of_memEq
#print axioms ShrincsGolfCandidate.F5_2871.Machine.Base.rodataAt_initialState_sign
#print axioms ShrincsGolfCandidate.F5_2871.Machine.Base.rodataAt_initialState_verify
#print axioms ShrincsGolfCandidate.F5_2871.Machine.Base.initialState_sign_sp
#print axioms ShrincsGolfCandidate.F5_2871.Machine.Base.RodataAt.htParam
#print axioms ShrincsGolfCandidate.F5d.sign_entry_shim
#print axioms ShrincsGolfCandidate.F5d.verify_entry_shim
