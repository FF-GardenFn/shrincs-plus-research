import ShrincsGolfCandidate.F5_2871.Machine.Base

/-!
# F5d · the dense tables in machine memory (`DenseAt`)

Our own file (Apache 2.0), for the dense layer labels on the accepted 2,871-byte leader (organizer master
`de9b7034946b`, tree `F5_2871`; design `f5/SPEC.md`, layout `f5/asm/LAYOUT.md` section 2). It imports the patched
`Machine/Base.lean` (which brings `Machine.Images`, `Machine.AutoLayout` and the ranking package `F5d.DenseRank`).

* `DenseAt s`: every count `cnt (htW l) i j` (`i ≤ denseB l`, `j ≤ denseU l`) and every split prefix
  `splitPrefix l u` (`splitLo l ≤ u ≤ splitHi l`, two words, low first) is in memory at the addresses of
  LAYOUT.md section 2 (`denseCountBase`, `denseSplitBase`, defined in `Machine/Base.lean`).
* It holds in the initial state of the sign and verify images (`denseAt_initial_sign`, `denseAt_initial_verify`).
* It is preserved by any change of memory outside the tables `[0xfc6930, 0xffeca8)`: `DenseAt.of_memEq` takes the
  leader's own frame predicate `MemEqOutside ranges s t` and a check that each range lies below `0xfc6930` or at
  or above `0xffeca8`; `DenseAt.of_getMem_eq`, `DenseAt.setReg`, `DenseAt.setPC`,
  `DenseAt.writeBytesAsWords_below` are the other entry points.
* The entry shims (`sign_entry_shim`, `verify_entry_shim`): from pc `0x1000` the images reach the leader's
  post-word-0 state with `sp = DATA_BASE` (the loader's `sp` is the data base `0xfc6930`).

How the initial state is proved (`denseAt_writeBytesAsWords_denseData`), with no evaluation of the 230,264-byte list
and no kernel decision on it: `Machine.Base.getMem_writeBytesAsWords_word` reads an aligned word of the loader's
write as `bytesToWordLE` of eight bytes of the list; `DenseList` cuts windows out of appends and out of `flatMap`s
over `List.range` whose pieces have one length (Images' `denseCountRow`, `denseCountBlock`, `denseSplitBlock`, by
the lengths `Images` proves from the shape of the definitions); `bytesToWordLE_leBytes_window` reassembles a
little-endian word of `leBytes`. The tables are built in `Images` from the ranking package's own `cnt` and
`splitPrefix`, so no link lemma is needed. The only decisions are on the layer constants (`denseLayer_facts`).

Kernel cost (measured with `trace.profiler`): the kernel settles a comparison of two different closed terms that
hold the data, or a decision procedure's certificate over such terms, by evaluating the 230,264 bytes (one to two
minutes each). So the loader lemma is stated over a variable list (`loader_word`, instantiated once by
`denseTables_word`), the per-layer windows take their offsets as lengths of prefixes and never run `omega` on a
block length, and the numerals of `Images.denseLayerBlock_length_*` enter only by `rw ... at`. The file compiles in
seconds.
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

/-- The dense tables are in memory: the count `cnt (htW l) i j` at
`denseCountBase l + 8 * ((denseU l + 1) * i + j)` for `i ≤ denseB l`, `j ≤ denseU l`, and the split prefix
`splitPrefix l u` (low word, then high word) at `denseSplitBase l + 16 * (u - splitLo l)` for
`splitLo l ≤ u ≤ splitHi l`. -/
def DenseAt (s : MachineState) : Prop :=
  ∀ l : Fin 4,
    (∀ i j : Nat, i ≤ denseB l → j ≤ denseU l →
      s.getMem (BitVec.ofNat 64 (denseCountBase l + 8 * ((denseU l + 1) * i + j))) =
        BitVec.ofNat 64 (cnt (htW l) i j)) ∧
    (∀ u : Nat, splitLo l ≤ u → u ≤ splitHi l →
      s.getMem (BitVec.ofNat 64 (denseSplitBase l + 16 * (u - splitLo l))) =
          BitVec.ofNat 64 (splitPrefix l u) ∧
        s.getMem (BitVec.ofNat 64 (denseSplitBase l + 16 * (u - splitLo l) + 8)) =
          BitVec.ofNat 64 (splitPrefix l u / 2 ^ 64))

/-! ### Layout constants (small kernel decisions on the layer constants only) -/

theorem denseU_values :
    denseU 0 = 419 ∧ denseU 1 = 451 ∧ denseU 2 = 561 ∧ denseU 3 = 680 := by decide

/-- The tables start at the image data base. -/
theorem denseCountBase_ge (l : Fin 4) : 0xfc6930 ≤ denseCountBase l := by
  fin_cases l <;> decide

/-- Each count table ends where the layer's split table starts. -/
theorem denseCount_end (l : Fin 4) :
    denseCountBase l + 8 * ((denseU l + 1) * (denseB l + 1)) = denseSplitBase l := by
  fin_cases l <;> decide

/-- Each split table ends at or below the end of the tables. -/
theorem denseSplit_end (l : Fin 4) :
    denseSplitBase l + 16 * (splitHi l + 1 - splitLo l) ≤ 0xffeca8 := by
  fin_cases l <;> decide

theorem denseSplitLo_le_splitHi (l : Fin 4) : splitLo l ≤ splitHi l := by
  fin_cases l <;> decide

/-- A count entry's eight bytes lie inside the tables. -/
theorem countAddr_bounds (l : Fin 4) {i j : Nat} (hi : i ≤ denseB l) (hj : j ≤ denseU l) :
    0xfc6930 ≤ denseCountBase l + 8 * ((denseU l + 1) * i + j) ∧
      denseCountBase l + 8 * ((denseU l + 1) * i + j) + 8 ≤ 0xffeca8 := by
  have h1 : (denseU l + 1) * i ≤ (denseU l + 1) * denseB l := Nat.mul_le_mul_left _ hi
  have h2 : (denseU l + 1) * (denseB l + 1) = (denseU l + 1) * denseB l + (denseU l + 1) := Nat.mul_succ _ _
  have h3 := denseCount_end l
  have h4 := denseSplit_end l
  have h5 := denseCountBase_ge l
  constructor <;> omega

/-- A split entry's sixteen bytes lie inside the tables. -/
theorem splitAddr_bounds (l : Fin 4) {u : Nat} (h1 : splitLo l ≤ u) (h2 : u ≤ splitHi l) :
    0xfc6930 ≤ denseSplitBase l + 16 * (u - splitLo l) ∧
      denseSplitBase l + 16 * (u - splitLo l) + 16 ≤ 0xffeca8 := by
  have h3 := denseCount_end l
  have h4 := denseSplit_end l
  have h5 := denseCountBase_ge l
  constructor <;> omega

/-! ### Preservation -/

/-- `DenseAt` depends only on the memory words in `[0xfc6930, 0xffeca8)`. -/
theorem DenseAt.of_getMem_eq {s t : MachineState} (h : DenseAt s)
    (heq : ∀ a : Word, 0xfc6930 ≤ a.toNat → a.toNat < 0xffeca8 → t.getMem a = s.getMem a) :
    DenseAt t := by
  intro l
  obtain ⟨hc, hs⟩ := h l
  refine ⟨fun i j hi hj => ?_, fun u h1 h2 => ?_⟩
  · obtain ⟨b1, b2⟩ := countAddr_bounds l hi hj
    rw [heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact hc i j hi hj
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
lies below the tables or at or above their end (the leader's routine specs conclude `MemEqOutside ranges s t`; the
check is a comparison of concrete numbers). -/
theorem DenseAt.of_memEq {ranges : List (Nat × Nat)} {s t : MachineState} (h : DenseAt s)
    (hm : MemEqOutside ranges s t) (hr : ∀ rng ∈ ranges, rng.2 ≤ 0xfc6930 ∨ 0xffeca8 ≤ rng.1) :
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
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ 0xfc6930) :
    DenseAt (s.writeBytesAsWords base bs) := by
  refine h.of_getMem_eq fun a ha _ => getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at h1
  omega

/-! ### Lists: windows of appends and of `flatMap`s with pieces of one length -/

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

/-- Byte offset of layer `l`'s block (counts, then splits) in `denseTables`. -/
def denseLayerOff : Fin 4 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 49856
  | ⟨2, _⟩ => 99792
  | ⟨3, _⟩ => 161488

theorem dense_fin4_cases : ∀ l : Fin 4, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by decide

/-- The table addresses of LAYOUT.md against the offsets of the blocks (small numbers only). -/
theorem denseLayer_facts : ∀ l : Fin 4,
    denseCountBase l = 0xfc6930 + denseLayerOff l ∧
    denseSplitBase l = 0xfc6930 + denseLayerOff l + 8 * ((denseB l + 1) * (denseU l + 1)) ∧
    denseLayerOff l + (8 * ((denseB l + 1) * (denseU l + 1)) + 16 * (splitHi l + 1 - splitLo l)) ≤ 230264 ∧
    denseLayerOff l % 8 = 0 := by
  decide

/- The four per-layer windows below cut `denseTables = B0 ++ B1 ++ B2 ++ B3` (Images) at offsets written as lengths
of prefixes, and never let a decision procedure see a block length: `omega` or `decide` facing
`(denseLayerBlock 0).length` and its numeral makes the kernel evaluate the block (measured: 54 s to 130 s per
theorem). The numerals enter only by `rw ... at` in `denseTables_window`. -/
private theorem denseTables_window_0 (o c : Nat) (h : o + c ≤ (denseLayerBlock 0).length) :
    (denseTables.drop (0 + o)).take c = ((denseLayerBlock 0).drop o).take c := by
  rw [Nat.zero_add]
  unfold denseTables
  rw [DenseList.take_drop_append_left _ _
      (DenseList.le_length_append (B := denseLayerBlock 2)
        (DenseList.le_length_append (B := denseLayerBlock 1) h)),
    DenseList.take_drop_append_left _ _ (DenseList.le_length_append (B := denseLayerBlock 1) h),
    DenseList.take_drop_append_left _ _ h]

private theorem denseTables_window_1 (o c : Nat) (h : o + c ≤ (denseLayerBlock 1).length) :
    (denseTables.drop ((denseLayerBlock 0).length + o)).take c = ((denseLayerBlock 1).drop o).take c := by
  have h01 := DenseList.add_le_length_append (A := denseLayerBlock 0) h
  unfold denseTables
  rw [DenseList.take_drop_append_left _ _ (DenseList.le_length_append (B := denseLayerBlock 2) h01),
    DenseList.take_drop_append_left _ _ h01,
    DenseList.take_drop_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem denseTables_window_2 (o c : Nat) (h : o + c ≤ (denseLayerBlock 2).length) :
    (denseTables.drop ((denseLayerBlock 0 ++ denseLayerBlock 1).length + o)).take c =
      ((denseLayerBlock 2).drop o).take c := by
  have h012 := DenseList.add_le_length_append (A := denseLayerBlock 0 ++ denseLayerBlock 1) h
  unfold denseTables
  rw [DenseList.take_drop_append_left _ _ h012,
    DenseList.take_drop_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem denseTables_window_3 (o c : Nat) :
    (denseTables.drop ((denseLayerBlock 0 ++ denseLayerBlock 1 ++ denseLayerBlock 2).length + o)).take c =
      ((denseLayerBlock 3).drop o).take c := by
  unfold denseTables
  rw [DenseList.take_drop_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- A window inside layer `l`'s block of the tables. -/
theorem denseTables_window (l : Fin 4) (o c : Nat) (h : o + c ≤ (denseLayerBlock l).length) :
    (denseTables.drop (denseLayerOff l + o)).take c = ((denseLayerBlock l).drop o).take c := by
  have h0 := denseLayerBlock_length_0
  have h1 := denseLayerBlock_length_1
  have h2 := denseLayerBlock_length_2
  rcases dense_fin4_cases l with rfl | rfl | rfl | rfl
  · exact denseTables_window_0 o c h
  · have hw := denseTables_window_1 o c h
    rw [h0] at hw
    exact hw
  · have hw := denseTables_window_2 o c h
    rw [List.length_append, h0, h1] at hw
    exact hw
  · have hw := denseTables_window_3 o c
    rw [List.length_append, List.length_append, h0, h1, h2] at hw
    exact hw

/-- The eight bytes of count entry `(i, j)` in layer `l`'s count block. -/
theorem denseCountBlock_window (l : Fin 4) {i j : Nat} (hi : i ≤ denseB l) (hj : j ≤ denseU l) :
    ((denseCountBlock l).drop (8 * ((denseU l + 1) * i + j))).take 8 =
      ((leBytes 8 (cnt (htW l) i j)).drop 0).take 8 := by
  have e : 8 * ((denseU l + 1) * i + j) = (denseU l + 1) * 8 * i + 8 * j := by ring
  rw [e, denseCountBlock,
    DenseList.flatMap_range_window (fun i => denseCountRow l i) ((denseU l + 1) * 8)
      (fun i => denseCountRow_length l i) (denseB l + 1) i (8 * j) 8 (by omega) (by omega),
    denseCountRow]
  exact DenseList.flatMap_range_window (fun j => leBytes 8 (cnt (htW l) i j)) 8
    (fun _ => leBytes_length _ _) (denseU l + 1) j 0 8 (by omega) (by omega)

/-- The eight bytes at `r` (`r = 0` or `8`) of split entry `splitLo l + k` in layer `l`'s split block. -/
theorem denseSplitBlock_window (l : Fin 4) {k r : Nat} (hk : k < splitHi l + 1 - splitLo l) (hr : r + 8 ≤ 16) :
    ((denseSplitBlock l).drop (16 * k + r)).take 8 =
      ((leBytes 16 (splitPrefix l (splitLo l + k))).drop r).take 8 := by
  rw [denseSplitBlock]
  exact DenseList.flatMap_range_window (fun k => leBytes 16 (splitPrefix l (splitLo l + k))) 16
    (fun _ => leBytes_length _ _) (splitHi l + 1 - splitLo l) k r 8 hk hr

/-- The word at table offset `off` (a multiple of 8) after the loader wrote `T ++ 4104 zeros ++ rodataBytes`, for
any `T` of the tables' length. Stated over a variable list: the kernel then never meets a closed term holding the
230,264 table bytes in a comparison it could settle by evaluating them (it did, 130 s, when this was stated and
proved for `denseData` directly). -/
theorem loader_word (s : MachineState) (T : List Byte) (hT : T.length = 230264) (off : Nat)
    (h8 : off % 8 = 0) (hoff : off + 8 ≤ 230264) :
    (s.writeBytesAsWords IMAGE_DATA_BASE (T ++ List.replicate 4104 (0#8 : Byte) ++ rodataBytes)).getMem
        (BitVec.ofNat 64 (0xfc6930 + off)) =
      bytesToWordLE ((T.drop off).take 8) := by
  have hlen : (T ++ List.replicate 4104 (0#8 : Byte) ++ rodataBytes).length = 235216 := by
    rw [List.length_append, List.length_append, hT, List.length_replicate, rodataBytes_length]
  have hk := getMem_writeBytesAsWords_word s IMAGE_DATA_BASE (T ++ List.replicate 4104 (0#8 : Byte) ++ rodataBytes)
    (by rw [IMAGE_DATA_BASE_toNat, hlen]; decide) (off / 8) (by rw [hlen]; omega)
  have haddr : IMAGE_DATA_BASE + BitVec.ofNat 64 (8 * (off / 8)) = BitVec.ofNat 64 (0xfc6930 + off) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, IMAGE_DATA_BASE_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hoff8 : 8 * (off / 8) = off := by omega
  rw [haddr, hoff8] at hk
  rw [hk, DenseList.take_drop_append_left _ _ (by rw [List.length_append, hT, List.length_replicate]; omega),
    DenseList.take_drop_append_left _ _ (by rw [hT]; omega)]

/-- The word at table offset `off` (a multiple of 8) after the loader wrote the image data. -/
theorem denseTables_word (s : MachineState) (off : Nat) (h8 : off % 8 = 0) (hoff : off + 8 ≤ 230264) :
    (s.writeBytesAsWords IMAGE_DATA_BASE denseData).getMem (BitVec.ofNat 64 (0xfc6930 + off)) =
      bytesToWordLE ((denseTables.drop off).take 8) :=
  loader_word s denseTables denseTables_length off h8 hoff

/-! ### The loader writes the tables -/

/-- The loader's write of the image data puts every table entry at its address. -/
theorem denseAt_writeBytesAsWords_denseData (s : MachineState) :
    DenseAt (s.writeBytesAsWords IMAGE_DATA_BASE denseData) := by
  intro l
  obtain ⟨hcb, hsb, hend, hal⟩ := denseLayer_facts l
  have hcbl : (denseCountBlock l).length = 8 * ((denseB l + 1) * (denseU l + 1)) := by
    rw [denseCountBlock_length]; ring
  have hsbl : (denseSplitBlock l).length = 16 * (splitHi l + 1 - splitLo l) := by
    rw [denseSplitBlock_length, Nat.mul_comm]
  have hlbl : (denseLayerBlock l).length =
      8 * ((denseB l + 1) * (denseU l + 1)) + 16 * (splitHi l + 1 - splitLo l) := by
    rw [denseLayerBlock, List.length_append, hcbl, hsbl]
  refine ⟨fun i j hi hj => ?_, fun u h1 h2 => ?_⟩
  · -- a count entry
    have hrow : (denseU l + 1) * i ≤ (denseU l + 1) * denseB l := Nat.mul_le_mul_left _ hi
    have hBU : (denseB l + 1) * (denseU l + 1) = (denseU l + 1) * denseB l + (denseU l + 1) := by ring
    have hin : 8 * ((denseU l + 1) * i + j) + 8 ≤ (denseCountBlock l).length := by rw [hcbl]; omega
    have haddr : denseCountBase l + 8 * ((denseU l + 1) * i + j) =
        0xfc6930 + (denseLayerOff l + 8 * ((denseU l + 1) * i + j)) := by omega
    have hw := denseTables_word s (denseLayerOff l + 8 * ((denseU l + 1) * i + j)) (by omega) (by omega)
    have hwin := denseTables_window l (8 * ((denseU l + 1) * i + j)) 8 (by rw [hlbl]; omega)
    rw [haddr, hw, hwin, denseLayerBlock, DenseList.take_drop_append_left _ _ hin,
      denseCountBlock_window l hi hj, bytesToWordLE_leBytes_window 8 _ 0 (by omega), Nat.mul_zero,
      Nat.pow_zero, Nat.div_one]
  · -- a split entry, both words
    have hk : u - splitLo l < splitHi l + 1 - splitLo l := by omega
    have hoff : ∀ r : Nat, r % 8 = 0 → r + 8 ≤ 16 →
        (s.writeBytesAsWords IMAGE_DATA_BASE denseData).getMem
          (BitVec.ofNat 64 (denseSplitBase l + 16 * (u - splitLo l) + r)) =
        BitVec.ofNat 64 (splitPrefix l u / 2 ^ (8 * r)) := by
      intro r hr8 hr
      have haddr : denseSplitBase l + 16 * (u - splitLo l) + r =
          0xfc6930 + (denseLayerOff l + ((denseCountBlock l).length + (16 * (u - splitLo l) + r))) := by
        rw [hcbl]; omega
      have hw := denseTables_word s (denseLayerOff l + ((denseCountBlock l).length + (16 * (u - splitLo l) + r)))
        (by rw [hcbl]; omega) (by rw [hcbl]; omega)
      have hwin := denseTables_window l ((denseCountBlock l).length + (16 * (u - splitLo l) + r)) 8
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

/-- `DenseAt` in the sign image's initial state. -/
theorem denseAt_initial_sign (sk : SecretKey) (msg : Message) :
    DenseAt (initialState submission .sign (sk, msg)) := by
  rw [initialState_sign_eq]
  have h1 := denseAt_writeBytesAsWords_denseData Riscv.initialMachine
  have h2 := h1.writeBytesAsWords_below 0#64 (bytes sk) (by simp [bytes])
  have h3 := h2.writeBytesAsWords_below 48#64 (bytes msg) (by simp [bytes])
  exact h3.setReg .x2 IMAGE_DATA_BASE

/-- `DenseAt` in the verify image's initial state. -/
theorem denseAt_initial_verify (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    DenseAt (initialState submission .verify (msg, pk, raw)) := by
  rw [initialState_verify_eq]
  have h1 := denseAt_writeBytesAsWords_denseData Riscv.initialMachine
  have h2 := h1.writeBytesAsWords_below 48#64 (bytes msg) (by simp [bytes])
  have h3 := h2.writeBytesAsWords_below 32#64 (bytes pk) (by simp [bytes])
  have h4 := h3.writeBytesAsWords_below 80#64 (bytes raw) (by simp [bytes, SIG_BYTES])
  exact h4.setReg .x2 IMAGE_DATA_BASE

/-! ### The entry shims (f5/asm/LAYOUT.md section 3)

The loader starts `sp` at the image data base `0xfc6930`; the leader's code expects `sp = DATA_BASE = 0xfffcb0`.
Sign: word 0 is `jal zero, 0x1554`; there `lui sp, 0x1000; addi sp, sp, -848; lui t0, 0x1` (the displaced word 0);
`jal zero, 0x1004`. Verify: word 0 is `jal ra, 0x14e8`; there `lui sp, 0x1000; addi sp, sp, -848;
jal zero, unpack_sig` (`0x16ac`), which returns to `0x1004` through `ra`. The two lemmas give the state the leader's
code then starts from: the leader's state after its word 0, with `sp = DATA_BASE`. -/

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

/-- The sign image's entry shim: from pc `0x1000`, five instructions (five cycles) reach pc `0x1004` with
`sp = DATA_BASE` and `t0 = 0x1000` (the effect of the leader's word 0, `lui t0, 0x1`); no other register and no
memory word changes. -/
theorem sign_entry_shim (s : MachineState) (hpc : s.pc = 0x1000#64) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = 0x1004#64 ∧ t.getReg .x2 = DATA_BASE ∧
      t.getReg .x5 = 0x1000#64 ∧ RegsPreserved [.x2, .x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hp1 : (execInstrBr s (.JAL .x0 1364#21)).pc = 0x1554#64 + BitVec.ofNat 64 (4 * 0) := by
    show s.pc + signExtend21 1364#21 = _; rw [hpc]; decide
  have hp2 : (execInstrBr (execInstrBr s (.JAL .x0 1364#21)) (.LUI .x2 0x1000#20)).pc =
      0x1554#64 + BitVec.ofNat 64 (4 * 1) := by
    show s.pc + signExtend21 1364#21 + 4 = _; rw [hpc]; decide
  have hp3 : (execInstrBr (execInstrBr (execInstrBr s (.JAL .x0 1364#21)) (.LUI .x2 0x1000#20))
      (.ADDI .x2 .x2 0xcb0#12)).pc = 0x1554#64 + BitVec.ofNat 64 (4 * 2) := by
    show s.pc + signExtend21 1364#21 + 4 + 4 = _; rw [hpc]; decide
  have hp4 : (execInstrBr (execInstrBr (execInstrBr (execInstrBr s (.JAL .x0 1364#21))
      (.LUI .x2 0x1000#20)) (.ADDI .x2 .x2 0xcb0#12)) (.LUI .x5 1#20)).pc =
      0x1554#64 + BitVec.ofNat 64 (4 * 3) := by
    show s.pc + signExtend21 1364#21 + 4 + 4 + 4 = _; rw [hpc]; decide
  have h1 := shim_step (image := signImage) (s := s) (i := .JAL .x0 1364#21) (by
    rw [CodeAt.fetch_at codeAt_SG_start 0 0x5540006f#32 rfl s (by rw [hpc]; decide)]; rfl) rfl rfl
  have h2 := shim_step (image := signImage) (i := .LUI .x2 0x1000#20) (by
    rw [CodeAt.fetch_at codeAt_SG_sg_entry_shim 0 0x01000137#32 rfl _ hp1]; rfl) rfl rfl
  have h3 := shim_step (image := signImage) (i := .ADDI .x2 .x2 0xcb0#12) (by
    rw [CodeAt.fetch_at codeAt_SG_sg_entry_shim 1 0xcb010113#32 rfl _ hp2]; rfl) rfl rfl
  have h4 := shim_step (image := signImage) (i := .LUI .x5 1#20) (by
    rw [CodeAt.fetch_at codeAt_SG_sg_entry_shim 2 0x000012b7#32 rfl _ hp3]; rfl) rfl rfl
  have h5 := shim_step (image := signImage) (i := .JAL .x0 2095780#21) (by
    rw [CodeAt.fetch_at codeAt_SG_sg_entry_shim 3 0xaa5ff06f#32 rfl _ hp4]; rfl) rfl rfl
  refine ⟨_, Steps.of_eq (h1.trans (h2.trans (h3.trans (h4.trans h5)))) rfl rfl, ?_, ?_, ?_, ?_,
    fun _ => rfl⟩
  · show s.pc + signExtend21 1364#21 + 4 + 4 + 4 + signExtend21 2095780#21 = _; rw [hpc]; decide
  · rw [getReg_jal_x0, getReg_lui _ _ _ _ (by decide), getReg_addi_self _ _ _ _ (by decide),
      getReg_lui_self _ _ _ (by decide)]
    decide
  · rw [getReg_jal_x0, getReg_lui_self _ _ _ (by decide)]
    decide
  · intro r hr
    have h2 : Reg.x2 ≠ r := fun h => hr (by simp [← h])
    have h5 : Reg.x5 ≠ r := fun h => hr (by simp [← h])
    rw [getReg_jal_x0, getReg_lui _ _ _ _ h5, getReg_addi _ _ _ _ _ h2, getReg_lui _ _ _ _ h2,
      getReg_jal_x0]

/-- The verify image's entry shim: from pc `0x1000`, four instructions (four cycles) reach `unpack_sig`
(`0x16ac`) with `ra = 0x1004` and `sp = DATA_BASE`, the leader's state after its word 0 (`jal ra, unpack_sig`);
no other register and no memory word changes. -/
theorem verify_entry_shim (s : MachineState) (hpc : s.pc = 0x1000#64) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = 0x16ac#64 ∧ t.getReg .x1 = 0x1004#64 ∧
      t.getReg .x2 = DATA_BASE ∧ RegsPreserved [.x1, .x2] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hp1 : (execInstrBr s (.JAL .x1 1256#21)).pc = 0x14e8#64 + BitVec.ofNat 64 (4 * 0) := by
    show s.pc + signExtend21 1256#21 = _; rw [hpc]; decide
  have hp2 : (execInstrBr (execInstrBr s (.JAL .x1 1256#21)) (.LUI .x2 0x1000#20)).pc =
      0x14e8#64 + BitVec.ofNat 64 (4 * 1) := by
    show s.pc + signExtend21 1256#21 + 4 = _; rw [hpc]; decide
  have hp3 : (execInstrBr (execInstrBr (execInstrBr s (.JAL .x1 1256#21)) (.LUI .x2 0x1000#20))
      (.ADDI .x2 .x2 0xcb0#12)).pc = 0x14e8#64 + BitVec.ofNat 64 (4 * 2) := by
    show s.pc + signExtend21 1256#21 + 4 + 4 = _; rw [hpc]; decide
  have h1 := shim_step (image := verifyImage) (s := s) (i := .JAL .x1 1256#21) (by
    rw [CodeAt.fetch_at codeAt_VF_start 0 0x4e8000ef#32 rfl s (by rw [hpc]; decide)]; rfl) rfl rfl
  have h2 := shim_step (image := verifyImage) (i := .LUI .x2 0x1000#20) (by
    rw [CodeAt.fetch_at codeAt_VF_vf_entry_shim 0 0x01000137#32 rfl _ hp1]; rfl) rfl rfl
  have h3 := shim_step (image := verifyImage) (i := .ADDI .x2 .x2 0xcb0#12) (by
    rw [CodeAt.fetch_at codeAt_VF_vf_entry_shim 1 0xcb010113#32 rfl _ hp2]; rfl) rfl rfl
  have h4 := shim_step (image := verifyImage) (i := .JAL .x0 444#21) (by
    rw [CodeAt.fetch_at codeAt_VF_vf_entry_shim 2 0x1bc0006f#32 rfl _ hp3]; rfl) rfl rfl
  refine ⟨_, Steps.of_eq (h1.trans (h2.trans (h3.trans h4))) rfl rfl, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · show s.pc + signExtend21 1256#21 + 4 + 4 + signExtend21 444#21 = _; rw [hpc]; decide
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
