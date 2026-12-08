import ShrincsGolfCandidate.F5_2871.Machine.WotsLeafSignProof

/-!
# gc-F5 sign: shared top-table definitions (`GcSignDefs.lean`)

The signer builds the layer-3 tree (tree address `0`) once before the salt walk (`gc_tb`) into a
heap-ordered table at `TBL_BASE = 0x20000`: node `(k, j)` (height `k ≤ 7`, index `j < 2^(8-k)`) sits at
heap index `tblIdx k j = 2^(8-k) + j`, i.e. at `TBL_BASE + 32 * tblIdx k j`, as three words
`(lo64, hi61, quint)` (the `NarrNodeM` layout). The root (heap index 1) is never built.
The gate hook (`gc_gx`) reads `T7[b ^^^ 1].lo64` and layer 3 (`gc_l3`) reads its sibling leaf and
auth path from the table.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.GcSignDefs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base

abbrev TBL_BASE : Word := 0x20000#64

/-- Byte range written by `gc_tb` (heap indices `2 .. 511`). -/
abbrev TBL_LO : Nat := 0x20040
abbrev TBL_HI : Nat := 0x24000

/-- Heap index of top-tree node `(k, j)`. -/
def tblIdx (k j : Nat) : Nat := 2 ^ (8 - k) + j

/-- One table entry (stride 32 bytes: `+0 = lo`, `+8 = hi`, `+16 = q`). -/
def TblNode (s : MachineState) (i : Nat) (n : NodeM) : Prop :=
  s.getMem (TBL_BASE + BitVec.ofNat 64 (32 * i)) = n.1 ∧
  s.getMem (TBL_BASE + BitVec.ofNat 64 (32 * i + 8)) = n.2.1.zeroExtend 64 ∧
  s.getMem (TBL_BASE + BitVec.ofNat 64 (32 * i + 16)) = quint64 n.2.2

/-- The whole table (heights `0..7`) is in memory. -/
def TblAt (s : MachineState) (tbl : Nat → Nat → NodeM) : Prop :=
  ∀ k j, k ≤ 7 → j < 2 ^ (8 - k) → TblNode s (tblIdx k j) (tbl k j)

/-- The table holds the layer-3 tree (tree address `0`) under oracle `h`. -/
def TblVals (h : Hash) (skSeed : Node) (tbl : Nat → Nat → NodeM) : Prop :=
  ∀ k j, k ≤ 7 → j < 2 ^ (8 - k) → tbl k j = xmssNodeMF h skSeed ⟨3, by decide⟩ 0#64 k j

theorem tblIdx_bounds (k j : Nat) (hk : k ≤ 7) (hj : j < 2 ^ (8 - k)) :
    2 ≤ tblIdx k j ∧ tblIdx k j < 512 := by
  unfold tblIdx
  have h1 : 2 ≤ 2 ^ (8 - k) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (8 - k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (8 - k) ≤ 256 := by
    calc 2 ^ (8 - k) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 256 := by norm_num
  omega

theorem tblAddr_toNat (i off : Nat) (hi : i < 512) (hoff : off < 32) :
    (TBL_BASE + BitVec.ofNat 64 (32 * i + off)).toNat = 0x20000 + 32 * i + off := by
  have h1 : (BitVec.ofNat 64 (32 * i + off)).toNat = 32 * i + off := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : TBL_BASE.toNat = 0x20000 := rfl
  rw [BitVec.toNat_add, h1, h2, Nat.mod_eq_of_lt (by omega : 0x20000 + (32 * i + off) < 2 ^ 64)]; omega

/-- `TblNode` survives any frame whose ranges avoid `[TBL_LO, TBL_HI)`. -/
theorem TblNode.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {i : Nat} {n : NodeM}
    (h : TblNode s i n) (hm : MemEqOutside ranges s t) (hi2 : 2 ≤ i) (hi : i < 512)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ TBL_LO ∨ TBL_HI ≤ rng.1) : TblNode t i n := by
  have hout : ∀ off, off < 32 → ∀ rng ∈ ranges,
      (TBL_BASE + BitVec.ofNat 64 (32 * i + off)).toNat < rng.1 ∨
        rng.2 ≤ (TBL_BASE + BitVec.ofNat 64 (32 * i + off)).toNat := by
    intro off hoff rng hrng
    rw [tblAddr_toNat i off hi hoff]
    rcases hr rng hrng with h1 | h1
    · right; unfold TBL_LO at h1; omega
    · left; unfold TBL_HI at h1; omega
  refine ⟨?_, ?_, ?_⟩
  · have := hm _ (hout 0 (by norm_num)); rw [Nat.add_zero] at this; rw [this]; exact h.1
  · rw [hm _ (hout 8 (by norm_num))]; exact h.2.1
  · rw [hm _ (hout 16 (by norm_num))]; exact h.2.2

theorem TblAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {tbl : Nat → Nat → NodeM} (h : TblAt s tbl) (hm : MemEqOutside ranges s t)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ TBL_LO ∨ TBL_HI ≤ rng.1) : TblAt t tbl := fun k j hk hj =>
  have hb := tblIdx_bounds k j hk hj
  (h k j hk hj).of_memEqOutside hm hb.1 hb.2 hr

theorem TblAt.of_getMem_eq {s t : MachineState} {tbl : Nat → Nat → NodeM} (h : TblAt s tbl)
    (hm : ∀ a, t.getMem a = s.getMem a) : TblAt t tbl := fun k j hk hj =>
  ⟨(hm _).trans (h k j hk hj).1, (hm _).trans (h k j hk hj).2.1, (hm _).trans (h k j hk hj).2.2⟩

end ShrincsGolfCandidate.F5_2871.Machine.GcSignDefs
