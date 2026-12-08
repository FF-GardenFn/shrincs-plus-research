import ShrincsGolfCandidate.M167_2832.Machine.Base
import ShrincsGolfCandidate.M167_2832.BgsCode
import ShrincsGolfCandidate.M167_2832.Codec

/-!
# `M167_2832` Static RODATA Table Specification (`Rodata.lean`)

Proves `RodataAt s` for the 1,040-byte read-only table at `DATA_BASE = 0xfffbf0`
and gives typed word/byte accessors for:
- `HT_META[0..3]` (`+0x000..+0x1ff`)
- `HMSG_CONSTS` (`+0x200..+0x23f`)
- `BGS_META[0..2]` (`+0x240..+0x25f`)
- `SW_TABLES` (`+0x260..+0x3bf`, `BgsCode.sw` suffix counts)
- `SMALL_HEAD[0..9]` (`+0x3c0..+0x40f`)
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rodata

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2822.Machine
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base

abbrev RODATA_LO   : Nat := 0xfffbf0
abbrev RODATA_SIZE : Nat := 1040

theorem DATA_BASE_toNat : DATA_BASE.toNat = RODATA_LO := rfl
/-- Length of the data bound to both row images. -/
theorem rodataBytes_length : SVImages.svRodata.length = 1040 := by decide +kernel

/-- The 1,040-byte read-only data segment is intact at `DATA_BASE = 0xfffbf0`. -/
def RodataAt (s : MachineState) : Prop :=
  ∀ i < 1040, s.getByte (DATA_BASE + BitVec.ofNat 64 i) = SVImages.svRodata.getD i 0#8

theorem rodata_addr_toNat (i : Nat) (hi : i < 1040) :
    (DATA_BASE + BitVec.ofNat 64 i).toNat = RODATA_LO + i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega

theorem RodataAt.of_writeBytesAsWords (s : MachineState) :
    RodataAt (s.writeBytesAsWords DATA_BASE SVImages.svRodata) := by
  intro i hi
  have hlen := rodataBytes_length
  rw [getByte_writeBytesAsWords_eq s DATA_BASE SVImages.svRodata (by rw [DATA_BASE_toNat]; decide)
    (by rw [DATA_BASE_toNat, hlen]; decide) i (by omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem RodataAt.of_getMem_eq {s t : MachineState} (h : RodataAt s)
    (heq : ∀ a : Word, RODATA_LO ≤ a.toNat → t.getMem a = s.getMem a) : RodataAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, rodata_addr_toNat i hi, RODATA_LO]; omega

theorem RodataAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : RodataAt s) (hm : MemEqOutside ranges s t) (hr : ∀ rng ∈ ranges, rng.2 ≤ RODATA_LO) :
    RodataAt t :=
  h.of_getMem_eq fun a ha => hm a fun rng hrng => Or.inr (by have := hr rng hrng; omega)

theorem RodataAt.setReg {s : MachineState} (h : RodataAt s) (r : Reg) (v : Word) :
    RodataAt (s.setReg r v) := h.of_getMem_eq fun _ _ => MachineState.getMem_setReg

theorem RodataAt.setPC {s : MachineState} (h : RodataAt s) (p : Word) :
    RodataAt (s.setPC p) := h.of_getMem_eq fun _ _ => MachineState.getMem_setPC

theorem RodataAt.writeBytesAsWords_below {s : MachineState} (h : RodataAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ RODATA_LO) :
    RodataAt (s.writeBytesAsWords base bs) := by
  refine h.of_getMem_eq fun a ha => getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by unfold RODATA_LO at hb; omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by unfold RODATA_LO at hb; omega)] at h1; omega

/-- Reconstruct an aligned 64-bit word from 8 consecutive bytes in `SVImages.svRodata`. -/
def rodataWord (k : Nat) : Word :=
  bytesToWordLE ((SVImages.svRodata.drop (8 * k)).take 8)

theorem RodataAt.getMem_word {s : MachineState} (h : RodataAt s) (k : Nat) (hk : 8 * k + 8 ≤ 1040) :
    s.getMem (DATA_BASE + BitVec.ofNat 64 (8 * k)) = rodataWord k := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  set b := j / 8; set r := j % 8
  have hb : b < 8 := by omega
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have h1 := getByte_aligned_eq s DATA_BASE (by rw [DATA_BASE_toNat]; decide) k b hb
    (by rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
  have haddr : BitVec.ofNat 64 (DATA_BASE.toNat + (8 * k + b)) = DATA_BASE + BitVec.ofNat 64 (8 * k + b) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [haddr, h (8 * k + b) (by omega)] at h1
  have h2 := extractByte_bytesToWordLE ((SVImages.svRodata.drop (8 * k)).take 8) b hb
  have hget : ((SVImages.svRodata.drop (8 * k)).take 8)[b]?.getD 0 = SVImages.svRodata.getD (8 * k + b) 0#8 := by
    rw [List.getElem?_take_of_lt hb, List.getElem?_drop, List.getD_eq_getElem?_getD]; rfl
  rw [hget] at h2
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD r) (h1.symm.trans h2.symm)
  rw [extractByte_getLsbD, extractByte_getLsbD] at hbit
  simp only [hr, decide_true, Bool.true_and, show b * 8 + r = j by omega] at hbit
  exact hbit

/-! ### Barrett Reciprocals & HT Metadata (`+0x000..+0x1ff`) -/

abbrev BARRETT_M0 : Nat := 0x9ceae12d3ca197e9
abbrev BARRETT_M2 : Nat := 0x81c51724c3b189c6

def htBarrettM : Nat → Nat
  | 2 => BARRETT_M2
  | _ => BARRETT_M0

def htDp0Base : Nat → Word
  | 2 => ADDR_DP0_B
  | _ => ADDR_DP0_A

def htChainNarrOff : Nat → Nat
  | 0 => 51 | 1 => 72 | 2 => 93 | _ => 113

def htMerkleNarrOff : Nat → Nat
  | 0 => 138 | 1 => 147 | 2 => 156 | _ => 164

theorem barrettM_eq_div (ly : Nat) : htBarrettM ly = 2 ^ 175 / N_HTX ly := by
  rcases ly with _ | _ | _ | _ | k <;>
    (simp only [htBarrettM, N_HTX]; decide)

/-- Exact `HT_META[ly]` table lookup for `ly ∈ 0..3`. -/
theorem RodataAt.htMeta {s : MachineState} (h : RodataAt s) (ly : Nat) (hly : ly < 4) :
    let base := DATA_BASE + BitVec.ofNat 64 (128 * ly)
    s.getMem base = BitVec.ofNat 64 (htHeight ly) ∧
    s.getMem (base + 8#64) = BitVec.ofNat 64 (htN ly) ∧
    s.getMem (base + 16#64) = BitVec.ofNat 64 (htBitOffset ly) ∧
    s.getMem (base + 24#64) = BitVec.ofNat 64 (htL ly) ∧
    s.getMem (base + 32#64) = BitVec.ofNat 64 (htW ly) ∧
    s.getMem (base + 40#64) = BitVec.ofNat 64 (htV ly) ∧
    s.getMem (base + 48#64) = BitVec.ofNat 64 (htCarryT ly) ∧
    s.getMem (base + 56#64) = BitVec.ofNat 64 (htMaxCtr ly) ∧
    s.getMem (base + 64#64) = BitVec.ofNat 64 (K_HIT_144 * htCarryT ly) ∧
    s.getMem (base + 72#64) = BitVec.ofNat 64 (N_HTX ly % 2 ^ 64) ∧
    s.getMem (base + 80#64) = BitVec.ofNat 64 (N_HTX ly / 2 ^ 64) ∧
    s.getMem (base + 88#64) = BitVec.ofNat 64 (htBarrettM ly) ∧
    s.getMem (base + 96#64) = htDp0Base ly ∧
    s.getMem (base + 104#64) = BitVec.ofNat 64 (htHalfL0 ly) ∧
    s.getMem (base + 112#64) = BitVec.ofNat 64 (htChainNarrOff ly) ∧
    s.getMem (base + 120#64) = BitVec.ofNat 64 (htMerkleNarrOff ly) := by
  have gw : ∀ j < 16, s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 (8 * j)) =
      rodataWord (16 * ly + j) := by
    intro j hj
    have heq : DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 (8 * j) =
        DATA_BASE + BitVec.ofNat 64 (8 * (16 * ly + j)) := by
      rw [BitVec.add_assoc]; congr 1; rw [bv_ofNat_add]; congr 1; omega
    rw [heq]; exact h.getMem_word (16 * ly + j) (by omega)
  have hval : ∀ (l : Fin 4) (j : Fin 16),
      rodataWord (16 * l.val + j.val) =
        match j.val with
        | 0 => BitVec.ofNat 64 (htHeight l.val)
        | 1 => BitVec.ofNat 64 (htN l.val)
        | 2 => BitVec.ofNat 64 (htBitOffset l.val)
        | 3 => BitVec.ofNat 64 (htL l.val)
        | 4 => BitVec.ofNat 64 (htW l.val)
        | 5 => BitVec.ofNat 64 (htV l.val)
        | 6 => BitVec.ofNat 64 (htCarryT l.val)
        | 7 => BitVec.ofNat 64 (htMaxCtr l.val)
        | 8 => BitVec.ofNat 64 (K_HIT_144 * htCarryT l.val)
        | 9 => BitVec.ofNat 64 (N_HTX l.val % 2 ^ 64)
        | 10 => BitVec.ofNat 64 (N_HTX l.val / 2 ^ 64)
        | 11 => BitVec.ofNat 64 (htBarrettM l.val)
        | 12 => htDp0Base l.val
        | 13 => BitVec.ofNat 64 (htHalfL0 l.val)
        | 14 => BitVec.ofNat 64 (htChainNarrOff l.val)
        | _ => BitVec.ofNat 64 (htMerkleNarrOff l.val) := by
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := gw 0 (by decide); rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h0
    rw [h0]; exact hval ⟨ly, hly⟩ ⟨0, by decide⟩
  · rw [gw 1 (by decide)]; exact hval ⟨ly, hly⟩ ⟨1, by decide⟩
  · rw [gw 2 (by decide)]; exact hval ⟨ly, hly⟩ ⟨2, by decide⟩
  · rw [gw 3 (by decide)]; exact hval ⟨ly, hly⟩ ⟨3, by decide⟩
  · rw [gw 4 (by decide)]; exact hval ⟨ly, hly⟩ ⟨4, by decide⟩
  · rw [gw 5 (by decide)]; exact hval ⟨ly, hly⟩ ⟨5, by decide⟩
  · rw [gw 6 (by decide)]; exact hval ⟨ly, hly⟩ ⟨6, by decide⟩
  · rw [gw 7 (by decide)]; exact hval ⟨ly, hly⟩ ⟨7, by decide⟩
  · rw [gw 8 (by decide)]; exact hval ⟨ly, hly⟩ ⟨8, by decide⟩
  · rw [gw 9 (by decide)]; exact hval ⟨ly, hly⟩ ⟨9, by decide⟩
  · rw [gw 10 (by decide)]; exact hval ⟨ly, hly⟩ ⟨10, by decide⟩
  · rw [gw 11 (by decide)]; exact hval ⟨ly, hly⟩ ⟨11, by decide⟩
  · rw [gw 12 (by decide)]; exact hval ⟨ly, hly⟩ ⟨12, by decide⟩
  · rw [gw 13 (by decide)]; exact hval ⟨ly, hly⟩ ⟨13, by decide⟩
  · rw [gw 14 (by decide)]; exact hval ⟨ly, hly⟩ ⟨14, by decide⟩
  · rw [gw 15 (by decide)]; exact hval ⟨ly, hly⟩ ⟨15, by decide⟩

/-! ### `HMSG_CONSTS` (`+0x200..+0x23f`) -/

theorem RodataAt.hmsgConsts {s : MachineState} (h : RodataAt s) :
    let base := DATA_BASE + RO_HMSG_CONSTS
    s.getMem base = BitVec.ofNat 64 HMSG_M1_LIM ∧
    s.getMem (base + 8#64) = BitVec.ofNat 64 HMSG_M2_LIM ∧
    s.getMem (base + 16#64) = BitVec.ofNat 64 HMSG_M1_BASE ∧
    s.getMem (base + 24#64) = BitVec.ofNat 64 HMSG_NM5 ∧
    s.getMem (base + 32#64) = BitVec.ofNat 64 HMSG_Q2 ∧
    s.getMem (base + 40#64) = BitVec.ofNat 64 HMSG_GATE_LIM ∧
    s.getMem (base + 48#64) = BitVec.ofNat 64 HMSG_T_MSG ∧
    s.getMem (base + 56#64) = BitVec.ofNat 64 HMSG_POS_ODD := by
  have gw : ∀ j < 8, s.getMem (DATA_BASE + RO_HMSG_CONSTS + BitVec.ofNat 64 (8 * j)) =
      rodataWord (64 + j) := by
    intro j hj
    have heq : DATA_BASE + RO_HMSG_CONSTS + BitVec.ofNat 64 (8 * j) =
        DATA_BASE + BitVec.ofNat 64 (8 * (64 + j)) := by
      rw [BitVec.add_assoc]; congr 1
      change BitVec.ofNat 64 0x200 + BitVec.ofNat 64 (8 * j) = _
      rw [bv_ofNat_add]; congr 1; omega
    rw [heq]; exact h.getMem_word (64 + j) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := gw 0 (by decide); rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h0
    rw [h0]; decide +kernel
  · rw [gw 1 (by decide)]; decide +kernel
  · rw [gw 2 (by decide)]; decide +kernel
  · rw [gw 3 (by decide)]; decide +kernel
  · rw [gw 4 (by decide)]; decide +kernel
  · rw [gw 5 (by decide)]; decide +kernel
  · rw [gw 6 (by decide)]; decide +kernel
  · rw [gw 7 (by decide)]; decide +kernel

/-! ### `BGS_META` (`+0x240..+0x25f`) and `SW_TABLES` (`+0x260..+0x3bf`) -/

def bgsShapeOf : Nat → BgsShape
  | 0 => shape0
  | 1 => shapeM
  | _ => shapeL

def bgsSwRowOf : Nat → Nat
  | 0 => 0
  | 1 => 4
  | _ => 8

theorem RodataAt.bgsMeta_cap {s : MachineState} (h : RodataAt s)
    (sh : Nat) (hsh : sh < 3) (d : Nat) (hd : d < (bgsShapeOf sh).m) :
    s.getByte (DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh + d)) =
      BitVec.ofNat 8 ((bgsShapeOf sh).caps ⟨d, hd⟩) := by
  have heq : DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh + d) =
      DATA_BASE + BitVec.ofNat 64 (0x240 + 8 * sh + d) := by
    rw [BitVec.add_assoc]; congr 1
    change BitVec.ofNat 64 0x240 + BitVec.ofNat 64 (8 * sh + d) = _
    rw [bv_ofNat_add]; congr 1; omega
  have hd4 : d < 4 := by
    rcases sh with _ | _ | _ | k
    · simpa [bgsShapeOf, shape0] using hd
    · simpa [bgsShapeOf, shapeM] using hd
    · have : d < 3 := by simpa [bgsShapeOf, shapeL] using hd
      omega
    · omega
  rw [heq, h _ (by omega)]
  have hchk : ∀ (si : Fin 3) (j : Fin 4), (hj : j.val < (bgsShapeOf si.val).m) →
      SVImages.svRodata.getD (0x240 + 8 * si.val + j.val) 0#8 =
        BitVec.ofNat 8 ((bgsShapeOf si.val).caps ⟨j.val, hj⟩) := by
    decide +kernel
  exact hchk ⟨sh, hsh⟩ ⟨d, hd4⟩ hd

theorem RodataAt.bgsMeta_fields {s : MachineState} (h : RodataAt s) (sh : Nat) (hsh : sh < 3) :
    let base := DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh)
    s.getByte (base + 4#64) = BitVec.ofNat 8 (bgsShapeOf sh).m ∧
    s.getByte (base + 5#64) = BitVec.ofNat 8 (bgsShapeOf sh).E ∧
    s.getByte (base + 6#64) = BitVec.ofNat 8 (bgsSwRowOf sh) := by
  have gb : ∀ off < 8, s.getByte (DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh) + BitVec.ofNat 64 off) =
      SVImages.svRodata.getD (0x240 + 8 * sh + off) 0#8 := by
    intro off hoff
    have heq : DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh) + BitVec.ofNat 64 off =
        DATA_BASE + BitVec.ofNat 64 (0x240 + 8 * sh + off) := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
      change BitVec.ofNat 64 0x240 + (BitVec.ofNat 64 (8 * sh) + BitVec.ofNat 64 off) = _
      rw [bv_ofNat_add, bv_ofNat_add]; congr 1; omega
    rw [heq]; exact h _ (by omega)
  have hchk : ∀ (si : Fin 3),
      SVImages.svRodata.getD (0x240 + 8 * si.val + 4) 0#8 = BitVec.ofNat 8 (bgsShapeOf si.val).m ∧
      SVImages.svRodata.getD (0x240 + 8 * si.val + 5) 0#8 = BitVec.ofNat 8 (bgsShapeOf si.val).E ∧
      SVImages.svRodata.getD (0x240 + 8 * si.val + 6) 0#8 = BitVec.ofNat 8 (bgsSwRowOf si.val) := by
    decide +kernel
  obtain ⟨h4, h5, h6⟩ := hchk ⟨sh, hsh⟩
  exact ⟨(gb 4 (by decide)).trans h4, (gb 5 (by decide)).trans h5, (gb 6 (by decide)).trans h6⟩

theorem RodataAt.swByte {s : MachineState} (h : RodataAt s)
    (sh : Nat) (hsh : sh < 3) (i : Nat) (hi : i < (bgsShapeOf sh).m)
    (rem : Nat) (hrem : rem ≤ (bgsShapeOf sh).E) :
    s.getByte (DATA_BASE + RO_SW_BASE + BitVec.ofNat 64 (32 * (bgsSwRowOf sh + i) + rem)) =
      BitVec.ofNat 8 (BgsCode.sw (bgsShapeOf sh) (i + 1) rem) := by
  have hbounds : i < 4 ∧ rem < 22 ∧ 0x260 + 32 * (bgsSwRowOf sh + i) + rem < 1040 := by
    rcases sh with _ | _ | _ | k
    · change i < 4 at hi; change rem ≤ 12 at hrem; simp only [bgsSwRowOf]; omega
    · change i < 4 at hi; change rem ≤ 10 at hrem; simp only [bgsSwRowOf]; omega
    · change i < 3 at hi; change rem ≤ 21 at hrem; simp only [bgsSwRowOf]; omega
    · omega
  have heq : DATA_BASE + RO_SW_BASE + BitVec.ofNat 64 (32 * (bgsSwRowOf sh + i) + rem) =
      DATA_BASE + BitVec.ofNat 64 (0x260 + 32 * (bgsSwRowOf sh + i) + rem) := by
    rw [BitVec.add_assoc]; congr 1
    change BitVec.ofNat 64 0x260 + BitVec.ofNat 64 (32 * (bgsSwRowOf sh + i) + rem) = _
    rw [bv_ofNat_add]; congr 1; omega
  rw [heq, h _ hbounds.2.2]
  have hchk : ∀ (si : Fin 3) (ii : Fin 4) (rr : Fin 22),
      ii.val < (bgsShapeOf si.val).m → rr.val ≤ (bgsShapeOf si.val).E →
      SVImages.svRodata.getD (0x260 + 32 * (bgsSwRowOf si.val + ii.val) + rr.val) 0#8 =
        BitVec.ofNat 8 (BgsCode.sw (bgsShapeOf si.val) (ii.val + 1) rr.val) := by
    decide +kernel
  exact hchk ⟨sh, hsh⟩ ⟨i, hbounds.1⟩ ⟨rem, hbounds.2.1⟩ hi hrem

theorem bgsSw_lt_256 (sh : Nat) (hsh : sh < 3) (i : Nat) (hi : i < (bgsShapeOf sh).m)
    (rem : Nat) (hrem : rem ≤ (bgsShapeOf sh).E) :
    BgsCode.sw (bgsShapeOf sh) (i + 1) rem < 256 := by
  have hbounds : i < 4 ∧ rem < 22 := by
    rcases sh with _ | _ | _ | k
    · change i < 4 at hi; change rem ≤ 12 at hrem; omega
    · change i < 4 at hi; change rem ≤ 10 at hrem; omega
    · change i < 3 at hi; change rem ≤ 21 at hrem; omega
    · omega
  have hchk : ∀ (si : Fin 3) (ii : Fin 4) (rr : Fin 22),
      ii.val < (bgsShapeOf si.val).m → rr.val ≤ (bgsShapeOf si.val).E →
      BgsCode.sw (bgsShapeOf si.val) (ii.val + 1) rr.val < 256 := by
    decide +kernel
  exact hchk ⟨sh, hsh⟩ ⟨i, hbounds.1⟩ ⟨rem, hbounds.2⟩ hi hrem

/-! ### `SMALL_HEAD[0..9]` (`+0x3c0..+0x40f`) -/

def smallHeadRad (k : Nat) : Nat := smallRadList.getD k 0

theorem RodataAt.smallHead {s : MachineState} (h : RodataAt s) (k : Nat) (hk : k < 10) :
    s.getMem (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * k)) =
      BitVec.ofNat 64 (smallHeadRad k) := by
  have heq : DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * k) =
      DATA_BASE + BitVec.ofNat 64 (8 * (120 + k)) := by
    rw [BitVec.add_assoc]; congr 1
    change BitVec.ofNat 64 0x3c0 + BitVec.ofNat 64 (8 * k) = _
    rw [bv_ofNat_add]; congr 1; omega
  rw [heq, h.getMem_word (120 + k) (by omega)]
  have hchk : ∀ (j : Fin 10), rodataWord (120 + j.val) = BitVec.ofNat 64 (smallHeadRad j.val) := by
    decide +kernel
  exact hchk ⟨k, hk⟩

/-- SMALL_HEAD[4] is the high radix of the shortened top quotient. -/
theorem RodataAt.smallHead_top {s : MachineState} (h : RodataAt s) :
    s.getMem (DATA_BASE + RO_SMALL_HEAD + 32#64) = 111#64 :=
  h.smallHead 4 (by decide)

end ShrincsGolfCandidate.M167_2832.Machine.Rodata
