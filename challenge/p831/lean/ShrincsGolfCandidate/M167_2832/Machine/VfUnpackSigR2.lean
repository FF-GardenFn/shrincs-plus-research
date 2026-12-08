-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigSmall

/-!
# `M167_2832` Unpack Signature Bit Helpers & Region 2 (`VfUnpackSigR2.lean`)
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR2

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfDivmodLimbsProof
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigLoops
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigSmall

set_option maxRecDepth 8000
set_option exponentiation.threshold 2048
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

private def usCtr0   : List (BitVec 32) := sliceCode CODE_unpack_sig 111 4
private def usCtr1   : List (BitVec 32) := sliceCode CODE_unpack_sig 115 2
private def usCtr2   : List (BitVec 32) := sliceCode CODE_unpack_sig 117 2
private def usCtr3   : List (BitVec 32) := sliceCode CODE_unpack_sig 119 2
private def usR2Pre1 : List (BitVec 32) := sliceCode CODE_unpack_sig 121 5
private def usR2Mid1 : List (BitVec 32) := sliceCode CODE_unpack_sig 127 5
private def usR2Mid2 : List (BitVec 32) := sliceCode CODE_unpack_sig 133 9
private def usR2Mid3 : List (BitVec 32) := sliceCode CODE_unpack_sig 143 3
private def usR2End  : List (BitVec 32) := sliceCode CODE_unpack_sig 147 5

shrincs_block usSymCtr0   := symRun {} usCtr0   0x1000#64 6
shrincs_block usSymCtr1   := symRun {} usCtr1   0x1000#64 4
shrincs_block usSymCtr2   := symRun {} usCtr2   0x1000#64 4
shrincs_block usSymCtr3   := symRun {} usCtr3   0x1000#64 4
shrincs_block usSymR2Pre1 := symRun {} usR2Pre1 0x1000#64 8
shrincs_block usSymR2Mid1 := symRun {} usR2Mid1 0x1000#64 8
shrincs_block usSymR2Mid2 := symRun {} usR2Mid2 0x1000#64 12
shrincs_block usSymR2Mid3 := symRun {} usR2Mid3 0x1000#64 6
shrincs_block usSymR2End  := symRun {} usR2End  0x1000#64 8

private theorem usIndepCtr0   : allPcIndep usCtr0   = true := rfl
private theorem usIndepCtr1   : allPcIndep usCtr1   = true := rfl
private theorem usIndepCtr2   : allPcIndep usCtr2   = true := rfl
private theorem usIndepCtr3   : allPcIndep usCtr3   = true := rfl
private theorem usIndepR2Pre1 : allPcIndep usR2Pre1 = true := rfl
private theorem usIndepR2Mid1 : allPcIndep usR2Mid1 = true := rfl
private theorem usIndepR2Mid2 : allPcIndep usR2Mid2 = true := rfl
private theorem usIndepR2Mid3 : allPcIndep usR2Mid3 = true := rfl
private theorem usIndepR2End  : allPcIndep usR2End  = true := rfl

private theorem usMemR2Pre1 : usSymR2Pre1.res.st.mem = [] := rfl
private theorem usMemR2Mid3 : usSymR2Mid3.res.st.mem = [] := rfl
private theorem usMemR2End  : usSymR2End.res.st.mem  = [] := rfl

private theorem us_jal_126 : CODE_unpack_sig[126]? = some 0xcf1ff0ef#32 := by decide
private theorem us_jal_132 : CODE_unpack_sig[132]? = some 0xcd9ff0ef#32 := by decide
private theorem us_jal_142 : CODE_unpack_sig[142]? = some 0xcb1ff0ef#32 := by decide
private theorem us_jal_146 : CODE_unpack_sig[146]? = some 0xca1ff0ef#32 := by decide

private theorem dec_jal_126 : decodeInstruction 0xcf1ff0ef#32 = some (.base (.JAL .x1 0x1ffcf0#21)) := rfl
private theorem dec_jal_132 : decodeInstruction 0xcd9ff0ef#32 = some (.base (.JAL .x1 0x1ffcd8#21)) := rfl
private theorem dec_jal_142 : decodeInstruction 0xcb1ff0ef#32 = some (.base (.JAL .x1 0x1ffcb0#21)) := rfl
private theorem dec_jal_146 : decodeInstruction 0xca1ff0ef#32 = some (.base (.JAL .x1 0x1ffca0#21)) := rfl

/-! ### Bit-level Packing & Small-Digit Bound Helpers -/

theorem readBuffer_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {raw : Sig}
    (hraw : readBuffer s 80 WIDE_BYTES = raw) (hm : MemEqOutside ranges s t)
    (hdisj : ∀ r ∈ ranges, r.2 ≤ 80 ∨ 80 + WIDE_BYTES ≤ r.1) :
    readBuffer t 80 WIDE_BYTES = raw := by
  rw [← hraw]; apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [readBuffer_getLsbD t 80 WIDE_BYTES b hb, readBuffer_getLsbD s 80 WIDE_BYTES b hb]
  unfold MachineState.getByte
  rw [hm _ (fun r hr => by
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold WIDE_BYTES at hb; omega)]
    rcases hdisj r hr with h | h
    · right; omega
    · left; omega)]

theorem readBuffer_of_memEq {s t : MachineState} {raw : Sig}
    (hraw : readBuffer s 80 WIDE_BYTES = raw) (hm : ∀ a, t.getMem a = s.getMem a) :
    readBuffer t 80 WIDE_BYTES = raw :=
  readBuffer_of_memEqOutside (ranges := []) hraw (fun a _ => hm a) (by simp)

theorem smallDig_lt {v : Nat} (hv : v < smallRadList.prod) (k : Nat) (hk : k < 181) :
    (FracCodec.decode smallRadList v).getD k 0 < smallRadList.getD k 0 := by
  have hval := FracCodec.valid_decode hv
  have hiff := (FracCodec.valid_iff_getD smallRadList (FracCodec.decode smallRadList v)).mp hval
  exact hiff.2 k (by rw [hiff.1, smallRadList_length]; exact hk)

theorem smallRadList_getD_lt_256 (k : Nat) (hk1 : 10 ≤ k) (hk2 : k < 181) :
    smallRadList.getD k 0 < 256 := by
  rw [smallRadList_eq_split, List.append_assoc]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [smallHeadList_len]; omega), smallHeadList_len]
  by_cases h5 : k - 10 < 5
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
    simp [h5]
  · rw [List.getElem?_append_right (by simp; omega), List.length_replicate, List.getElem?_replicate]
    simp [show k - 10 - 5 < 166 by omega]

theorem smallRadList_getD_carry (c : Nat) (hc : c < 5) :
    smallRadList.getD (4 + c) 0 < 2 ^ 24 := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem rLo_eq_of_readBuffer {s : MachineState} {raw : Sig} {digs : List Nat}
    (hraw : readBuffer s 80 WIDE_BYTES = raw) :
    BitVec.ofNat 64 (readBuffer s 0xa96 8).toNat = (mkDecodedSig raw digs).r.extractLsb' 0 64 := by
  have hsub := readBuffer_sub_raw hraw 2630 8 (by unfold WIDE_BYTES; decide)
  rw [show (0xa96 : Nat) = 80 + 2630 by decide, hsub]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  unfold mkDecodedSig; dsimp only
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat]
  simp only [hb, decide_true, Bool.true_and, show b < R_BITS by unfold R_BITS; omega, Nat.zero_add]
  have hrew : (raw.extractLsb' BIT_OFF_R2 96).toNat + (if (digs.getD 9 0).testBit 6 then 2 ^ 96 else 0) =
      (raw.extractLsb' BIT_OFF_R2 96).toNat + (if (digs.getD 9 0).testBit 6 then 1 else 0) * 2 ^ 96 := by
    split_ifs <;> simp
  rw [hrew]
  have htb : ∀ x y k, k < 96 → (x + y * 2 ^ 96).testBit k = x.testBit k := fun x y k hk => by
    have hdiv : (x + y * 2 ^ 96) / 2 ^ k = x / 2 ^ k + y * 2 ^ (96 - k) := by
      rw [show (2 : Nat) ^ 96 = 2 ^ (96 - k) * 2 ^ k by rw [← pow_add, show 96 - k + k = 96 by omega],
        ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv,
      show (2 : Nat) ^ (96 - k) = 2 * 2 ^ (96 - k - 1) by rw [← pow_succ', show 96 - k - 1 + 1 = 96 - k by omega],
      ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  rw [htb _ _ b (by omega), BitVec.testBit_toNat, BitVec.testBit_toNat,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [show b < 8 * 8 by omega, show b < 96 by omega, decide_true, Bool.true_and]
  exact congrArg raw.getLsbD (by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega)

private theorem rHi_eq_of_readBuffer {s : MachineState} {raw : Sig} {digs : List Nat}
    (hraw : readBuffer s 80 WIDE_BYTES = raw) (hmid7 : digs.getD 9 0 < 128) :
    BitVec.ofNat 64 (readBuffer s 0xa9e 4).toNat |||
      (((BitVec.ofNat 64 (digs.getD 9 0) >>> 6) &&& 1#64) <<< 32) =
      ((mkDecodedSig raw digs).r.extractLsb' 64 33).setWidth 64 := by
  have hsub := readBuffer_sub_raw hraw 2638 4 (by unfold WIDE_BYTES; decide)
  rw [show (0xa9e : Nat) = 80 + 2638 by decide, hsub]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  unfold mkDecodedSig; dsimp only
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat]
  by_cases hb32 : b < 32
  · have hlt96 : 64 + b < 96 := by omega
    have htb : ∀ x y k, k < 96 → (x + y * 2 ^ 96).testBit k = x.testBit k := fun x y k hk => by
      have hdiv : (x + y * 2 ^ 96) / 2 ^ k = x / 2 ^ k + y * 2 ^ (96 - k) := by
        rw [show (2 : Nat) ^ 96 = 2 ^ (96 - k) * 2 ^ k by rw [← pow_add, show 96 - k + k = 96 by omega],
          ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv,
        show (2 : Nat) ^ (96 - k) = 2 * 2 ^ (96 - k - 1) by rw [← pow_succ', show 96 - k - 1 + 1 = 96 - k by omega],
        ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    have hrew : (raw.extractLsb' BIT_OFF_R2 96).toNat + (if (digs.getD 9 0).testBit 6 then 2 ^ 96 else 0) =
        (raw.extractLsb' BIT_OFF_R2 96).toNat + (if (digs.getD 9 0).testBit 6 then 1 else 0) * 2 ^ 96 := by
      split_ifs <;> simp
    simp only [hb, hb32, show b < 33 by omega, show 64 + b < R_BITS by unfold R_BITS; omega,
      decide_true, Bool.not_true, Bool.true_and, Bool.false_and, Bool.or_false]
    have htb' : ((raw.extractLsb' BIT_OFF_R2 96).toNat + (if (digs.getD 9 0).testBit 6 then 2 ^ 96 else 0)).testBit (64 + b) =
        (raw.extractLsb' BIT_OFF_R2 96).toNat.testBit (64 + b) := by
      rw [hrew]; exact htb _ _ (64 + b) hlt96
    rw [htb', BitVec.testBit_toNat, BitVec.testBit_toNat,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp only [show b < 8 * 4 by omega, hlt96, decide_true, Bool.true_and]
    exact congrArg raw.getLsbD (by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega)
  · by_cases hb32eq : b = 32
    · subst hb32eq
      have hlo0 : (raw.extractLsb' (8 * 2638) (8 * 4)).toNat.testBit 32 = false :=
        Nat.testBit_lt_two_pow (raw.extractLsb' (8 * 2638) (8 * 4)).isLt
      have h96 : ((raw.extractLsb' BIT_OFF_R2 96).toNat + (if (digs.getD 9 0).testBit 6 then 2 ^ 96 else 0)).testBit 96 =
          (digs.getD 9 0).testBit 6 := by
        have hlt := (raw.extractLsb' BIT_OFF_R2 96).isLt
        rw [Nat.testBit_eq_decide_div_mod_eq]
        cases htb : (digs.getD 9 0).testBit 6
        · simp [Nat.div_eq_of_lt hlt]
        · simp [Nat.add_div_right _ (by decide : 0 < 2 ^ 96), Nat.div_eq_of_lt hlt]
      simp only [show (32 : Nat) < 64 by decide, show (32 : Nat) < 33 by decide,
        show ¬((32 : Nat) < 32) by decide, show (64 + 32 : Nat) < R_BITS by decide,
        show (32 - 32 : Nat) = 0 from rfl, show 6 + 0 = 6 from rfl, show (6 : Nat) < 64 by decide,
        show (0 : Nat) < 64 by decide, show (1#64 : Word).getLsbD 0 = true from rfl,
        show Nat.testBit 1 0 = true from rfl,
        show (64 + 32 : Nat) = 96 from rfl, hlo0, h96,
        decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true, Bool.false_or]
    · have hlo0 : (raw.extractLsb' (8 * 2638) (8 * 4)).toNat.testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (raw.extractLsb' (8 * 2638) (8 * 4)).isLt
          (Nat.pow_le_pow_right (by decide) (by omega)))
      have h1_0 : (1#64 : Word).getLsbD (b - 32) = false := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, BitVec.getLsbD_ofNat]
        simp only [show b - 32 < 64 by omega, decide_true, Bool.true_and]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
      have h1_0n : Nat.testBit 1 (b - 32) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [hb, hlo0, h1_0, h1_0n, show ¬(b < 33) by omega, decide_true, decide_false,
        Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_false]

theorem mkChainNode_parts (lo120 : BitVec 120) (b120 : Bool) (hiDig : Nat) (hhi : hiDig < 256) :
    let nd := mkChainNode lo120 b120 hiDig
    lo120.extractLsb' 0 64 = nodeLo0 nd ∧
    (((lo120.extractLsb' 64 56).zeroExtend 64 ||| (BitVec.ofNat 64 (if b120 then 1 else 0) <<< 56)) |||
      (BitVec.ofNat 64 hiDig <<< 57)) = nodeLo1 nd ∧
    (BitVec.ofNat 64 hiDig >>> 7) = BitVec.ofNat 64 (nodeHiBit nd) := by
  intro nd
  have hlo_lt : lo120.toNat < 2 ^ 120 := lo120.isLt
  have hval_lt : lo120.toNat + (if b120 then 2 ^ 120 else 0) + hiDig * 2 ^ 121 < 2 ^ 129 := by
    have : (if b120 then 2 ^ 120 else 0) ≤ 2 ^ 120 := by split_ifs <;> omega
    have : hiDig * 2 ^ 121 ≤ 255 * 2 ^ 121 := Nat.mul_le_mul_right _ (by omega)
    have : 2 ^ 120 + 2 ^ 120 + 255 * 2 ^ 121 = 2 ^ 129 := by decide
    omega
  have hnd_tb : ∀ k < 129, nd.getLsbD k =
      if k < 120 then lo120.getLsbD k else if k = 120 then b120 else hiDig.testBit (k - 121) := fun k hk => by
    dsimp only [nd]; unfold mkChainNode
    rw [BitVec.getLsbD_ofNat]; simp only [hk, decide_true, Bool.true_and]
    have hb_eq : (if b120 then 2 ^ 120 else 0) = (if b120 then 1 else 0) * 2 ^ 120 := by split_ifs <;> simp
    have hlow : lo120.toNat + (if b120 then 1 else 0) * 2 ^ 120 < 2 ^ 121 := by
      have : (if b120 then 1 else 0) * 2 ^ 120 ≤ 2 ^ 120 := by split_ifs <;> omega
      have : 2 ^ 120 + 2 ^ 120 = 2 ^ 121 := by decide
      omega
    rw [hb_eq]
    by_cases hk120 : k < 120
    · simp only [hk120, ↓reduceIte]
      have hdiv : (lo120.toNat + (if b120 then 1 else 0) * 2 ^ 120 + hiDig * 2 ^ 121) / 2 ^ k =
          lo120.toNat / 2 ^ k + ((if b120 then 1 else 0) + 2 * hiDig) * 2 ^ (120 - k) := by
        have h1 : (if b120 then 1 else 0) * 2 ^ 120 + hiDig * 2 ^ 121 =
            ((if b120 then 1 else 0) + 2 * hiDig) * (2 ^ (120 - k) * 2 ^ k) := by
          rw [← pow_add, show 120 - k + k = 120 by omega, show (2 : Nat) ^ 121 = 2 * 2 ^ 120 by decide]; ring
        rw [Nat.add_assoc, h1, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
      rw [Nat.testBit_eq_decide_div_mod_eq, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, hdiv,
        show (2 : Nat) ^ (120 - k) = 2 * 2 ^ (120 - k - 1) by rw [← pow_succ', show 120 - k - 1 + 1 = 120 - k by omega],
        ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    · by_cases hk120eq : k = 120
      · subst hk120eq; simp only [lt_irrefl, ↓reduceIte]
        have hdiv : (lo120.toNat + (if b120 then 1 else 0) * 2 ^ 120 + hiDig * 2 ^ 121) / 2 ^ 120 =
            (if b120 then 1 else 0) + 2 * hiDig := by
          have h1 : (if b120 then 1 else 0) * 2 ^ 120 + hiDig * 2 ^ 121 =
              ((if b120 then 1 else 0) + 2 * hiDig) * 2 ^ 120 := by
            rw [show (2 : Nat) ^ 121 = 2 * 2 ^ 120 by decide]; ring
          rw [Nat.add_assoc, h1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, Nat.add_mul_mod_self_left]
        cases b120 <;> simp
      · simp only [hk120, hk120eq, ↓reduceIte]
        have hdiv : (lo120.toNat + (if b120 then 1 else 0) * 2 ^ 120 + hiDig * 2 ^ 121) / 2 ^ k =
            hiDig / 2 ^ (k - 121) := by
          conv_lhs => rw [show k = 121 + (k - 121) by omega, pow_add]
          rw [← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, Nat.zero_add]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    unfold nodeLo0; rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp only [hb, decide_true, Bool.true_and, Nat.zero_add]
    rw [hnd_tb b (by omega), if_pos (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    unfold nodeLo1
    rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
      BitVec.getLsbD_extractLsb']
    rw [hnd_tb (64 + b) (by omega)]
    by_cases hb56 : b < 56
    · simp only [hb, hb56, show b < 57 by omega, show 64 + b < 120 by omega,
        decide_true, Bool.not_true, Bool.true_and, Bool.false_and, Bool.or_false, ↓reduceIte]
    · by_cases hb56eq : b = 56
      · subst hb56eq
        simp only [show (56 : Nat) < 64 by decide, show ¬((56 : Nat) < 56) by decide,
          show (56 : Nat) < 57 by decide, show (56 - 56 : Nat) = 0 from rfl, show (0 : Nat) < 64 by decide,
          show ¬(64 + 56 < 120) by decide, show (64 + 56 : Nat) = 120 from rfl,
          decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
          Bool.false_or, Bool.or_false, ↓reduceIte]
        cases b120 <;> simp
      · have h1_0 : (if b120 then 1 else 0).testBit (b - 56) = false := by
          apply Nat.testBit_lt_two_pow
          have : (if b120 then 1 else 0) < 2 ^ 1 := by split_ifs <;> decide
          exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
        simp only [hb, show ¬(b < 56) by omega, show ¬(b < 57) by omega,
          show b - 56 < 64 by omega, show b - 57 < 64 by omega, h1_0,
          show ¬(64 + b < 120) by omega, show ¬(64 + b = 120) by omega,
          show 64 + b - 121 = b - 57 by omega,
          decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_false,
          Bool.false_or, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    have hhiNd : nodeHiBit nd = if hiDig.testBit 7 then 1 else 0 := by
      unfold nodeHiBit
      have hbit128 : nd[128] = hiDig.testBit 7 := by
        rw [← BitVec.getLsbD_eq_getElem, hnd_tb 128 (by decide)]; rfl
      simp [hbit128]
    rw [hhiNd, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    by_cases hb0 : b = 0
    · subst hb0; simp only [show (0 : Nat) < 64 by decide, show 7 + 0 < 64 by decide, decide_true, Bool.true_and]
      cases hiDig.testBit 7 <;> simp
    · have h0a : hiDig.testBit (7 + b) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (show hiDig < 2 ^ 8 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
      have h0b : (if hiDig.testBit 7 then 1 else 0).testBit b = false := by
        apply Nat.testBit_lt_two_pow
        have : (if hiDig.testBit 7 then 1 else 0) < 2 ^ 1 := by split_ifs <;> decide
        exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
      simp only [hb, h0a, h0b, decide_true, Bool.true_and, Bool.and_false]

theorem mkMerkleNode_parts (lo120 : BitVec 120) (hiDig : Nat) (hhi : hiDig < 256) :
    let nd := mkMerkleNode lo120 hiDig
    lo120.extractLsb' 0 64 = nodeLo0 nd ∧
    ((lo120.extractLsb' 64 56).zeroExtend 64 ||| (BitVec.ofNat 64 hiDig <<< 56)) = nodeLo1 nd ∧
    (0#64 : Word) = BitVec.ofNat 64 (nodeHiBit nd) := by
  intro nd
  have hlo_lt : lo120.toNat < 2 ^ 120 := lo120.isLt
  have hval_lt : lo120.toNat + hiDig * 2 ^ 120 < 2 ^ 128 := by
    have : hiDig * 2 ^ 120 ≤ 255 * 2 ^ 120 := Nat.mul_le_mul_right _ (by omega)
    have : 2 ^ 120 + 255 * 2 ^ 120 = 2 ^ 128 := by decide
    omega
  have hnd_tb : ∀ k < 129, nd.getLsbD k =
      if k < 120 then lo120.getLsbD k else hiDig.testBit (k - 120) := fun k hk => by
    dsimp only [nd]; unfold mkMerkleNode
    rw [BitVec.getLsbD_ofNat]; simp only [hk, decide_true, Bool.true_and]
    by_cases hk120 : k < 120
    · simp only [hk120, ↓reduceIte]
      have hdiv : (lo120.toNat + hiDig * 2 ^ 120) / 2 ^ k = lo120.toNat / 2 ^ k + hiDig * 2 ^ (120 - k) := by
        rw [show (2 : Nat) ^ 120 = 2 ^ (120 - k) * 2 ^ k by rw [← pow_add, show 120 - k + k = 120 by omega],
          ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
      rw [Nat.testBit_eq_decide_div_mod_eq, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, hdiv,
        show (2 : Nat) ^ (120 - k) = 2 * 2 ^ (120 - k - 1) by rw [← pow_succ', show 120 - k - 1 + 1 = 120 - k by omega],
        ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    · simp only [hk120, ↓reduceIte]
      have hdiv : (lo120.toNat + hiDig * 2 ^ 120) / 2 ^ k = hiDig / 2 ^ (k - 120) := by
        conv_lhs => rw [show k = 120 + (k - 120) by omega, pow_add]
        rw [← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    unfold nodeLo0; rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp only [hb, decide_true, Bool.true_and, Nat.zero_add]
    rw [hnd_tb b (by omega), if_pos (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    unfold nodeLo1
    rw [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, BitVec.getLsbD_extractLsb', hnd_tb (64 + b) (by omega)]
    by_cases hb56 : b < 56
    · simp only [hb, hb56, show 64 + b < 120 by omega,
        decide_true, Bool.not_true, Bool.true_and, Bool.false_and, Bool.or_false, ↓reduceIte]
    · simp only [hb, show ¬(b < 56) by omega, show b - 56 < 64 by omega,
        show ¬(64 + b < 120) by omega, show 64 + b - 120 = b - 56 by omega,
        decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_or, ↓reduceIte]
  · unfold nodeHiBit
    have hbit128 : nd[128] = false := by
      rw [← BitVec.getLsbD_eq_getElem, hnd_tb 128 (by decide)]
      simp only [show ¬(128 < 120) by decide, ↓reduceIte]
      exact Nat.testBit_lt_two_pow hhi
    simp [hbit128]

theorem carryAt_parts {s : MachineState} {raw : Sig}
    (hraw : readBuffer s 80 WIDE_BYTES = raw) (c hiDig : Nat) (hc : c < 5) (hhi : hiDig < 2 ^ 24) :
    let v := (raw.extractLsb' (BIT_OFF_R1 + 104 * c) 104).toNat + hiDig * 2 ^ 104
    BitVec.ofNat 64 (readBuffer s (80 + 2565 + 13 * c) 8).toNat = BitVec.ofNat 64 (v % 2 ^ 64) ∧
    (BitVec.ofNat 64 (readBuffer s (80 + 2565 + 13 * c + 8) 5).toNat ||| (BitVec.ofNat 64 hiDig <<< 40)) =
      BitVec.ofNat 64 (v / 2 ^ 64) := by
  intro v
  have hsub0 := readBuffer_sub_raw hraw (2565 + 13 * c) 8 (by unfold WIDE_BYTES; omega)
  have hsub1 := readBuffer_sub_raw hraw (2565 + 13 * c + 8) 5 (by unfold WIDE_BYTES; omega)
  rw [show (80 + 2565 + 13 * c + 8 : Nat) = 80 + (2565 + 13 * c + 8) by omega, hsub1,
      show (80 + 2565 + 13 * c : Nat) = 80 + (2565 + 13 * c) by omega, hsub0]
  have h104_lt : (raw.extractLsb' (BIT_OFF_R1 + 104 * c) 104).toNat < 2 ^ 104 :=
    (raw.extractLsb' (BIT_OFF_R1 + 104 * c) 104).isLt
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow]
    simp only [hb, decide_true, Bool.true_and]
    have hdiv : v / 2 ^ b = (raw.extractLsb' (BIT_OFF_R1 + 104 * c) 104).toNat / 2 ^ b + hiDig * 2 ^ (104 - b) := by
      dsimp only [v]
      rw [show (2 : Nat) ^ 104 = 2 ^ (104 - b) * 2 ^ b by rw [← pow_add, show 104 - b + b = 104 by omega],
        ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
    conv_rhs =>
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv,
        show (2 : Nat) ^ (104 - b) = 2 * 2 ^ (104 - b - 1) by rw [← pow_succ', show 104 - b - 1 + 1 = 104 - b by omega],
        ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.add_mul_mod_self_left,
        ← Nat.testBit_eq_decide_div_mod_eq]
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp only [show b < 8 * 8 by omega, show b < 104 by omega, decide_true, Bool.true_and]
    exact congrArg raw.getLsbD (by unfold BIT_OFF_R1 REGION0_BYTES; omega)
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_or, BitVec.getLsbD_ofNat, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    have hv_div : v / 2 ^ 64 = (raw.extractLsb' (BIT_OFF_R1 + 104 * c) 104).toNat / 2 ^ 64 + hiDig * 2 ^ 40 := by
      dsimp only [v]; rw [show (2 : Nat) ^ 104 = 2 ^ 40 * 2 ^ 64 by decide, ← Nat.mul_assoc,
        Nat.add_mul_div_right _ _ (by positivity)]
    have hq40 : (raw.extractLsb' (BIT_OFF_R1 + 104 * c) 104).toNat / 2 ^ 64 < 2 ^ 40 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [show 2 ^ 40 * 2 ^ 64 = 2 ^ 104 by decide] using h104_lt)
    rw [hv_div]
    by_cases hb40 : b < 40
    · simp only [hb, hb40, decide_true, Bool.not_true, Bool.true_and, Bool.false_and, Bool.or_false]
      have hdiv : ((raw.extractLsb' (BIT_OFF_R1 + 104 * c) 104).toNat / 2 ^ 64 + hiDig * 2 ^ 40) / 2 ^ b =
          (raw.extractLsb' (BIT_OFF_R1 + 104 * c) 104).toNat / 2 ^ (64 + b) + hiDig * 2 ^ (40 - b) := by
        rw [show (2 : Nat) ^ 40 = 2 ^ (40 - b) * 2 ^ b by rw [← pow_add, show 40 - b + b = 40 by omega],
          ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity), Nat.div_div_eq_div_mul, ← pow_add]
      conv_rhs =>
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv,
          show (2 : Nat) ^ (40 - b) = 2 * 2 ^ (40 - b - 1) by rw [← pow_succ', show 40 - b - 1 + 1 = 40 - b by omega],
          ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.add_mul_mod_self_left,
          ← Nat.testBit_eq_decide_div_mod_eq]
      rw [BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
      simp only [show b < 8 * 5 by omega, show 64 + b < 104 by omega, decide_true, Bool.true_and]
      exact congrArg raw.getLsbD (by unfold BIT_OFF_R1 REGION0_BYTES; omega)
    · have hlo0 : (raw.extractLsb' (8 * (2565 + 13 * c + 8)) (8 * 5)).toNat.testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (raw.extractLsb' (8 * (2565 + 13 * c + 8)) (8 * 5)).isLt
          (Nat.pow_le_pow_right (by decide) (by omega)))
      have hdiv : ((raw.extractLsb' (BIT_OFF_R1 + 104 * c) 104).toNat / 2 ^ 64 + hiDig * 2 ^ 40) / 2 ^ b =
          hiDig / 2 ^ (b - 40) := by
        conv_lhs => rw [show b = 40 + (b - 40) by omega, pow_add]
        rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hq40, Nat.zero_add]
      simp only [hb, hlo0, show ¬(b < 40) by omega, show b - 40 < 64 by omega, decide_true, decide_false,
        Bool.not_false, Bool.true_and, Bool.false_or]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]

/-! ### Region 2 (`[111..151]`): `ADDR_CTRS`, `ADDR_R97`, and `mid128` into `s6, s7` -/

def usR2Clob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x20, .x21, .x22, .x23, .x28]

theorem us_region2_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hllb : CodeAt image (base - 0x118#64) CODE_load_le_bytes)
    (hbase4 : base.toNat % 4 = 0)
    (raw : Sig) (digs : List Nat) (hmid7 : digs.getD 9 0 < 128)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 111))
    (hraw : readBuffer s 80 WIDE_BYTES = raw)
    (hdigs : SmallDigsInMem s digs 181)
    (hx19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    let p := mkDecodedSig raw digs
    ∃ t : MachineState,
      Steps image s 229 229 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 152) ∧
      t.getReg .x8 = 80#64 ∧
      t.getReg .x9 = 0#64 ∧
      t.getReg .x18 = 134#64 ∧
      t.getReg .x19 = ADDR_SMALL_DIGS ∧
      t.getReg .x20 = ADDR_NARR ∧
      t.getReg .x21 = BitVec.ofNat 64 (digs.getD 9 0) ∧
      t.getReg .x22 = raw.extractLsb' BIT_OFF_MID 64 ∧
      t.getReg .x23 = raw.extractLsb' (BIT_OFF_MID + 64) 64 ∧
      t.getMem ADDR_R97 = p.r.extractLsb' 0 64 ∧
      t.getMem (ADDR_R97 + 8#64) = (p.r.extractLsb' 64 33).setWidth 64 ∧
      (∀ l : Fin 4, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (p.rHt l)) ∧
      RegsPreserved usR2Clob s t ∧
      MemEqOutside [(0x1060, 0x1090)] s t := by
  intro p
  -- `[111..120]` copy `digs[0..3]` to `ADDR_CTRS[0..3]`
  have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 111)) usCtr0 := by
    simpa [usCtr0] using CodeAt.sub hcode 111 4 (by decide)
  have hst0 := symRun_reloc usSymCtr0 usIndepCtr0 hsub0 s hpc
    (by simp only [Result.obligs, usSymCtr0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx19, BitVec.add_zero, and_true]; decide)
  set u0 := usSymCtr0.res.st.toState s _ with hu0
  have hreg0 : RegsPreserved [.x5, .x6] s u0 := SymState.regsPreserved (by decide) s _
  have hu0_5 : u0.getReg .x5 = ADDR_CTRS := by
    simp only [hu0, SymState.toState_getReg, usSymCtr0.res, RegFile.get, E.eval, BinOp.eval]
  have hu0_19 : u0.getReg .x19 = ADDR_SMALL_DIGS := by rw [hreg0 .x19 (by decide), hx19]
  have hmem0 : MemEqOutside [(0x1070, 0x1078)] s u0 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu0, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
      intro kv hkv; simp only [usSymCtr0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, BitVec.add_zero] at h1; change a.toNat = 0x1070 at h1; omega)]
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 115)) usCtr1 := by
    simpa [usCtr1] using CodeAt.sub hcode 115 2 (by decide)
  have hst1 := symRun_reloc usSymCtr1 usIndepCtr1 hsub1 u0
    (by simp only [hu0, SymState.toState_pc, usSymCtr0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
    (by simp only [Result.obligs, usSymCtr1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu0_5, hu0_19, and_true]; decide)
  set u1 := usSymCtr1.res.st.toState u0 _ with hu1
  have hreg1 : RegsPreserved [.x6] u0 u1 := SymState.regsPreserved (by decide) u0 _
  have hu1_5 : u1.getReg .x5 = ADDR_CTRS := by rw [hreg1 .x5 (by decide), hu0_5]
  have hu1_19 : u1.getReg .x19 = ADDR_SMALL_DIGS := by rw [hreg1 .x19 (by decide), hu0_19]
  have hmem1 : MemEqOutside [(0x1078, 0x1080)] u0 u1 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu1, SymState.toState_getMem, memEval_eq_of_ne u0 _ a (by
      intro kv hkv; simp only [usSymCtr1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hu0_5] at h1
      rw [show (ADDR_CTRS + 8#64).toNat = 0x1078 by decide] at h1; omega)]
  have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 117)) usCtr2 := by
    simpa [usCtr2] using CodeAt.sub hcode 117 2 (by decide)
  have hst2 := symRun_reloc usSymCtr2 usIndepCtr2 hsub2 u1
    (by simp only [hu1, SymState.toState_pc, usSymCtr1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
    (by simp only [Result.obligs, usSymCtr2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu1_5, hu1_19, and_true]; decide)
  set u2 := usSymCtr2.res.st.toState u1 _ with hu2
  have hreg2 : RegsPreserved [.x6] u1 u2 := SymState.regsPreserved (by decide) u1 _
  have hu2_5 : u2.getReg .x5 = ADDR_CTRS := by rw [hreg2 .x5 (by decide), hu1_5]
  have hu2_19 : u2.getReg .x19 = ADDR_SMALL_DIGS := by rw [hreg2 .x19 (by decide), hu1_19]
  have hmem2 : MemEqOutside [(0x1080, 0x1088)] u1 u2 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu2, SymState.toState_getMem, memEval_eq_of_ne u1 _ a (by
      intro kv hkv; simp only [usSymCtr2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hu1_5] at h1
      rw [show (ADDR_CTRS + 16#64).toNat = 0x1080 by decide] at h1; omega)]
  have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 119)) usCtr3 := by
    simpa [usCtr3] using CodeAt.sub hcode 119 2 (by decide)
  have hst3 := symRun_reloc usSymCtr3 usIndepCtr3 hsub3 u2
    (by simp only [hu2, SymState.toState_pc, usSymCtr2.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
    (by simp only [Result.obligs, usSymCtr3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu2_5, hu2_19, and_true]; decide)
  set u3 := usSymCtr3.res.st.toState u2 _ with hu3
  have hreg3 : RegsPreserved [.x6] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hu3_19 : u3.getReg .x19 = ADDR_SMALL_DIGS := by rw [hreg3 .x19 (by decide), hu2_19]
  have hmem3 : MemEqOutside [(0x1088, 0x1090)] u2 u3 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu3, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
      intro kv hkv; simp only [usSymCtr3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hu2_5] at h1
      rw [show (ADDR_CTRS + 24#64).toNat = 0x1088 by decide] at h1; omega)]
  have hmem_s3 : MemEqOutside [(0x1070, 0x1090)] s u3 := fun a ha => by
    have h0 := ha _ List.mem_cons_self
    rw [hmem3 a (by intro r hr; simp at hr; subst hr; omega),
        hmem2 a (by intro r hr; simp at hr; subst hr; omega),
        hmem1 a (by intro r hr; simp at hr; subst hr; omega),
        hmem0 a (by intro r hr; simp at hr; subst hr; omega)]
  have hctrs3 : ∀ l : Fin 4, u3.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (p.rHt l) := by
    intro l
    have hl : l = ⟨0, by decide⟩ ∨ l = ⟨1, by decide⟩ ∨ l = ⟨2, by decide⟩ ∨ l = ⟨3, by decide⟩ := by
      rcases l with ⟨v, hv⟩; rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl <;> simp
    rcases hl with rfl | rfl | rfl | rfl
    · rw [hmem3 _ (by intro r hr; simp at hr; subst hr; decide),
          hmem2 _ (by intro r hr; simp at hr; subst hr; decide),
          hmem1 _ (by intro r hr; simp at hr; subst hr; decide)]
      simp only [hu0, SymState.toState_getMem, usSymCtr0.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx19, BitVec.add_zero]
      rw [if_pos (by decide)]
      exact (by simpa using hdigs 0 (by decide) : s.getMem ADDR_SMALL_DIGS = BitVec.ofNat 64 (digs.getD 0 0))
    · rw [hmem3 _ (by intro r hr; simp at hr; subst hr; decide),
          hmem2 _ (by intro r hr; simp at hr; subst hr; decide)]
      simp only [hu1, SymState.toState_getMem, usSymCtr1.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu0_5, hu0_19]
      rw [if_pos (by decide), hmem0 _ (by intro r hr; simp at hr; subst hr; decide)]
      exact (by simpa using hdigs 1 (by decide) : s.getMem (ADDR_SMALL_DIGS + 8#64) = BitVec.ofNat 64 (digs.getD 1 0))
    · rw [hmem3 _ (by intro r hr; simp at hr; subst hr; decide)]
      simp only [hu2, SymState.toState_getMem, usSymCtr2.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu1_5, hu1_19]
      rw [if_pos (by decide), hmem1 _ (by intro r hr; simp at hr; subst hr; decide),
          hmem0 _ (by intro r hr; simp at hr; subst hr; decide)]
      exact (by simpa using hdigs 2 (by decide) : s.getMem (ADDR_SMALL_DIGS + 16#64) = BitVec.ofNat 64 (digs.getD 2 0))
    · simp only [hu3, SymState.toState_getMem, usSymCtr3.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu2_5, hu2_19]
      rw [if_pos (by decide), hmem2 _ (by intro r hr; simp at hr; subst hr; decide),
          hmem1 _ (by intro r hr; simp at hr; subst hr; decide),
          hmem0 _ (by intro r hr; simp at hr; subst hr; decide)]
      exact (by simpa using hdigs 3 (by decide) : s.getMem (ADDR_SMALL_DIGS + 24#64) = BitVec.ofNat 64 (digs.getD 3 0))
  -- `[121..126]` load `mid7`, call `load_le_bytes(0xa96, 8)`
  have hsubP1 : CodeAt image (base + BitVec.ofNat 64 (4 * 121)) usR2Pre1 := by
    simpa [usR2Pre1] using CodeAt.sub hcode 121 5 (by decide)
  have hstP1 := symRun_reloc usSymR2Pre1 usIndepR2Pre1 hsubP1 u3
    (by simp only [hu3, SymState.toState_pc, usSymCtr3.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
    (by simp only [Result.obligs, usSymR2Pre1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu3_19, and_true]; decide)
  set u4 := usSymR2Pre1.res.st.toState u3 _ with hu4
  have hregP1 : RegsPreserved [.x8, .x10, .x11, .x21] u3 u4 := SymState.regsPreserved (by decide) u3 _
  have hmemP1 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usMemR2Pre1 u3 _
  have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 126) := by
    simp only [hu4, SymState.toState_pc, usSymR2Pre1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hu4_21 : u4.getReg .x21 = BitVec.ofNat 64 (digs.getD 9 0) := by
    simp only [hu4, SymState.toState_getReg, usSymR2Pre1.res, RegFile.get, E.eval, BinOp.eval, hu3_19]
    rw [hmem_s3 _ (by intro r hr; simp at hr; subst hr; decide)]
    simpa using hdigs 9 (by decide)
  have hu4_8 : u4.getReg .x8 = 0xa96#64 := by
    simp only [hu4, SymState.toState_getReg, usSymR2Pre1.res, RegFile.get, E.eval, BinOp.eval]
  have hf126 : fetch image u4 = some (.base (.JAL .x1 0x1ffcf0#21)) := by
    rw [CodeAt.fetch_at hcode 126 _ us_jal_126 u4 hu4pc, dec_jal_126]
  have hj126 := Steps.of_jal_ra hf126
  set u4j := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 0x1ffcf0#21) with hu4j
  have hu4j_pc : u4j.pc = base - 0x118#64 := by
    change u4.pc + signExtend21 0x1ffcf0#21 = base - 0x118#64
    rw [hu4pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 126) + signExtend21 0x1ffcf0#21 = -0x118#64 by decide,
      ← sub_eq_add_neg]
  have hraw4j : readBuffer u4j 80 WIDE_BYTES = raw :=
    readBuffer_of_memEqOutside (ranges := [(0x1070, 0x1090)]) hraw (fun a ha => by
      rw [hu4j, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP1, hmem_s3 a ha])
      (by intro r hr; simp at hr; subst hr; right; unfold WIDE_BYTES; decide)
  obtain ⟨u5, hstL1, hu5pc, hu5_10, hregL1, hmemL1⟩ :=
    loadLeBytes_spec hllb u4j hu4j_pc 0xa96#64 8 (by decide) (by decide) (by decide)
      (by rw [hu4j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [hu4, SymState.toState_getReg, usSymR2Pre1.res, RegFile.get, E.eval, BinOp.eval])
      (by rw [hu4j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [hu4, usSymR2Pre1.res, RegFile.get, E.eval])
  have hu5pc' : u5.pc = base + BitVec.ofNat 64 (4 * 127) := by
    rw [hu5pc, hu4j, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu4pc]
    exact jal_ret_pc_eq hbase4 126 (by decide)
  have hu5_10' : u5.getReg .x10 = p.r.extractLsb' 0 64 := by
    rw [hu5_10]; exact rLo_eq_of_readBuffer hraw4j
  have hu5_8 : u5.getReg .x8 = 0xa96#64 := by
    rw [hregL1 .x8 (by decide), hu4j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu4_8]
  have hu5_21 : u5.getReg .x21 = BitVec.ofNat 64 (digs.getD 9 0) := by
    rw [hregL1 .x21 (by decide), hu4j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu4_21]
  have hmem5_3 : ∀ a, u5.getMem a = u3.getMem a := fun a => by
    rw [hmemL1, hu4j, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP1]
  -- `[127..132]` store `rLo64` at `ADDR_R97`, call `load_le_bytes(0xa9e, 4)`
  have hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 127)) usR2Mid1 := by
    simpa [usR2Mid1] using CodeAt.sub hcode 127 5 (by decide)
  have hstM1 := symRun_reloc usSymR2Mid1 usIndepR2Mid1 hsubM1 u5 hu5pc'
    (by simp only [Result.obligs, usSymR2Mid1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          BitVec.add_zero, and_true])
  set u6 := usSymR2Mid1.res.st.toState u5 _ with hu6
  have hregM1 : RegsPreserved [.x5, .x10, .x11] u5 u6 := SymState.regsPreserved (by decide) u5 _
  have hmemM1 : MemEqOutside [(0x1060, 0x1068)] u5 u6 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu6, SymState.toState_getMem, memEval_eq_of_ne u5 _ a (by
      intro kv hkv; simp only [usSymR2Mid1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, BitVec.add_zero] at h1; change a.toNat = 0x1060 at h1; omega)]
  have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * 132) := by
    simp only [hu6, SymState.toState_pc, usSymR2Mid1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf132 : fetch image u6 = some (.base (.JAL .x1 0x1ffcd8#21)) := by
    rw [CodeAt.fetch_at hcode 132 _ us_jal_132 u6 hu6pc, dec_jal_132]
  have hj132 := Steps.of_jal_ra hf132
  set u6j := (u6.setReg .x1 (u6.pc + 4#64)).setPC (u6.pc + signExtend21 0x1ffcd8#21) with hu6j
  have hu6j_pc : u6j.pc = base - 0x118#64 := by
    change u6.pc + signExtend21 0x1ffcd8#21 = base - 0x118#64
    rw [hu6pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 132) + signExtend21 0x1ffcd8#21 = -0x118#64 by decide,
      ← sub_eq_add_neg]
  have hraw6j : readBuffer u6j 80 WIDE_BYTES = raw :=
    readBuffer_of_memEqOutside (ranges := [(0x1060, 0x1090)]) hraw (fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [hu6j, MachineState.getMem_setPC, MachineState.getMem_setReg,
          hmemM1 a (by intro r hr; simp at hr; subst hr; omega),
          hmem5_3, hmem_s3 a (by intro r hr; simp at hr; subst hr; omega)])
      (by intro r hr; simp at hr; subst hr; right; unfold WIDE_BYTES; decide)
  obtain ⟨u7, hstL2, hu7pc, hu7_10, hregL2, hmemL2⟩ :=
    loadLeBytes_spec hllb u6j hu6j_pc 0xa9e#64 4 (by decide) (by decide) (by decide)
      (by rw [hu6j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [hu6, SymState.toState_getReg, usSymR2Mid1.res, RegFile.get, E.eval, BinOp.eval, hu5_8]; rfl)
      (by rw [hu6j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [hu6, usSymR2Mid1.res, RegFile.get, E.eval])
  have hu7pc' : u7.pc = base + BitVec.ofNat 64 (4 * 133) := by
    rw [hu7pc, hu6j, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu6pc]
    exact jal_ret_pc_eq hbase4 132 (by decide)
  have hu7_8 : u7.getReg .x8 = 0xa96#64 := by
    rw [hregL2 .x8 (by decide), hu6j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hregM1 .x8 (by decide), hu5_8]
  have hu7_21 : u7.getReg .x21 = BitVec.ofNat 64 (digs.getD 9 0) := by
    rw [hregL2 .x21 (by decide), hu6j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hregM1 .x21 (by decide), hu5_21]
  have hmem7_6 : ∀ a, u7.getMem a = u6.getMem a := fun a => by
    rw [hmemL2, hu6j, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- `[133..142]` combine bit 96, store at `ADDR_R97 + 8`, call `load_le_bytes(0xaa2, 8)`
  have hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 133)) usR2Mid2 := by
    simpa [usR2Mid2] using CodeAt.sub hcode 133 9 (by decide)
  have hstM2 := symRun_reloc usSymR2Mid2 usIndepR2Mid2 hsubM2 u7 hu7pc'
    (by simp only [Result.obligs, usSymR2Mid2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, and_true])
  set u8 := usSymR2Mid2.res.st.toState u7 _ with hu8
  have hregM2 : RegsPreserved [.x5, .x6, .x10, .x11] u7 u8 := SymState.regsPreserved (by decide) u7 _
  have hmemM2 : MemEqOutside [(0x1068, 0x1070)] u7 u8 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu8, SymState.toState_getMem, memEval_eq_of_ne u7 _ a (by
      intro kv hkv; simp only [usSymR2Mid2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval] at h1; change a.toNat = 0x1068 at h1; omega)]
  have hu8pc : u8.pc = base + BitVec.ofNat 64 (4 * 142) := by
    simp only [hu8, SymState.toState_pc, usSymR2Mid2.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf142 : fetch image u8 = some (.base (.JAL .x1 0x1ffcb0#21)) := by
    rw [CodeAt.fetch_at hcode 142 _ us_jal_142 u8 hu8pc, dec_jal_142]
  have hj142 := Steps.of_jal_ra hf142
  set u8j := (u8.setReg .x1 (u8.pc + 4#64)).setPC (u8.pc + signExtend21 0x1ffcb0#21) with hu8j
  have hu8j_pc : u8j.pc = base - 0x118#64 := by
    change u8.pc + signExtend21 0x1ffcb0#21 = base - 0x118#64
    rw [hu8pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 142) + signExtend21 0x1ffcb0#21 = -0x118#64 by decide,
      ← sub_eq_add_neg]
  have hmem_s8 : MemEqOutside [(0x1060, 0x1090)] s u8 := fun a ha => by
    have h0 := ha _ List.mem_cons_self
    rw [hmemM2 a (by intro r hr; simp at hr; subst hr; omega), hmem7_6,
        hmemM1 a (by intro r hr; simp at hr; subst hr; omega), hmem5_3,
        hmem_s3 a (by intro r hr; simp at hr; subst hr; omega)]
  have hraw8j : readBuffer u8j 80 WIDE_BYTES = raw :=
    readBuffer_of_memEqOutside (ranges := [(0x1060, 0x1090)]) hraw (fun a ha => by
      rw [hu8j, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem_s8 a ha])
      (by intro r hr; simp at hr; subst hr; right; unfold WIDE_BYTES; decide)
  obtain ⟨u9, hstL3, hu9pc, hu9_10, hregL3, hmemL3⟩ :=
    loadLeBytes_spec hllb u8j hu8j_pc 0xaa2#64 8 (by decide) (by decide) (by decide)
      (by rw [hu8j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [hu8, SymState.toState_getReg, usSymR2Mid2.res, RegFile.get, E.eval, BinOp.eval, hu7_8]; rfl)
      (by rw [hu8j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [hu8, usSymR2Mid2.res, RegFile.get, E.eval])
  have hu9pc' : u9.pc = base + BitVec.ofNat 64 (4 * 143) := by
    rw [hu9pc, hu8j, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu8pc]
    exact jal_ret_pc_eq hbase4 142 (by decide)
  have hu9_8 : u9.getReg .x8 = 0xa96#64 := by
    rw [hregL3 .x8 (by decide), hu8j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hregM2 .x8 (by decide), hu7_8]
  -- `[143..146]` save `s6`, call `load_le_bytes(0xaaa, 8)`
  have hsubM3 : CodeAt image (base + BitVec.ofNat 64 (4 * 143)) usR2Mid3 := by
    simpa [usR2Mid3] using CodeAt.sub hcode 143 3 (by decide)
  have hstM3 := symRun_reloc usSymR2Mid3 usIndepR2Mid3 hsubM3 u9 hu9pc'
    (by simp [Result.obligs, usSymR2Mid3.res, Oblig.all])
  set u10 := usSymR2Mid3.res.st.toState u9 _ with hu10
  have hregM3 : RegsPreserved [.x10, .x11, .x22] u9 u10 := SymState.regsPreserved (by decide) u9 _
  have hmemM3 : ∀ a, u10.getMem a = u9.getMem a := SymState.memEq_of_nil usMemR2Mid3 u9 _
  have hu10pc : u10.pc = base + BitVec.ofNat 64 (4 * 146) := by
    simp only [hu10, SymState.toState_pc, usSymR2Mid3.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf146 : fetch image u10 = some (.base (.JAL .x1 0x1ffca0#21)) := by
    rw [CodeAt.fetch_at hcode 146 _ us_jal_146 u10 hu10pc, dec_jal_146]
  have hj146 := Steps.of_jal_ra hf146
  set u10j := (u10.setReg .x1 (u10.pc + 4#64)).setPC (u10.pc + signExtend21 0x1ffca0#21) with hu10j
  have hu10j_pc : u10j.pc = base - 0x118#64 := by
    change u10.pc + signExtend21 0x1ffca0#21 = base - 0x118#64
    rw [hu10pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 146) + signExtend21 0x1ffca0#21 = -0x118#64 by decide,
      ← sub_eq_add_neg]
  have hmem10j_8 : ∀ a, u10j.getMem a = u8.getMem a := fun a => by
    rw [hu10j, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemM3, hmemL3,
        hu8j, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hraw10j : readBuffer u10j 80 WIDE_BYTES = raw :=
    readBuffer_of_memEqOutside (ranges := [(0x1060, 0x1090)]) hraw (fun a ha => by rw [hmem10j_8, hmem_s8 a ha])
      (by intro r hr; simp at hr; subst hr; right; unfold WIDE_BYTES; decide)
  obtain ⟨u11, hstL4, hu11pc, hu11_10, hregL4, hmemL4⟩ :=
    loadLeBytes_spec hllb u10j hu10j_pc 0xaaa#64 8 (by decide) (by decide) (by decide)
      (by rw [hu10j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [hu10, SymState.toState_getReg, usSymR2Mid3.res, RegFile.get, E.eval, BinOp.eval, hu9_8]; rfl)
      (by rw [hu10j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [hu10, usSymR2Mid3.res, RegFile.get, E.eval])
  have hu11pc' : u11.pc = base + BitVec.ofNat 64 (4 * 147) := by
    rw [hu11pc, hu10j, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu10pc]
    exact jal_ret_pc_eq hbase4 146 (by decide)
  -- `[147..151]` save `s7` and init Region 0c registers
  have hsubE : CodeAt image (base + BitVec.ofNat 64 (4 * 147)) usR2End := by
    simpa [usR2End] using CodeAt.sub hcode 147 5 (by decide)
  have hstE := symRun_reloc usSymR2End usIndepR2End hsubE u11 hu11pc'
    (by simp [Result.obligs, usSymR2End.res, Oblig.all])
  set t := usSymR2End.res.st.toState u11 _ with ht
  have hregE : RegsPreserved [.x8, .x9, .x18, .x20, .x23] u11 t := SymState.regsPreserved (by decide) u11 _
  have hmem_t8 : ∀ a, t.getMem a = u8.getMem a := fun a => by
    rw [SymState.memEq_of_nil usMemR2End, hmemL4, hmem10j_8]
  have hmid_lo : BitVec.ofNat 64 (readBuffer u8j 0xaa2 8).toNat = raw.extractLsb' BIT_OFF_MID 64 := by
    have hsub := readBuffer_sub_raw hraw8j 2642 8 (by unfold WIDE_BYTES; decide)
    rw [show (0xaa2 : Nat) = 80 + 2642 by decide, hsub]
    apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (BitVec.isLt _)]
    exact congrArg BitVec.toNat (by unfold BIT_OFF_MID BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; rfl)
  have hmid_hi : BitVec.ofNat 64 (readBuffer u10j 0xaaa 8).toNat = raw.extractLsb' (BIT_OFF_MID + 64) 64 := by
    have hsub := readBuffer_sub_raw hraw10j 2650 8 (by unfold WIDE_BYTES; decide)
    rw [show (0xaaa : Nat) = 80 + 2650 by decide, hsub]
    apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (BitVec.isLt _)]
    exact congrArg BitVec.toNat (by unfold BIT_OFF_MID BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; rfl)
  have hstTot := hst0.trans (hst1.trans (hst2.trans (hst3.trans (hstP1.trans (hj126.trans (hstL1.trans
    (hstM1.trans (hj132.trans (hstL2.trans (hstM2.trans (hj142.trans (hstL3.trans (hstM3.trans
    (hj146.trans (hstL4.trans hstE)))))))))))))))
  refine ⟨t, Steps.of_eq hstTot
      (by rw [show usSymCtr0.res.steps = 4 from rfl, show usSymCtr1.res.steps = 2 from rfl,
              show usSymCtr2.res.steps = 2 from rfl, show usSymCtr3.res.steps = 2 from rfl,
              show usSymR2Pre1.res.steps = 5 from rfl, show usSymR2Mid1.res.steps = 5 from rfl,
              show usSymR2Mid2.res.steps = 9 from rfl, show usSymR2Mid3.res.steps = 3 from rfl,
              show usSymR2End.res.steps = 5 from rfl])
      (by rw [show usSymCtr0.res.cycles = 4 from rfl, show usSymCtr1.res.cycles = 2 from rfl,
              show usSymCtr2.res.cycles = 2 from rfl, show usSymCtr3.res.cycles = 2 from rfl,
              show usSymR2Pre1.res.cycles = 5 from rfl, show usSymR2Mid1.res.cycles = 5 from rfl,
              show usSymR2Mid2.res.cycles = 9 from rfl, show usSymR2Mid3.res.cycles = 3 from rfl,
              show usSymR2End.res.cycles = 5 from rfl]),
    by simp only [ht, SymState.toState_pc, usSymR2End.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
    by simp [ht, usSymR2End.res, RegFile.get, E.eval],
    by simp [ht, usSymR2End.res, RegFile.get, E.eval],
    by simp [ht, usSymR2End.res, RegFile.get, E.eval],
    by rw [hregE .x19 (by decide), hregL4 .x19 (by decide), hu10j, MachineState.getReg_setPC,
         MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregM3 .x19 (by decide), hregL3 .x19 (by decide),
         hu8j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregM2 .x19 (by decide),
         hregL2 .x19 (by decide), hu6j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
         hregM1 .x19 (by decide), hregL1 .x19 (by decide), hu4j, MachineState.getReg_setPC,
         MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregP1 .x19 (by decide), hu3_19],
    by simp only [ht, SymState.toState_getReg, usSymR2End.res, RegFile.get, E.eval, BinOp.eval],
    by rw [hregE .x21 (by decide), hregL4 .x21 (by decide), hu10j, MachineState.getReg_setPC,
         MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregM3 .x21 (by decide), hregL3 .x21 (by decide),
         hu8j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
         hregM2 .x21 (by decide), hu7_21],
    by rw [hregE .x22 (by decide), hregL4 .x22 (by decide), hu10j, MachineState.getReg_setPC,
         MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [hu10, SymState.toState_getReg, usSymR2Mid3.res, RegFile.get, E.eval, BinOp.eval,
         hu9_10, BitVec.add_zero, show (0xaa2#64 : Word).toNat = 0xaa2 from rfl, hmid_lo],
    by simp only [ht, SymState.toState_getReg, usSymR2End.res, RegFile.get, E.eval, BinOp.eval,
         hu11_10, BitVec.add_zero, show (0xaaa#64 : Word).toNat = 0xaaa from rfl, hmid_hi],
    by rw [hmem_t8, hmemM2 _ (by intro r hr; simp at hr; subst hr; decide), hmem7_6]
       simp only [hu6, SymState.toState_getMem, usSymR2Mid1.res, memEval, Addr.eval, E.eval, BinOp.eval,
         hu5_10', BitVec.add_zero]
       rw [if_pos (by decide)],
    by rw [hmem_t8]
       simp only [hu8, SymState.toState_getMem, usSymR2Mid2.res, memEval, Addr.eval, E.eval, BinOp.eval,
         hu7_10, hu7_21, show (6#64 : Word).toNat % 64 = 6 from rfl, show (32#64 : Word).toNat % 64 = 32 from rfl]
       rw [if_pos (by decide), show (0xa9e#64 : Word).toNat = 0xa9e from rfl]
       exact rHi_eq_of_readBuffer hraw6j hmid7,
    fun l => by
      have ha : (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)).toNat = 0x1070 + 8 * l.val := by
        rw [BitVec.toNat_add, show ADDR_CTRS.toNat = 0x1070 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmem_t8, hmemM2 _ (by intro r hr; simp at hr; subst hr; omega), hmem7_6,
          hmemM1 _ (by intro r hr; simp at hr; subst hr; omega), hmem5_3]; exact hctrs3 l,
    fun r hr => by
      have hm : ∀ (cl : List Reg), (∀ x ∈ cl, x ∈ usR2Clob) → ∀ {a b : MachineState},
          RegsPreserved cl a b → b.getReg r = a.getReg r := fun cl hsub _ _ hp => hp r fun hx => hr (hsub _ hx)
      have hne1 : Reg.x1 ≠ r := fun h => hr (by subst h; decide)
      rw [hm _ (by decide) hregE, hm _ (by decide) hregL4, hu10j, MachineState.getReg_setPC,
          MachineState.getReg_setReg_ne _ _ _ _ hne1, hm _ (by decide) hregM3, hm _ (by decide) hregL3,
          hu8j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1,
          hm _ (by decide) hregM2, hm _ (by decide) hregL2, hu6j, MachineState.getReg_setPC,
          MachineState.getReg_setReg_ne _ _ _ _ hne1, hm _ (by decide) hregM1, hm _ (by decide) hregL1,
          hu4j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1,
          hm _ (by decide) hregP1, hm _ (by decide) hreg3, hm _ (by decide) hreg2,
          hm _ (by decide) hreg1, hm _ (by decide) hreg0],
    fun a ha => by rw [hmem_t8, hmem_s8 a ha]⟩


end ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR2
