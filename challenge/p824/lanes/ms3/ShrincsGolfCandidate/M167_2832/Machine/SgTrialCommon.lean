import ShrincsGolfCandidate.M167_2832.Machine.L3HeapProof
import ShrincsGolfCandidate.M167_2832.Machine.SVSignCode
import ShrincsGolfCandidate.M167_2832.Machine.SgCheckHMsgProof
import ShrincsGolfCandidate.M167_2832.Machine.SgHMsgProof
import ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpProof
import ShrincsGolfCandidate.M167_2832.Machine.SgWotsCumAProof
import ShrincsGolfCandidate.M167_2832.Machine.BgsSignProof
import ShrincsGolfCandidate.M167_2832.Machine.HtSignProof
import ShrincsGolfCandidate.M167_2832.Machine.PackSigProof

/-!
# `M167_2832` Sign Trial-Loop Common Predicates & Glue (`SgTrialCommon.lean`)

Exports:
- `SignCode` + `signCode_SG` + `sg_jal` + `steps_le_cycles`
- `MsgInMem`, `TopTargetInMem`, `HMsgBufReady`, `BadL3InMem`, `BadL2InMem`, `SgLoopEnv`
- `rAt_add_words`, `bitmap_test_bit`, `bitmap_or_bit`
- `signAttemptParsedM_eq_bind_signHtAllM`, `parsedSigInMem_of_bgs_ht`
- `sg_prep_hbuf_spec` (`CODE_sg_start[65..76]`)
- `sg_trial_next_spec` (`CODE_sg_start[173..174]`)
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgTrialCommon

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.BgsSignProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignGrind
open ShrincsGolfCandidate.M167_2832.Machine.HtSignProof
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 1. Code Bundle, JAL & Cycle Helpers -/

structure SignCode (image : Image) : Prop where
  sg    : CodeAt image 0x1000#64 CODE_sg_start
  htl   : HtLeafCode image 0x1308#64
  dm128 : CodeAt image SG_PC_divmod_128_64 CODE_divmod_128_64
  chm   : CodeAt image SG_PC_check_hmsg CODE_check_hmsg
  dhf   : CodeAt image SG_PC_decode_hmsg_fields CODE_decode_hmsg_fields
  dp0   : CodeAt image SG_PC_build_dp0_only CODE_build_dp0_only
  cuma  : CodeAt image SG_PC_build_cum_a CODE_build_cum_a
  bgs   : BgsSignCode image
  hts   : HtSignCode image
  finishJump : CodeAt image 0x12c8#64 SVSignCode.finishJump
  dispatch : CodeAt image 0x3690#64 SVSignCode.dispatchCode
  ps    : PackSigCode image

theorem signCode_SG : SignCode signImage :=
  ⟨codeAt_SG_sg_start, htLeafCode_SG, codeAt_SG_divmod_128_64, codeAt_SG_check_hmsg,
   codeAt_SG_decode_hmsg_fields, codeAt_SG_build_dp0_only, codeAt_SG_build_cum_a,
   bgsSignCode_SG, htSignCode_SG, SVSignCode.onLinkedImage SVSignCode.codeAt_finishJump,
   SVSignCode.onLinkedImage SVSignCode.codeAt_dispatchCode, PackSigCode.signImage⟩

theorem sg_jal {image : Image} {base : Word} {code : List (BitVec 32)}
    (hc : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)) :=
  Steps.of_jal_ra (by rw [CodeAt.fetch_at hc idx w hw s hpc, hdec])

theorem instructionCycles_pos (i : Instruction) : 1 ≤ instructionCycles i := by
  unfold instructionCycles; split <;> decide

theorem steps_le_cycles {image : Image} {s t : MachineState} {k c : Nat}
    (h : Steps image s k c t) : k ≤ c := by
  induction h with
  | refl => exact le_rfl
  | @step _ _ _ i _ _ _ _ _ ih => have := instructionCycles_pos i; omega

/-! ### 2. Loop Environment Predicates -/

def MsgInMem (s : MachineState) (msg : Message) : Prop :=
  s.getMem 0x30#64 = msg.extractLsb' 0 64 ∧
  s.getMem 0x38#64 = msg.extractLsb' 64 64 ∧
  s.getMem 0x40#64 = msg.extractLsb' 128 64 ∧
  s.getMem 0x48#64 = msg.extractLsb' 192 64

def TopTargetInMem (s : MachineState) (l3Heap : L3Heap) : Prop :=
  s.getMem 0x1380#64 = BitVec.ofNat 64 (authTopStrip l3Heap.topLeft).2 ∧
  s.getMem 0x1388#64 = BitVec.ofNat 64 (authTopStrip l3Heap.topRight).2 ∧
  s.getMem 0x1390#64 = BitVec.ofNat 64 ((authTopStrip l3Heap.topLeft).1 % 2 ^ 64) ∧
  s.getMem 0x1398#64 = BitVec.ofNat 64 ((authTopStrip l3Heap.topLeft).1 / 2 ^ 64) ∧
  s.getMem 0x13a0#64 = BitVec.ofNat 64 ((authTopStrip l3Heap.topRight).1 % 2 ^ 64) ∧
  s.getMem 0x13a8#64 = BitVec.ofNat 64 ((authTopStrip l3Heap.topRight).1 / 2 ^ 64)

def HMsgBufReady (s : MachineState) (msg : Message) : Prop :=
  s.getMem 0x1000#64 = 3#64 ∧
  s.getMem 0x1018#64 = msg.extractLsb' 0 64 ∧
  s.getMem 0x1020#64 = msg.extractLsb' 64 64 ∧
  s.getMem 0x1028#64 = msg.extractLsb' 128 64 ∧
  s.getMem 0x1030#64 = msg.extractLsb' 192 64 ∧
  s.getMem 0x1038#64 = 0#64

def BadL3InMem (s : MachineState) (badL3 : List Nat) : Prop :=
  ∀ i < 512, (s.getMem (0x60000#64 + BitVec.ofNat 64 (8 * (i / 64)))).getLsbD (i % 64) = badL3.contains i

def BadL2InMem (s : MachineState) (badL2 : List (Nat × Nat)) : Prop :=
  ∀ lf3 < 512, ∀ lf2 < 512,
    (s.getMem (0x61000#64 + BitVec.ofNat 64 (8 * ((512 * lf3 + lf2) / 64)))).getLsbD ((512 * lf3 + lf2) % 64) =
      badL2.contains (lf3, lf2)

structure SgLoopEnv (s : MachineState) (skSeed : BitVec 128) (msg : Message)
    (l3Heap : L3Heap) (r0 : RVal) (trial rejCnt : Nat)
    (badL3 : List Nat) (badL2 : List (Nat × Nat)) : Prop where
  ro   : RodataAt s
  sk   : SkSeedInMem s skSeed
  msgM : MsgInMem s msg
  l3   : L3HeapInMem s l3Heap
  topT : TopTargetInMem s l3Heap
  dpA  : Dp0TableAt s ADDR_DP0_A 11 43 418
  dpB  : Dp0TableAt s ADDR_DP0_B 11 53 471
  cum  : CumATableAt s
  bL3  : BadL3InMem s badL3
  bL2  : BadL2InMem s badL2
  sp   : s.getReg .x2 = 0xfffbf0#64
  s0   : s.getReg .x8 = BitVec.ofNat 64 (r0.toNat % 2 ^ 64)
  s1   : s.getReg .x9 = BitVec.ofNat 64 (r0.toNat / 2 ^ 64)
  s2   : s.getReg .x18 = BitVec.ofNat 64 trial
  s3   : s.getReg .x19 = BitVec.ofNat 64 M_FTS
  s4   : s.getReg .x20 = BitVec.ofNat 64 rejCnt
  s5   : s.getReg .x21 = 0x1380#64
  s6   : s.getReg .x22 = BitVec.ofNat 64 (authTopStrip l3Heap.topLeft).2
  s7   : s.getReg .x23 = BitVec.ofNat 64 (authTopStrip l3Heap.topRight).2

/-! ### 3. Preservation Lemmas -/

theorem msgInMem_of_memEqOutside {rs : List (Nat × Nat)} {s t : MachineState} {msg : Message}
    (h : MsgInMem s msg) (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, 0x50 ≤ r.1 ∨ r.2 ≤ 0x30) : MsgInMem t msg :=
  ⟨(hm 0x30#64 (fun r hr => by rcases hdisj r hr with h1 | h2; left; simp; omega; right; simp; omega)).trans h.1,
   (hm 0x38#64 (fun r hr => by rcases hdisj r hr with h1 | h2; left; simp; omega; right; simp; omega)).trans h.2.1,
   (hm 0x40#64 (fun r hr => by rcases hdisj r hr with h1 | h2; left; simp; omega; right; simp; omega)).trans h.2.2.1,
   (hm 0x48#64 (fun r hr => by rcases hdisj r hr with h1 | h2; left; simp; omega; right; simp; omega)).trans h.2.2.2⟩

theorem topTargetInMem_of_memEqOutside {rs : List (Nat × Nat)} {s t : MachineState} {l3 : L3Heap}
    (h : TopTargetInMem s l3) (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, 0x13b0 ≤ r.1 ∨ r.2 ≤ 0x1380) : TopTargetInMem t l3 :=
  ⟨(hm 0x1380#64 (fun r hr => by rcases hdisj r hr with h1 | h2; left; simp; omega; right; simp; omega)).trans h.1,
   (hm 0x1388#64 (fun r hr => by rcases hdisj r hr with h1 | h2; left; simp; omega; right; simp; omega)).trans h.2.1,
   (hm 0x1390#64 (fun r hr => by rcases hdisj r hr with h1 | h2; left; simp; omega; right; simp; omega)).trans h.2.2.1,
   (hm 0x1398#64 (fun r hr => by rcases hdisj r hr with h1 | h2; left; simp; omega; right; simp; omega)).trans h.2.2.2.1,
   (hm 0x13a0#64 (fun r hr => by rcases hdisj r hr with h1 | h2; left; simp; omega; right; simp; omega)).trans h.2.2.2.2.1,
   (hm 0x13a8#64 (fun r hr => by rcases hdisj r hr with h1 | h2; left; simp; omega; right; simp; omega)).trans h.2.2.2.2.2⟩

theorem badL3InMem_of_memEqOutside {rs : List (Nat × Nat)} {s t : MachineState} {badL3 : List Nat}
    (h : BadL3InMem s badL3) (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, 0x60040 ≤ r.1 ∨ r.2 ≤ 0x60000) : BadL3InMem t badL3 := fun i hi => by
  have ha : (0x60000#64 + BitVec.ofNat 64 (8 * (i / 64))).toNat = 0x60000 + 8 * (i / 64) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hm _ (fun r hr => by rcases hdisj r hr with h1 | h2; left; rw [ha]; omega; right; rw [ha]; omega)]
  exact h i hi

theorem badL2InMem_of_memEqOutside {rs : List (Nat × Nat)} {s t : MachineState} {badL2 : List (Nat × Nat)}
    (h : BadL2InMem s badL2) (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, 0x69000 ≤ r.1 ∨ r.2 ≤ 0x61000) : BadL2InMem t badL2 := fun lf3 h3 lf2 h2 => by
  have ha : (0x61000#64 + BitVec.ofNat 64 (8 * ((512 * lf3 + lf2) / 64))).toNat = 0x61000 + 8 * ((512 * lf3 + lf2) / 64) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hm _ (fun r hr => by rcases hdisj r hr with h1 | h2'; left; rw [ha]; omega; right; rw [ha]; omega)]
  exact h lf3 h3 lf2 h2

theorem l3HeapInMem_of_memEqOutside {rs : List (Nat × Nat)} {s t : MachineState} {l3 : L3Heap}
    (h : L3HeapInMem s l3) (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, 0x58000 ≤ r.1 ∨ r.2 ≤ 0x50000) : L3HeapInMem t l3 := by
  refine ⟨h.1, fun k hk => ⟨(h.2 k hk).1, fun j hj => ?_⟩⟩
  have hpow : 2 ^ (9 - k) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hpow512 : 2 ^ (9 - k) ≤ 512 := hpow
  have h0 : (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + j))).toNat = 0x50000 + 32 * (2 ^ (9 - k) + j) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega
  have h8 : (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + j)) + 8#64).toNat = 0x50000 + 32 * (2 ^ (9 - k) + j) + 8 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega
  have h16 : (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + j)) + 16#64).toNat = 0x50000 + 32 * (2 ^ (9 - k) + j) + 16 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega
  exact ((h.2 k hk).2 j hj).of_memEqOutside hm
    (fun r hr => by rcases hdisj r hr with ha | hb; left; rw [h0]; omega; right; rw [h0]; omega)
    (fun r hr => by rcases hdisj r hr with ha | hb; left; rw [h8]; omega; right; rw [h8]; omega)
    (fun r hr => by rcases hdisj r hr with ha | hb; left; rw [h16]; omega; right; rw [h16]; omega)

theorem SgLoopEnv.preserve {rs : List (Nat × Nat)} {clob : List Reg}
    {s t : MachineState} {skSeed : BitVec 128} {msg : Message} {l3 : L3Heap}
    {r0 : RVal} {trial rejCnt : Nat} {badL3 : List Nat} {badL2 : List (Nat × Nat)}
    (env : SgLoopEnv s skSeed msg l3 r0 trial rejCnt badL3 badL2)
    (hpr : RegsPreserved clob s t)
    (hclob : ∀ r ∈ ([.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] : List Reg), r ∉ clob)
    (hm : MemEqOutside rs s t)
    (hro : ∀ r ∈ rs, r.2 ≤ RODATA_LO)
    (hsk : ∀ r ∈ rs, 0x50 ≤ r.1)
    (htop : ∀ r ∈ rs, 0x13b0 ≤ r.1 ∨ r.2 ≤ 0x1380)
    (htab : ∀ r ∈ rs, 0x58000 ≤ r.1 ∨ r.2 ≤ 0x10000)
    (hbad : ∀ r ∈ rs, 0x69000 ≤ r.1 ∨ r.2 ≤ 0x60000) :
    SgLoopEnv t skSeed msg l3 r0 trial rejCnt badL3 badL2 :=
  { ro   := env.ro.of_memEqOutside hm hro
    sk   := env.sk.of_memEqOutside hm (fun r hr => Or.inl (by have := hsk r hr; omega)) (fun r hr => Or.inl (by have := hsk r hr; omega))
    msgM := msgInMem_of_memEqOutside env.msgM hm (fun r hr => Or.inl (hsk r hr))
    l3   := l3HeapInMem_of_memEqOutside env.l3 hm (fun r hr => by rcases htab r hr with h1 | h2; left; exact h1; right; omega)
    topT := topTargetInMem_of_memEqOutside env.topT hm htop
    dpA  := env.dpA.of_memEqOutside hm le_rfl (by decide) (by decide) (fun r hr => by rcases htab r hr with h1 | h2; left; simp [ADDR_DP0_A]; omega; right; simp [ADDR_DP0_A]; omega)
    dpB  := env.dpB.of_memEqOutside hm le_rfl (by decide) (by decide) (fun r hr => by rcases htab r hr with h1 | h2; left; simp [ADDR_DP0_B]; omega; right; simp [ADDR_DP0_B]; omega)
    cum  := env.cum.of_memEqOutside hm (fun r hr => by rcases htab r hr with h1 | h2; left; omega; right; omega)
    bL3  := badL3InMem_of_memEqOutside env.bL3 hm (fun r hr => by rcases hbad r hr with h1 | h2; left; omega; right; omega)
    bL2  := badL2InMem_of_memEqOutside env.bL2 hm (fun r hr => by rcases hbad r hr with h1 | h2; left; omega; right; omega)
    sp   := (hpr .x2 (hclob .x2 (by simp))).trans env.sp
    s0   := (hpr .x8 (hclob .x8 (by simp))).trans env.s0
    s1   := (hpr .x9 (hclob .x9 (by simp))).trans env.s1
    s2   := (hpr .x18 (hclob .x18 (by simp))).trans env.s2
    s3   := (hpr .x19 (hclob .x19 (by simp))).trans env.s3
    s4   := (hpr .x20 (hclob .x20 (by simp))).trans env.s4
    s5   := (hpr .x21 (hclob .x21 (by simp))).trans env.s5
    s6   := (hpr .x22 (hclob .x22 (by simp))).trans env.s6
    s7   := (hpr .x23 (hclob .x23 (by simp))).trans env.s7 }

/-! ### 4. Pure `rAt`, Bitmap, & `ParsedSigInMem` Bridge Lemmas -/

theorem rAt_add_words (r0 : RVal) (trial : Nat) (ht : trial < 2 ^ 64) :
    let lo : Word := BitVec.ofNat 64 (r0.toNat % 2 ^ 64) + BitVec.ofNat 64 trial
    let carry : Word := if lo.ult (BitVec.ofNat 64 (r0.toNat % 2 ^ 64)) then 1#64 else 0#64
    let hi : Word := ((BitVec.ofNat 64 (r0.toNat / 2 ^ 64) + carry) <<< ((32#64 : Word).toNat % 64)) >>> ((32#64 : Word).toNat % 64)
    lo = (rAt r0 trial).extractLsb' 0 64 ∧
    lo = BitVec.ofNat 64 ((rAt r0 trial).toNat % 2 ^ 64) ∧
    hi = ((rAt r0 trial).extractLsb' 64 32).setWidth 64 ∧
    hi = BitVec.ofNat 64 ((rAt r0 trial).toNat / 2 ^ 64) := by
  have hr0Lt : r0.toNat < 2 ^ 96 := r0.isLt
  have hrAtN : (rAt r0 trial).toNat = (r0.toNat + trial) % 2 ^ 96 := by
    unfold rAt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : trial < 2 ^ 96)]
  have hlo0_lt : r0.toNat % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hhi0_lt : r0.toNat / 2 ^ 64 < 2 ^ 32 := by omega
  have hloN : (BitVec.ofNat 64 (r0.toNat % 2 ^ 64) + BitVec.ofNat 64 trial).toNat = (r0.toNat % 2 ^ 64 + trial) % 2 ^ 64 := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt hlo0_lt, bv_ofNat_toNat_of_lt ht]
  have hlo_eq : BitVec.ofNat 64 (r0.toNat % 2 ^ 64) + BitVec.ofNat 64 trial = BitVec.ofNat 64 ((rAt r0 trial).toNat % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq; rw [hloN, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), hrAtN]
    have hdiv : (2 : Nat) ^ 64 ∣ 2 ^ 96 := Nat.pow_dvd_pow 2 (by decide)
    rw [Nat.mod_mod_of_dvd _ hdiv]; omega
  have hlo_ext : BitVec.ofNat 64 ((rAt r0 trial).toNat % 2 ^ 64) = (rAt r0 trial).extractLsb' 0 64 := by
    apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have hult : (BitVec.ofNat 64 (r0.toNat % 2 ^ 64) + BitVec.ofNat 64 trial).ult (BitVec.ofNat 64 (r0.toNat % 2 ^ 64)) =
      decide (2 ^ 64 ≤ r0.toNat % 2 ^ 64 + trial) := by
    rw [BitVec.ult, hloN, bv_ofNat_toNat_of_lt hlo0_lt]
    by_cases hc : 2 ^ 64 ≤ r0.toNat % 2 ^ 64 + trial
    · rw [decide_eq_true hc, decide_eq_true (by omega)]
    · rw [decide_eq_false hc, decide_eq_false (by omega)]
  have hsum : r0.toNat / 2 ^ 64 + (if 2 ^ 64 ≤ r0.toNat % 2 ^ 64 + trial then 1 else 0) = (r0.toNat + trial) / 2 ^ 64 := by
    split_ifs <;> omega
  have hhi_eq : (((BitVec.ofNat 64 (r0.toNat / 2 ^ 64) +
      (if (BitVec.ofNat 64 (r0.toNat % 2 ^ 64) + BitVec.ofNat 64 trial).ult (BitVec.ofNat 64 (r0.toNat % 2 ^ 64)) then 1#64 else 0#64))
      <<< ((32#64 : Word).toNat % 64)) >>> ((32#64 : Word).toNat % 64)) = BitVec.ofNat 64 ((rAt r0 trial).toNat / 2 ^ 64) := by
    rw [hult, show (32#64 : Word).toNat % 64 = 32 from rfl]
    apply BitVec.eq_of_toNat_eq
    have haddN : (BitVec.ofNat 64 (r0.toNat / 2 ^ 64) + if decide (2 ^ 64 ≤ r0.toNat % 2 ^ 64 + trial) = true then 1#64 else 0#64).toNat =
        (r0.toNat + trial) / 2 ^ 64 := by
      by_cases hc : 2 ^ 64 ≤ r0.toNat % 2 ^ 64 + trial
      · rw [decide_eq_true hc, if_pos rfl, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
          show (1#64 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        rw [if_pos hc] at hsum; exact hsum
      · rw [decide_eq_false hc, if_neg (by decide), BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega)]
        rw [if_neg hc, Nat.add_zero] at hsum; exact hsum
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, haddN, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_of_lt (by have := (rAt r0 trial).isLt; omega), hrAtN]
    have hmod : (((r0.toNat + trial) / 2 ^ 64) * 2 ^ 32 % 2 ^ 64) / 2 ^ 32 = ((r0.toNat + trial) / 2 ^ 64) % 2 ^ 32 := by
      have h1 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
      rw [h1, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (by decide)]
    rw [hmod]
    have h2 : (2 : Nat) ^ 96 = 2 ^ 32 * 2 ^ 64 := by decide
    rw [h2, Nat.mod_mul_left_div_self]
  have hhi_ext : BitVec.ofNat 64 ((rAt r0 trial).toNat / 2 ^ 64) = ((rAt r0 trial).extractLsb' 64 32).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    have hlt : (rAt r0 trial).toNat / 2 ^ 64 < 2 ^ 32 := by have := (rAt r0 trial).isLt; omega
    rw [bv_ofNat_toNat_of_lt (by omega), BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hlo_eq.trans hlo_ext, hlo_eq, hhi_eq.trans hhi_ext, hhi_eq⟩

theorem bitmap_test_bit (w : Word) (idx : Nat) :
    ((w >>> ((BitVec.ofNat 64 idx).toNat % 64)) &&& 1#64 != 0#64) = w.getLsbD (idx % 64) := by
  have hsh : (BitVec.ofNat 64 idx).toNat % 64 = idx % 64 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_mod_of_dvd idx (by decide : 64 ∣ 2 ^ 64)
  have h1 : (w >>> (idx % 64)) &&& 1#64 = if w.getLsbD (idx % 64) then 1#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    cases k with
    | zero =>
      simp only [show (0 : Nat) + idx % 64 < 64 by omega, decide_true, Bool.true_and, Nat.zero_add,
        show (1#64 : Word).getLsbD 0 = true from rfl, Bool.and_true]
      cases w.getLsbD (idx % 64) <;> rfl
    | succ k' =>
      have h1k : (1#64 : Word).getLsbD (k' + 1) = false := by
        rw [← BitVec.testBit_toNat, show (1#64 : Word).toNat = 1 from rfl, Nat.testBit_succ]; simp
      rw [h1k, Bool.and_false]
      cases w.getLsbD (idx % 64)
      · simp
      · exact h1k.symm
  rw [hsh, h1]
  cases w.getLsbD (idx % 64) <;> decide

theorem bitmap_or_bit (w : Word) (idx j : Nat) (hj : j < 64) :
    (w ||| (1#64 <<< ((BitVec.ofNat 64 idx).toNat % 64))).getLsbD j = (w.getLsbD j || decide (j = idx % 64)) := by
  have hsh : (BitVec.ofNat 64 idx).toNat % 64 = idx % 64 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_mod_of_dvd idx (by decide : 64 ∣ 2 ^ 64)
  rw [hsh, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases hge : idx % 64 ≤ j
  · have hnotlt : ¬ (j < idx % 64) := by omega
    simp only [hj, decide_true, Bool.true_and, hnotlt, decide_false, Bool.not_false]
    by_cases heq : j = idx % 64
    · subst heq; simp [show (1#64 : Word).getLsbD 0 = true from rfl]
    · have h0 : (1#64 : Word).getLsbD (j - idx % 64) = false := by
        rw [← BitVec.testBit_toNat, show (1#64 : Word).toNat = 1 from rfl,
          show j - idx % 64 = (j - idx % 64 - 1) + 1 by omega, Nat.testBit_succ]; simp
      simp [heq, h0]
  · have hlt : j < idx % 64 := by omega
    have hne : j ≠ idx % 64 := by omega
    simp only [hj, decide_true, Bool.true_and, hlt, Bool.not_true, Bool.false_and, hne, decide_false, Bool.or_false]

theorem signAttemptParsedM_eq_bind_signHtAllM (skSeed : BitVec 128) (l3Heap : L3Heap)
    (r : RVal) (gd : GoodDigest) :
    signAttemptParsedM skSeed l3Heap r gd = (do
      let topSib := l3Heap.topSib gd.lf3.val
      let authTopRem := (authTopStrip topSib).1
      let ((bgsL, bgsR), step1Guard, bgsEdges, bgsMerkle) ← bgsSignFtsM skSeed gd
      match ← signHtAllM skSeed l3Heap gd bgsL bgsR with
      | .abort => pure .exhausted
      | .retry fl => pure (.found (.inl fl))
      | .ok (rHts, a0Rems, s1s, htChs, htMks) =>
        pure (.found (.inr (mkParsedSig r rHts authTopRem a0Rems
          (step1Guard :: s1s) (bgsEdges ++ htChs) (bgsMerkle ++ htMks))))) := by
  unfold signAttemptParsedM signHtAllM; dsimp only
  apply congrArg (Bind.bind _); funext ⟨⟨bgsL, bgsR⟩, step1Guard, bgsEdges, bgsMerkle⟩
  simp only [bind_assoc]
  apply congrArg (Bind.bind _); funext res0; rcases res0 with _ | (_ | v0)
  · simp only [pure_bind]
  · simp only [pure_bind]
  ·
    rcases v0 with ⟨r0, a0, s0, c0, m0, l0, r0n⟩
    simp only [bind_assoc]; apply congrArg (Bind.bind _); funext res1; rcases res1 with _ | (_ | v1)
    · simp only [pure_bind]
    · simp only [pure_bind]
    ·
      rcases v1 with ⟨r1, a1, s1, c1, m1, l1, r1n⟩
      simp only [bind_assoc]; apply congrArg (Bind.bind _); funext res2; rcases res2 with _ | (_ | v2)
      · simp only [pure_bind]
      · simp only [pure_bind]
      ·
        rcases v2 with ⟨r2, a2, s2, c2, m2, l2, r2n⟩
        simp only [bind_assoc]; apply congrArg (Bind.bind _); funext res3; rcases res3 with _ | (_ | v3)
        · simp only [pure_bind]
        · simp only [pure_bind]
        · rcases v3 with ⟨r3, a3, s3, c3, m3, _, _⟩; simp only [pure_bind, List.append_assoc]

theorem parsedSigInMem_of_bgs_ht {t : MachineState} {r : RVal} {authTopRem : Nat}
    {step1Guard : Node} {bgsEdges bgsMerkle : List Node}
    {rHts a0Rems : List Nat} {s1s htChs htMks : List Node}
    (hr0 : t.getMem ADDR_R97 = BitVec.ofNat 64 (r.toNat % 2 ^ 64))
    (hr8 : t.getMem (ADDR_R97 + 8#64) = BitVec.ofNat 64 (r.toNat / 2 ^ 64))
    (hat0 : t.getMem ADDR_CARRY_REM = BitVec.ofNat 64 (authTopRem % 2 ^ 64))
    (hat8 : t.getMem (ADDR_CARRY_REM + 8#64) = BitVec.ofNat 64 (authTopRem / 2 ^ 64))
    (hs1G : NodeAt t ADDR_NARR step1Guard)
    (hbE : NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 5)) 46 bgsEdges)
    (hbM : NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 134)) 4 bgsMerkle)
    (hht : HtSignOkMem t rHts a0Rems s1s htChs htMks) :
    ParsedSigInMem t (mkParsedSig r rHts authTopRem a0Rems
      (step1Guard :: s1s) (bgsEdges ++ htChs) (bgsMerkle ++ htMks)) := by
  rcases hht with ⟨hrL, haL, hsL, hcL, hmL, hctrs, ha0s, hs1s, hchs, hmks⟩
  refine ⟨hr0, hr8, fun l => (hctrs l.val l.isLt).2, ?_, ?_, ?_⟩
  · intro ⟨c, hc⟩
    cases c with
    | zero => simpa [mkParsedSig, ParsedSig.carryRem] using And.intro hat0 hat8
    | succ c' =>
      have hc4 : c' < 4 := by unfold N_CARRY_TOTAL at hc; omega
      simpa [mkParsedSig, ParsedSig.carryRem, show 16 * (c' + 1) = 16 + 16 * c' by omega] using ha0s c' hc4
  · intro ⟨i, hi⟩
    unfold N_CHAIN_LIKE at hi
    by_cases h5 : i < 5
    · simp only [ParsedSig.chainLike, mkParsedSig, show i < N_STEP1 by unfold N_STEP1; omega, ↓reduceDIte]
      cases i with
      | zero => simpa using hs1G
      | succ i' =>
        have h := hs1s.2 i' (by omega)
        rwa [BitVec.add_assoc, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add,
          show 32 + 32 * i' = 32 * (i' + 1) by omega] at h
    · simp only [ParsedSig.chainLike, mkParsedSig, show ¬ (i < N_STEP1) by unfold N_STEP1; omega, ↓reduceDIte]
      by_cases h51 : i < 51
      · have hlt : i - 5 < bgsEdges.length := by rw [hbE.1]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
        have h := hbE.2 (i - 5) (by omega)
        rwa [BitVec.add_assoc, bv_ofNat_add, show 32 * 5 + 32 * (i - 5) = 32 * i by omega] at h
      · have hge : bgsEdges.length ≤ i - 5 := by rw [hbE.1]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, ← List.getD_eq_getElem?_getD, hbE.1,
          show i - 5 - 46 = i - 51 by omega]
        have h := hchs.2 (i - 51) (by omega)
        rwa [BitVec.add_assoc, bv_ofNat_add, show 32 * 51 + 32 * (i - 51) = 32 * i by omega] at h
  · intro ⟨j, hj⟩
    unfold N_MERKLE_UNCARRY at hj
    simp only [mkParsedSig]
    by_cases h4 : j < 4
    · have hlt : j < bgsMerkle.length := by rw [hbM.1]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      have h := hbM.2 j h4
      rwa [BitVec.add_assoc, bv_ofNat_add, show 32 * 134 + 32 * j = 32 * (N_CHAIN_LIKE + j) by unfold N_CHAIN_LIKE; omega] at h
    · have hge : bgsMerkle.length ≤ j := by rw [hbM.1]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, ← List.getD_eq_getElem?_getD, hbM.1]
      have h := hmks.2 (j - 4) (by omega)
      rwa [BitVec.add_assoc, bv_ofNat_add, show 32 * 138 + 32 * (j - 4) = 32 * (N_CHAIN_LIKE + j) by unfold N_CHAIN_LIKE; omega] at h

/-! ### 5. `sg_prep_hbuf_spec` (`65..76`) & `sg_trial_next_spec` (`173..174`) -/

private def sgPrepHbufBlk : List (BitVec 32) := (CODE_sg_start.drop 65).take 12
private def sgNextBlk     : List (BitVec 32) := (CODE_sg_start.drop 173).take 2

shrincs_block sgPrepHbufSym := symRun {} sgPrepHbufBlk 0x1000#64 16
shrincs_block sgNextSym     := symRun {} sgNextBlk     0x1000#64 4

private theorem sgIndepPrepHbuf : allPcIndep sgPrepHbufBlk = true := rfl
private theorem sgIndepNext     : allPcIndep sgNextBlk     = true := rfl
private theorem sgPresPrepHbuf  : regFilePreserved [.x5, .x6, .x10] sgPrepHbufSym.res.st.regs = true := rfl
private theorem sgPresNext      : regFilePreserved [.x18] sgNextSym.res.st.regs = true := rfl
private theorem sgMemNext       : sgNextSym.res.st.mem = [] := rfl

theorem sg_prep_hbuf_spec {image : Image} (hc : CodeAt image 0x1000#64 CODE_sg_start)
    (msg : Message) (s : MachineState) (hpc : s.pc = 0x1104#64) (hmsg : MsgInMem s msg) :
    ∃ t : MachineState,
      Steps image s 12 12 t ∧
      t.pc = 0x1134#64 ∧
      RegsPreserved [.x5, .x6, .x10] s t ∧
      MemEqOutside [(0x1000, 0x1040)] s t ∧
      HMsgBufReady t msg := by
  have hst := symRun_reloc sgPrepHbufSym sgIndepPrepHbuf (CodeAt.sub hc 65 12 (by decide)) s
    (by rw [hpc]; decide) (by trivial)
  set t := sgPrepHbufSym.res.st.toState s (sgPrepHbufSym.res.pc.eval s + ((0x1000#64 + BitVec.ofNat 64 (4 * 65)) - 0x1000#64))
  refine ⟨t, Steps.of_eq hst (by dsimp only [sgPrepHbufSym.res]) (by dsimp only [sgPrepHbufSym.res]),
    by rw [SymState.toState_pc]; dsimp only [sgPrepHbufSym.res, E.eval]; decide,
    regsPreserved_of_sym sgPresPrepHbuf s _, ?_, ?_⟩
  · apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [sgPrepHbufSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; simp at h))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [SymState.toState_getMem]; dsimp only [sgPrepHbufSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, ↓reduceIte]; rfl
    · rw [SymState.toState_getMem]; dsimp only [sgPrepHbufSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, ↓reduceIte, E.eval]; exact hmsg.1
    · rw [SymState.toState_getMem]; dsimp only [sgPrepHbufSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, ↓reduceIte, E.eval]; exact hmsg.2.1
    · rw [SymState.toState_getMem]; dsimp only [sgPrepHbufSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, ↓reduceIte, E.eval]; exact hmsg.2.2.1
    · rw [SymState.toState_getMem]; dsimp only [sgPrepHbufSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, ↓reduceIte, E.eval]; exact hmsg.2.2.2
    · rw [SymState.toState_getMem]; dsimp only [sgPrepHbufSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, ↓reduceIte]; rfl

theorem sg_trial_next_spec {image : Image} (hc : CodeAt image 0x1000#64 CODE_sg_start)
    (trial : Nat) (ht : trial < M_FTS) (s : MachineState) (hpc : s.pc = 0x12b4#64)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 trial) (h19 : s.getReg .x19 = BitVec.ofNat 64 M_FTS) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = (if trial + 1 < M_FTS then 0x1134#64 else 0x12bc#64) ∧
      t.getReg .x18 = BitVec.ofNat 64 (trial + 1) ∧
      RegsPreserved [.x18] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hst := symRun_reloc sgNextSym sgIndepNext (CodeAt.sub hc 173 2 (by decide)) s (by rw [hpc]; decide) (by trivial)
  set t := sgNextSym.res.st.toState s (sgNextSym.res.pc.eval s + ((0x1000#64 + BitVec.ofNat 64 (4 * 173)) - 0x1000#64))
  have ht18 : t.getReg .x18 = BitVec.ofNat 64 (trial + 1) := by
    rw [SymState.toState_getReg]; dsimp only [sgNextSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [h18, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hult : (BitVec.ofNat 64 trial + 1#64).ult (BitVec.ofNat 64 M_FTS) = decide (trial + 1 < M_FTS) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, BitVec.ult,
      bv_ofNat_toNat_of_lt (by unfold M_FTS at *; omega), bv_ofNat_toNat_of_lt (by decide)]
  refine ⟨t, Steps.of_eq hst (by dsimp only [sgNextSym.res]) (by dsimp only [sgNextSym.res]), ?_, ht18,
    regsPreserved_of_sym sgPresNext s _, SymState.memEq_of_nil sgMemNext s _⟩
  rw [SymState.toState_pc]; dsimp only [sgNextSym.res]
  by_cases hlt : trial + 1 < M_FTS
  · rw [if_pos hlt, sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h18, h19, hult, decide_eq_true hlt])]
    dsimp only [E.eval]; decide
  · rw [if_neg hlt, sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h18, h19, hult, decide_eq_false hlt])]
    dsimp only [E.eval]; decide

/-! The HT machine theorem takes two equalities of oracle programs. Derive them
here from the scheme so callers of the signer need no additional hypotheses. -/
namespace LowerBridge

open OracleSpec SgHtSubtreeBase HtTreeSignProof SVLowerSearch SgHtSignBody SgHtSignLayer

private theorem lowerHeight {l : Nat} (hl : l < 2) : htHeight l = 10 := by
  rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;> rfl

private theorem lowerBase {l : Nat} (hl : l < 2) : padBase l = 5 :=
  if_neg (by omega)

private theorem lowerJoins {l : Nat} (hl : l < 2) : padJoins l = 4 := by
  rw [padJoins, lowerHeight hl, lowerBase hl]

private theorem lowerEnabled {l : Nat} (hl : l < 2) : padEnabled l = true := by
  rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;> rfl

attribute [local irreducible] hQuery wireH merkleNodeOf padPrefixM padNonzeroM searchPadM
  htSubtreeM htSubtreeCapM rightWalkM htLeafM htPadLeafM searchLoop htLeafSkipM
  rightHalfM selectM lowerBodyM SVLowerSearch.merge

private def extendPrefix {n : Nat} (p : Fin n → Node) (x : Node) (j : Fin (n+1)) : Node :=
  if hj : j.val < n then p ⟨j.val, hj⟩ else x

private theorem extendPrefix_last {n : Nat} (p : Fin n → Node) (x : Node) :
    extendPrefix p x (Fin.last n) = x :=
  dif_neg (Nat.lt_irrefl n)

private theorem lowerPrefixZero {ly tree : Nat} {l r : Node} {rs : RightRows} {t : Nat}
    (hl : ly < 2) :
    padPrefixM ly tree (inputs ly l r rs) t 0 (Nat.zero_le _) =
      pure (fun _ : Fin 1 => (rs 5).2 ^^^ BitVec.ofNat 129 t) := by
  have four := lowerJoins hl
  have nz : 0 ≠ padJoins ly := by omega
  have baseNode : (inputs ly l r rs).basePath ⟨0, Nat.zero_lt_succ _⟩ = (rs 5).2 := if_neg nz
  rw [padPrefixM, baseNode]

/-- One prefix successor consumes the previous endpoint and appends one merge.
The parent indices are the only arithmetic specific to the lower layers. -/
private theorem lowerPrefixStep {ly tree : Nat} {l r : Node} {rs : RightRows} {t : Nat}
    (hl : ly < 2) (n : Nat) (hn : n+1 ≤ padJoins ly) :
    padPrefixM ly tree (inputs ly l r rs) t n.succ hn = (do
      let p ← padPrefixM ly tree (inputs ly l r rs) t n ((Nat.le_succ n).trans hn)
      let x ← merge ly tree (5+n) (rs (5+n)).1 (p (Fin.last n))
      pure (extendPrefix p x)) := by
  have four := lowerJoins hl
  have small : n < 4 := by omega
  have parentIndex : padIndex ly (5+n) / 2 = 512 / 2^(5+n) - 1 := by
    rw [padIndex, lowerHeight hl]
    interval_cases n <;> decide
  conv_lhs => rw [padPrefixM]
  apply congrArg (Bind.bind _); funext p
  change (hQuery (wireH ly tree (padIndex ly (padBase ly + n) / 2) (padBase ly + n)
    (rs (5+n)).1 (p (Fin.last n))) >>= fun raw =>
      (pure (extendPrefix p (merkleNodeOf raw)) : OracleComp HashSpec (Fin (n+1+1) → Node))) = _
  rw [lowerBase hl, parentIndex, merge, bind_map_left] <;> rfl

private theorem lowerPrefix (ly tree : Nat) (l r : Node) (rs : RightRows) (t : Nat)
    (hl : ly < 2) :
    padPrefixM ly tree (inputs ly l r rs) t (padJoins ly) (Nat.le_refl _) =
      (fun v => (spine ly t v).path) <$> candidate ly tree rs t := by
  rcases (show ly = 0 ∨ ly = 1 by omega) with rfl | rfl
  all_goals
    change padPrefixM _ tree _ t 4 _ = _
    rw [lowerPrefixStep hl 3 (by decide), lowerPrefixStep hl 2 (by decide),
      lowerPrefixStep hl 1 (by decide), lowerPrefixStep hl 0 (by decide), lowerPrefixZero hl]
    simp only [candidate, map_bind, map_pure, bind_assoc, pure_bind, Function.comp_apply,
      extendPrefix_last]
    apply congrArg (Bind.bind _); funext a6
    apply congrArg (Bind.bind _); funext a7
    apply congrArg (Bind.bind _); funext a8
    apply congrArg (Bind.bind _); funext a9
    apply congrArg (fun p : Fin 5 → Node => (pure p : OracleComp HashSpec (Fin 5 → Node)))
    funext ⟨j,hj⟩
    change j < 5 at hj
    interval_cases j <;> rfl

private theorem agreesLower {ly : Nat} (hl : ly < 2) (l r : Node) (rs : RightRows)
    (path : Fin (padJoins ly + 1) → Node) :
    padAgrees ly (inputs ly l r rs) path = true ↔
      (path (Fin.last (padJoins ly))).toNat % 256 = l.toNat % 256 := by
  have hm : padMod ly = 256 := if_neg (by omega)
  simp only [padAgrees, hm, inputs, beq_iff_eq]

theorem padEquations : PadEquations := by
  constructor
  · intro ly tree l r rs fuel t hl _ _
    rw [padNonzeroM, lowerPrefix ly tree l r rs t hl, bind_map_left]
    apply congrArg (Bind.bind _)
    funext v
    have last : (spine ly t v).path (Fin.last (padJoins ly)) = v.2.2.2.2 := by
      calc
        pathNode v (padJoins ly) = pathNode v 4 := congrArg (pathNode v) (lowerJoins hl)
        _ = v.2.2.2.2 := rfl
    have cond := agreesLower hl l r rs (spine ly t v).path
    rw [last] at cond
    change (if padAgrees ly (inputs ly l r rs) (spine ly t v).path then
        pure (PadResult.found (spine ly t v)) else padNonzeroM ly tree (inputs ly l r rs) fuel (t+1)) = _
    by_cases hit : v.2.2.2.2.toNat % 256 = l.toNat % 256
    · rw [if_pos (cond.mpr hit), if_pos hit]
    · rw [if_neg (fun h => hit (cond.mp h)), if_neg hit]
  · intro ly tree l r rs hl
    have last : (inputs ly l r rs).basePath (Fin.last (padJoins ly)) = r :=
      if_pos rfl
    have cond := agreesLower hl l r rs (inputs ly l r rs).basePath
    rw [last] at cond
    unfold searchPadM
    by_cases hit : r.toNat % 256 = l.toNat % 256
    · rw [if_pos (cond.mpr hit), if_pos hit]
    · rw [if_neg (fun h => hit (cond.mp h)), if_neg hit]

/-! Only outputs reached by a computation matter when comparing its two continuations. -/
private theorem invQuery {α : Type} (P : α → Prop) (q : Query)
    (k : HashSpec.Range q → OracleComp HashSpec α) :
    IdealInv P ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k) ↔
      ∀ a, IdealInv P (k a) := by unfold IdealInv; rfl

private theorem invAny {α : Type} (p : OracleComp HashSpec α) : IdealInv (fun _ => True) p := by
  induction p using OracleComp.inductionOn with
  | pure x => exact (idealInv_pure _ _).mpr trivial
  | query_bind q k ih => exact (invQuery _ q k).mpr ih

private theorem bindOn {α β : Type} {p : OracleComp HashSpec α} {P : α → Prop}
    (hp : IdealInv P p) {k k' : α → OracleComp HashSpec β} (hk : ∀ v, P v → k v = k' v) :
    (p >>= k) = (p >>= k') := by
  induction p using OracleComp.inductionOn with
  | pure v => simpa only [pure_bind] using hk v ((idealInv_pure P v).mp hp)
  | query_bind q f ih =>
    simp only [bind_assoc]
    exact congrArg (Bind.bind _) (funext fun a => ih a ((invQuery P q f).mp hp a))

private theorem invMap {α β : Type} {p : OracleComp HashSpec α} {P : α → Prop}
    {Q : β → Prop} (f : α → β) (hp : IdealInv P p) (hf : ∀ v, P v → Q (f v)) :
    IdealInv Q (f <$> p) := by
  rw [map_eq_bind_pure_comp]
  exact idealInv_bind hp (fun v h => (idealInv_pure Q (f v)).mpr (hf v h))

private theorem ordinaryStep (s : BitVec 128) (ly u f : Nat) (ds : WotsDigits)
    (sib : Nat) (a : Node) (k b : Nat) :
    htSubtreeM s ly u f ds sib a (k+1) b = (do
      let l ← htSubtreeM s ly u f ds sib a k b
      let r ← htSubtreeM s ly u f ds sib a k (b+2^k)
      let raw ← hQuery (wireH ly u (b/2^(k+1)) k l.1 r.1)
      pure (joinOut f b k l r (merkleNodeOf raw))) := by
  conv_lhs => rw [htSubtreeM]
  apply congrArg (Bind.bind _); funext ⟨x, ax, sx⟩
  apply congrArg (Bind.bind _); funext ⟨y, ay, sy⟩
  apply congrArg (Bind.bind _); funext raw
  simp only [joinOut, Nat.pow_succ'] <;> split_ifs <;> rfl

private theorem capturedStep (s : BitVec 128) (ly u f : Nat) (ds : WotsDigits)
    (sib : Nat) (a : Node) (k b : Nat) :
    htSubtreeCapM s ly u f ds sib a (k+1) b = (do
      let l ← htSubtreeCapM s ly u f ds sib a k b
      let r ← htSubtreeCapM s ly u f ds sib a k (b+2^k)
      let raw ← hQuery (wireH ly u (b/2^(k+1)) k l.1.1 r.1.1)
      let nd := merkleNodeOf raw
      pure (joinOut f b k l.1 r.1 nd, l.2 ++ r.2 ++ capturePadNode ly (k+1) b nd)) := by
  conv_lhs => rw [htSubtreeCapM]
  apply congrArg (Bind.bind _); funext ⟨⟨x, ax, sx⟩, cx⟩
  apply congrArg (Bind.bind _); funext ⟨⟨y, ay, sy⟩, cy⟩
  apply congrArg (Bind.bind _); funext raw
  simp only [joinOut, Nat.pow_succ'] <;> split_ifs <;> rfl

private theorem rightStep (s : BitVec 128) (ly u f : Nat) (ds : WotsDigits)
    (sib : Nat) (a : Node) (k b : Nat) :
    rightWalkM s ly u f ds sib a (k+1) b = (do
      let l ← htSubtreeM s ly u f ds sib a k b
      let rr ← rightWalkM s ly u f ds sib a k (b+2^k)
      let raw ← hQuery (wireH ly u (b/2^(k+1)) k l.1 rr.1.1)
      pure (joinOut f b k l rr.1 (merkleNodeOf raw), extendRows rr.2 k l.1 rr.1.1)) := by
  conv_lhs => rw [rightWalkM]

private theorem noCapture {ly k b : Nat} (hl : ly < 2) (hk : k ≤ 8)
    (stop : k < 5 ∨ b + 3*2^k ≤ 1024) (v : Node) : capturePadNode ly k b v = [] := by
  unfold capturePadNode
  apply if_neg
  rintro ⟨_, low, _, key⟩
  rw [lowerBase hl] at low
  have bound := stop.resolve_left (by omega)
  simp only [padIndex, lowerHeight hl] at key
  interval_cases k <;> norm_num at key bound <;> omega

/-- Away from the right edge no descendant of this subtree is captured. Its
root can still be the left sibling of a node on the edge. -/
private theorem flatWalk (s : BitVec 128) (ly u f : Nat) (ds : WotsDigits)
    (sib : Nat) (a : Node) (hl : ly < 2) (h : Nat) : ∀ b, h ≤ 9 →
    (h ≤ 5 ∨ b + 2*2^h ≤ 1024) →
    htSubtreeCapM s ly u f ds sib a h b =
      (fun v => (v, capturePadNode ly h b v.1)) <$> htSubtreeM s ly u f ds sib a h b := by
  induction h with
  | zero =>
    intro b _ _
    have absent (x : Node) : capturePadNode ly 0 b x = [] :=
      noCapture hl (by decide) (Or.inl (by decide)) x
    rw [htSubtreeCapM, map_eq_bind_pure_comp]
    apply congrArg (Bind.bind _); funext v
    change (pure (v, []) : OracleComp HashSpec (HtSubOut × Captures)) =
      pure (v, capturePadNode ly 0 b v.1)
    rw [absent v.1]
  | succ k ih =>
    intro b hk stop
    rw [Nat.pow_succ'] at stop
    have left := ih b (by omega) (by omega)
    have right := ih (b+2^k) (by omega) (by omega)
    have lnil := noCapture (b := b) hl (show k ≤ 8 by omega) (by omega)
    have rnil := noCapture (b := b+2^k) hl (show k ≤ 8 by omega) (by omega)
    rw [capturedStep, ordinaryStep, left, right]
    simp only [map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind, lnil, rnil,
      List.nil_append, joinOut]

/-- Interior captures in postorder, excluding the root itself. The two children
at each height are exactly the operands already saved in the ordinary walk. -/
private def inside : Nat → RightRows → Captures
  | 0, _ => []
  | k+1, rows =>
    if k < 5 then [] else
      [((k,1024/2^k-2),(rows k).1)] ++ inside k rows ++ [((k,1024/2^k-1),(rows k).2)]

private def edgeCaps (k : Nat) (rows : RightRows) (v : Node) : Captures :=
  inside k rows ++ [((k,1024/2^k-1),v)]

private theorem edgeJoin {ly k : Nat} (hl : ly < 2) (lo : 5 ≤ k) (hi : k ≤ 8)
    (rows : RightRows) (x y z : Node) :
    capturePadNode ly k (1024-2^(k+1)) x ++ edgeCaps k rows y ++
      capturePadNode ly (k+1) (1024-2^(k+1)) z = edgeCaps (k+1) (extendRows rows k x y) z := by
  rcases (show ly = 0 ∨ ly = 1 by omega) with rfl | rfl <;> interval_cases k <;> rfl

private theorem edgeBase (k : Nat) (hk : k ≤ 8) :
    1024 - 2^(k+1) + 2^k = 1024 - 2^k ∧ 1024 - 2^(k+1) + 2*2^k ≤ 1024 := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  rw [Nat.pow_succ']; omega

private theorem edgeWalk (s : BitVec 128) (ly u f : Nat) (ds : WotsDigits)
    (sib : Nat) (a : Node) (hl : ly < 2) (h : Nat) (lo : 5 ≤ h) (hi : h ≤ 9) :
    htSubtreeCapM s ly u f ds sib a h (1024-2^h) =
      (fun v => (v.1, edgeCaps h v.2 v.1.1)) <$> rightWalkM s ly u f ds sib a h (1024-2^h) := by
  induction h with
  | zero => omega
  | succ k ih =>
    by_cases small : k < 5
    · have eq : k = 4 := by omega
      subst k
      rw [flatWalk s ly u f ds sib a hl _ _ (by decide) (Or.inl (by decide)),
        rightWalkM_below s ly u f ds sib a _ _ (by decide), Functor.map_map]
      rcases (show ly = 0 ∨ ly = 1 by omega) with rfl | rfl <;> rfl
    · have hk : k ≤ 8 := by omega
      obtain ⟨base, bound⟩ := edgeBase k hk
      rw [capturedStep, rightStep, base,
        flatWalk s ly u f ds sib a hl k _ (by omega) (Or.inr bound), ih (by omega) (by omega)]
      simp only [map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
      apply congrArg (Bind.bind _); funext l
      apply congrArg (Bind.bind _); funext ⟨r, rows⟩
      apply congrArg (Bind.bind _); funext raw
      let nd := merkleNodeOf raw
      let out := joinOut f (1024-2^(k+1)) k l r nd
      have root : out.1 = nd := rfl
      have caps := edgeJoin hl (show 5 ≤ k by omega) hk rows l.1 r.1 nd
      have atRoot := caps.trans (congrArg (edgeCaps (k+1) (extendRows rows k l.1 r.1)) root.symm)
      exact congrArg (fun cs : Captures => (pure (out, cs) : OracleComp HashSpec (HtSubOut × Captures))) atRoot

private def PathLen (f h b : Nat) (v : HtSubOut) : Prop :=
  b ≤ f → f < b+2^h → v.2.1.length = h

private theorem joinLen {f k b : Nat} {l r : HtSubOut} (nd : Node)
    (ll : PathLen f k b l) (rl : PathLen f k (b+2^k) r) :
    PathLen f (k+1) b (joinOut f b k l r nd) := by
  intro lo hi
  simp only [joinOut, if_pos (And.intro lo hi)]
  by_cases left : f < b+2^k
  · rw [if_pos left, List.length_append, ll lo left, List.length_singleton]
  · have inR : f < b+2^k+2^k := by rw [Nat.pow_succ'] at hi; omega
    rw [if_neg left, List.length_append, rl (by omega) inR, List.length_singleton]

private theorem ordinaryLen (s : BitVec 128) (ly u f : Nat) (ds : WotsDigits)
    (sib : Nat) (a : Node) (h b : Nat) :
    IdealInv (PathLen f h b) (htSubtreeM s ly u f ds sib a h b) := by
  induction h generalizing b with
  | zero =>
    rw [htSubtreeM]
    split
    · exact (idealInv_pure _ _).mpr (fun _ _ => rfl)
    · split
      · split
        · exact idealInv_bind (invAny _) (fun ⟨_,_⟩ _ =>
            (idealInv_pure _ _).mpr (fun _ _ => rfl))
        · exact idealInv_bind (invAny _) (fun ⟨_,_⟩ _ =>
            (idealInv_pure _ _).mpr (fun _ _ => rfl))
      · exact idealInv_bind (invAny _) (fun _ _ => (idealInv_pure _ _).mpr (fun _ _ => rfl))
  | succ k ih =>
    rw [ordinaryStep]
    exact idealInv_bind (ih b) (fun l ll =>
      idealInv_bind (ih (b+2^k)) (fun r rl =>
        idealInv_bind (invAny _) (fun raw _ => (idealInv_pure _ _).mpr (joinLen _ ll rl))))

private def RowFacts (f h b : Nat) (v : HtSubOut × RightRows) : Prop :=
  PathLen f h b v.1 ∧
  (∀ j, j < 5 ∨ h ≤ j → v.2 j = (0,0)) ∧
  (512 ≤ f → f < 992 → b ≤ f → v.1.2.1.getD (patchHeight f) 0 = (v.2 (patchHeight f)).2)

private theorem edgeEnd (h : Nat) (hh : h ≤ 9) : 1024-2^h + 2^h = 1024 := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  omega

private theorem patchBounds (f : Nat) : 5 ≤ patchHeight f ∧ patchHeight f ≤ 8 := by
  unfold patchHeight; split_ifs <;> omega

private theorem patchChild {k f : Nat} (lo : 5 ≤ k) (hi : k ≤ 8)
    (start : 1024-2^(k+1) ≤ f) (live : f < 992) :
    (f < 1024-2^k → patchHeight f = k) ∧ (1024-2^k ≤ f → patchHeight f < k) := by
  constructor <;> intro side <;> interval_cases k <;> unfold patchHeight <;> split_ifs <;> omega

private theorem authLast (xs : List Node) (v : Node) :
    (xs ++ [v]).getD xs.length 0 = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]

private theorem authBefore (xs : List Node) (v : Node) (i : Nat) (hi : i < xs.length) :
    (xs ++ [v]).getD i 0 = xs.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem joinRows {f k : Nat} {l r : HtSubOut} {rows : RightRows} (nd : Node)
    (lo : 5 ≤ k) (hi : k ≤ 8) (ll : PathLen f k (1024-2^(k+1)) l)
    (hr : RowFacts f k (1024-2^k) (r,rows)) :
    RowFacts f (k+1) (1024-2^(k+1))
      (joinOut f (1024-2^(k+1)) k l r nd, extendRows rows k l.1 r.1) := by
  obtain ⟨rl, zeros, auth⟩ := hr
  have base := (edgeBase k hi).1
  refine ⟨joinLen nd ll (by rw [base]; exact rl), ?_, ?_⟩
  · intro j hj
    have ne : j ≠ k := by omega
    simpa only [extendRows, if_neg (show ¬ k < 5 by omega), if_neg ne]
      using zeros j (by omega)
  · intro right live start
    have stop : f < 1024-2^(k+1) + 2^(k+1) := by rw [edgeEnd _ (by omega)]; omega
    have part := patchChild lo hi start live
    simp only [joinOut, if_pos (And.intro start stop), base, extendRows, if_neg (show ¬ k < 5 by omega)]
    by_cases child : f < 1024-2^k
    · have len := ll start (by rw [base]; exact child)
      rw [if_pos child, part.1 child, if_pos rfl]
      exact len ▸ authLast l.2.1 r.1
    · have here : 1024-2^k ≤ f := by omega
      have len := rl here (by rw [edgeEnd k (by omega)]; omega)
      have before := part.2 here
      rw [if_neg child, if_neg (ne_of_lt before),
        authBefore _ _ _ (by rw [len]; exact before)]
      exact auth right live here

private theorem walkFacts (s : BitVec 128) (ly u f : Nat) (ds : WotsDigits)
    (sib : Nat) (a : Node) (h : Nat) (hi : h ≤ 9) :
    IdealInv (RowFacts f h (1024-2^h)) (rightWalkM s ly u f ds sib a h (1024-2^h)) := by
  have small (d : Nat) (hd : d ≤ 5) :
      IdealInv (RowFacts f d (1024-2^d)) (rightWalkM s ly u f ds sib a d (1024-2^d)) := by
    rw [rightWalkM_below s ly u f ds sib a d _ hd]
    apply invMap _ (ordinaryLen s ly u f ds sib a d _)
    intro v hv
    refine ⟨hv, fun _ _ => rfl, ?_⟩
    intro _ live start
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    omega
  induction h with
  | zero => exact small 0 (by decide)
  | succ k ih =>
    by_cases low : k < 5
    · exact small _ (by omega)
    · have hk : k ≤ 8 := by omega
      rw [rightStep, (edgeBase k hk).1]
      refine idealInv_bind (ordinaryLen s ly u f ds sib a k _) (fun l ll => ?_)
      refine idealInv_bind (ih (by omega)) (fun ⟨r, rows⟩ hr => ?_)
      exact idealInv_bind (invAny _) (fun raw _ => (idealInv_pure _ _).mpr
        (joinRows (merkleNodeOf raw) (by omega) hk ll hr))

private theorem readRows (rows : RightRows) (y : Node)
    (zeros : ∀ j, j < 5 ∨ 9 ≤ j → rows j = (0,0)) : captureRows (edgeCaps 9 rows y) = rows := by
  funext j
  by_cases inside : 5 ≤ j ∧ j ≤ 8
  · obtain ⟨lo, hi⟩ := inside
    interval_cases j <;> rfl
  · rw [captureRows, if_neg inside, zeros j (by omega)]

private theorem mapOn {α β : Type} {p : OracleComp HashSpec α} {P : α → Prop}
    (hp : IdealInv P p) {f g : α → β} (eq : ∀ v, P v → f v = g v) : f <$> p = g <$> p := by
  simp only [map_eq_bind_pure_comp]
  exact bindOn hp (fun v hv => congrArg (fun x : β => (pure x : OracleComp HashSpec β)) (eq v hv))

private theorem captureEquation : CaptureEquation := by
  intro s ly u f ds sib a hl
  have cut : htSubtreeCapM s ly u f ds sib a 9 512 =
      (fun v => (v.1,edgeCaps 9 v.2 v.1.1)) <$> rightWalkM s ly u f ds sib a 9 512 :=
    edgeWalk s ly u f ds sib a hl 9 (by decide) (by decide)
  rw [cut, Functor.map_map]
  refine Eq.trans (mapOn (g := id) (walkFacts s ly u f ds sib a 9 (by decide)) ?_) (id_map _)
  intro ⟨r,rows⟩ hr
  exact Prod.ext rfl (readRows rows r.1 hr.2.1)

private theorem inputsExt {ly : Nat} {i j : PadInputs ly} (hl : i.left = j.left)
    (hb : i.basePath = j.basePath) (hs : i.sibling = j.sibling) : i = j := by
  cases i; cases j
  dsimp only at hl hb hs
  cases hl; cases hb; cases hs; rfl

private theorem readInputs {ly : Nat} (hl : ly < 2) (x y : Node) (rows : RightRows) :
    PadInputs.ofNodes ly (fun k j =>
      ((capturePadNode ly 9 0 x ++ edgeCaps 9 rows y).lookup (k,j)).getD 0) =
      inputs ly x y rows := by
  rcases (show ly = 0 ∨ ly = 1 by omega) with rfl | rfl <;> apply inputsExt
  all_goals first
    | rfl
    | (funext ⟨j,hj⟩
       first | change j < 5 at hj | change j < 4 at hj
       interval_cases j <;> rfl)

private def Baseline {ly : Nat} (i : PadInputs ly) : PadResult (PadSpine ly) → Prop
  | .exhausted => True
  | .found w => w.tweak = 0 → w.path = i.basePath

private theorem paidBaseline (ly u : Nat) (i : PadInputs ly) (fuel : Nat) :
    ∀ t, 0 < t → IdealInv (Baseline i) (padNonzeroM ly u i fuel t) := by
  induction fuel with
  | zero => intro t _; rw [padNonzeroM]; exact (idealInv_pure _ _).mpr trivial
  | succ n ih =>
    intro t pos
    rw [padNonzeroM]
    apply idealInv_bind (invAny _)
    intro path _
    split
    · exact (idealInv_pure _ _).mpr (fun h => False.elim (ne_of_gt pos h))
    · exact ih (t+1) (Nat.succ_pos t)

private theorem searchBaseline (ly u : Nat) (i : PadInputs ly) :
    IdealInv (Baseline i) (searchPadM ly u i) := by
  unfold searchPadM
  split
  · exact (idealInv_pure _ _).mpr (fun _ => rfl)
  · exact paidBaseline ly u i (PAD_TRIALS-1) 1 (by decide)

private theorem xorOneEq (n j : Nat) : n ^^^ 1 = j ↔ n = j ^^^ 1 := by
  constructor
  · intro eq
    simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using congrArg (fun k : Nat => k ^^^ 1) eq
  · intro eq
    simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using congrArg (fun k : Nat => k ^^^ 1) eq

private def Hit (ly k j : Nat) : Prop :=
  padBase ly ≤ k ∧ k-padBase ly < padJoins ly+1 ∧ j = padIndex ly k

private theorem slot {ly f k : Nat} (hl : ly < 2) (live : f < 992) (hk : k ≤ 9) :
    Hit ly k ((f/2^k) ^^^ 1) ↔ (k = 9 ∧ f < 512) ∨ (512 ≤ f ∧ k = patchHeight f) := by
  unfold Hit
  rw [lowerBase hl, lowerJoins hl, xorOneEq]
  by_cases low : 5 ≤ k
  · have key : padIndex ly k ^^^ 1 = 1024/2^k - 2 := by
      rw [padIndex, lowerHeight hl]; interval_cases k <;> decide
    rw [key]
    interval_cases k <;> unfold patchHeight <;> split_ifs <;> omega
  · have := (patchBounds f).1
    omega

private theorem lookupHit {ly k j : Nat} (hl : ly < 2) (w : PadSpine ly) (nd : Node)
    (hit : Hit ly k j) : w.lookup k j nd = atHeight w k := by
  unfold Hit at hit
  rw [PadSpine.lookup, dif_pos hit, atHeight]
  apply congrArg w.path
  apply Fin.ext
  change k-padBase ly = min (k-5) (padJoins ly)
  have lim := hit.2.1
  rw [lowerBase hl] at lim ⊢
  exact (Nat.min_eq_left (by omega)).symm

private theorem lookupMiss {ly k j : Nat} (w : PadSpine ly) (nd : Node)
    (miss : ¬ Hit ly k j) : w.lookup k j nd = nd := dif_neg miss

private theorem lastSelected {ly : Nat} (hl : ly < 2) (x y : Node) (rows : RightRows)
    (w : PadSpine ly) (base : w.tweak = 0 → w.path = (inputs ly x y rows).basePath) :
    atHeight w 9 = selectedRight y w := by
  unfold selectedRight
  by_cases zero : w.tweak = 0
  · rw [if_pos zero, atHeight, base zero]
    apply if_pos
    change min (9-5) (padJoins ly) = padJoins ly
    exact Nat.min_eq_right (show padJoins ly ≤ 9-5 from (lowerJoins hl).le)
  · rw [if_neg zero]

private theorem rootSelected {ly : Nat} (hl : ly < 2) (x y : Node) (rows : RightRows)
    (w : PadSpine ly) (base : w.tweak = 0 → w.path = (inputs ly x y rows).basePath) :
    w.lookup 9 1 y = selectedRight y w := by
  have hit : Hit ly 9 1 := by
    unfold Hit padIndex; rw [lowerBase hl, lowerJoins hl, lowerHeight hl]; decide
  exact (lookupHit hl w y hit).trans (lastSelected hl x y rows w base)

private theorem baselineSibling {ly k : Nat} (hl : ly < 2) (lo : 5 ≤ k) (hi : k ≤ 8)
    (x y : Node) (rows : RightRows) (w : PadSpine ly) (base : w.path = (inputs ly x y rows).basePath) :
    atHeight w k = (rows k).2 := by
  rw [atHeight, base]
  change (if min (k-5) (padJoins ly) = padJoins ly then y else
      (rows (5 + min (k-5) (padJoins ly))).2) = _
  have index : k-5 ≤ 4 := by omega
  have interior : k-5 ≠ 4 := by omega
  rw [lowerJoins hl, Nat.min_eq_left index, if_neg interior,
    show 5+(k-5)=k by omega]

private theorem getDIn (xs : List Node) (i : Nat) (hi : i < xs.length) :
    xs.getD i 0 = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem readSet (xs : List Node) (x : Node) (i j : Nat) (hi : i < xs.length) :
    (xs.set i x).getD j 0 = if j = i then x else xs.getD j 0 := by
  induction xs generalizing i j with
  | nil => cases hi
  | cons a xs ih =>
    cases i with
    | zero => cases j <;> rfl
    | succ i =>
      cases j with
      | zero => rfl
      | succ j =>
        change (xs.set i x).getD j 0 = if j.succ = i.succ then x else xs.getD j 0
        simpa only [Nat.succ.injEq] using ih i j (by simpa using hi)

private theorem mapWithLast (F : Nat → Node → Node) (xs ys : List Node) (x y : Node)
    (len : ys.length = xs.length)
    (before : ∀ j, j < xs.length → F j (xs.getD j 0) = ys.getD j 0)
    (last : F xs.length x = y) : (xs ++ [x]).mapIdx F = ys ++ [y] := by
  apply List.ext_getElem (by simp only [List.length_mapIdx, List.length_append, len, List.length_singleton])
  intro j h₁ h₂
  rw [List.getElem_mapIdx]
  have hjx : j < (xs ++ [x]).length := by simpa only [List.length_mapIdx] using h₁
  rw [← getDIn (xs ++ [x]) j hjx, ← getDIn (ys ++ [y]) j h₂]
  by_cases hj : j < xs.length
  · have hj' : j < ys.length := by rw [len]; exact hj
    rw [authBefore xs x j hj, authBefore ys y j hj']
    exact before j hj
  · simp only [List.length_append, List.length_singleton] at hjx
    obtain rfl : j = xs.length := by omega
    have tail : (ys ++ [y]).getD xs.length 0 = y := len ▸ authLast ys y
    rw [authLast xs x, tail]
    exact last

/-- On the left, only the appended right half-root can change. On the right,
the one affected sibling is already the captured label when the tweak is zero. -/
private theorem patchedAuth {ly f : Nat} (hl : ly < 2) (live : f < 992)
    (l r : HtSubOut) (rows : RightRows) (w : PadSpine ly) (ll : PathLen f 9 0 l)
    (hr : RowFacts f 9 512 (r,rows)) (base : w.tweak = 0 → w.path = (inputs ly l.1 r.1 rows).basePath) :
    let xs := if f < 512 then l.2.1 else r.2.1
    (xs ++ [if f < 512 then r.1 else l.1]).mapIdx (fun j n => w.lookup j ((f/2^j) ^^^ 1) n) =
      SVLowerSearch.selectedAuth f xs w ++ [if f < 512 then selectedRight r.1 w else l.1] := by
  intro xs
  have len : xs.length = 9 := by
    by_cases left : f < 512
    · rw [show xs = l.2.1 from if_pos left]
      exact ll (Nat.zero_le _) left
    · rw [show xs = r.2.1 from if_neg left]
      exact hr.1 (by omega) (by omega)
  have bounds := patchBounds f
  have index : patchHeight f < xs.length := by rw [len]; omega
  have selLen : (SVLowerSearch.selectedAuth f xs w).length = xs.length := by
    unfold SVLowerSearch.selectedAuth
    split <;> simp only [List.length_set]
  apply mapWithLast _ xs _ _ _ selLen
  · intro j hj
    have h9 : j < 9 := by omega
    have which := slot (ly := ly) (k := j) hl live (by omega)
    by_cases same : 512 ≤ f ∧ j = patchHeight f
    · obtain ⟨right, rfl⟩ := same
      rw [lookupHit hl w _ (which.mpr (Or.inr ⟨right,rfl⟩))]
      by_cases zero : w.tweak = 0
      · rw [SVLowerSearch.selectedAuth, if_pos (Or.inl zero),
          baselineSibling hl bounds.1 bounds.2 l.1 r.1 rows w (base zero)]
        have ex : xs = r.2.1 := if_neg (by omega)
        rw [ex]
        exact (hr.2.2 right live right).symm
      · have replace : ¬ (w.tweak = 0 ∨ f < 512) := by omega
        rw [SVLowerSearch.selectedAuth, if_neg replace, readSet _ _ _ _ hj, if_pos rfl]
    · have miss : ¬ Hit ly j ((f/2^j) ^^^ 1) :=
        fun hit => (which.mp hit).elim (fun top => by omega) same
      rw [lookupMiss w _ miss]
      by_cases stay : w.tweak = 0 ∨ f < 512
      · rw [SVLowerSearch.selectedAuth, if_pos stay]
      · have ne : j ≠ patchHeight f := by omega
        rw [SVLowerSearch.selectedAuth, if_neg stay, readSet _ _ _ _ index, if_neg ne]
  · rw [len]
    have which := slot (ly := ly) (k := 9) hl live (by decide)
    by_cases left : f < 512
    · simp only [if_pos left]
      rw [lookupHit hl w _ (which.mpr (Or.inl ⟨rfl,left⟩))]
      exact lastSelected hl l.1 r.1 rows w base
    · simp only [if_neg left]
      exact lookupMiss w _ (fun hit => by rcases which.mp hit with h | h <;> omega)

/-- The continuation of the scheme's counter hit, with the counter and the
authentication residue kept as variables. -/
private def schemeBody (s : BitVec 128) (ly u f : Nat) (ds : WotsDigits) (a : Node)
    (ctr rem : Nat) : OracleComp HashSpec (PadResult (Option HtOut)) := do
  let k := htHeight ly - 1
  let half := 2^k
  let walk (b : Nat) : OracleComp HashSpec (HtSubOut × Captures) :=
    if padEnabled ly then htSubtreeCapM s ly u f ds (f ^^^ 1) a k b
    else do
      let v ← htSubtreeM s ly u f ds (f ^^^ 1) a k b
      pure (v, [])
  let ((x, ax, sx), cx) ← walk 0
  let ((y, ay, sy), cy) ← walk half
  let (s1, chs) := splitStep1Chain ly ds ((if f < half then sx else sy).getD [])
  let auth := (if f < half then ax else ay) ++ [if f < half then y else x]
  if padEnabled ly then
    let i := PadInputs.ofNodes ly (fun k j => ((cx ++ cy).lookup (k,j)).getD 0)
    match ← searchPadM ly u i with
    | .exhausted => pure .exhausted
    | .found w =>
      let patched := auth.mapIdx fun j nd => w.lookup j ((f/2^j) ^^^ 1) nd
      pure (.found (some (ctr,rem,s1,chs,patched.drop 1,x,w.lookup k 1 y)))
  else pure (.found (some (ctr,rem,s1,chs,auth.drop 1,x,y)))

private theorem searchedBody (s : BitVec 128) (ly u f : Nat) (ds : WotsDigits) (a : Node)
    (ctr rem : Nat) (hl : ly < 2) (live : f < 992) :
    schemeBody s ly u f ds a ctr rem = finishCounter ctr rem <$> lowerBodyM s ly u f ds a := by
  have nine : htHeight ly - 1 = 9 := by rw [lowerHeight hl]
  have half : (2 : Nat)^9 = 512 := rfl
  have cl := flatWalk s ly u f ds (f ^^^ 1) a hl 9 0 (by decide) (Or.inr (by decide))
  have cr : htSubtreeCapM s ly u f ds (f ^^^ 1) a 9 512 =
      (fun v => (v.1,edgeCaps 9 v.2 v.1.1)) <$> rightWalkM s ly u f ds (f ^^^ 1) a 9 512 :=
    edgeWalk s ly u f ds (f ^^^ 1) a hl 9 (by decide) (by decide)
  have mr : rightHalfM s ly u f ds a = rightWalkM s ly u f ds (f ^^^ 1) a 9 512 := by
    rw [rightHalfM, if_pos hl, nine, half]
    exact captureEquation s ly u f ds (f ^^^ 1) a hl
  simp only [schemeBody, lowerBodyM, nine, half, lowerEnabled hl, ↓reduceIte, mr, cl, cr,
    selectM, map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
  apply bindOn (ordinaryLen s ly u f ds (f ^^^ 1) a 9 0)
  rintro ⟨x,ax,sx⟩ ll
  try simp only [nine, half, lowerEnabled hl, ↓reduceIte, cr, map_eq_bind_pure_comp,
    Function.comp, bind_assoc, pure_bind]
  apply bindOn (walkFacts s ly u f ds (f ^^^ 1) a 9 (by decide))
  rintro ⟨⟨y,ay,sy⟩,rows⟩ hr
  try simp only [nine, half, lowerEnabled hl, ↓reduceIte, selectM, Function.comp, pure_bind]
  rw [readInputs hl x y rows]
  apply bindOn (searchBaseline ly u (inputs ly x y rows))
  intro res base
  cases res with
  | exhausted => rfl
  | found w =>
    have auth := patchedAuth hl live (x,ax,sx) (y,ay,sy) rows w ll hr base
    have root := rootSelected hl x y rows w base
    dsimp only [freezeBody, finishCounter] at auth ⊢
    rw [auth, root]

private theorem ordinaryBody (s : BitVec 128) (u f : Nat) (ds : WotsDigits) (a : Node)
    (ctr rem : Nat) :
    schemeBody s 2 u f ds a ctr rem = finishCounter ctr rem <$> lowerBodyM s 2 u f ds a := by
  have off : padEnabled 2 = false := rfl
  simp only [schemeBody, lowerBodyM, rightHalfM, selectM, off, Bool.false_eq_true,
    if_false, if_neg (Nat.lt_irrefl 2), map_eq_bind_pure_comp, Function.comp,
    bind_assoc, pure_bind]
  all_goals
    apply congrArg (Bind.bind _); funext ⟨x, ax, sx⟩
    apply congrArg (Bind.bind _); funext ⟨y, ay, sy⟩
    have right0 (path : Fin (padJoins 2+1) → Node) :
        selectedRight y (⟨0,path⟩ : PadSpine 2) = y := if_pos rfl
    have auth0 (path : Fin (padJoins 2+1) → Node) (xs : List Node) :
        SVLowerSearch.selectedAuth f xs (⟨0,path⟩ : PadSpine 2) = xs := if_pos (Or.inl rfl)
    simp only [pure_bind, freezeBody, right0, auth0, finishCounter]

theorem layerEquation : LayerEquation := by
  refine ⟨captureEquation, ?_⟩
  intro s hp gd ly x y hl
  by_cases top : ly = 3
  · subst ly
    simp only [signHtLayerM, signHtLayerWith, rowLayerM, if_pos rfl,
      if_neg (Nat.lt_irrefl 3), pure_bind]
    all_goals
      apply congrArg (Bind.bind _); funext found
      rcases found with _ | ⟨ctr,ds⟩ <;> simp only [if_neg (Nat.lt_irrefl 3)] <;> rfl
  · have low : ly < 3 := by omega
    simp only [signHtLayerM, signHtLayerWith, rowLayerM, if_neg top, if_pos low,
      bind_assoc, pure_bind]
    apply congrArg (Bind.bind _); funext ⟨raw, mids⟩
    apply congrArg (Bind.bind _); funext found
    cases found with
    | none => rfl
    | some v =>
      obtain ⟨ctr, ds⟩ := v
      try simp only [if_pos low]
      let f := gd.htLeafAt ly
      let u := htTree ly gd.posNat
      let a := merkleNodeOf raw
      change schemeBody s ly u f ds a ctr (auth0Strip ly a).1 =
        finishCounter ctr (auth0Strip ly a).1 <$> lowerBodyM s ly u f ds a
      by_cases on : ly < 2
      · have live : f < 992 := by
          have hn : htN ly = 992 := by
            rcases (show ly=0 ∨ ly=1 by omega) with rfl | rfl <;> rfl
          have limit := SgHtSignAuth0.gd_htLeafAt_lt gd hl
          rw [hn] at limit
          exact limit
        exact searchedBody s ly u f ds a ctr _ on live
      · have two : ly = 2 := by omega
        subst ly
        exact ordinaryBody s u f ds a ctr _

end LowerBridge

end ShrincsGolfCandidate.M167_2832.Machine.SgTrialCommon
