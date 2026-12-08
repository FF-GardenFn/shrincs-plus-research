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
  ⟨SVSignCode.codeAt_startCode, htLeafCode_SG, codeAt_SG_divmod_128_64, codeAt_SG_check_hmsg,
   codeAt_SG_decode_hmsg_fields, codeAt_SG_build_dp0_only, SVSignCode.codeAt_cumCode,
   bgsSignCode_SG, htSignCode_SG, SVSignCode.codeAt_finishJump, SVSignCode.codeAt_dispatchCode, PackSigCode.signImage⟩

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

end ShrincsGolfCandidate.M167_2832.Machine.SgTrialCommon
