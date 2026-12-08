import ShrincsGolfCandidate.Bgs4.Machine.VerHtLoopPre
import ShrincsGolfCandidate.Tail7.SchemeLemmas

/-!
# Tail7 machine: `verify_tail` (`VW`, 50 words at `0x29f0`) against the ideal (package M-verify; ported to #403)

Verify word 352 (`0x1580`) is `jal ra, verify_tail`, so `verify_tail` is entered with `ra = 0x1584`
(`AutoLayout.VR_PC_post_tree`), the parent's continuation after its `jal ra, ht_ver_tree`.

* Layers `0..2` (`gp ≠ 3`, words `0..2`): `li t0, 3; beq gp, t0, vw_top; jal x0, ht_ver_tree`. The tail call
  returns to `ra = 0x1584`; the parent's `VerTree.htVerTree_spec` does the rest (`vwTail_spec`, 3 more
  steps and cycles than the parent's call).
* Layer `3` (words `3..49`): `s3 := 8`, `jal ra, ht_ver_tree` (the parent's routine on the first eight
  siblings: `HoutAt` the raw answer `cur` of the on-path root child), `hout_red` (`merkleNodeOf cur`),
  `read_sig_node` (`auth[8] = NARR[ab + 8]`), `copy7` on the `lo1` dwords, the ordering by bit `8` of the
  leaf, the root frame `wireH 3 tree 0 8 left right` in `HBUF`, `HASH` into `HOUT`, `jal x0, 0x1584`
  (`vwTop_spec`, against `verifyLeafM` followed by `Tail7.topClimb7`). The node index is hard-wired to `0`,
  which is `leaf / 2 ^ 9` because the leaf register holds `remPos % 2 ^ 9` (`VerHtLoopPre.htPre_spec`).

Exports: `codeAt_vw`, `vwLeft`, `vwRight`, `vwTop_ideal_eq`, `vwM`, `vwClob`, `vwMaxSteps`, `vwMaxCycles`,
`vwTail_spec`, `vwTop_spec`, `vw_spec` (both cases, the form `VerHtLoop.verHtLoop_spec` uses).
-/

namespace ShrincsGolfCandidate.Tail7.Machine.VerifyTail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Bgs4.Machine.VerTree
open ShrincsGolfCandidate.Bgs4.Machine.VerHtLoopPre
open ShrincsGolfCandidate.Tail7

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Code, blocks, calls -/

theorem codeAt_vw :
    CodeAt verifyImage ShrincsGolfCandidate.Bgs4.Machine.AutoLayout.VR_PC_verify_tail verifyTailCode :=
  ShrincsGolfCandidate.Bgs4.Machine.AutoLayout.VR_CODE_verify_tail_eq ▸
    ShrincsGolfCandidate.Bgs4.Machine.AutoLayout.codeAt_VR_verify_tail

private abbrev VW : Word := ShrincsGolfCandidate.Bgs4.Machine.AutoLayout.VR_PC_verify_tail
private abbrev POST : Word := ShrincsGolfCandidate.Bgs4.Machine.AutoLayout.VR_PC_post_tree

def vwBlkTest  : List (BitVec 32) := (verifyTailCode.drop 0).take 2
def vwBlkDec   : List (BitVec 32) := (verifyTailCode.drop 3).take 1
def vwBlkLi56  : List (BitVec 32) := (verifyTailCode.drop 5).take 1
def vwBlkSave  : List (BitVec 32) := (verifyTailCode.drop 7).take 4
def vwBlkCopy  : List (BitVec 32) := (verifyTailCode.drop 12).take 10
def vwBlkLeft  : List (BitVec 32) := (verifyTailCode.drop 22).take 7
def vwBlkRight : List (BitVec 32) := (verifyTailCode.drop 29).take 6
def vwBlkHdr   : List (BitVec 32) := (verifyTailCode.drop 35).take 13

shrincs_block vwSymTest  := symRun {} vwBlkTest  0x1000#64 4
shrincs_block vwSymDec   := symRun {} vwBlkDec   0x1000#64 4
shrincs_block vwSymLi56  := symRun {} vwBlkLi56  0x1000#64 4
shrincs_block vwSymSave  := symRun {} vwBlkSave  0x1000#64 8
shrincs_block vwSymCopy  := symRun {} vwBlkCopy  0x1000#64 16
shrincs_block vwSymLeft  := symRun {} vwBlkLeft  0x1000#64 16
shrincs_block vwSymRight := symRun {} vwBlkRight 0x1000#64 16
shrincs_block vwSymHdr   := symRun {} vwBlkHdr   0x1000#64 20

private theorem vwIndepTest  : allPcIndep vwBlkTest  = true := rfl
private theorem vwIndepDec   : allPcIndep vwBlkDec   = true := rfl
private theorem vwIndepLi56  : allPcIndep vwBlkLi56  = true := rfl
private theorem vwIndepSave  : allPcIndep vwBlkSave  = true := rfl
private theorem vwIndepCopy  : allPcIndep vwBlkCopy  = true := rfl
private theorem vwIndepLeft  : allPcIndep vwBlkLeft  = true := rfl
private theorem vwIndepRight : allPcIndep vwBlkRight = true := rfl
private theorem vwIndepHdr   : allPcIndep vwBlkHdr   = true := rfl

private theorem vwPresTest  : regFilePreserved [.x5] vwSymTest.res.st.regs = true := rfl
private theorem vwPresDec   : regFilePreserved [.x19] vwSymDec.res.st.regs = true := rfl
private theorem vwPresLi56  : regFilePreserved [.x10] vwSymLi56.res.st.regs = true := rfl
private theorem vwPresSave  : regFilePreserved [.x10, .x28, .x29, .x30] vwSymSave.res.st.regs = true := rfl
private theorem vwPresCopy  : regFilePreserved [.x5, .x6, .x7, .x15] vwSymCopy.res.st.regs = true := rfl
private theorem vwPresLeft  : regFilePreserved [.x7, .x30] vwSymLeft.res.st.regs = true := rfl
private theorem vwPresRight : regFilePreserved [.x30] vwSymRight.res.st.regs = true := rfl
private theorem vwPresHdr   : regFilePreserved [.x5, .x10, .x11, .x12, .x30] vwSymHdr.res.st.regs = true := rfl

private theorem vwMemNilTest : vwSymTest.res.st.mem = [] := rfl
private theorem vwMemNilDec  : vwSymDec.res.st.mem  = [] := rfl
private theorem vwMemNilLi56 : vwSymLi56.res.st.mem = [] := rfl
private theorem vwMemNilSave : vwSymSave.res.st.mem = [] := rfl
private theorem vwMemNilCopy : vwSymCopy.res.st.mem = [] := rfl

private theorem vwCallVt : ∀ s : MachineState, s.pc = VW + BitVec.ofNat 64 (4 * 4) →
    Steps verifyImage s 1 1
      ((s.setReg .x1 (VW + BitVec.ofNat 64 (4 * 5))).setPC
        ShrincsGolfCandidate.Bgs4.Machine.AutoLayout.VR_PC_ht_ver_tree) :=
  Steps.of_jal_ra_code codeAt_vw 4 _ _ rfl rfl _ _ rfl (by decide)

private theorem vwCallHr : ∀ s : MachineState, s.pc = VW + BitVec.ofNat 64 (4 * 6) →
    Steps verifyImage s 1 1
      ((s.setReg .x1 (VW + BitVec.ofNat 64 (4 * 7))).setPC
        ShrincsGolfCandidate.Bgs4.Machine.AutoLayout.VR_PC_hout_red) :=
  Steps.of_jal_ra_code codeAt_vw 6 _ _ rfl rfl _ _ rfl (by decide)

private theorem vwCallRsn : ∀ s : MachineState, s.pc = VW + BitVec.ofNat 64 (4 * 11) →
    Steps verifyImage s 1 1
      ((s.setReg .x1 (VW + BitVec.ofNat 64 (4 * 12))).setPC
        ShrincsGolfCandidate.Bgs4.Machine.AutoLayout.VR_PC_read_sig_node) :=
  Steps.of_jal_ra_code codeAt_vw 11 _ _ rfl rfl _ _ rfl (by decide)

/-- One step of `jal x0, off` (a jump; no register written). -/
private theorem steps_jal_x0 {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

/-- Word `2`: the tail call `jal x0, ht_ver_tree`. -/
private theorem vwJmpVt : ∀ s : MachineState, s.pc = VW + BitVec.ofNat 64 (4 * 2) →
    Steps verifyImage s 1 1 (s.setPC ShrincsGolfCandidate.Bgs4.Machine.AutoLayout.VR_PC_ht_ver_tree) := by
  intro s hpc
  have hf : fetch verifyImage s = some (.base (.JAL .x0 0x1ff904#21)) := by
    rw [CodeAt.fetch_at codeAt_vw 2 _ rfl s hpc]; rfl
  have h := steps_jal_x0 hf
  rwa [hpc, show VW + BitVec.ofNat 64 (4 * 2) + signExtend21 0x1ff904#21 =
    ShrincsGolfCandidate.Bgs4.Machine.AutoLayout.VR_PC_ht_ver_tree by decide] at h

/-- Word `49`: `jal x0, 0x1584`. -/
private theorem vwJmpPost : ∀ s : MachineState, s.pc = VW + BitVec.ofNat 64 (4 * 49) →
    Steps verifyImage s 1 1 (s.setPC POST) := by
  intro s hpc
  have hf : fetch verifyImage s = some (.base (.JAL .x0 0x1fead0#21)) := by
    rw [CodeAt.fetch_at codeAt_vw 49 _ rfl s hpc]; rfl
  have h := steps_jal_x0 hf
  rwa [hpc, show VW + BitVec.ofNat 64 (4 * 49) + signExtend21 0x1fead0#21 = POST by decide] at h

/-! ### Bit helpers -/

private theorem narrAt_of_memEq {s t : MachineState} {j : Nat} {nd : Node}
    (hm : ∀ a, t.getMem a = s.getMem a) (h : NarrAt s j nd) : NarrAt t j nd :=
  ⟨by rw [hm]; exact h.1, by rw [hm]; exact h.2.1, by rw [hm]; exact h.2.2⟩

private theorem hiMaskOf_pair' (l r : Node) :
    hiMaskOf [l, r] = nodeHiBit l + nodeHiBit r * 2 := by
  simp [hiMaskOf]

private theorem nodeHiBit_lt2 (a : Node) : nodeHiBit a < 2 := by
  unfold nodeHiBit; split <;> decide

private theorem hiMask_or_shl1' (a b : Node) :
    (BitVec.ofNat 64 (nodeHiBit a) ||| (BitVec.ofNat 64 (nodeHiBit b) <<< 1)) =
    BitVec.ofNat 64 (hiMaskOf [a, b]) := by
  have ha := nodeHiBit_lt2 a
  have hb := nodeHiBit_lt2 b
  rw [hiMaskOf_pair']
  exact bv_or_shift_eq_add ha (by decide) (by omega)

private theorem hiMaskOf_pair_lt (a b : Node) : hiMaskOf [a, b] < 4 := by
  have ha := nodeHiBit_lt2 a
  have hb := nodeHiBit_lt2 b
  rw [hiMaskOf_pair']; omega

theorem nodeLo0_copy7 (src dst : Node) : nodeLo0 (copy7 src dst) = nodeLo0 dst := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [nodeLo0, BitVec.getLsbD_extractLsb', Nat.zero_add]
  rw [getLsbD_copy7, if_neg (show ¬(88 ≤ i ∧ i < 96) by omega)]

theorem nodeHiBit_copy7 (src dst : Node) : nodeHiBit (copy7 src dst) = nodeHiBit dst := by
  unfold nodeHiBit nodeHi
  rw [getLsbD_copy7, if_neg (show ¬(88 ≤ 128 ∧ 128 < 96) by omega)]

/-- The `copy7` of `verify_tail`'s words `12..17` on the `lo1` dwords: node bits `88..95` are `lo1` bits
    `24..31` (`0xff000000 = 255 <<< 24`). -/
theorem nodeLo1_copy7_regs (src dst : Node) (c0 c1 : Word) (h0 : c0 = 0xff000000#64)
    (h1 : c1 = 0xffffffff00ffffff#64) :
    ((nodeLo1 dst &&& c1) ||| (nodeLo1 src &&& c0)) = nodeLo1 (copy7 src dst) := by
  subst h0 h1
  have hm0 : ∀ j < 64, (0xff000000#64 : Word).getLsbD j = decide (24 ≤ j ∧ j < 32) := by
    decide +kernel
  have hm1 : ∀ j < 64, (0xffffffff00ffffff#64 : Word).getLsbD j = !decide (24 ≤ j ∧ j < 32) := by
    decide +kernel
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, hm0 i hi, hm1 i hi]
  simp only [nodeLo1, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [getLsbD_copy7]
  by_cases h : 24 ≤ i ∧ i < 32
  · rw [if_pos (show 88 ≤ 64 + i ∧ 64 + i < 96 by omega)]
    simp only [h, and_self, decide_true, Bool.not_true, Bool.and_false, Bool.false_or, Bool.and_true]
  · rw [if_neg (show ¬(88 ≤ 64 + i ∧ 64 + i < 96) by omega)]
    simp only [h, decide_false, Bool.not_false, Bool.and_true, Bool.and_false, Bool.or_false]

/-- Bit `8` of the leaf, as `srli t0, s4, 8; andi t0, t0, 1` computes it. -/
private theorem idx_bit (leaf : Nat) (hleaf : leaf < 512) :
    ((BitVec.ofNat 64 leaf >>> 8) &&& 1#64) = BitVec.ofNat 64 (leaf / 256 % 2) := by
  rw [bv_ofNat_shr (lt_trans hleaf (by decide)), show leaf / 2 ^ 8 = leaf / 256 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega), show (1#64 : Word).toNat = 2 ^ 1 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_small (by omega)]

/-- The root header: `0x80003200 ||| hiMask <<< 40 = packHdr0 0 2 3 0 8 0 hiMask`. -/
private theorem hdr_root_or (c : Word) (hc : c = 0x80003200#64) (hm : Nat) (hhm : hm < 4) :
    (c ||| (BitVec.ofNat 64 hm <<< 40)) = packHdr0 TAG_CIRCUIT KIND_H_HT 3 0 8 0 hm := by
  subst hc
  interval_cases hm <;> decide

/-! ### The ideal of the top layer -/

/-- Left child of the root frame: the computed child `merkleNodeOf cur` when bit `8` of the leaf is `0`,
    else the last sibling completed by `copy7`. -/
def vwLeft (leaf : Nat) (cur : BitVec 256) (sib : Node) : Node :=
  if leaf / 256 % 2 = 0 then merkleNodeOf cur else copy7 (merkleNodeOf cur) sib

def vwRight (leaf : Nat) (cur : BitVec 256) (sib : Node) : Node :=
  if leaf / 256 % 2 = 0 then copy7 (merkleNodeOf cur) sib else merkleNodeOf cur

/-- Layer `3` of `verifyHtLoop7`: the WOTS leaf, the parent's `ht_ver_tree` ideal at height `8` on the first
    eight siblings, then the root frame with node index `0` (`leaf < 512`). -/
theorem vwTop_ideal_eq (tree leaf : Nat) (vf : Nat → Nat) (chains auth : List Node) (hlf : leaf < 512) :
    (verifyLeafM 3 tree leaf vf chains >>= fun la => topClimb7 3 tree leaf auth la) =
      (verTreeM 3 tree leaf 8 vf chains (auth.take 8) >>= fun cur =>
        hQuery (wireH 3 tree 0 8 (vwLeft leaf cur (auth.getD 8 0)) (vwRight leaf cur (auth.getD 8 0)))) := by
  have htk : (auth.take 8).take (vtHashed 3 8) = auth.take 8 := by
    rw [show vtHashed 3 8 = 8 from rfl, List.take_take, Nat.min_self]
  have hidx1 : leaf / 2 ^ 8 / 2 = 0 := by
    rw [show (2 : Nat) ^ 8 = 256 from rfl]; omega
  have hidx2 : leaf / 256 / 2 = 0 := by omega
  unfold verTreeM
  rw [htk, bind_assoc]
  refine congrArg (verifyLeafM 3 tree leaf vf chains >>= ·) (funext fun la => ?_)
  rw [topClimb7_eq]
  simp only [authClimbM_singleton, show htHeight 3 - 1 = 8 from rfl, hidx1, hidx2, vwLeft, vwRight,
    show (2 : Nat) ^ 8 = 256 from rfl]

/-! ### Layer 3, after `ht_ver_tree` returns (words `5..49`) -/

/-- Registers the root part of `verify_tail` may change. -/
def vwRootClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x28, .x29, .x30]

set_option maxHeartbeats 1600000 in
/-- Words `5..49` of `verify_tail`: `hout_red` on `HOUT` (the on-path root child `cur`), `read_sig_node` on
    `NARR[ab + 8]`, `copy7`, the ordering, the root frame, `HASH`, `jal x0, 0x1584`. `61` steps, `193`
    cycles. -/
theorem vwRoot_spec (tree leaf ab : Nat) (sib : Node) (cur : BitVec 256)
    (hleaf : leaf < 512) (hsig : ab + 8 < N_NARR)
    (s : MachineState)
    (hpc : s.pc = VW + BitVec.ofNat 64 (4 * 5))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 ab)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hH : HoutAt s cur)
    (hsib : NarrAt s (ab + 8) sib) :
    SimRun verifyImage s (hQuery (wireH 3 tree 0 8 (vwLeft leaf cur sib) (vwRight leaf cur sib))) 61
      (fun t ans cost =>
        t.pc = POST ∧
        HoutAt t ans ∧
        RegsPreserved vwRootClob s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
        cost.steps ≤ 61 ∧
        cost.cycles ≤ 193) := by
  set M := merkleNodeOf cur with hMdef
  set sib' := copy7 M sib with hsib'def
  have hsubLi : CodeAt verifyImage (VW + BitVec.ofNat 64 (4 * 5)) vwBlkLi56 :=
    CodeAt.sub codeAt_vw 5 1 (by rw [verifyTailCode_length]; decide)
  have hsubSave : CodeAt verifyImage (VW + BitVec.ofNat 64 (4 * 7)) vwBlkSave :=
    CodeAt.sub codeAt_vw 7 4 (by rw [verifyTailCode_length]; decide)
  have hsubCopy : CodeAt verifyImage (VW + BitVec.ofNat 64 (4 * 12)) vwBlkCopy :=
    CodeAt.sub codeAt_vw 12 10 (by rw [verifyTailCode_length]; decide)
  have hsubL : CodeAt verifyImage (VW + BitVec.ofNat 64 (4 * 22)) vwBlkLeft :=
    CodeAt.sub codeAt_vw 22 7 (by rw [verifyTailCode_length]; decide)
  have hsubR : CodeAt verifyImage (VW + BitVec.ofNat 64 (4 * 29)) vwBlkRight :=
    CodeAt.sub codeAt_vw 29 6 (by rw [verifyTailCode_length]; decide)
  have hsubHdr : CodeAt verifyImage (VW + BitVec.ofNat 64 (4 * 35)) vwBlkHdr :=
    CodeAt.sub codeAt_vw 35 13 (by rw [verifyTailCode_length]; decide)
  have hecall_code : verifyTailCode[48]? = some 0x00000073#32 := rfl
  -- 1. [5] li a0, 56
  have hst1 : Steps verifyImage s 1 1 _ := symRun_reloc vwSymLi56 vwIndepLi56 hsubLi s hpc trivial
  set s1 := vwSymLi56.res.st.toState s
    (vwSymLi56.res.pc.eval s + (VW + BitVec.ofNat 64 (4 * 5) - 0x1000#64)) with hs1d
  have hpc1 : s1.pc = VW + BitVec.ofNat 64 (4 * 6) := by
    simp only [hs1d, SymState.toState_pc, vwSymLi56.res, E.eval] <;> decide
  have hregs1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved vwPresLi56 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vwMemNilLi56 s _
  have hs1_10 : s1.getReg .x10 = 56#64 := by simp [hs1d, vwSymLi56.res, RegFile.get, E.eval]
  -- 2. [6] call hout_red; hout_red
  have hst2 := vwCallHr s1 hpc1
  set s2 := (s1.setReg .x1 (VW + BitVec.ofNat 64 (4 * 7))).setPC
    ShrincsGolfCandidate.Bgs4.Machine.AutoLayout.VR_PC_hout_red with hs2d
  have hm2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
    rw [hs2d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  obtain ⟨s3, hst3, hpc3', hs3_14, hs3_15, hs3_16, hregs3, hmem3⟩ :=
    houtRed_merkle_spec codeAt_houtRed_verify s2 rfl cur
      (by rw [hm2]; exact hH.1) (by rw [hm2]; exact hH.2.1) (by rw [hm2]; exact hH.2.2.1)
      (by rw [hs2d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x10 _ (by decide), hs1_10])
  have hpc3 : s3.pc = VW + BitVec.ofNat 64 (4 * 7) := by
    rw [hpc3', hs2d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
  have hregs_s3 : RegsPreserved [.x1, .x6, .x7, .x10, .x14, .x15, .x16, .x28, .x29] s s3 := by
    refine RegsPreserved.trans_same ?_ (hregs3.mono (by decide))
    refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
    refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) s1 _)
    exact hregs1.mono (by decide)
  have hmem_s3 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hmem3 a, hm2]
  -- 3. [7..10] t3, t4, t5 := a4, a5, a6; a0 := s0 + 8
  have hst4 : Steps verifyImage s3 4 4 _ := symRun_reloc vwSymSave vwIndepSave hsubSave s3 hpc3 trivial
  set s4 := vwSymSave.res.st.toState s3
    (vwSymSave.res.pc.eval s3 + (VW + BitVec.ofNat 64 (4 * 7) - 0x1000#64)) with hs4d
  have hpc4 : s4.pc = VW + BitVec.ofNat 64 (4 * 11) := by
    simp only [hs4d, SymState.toState_pc, vwSymSave.res, E.eval] <;> decide
  have hregs4 : RegsPreserved [.x10, .x28, .x29, .x30] s3 s4 := SymState.regsPreserved vwPresSave s3 _
  have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vwMemNilSave s3 _ a).trans (hmem_s3 a)
  have hs4_28 : s4.getReg .x28 = nodeLo0 M := by
    simp only [hs4d, SymState.toState_getReg, vwSymSave.res, RegFile.get, E.eval, hs3_14, hMdef]
  have hs4_29 : s4.getReg .x29 = nodeLo1 M := by
    simp only [hs4d, SymState.toState_getReg, vwSymSave.res, RegFile.get, E.eval, hs3_15, hMdef]
  have hs4_30 : s4.getReg .x30 = BitVec.ofNat 64 (nodeHiBit M) := by
    simp only [hs4d, SymState.toState_getReg, vwSymSave.res, RegFile.get, E.eval, hs3_16, hMdef]
  have hs4_10 : s4.getReg .x10 = BitVec.ofNat 64 (ab + 8) := by
    simp only [hs4d, SymState.toState_getReg, vwSymSave.res, RegFile.get, E.eval, BinOp.eval,
      hregs_s3 .x8 (by decide), hs0, bv_ofNat_add]
  -- 4. [11] call read_sig_node; read_sig_node (`NARR[ab + 8]`)
  have hst5 := vwCallRsn s4 hpc4
  set s5 := (s4.setReg .x1 (VW + BitVec.ofNat 64 (4 * 12))).setPC
    ShrincsGolfCandidate.Bgs4.Machine.AutoLayout.VR_PC_read_sig_node with hs5d
  have hm5 : ∀ a, s5.getMem a = s.getMem a := fun a => by
    rw [hs5d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem4]
  obtain ⟨s6, hst6, hpc6', hs6_14, hs6_15, hs6_16, hmem6, hregs6⟩ :=
    readSigNode_narr codeAt_readSigNode_verify s5 rfl (ab + 8) hsig
      (by rw [hs5d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s4 .x1 .x10 _ (by decide), hs4_10])
      sib (narrAt_of_memEq hm5 hsib)
  have hpc6 : s6.pc = VW + BitVec.ofNat 64 (4 * 12) := by
    rw [hpc6', hs5d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
  have hregs_s6 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x14, .x15, .x16, .x28, .x29, .x30] s s6 := by
    refine RegsPreserved.trans_same ?_ (hregs6.mono (by decide))
    refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
    refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) s4 _)
    refine RegsPreserved.trans_same ?_ (hregs4.mono (by decide))
    exact hregs_s3.mono (by decide)
  have hmem_s6 : ∀ a, s6.getMem a = s.getMem a := fun a => by rw [hmem6 a, hm5]
  have hr56 : ∀ r, r ∉ readSigNodeClob → r ≠ .x1 → s6.getReg r = s4.getReg r := fun r hr h1 => by
    rw [hregs6 r hr, hs5d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s4 .x1 r _ (Ne.symm h1)]
  have hs6_28 : s6.getReg .x28 = nodeLo0 M := by rw [hr56 .x28 (by decide) (by decide), hs4_28]
  have hs6_29 : s6.getReg .x29 = nodeLo1 M := by rw [hr56 .x29 (by decide) (by decide), hs4_29]
  have hs6_30 : s6.getReg .x30 = BitVec.ofNat 64 (nodeHiBit M) := by
    rw [hr56 .x30 (by decide) (by decide), hs4_30]
  -- 5. [12..21] copy7 on lo1; t1 = HBUF; t0 = bit 8 of the leaf; bnez t0, vw_cur_right
  have hst7 : Steps verifyImage s6 10 10 _ := symRun_reloc vwSymCopy vwIndepCopy hsubCopy s6 hpc6 trivial
  set s7 := vwSymCopy.res.st.toState s6
    (vwSymCopy.res.pc.eval s6 + (VW + BitVec.ofNat 64 (4 * 12) - 0x1000#64)) with hs7d
  have hregs7 : RegsPreserved [.x5, .x6, .x7, .x15] s6 s7 := SymState.regsPreserved vwPresCopy s6 _
  have hmem7 : ∀ a, s7.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vwMemNilCopy s6 _ a).trans (hmem_s6 a)
  have hs7_x6 : s7.getReg .x6 = ADDR_HBUF := by
    simp [hs7d, vwSymCopy.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs7_15 : s7.getReg .x15 = nodeLo1 sib' := by
    simp only [hs7d, SymState.toState_getReg, vwSymCopy.res, RegFile.get, E.eval, BinOp.eval, hs6_15, hs6_29]
    exact nodeLo1_copy7_regs M sib _ _ (by decide) (by decide)
  have hs7_14 : s7.getReg .x14 = nodeLo0 sib' := by
    rw [hregs7 .x14 (by decide), hs6_14, hsib'def, nodeLo0_copy7]
  have hs7_16 : s7.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib') := by
    rw [hregs7 .x16 (by decide), hs6_16, hsib'def, nodeHiBit_copy7]
  have hs7_28 : s7.getReg .x28 = nodeLo0 M := by rw [hregs7 .x28 (by decide), hs6_28]
  have hs7_29 : s7.getReg .x29 = nodeLo1 M := by rw [hregs7 .x29 (by decide), hs6_29]
  have hs7_30 : s7.getReg .x30 = BitVec.ofNat 64 (nodeHiBit M) := by rw [hregs7 .x30 (by decide), hs6_30]
  have hs6_20 : s6.getReg .x20 = BitVec.ofNat 64 leaf := by rw [hregs_s6 .x20 (by decide), hs4]
  have h8 : (8#64 : Word).toNat % 64 = 8 := rfl
  -- 6. [22..28] / [29..34] place (left, right) in HBUF[16..48) and hiMaskOf [left, right] in t5
  have hlr_step : ∃ (kLR : Nat) (s8 : MachineState),
      kLR ≤ 7 ∧ Steps verifyImage s7 kLR kLR s8 ∧
      s8.pc = VW + BitVec.ofNat 64 (4 * 35) ∧
      s8.getReg .x30 = BitVec.ofNat 64 (hiMaskOf [vwLeft leaf cur sib, vwRight leaf cur sib]) ∧
      s8.getMem (ADDR_HBUF + 16#64) = nodeLo0 (vwLeft leaf cur sib) ∧
      s8.getMem (ADDR_HBUF + 24#64) = nodeLo1 (vwLeft leaf cur sib) ∧
      s8.getMem (ADDR_HBUF + 32#64) = nodeLo0 (vwRight leaf cur sib) ∧
      s8.getMem (ADDR_HBUF + 40#64) = nodeLo1 (vwRight leaf cur sib) ∧
      RegsPreserved [.x7, .x30] s7 s8 ∧
      MemEqOutside [(0x1010, 0x1030)] s7 s8 := by
    have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
    by_cases heven : leaf / 256 % 2 = 0
    · have hleft : vwLeft leaf cur sib = M := by simp only [vwLeft, heven, ↓reduceIte, hMdef]
      have hright : vwRight leaf cur sib = sib' := by simp only [vwRight, heven, ↓reduceIte, hsib'def, hMdef]
      have hpc7 : s7.pc = VW + BitVec.ofNat 64 (4 * 22) := by
        simp only [hs7d, SymState.toState_pc, vwSymCopy.res, E.eval, CmpOp.eval, BinOp.eval, hs6_20, h8,
          idx_bit leaf hleaf, heven] <;> decide
      have hoblL : vwSymLeft.res.obligs s7 := by
        simp only [Result.obligs, vwSymLeft.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs7_x6, ADDR_HBUF]
        decide
      have hstL : Steps verifyImage s7 7 7 _ := symRun_reloc vwSymLeft vwIndepLeft hsubL s7 hpc7 hoblL
      set s8 := vwSymLeft.res.st.toState s7
        (vwSymLeft.res.pc.eval s7 + (VW + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
      refine ⟨7, s8, le_rfl, hstL, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved vwPresLeft s7 _, ?_⟩
      · simp only [s8, SymState.toState_pc, vwSymLeft.res, E.eval] <;> decide
      · simp only [s8, SymState.toState_getReg, vwSymLeft.res, RegFile.get, E.eval, BinOp.eval,
          hs7_30, hs7_16, hsh1, hleft, hright]
        exact hiMask_or_shl1' M sib'
      · simp [s8, vwSymLeft.res, memEval, Addr.eval, E.eval, hs7_x6, hs7_28, ADDR_HBUF, hleft]
      · simp [s8, vwSymLeft.res, memEval, Addr.eval, E.eval, hs7_x6, hs7_29, ADDR_HBUF, hleft]
      · simp [s8, vwSymLeft.res, memEval, Addr.eval, E.eval, hs7_x6, hs7_14, ADDR_HBUF, hright]
      · simp [s8, vwSymLeft.res, memEval, Addr.eval, E.eval, hs7_x6, hs7_15, ADDR_HBUF, hright]
      · intro a ha
        have hout := ha (0x1010, 0x1030) (by simp)
        simp only [s8, SymState.toState_getMem, vwSymLeft.res, memEval, Addr.eval, E.eval, hs7_x6, ADDR_HBUF]
        have h16 : a ≠ 0x1010#64 := by intro h; rw [h] at hout; simp at hout
        have h24 : a ≠ 0x1018#64 := by intro h; rw [h] at hout; simp at hout
        have h32 : a ≠ 0x1020#64 := by intro h; rw [h] at hout; simp at hout
        have h40 : a ≠ 0x1028#64 := by intro h; rw [h] at hout; simp at hout
        simp [h16, h24, h32, h40]
    · have hodd : leaf / 256 % 2 = 1 := by omega
      have hleft : vwLeft leaf cur sib = sib' := by simp only [vwLeft, heven, ↓reduceIte, hsib'def, hMdef]
      have hright : vwRight leaf cur sib = M := by simp only [vwRight, heven, ↓reduceIte, hMdef]
      have hpc7 : s7.pc = VW + BitVec.ofNat 64 (4 * 29) := by
        simp only [hs7d, SymState.toState_pc, vwSymCopy.res, E.eval, CmpOp.eval, BinOp.eval, hs6_20, h8,
          idx_bit leaf hleaf, hodd] <;> decide
      have hoblR : vwSymRight.res.obligs s7 := by
        simp only [Result.obligs, vwSymRight.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs7_x6, ADDR_HBUF]
        decide
      have hstR : Steps verifyImage s7 6 6 _ := symRun_reloc vwSymRight vwIndepRight hsubR s7 hpc7 hoblR
      set s8 := vwSymRight.res.st.toState s7
        (vwSymRight.res.pc.eval s7 + (VW + BitVec.ofNat 64 (4 * 29) - 0x1000#64))
      refine ⟨6, s8, by omega, hstR, ?_, ?_, ?_, ?_, ?_, ?_,
        (SymState.regsPreserved vwPresRight s7 _).mono (by decide), ?_⟩
      · simp only [s8, SymState.toState_pc, vwSymRight.res, E.eval] <;> decide
      · simp only [s8, SymState.toState_getReg, vwSymRight.res, RegFile.get, E.eval, BinOp.eval,
          hs7_30, hs7_16, hsh1, hleft, hright]
        exact hiMask_or_shl1' sib' M
      · simp [s8, vwSymRight.res, memEval, Addr.eval, E.eval, hs7_x6, hs7_14, ADDR_HBUF, hleft]
      · simp [s8, vwSymRight.res, memEval, Addr.eval, E.eval, hs7_x6, hs7_15, ADDR_HBUF, hleft]
      · simp [s8, vwSymRight.res, memEval, Addr.eval, E.eval, hs7_x6, hs7_28, ADDR_HBUF, hright]
      · simp [s8, vwSymRight.res, memEval, Addr.eval, E.eval, hs7_x6, hs7_29, ADDR_HBUF, hright]
      · intro a ha
        have hout := ha (0x1010, 0x1030) (by simp)
        simp only [s8, SymState.toState_getMem, vwSymRight.res, memEval, Addr.eval, E.eval, hs7_x6, ADDR_HBUF]
        have h16 : a ≠ 0x1010#64 := by intro h; rw [h] at hout; simp at hout
        have h24 : a ≠ 0x1018#64 := by intro h; rw [h] at hout; simp at hout
        have h32 : a ≠ 0x1020#64 := by intro h; rw [h] at hout; simp at hout
        have h40 : a ≠ 0x1028#64 := by intro h; rw [h] at hout; simp at hout
        simp [h16, h24, h32, h40]
  obtain ⟨kLR, s8, hkLR, hstLR, hpc8, hs8_30, hm16, hm24, hm32, hm40, hregs8, hmem8⟩ := hlr_step
  have hs8_x6 : s8.getReg .x6 = ADDR_HBUF := by rw [hregs8 .x6 (by decide), hs7_x6]
  have hs8_18 : s8.getReg .x18 = BitVec.ofNat 64 tree := by
    rw [hregs8 .x18 (by decide), hregs7 .x18 (by decide), hregs_s6 .x18 (by decide), hs2]
  -- 7. [35..47] header, frame words 1, 6, 7, HASH arguments
  have hoblHdr : vwSymHdr.res.obligs s8 := by
    simp only [Result.obligs, vwSymHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs8_x6, ADDR_HBUF]
    decide
  have hstHdr : Steps verifyImage s8 13 13 _ := symRun_reloc vwSymHdr vwIndepHdr hsubHdr s8 hpc8 hoblHdr
  set s9 := vwSymHdr.res.st.toState s8
    (vwSymHdr.res.pc.eval s8 + (VW + BitVec.ofNat 64 (4 * 35) - 0x1000#64)) with hs9d
  have hpc9 : s9.pc = VW + BitVec.ofNat 64 (4 * 48) := by
    simp only [hs9d, SymState.toState_pc, vwSymHdr.res, E.eval] <;> decide
  have hregs9 : RegsPreserved [.x5, .x10, .x11, .x12, .x30] s8 s9 := SymState.regsPreserved vwPresHdr s8 _
  have hs9_x5 : s9.getReg .x5 = 0#64 := by simp [hs9d, vwSymHdr.res, RegFile.get, E.eval]
  have hs9_x10 : s9.getReg .x10 = ADDR_HBUF := by
    simp [hs9d, vwSymHdr.res, RegFile.get, E.eval, BinOp.eval, hs8_x6, ADDR_HBUF]
  have hs9_x11 : s9.getReg .x11 = BitVec.ofNat 64 64 := by simp [hs9d, vwSymHdr.res, RegFile.get, E.eval]
  have hs9_x12 : s9.getReg .x12 = ADDR_HOUT := by
    simp [hs9d, vwSymHdr.res, RegFile.get, E.eval, BinOp.eval, hs8_x6, ADDR_HBUF, ADDR_HOUT]
  have hregs_s9 : RegsPreserved vwRootClob s s9 := by
    refine RegsPreserved.trans_same ?_ (hregs9.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs8.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs7.mono (by decide))
    exact hregs_s6.mono (by decide)
  have hmem_s9 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s s9 := by
    intro a ha
    have hout := ha (0x1000, 0x1040) (by simp)
    have h0  : a ≠ 0x1000#64 := by intro h'; rw [h'] at hout; simp at hout
    have h8' : a ≠ 0x1008#64 := by intro h'; rw [h'] at hout; simp at hout
    have h48 : a ≠ 0x1030#64 := by intro h'; rw [h'] at hout; simp at hout
    have h56 : a ≠ 0x1038#64 := by intro h'; rw [h'] at hout; simp at hout
    have hm9 : s9.getMem a = s8.getMem a := by
      simp only [hs9d, SymState.toState_getMem, vwSymHdr.res, memEval, Addr.eval, E.eval, hs8_x6, ADDR_HBUF]
      simp [h0, h8', h48, h56]
    rw [hm9, hmem8 a (by intro rng hrng; simp at hrng; subst hrng; omega), hmem7 a]
  -- 8. [48] ecall (1-block `wireH 3 tree 0 8 left right`)
  have hfEcall : fetch verifyImage s9 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_vw 48 _ hecall_code s9 hpc9, decode_ecall]
  have hvalid : hashArgumentsValid s9 = true :=
    hashArgumentsValid_of s9 ADDR_HBUF ADDR_HOUT 1 hs9_x10 hs9_x11 hs9_x12 (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hhm := hiMaskOf_pair_lt (vwLeft leaf cur sib) (vwRight leaf cur sib)
  have hquery : hashInput s9 = wireH 3 tree 0 8 (vwLeft leaf cur sib) (vwRight leaf cur sib) := by
    rw [hashInput_eq_mkQuery s9 ADDR_HBUF 1 (by decide) hs9_x10 hs9_x11 (by decide) (by decide)]
    unfold wireH wireCircuit
    apply mkQuery_congr; intro w hw
    have h40 : (40#64 : Word).toNat % 64 = 40 := rfl
    have hw_cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
    rcases hw_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.mul_zero, BitVec.add_zero, ↓reduceIte]
      simp only [hs9d, SymState.toState_getMem, vwSymHdr.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs8_x6, hs8_30, h40, ADDR_HBUF]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      exact hdr_root_or _ (by decide) _ hhm
    · simp only [Nat.mul_one, ↓reduceIte]
      simp only [hs9d, SymState.toState_getMem, vwSymHdr.res, memEval, Addr.eval, E.eval, hs8_x6, hs8_18,
        ADDR_HBUF]
      rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)] <;> rfl
    · have hm9 : s9.getMem (ADDR_HBUF + 16#64) = s8.getMem (ADDR_HBUF + 16#64) := by
        simp only [hs9d, SymState.toState_getMem, vwSymHdr.res, memEval, Addr.eval, E.eval, hs8_x6, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      simpa [nodesPayloadWord, hm16] using hm9
    · have hm9 : s9.getMem (ADDR_HBUF + 24#64) = s8.getMem (ADDR_HBUF + 24#64) := by
        simp only [hs9d, SymState.toState_getMem, vwSymHdr.res, memEval, Addr.eval, E.eval, hs8_x6, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      simpa [nodesPayloadWord, hm24] using hm9
    · have hm9 : s9.getMem (ADDR_HBUF + 32#64) = s8.getMem (ADDR_HBUF + 32#64) := by
        simp only [hs9d, SymState.toState_getMem, vwSymHdr.res, memEval, Addr.eval, E.eval, hs8_x6, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      simpa [nodesPayloadWord, hm32] using hm9
    · have hm9 : s9.getMem (ADDR_HBUF + 40#64) = s8.getMem (ADDR_HBUF + 40#64) := by
        simp only [hs9d, SymState.toState_getMem, vwSymHdr.res, memEval, Addr.eval, E.eval, hs8_x6, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      simpa [nodesPayloadWord, hm40] using hm9
    · simp only [nodesPayloadWord]
      simp only [hs9d, SymState.toState_getMem, vwSymHdr.res, memEval, Addr.eval, E.eval, hs8_x6, ADDR_HBUF]
      rw [if_neg (by decide), if_pos (by decide)] <;> rfl
    · simp only [nodesPayloadWord]
      simp only [hs9d, SymState.toState_getMem, vwSymHdr.res, memEval, Addr.eval, E.eval, hs8_x6, ADDR_HBUF]
      rw [if_pos (by decide)] <;> rfl
  have hstAllPre : Steps verifyImage s (52 + kLR) (55 + kLR) s9 :=
    Steps.of_eq ((((((((hst1.trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).trans hst7).trans
      hstLR).trans hstHdr) (by omega) (by omega)
  have hPreHash := SimRun.steps_then hstAllPre (SimRun.of_hash hfEcall hs9_x5 hvalid hquery)
  -- 9. [49] jal x0, 0x1584
  have hAll := SimRun.then_steps hPreHash (f := fun u => u.setPC POST)
    (fun u ans c hP _ => by
      obtain ⟨c', ⟨hu, _⟩, _, _⟩ := hP
      exact vwJmpPost u (by rw [hu, writeHash_pc, hpc9, BitVec.add_assoc]; rfl))
  refine hAll.conseq (by omega) ?_
  rintro t ans cost ⟨u, c₁, ⟨c', ⟨hu, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hH9 : HoutAt u ans := by rw [hu]; exact HoutAt.writeHash ans hs9_x12
  have hmem_wh : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s9 u := by
    rw [hu]
    apply writeHash_memEqOutside
    intro k hk addr haddr heq
    have hout := haddr (0x1200, 0x1220) (by simp)
    rw [heq, hs9_x12] at hout
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [ADDR_HOUT] at hout
  refine ⟨rfl, HoutAt.of_memEq (fun a => MachineState.getMem_setPC) hH9, ?_, ?_, ?_, ?_⟩
  · show RegsPreserved vwRootClob s (u.setPC POST)
    refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
    refine RegsPreserved.trans_same ?_ (by rw [hu]; exact writeHash_regsPreserved _ _ _)
    exact hregs_s9
  · intro a ha
    show (u.setPC POST).getMem a = s.getMem a
    rw [MachineState.getMem_setPC, hmem_wh a ha, hmem_s9 a ha]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, blocks_wireH, ORACLE_QUERY_RISCV_CYCLES]; omega

/-! ### The whole of `verify_tail` -/

/-- Registers `verify_tail` may change: `ra`, `s3` and those of `ht_ver_tree`. -/
def vwClob : List Reg := .x1 :: .x19 :: htVerTreeClob

/-- The ideal of the call at verify word 352: the parent's `verTreeM` on layers `0..2`; on layer `3` the
    WOTS leaf followed by `Tail7.topClimb7` (the branch of `verifyHtLoop7`). -/
def vwM (layer tree leaf : Nat) (vf : Nat → Nat) (chains auth : List Node) :
    OracleComp HashSpec (BitVec 256) :=
  if layer = 3 then verifyLeafM layer tree leaf vf chains >>= fun la => topClimb7 layer tree leaf auth la
  else verTreeM layer tree leaf (htHeight layer) vf chains auth

/-- Step bound: `3` more than the parent's call on layers `0..2`; on layer `3` the climb of `8` levels plus
    `65` (`4` before the call, `61` after), which is the parent's bound for `9` levels. -/
def vwMaxSteps (layer L sumV : Nat) : Nat :=
  if layer = 3 then htVerTreeMaxSteps L (htHeight layer - 1) sumV + 65
  else htVerTreeMaxSteps L (htHeight layer) sumV + 3

/-- Cycle bound: `3` more than the parent's on layers `0..2`; on layer `3` the climb of `8` levels plus
    `197` (`4 + 193`), the parent's bound for `9` levels. -/
def vwMaxCycles (layer L sumV : Nat) : Nat :=
  if layer = 3 then htVerTreeMaxCycles L (htHeight layer - 1) sumV + 197
  else htVerTreeMaxCycles L (htHeight layer) sumV + 3

/-- Words `0..1` on layer `3`: `beq gp, t0` taken, to `vw_top` (word `3`). -/
private theorem vwTest_top (s : MachineState) (hpc : s.pc = VW) (hgp : s.getReg .x3 = BitVec.ofNat 64 3) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = VW + BitVec.ofNat 64 (4 * 3) ∧
      RegsPreserved [.x5] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt verifyImage (VW + BitVec.ofNat 64 (4 * 0)) vwBlkTest :=
    CodeAt.sub codeAt_vw 0 2 (by rw [verifyTailCode_length]; decide)
  have hst : Steps verifyImage s 2 2 _ :=
    symRun_reloc vwSymTest vwIndepTest hsub s (by rw [hpc]; decide) trivial
  refine ⟨_, hst, ?_, SymState.regsPreserved vwPresTest s _, SymState.memEq_of_nil vwMemNilTest s _⟩
  simp only [SymState.toState_pc, vwSymTest.res, E.eval, CmpOp.eval, hgp] <;> decide

/-- Words `0..2` on layers `0..2`: `beq gp, t0` not taken, `jal x0, ht_ver_tree`. -/
private theorem vwTest_merged (layer : Nat) (hl : layer < 3) (s : MachineState) (hpc : s.pc = VW)
    (hgp : s.getReg .x3 = BitVec.ofNat 64 layer) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = ShrincsGolfCandidate.Bgs4.Machine.AutoLayout.VR_PC_ht_ver_tree ∧
      RegsPreserved [.x5] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt verifyImage (VW + BitVec.ofNat 64 (4 * 0)) vwBlkTest :=
    CodeAt.sub codeAt_vw 0 2 (by rw [verifyTailCode_length]; decide)
  have hst : Steps verifyImage s 2 2 _ :=
    symRun_reloc vwSymTest vwIndepTest hsub s (by rw [hpc]; decide) trivial
  set s1 := vwSymTest.res.st.toState s (vwSymTest.res.pc.eval s + (VW + BitVec.ofNat 64 (4 * 0) - 0x1000#64))
    with hs1d
  have hpc1 : s1.pc = VW + BitVec.ofNat 64 (4 * 2) := by
    simp only [hs1d, SymState.toState_pc, vwSymTest.res, E.eval, CmpOp.eval, hgp]
    interval_cases layer <;> decide
  have hst2 := vwJmpVt s1 hpc1
  refine ⟨_, Steps.of_eq (hst.trans hst2) rfl rfl, rfl, ?_, ?_⟩
  · exact (SymState.regsPreserved vwPresTest s _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil vwMemNilTest s _ a

private theorem memEq_steps_narr {s t : MachineState} (hm : ∀ a, t.getMem a = s.getMem a)
    {L : List Node} {f : Nat → Nat}
    (h : ∀ i (hi : i < L.length), NarrAt s (f i) L[i]) : ∀ i (hi : i < L.length), NarrAt t (f i) L[i] :=
  fun i hi => narrAt_of_memEq hm (h i hi)

/-- **Layers `0..2`**: three steps, then the parent's `ht_ver_tree`, which returns to `ra = 0x1584`. -/
theorem vwTail_spec
    (layer tree leaf ob ab si : Nat)
    (vf : Nat → Nat) (chains auth : List Node)
    (hl : layer < 3) (hlf : leaf < 2 ^ htHeight layer)
    (hchainsLen : chains.length = htL layer)
    (hauthLen : auth.length = htHeight layer)
    (hob : ob + htL layer ≤ N_NARR) (hab : ab + htHeight layer ≤ N_NARR) (hsi : si < htL layer)
    (hvf : ∀ ci < htL layer, vf ci ≤ htW layer - 1)
    (s : MachineState)
    (hpc : s.pc = VW)
    (hra : s.getReg .x1 = POST)
    (hgp : s.getReg .x3 = BitVec.ofNat 64 layer)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 ab)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 (htHeight layer))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 ob)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (htL layer))
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (htW layer - 1))
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x6000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hctr : s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 si)
    (hdigits : ∀ ci < htL layer, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci)
    (hchainsMem : ∀ i (hi : i < chains.length), NarrAt s (chainIdxNat layer ob si i) chains[i])
    (hauthMem : ∀ i (hi : i < auth.length), NarrAt s (ab + i) auth[i]) :
    SimRun verifyImage s (verTreeM layer tree leaf (htHeight layer) vf chains auth)
      (htVerTreeMaxSteps (htL layer) (htHeight layer) (∑ i ∈ Finset.range (htL layer), vf i) + 3)
      (fun t root cost =>
        t.pc = POST ∧
        HoutAt t root ∧
        ChildAt t (mergedChildren (leaf / 2 ^ (htHeight layer - 1)) root (auth.getD (htHeight layer - 1) 0)) ∧
        RegsPreserved vwClob s t ∧
        MemEqOutside (htVerTreeMem (s.getReg .x2)) s t ∧
        cost.steps ≤ htVerTreeMaxSteps (htL layer) (htHeight layer) (∑ i ∈ Finset.range (htL layer), vf i) + 3 ∧
        cost.cycles ≤ htVerTreeMaxCycles (htL layer) (htHeight layer) (∑ i ∈ Finset.range (htL layer), vf i) + 3) := by
  have hl4 : layer < 4 := by omega
  have hh1 : 1 ≤ htHeight layer := by interval_cases layer <;> decide
  have hh2 : htHeight layer < 32 := by interval_cases layer <;> decide
  have hlf' : leaf < 4096 := lt_of_lt_of_le hlf (by interval_cases layer <;> decide)
  obtain ⟨t0, hst0, hpc0, hregs0, hmem0⟩ := vwTest_merged layer hl s hpc hgp
  have hr0 : ∀ r, r ≠ .x5 → t0.getReg r = s.getReg r := fun r hr =>
    hregs0 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr)
  have hvt := htVerTree_spec layer tree (htHeight layer) leaf ob ab si vf chains auth hl4 hh1 hh2 hlf'
    hchainsLen hauthLen hob hab hsi hvf t0 hpc0
    (by rw [hr0 .x8 (by decide), hs0]) (by rw [hr0 .x9 (by decide), hs1])
    (by rw [hr0 .x18 (by decide), hs2]) (by rw [hr0 .x19 (by decide), hs3])
    (by rw [hr0 .x20 (by decide), hs4]) (by rw [hr0 .x21 (by decide), hs5])
    (by rw [hr0 .x24 (by decide), hs8]) (by rw [hr0 .x25 (by decide), hs9])
    (by rw [hr0 .x2 (by decide)]; exact hsp_al) (by rw [hr0 .x2 (by decide)]; exact hsp_lo)
    (by rw [hr0 .x2 (by decide)]; exact hsp_hi)
    (by rw [hmem0]; exact hctr)
    (fun ci hci => by unfold MachineState.getByte; rw [hmem0]; exact hdigits ci hci)
    (memEq_steps_narr hmem0 hchainsMem) (memEq_steps_narr hmem0 hauthMem)
  dsimp only at hvt
  have hne3 : layer ≠ 3 := by omega
  refine (SimRun.steps_then hst0 hvt).conseq (by omega) ?_
  rintro t root cost ⟨c', ⟨hpcT, hHT, hChT, hregsT, hmemT, hstT, hcyT, _, _⟩, _, rfl⟩ _
  have hsp0 : t0.getReg .x2 = s.getReg .x2 := hr0 .x2 (by decide)
  rw [hsp0] at hmemT
  refine ⟨by rw [hpcT, hr0 .x1 (by decide), hra]; decide, hHT, hChT hne3, ?_, ?_, ?_, ?_⟩
  · exact hregs0.trans hregsT (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; decide)
      (fun r h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  · intro a ha; rw [hmemT a ha, hmem0 a]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add]; omega

/-- **Layer `3`**: `s3 := 8`, the parent's `ht_ver_tree` on `auth.take 8`, then `vwRoot_spec`. -/
theorem vwTop_spec (tree leaf ob ab si : Nat) (vf : Nat → Nat) (chains auth : List Node)
    (hlf : leaf < 512)
    (hchainsLen : chains.length = htL 3) (hauthLen : auth.length = 9)
    (hob : ob + htL 3 ≤ N_NARR) (hab : ab + 9 ≤ N_NARR) (hsi : si < htL 3)
    (hvf : ∀ ci < htL 3, vf ci ≤ htW 3 - 1)
    (s : MachineState)
    (hpc : s.pc = VW)
    (hgp : s.getReg .x3 = BitVec.ofNat 64 3)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 ab)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 3)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 9)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 ob)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (htL 3))
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (htW 3 - 1))
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x6000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hctr : s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 si)
    (hdigits : ∀ ci < htL 3, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci)
    (hchainsMem : ∀ i (hi : i < chains.length), NarrAt s (chainIdxNat 3 ob si i) chains[i])
    (hauthMem : ∀ i (hi : i < auth.length), NarrAt s (ab + i) auth[i]) :
    SimRun verifyImage s (verifyLeafM 3 tree leaf vf chains >>= fun la => topClimb7 3 tree leaf auth la)
      (htVerTreeMaxSteps (htL 3) 8 (∑ i ∈ Finset.range (htL 3), vf i) + 65)
      (fun t root cost =>
        t.pc = POST ∧
        HoutAt t root ∧
        RegsPreserved vwClob s t ∧
        MemEqOutside (htVerTreeMem (s.getReg .x2)) s t ∧
        cost.steps ≤ htVerTreeMaxSteps (htL 3) 8 (∑ i ∈ Finset.range (htL 3), vf i) + 65 ∧
        cost.cycles ≤ htVerTreeMaxCycles (htL 3) 8 (∑ i ∈ Finset.range (htL 3), vf i) + 197) := by
  rw [vwTop_ideal_eq tree leaf vf chains auth hlf]
  -- [0..1] beq gp, t0 taken
  obtain ⟨s1, hst1, hpc1, hregs1, hmem1⟩ := vwTest_top s hpc hgp
  -- [3] addi s3, s3, -1
  have hsubDec : CodeAt verifyImage (VW + BitVec.ofNat 64 (4 * 3)) vwBlkDec :=
    CodeAt.sub codeAt_vw 3 1 (by rw [verifyTailCode_length]; decide)
  have hst2 : Steps verifyImage s1 1 1 _ := symRun_reloc vwSymDec vwIndepDec hsubDec s1 hpc1 trivial
  set s2 := vwSymDec.res.st.toState s1
    (vwSymDec.res.pc.eval s1 + (VW + BitVec.ofNat 64 (4 * 3) - 0x1000#64)) with hs2d
  have hpc2 : s2.pc = VW + BitVec.ofNat 64 (4 * 4) := by
    simp only [hs2d, SymState.toState_pc, vwSymDec.res, E.eval] <;> decide
  have hregs2 : RegsPreserved [.x19] s1 s2 := SymState.regsPreserved vwPresDec s1 _
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil vwMemNilDec s1 _
  have hs2_19 : s2.getReg .x19 = BitVec.ofNat 64 8 := by
    simp only [hs2d, SymState.toState_getReg, vwSymDec.res, RegFile.get, E.eval, BinOp.eval,
      hregs1 .x19 (by decide), hs3] <;> decide
  -- [4] call ht_ver_tree
  have hst3 := vwCallVt s2 hpc2
  set s3 := (s2.setReg .x1 (VW + BitVec.ofNat 64 (4 * 5))).setPC
    ShrincsGolfCandidate.Bgs4.Machine.AutoLayout.VR_PC_ht_ver_tree with hs3d
  have hr3 : ∀ r, r ∉ [Reg.x1, .x5, .x19] → s3.getReg r = s.getReg r := fun r hr => by
    have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hs3d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s2 .x1 r _ (Ne.symm h1),
      hregs2 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; decide)),
      hregs1 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; decide))]
  have hm3 : ∀ a, s3.getMem a = s.getMem a := fun a => by
    rw [hs3d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem2, hmem1]
  have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 8 := by
    rw [hs3d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s2 .x1 .x19 _ (by decide), hs2_19]
  have hs3_ra : s3.getReg .x1 = VW + BitVec.ofNat 64 (4 * 5) := by
    rw [hs3d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hPre : Steps verifyImage s 4 4 s3 := Steps.of_eq ((hst1.trans hst2).trans hst3) rfl rfl
  -- ht_ver_tree, height 8, on the first eight siblings
  have hlen8 : (auth.take 8).length = 8 := by rw [List.length_take, hauthLen]; decide
  have hvt := htVerTree_spec 3 tree 8 leaf ob ab si vf chains (auth.take 8) (by decide) (by decide)
    (by decide) (by omega) hchainsLen hlen8 hob (by omega) hsi hvf s3 rfl
    (by rw [hr3 .x8 (by decide), hs0]) (by rw [hr3 .x9 (by decide), hs1])
    (by rw [hr3 .x18 (by decide), hs2]) hs3_19
    (by rw [hr3 .x20 (by decide), hs4]) (by rw [hr3 .x21 (by decide), hs5])
    (by rw [hr3 .x24 (by decide), hs8]) (by rw [hr3 .x25 (by decide), hs9])
    (by rw [hr3 .x2 (by decide)]; exact hsp_al) (by rw [hr3 .x2 (by decide)]; exact hsp_lo)
    (by rw [hr3 .x2 (by decide)]; exact hsp_hi)
    (by rw [hm3]; exact hctr)
    (fun ci hci => by unfold MachineState.getByte; rw [hm3]; exact hdigits ci hci)
    (memEq_steps_narr hm3 hchainsMem)
    (fun i hi => by
      have hi9 : i < auth.length := by rw [hauthLen]; rw [hlen8] at hi; omega
      rw [List.getElem_take]
      exact narrAt_of_memEq hm3 (hauthMem i hi9))
  dsimp only at hvt
  have hsp3 : s3.getReg .x2 = s.getReg .x2 := hr3 .x2 (by decide)
  have h8lt : 8 < auth.length := by rw [hauthLen]; decide
  have hgetD : auth.getD 8 0 = auth[8] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h8lt]; rfl
  have hsib3 : NarrAt s3 (ab + 8) (auth.getD 8 0) := by
    rw [hgetD]; exact narrAt_of_memEq hm3 (hauthMem 8 h8lt)
  have hBind := SimRun.bind hvt (m₂ := 61)
    (ideal₂ := fun cur => hQuery (wireH 3 tree 0 8 (vwLeft leaf cur (auth.getD 8 0)) (vwRight leaf cur (auth.getD 8 0))))
    (P₂ := fun t1 _ _ t ans c =>
      t.pc = POST ∧ HoutAt t ans ∧ RegsPreserved vwRootClob t1 t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] t1 t ∧ c.steps ≤ 61 ∧ c.cycles ≤ 193)
    (fun t1 cur c1 ⟨hpc1', hH1, _, hregs1', hmem1', _, _, _, _⟩ _ => by
      rw [hsp3] at hmem1'
      exact vwRoot_spec tree leaf ab (auth.getD 8 0) cur hlf (by omega) t1
        (by rw [hpc1', hs3_ra]; decide)
        (by rw [hregs1' .x8 (by decide), hr3 .x8 (by decide), hs0])
        (by rw [hregs1' .x18 (by decide), hr3 .x18 (by decide), hs2])
        (by rw [hregs1' .x20 (by decide), hr3 .x20 (by decide), hs4])
        hH1
        (NarrAt.of_memEqOutside (by omega) hmem1' (htVerTreeMem_avoids_narr hsp_lo) hsib3))
  refine (SimRun.steps_then hPre hBind).conseq (by omega) ?_
  rintro t root cost ⟨c', ⟨t1, cur, c1, c2, ⟨_, _, _, hregs1', hmem1', hst1', hcy1', _, _⟩, _,
    ⟨hpcT, hHT, hregsT, hmemT, hstT, hcyT⟩, _, rfl⟩, _, rfl⟩ _
  rw [hsp3] at hmem1'
  refine ⟨hpcT, hHT, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have hr' : r ∉ vwRootClob := fun h => hr (by
      simp only [vwRootClob, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have hr'' : r ∉ htVerTreeClob := fun h => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    have hr3' : r ∉ [Reg.x1, .x5, .x19] := fun h => hr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> decide)
    rw [hregsT r hr', hregs1' r hr'', hr3 r hr3']
  · intro a ha
    have ha' : ∀ rng ∈ [((0x1000 : Nat), (0x1040 : Nat)), (0x1200, 0x1220)], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
      intro rng hrng
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl
      · have := ha (0x1000, 0x11c0) (by simp [htVerTreeMem]); omega
      · exact ha (0x1200, 0x1220) (by simp [htVerTreeMem])
    rw [hmemT a ha', hmem1' a ha, hm3 a]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add]; omega

/-- **`verify_tail`** entered from verify word 352 (`ra = 0x1584`), on any layer: lockstep with `vwM`, back at
    `0x1584` with `HOUT` holding the answer (`topRoot` on layer `3`, the top merge on layers `0..2`, where
    `CHILD` holds the ordered root children as in the parent). -/
theorem vw_spec
    (layer tree leaf ob ab si : Nat)
    (vf : Nat → Nat) (chains auth : List Node)
    (hl : layer < 4) (hlf : leaf < 2 ^ htHeight layer)
    (hchainsLen : chains.length = htL layer)
    (hauthLen : auth.length = htHeight layer)
    (hob : ob + htL layer ≤ N_NARR) (hab : ab + htHeight layer ≤ N_NARR) (hsi : si < htL layer)
    (hvf : ∀ ci < htL layer, vf ci ≤ htW layer - 1)
    (s : MachineState)
    (hpc : s.pc = ShrincsGolfCandidate.Bgs4.Machine.AutoLayout.VR_PC_verify_tail)
    (hra : s.getReg .x1 = ShrincsGolfCandidate.Bgs4.Machine.AutoLayout.VR_PC_post_tree)
    (hgp : s.getReg .x3 = BitVec.ofNat 64 layer)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 ab)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 (htHeight layer))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 ob)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (htL layer))
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (htW layer - 1))
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x6000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hctr : s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 si)
    (hdigits : ∀ ci < htL layer, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci)
    (hchainsMem : ∀ i (hi : i < chains.length), NarrAt s (chainIdxNat layer ob si i) chains[i])
    (hauthMem : ∀ i (hi : i < auth.length), NarrAt s (ab + i) auth[i]) :
    SimRun verifyImage s (vwM layer tree leaf vf chains auth)
      (vwMaxSteps layer (htL layer) (∑ i ∈ Finset.range (htL layer), vf i))
      (fun t root cost =>
        t.pc = ShrincsGolfCandidate.Bgs4.Machine.AutoLayout.VR_PC_post_tree ∧
        HoutAt t root ∧
        (layer ≠ 3 →
          ChildAt t (mergedChildren (leaf / 2 ^ (htHeight layer - 1)) root (auth.getD (htHeight layer - 1) 0))) ∧
        RegsPreserved vwClob s t ∧
        MemEqOutside (htVerTreeMem (s.getReg .x2)) s t ∧
        cost.steps ≤ vwMaxSteps layer (htL layer) (∑ i ∈ Finset.range (htL layer), vf i) ∧
        cost.cycles ≤ vwMaxCycles layer (htL layer) (∑ i ∈ Finset.range (htL layer), vf i)) := by
  by_cases h3 : layer = 3
  · subst h3
    have hM : vwM 3 tree leaf vf chains auth =
        (verifyLeafM 3 tree leaf vf chains >>= fun la => topClimb7 3 tree leaf auth la) := by
      unfold vwM; rw [if_pos rfl]
    rw [hM]
    have hS : vwMaxSteps 3 (htL 3) (∑ i ∈ Finset.range (htL 3), vf i) =
        htVerTreeMaxSteps (htL 3) 8 (∑ i ∈ Finset.range (htL 3), vf i) + 65 := by
      unfold vwMaxSteps; exact if_pos rfl
    have hC : vwMaxCycles 3 (htL 3) (∑ i ∈ Finset.range (htL 3), vf i) =
        htVerTreeMaxCycles (htL 3) 8 (∑ i ∈ Finset.range (htL 3), vf i) + 197 := by
      unfold vwMaxCycles; exact if_pos rfl
    rw [hS, hC]
    refine (vwTop_spec tree leaf ob ab si vf chains auth hlf hchainsLen hauthLen hob hab hsi hvf s hpc hgp
      hs0 hs1 hs2 hs3 hs4 hs5 hs8 hs9 hsp_al hsp_lo hsp_hi hctr hdigits hchainsMem hauthMem).conseq le_rfl ?_
    rintro t root cost ⟨hpcT, hHT, hregsT, hmemT, hstT, hcyT⟩ _
    exact ⟨hpcT, hHT, fun h => absurd rfl h, hregsT, hmemT, hstT, hcyT⟩
  · have hl3 : layer < 3 := by omega
    have hM : vwM layer tree leaf vf chains auth = verTreeM layer tree leaf (htHeight layer) vf chains auth := by
      unfold vwM; rw [if_neg h3]
    rw [hM]
    have hS : vwMaxSteps layer (htL layer) (∑ i ∈ Finset.range (htL layer), vf i) =
        htVerTreeMaxSteps (htL layer) (htHeight layer) (∑ i ∈ Finset.range (htL layer), vf i) + 3 := by
      unfold vwMaxSteps; rw [if_neg h3]
    have hC : vwMaxCycles layer (htL layer) (∑ i ∈ Finset.range (htL layer), vf i) =
        htVerTreeMaxCycles (htL layer) (htHeight layer) (∑ i ∈ Finset.range (htL layer), vf i) + 3 := by
      unfold vwMaxCycles; rw [if_neg h3]
    rw [hS, hC]
    refine (vwTail_spec layer tree leaf ob ab si vf chains auth hl3 hlf hchainsLen hauthLen hob hab hsi hvf s
      hpc hra hgp hs0 hs1 hs2 hs3 hs4 hs5 hs8 hs9 hsp_al hsp_lo hsp_hi hctr hdigits hchainsMem
      hauthMem).conseq le_rfl ?_
    rintro t root cost ⟨hpcT, hHT, hChT, hregsT, hmemT, hstT, hcyT⟩ _
    exact ⟨hpcT, hHT, fun _ => hChT, hregsT, hmemT, hstT, hcyT⟩

end ShrincsGolfCandidate.Tail7.Machine.VerifyTail
