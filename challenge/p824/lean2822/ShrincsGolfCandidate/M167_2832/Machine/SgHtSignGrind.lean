import ShrincsGolfCandidate.M167_2832.Machine.SVLowerCode
import ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
import ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankProof
import ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs

/-!
# `M167_2832` HT `H_wots` Grinding Loop & Unrank Shard (`SgHtSignGrind.lean`)

Proves:
- `hs_grind_loop_spec` (`100..124` of `CODE_ht_sign`): matches `Scheme.searchLoop` for
  `wireHWots` / `decodeHWotsTarget` with tight per-iteration cycle bound `≤ 68 + ORACLE_QUERY_RISCV_CYCLES`.
- `hs_grind_hit_spec` (`125..131` of `CODE_ht_sign`): stores `ADDR_CTRS[ly] = ctr` and
  runs `unrank_wots_mitm` into `ADDR_WOTS_DIGS[0..22]`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgHtSignGrind

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Code Bundle for `ht_sign` -/

structure HtSignCode (image : Image) : Prop where
  htl   : HtLeafCode image SG_PC_hout_nodem
  hts   : CodeAt image SG_PC_ht_subtree CODE_ht_subtree
  hls   : CodeAt image SG_PC_ht_leaf_skip CODE_ht_leaf_skip
  dm144 : CodeAt image SG_PC_divmod_144_nhtx CODE_divmod_144_nhtx
  dm128 : CodeAt image SG_PC_divmod_128_64 CODE_divmod_128_64
  uwm   : CodeAt image SG_PC_unrank_wots_mitm CODE_unrank_wots_mitm
  hs    : CodeAt image SG_PC_ht_sign CODE_ht_sign
  retain : CodeAt image 0x358c#64 SVLowerCode.retainWords
  lower  : CodeAt image 0x359c#64 SVLowerCode.lowerWords

theorem htSignCode_SG : HtSignCode signImage :=
  ⟨htLeafCode_SG, SVLowerCode.codeAt_subtree, codeAt_SG_ht_leaf_skip,
   codeAt_SG_divmod_144_nhtx, codeAt_SG_divmod_128_64,
   SVLowerCode.codeAt_unrank, SVLowerCode.codeAt_sign, SVLowerCode.codeAt_retain, SVLowerCode.codeAt_lower⟩

/-! ### Symbolic Blocks (`100..130`) -/

private def hsGrindPre  : List (BitVec 32) := (CODE_ht_sign.drop 100).take 8
private def hsGrindLd   : List (BitVec 32) := (CODE_ht_sign.drop 109).take 6
private def hsGrindChk1 : List (BitVec 32) := (CODE_ht_sign.drop 116).take 2
private def hsGrindChk2 : List (BitVec 32) := (CODE_ht_sign.drop 118).take 3
private def hsGrindNext : List (BitVec 32) := (CODE_ht_sign.drop 121).take 2
private def hsGrindFail : List (BitVec 32) := (CODE_ht_sign.drop 123).take 1
private def hsHitPre    : List (BitVec 32) := (CODE_ht_sign.drop 125).take 6

shrincs_block hsGrindPreSym  := symRun {} hsGrindPre  0x1000#64 12
shrincs_block hsGrindLdSym   := symRun {} hsGrindLd   0x1000#64 10
shrincs_block hsGrindChk1Sym := symRun {} hsGrindChk1 0x1000#64 5
shrincs_block hsGrindChk2Sym := symRun {} hsGrindChk2 0x1000#64 6
shrincs_block hsGrindNextSym := symRun {} hsGrindNext 0x1000#64 5
shrincs_block hsGrindFailSym := symRun {} hsGrindFail 0x1000#64 4
shrincs_block hsHitPreSym    := symRun {} hsHitPre    0x1000#64 10

private theorem hsIndepGrindPre  : allPcIndep hsGrindPre  = true := rfl
private theorem hsIndepGrindLd   : allPcIndep hsGrindLd   = true := rfl
private theorem hsIndepGrindChk1 : allPcIndep hsGrindChk1 = true := rfl
private theorem hsIndepGrindChk2 : allPcIndep hsGrindChk2 = true := rfl
private theorem hsIndepGrindNext : allPcIndep hsGrindNext = true := rfl
private theorem hsIndepGrindFail : allPcIndep hsGrindFail = true := rfl
private theorem hsIndepHitPre    : allPcIndep hsHitPre    = true := rfl

def hsGrindClob : List Reg := .x18 :: callerClob

private theorem hsPresGrindPre  : regFilePreserved [.x5, .x6, .x10, .x11, .x12] hsGrindPreSym.res.st.regs = true := rfl
private theorem hsPresGrindLd   : regFilePreserved [.x10, .x11, .x12, .x13, .x14, .x15] hsGrindLdSym.res.st.regs = true := rfl
private theorem hsPresGrindChk1 : regFilePreserved [.x5] hsGrindChk1Sym.res.st.regs = true := rfl
private theorem hsPresGrindChk2 : regFilePreserved [.x6, .x7] hsGrindChk2Sym.res.st.regs = true := rfl
private theorem hsPresGrindNext : regFilePreserved [.x18] hsGrindNextSym.res.st.regs = true := rfl
private theorem hsPresGrindFail : regFilePreserved [.x10] hsGrindFailSym.res.st.regs = true := rfl
private theorem hsPresHitPre    : regFilePreserved [.x5, .x6, .x10] hsHitPreSym.res.st.regs = true := rfl

private theorem hsMemGrindLd   : hsGrindLdSym.res.st.mem = [] := rfl
private theorem hsMemGrindChk1 : hsGrindChk1Sym.res.st.mem = [] := rfl
private theorem hsMemGrindChk2 : hsGrindChk2Sym.res.st.mem = [] := rfl
private theorem hsMemGrindNext : hsGrindNextSym.res.st.mem = [] := rfl
private theorem hsMemGrindFail : hsGrindFailSym.res.st.mem = [] := rfl

/-! ### `H_wots` Header, Payload, and `decodeHWotsTarget` Arithmetic Lemmas -/

def hWotsBaseHdr (ly lf : Nat) (curL curR : Node) : Word :=
  BitVec.ofNat 64 (TAG_H_WOTS + ly * 2 ^ 8 + lf * 2 ^ 12 + nodeHiBit curL * 2 ^ 48 + nodeHiBit curR * 2 ^ 49)

def HWotsHbufTail (s : MachineState) (tree : Nat) (curL curR : Node) : Prop :=
  s.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree ∧
  s.getMem (ADDR_HBUF + 16#64) = nodeLo0 curL ∧
  s.getMem (ADDR_HBUF + 24#64) = nodeLo1 curL ∧
  s.getMem (ADDR_HBUF + 32#64) = nodeLo0 curR ∧
  s.getMem (ADDR_HBUF + 40#64) = nodeLo1 curR ∧
  s.getMem (ADDR_HBUF + 48#64) = 0#64 ∧
  s.getMem (ADDR_HBUF + 56#64) = 0#64

theorem hWotsBaseHdr_or_ctr (ly lf ctr : Nat) (curL curR : Node)
    (hly : ly < 4) (hlf : lf < 1024) (hctr : ctr < 2 ^ 24) :
    hWotsBaseHdr ly lf curL curR ||| (BitVec.ofNat 64 ctr <<< 24) =
      BitVec.ofNat 64 (TAG_H_WOTS + (ly % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 +
        (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit curL * 2 ^ 48 + nodeHiBit curR * 2 ^ 49) := by
  have hbL : nodeHiBit curL < 2 := nodeHiBit_lt2 curL
  have hbR : nodeHiBit curR < 2 := nodeHiBit_lt2 curR
  have hlo_lt : TAG_H_WOTS + ly * 2 ^ 8 + lf * 2 ^ 12 < 2 ^ 24 := by unfold TAG_H_WOTS; omega
  have hctr_lt : ctr * 2 ^ 24 < 2 ^ 48 := by omega
  have hhi_lt : (nodeHiBit curL + nodeHiBit curR * 2) * 2 ^ 48 < 2 ^ 64 := by
    have : nodeHiBit curL + nodeHiBit curR * 2 < 4 := by omega
    have h1 : (nodeHiBit curL + nodeHiBit curR * 2) * 2 ^ 48 < 4 * 2 ^ 48 :=
      Nat.mul_lt_mul_of_pos_right this (Nat.pow_pos (by decide))
    exact lt_trans h1 (by decide)
  have hsum1 : TAG_H_WOTS + ly * 2 ^ 8 + lf * 2 ^ 12 + nodeHiBit curL * 2 ^ 48 + nodeHiBit curR * 2 ^ 49 =
      (TAG_H_WOTS + ly * 2 ^ 8 + lf * 2 ^ 12) + (nodeHiBit curL + nodeHiBit curR * 2) * 2 ^ 48 := by ring
  have hsum2 : TAG_H_WOTS + (ly % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit curL * 2 ^ 48 + nodeHiBit curR * 2 ^ 49 =
      (TAG_H_WOTS + ly * 2 ^ 8 + lf * 2 ^ 12) + ctr * 2 ^ 24 +
        (nodeHiBit curL + nodeHiBit curR * 2) * 2 ^ 48 := by
    rw [Nat.mod_eq_of_lt (by omega : ly < 16), Nat.mod_eq_of_lt (by omega : lf < 4096),
      Nat.mod_eq_of_lt hctr]; ring
  unfold hWotsBaseHdr; rw [hsum1, hsum2]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have h_test : ∀ (a b c : Nat), a < 2 ^ 24 → b < 2 ^ 24 → c < 4 →
      ((a + b * 2 ^ 24 + c * 2 ^ 48).testBit i) =
      if i < 24 then a.testBit i
      else if i < 48 then b.testBit (i - 24)
      else c.testBit (i - 48) := by
    intro a b c ha hb hc
    have hsplit : a + b * 2 ^ 24 + c * 2 ^ 48 = a + (b + c * 2 ^ 24) * 2 ^ 24 := by ring
    rw [hsplit]
    by_cases h24 : i < 24
    · simp only [h24, ↓reduceIte]
      have hd : (a + (b + c * 2 ^ 24) * 2 ^ 24) / 2 ^ i = a / 2 ^ i + (b + c * 2 ^ 24) * 2 ^ (24 - i) := by
        rw [show (2 : Nat) ^ 24 = 2 ^ (24 - i) * 2 ^ i by rw [← pow_add]; congr 1; omega,
          ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
      have h2m : (b + c * 2 ^ 24) * 2 ^ (24 - i) = 2 * ((b + c * 2 ^ 24) * 2 ^ (24 - i - 1)) := by
        rw [show (2 : Nat) ^ (24 - i) = 2 * 2 ^ (24 - i - 1) by rw [← Nat.pow_succ']; congr 1; omega]; ring
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hd, h2m, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
    · simp only [h24, ↓reduceIte]
      have hd1 : (a + (b + c * 2 ^ 24) * 2 ^ 24) / 2 ^ i = (b + c * 2 ^ 24) / 2 ^ (i - 24) := by
        rw [show (2 : Nat) ^ i = 2 ^ 24 * 2 ^ (i - 24) by rw [← pow_add]; congr 1; omega,
          ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
          Nat.div_eq_of_lt ha, Nat.zero_add]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hd1]
      by_cases h48 : i < 48
      · simp only [h48, ↓reduceIte]
        have hd2 : (b + c * 2 ^ 24) / 2 ^ (i - 24) = b / 2 ^ (i - 24) + c * 2 ^ (48 - i) := by
          rw [show (2 : Nat) ^ 24 = 2 ^ (48 - i) * 2 ^ (i - 24) by rw [← pow_add]; congr 1; omega,
            ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
        have h2m : c * 2 ^ (48 - i) = 2 * (c * 2 ^ (48 - i - 1)) := by
          rw [show (2 : Nat) ^ (48 - i) = 2 * 2 ^ (48 - i - 1) by rw [← Nat.pow_succ']; congr 1; omega]; ring
        rw [hd2, h2m, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
      · simp only [h48, ↓reduceIte]
        have hd3 : (b + c * 2 ^ 24) / 2 ^ (i - 24) = c / 2 ^ (i - 48) := by
          rw [show (2 : Nat) ^ (i - 24) = 2 ^ 24 * 2 ^ (i - 48) by rw [← pow_add]; congr 1; omega,
            ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
            Nat.div_eq_of_lt hb, Nat.zero_add]
        rw [hd3]; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hL := h_test (TAG_H_WOTS + ly * 2 ^ 8 + lf * 2 ^ 12) 0 (nodeHiBit curL + nodeHiBit curR * 2) hlo_lt (by decide) (by omega)
  have hR := h_test (TAG_H_WOTS + ly * 2 ^ 8 + lf * 2 ^ 12) ctr (nodeHiBit curL + nodeHiBit curR * 2) hlo_lt hctr (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hL
  rw [hL, hR]
  by_cases h24 : i < 24
  · simp [h24, show ¬ (24 ≤ i) by omega]
  · by_cases h48 : i < 48
    · have hi64 : i - 24 < 64 := by omega
      simp [h24, h48, show 24 ≤ i by omega, hi64, Nat.zero_testBit]
    · have hctr_bit : ctr.testBit (i - 24) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (lt_of_lt_of_le hctr (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
      simp [h24, h48, show 24 ≤ i by omega, hctr_bit]

theorem hWotsX144_eq_words (ans : BitVec 256) :
    hWotsX144 ans =
      (ans.extractLsb' 0 64).toNat +
      (ans.extractLsb' 64 64).toNat * 2 ^ 64 +
      ((ans.extractLsb' 128 64).toNat % 2 ^ 16) * 2 ^ 128 := by
  unfold hWotsX144
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
  have h144 : (2 : Nat) ^ 144 = 2 ^ 128 * 2 ^ 16 := by rw [← pow_add]
  have hmod16 : (ans.toNat / 2 ^ 128 % 2 ^ 64) % 2 ^ 16 = (ans.toNat / 2 ^ 128) % 2 ^ 16 :=
    Nat.mod_mod_of_dvd _ (by decide)
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hmod16]
  have hdm1 : ans.toNat % 2 ^ 128 = ans.toNat % 2 ^ 64 + (ans.toNat / 2 ^ 64 % 2 ^ 64) * 2 ^ 64 := by
    have := Nat.div_add_mod (ans.toNat % 2 ^ 128) (2 ^ 64)
    have hm1 : (ans.toNat % 2 ^ 128) % 2 ^ 64 = ans.toNat % 2 ^ 64 := Nat.mod_mod_of_dvd _ (by decide)
    have hd1 : (ans.toNat % 2 ^ 128) / 2 ^ 64 = ans.toNat / 2 ^ 64 % 2 ^ 64 := by
      rw [h128, Nat.mod_mul_left_div_self]
    rw [hm1, hd1] at this; linarith
  have hdm2 : ans.toNat % 2 ^ 144 = ans.toNat % 2 ^ 128 + (ans.toNat / 2 ^ 128 % 2 ^ 16) * 2 ^ 128 := by
    have := Nat.div_add_mod (ans.toNat % 2 ^ 144) (2 ^ 128)
    have hm2 : (ans.toNat % 2 ^ 144) % 2 ^ 128 = ans.toNat % 2 ^ 128 := Nat.mod_mod_of_dvd _ (by decide)
    have hd2 : (ans.toNat % 2 ^ 144) / 2 ^ 128 = ans.toNat / 2 ^ 128 % 2 ^ 16 := by
      rw [h144, Nat.mul_comm, Nat.mod_mul_left_div_self]
    rw [hm2, hd2] at this; linarith
  rw [hdm2, hdm1]

theorem hWots_q_lt_iff (ly : Nat) (X : Nat) :
    X / N_HTX ly < K_HIT_144 * htCarryT ly ↔ X < K_HIT_144 * htCarryT ly * N_HTX ly :=
  Nat.div_lt_iff_lt_mul (nHtx_pos ly)

theorem hWots_q_lt64 (ly : Nat) (ans : BitVec 256) :
    hWotsX144 ans / N_HTX ly < 2 ^ 64 := by
  have hX : hWotsX144 ans < 2 ^ 144 := (ans.extractLsb' 0 144).isLt
  have hN : 2 ^ 80 ≤ N_HTX ly := by
    rcases ly with _ | _ | _ | _ | k <;> (simp only [N_HTX]; decide)
  apply Nat.div_lt_of_lt_mul
  have hmul : (2 : Nat) ^ 64 * 2 ^ 80 ≤ 2 ^ 64 * N_HTX ly := Nat.mul_le_mul_left _ hN
  have h144 : (2 : Nat) ^ 64 * 2 ^ 80 = 2 ^ 144 := by rw [← pow_add]
  omega

theorem hWots_ktLim_lt64 (ly : Nat) (hly : ly < 4) : K_HIT_144 * htCarryT ly < 2 ^ 64 := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

theorem hWots_carryT_bounds (ly : Nat) (hly : ly < 4) : 0 < htCarryT ly ∧ htCarryT ly < 2 ^ 64 := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

theorem hWots_maxCtr_lt (ly : Nat) (hly : ly < 4) : htMaxCtr ly < 2 ^ 24 := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

def hsGrindMemRange : List (Nat × Nat) := [(0x1000, 0x1008), (0x1040, 0x1060)]

theorem sg_writeHash_memEqHout (s : MachineState) (ans : BitVec 256) (h12 : s.getReg .x12 = ADDR_HOUT) :
    MemEqOutside [(0x1040, 0x1060)] s (writeHash s ans) := fun a ha => by
  have h0 := ha (0x1040, 0x1060) (List.mem_cons_self ..)
  exact writeHash_getMem_ne s ans a
    (by rw [h12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
    (by rw [h12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
    (by rw [h12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
    (by rw [h12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)

/-! ### `hs_grind_loop` Specification (`100..124`) -/

theorem hs_grind_loop_spec {image : Image} (hc : HtSignCode image)
    (ly tree lf targetT : Nat) (curL curR : Node) (sp192 : Word)
    (hly : ly < 4) (hlf : lf < 1024) (htgt : targetT < htCarryT ly)
    (hsp8 : sp192.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp192.toNat) (hspHi : sp192.toNat + 192 ≤ RODATA_LO) :
    ∀ (rem ctr : Nat),
      ctr + rem = htMaxCtr ly →
      ∀ (s : MachineState),
        s.pc = SG_PC_ht_sign + (if rem = 0 then 0x1ec#64 else 0x190#64) →
        RodataAt s →
        HWotsHbufTail s tree curL curR →
        s.getReg .x2 = sp192 →
        s.getReg .x8 = BitVec.ofNat 64 targetT →
        s.getReg .x9 = hWotsBaseHdr ly lf curL curR →
        s.getReg .x18 = BitVec.ofNat 64 ctr →
        s.getReg .x19 = BitVec.ofNat 64 (htMaxCtr ly) →
        s.getReg .x20 = BitVec.ofNat 64 ly →
        s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) →
        s.getMem (sp192 + 152#64) = BitVec.ofNat 64 (K_HIT_144 * htCarryT ly) →
        s.getMem (sp192 + 160#64) = BitVec.ofNat 64 (htCarryT ly) →
        SimRun image s
          (searchLoop (fun c => wireHWots ly tree lf c curL curR) (decodeHWotsTarget ly targetT) rem ctr)
          (2 + rem * 52)
          (fun t res c =>
            RegsPreserved hsGrindClob s t ∧
            MemEqOutside hsGrindMemRange s t ∧
            (match res with
             | none =>
               t.pc = SG_PC_ht_sign + 0x3c4#64 ∧
               t.getReg .x10 = BitVec.ofNat 64 ly
             | some (foundCtr, wdigs) =>
               t.pc = SG_PC_ht_sign + 0x1f4#64 ∧
               foundCtr < htMaxCtr ly ∧
               t.getReg .x18 = BitVec.ofNat 64 foundCtr ∧
               ∃ rk < N_HTX ly,
                 unrankWots ly rk = wdigs ∧
                 t.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64) ∧
                 t.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) ∧
            c.steps ≤ 2 + rem * 52 ∧
            c.cycles ≤ 2 + rem * (68 + ORACLE_QUERY_RISCV_CYCLES)) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_ht_sign
  have hmaxLt : htMaxCtr ly < 2 ^ 24 := hWots_maxCtr_lt ly hly
  have hktLt : K_HIT_144 * htCarryT ly < 2 ^ 64 := hWots_ktLim_lt64 ly hly
  obtain ⟨hTpos, hTLt⟩ := hWots_carryT_bounds ly hly
  have hTne0 : BitVec.ofNat 64 (htCarryT ly) ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hTLt, show (0#64 : Word).toNat = 0 from rfl] at this; omega
  have hspOff : ∀ off : Nat, off ≤ 160 → (sp192 + BitVec.ofNat 64 off).toNat = sp192.toNat + off := fun off ho => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmetaOff : ∀ off : Nat, off ≤ 88 → off % 8 = 0 →
      (DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off).toNat = RODATA_LO + 128 * ly + off :=
    fun off ho _ => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
  intro rem
  induction rem with
  | zero =>
    intro ctr hsum s hpc _ _ _ _ _ _ _ h20 _ _ _
    simp only [↓reduceIte, Nat.zero_mul, Nat.add_zero] at hpc ⊢
    have hstF := symRun_reloc hsGrindFailSym hsIndepGrindFail (CodeAt.sub hc.hs 123 1 (by decide)) s hpc (by trivial)
    set s1 := hsGrindFailSym.res.st.toState s (hsGrindFailSym.res.pc.eval s + ((base + 0x1ec#64) - 0x1000#64))
    have hs1pc : s1.pc = base + 0x1f0#64 := by
      rw [SymState.toState_pc]; dsimp only [hsGrindFailSym.res, E.eval]
      exact bv_reloc_off base 0x1ec#64 0x1004#64 0x1f0#64 (by decide)
    have hj := Steps.of_j (by rw [CodeAt.fetch_at hc.hs 124 0x1d40006f#32 rfl s1 (by rw [hs1pc])]; rfl)
    have hs1pr : RegsPreserved [.x10] s s1 := regsPreserved_of_sym hsPresGrindFail s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsMemGrindFail s _
    refine (SimRun.of_steps_val none (hstF.trans hj)).conseq (by dsimp only [hsGrindFailSym.res]; omega) ?_
    rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
    refine ⟨?_, ?_, ⟨?_, ?_⟩, by dsimp only [hsGrindFailSym.res]; omega, by dsimp only [hsGrindFailSym.res]; omega⟩
    · intro r hr; rw [MachineState.getReg_setPC]; exact hs1pr r (by revert hr; cases r <;> decide)
    · intro a _; rw [MachineState.getMem_setPC, hs1m]
    · dsimp only [MachineState.setPC]; rw [hs1pc]; decide
    · rw [MachineState.getReg_setPC, SymState.toState_getReg]
      dsimp only [hsGrindFailSym.res, RegFile.get, E.eval]; exact h20
  | succ rem' ih =>
    intro ctr hsum s hpc hro htail hsp h8 h9 h18 h19 h20 h27 hm152 hm160
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc
    have hctrLt : ctr < htMaxCtr ly := by omega
    have hctr24 : ctr < 2 ^ 24 := lt_trans hctrLt hmaxLt
    -- 1. Build HBUF[0] and ecall (`100..108`)
    have hstPre := symRun_reloc hsGrindPreSym hsIndepGrindPre (CodeAt.sub hc.hs 100 8 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, hsGrindPreSym.res, Oblig.holds, Addr.eval, E.eval])
    set s1 := hsGrindPreSym.res.st.toState s (hsGrindPreSym.res.pc.eval s + ((base + 0x190#64) - 0x1000#64))
    have hs1pc : s1.pc = base + 0x1b0#64 := by
      rw [SymState.toState_pc]; dsimp only [hsGrindPreSym.res, E.eval]
      exact bv_reloc_off base 0x190#64 0x1020#64 0x1b0#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s1 := regsPreserved_of_sym hsPresGrindPre s _
    have hs1m : MemEqOutside [(0x1000, 0x1008)] s s1 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsGrindPreSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      intro heq; have := congrArg BitVec.toNat heq; dsimp only [Addr.eval] at this; simp at this
      have h0 := ha (0x1000, 0x1008) (List.mem_cons_self ..); omega
    have hs1_5 : s1.getReg .x5 = 0#64 := by rw [SymState.toState_getReg]; rfl
    have hs1_10 : s1.getReg .x10 = ADDR_HBUF := by rw [SymState.toState_getReg]; rfl
    have hs1_11 : s1.getReg .x11 = 64#64 := by rw [SymState.toState_getReg]; rfl
    have hs1_12 : s1.getReg .x12 = ADDR_HOUT := by rw [SymState.toState_getReg]; rfl
    have hf_ec : fetch image s1 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at hc.hs 108 0x00000073#32 rfl s1 (by rw [hs1pc]), decode_ecall]
    have hv_ec : hashArgumentsValid s1 = true :=
      hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 hs1_10 hs1_11 hs1_12 le_rfl (by decide) (by decide) (by decide) (by decide)
    have hq_ec : hashInput s1 = wireHWots ly tree lf ctr curL curR := by
      unfold wireHWots
      apply hashInput_eq_mkQuery s1 ADDR_HBUF 1 le_rfl _ hs1_10 hs1_11 (by decide) (by decide)
      intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 from by decide, SymState.toState_getMem]
        dsimp only [hsGrindPreSym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte]
        dsimp only [E.eval, BinOp.eval]
        rw [show (24#64 : Word).toNat % 64 = 24 from rfl, h9, h18]
        exact hWotsBaseHdr_or_ctr ly lf ctr curL curR hly hlf hctr24
      · exact (hs1m (ADDR_HBUF + 8#64) (by intro r hr; simp at hr; subst hr; right; decide)).trans htail.1
      · exact (hs1m (ADDR_HBUF + 16#64) (by intro r hr; simp at hr; subst hr; right; decide)).trans htail.2.1
      · exact (hs1m (ADDR_HBUF + 24#64) (by intro r hr; simp at hr; subst hr; right; decide)).trans htail.2.2.1
      · exact (hs1m (ADDR_HBUF + 32#64) (by intro r hr; simp at hr; subst hr; right; decide)).trans htail.2.2.2.1
      · exact (hs1m (ADDR_HBUF + 40#64) (by intro r hr; simp at hr; subst hr; right; decide)).trans htail.2.2.2.2.1
      · exact (hs1m (ADDR_HBUF + 48#64) (by intro r hr; simp at hr; subst hr; right; decide)).trans htail.2.2.2.2.2.1
      · exact (hs1m (ADDR_HBUF + 56#64) (by intro r hr; simp at hr; subst hr; right; decide)).trans htail.2.2.2.2.2.2
    have hhash := SimRun.steps_then hstPre (SimRun.of_hash hf_ec hs1_5 hv_ec hq_ec)
    -- Unfold `searchLoop` with matching `match` auxiliary def
    let stepCont : BitVec 256 → OracleComp HashSpec (Option (Nat × WotsDigits)) := fun ans =>
      match decodeHWotsTarget ly targetT ans with
      | some v => pure (some (ctr, v))
      | none => searchLoop (fun c => wireHWots ly tree lf c curL curR) (decodeHWotsTarget ly targetT) rem' (ctr + 1)
    have hstepEq : searchLoop (fun c => wireHWots ly tree lf c curL curR) (decodeHWotsTarget ly targetT) (rem' + 1) ctr =
        (hQuery (wireHWots ly tree lf ctr curL curR) >>= stepCont) := by
      simp only [searchLoop, stepCont]; congr 1; funext ans; cases decodeHWotsTarget ly targetT ans <;> rfl
    rw [hstepEq]
    have hbind := hhash.bind
      (ideal₂ := stepCont)
      (m₂ := 45 + rem' * 52)
      (P₂ := fun _ _ _ t res c2 =>
        RegsPreserved hsGrindClob s t ∧
        MemEqOutside hsGrindMemRange s t ∧
        (match res with
         | none => t.pc = base + 0x3c4#64 ∧ t.getReg .x10 = BitVec.ofNat 64 ly
         | some (foundCtr, wdigs) =>
           t.pc = base + 0x1f4#64 ∧ foundCtr < htMaxCtr ly ∧ t.getReg .x18 = BitVec.ofNat 64 foundCtr ∧
           ∃ rk < N_HTX ly, unrankWots ly rk = wdigs ∧
             t.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64) ∧ t.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) ∧
        c2.steps ≤ 45 + rem' * 52 ∧
        c2.cycles ≤ 60 + rem' * (68 + ORACLE_QUERY_RISCV_CYCLES))
      (fun s2 ans _ hP2 _ => by
        dsimp only [stepCont]
        obtain ⟨c2', ⟨hs2eq, _⟩, _, rfl⟩ := hP2
        subst hs2eq
        have hs2pc : (writeHash s1 ans).pc = base + 0x1b4#64 := by rw [writeHash_pc, hs1pc]; decide
        have hs2m_s : MemEqOutside hsGrindMemRange s (writeHash s1 ans) :=
          (hs1m.sgWeaken (by intro r hr; simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)).trans
            ((sg_writeHash_memEqHout s1 ans hs1_12).sgWeaken (by
              intro r hr; simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩))
        have hro2 : RodataAt (writeHash s1 ans) :=
          hro.of_memEqOutside hs2m_s (fun r hr => by
            simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> omega)
        have hmeta2 := hro2.htMeta ly hly
        obtain ⟨hw0, hw8, hw16, _⟩ := writeHash_getMem_words s1 ans
        rw [hs1_12] at hw0 hw8 hw16
        have hs2_12 : (writeHash s1 ans).getReg .x12 = ADDR_HOUT := by rw [writeHash_getReg]; exact hs1_12
        have hs2_27 : (writeHash s1 ans).getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) := by
          rw [writeHash_getReg, hs1pr .x27 (by simp), h27]
        -- 2. Load HOUT[0..16] & HT_META[ly].{N_lo, N_hi, M_barrett} (`109..114`), call `divmod_144_nhtx` (`115`)
        have hstLd := symRun_reloc hsGrindLdSym hsIndepGrindLd (CodeAt.sub hc.hs 109 6 (by decide)) (writeHash s1 ans) hs2pc
          (by dsimp only [Result.obligs, Oblig.all, hsGrindLdSym.res, Oblig.holds, Addr.eval, E.eval]
              rw [hs2_12, hs2_27]
              refine ⟨bgsAccessValid8 (by rw [hmetaOff 88 (by omega) rfl]; omega) (by rw [hmetaOff 88 (by omega) rfl]; omega),
                      bgsAccessValid8 (by rw [hmetaOff 80 (by omega) rfl]; omega) (by rw [hmetaOff 80 (by omega) rfl]; omega),
                      bgsAccessValid8 (by rw [hmetaOff 72 (by omega) rfl]; omega) (by rw [hmetaOff 72 (by omega) rfl]; omega),
                      by decide, by decide, by decide⟩)
        set s3 := hsGrindLdSym.res.st.toState (writeHash s1 ans)
          (hsGrindLdSym.res.pc.eval (writeHash s1 ans) + ((base + 0x1b4#64) - 0x1000#64))
        have hs3pc : s3.pc = base + 0x1cc#64 := by
          rw [SymState.toState_pc]; dsimp only [hsGrindLdSym.res, E.eval]
          exact bv_reloc_off base 0x1b4#64 0x1018#64 0x1cc#64 (by decide)
        have hs3pr2 : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15] (writeHash s1 ans) s3 :=
          regsPreserved_of_sym hsPresGrindLd _ _
        have hs3m2 : ∀ a, s3.getMem a = (writeHash s1 ans).getMem a := SymState.memEq_of_nil hsMemGrindLd _ _
        have hjal := sg_jal hc.hs 115 0xac5fe0ef#32 0x1feac4#21 rfl rfl s3 hs3pc
        set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x1feac4#21)
        have hs4pc : s4.pc = SG_PC_divmod_144_nhtx := by dsimp only [s4, MachineState.setPC]; rw [hs3pc]; decide
        have hs4_ra : s4.getReg .x1 = base + 0x1d0#64 := by
          dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs3pc]; decide
        obtain ⟨s5, kDm, cycDm, hkDm, hcycDm, hstDm, hs5pc, hs5_10, hs5_11, hs5_12, hs5pr4, hs5m4⟩ :=
          divmod144_spec hc.dm144 s4 hs4pc ly (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) (ans.extractLsb' 128 64)
            (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                  SymState.toState_getReg]; dsimp only [hsGrindLdSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs2_12, hw0])
            (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                  SymState.toState_getReg]; dsimp only [hsGrindLdSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hs2_12, hw8])
            (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                  SymState.toState_getReg]; dsimp only [hsGrindLdSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hs2_12, hw16])
            (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                  SymState.toState_getReg]; dsimp only [hsGrindLdSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
                rw [hs2_27]; exact hmeta2.2.2.2.2.2.2.2.2.2.1)
            (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                  SymState.toState_getReg]; dsimp only [hsGrindLdSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
                rw [hs2_27]; exact hmeta2.2.2.2.2.2.2.2.2.2.2.1)
            (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                  SymState.toState_getReg]; dsimp only [hsGrindLdSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
                rw [hs2_27]; exact hmeta2.2.2.2.2.2.2.2.2.2.2.2.1)
        have hXeq : (ans.extractLsb' 0 64).toNat + (ans.extractLsb' 64 64).toNat * 2 ^ 64 +
            ((ans.extractLsb' 128 64).toNat % 2 ^ 16) * 2 ^ 128 = hWotsX144 ans := (hWotsX144_eq_words ans).symm
        rw [hXeq] at hs5_10 hs5_11 hs5_12
        have hs5pc' : s5.pc = base + 0x1d0#64 := by rw [hs5pc, hs4_ra]; decide
        have hs5pr_s : RegsPreserved callerClob s s5 := by
          intro r hr
          have hne1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
          have hdm : r ∉ divmod144Clob := by revert hr; cases r <;> decide
          have hld : r ∉ [.x10, .x11, .x12, .x13, .x14, .x15] := by revert hr; cases r <;> decide
          have hpre : r ∉ [.x5, .x6, .x10, .x11, .x12] := by revert hr; cases r <;> decide
          rw [hs5pr4 r hdm]; dsimp only [s4]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm,
            hs3pr2 r hld, writeHash_getReg, hs1pr r hpre]
        have hs5m_s : MemEqOutside hsGrindMemRange s s5 := fun a ha => by
          rw [hs5m4 a]; dsimp only [s4]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs3m2 a, hs2m_s a ha]
        have hs5_2 : s5.getReg .x2 = sp192 := (hs5pr_s .x2 (by decide)).trans hsp
        have hs5_8 : s5.getReg .x8 = BitVec.ofNat 64 targetT := (hs5pr_s .x8 (by decide)).trans h8
        have hs5_m152 : s5.getMem (sp192 + 152#64) = BitVec.ofNat 64 (K_HIT_144 * htCarryT ly) :=
          (hs5m_s _ (fun r hr => by
            simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> (right; rw [hspOff 152 (by omega)]; omega))).trans hm152
        have hs5_m160 : s5.getMem (sp192 + 160#64) = BitVec.ofNat 64 (htCarryT ly) :=
          (hs5m_s _ (fun r hr => by
            simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> (right; rw [hspOff 160 (by omega)]; omega))).trans hm160
        -- 3. Check `Q < K_T_lim` (`116..117`)
        have hstC1 := symRun_reloc hsGrindChk1Sym hsIndepGrindChk1 (CodeAt.sub hc.hs 116 2 (by decide)) s5 hs5pc'
          (by dsimp only [Result.obligs, Oblig.all, hsGrindChk1Sym.res, Oblig.holds, Addr.eval, E.eval]
              rw [hs5_2]; exact bgsAccessValid8 (by rw [hspOff 152 (by omega)]; omega) (by rw [hspOff 152 (by omega)]; omega))
        set s6 := hsGrindChk1Sym.res.st.toState s5 (hsGrindChk1Sym.res.pc.eval s5 + ((base + 0x1d0#64) - 0x1000#64))
        have hs6pr5 : RegsPreserved [.x5] s5 s6 := regsPreserved_of_sym hsPresGrindChk1 s5 _
        have hs6m5 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil hsMemGrindChk1 s5 _
        have hQlt64 : hWotsX144 ans / N_HTX ly < 2 ^ 64 := hWots_q_lt64 ly ans
        -- Miss continuation from `pc = base + 0x1e4` (`hs_grind_next`)
        have hmissCont : ∀ (u : MachineState),
            u.pc = base + 0x1e4#64 →
            RegsPreserved callerClob s u →
            MemEqOutside hsGrindMemRange s u →
            SimRun image u
              (searchLoop (fun c => wireHWots ly tree lf c curL curR) (decodeHWotsTarget ly targetT) rem' (ctr + 1))
              (4 + rem' * 52)
              (fun t res c =>
                RegsPreserved hsGrindClob s t ∧
                MemEqOutside hsGrindMemRange s t ∧
                (match res with
                 | none => t.pc = base + 0x3c4#64 ∧ t.getReg .x10 = BitVec.ofNat 64 ly
                 | some (foundCtr, wdigs) =>
                   t.pc = base + 0x1f4#64 ∧ foundCtr < htMaxCtr ly ∧ t.getReg .x18 = BitVec.ofNat 64 foundCtr ∧
                   ∃ rk < N_HTX ly, unrankWots ly rk = wdigs ∧
                     t.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64) ∧ t.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) ∧
                c.steps ≤ 4 + rem' * 52 ∧
                c.cycles ≤ 4 + rem' * (68 + ORACLE_QUERY_RISCV_CYCLES)) := by
          intro u hupc hupr hum
          have hu18 : u.getReg .x18 = BitVec.ofNat 64 ctr := (hupr .x18 (by decide)).trans h18
          have hu19 : u.getReg .x19 = BitVec.ofNat 64 (htMaxCtr ly) := (hupr .x19 (by decide)).trans h19
          have hstN := symRun_reloc hsGrindNextSym hsIndepGrindNext (CodeAt.sub hc.hs 121 2 (by decide)) u hupc (by trivial)
          set u1 := hsGrindNextSym.res.st.toState u (hsGrindNextSym.res.pc.eval u + ((base + 0x1e4#64) - 0x1000#64))
          have hu1pr : RegsPreserved [.x18] u u1 := regsPreserved_of_sym hsPresGrindNext u _
          have hu1m : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil hsMemGrindNext u _
          have hu1pr_s : RegsPreserved hsGrindClob s u1 :=
            (hupr.sgWeaken (by decide)).sgComp (hu1pr.sgWeaken (by decide))
          have hu1m_s : MemEqOutside hsGrindMemRange s u1 := fun a ha => (hu1m a).trans (hum a ha)
          have hctr1_bv : BitVec.ofNat 64 ctr + 1#64 = BitVec.ofNat 64 (ctr + 1) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hu1_18 : u1.getReg .x18 = BitVec.ofNat 64 (ctr + 1) := by
            rw [SymState.toState_getReg]; dsimp only [hsGrindNextSym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hu18, hctr1_bv]
          have hu1pc : u1.pc = base + (if rem' = 0 then 0x1ec#64 else 0x190#64) := by
            rw [SymState.toState_pc]; dsimp only [hsGrindNextSym.res]
            by_cases hr0 : rem' = 0
            · rw [if_pos hr0, sgEval_ite_false (by
                dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hu18, hu19, hctr1_bv]
                simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : ctr + 1 < 2 ^ 64),
                  bv_ofNat_toNat_of_lt (by omega : htMaxCtr ly < 2 ^ 64)]; omega)]
              dsimp only [E.eval]; exact bv_reloc_off base 0x1e4#64 0x1008#64 0x1ec#64 (by decide)
            · rw [if_neg hr0, sgEval_ite_true (by
                dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hu18, hu19, hctr1_bv]
                simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : ctr + 1 < 2 ^ 64),
                  bv_ofNat_toNat_of_lt (by omega : htMaxCtr ly < 2 ^ 64)]; omega)]
              dsimp only [E.eval]; exact bv_reloc_off base 0x1e4#64 0x0fac#64 0x190#64 (by decide)
          have houtTail : ∀ off : Nat, 8 ≤ off → off ≤ 56 →
              ∀ r ∈ hsGrindMemRange, (ADDR_HBUF + BitVec.ofNat 64 off).toNat < r.1 ∨ r.2 ≤ (ADDR_HBUF + BitVec.ofNat 64 off).toNat :=
            fun off h1 h2 r hr => by
              simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_HBUF]; omega)
          have hrec := ih (ctr + 1) (by omega) u1 hu1pc
            (hro.of_memEqOutside hu1m_s (fun r hr => by
              simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega))
            ⟨(hu1m_s _ (houtTail 8 (by omega) (by omega))).trans htail.1,
             (hu1m_s _ (houtTail 16 (by omega) (by omega))).trans htail.2.1,
             (hu1m_s _ (houtTail 24 (by omega) (by omega))).trans htail.2.2.1,
             (hu1m_s _ (houtTail 32 (by omega) (by omega))).trans htail.2.2.2.1,
             (hu1m_s _ (houtTail 40 (by omega) (by omega))).trans htail.2.2.2.2.1,
             (hu1m_s _ (houtTail 48 (by omega) (by omega))).trans htail.2.2.2.2.2.1,
             (hu1m_s _ (houtTail 56 (by omega) (by omega))).trans htail.2.2.2.2.2.2⟩
            ((hu1pr_s .x2 (by decide)).trans hsp) ((hu1pr_s .x8 (by decide)).trans h8)
            ((hu1pr_s .x9 (by decide)).trans h9) hu1_18 ((hu1pr_s .x19 (by decide)).trans h19)
            ((hu1pr_s .x20 (by decide)).trans h20) ((hu1pr_s .x27 (by decide)).trans h27)
            ((hu1m_s _ (fun r hr => by
              simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl <;> (right; rw [hspOff 152 (by omega)]; omega))).trans hm152)
            ((hu1m_s _ (fun r hr => by
              simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl <;> (right; rw [hspOff 160 (by omega)]; omega))).trans hm160)
          exact (SimRun.steps_then hstN hrec).conseq (by dsimp only [hsGrindNextSym.res]; omega) (by
            rintro t res c ⟨c', ⟨htpr, htm, htmatch, hst', hcyc'⟩, _, rfl⟩ _
            exact ⟨hu1pr_s.sgComp htpr, hu1m_s.trans htm, htmatch,
              by dsimp only [ExecCost.add, hsGrindNextSym.res] at *; omega,
              by dsimp only [ExecCost.add, hsGrindNextSym.res] at *; omega⟩)
        -- Split on `Q < K_HIT_144 * htCarryT ly`
        by_cases hQlt : hWotsX144 ans / N_HTX ly < K_HIT_144 * htCarryT ly
        · have hXlt : hWotsX144 ans < K_HIT_144 * htCarryT ly * N_HTX ly := (hWots_q_lt_iff ly _).mp hQlt
          have hs6pc : s6.pc = base + 0x1d8#64 := by
            rw [SymState.toState_pc]; dsimp only [hsGrindChk1Sym.res]
            rw [sgEval_ite_false (by
              dsimp only [CmpOp.eval, E.eval, Addr.eval, BinOp.eval]
              rw [hs5_10, hs5_2, hs5_m152]
              simp [BitVec.ult, bv_ofNat_toNat_of_lt hQlt64, bv_ofNat_toNat_of_lt hktLt]; omega)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x1d0#64 0x1008#64 0x1d8#64 (by decide)
          -- 4. Check `Q % T_carry == targetT` (`118..120`)
          have hstC2 := symRun_reloc hsGrindChk2Sym hsIndepGrindChk2 (CodeAt.sub hc.hs 118 3 (by decide)) s6 hs6pc
            (by dsimp only [Result.obligs, Oblig.all, hsGrindChk2Sym.res, Oblig.holds, Addr.eval, E.eval]
                rw [hs6pr5 .x2 (by simp), hs5_2]
                exact bgsAccessValid8 (by rw [hspOff 160 (by omega)]; omega) (by rw [hspOff 160 (by omega)]; omega))
          set s7 := hsGrindChk2Sym.res.st.toState s6 (hsGrindChk2Sym.res.pc.eval s6 + ((base + 0x1d8#64) - 0x1000#64))
          have hs7pr6 : RegsPreserved [.x6, .x7] s6 s7 := regsPreserved_of_sym hsPresGrindChk2 s6 _
          have hs7m6 : ∀ a, s7.getMem a = s5.getMem a := fun a => (SymState.memEq_of_nil hsMemGrindChk2 s6 _ a).trans (hs6m5 a)
          have hrem_eq : rv64_remu (BitVec.ofNat 64 (hWotsX144 ans / N_HTX ly)) (BitVec.ofNat 64 (htCarryT ly)) =
              BitVec.ofNat 64 ((hWotsX144 ans / N_HTX ly) % htCarryT ly) := by
            apply BitVec.eq_of_toNat_eq
            rw [rv64_remu_toNat _ _ hTne0, bv_ofNat_toNat_of_lt hQlt64, bv_ofNat_toNat_of_lt hTLt,
              bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ hTpos) hTLt)]
          have hs7pr_s : RegsPreserved callerClob s s7 :=
            hs5pr_s.sgComp ((hs6pr5.sgWeaken (by decide)).sgComp (hs7pr6.sgWeaken (by decide)))
          have hs7m_s : MemEqOutside hsGrindMemRange s s7 := fun a ha => (hs7m6 a).trans (hs5m_s a ha)
          by_cases hCeq : (hWotsX144 ans / N_HTX ly) % htCarryT ly = targetT
          · -- HIT!
            have hdec : decodeHWotsTarget ly targetT ans = some (unrankWots ly (hWotsX144 ans % N_HTX ly)) := by
              unfold decodeHWotsTarget decodeHWotsCarry; simp [hXlt, hCeq]
            rw [hdec]
            have hs7pc : s7.pc = base + 0x1f4#64 := by
              rw [SymState.toState_pc]; dsimp only [hsGrindChk2Sym.res]
              rw [sgEval_ite_true (by
                dsimp only [CmpOp.eval, E.eval, Addr.eval, BinOp.eval]
                rw [hs6pr5 .x10 (by simp), hs5_10, hs6pr5 .x2 (by simp), hs5_2, hs6m5, hs5_m160,
                  hs6pr5 .x8 (by simp), hs5_8, hrem_eq, hCeq]; simp)]
              dsimp only [E.eval]; exact bv_reloc_off base 0x1d8#64 0x101c#64 0x1f4#64 (by decide)
            have hstHit := (((hstLd.trans hjal).trans hstDm).trans hstC1).trans hstC2
            refine (SimRun.of_steps_val (some (ctr, unrankWots ly (hWotsX144 ans % N_HTX ly))) hstHit).conseq
              (by dsimp only [hsGrindLdSym.res, hsGrindChk1Sym.res, hsGrindChk2Sym.res]; omega) ?_
            rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
            refine ⟨hs7pr_s.sgWeaken (by decide), hs7m_s,
              ⟨hs7pc, hctrLt, (hs7pr_s .x18 (by decide)).trans h18,
               hWotsX144 ans % N_HTX ly, Nat.mod_lt _ (nHtx_pos ly), rfl,
               (hs7pr6 .x11 (by simp)).trans ((hs6pr5 .x11 (by simp)).trans hs5_11),
               (hs7pr6 .x12 (by simp)).trans ((hs6pr5 .x12 (by simp)).trans hs5_12)⟩,
              by dsimp only [hsGrindLdSym.res, hsGrindChk1Sym.res, hsGrindChk2Sym.res]; omega,
              by dsimp only [hsGrindLdSym.res, hsGrindChk1Sym.res, hsGrindChk2Sym.res]; omega⟩
          · -- MISS on carry!
            have hdec : decodeHWotsTarget ly targetT ans = none := by
              unfold decodeHWotsTarget decodeHWotsCarry; simp [hXlt, hCeq]
            rw [hdec]
            have hneC : BitVec.ofNat 64 ((hWotsX144 ans / N_HTX ly) % htCarryT ly) ≠ BitVec.ofNat 64 targetT := by
              intro h; have := congrArg BitVec.toNat h
              rw [bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ hTpos) hTLt),
                  bv_ofNat_toNat_of_lt (lt_trans htgt hTLt)] at this; exact hCeq this
            have hs7pc : s7.pc = base + 0x1e4#64 := by
              rw [SymState.toState_pc]; dsimp only [hsGrindChk2Sym.res]
              rw [sgEval_ite_false (by
                dsimp only [CmpOp.eval, E.eval, Addr.eval, BinOp.eval]
                rw [hs6pr5 .x10 (by simp), hs5_10, hs6pr5 .x2 (by simp), hs5_2, hs6m5, hs5_m160,
                  hs6pr5 .x8 (by simp), hs5_8, hrem_eq]; simp [hneC])]
              dsimp only [E.eval]; exact bv_reloc_off base 0x1d8#64 0x100c#64 0x1e4#64 (by decide)
            have hrunM := SimRun.steps_then ((((hstLd.trans hjal).trans hstDm).trans hstC1).trans hstC2)
              (hmissCont s7 hs7pc hs7pr_s hs7m_s)
            exact hrunM.conseq (by dsimp only [hsGrindLdSym.res, hsGrindChk1Sym.res, hsGrindChk2Sym.res]; omega) (by
              rintro t res c ⟨c', ⟨htpr, htm, htmatch, hst', hcyc'⟩, _, rfl⟩ _
              exact ⟨htpr, htm, htmatch,
                by dsimp only [ExecCost.add, hsGrindLdSym.res, hsGrindChk1Sym.res, hsGrindChk2Sym.res] at *; omega,
                by dsimp only [ExecCost.add, hsGrindLdSym.res, hsGrindChk1Sym.res, hsGrindChk2Sym.res] at *; omega⟩)
        · -- MISS on `Q ≥ K_HIT_144 * htCarryT ly`!
          have hXge : ¬ hWotsX144 ans < K_HIT_144 * htCarryT ly * N_HTX ly := fun h => hQlt ((hWots_q_lt_iff ly _).mpr h)
          have hdec : decodeHWotsTarget ly targetT ans = none := by
            unfold decodeHWotsTarget decodeHWotsCarry; simp [hXge]
          rw [hdec]
          have hs6pc : s6.pc = base + 0x1e4#64 := by
            rw [SymState.toState_pc]; dsimp only [hsGrindChk1Sym.res]
            rw [sgEval_ite_true (by
              dsimp only [CmpOp.eval, E.eval, Addr.eval, BinOp.eval]
              rw [hs5_10, hs5_2, hs5_m152]
              simp [BitVec.ult, bv_ofNat_toNat_of_lt hQlt64, bv_ofNat_toNat_of_lt hktLt]; omega)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x1d0#64 0x1014#64 0x1e4#64 (by decide)
          have hs6pr_s : RegsPreserved callerClob s s6 := hs5pr_s.sgComp (hs6pr5.sgWeaken (by decide))
          have hs6m_s : MemEqOutside hsGrindMemRange s s6 := fun a ha => (hs6m5 a).trans (hs5m_s a ha)
          have hrunM := SimRun.steps_then (((hstLd.trans hjal).trans hstDm).trans hstC1)
            (hmissCont s6 hs6pc hs6pr_s hs6m_s)
          exact hrunM.conseq (by dsimp only [hsGrindLdSym.res, hsGrindChk1Sym.res]; omega) (by
            rintro t res c ⟨c', ⟨htpr, htm, htmatch, hst', hcyc'⟩, _, rfl⟩ _
            exact ⟨htpr, htm, htmatch,
              by dsimp only [ExecCost.add, hsGrindLdSym.res, hsGrindChk1Sym.res] at *; omega,
              by dsimp only [ExecCost.add, hsGrindLdSym.res, hsGrindChk1Sym.res] at *; omega⟩))
    apply hbind.conseq
    · dsimp only [hsGrindPreSym.res]; omega
    · rintro t res c ⟨_, ans, c1, c2, ⟨c1', ⟨_, rfl⟩, _, rfl⟩, _, ⟨htpr, htm, htmatch, hst2, hcyc2⟩, _, rfl⟩ _
      have hblks : (wireHWots ly tree lf ctr curL curR).blocks = 1 := blocks_wireHWots ..
      exact ⟨htpr, htm, htmatch,
        by dsimp only [ExecCost.add, hsGrindPreSym.res] at *; omega,
        by dsimp only [ExecCost.add, hsGrindPreSym.res] at *; rw [hblks, Nat.add_mul, Nat.one_mul] at *; omega⟩

/-! ### `hs_grind_hit` Store Counter + Unrank WOTS (`125..131`) -/

theorem hs_grind_hit_spec {image : Image} (hc : HtSignCode image)
    (ly foundCtr rk : Nat) (sp192 : Word)
    (hly : ly < 4) (hrk : rk < N_HTX ly)
    (hsp8 : sp192.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp192.toNat) (hspHi : sp192.toNat ≤ RODATA_LO)
    (s : MachineState)
    (hpc : s.pc = SG_PC_ht_sign + 0x1f4#64)
    (hro : RodataAt s)
    (hdpA : Dp0TableAt s ADDR_DP0_A 11 43 418)
    (hdpB : Dp0TableAt s ADDR_DP0_B 11 53 471)
    (hcum : CumATableAt s)
    (hsp : s.getReg .x2 = sp192)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 foundCtr)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly) :
    let wdigs := unrankWots ly rk
    ∃ st cyc t,
      Steps image s st cyc t ∧
      st ≤ 50020 ∧ cyc ≤ 50020 ∧
      t.pc = SG_PC_ht_sign + 0x210#64 ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(sp192.toNat - 112, sp192.toNat), (0x1070 + 8 * ly, 0x1070 + 8 * ly + 8), (0x1260, 0x1318)] s t ∧
      t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) = BitVec.ofNat 64 foundCtr ∧
      WotsDigsInMem t wdigs (htL ly) ∧
      t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly wdigs) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_ht_sign
  have hctrs_eq : (BitVec.ofNat 64 ly <<< 3) + 0x1070#64 = ADDR_CTRS + BitVec.ofNat 64 (8 * ly) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_CTRS, Nat.shiftLeft_eq]; omega
  have hctrs_n : (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)).toNat = 0x1070 + 8 * ly := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CTRS]; omega
  have hstPre := symRun_reloc hsHitPreSym hsIndepHitPre (CodeAt.sub hc.hs 125 6 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, hsHitPreSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sg_sh_3, h20, hctrs_eq]
        exact bgsAccessValid8 (by rw [hctrs_n]; omega) (by rw [hctrs_n]; omega))
  set s1 := hsHitPreSym.res.st.toState s (hsHitPreSym.res.pc.eval s + ((base + 0x1f4#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x20c#64 := by
    rw [SymState.toState_pc]; dsimp only [hsHitPreSym.res, E.eval]
    exact bv_reloc_off base 0x1f4#64 0x1018#64 0x20c#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x6, .x10] s s1 := regsPreserved_of_sym hsPresHitPre s _
  have hs1m : MemEqOutside [(0x1070 + 8 * ly, 0x1070 + 8 * ly + 8)] s s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsHitPreSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_3, h20, hctrs_eq]; intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hctrs_n] at h; omega)
  have hs1_ctr : s1.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) = BitVec.ofNat 64 foundCtr := by
    rw [SymState.toState_getMem]; dsimp only [hsHitPreSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_3, h20, hctrs_eq])]; exact h18
  have hjal := sg_jal hc.hs 131 0xf99fe0ef#32 0x1fef98#21 rfl rfl s1 hs1pc
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x1fef98#21)
  have hs2pc : s2.pc = SG_PC_unrank_wots_mitm := by dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide
  have hs2_ra : s2.getReg .x1 = base + 0x210#64 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]; decide
  have hs2m : MemEqOutside [(0x1070 + 8 * ly, 0x1070 + 8 * ly + 8)] s s2 := fun a ha => by
    dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hs1m a ha
  have hs2_2 : s2.getReg .x2 = sp192 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hs1pr .x2 (by simp), hsp]
  have hro2 : RodataAt s2 := hro.of_memEqOutside hs2m (fun r hr => by simp at hr; subst hr; omega)
  have hdpA2 : Dp0TableAt s2 ADDR_DP0_A 11 43 418 :=
    hdpA.of_memEqOutside hs2m (by decide) (by decide) (by simp [ADDR_DP0_A, MEMORY_BYTES])
      (fun r hr => by simp at hr; subst hr; right; simp [ADDR_DP0_A]; omega)
  have hdpB2 : Dp0TableAt s2 ADDR_DP0_B 11 53 471 :=
    hdpB.of_memEqOutside hs2m (by decide) (by decide) (by simp [ADDR_DP0_B, MEMORY_BYTES])
      (fun r hr => by simp at hr; subst hr; right; simp [ADDR_DP0_B]; omega)
  have hcum2 : CumATableAt s2 :=
    hcum.of_memEqOutside hs2m (fun r hr => by simp at hr; subst hr; right; omega)
  have hrk_lo : BitVec.ofNat 64 (rk % 2 ^ 64) = BitVec.ofNat 64 rk := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  obtain ⟨stU, cycU, t, hstU, hcycU, htpc, htpr2, htm2, htdigs, _, hts1i⟩ :=
    unrankWotsMitM_spec hc.uwm hc.dm128 ly rk hly hrk s2 hs2pc hro2 hdpA2 hdpB2 hcum2
      (by rw [hs2_2]; omega) (by rw [hs2_2]; omega) (by rw [hs2_2]; exact hsp8)
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            SymState.toState_getReg]; dsimp only [hsHitPreSym.res, RegFile.get, E.eval]; exact h20)
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hs1pr .x11 (by simp), h11, hrk_lo])
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hs1pr .x12 (by simp), h12])
  rw [hs2_2] at htm2
  have hstU_le : stU ≤ cycU := steps_le_cycles hstU
  refine ⟨_, _, t, (hstPre.trans hjal).trans hstU,
    by dsimp only [hsHitPreSym.res]; omega, by dsimp only [hsHitPreSym.res]; omega,
    by rw [htpc, hs2_ra]; decide, ?_, ?_, ?_, htdigs, hts1i⟩
  · intro r hr
    have hne1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
    have h1 : r ∉ [.x5, .x6, .x10] := by revert hr; cases r <;> decide
    rw [htpr2 r hr]; dsimp only [s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm, hs1pr r h1]
  · exact (hs2m.sgWeaken (by intro r hr; simp at hr; subst hr
                             exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩)).trans
      (htm2.sgWeaken (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                         rcases hr with rfl | rfl
                         · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                         · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, le_rfl⟩))
  · rw [htm2 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                               rcases hr with rfl | rfl <;> (left; rw [hctrs_n]; omega))]
    dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hs1_ctr

end ShrincsGolfCandidate.M167_2832.Machine.SgHtSignGrind
