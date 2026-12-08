import ShrincsGolfCandidate.Bgs4.Machine.VerTree
import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
import ShrincsGolfCandidate.Bgs4.Machine.UnrankWots
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
import ShrincsGolfCandidate.Bgs4.Machine.SigCodec

/-!
# Wave 9B (`S = 2,888 B`) `verify` hypertree loop building blocks (`VerHtLoopPre.lean`)

Covers `_start` words `270..357` (`0x1438..0x1594`) building blocks:
- `NarrAtVerPost38` / `NarrSigFrom` / `HtInvFrom` / `HtInv` (carrying `WotsDpTableAt 0 s ∧ WotsDpTableAt 1 s`
  and accounting for early `auth[3][8]` = `NARR[180]` reconstruction before `BgsVerify`).
- `htPre_spec`: words `271..321` (`H_wots` query preparation).
- `carrySplice_arith` and `htCarrySplice_spec`: words `325..340` (`auth[l][0]` carry splice & canonical
  check using `HT_PARAMS[l] + 96` directly, while saving `s6 = rankLo, s7 = rankHi` for `wots_unrank`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.VerHtLoopPre

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.UnrankWots
open ShrincsGolfCandidate.Bgs4.Machine.VerTree
open ShrincsGolfCandidate.Bgs4.Machine.SigCodec

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Bit / list helpers -/

theorem RegsPreserved.trans_same {c : List Reg} {s t u : MachineState}
    (h₁ : RegsPreserved c s t) (h₂ : RegsPreserved c t u) :
    RegsPreserved c s u := fun r hr => (h₂ r hr).trans (h₁ r hr)

theorem MemEqOutside.mono {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r₁ s t)
    (hsub : ∀ rng₁ ∈ r₁, ∃ rng₂ ∈ r₂, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2) :
    MemEqOutside r₂ s t := by
  intro a ha
  apply h a
  intro rng₁ hrng₁
  obtain ⟨rng₂, hrng₂, hlo, hhi⟩ := hsub rng₁ hrng₁
  have := ha rng₂ hrng₂
  omega

theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

theorem bv_ofNat_slt_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) :=
  bv_ofNat_slt (lt_trans ha (by decide)) (lt_trans hb (by decide))

theorem bv_and_two_pow_sub_one {remPos hl : Nat} (hrem : remPos < 2 ^ 37) (hhl : hl ≤ 16) :
    (BitVec.ofNat 64 remPos &&& ((1#64 <<< hl) + 0xffffffffffffffff#64)) =
      BitVec.ofNat 64 (remPos % 2 ^ hl) := by
  have hpow : 1 ≤ 2 ^ hl := Nat.one_le_pow hl 2 (by decide)
  have hpow_lt : 2 ^ hl < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hmask : (1#64 <<< hl) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2 ^ hl - 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_shl, Nat.one_mul]
    have h1 := bv_ofNat_add_neg1 (n := 2 ^ hl - 1) (by omega)
    rwa [Nat.sub_add_cancel hpow] at h1
  rw [hmask]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (lt_trans hrem (by decide)),
      bv_ofNat_toNat_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by omega)) hpow_lt)]

/-- Low part of the `H_wots` header word: `4 | l << 8 | leaf << 12 | ctr << 24`. -/
theorem pack_hwots_w0_lo (l leaf ctrL : Nat) (hl : l < 16) (hlf : leaf < 4096) (hc : ctrL < 2 ^ 24) :
    (((4#64 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) |||
        (BitVec.ofNat 64 ctrL <<< 24)) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (leaf % 4096) * 2 ^ 12 + (ctrL % 2 ^ 24) * 2 ^ 24) := by
  rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl]
  rw [bv_or_shift_eq_add (by decide : 4 < 2 ^ 8) (by decide) (by omega)]
  have ha2 : 4 + l * 2 ^ 8 < 2 ^ 12 := by omega
  rw [bv_or_shift_eq_add ha2 (by decide) (by omega)]
  have ha3 : 4 + l * 2 ^ 8 + leaf * 2 ^ 12 < 2 ^ 24 := by omega
  have hb3 : ctrL * 2 ^ 24 < 2 ^ 64 := by
    calc ctrL * 2 ^ 24 ≤ (2 ^ 24 - 1) * 2 ^ 24 := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hc)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  rw [show TAG_H_WOTS = 4 by rfl, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hc]

theorem or_rot (x a b c d : Word) :
    ((((x ||| a) ||| b) ||| c) ||| d) = ((((a ||| b) ||| c) ||| d) ||| x) := by
  ac_rfl

/-- Merged `H_wots` header word `w0 = ((nhi(left) | nhi(right) << 1) << 48) | 4 | l << 8 | leaf << 12 |
    ctr << 24` (`hwots_child_to_hbuf` + `ori t0, t3, 4`). -/
theorem pack_hwots_w0 (l leaf ctrL : Nat) (left right : Node) (hl : l < 16) (hlf : leaf < 4096)
    (hc : ctrL < 2 ^ 24) :
    (((((BitVec.ofNat 64 (nodeHiBit left) ||| (BitVec.ofNat 64 (nodeHiBit right) <<< 1)) <<< 48) ||| 4#64) |||
        (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) ||| (BitVec.ofNat 64 ctrL <<< 24) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (leaf % 4096) * 2 ^ 12 + (ctrL % 2 ^ 24) * 2 ^ 24 +
        nodeHiBit left * 2 ^ 48 + nodeHiBit right * 2 ^ 49) := by
  have hb0 : nodeHiBit left < 2 := by unfold nodeHiBit; split <;> decide
  have hb1 : nodeHiBit right < 2 := by unfold nodeHiBit; split <;> decide
  rw [or_rot, pack_hwots_w0_lo l leaf ctrL hl hlf hc,
    bv_or_shift_eq_add (a := nodeHiBit left) (b := nodeHiBit right) (k := 1) (by omega) (by decide) (by omega)]
  have hA : TAG_H_WOTS + l % 16 * 2 ^ 8 + leaf % 4096 * 2 ^ 12 + ctrL % 2 ^ 24 * 2 ^ 24 < 2 ^ 48 := by
    rw [show TAG_H_WOTS = 4 by rfl, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hc]; omega
  have hX : (nodeHiBit left + nodeHiBit right * 2 ^ 1) * 2 ^ 48 < 2 ^ 64 := by omega
  rw [bv_or_shift_eq_add hA (by decide) hX]
  congr 1
  ring

/-! ### `NARR` ↔ reconstructed HT chains / auth path -/

/-- Chain `i` of `reconstructWotsChains l v (htStep1Of p l) (htOthersOf p l)` is `NARR[chainIdxNat …]`. -/
theorem narr_reconstruct (p : ParsedSig) {l : Nat} (hl : l < 4) (v : WotsDigits) (i : Nat) (hi : i < htL l) :
    (reconstructWotsChains l v (htStep1Of p l) (htOthersOf p l)).getD i 0 =
      narrNodeOf p (chainIdxNat l (13 + htOthBase l) (step1Idx l v) i) := by
  have hsi : step1Idx l v < htL l := step1Idx_lt l v
  have hlen : (htOthersOf p l).length = htL l - 1 := length_htOthersOf p l
  set si := step1Idx l v with hsidef
  set o := htOthersOf p l with hodef
  have htk : (o.take si).length = si := by simp [List.length_take]; omega
  unfold reconstructWotsChains insertAt
  rw [← hsidef]
  unfold chainIdxNat
  by_cases hlt : i < si
  · rw [if_neg (by omega), if_neg (by omega), Nat.sub_zero]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem?_take,
      if_pos hlt, ← List.getD_eq_getElem?_getD]
    rw [show 13 + htOthBase l + i = narrHtOther l i from rfl, narrNodeOf_htOther p hl (by omega)]
  · by_cases heq : i = si
    · subst heq
      rw [if_pos rfl]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), htk, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      rw [show 8 + l = narrStep1Ht l from rfl, narrNodeOf_step1Ht p hl]
    · have hgt : si < i := by omega
      rw [if_neg heq, if_pos hgt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), htk]
      rw [show i - si = (i - si - 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop,
        ← List.getD_eq_getElem?_getD]
      rw [show 13 + htOthBase l + i - 1 = narrHtOther l (i - 1) by unfold narrHtOther; omega,
        narrNodeOf_htOther p hl (by omega)]
      congr 1; omega

theorem narr_reconstruct_getElem (p : ParsedSig) {l : Nat} (hl : l < 4) (v : WotsDigits) (i : Nat)
    (hi : i < (reconstructWotsChains l v (htStep1Of p l) (htOthersOf p l)).length) :
    (reconstructWotsChains l v (htStep1Of p l) (htOthersOf p l))[i] =
      narrNodeOf p (chainIdxNat l (13 + htOthBase l) (step1Idx l v) i) := by
  have hL : (reconstructWotsChains l v (htStep1Of p l) (htOthersOf p l)).length = htL l :=
    length_reconstructWotsChains l v _ (length_htOthersOf p l)
  rw [← narr_reconstruct p hl v i (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]

theorem narr_htAuth_getElem (p : ParsedSig) {l : Nat} (hl : l < 4) (i : Nat)
    (hi : i < (htAuthOf p l).length) :
    (htAuthOf p l)[i] = narrNodeOf p (141 + htAuthBase l + i) := by
  have hL : (htAuthOf p l).length = htHeight l := length_htAuthOf p l
  rw [show 141 + htAuthBase l + i = narrHtAuth l i from rfl, narrNodeOf_htAuth p hl (by omega),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-! ### `_start` HT-loop blocks -/


/-! ### `_start` HT-loop blocks (`verifyTopCode[270..357)`) -/

abbrev TP (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)

def vrBlkHtInit   : List (BitVec 32) := (verifyTopCode.drop 270).take 1
def vrBlkHtAddr   : List (BitVec 32) := (verifyTopCode.drop 271).take 12
def vrBlkHtHdrA   : List (BitVec 32) := (verifyTopCode.drop 283).take 19
def vrBlkHtCtr    : List (BitVec 32) := (verifyTopCode.drop 302).take 6
def vrBlkHtHdrB   : List (BitVec 32) := (verifyTopCode.drop 308).take 13
def vrBlkHtDw     : List (BitVec 32) := (verifyTopCode.drop 322).take 1
def vrBlkHtChk    : List (BitVec 32) := (verifyTopCode.drop 324).take 1
def vrBlkHtCarryA : List (BitVec 32) := (verifyTopCode.drop 325).take 4
def vrBlkHtCarryB : List (BitVec 32) := (verifyTopCode.drop 330).take 5
def vrBlkHtCarryC : List (BitVec 32) := (verifyTopCode.drop 335).take 5
def vrBlkHtUnrPre : List (BitVec 32) := (verifyTopCode.drop 341).take 3
def vrBlkHtPreA   : List (BitVec 32) := (verifyTopCode.drop 345).take 3
def vrBlkHtPreB   : List (BitVec 32) := (verifyTopCode.drop 348).take 4
def vrBlkHtPost   : List (BitVec 32) := (verifyTopCode.drop 353).take 4

shrincs_block vrSymHtInit   := symRun {} vrBlkHtInit   0x1000#64 4
shrincs_block vrSymHtAddr   := symRun {} vrBlkHtAddr   0x1000#64 16
shrincs_block vrSymHtHdrA   := symRun {} vrBlkHtHdrA   0x1000#64 24
shrincs_block vrSymHtCtr    := symRun {} vrBlkHtCtr    0x1000#64 8
shrincs_block vrSymHtHdrB   := symRun {} vrBlkHtHdrB   0x1000#64 16
shrincs_block vrSymHtDw     := symRun {} vrBlkHtDw     0x1000#64 4
shrincs_block vrSymHtChk    := symRun {} vrBlkHtChk    0x1000#64 4
shrincs_block vrSymHtCarryA := symRun {} vrBlkHtCarryA 0x1000#64 8
shrincs_block vrSymHtCarryB := symRun {} vrBlkHtCarryB 0x1000#64 10
shrincs_block vrSymHtCarryC := symRun {} vrBlkHtCarryC 0x1000#64 10
shrincs_block vrSymHtUnrPre := symRun {} vrBlkHtUnrPre 0x1000#64 6
shrincs_block vrSymHtPreA   := symRun {} vrBlkHtPreA   0x1000#64 6
shrincs_block vrSymHtPreB   := symRun {} vrBlkHtPreB   0x1000#64 8
shrincs_block vrSymHtPost   := symRun {} vrBlkHtPost   0x1000#64 8

theorem vrIndepHtInit   : allPcIndep vrBlkHtInit   = true := rfl
theorem vrIndepHtAddr   : allPcIndep vrBlkHtAddr   = true := rfl
theorem vrIndepHtHdrA   : allPcIndep vrBlkHtHdrA   = true := rfl
theorem vrIndepHtCtr    : allPcIndep vrBlkHtCtr    = true := rfl
theorem vrIndepHtHdrB   : allPcIndep vrBlkHtHdrB   = true := rfl
theorem vrIndepHtDw     : allPcIndep vrBlkHtDw     = true := rfl
theorem vrIndepHtChk    : allPcIndep vrBlkHtChk    = true := rfl
theorem vrIndepHtCarryA : allPcIndep vrBlkHtCarryA = true := rfl
theorem vrIndepHtCarryB : allPcIndep vrBlkHtCarryB = true := rfl
theorem vrIndepHtCarryC : allPcIndep vrBlkHtCarryC = true := rfl
theorem vrIndepHtUnrPre : allPcIndep vrBlkHtUnrPre = true := rfl
theorem vrIndepHtPreA   : allPcIndep vrBlkHtPreA   = true := rfl
theorem vrIndepHtPreB   : allPcIndep vrBlkHtPreB   = true := rfl
theorem vrIndepHtPost   : allPcIndep vrBlkHtPost   = true := rfl

theorem vrPresHtInit   : regFilePreserved [.x3] vrSymHtInit.res.st.regs = true := rfl
theorem vrPresHtAddr   : regFilePreserved [.x5, .x6, .x8, .x18, .x19, .x20, .x21, .x26]
    vrSymHtAddr.res.st.regs = true := rfl
theorem vrPresHtHdrA   : regFilePreserved [.x5, .x6, .x7, .x28] vrSymHtHdrA.res.st.regs = true := rfl
theorem vrPresHtCtr    : regFilePreserved [.x5, .x7] vrSymHtCtr.res.st.regs = true := rfl
theorem vrPresHtHdrB   : regFilePreserved [.x5, .x10, .x11, .x12, .x28] vrSymHtHdrB.res.st.regs = true := rfl
theorem vrPresHtDw     : regFilePreserved [.x10] vrSymHtDw.res.st.regs = true := rfl
theorem vrPresHtChk    : regFilePreserved [] vrSymHtChk.res.st.regs = true := rfl
theorem vrPresHtCarryA : regFilePreserved [.x10, .x22, .x23, .x30] vrSymHtCarryA.res.st.regs = true := rfl
theorem vrPresHtCarryB : regFilePreserved [.x7, .x28] vrSymHtCarryB.res.st.regs = true := rfl
theorem vrPresHtCarryC : regFilePreserved [.x10, .x15, .x16, .x28, .x29] vrSymHtCarryC.res.st.regs = true := rfl
theorem vrPresHtUnrPre : regFilePreserved [.x10, .x11, .x12] vrSymHtUnrPre.res.st.regs = true := rfl
theorem vrPresHtPreA   : regFilePreserved [.x5] vrSymHtPreA.res.st.regs = true := rfl
theorem vrPresHtPreB   : regFilePreserved [.x9, .x24, .x25] vrSymHtPreB.res.st.regs = true := rfl
theorem vrPresHtPost   : regFilePreserved [.x3, .x4, .x5] vrSymHtPost.res.st.regs = true := rfl

theorem vrMemNilHtInit   : vrSymHtInit.res.st.mem   = [] := rfl
theorem vrMemNilHtAddr   : vrSymHtAddr.res.st.mem   = [] := rfl
theorem vrMemNilHtCtr    : vrSymHtCtr.res.st.mem    = [] := rfl
theorem vrMemNilHtDw     : vrSymHtDw.res.st.mem     = [] := rfl
theorem vrMemNilHtChk    : vrSymHtChk.res.st.mem    = [] := rfl
theorem vrMemNilHtCarryA : vrSymHtCarryA.res.st.mem = [] := rfl
theorem vrMemNilHtCarryB : vrSymHtCarryB.res.st.mem = [] := rfl
theorem vrMemNilHtCarryC : vrSymHtCarryC.res.st.mem = [] := rfl
theorem vrMemNilHtUnrPre : vrSymHtUnrPre.res.st.mem = [] := rfl
theorem vrMemNilHtPreB   : vrSymHtPreB.res.st.mem   = [] := rfl
theorem vrMemNilHtPost   : vrSymHtPost.res.st.mem   = [] := rfl

theorem vrCallChc : ∀ s : MachineState, s.pc = TP 323 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 324)).setPC AutoLayout.VR_PC_check_hwots_carry) :=
  Steps.of_jal_ra_code codeAt_verifyTop 323 _ _ rfl rfl _ _ rfl (by decide)

theorem vrCallRsn : ∀ s : MachineState, s.pc = TP 329 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 330)).setPC AutoLayout.VR_PC_read_sig_node) :=
  Steps.of_jal_ra_code codeAt_verifyTop 329 _ _ rfl rfl _ _ rfl (by decide)

theorem vrCallWsn : ∀ s : MachineState, s.pc = TP 340 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 341)).setPC AutoLayout.VR_PC_write_sig_node) :=
  Steps.of_jal_ra_code codeAt_verifyTop 340 _ _ rfl rfl _ _ rfl (by decide)

theorem vrCallUnr : ∀ s : MachineState, s.pc = TP 344 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 345)).setPC AutoLayout.VR_PC_wots_unrank) :=
  Steps.of_jal_ra_code codeAt_verifyTop 344 _ _ rfl rfl _ _ rfl (by decide)

-- Tail7: word 352 is `jal ra, verify_tail` (`0x414010ef`); the call lands at `VR_PC_verify_tail = 0x2994`
-- (the parent's called `ht_ver_tree`), with the same return address `TP 353 = 0x1584`.
theorem vrCallVt : ∀ s : MachineState, s.pc = TP 352 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 353)).setPC AutoLayout.VR_PC_verify_tail) :=
  Steps.of_jal_ra_code codeAt_verifyTop 352 _ _ rfl rfl _ _ rfl (by decide)

/-! ### Hypertree-phase memory invariant -/

/-- `unpack_sig`'s HT counters at `CTRS[l + 1] = ADDR_CTRS + 8 (l + 1)`. -/
def CtrsHtAt (p : ParsedSig) (s : MachineState) : Prop :=
  ∀ l : Fin D_LAYERS, s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) = BitVec.ofNat 64 (p.ctrsHt l)

/-- Post-`auth[3][8]`-reconstruction verify-side `NARR[i]` layout: slot `180` (`auth[3][8]`) holds
    plain `NarrAt s 180 w` (already reconstructed before `BgsVerify`), while slots `144, 153, 162, 172`
    hold carried `(lo0, lo1_part, sq)` until spliced by layer `l`. -/
def NarrAtVerPost38 (s : MachineState) (i : Nat) (w : Node) : Prop :=
  if i = 180 then NarrAt s 180 w else NarrAtVer s i w

/-- Verify-side `NARR` invariant at layer `l` (after early `auth[3][8]` reconstruction). -/
def NarrSigFrom (l : Nat) (s : MachineState) (p : ParsedSig) : Prop :=
  ∀ i < N_NARR, (∀ l' < l, i ≠ 141 + htAuthBase l') → NarrAtVerPost38 s i (narrNodeOf p i)

/-- Memory invariant of the hypertree phase from layer `l` onward (including both MitM WOTS DP tables). -/
def HtInvFrom (l : Nat) (p : ParsedSig) (s : MachineState) : Prop :=
  NarrSigFrom l s p ∧ HtParamsTableAt s ∧ CtrsHtAt p s ∧ WotsDpTableAt 0 s ∧ WotsDpTableAt 1 s

/-- Initial HT-phase invariant (at `l = 0`, after early `auth[3][8]` reconstruction and `wots_build_dp 0/1`). -/
def HtInv (p : ParsedSig) (s : MachineState) : Prop :=
  NarrSigFrom 0 s p ∧ HtParamsTableAt s ∧ CtrsHtAt p s ∧ WotsDpTableAt 0 s ∧ WotsDpTableAt 1 s

/-- Ranges avoiding `CTRS[1..5)`, `HT_PARAMS`, `NARR`, and `WOTS_DP[0..1]`. -/
def HtSafe (ranges : List (Nat × Nat)) : Prop :=
  ∀ rng ∈ ranges,
    (rng.2 ≤ 0x1358 ∨ 0x1378 ≤ rng.1) ∧
    (rng.2 ≤ 0x2c00 ∨ 0x2e00 ≤ rng.1) ∧
    (rng.2 ≤ 0x3000 ∨ 0x46a0 ≤ rng.1) ∧
    (rng.2 ≤ 0x40000 ∨ 0x5d000 ≤ rng.1)

private theorem htParams_word_toNat (l k : Nat) (hl : l < 4) (hk : k < 128) :
    (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k).toNat = 0x2c00 + 128 * l + k := by
  rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add, bv_ofNat_add,
    bv_ofNat_toNat_small (by omega)]

theorem htParams_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (hpar : HtParamsTableAt s) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x2c00 ∨ 0x2e00 ≤ rng.1) : HtParamsTableAt t := by
  intro l hl
  have hw : ∀ k, k < 128 → t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k) =
      s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k) := fun k hk =>
    hm _ (fun rng hrng => by
      have := hs rng hrng
      rw [htParams_word_toNat l k hl hk]; omega)
  have hw0 : t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) =
      s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) := by
    have h0 := hw 0 (by decide)
    rwa [BitVec.add_zero] at h0
  have hpl := hpar l hl
  simp only at hpl ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hpl
  exact ⟨hw0.trans h0, (hw 8 (by decide)).trans h1, (hw 16 (by decide)).trans h2,
    (hw 24 (by decide)).trans h3, (hw 32 (by decide)).trans h4, (hw 40 (by decide)).trans h5,
    (hw 48 (by decide)).trans h6, (hw 56 (by decide)).trans h7,
    (hw 64 (by decide)).trans h8, (hw 72 (by decide)).trans h9, (hw 80 (by decide)).trans h10,
    (hw 88 (by decide)).trans h11, (hw 96 (by decide)).trans h12,
    (hw 104 (by decide)).trans h13, (hw 112 (by decide)).trans h14, (hw 120 (by decide)).trans h15⟩

theorem ctrsHt_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {p : ParsedSig}
    (hctr : CtrsHtAt p s) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1358 ∨ 0x1378 ≤ rng.1) : CtrsHtAt p t := by
  intro l
  have hl : l.val < 4 := l.isLt
  rw [hm (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) (fun rng hrng => by
    have := hs rng hrng
    rw [bv_ofNat_toNat_small (by omega)]; omega)]
  exact hctr l

theorem NarrAtVer.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {i : Nat} {w : Node}
    (hi : i < N_NARR) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x3000 ∨ 0x46a0 ≤ rng.1) (h : NarrAtVer s i w) : NarrAtVer t i w := by
  have hget : ∀ k, k < 32 → t.getMem (narrW i k) = s.getMem (narrW i k) := fun k hk =>
    hm (narrW i k) (fun rng hrng => by
      have := hs rng hrng
      rw [narrW_toNat hi hk]; unfold N_NARR at hi; omega)
  unfold NarrAtVer at h ⊢
  cases hc : narrCarryLayer i <;> simp only [hc] at h ⊢
  · split_ifs at h ⊢
    · exact ⟨(hget 0 (by decide)).trans h.1, (hget 8 (by decide)).trans h.2.1, (hget 16 (by decide)).trans h.2.2⟩
    · exact NarrAt.of_memEqOutside hi hm hs h
  · exact ⟨(hget 0 (by decide)).trans h.1, (hget 8 (by decide)).trans h.2.1, (hget 16 (by decide)).trans h.2.2⟩

theorem NarrAtVerPost38.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {i : Nat} {w : Node}
    (hi : i < N_NARR) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x3000 ∨ 0x46a0 ≤ rng.1) (h : NarrAtVerPost38 s i w) :
    NarrAtVerPost38 t i w := by
  unfold NarrAtVerPost38 at h ⊢
  split_ifs at h ⊢ with h180
  · subst h180; exact NarrAt.of_memEqOutside hi hm hs h
  · exact NarrAtVer.of_memEqOutside hi hm hs h

theorem NarrSigFrom.of_memEqOutside {ranges : List (Nat × Nat)} {l : Nat} {s t : MachineState} {p : ParsedSig}
    (h : NarrSigFrom l s p) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x3000 ∨ 0x46a0 ≤ rng.1) : NarrSigFrom l t p :=
  fun i hi hne => NarrAtVerPost38.of_memEqOutside hi hm hs (h i hi hne)

theorem HtInvFrom.of_memEqOutside {ranges : List (Nat × Nat)} {l : Nat} {p : ParsedSig} {s t : MachineState}
    (h : HtInvFrom l p s) (hm : MemEqOutside ranges s t) (hs : HtSafe ranges) : HtInvFrom l p t :=
  ⟨NarrSigFrom.of_memEqOutside h.1 hm (fun rng hrng => (hs rng hrng).2.2.1),
   htParams_of_memEqOutside h.2.1 hm (fun rng hrng => (hs rng hrng).2.1),
   ctrsHt_of_memEqOutside h.2.2.1 hm (fun rng hrng => (hs rng hrng).1),
   h.2.2.2.1.of_memEqOutside hm (fun rng hrng => by
     have := (hs rng hrng).2.2.2; simp only [wotsGrpDpBase, wotsGrpEnd, ite_true]; omega),
   h.2.2.2.2.of_memEqOutside hm (fun rng hrng => by
     have := (hs rng hrng).2.2.2
     simp only [wotsGrpDpBase, wotsGrpEnd, show (1 = 0) = False from by decide, ite_false]; omega)⟩

theorem HtInvFrom.of_memEq {l : Nat} {p : ParsedSig} {s t : MachineState}
    (h : HtInvFrom l p s) (hm : ∀ a, t.getMem a = s.getMem a) : HtInvFrom l p t :=
  h.of_memEqOutside (ranges := []) (fun a _ => hm a) (by intro _ hc; cases hc)

theorem HtInv.of_memEqOutside {ranges : List (Nat × Nat)} {p : ParsedSig} {s t : MachineState}
    (h : HtInv p s) (hm : MemEqOutside ranges s t) (hs : HtSafe ranges) : HtInv p t :=
  HtInvFrom.of_memEqOutside h hm hs

theorem HtInv.of_memEq {p : ParsedSig} {s t : MachineState}
    (h : HtInv p s) (hm : ∀ a, t.getMem a = s.getMem a) : HtInv p t :=
  h.of_memEqOutside (ranges := []) (fun a _ => hm a) (by intro _ hc; cases hc)

theorem HtInv.toFrom0 {p : ParsedSig} {s : MachineState} (h : HtInv p s) : HtInvFrom 0 p s := h

theorem htSafe_hbuf : HtSafe [(0x1000, 0x1040)] := by unfold HtSafe; decide
theorem htSafe_hout : HtSafe [(0x1200, 0x1220)] := by unfold HtSafe; decide
theorem htSafe_preA : HtSafe [(0x1380, 0x1388)] := by unfold HtSafe; decide
theorem htSafe_vt {sp : Word} (hsp : 0x5d000 + 32 ≤ sp.toNat) : HtSafe (htVerTreeMem sp) := by
  unfold HtSafe htVerTreeMem
  intro rng hrng
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem htPre_spec (p : ParsedSig) (l remPos : Nat) (cur : Node × Node) (s : MachineState)
    (hl : l < 4) (hlD : l < D_LAYERS) (hrem : remPos < 2 ^ 37) (hctrB : p.ctrsHt ⟨l, hlD⟩ < 2 ^ 24)
    (hpc : s.pc = TP 271)
    (hs3 : s.getReg .x3 = BitVec.ofNat 64 l) (hs4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hC : ChildAt s cur) (hinv : HtInvFrom l p s) :
    ∃ s4 : MachineState, Steps verifyImage s 50 50 s4 ∧
      s4.pc = TP 321 ∧
      hashInput s4 = wireHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (p.ctrsHt ⟨l, hlD⟩)
        cur.1 cur.2 ∧
      hashArgumentsValid s4 = true ∧ s4.getReg .x5 = 0#64 ∧ s4.getReg .x12 = ADDR_HOUT ∧
      s4.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) ∧
      s4.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
      s4.getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
      s4.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
      s4.getReg .x21 = BitVec.ofNat 64 (13 + htOthBase l) ∧
      s4.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x10, .x11, .x12, .x18, .x19, .x20, .x21, .x26, .x28] s s4 ∧
      MemEqOutside [(0x1000, 0x1040)] s s4 := by
  have hsubAddr : CodeAt verifyImage (TP 271) vrBlkHtAddr :=
    CodeAt.sub codeAt_verifyTop 271 12 (by rw [verifyTopCode_len]; decide)
  have hsubHdrA : CodeAt verifyImage (TP 283) vrBlkHtHdrA :=
    CodeAt.sub codeAt_verifyTop 283 19 (by rw [verifyTopCode_len]; decide)
  have hsubCtr : CodeAt verifyImage (TP 302) vrBlkHtCtr :=
    CodeAt.sub codeAt_verifyTop 302 6 (by rw [verifyTopCode_len]; decide)
  have hsubHdrB : CodeAt verifyImage (TP 308) vrBlkHtHdrB :=
    CodeAt.sub codeAt_verifyTop 308 13 (by rw [verifyTopCode_len]; decide)
  have hpar := hinv.2.1 l hl
  simp only at hpar
  obtain ⟨hp0, _, _, _, _, _, _, _, _, hp72, _, hp104⟩ := hpar
  have hsh7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have haddr : BitVec.ofNat 64 l <<< 7 + 11264#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    interval_cases l <;> decide
  have haddr72 : BitVec.ofNat 64 l <<< 7 + 11336#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 72#64 := by
    interval_cases l <;> decide
  have haddr104 : BitVec.ofNat 64 l <<< 7 + 11368#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 104#64 := by
    interval_cases l <;> decide
  have hcaddr : (BitVec.ofNat 64 l + 1#64) <<< 3 + 4944#64 = BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) := by
    interval_cases l <;> decide
  have hhl_le : htHeight l ≤ 10 := by interval_cases l <;> decide
  have hmod : (BitVec.ofNat 64 (htHeight l)).toNat % 64 = htHeight l := by
    rw [bv_ofNat_toNat_small (by omega)]; omega
  -- 1. HtAddr [251..262]
  have hoblA : vrSymHtAddr.res.obligs s := by
    simp only [Result.obligs, vrSymHtAddr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3, hsh7]
    interval_cases l <;> decide
  have hst1 : Steps verifyImage s 12 12 _ := symRun_reloc vrSymHtAddr vrIndepHtAddr hsubAddr s hpc hoblA
  set s1 := vrSymHtAddr.res.st.toState s (vrSymHtAddr.res.pc.eval s + (TP 271 - 0x1000#64)) with hs1d
  have hpc1 : s1.pc = TP 283 := by
    simp only [hs1d, SymState.toState_pc, vrSymHtAddr.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x5, .x6, .x8, .x18, .x19, .x20, .x21, .x26] s s1 :=
    SymState.regsPreserved vrPresHtAddr s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilHtAddr s _
  have hs1_26 : s1.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    simp only [hs1d, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh7,
      haddr]
  have hs1_19 : s1.getReg .x19 = BitVec.ofNat 64 (htHeight l) := by
    simp only [hs1d, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh7,
      haddr, hp0]
  have hs1_21 : s1.getReg .x21 = BitVec.ofNat 64 (13 + htOthBase l) := by
    simp only [hs1d, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh7,
      haddr72, hp72]
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) := by
    simp only [hs1d, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh7,
      haddr104, hp104]
  have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) := by
    simp only [hs1d, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hs4, hsh7,
      haddr, hp0, hmod]
    exact bv_and_two_pow_sub_one hrem (by omega)
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
    simp only [hs1d, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hs4, hsh7,
      haddr, hp0, hmod]
    exact bv_ofNat_shr (lt_trans hrem (by decide))
  -- 2. HtHdrA [263..281] (`hwots_child_to_hbuf`): lo128 of CHILD[0], CHILD[1] → HBUF[16..48), zero
  --    HBUF[48..64), `t3 = (nhi0 | nhi1 << 1) << 48`, tree → HBUF[8]
  have hst2 : Steps verifyImage s1 19 19 _ := symRun_reloc vrSymHtHdrA vrIndepHtHdrA hsubHdrA s1 hpc1 trivial
  set s2 := vrSymHtHdrA.res.st.toState s1 (vrSymHtHdrA.res.pc.eval s1 + (TP 283 - 0x1000#64)) with hs2d
  have hpc2 : s2.pc = TP 302 := by
    simp only [hs2d, SymState.toState_pc, vrSymHtHdrA.res, E.eval]; decide
  have hregs2 : RegsPreserved [.x5, .x6, .x7, .x28] s1 s2 := SymState.regsPreserved vrPresHtHdrA s1 _
  obtain ⟨hC0, hC8, hC16, hC32, hC40, hC48⟩ := hC
  have hs2_28 : s2.getReg .x28 =
      (BitVec.ofNat 64 (nodeHiBit cur.1) ||| (BitVec.ofNat 64 (nodeHiBit cur.2) <<< 1)) <<< 48 := by
    have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
    have hsh48 : (48#64 : Word).toNat % 64 = 48 := rfl
    simp only [hs2d, SymState.toState_getReg, vrSymHtHdrA.res, RegFile.get, E.eval, BinOp.eval, hsh1, hsh48,
      hmem1]
    rw [show (10832#64 : Word) = ADDR_CHILD + 16#64 from rfl, show (10864#64 : Word) = ADDR_CHILD + 48#64 from rfl,
      hC16, hC48]
  have hs2_6 : s2.getReg .x6 = 0x1000#64 := by simp [hs2d, vrSymHtHdrA.res, RegFile.get, E.eval]
  have hm2 : ∀ a : Word, s2.getMem a = memEval s1 vrSymHtHdrA.res.st.mem a := fun a =>
    SymState.toState_getMem _ _ _ a
  -- 3. HtCtr [282..287]: t2 = CTRS[l + 1]
  have hoblC : vrSymHtCtr.res.obligs s2 := by
    have hs2_3 : s2.getReg .x3 = BitVec.ofNat 64 l := by
      rw [hregs2 .x3 (by decide), hregs1 .x3 (by decide), hs3]
    simp only [Result.obligs, vrSymHtCtr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs2_3, hsh3]
    interval_cases l <;> decide
  have hst3 : Steps verifyImage s2 6 6 _ := symRun_reloc vrSymHtCtr vrIndepHtCtr hsubCtr s2 hpc2 hoblC
  set s3 := vrSymHtCtr.res.st.toState s2 (vrSymHtCtr.res.pc.eval s2 + (TP 302 - 0x1000#64)) with hs3d
  have hpc3 : s3.pc = TP 308 := by
    simp only [hs3d, SymState.toState_pc, vrSymHtCtr.res, E.eval]; decide
  have hregs3 : RegsPreserved [.x5, .x7] s2 s3 := SymState.regsPreserved vrPresHtCtr s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil vrMemNilHtCtr s2 _
  have hs3_7 : s3.getReg .x7 = BitVec.ofNat 64 (p.ctrsHt ⟨l, hlD⟩) := by
    have hs2_3 : s2.getReg .x3 = BitVec.ofNat 64 l := by
      rw [hregs2 .x3 (by decide), hregs1 .x3 (by decide), hs3]
    have hc := hinv.2.2.1 ⟨l, hlD⟩
    simp only at hc
    have hm2c : s2.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) =
        s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) := by
      rw [hm2]
      have hne : ∀ kv ∈ vrSymHtHdrA.res.st.mem, BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) ≠ kv.1.eval s1 := by
        intro kv hkv
        simp only [vrSymHtHdrA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [Addr.eval]; interval_cases l <;> decide)
      rw [memEval_eq_of_ne s1 _ _ hne, hmem1]
    simp only [hs3d, SymState.toState_getReg, vrSymHtCtr.res, RegFile.get, E.eval, BinOp.eval, hs2_3, hsh3,
      hcaddr, hm2c, hc]
  -- 4. HtHdrB [288..300]: w0 → HBUF[0], a0 = HBUF, a1 = 64, a2 = HOUT
  have hs3_6 : s3.getReg .x6 = 0x1000#64 := by rw [hregs3 .x6 (by decide), hs2_6]
  have hoblB : vrSymHtHdrB.res.obligs s3 := by
    simp only [Result.obligs, vrSymHtHdrB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_6]
    decide
  have hst4 : Steps verifyImage s3 13 13 _ := symRun_reloc vrSymHtHdrB vrIndepHtHdrB hsubHdrB s3 hpc3 hoblB
  set s4 := vrSymHtHdrB.res.st.toState s3 (vrSymHtHdrB.res.pc.eval s3 + (TP 308 - 0x1000#64)) with hs4d
  have hpc4 : s4.pc = TP 321 := by
    simp only [hs4d, SymState.toState_pc, vrSymHtHdrB.res, E.eval]; decide
  have hregs4 : RegsPreserved [.x5, .x10, .x11, .x12, .x28] s3 s4 := SymState.regsPreserved vrPresHtHdrB s3 _
  have hs4_10 : s4.getReg .x10 = ADDR_HBUF := by simp [hs4d, vrSymHtHdrB.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [hs4d, vrSymHtHdrB.res, RegFile.get, E.eval]
  have hs4_12 : s4.getReg .x12 = ADDR_HOUT := by simp [hs4d, vrSymHtHdrB.res, RegFile.get, E.eval, ADDR_HOUT]
  have hs4_5 : s4.getReg .x5 = 0#64 := by simp [hs4d, vrSymHtHdrB.res, RegFile.get, E.eval]
  have hregs_all : RegsPreserved [.x5, .x6, .x7, .x8, .x10, .x11, .x12, .x18, .x19, .x20, .x21, .x26, .x28] s s4 := by
    refine RegsPreserved.trans_same ?_ (hregs4.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs3.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs2.mono (by decide))
    exact hregs1.mono (by decide)
  have hm4 : ∀ a : Word, s4.getMem a = memEval s3 vrSymHtHdrB.res.st.mem a := fun a =>
    SymState.toState_getMem _ _ _ a
  have hmemB : MemEqOutside [(0x1000, 0x1040)] s s4 := by
    intro a ha
    have h1 := ha (0x1000, 0x1040) List.mem_cons_self
    have hne8 : ∀ kv ∈ vrSymHtHdrA.res.st.mem, a ≠ kv.1.eval s1 := by
      intro kv hkv heq
      simp only [vrSymHtHdrA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Addr.eval] at heq; rw [heq] at h1; revert h1; decide)
    have hne0 : ∀ kv ∈ vrSymHtHdrB.res.st.mem, a ≠ kv.1.eval s3 := by
      intro kv hkv heq
      simp only [vrSymHtHdrB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv
      simp only [Addr.eval, E.eval, hs3_6] at heq; rw [heq] at h1; revert h1; decide
    rw [hm4, memEval_eq_of_ne s3 _ _ hne0, hmem3, hm2, memEval_eq_of_ne s1 _ _ hne8, hmem1]
  have hs1_3 : s1.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs1 .x3 (by decide), hs3]
  have hs3_3 : s3.getReg .x3 = BitVec.ofNat 64 l := by
    rw [hregs3 .x3 (by decide), hregs2 .x3 (by decide), hs1_3]
  have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) := by
    rw [hregs3 .x20 (by decide), hregs2 .x20 (by decide), hs1_20]
  have hs1_18' : s1.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := hs1_18
  have hleaf_lt : remPos % 2 ^ htHeight l < 4096 :=
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (le_trans (Nat.pow_le_pow_right (by decide) hhl_le) (by decide))
  have hs3_28 : s3.getReg .x28 =
      (BitVec.ofNat 64 (nodeHiBit cur.1) ||| (BitVec.ofNat 64 (nodeHiBit cur.2) <<< 1)) <<< 48 := by
    rw [hregs3 .x28 (by decide), hs2_28]
  have hq : hashInput s4 = wireHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l)
      (p.ctrsHt ⟨l, hlD⟩) cur.1 cur.2 := by
    rw [hashInput_eq_mkQuery _ ADDR_HBUF 1 le_rfl hs4_10 hs4_11 (by decide) (by decide)]
    unfold wireHWots
    apply mkQuery_congr; intro j hj
    have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
    have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have hsh24 : (24#64 : Word).toNat % 64 = 24 := rfl
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide, hm4]
      simp only [vrSymHtHdrB.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3_6, BitVec.add_zero,
        ↓reduceIte, hs3_3, hs3_20, hs3_7, hs3_28, hsh8, hsh12, hsh24]
      exact pack_hwots_w0 l _ _ cur.1 cur.2 (by omega) hleaf_lt hctrB
    all_goals
      first
      | (rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide])
      | (rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide])
      | (rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide])
      | (rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide])
      | (rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide])
      | (rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide])
      | (rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide])
    all_goals
      rw [hm4]
      simp only [vrSymHtHdrB.res, memEval, Addr.eval, E.eval, hs3_6, BitVec.add_zero, BitVec.reduceEq,
        ↓reduceIte]
      rw [hmem3, hm2]
      simp only [vrSymHtHdrA.res, memEval, Addr.eval, E.eval, BitVec.reduceEq, ↓reduceIte, Nat.reduceEqDiff]
    · exact hs1_18'
    · rw [hmem1]; exact hC0
    · rw [hmem1]; exact hC8
    · rw [hmem1]; exact hC32
    · rw [hmem1]; exact hC40
  refine ⟨s4, Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4) rfl rfl, hpc4, hq,
    hashArgumentsValid_of _ ADDR_HBUF ADDR_HOUT 1 hs4_10 hs4_11 hs4_12 le_rfl (by decide) (by decide)
      (by decide) (by decide), hs4_5, hs4_12, ?_, ?_, ?_, ?_, ?_, ?_, hregs_all, hmemB⟩
  · rw [hregs4 .x8 (by decide), hregs3 .x8 (by decide), hregs2 .x8 (by decide), hs1_8]
  · rw [hregs4 .x18 (by decide), hregs3 .x18 (by decide), hregs2 .x18 (by decide), hs1_18]
  · rw [hregs4 .x19 (by decide), hregs3 .x19 (by decide), hregs2 .x19 (by decide), hs1_19]
  · rw [hregs4 .x20 (by decide), hs3_20]
  · rw [hregs4 .x21 (by decide), hregs3 .x21 (by decide), hregs2 .x21 (by decide), hs1_21]
  · rw [hregs4 .x26 (by decide), hregs3 .x26 (by decide), hregs2 .x26 (by decide), hs1_26]


/-! ### Carry-splice arithmetic & sub-proof (`_start` words `325..340`) -/

theorem carrySplice_arith (l : Nat) (hl : l < 4) (w : Node) (carry : Nat)
    (hw : InCarried l w) (hc : carry < htCarryT l) :
    let rb := htCarryRawBits l
    let lo0 := w.toNat % 2 ^ 64
    let lo1 := (w.toNat % 2 ^ rb) / 2 ^ 64
    let sq := w.toNat / 2 ^ rb
    let q := carry + htCarryT l * sq
    q < 2 ^ 64 ∧
    (q < htCarryMaxQ l →
      ∃ auth0 : Node, auth0Reconstruct l w carry = some auth0 ∧
        nodeLo0 auth0 = BitVec.ofNat 64 lo0 ∧
        nodeLo1 auth0 = BitVec.ofNat 64 lo1 ||| (BitVec.ofNat 64 q <<< (rb - 64)) ∧
        BitVec.ofNat 64 (nodeHiBit auth0) = 0#64) ∧
    (¬ q < htCarryMaxQ l → auth0Reconstruct l w carry = none) := by
  dsimp only
  have hsq : w.toNat / 2 ^ htCarryRawBits l < htCarrySqRadix l := hi_lt_of_inCarried hw
  have hq_lt64 : carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l) < 2 ^ 64 := by
    have h1 : htCarryT l ≤ 60000 := by interval_cases l <;> decide
    have h2 : htCarrySqRadix l ≤ 2000 := by interval_cases l <;> decide
    have h3 : carry < 60000 := lt_of_lt_of_le hc h1
    have h4 : w.toNat / 2 ^ htCarryRawBits l < 2000 := lt_of_lt_of_le hsq h2
    have : htCarryT l * (w.toNat / 2 ^ htCarryRawBits l) ≤ 60000 * 2000 := Nat.mul_le_mul h1 (Nat.le_of_lt h4)
    omega
  refine ⟨hq_lt64, ?_, ?_⟩
  · intro hq
    refine ⟨BitVec.ofNat 129 (w.toNat % 2 ^ htCarryRawBits l +
        (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l), ?_, ?_, ?_, ?_⟩
    · unfold auth0Reconstruct; dsimp only; rw [if_pos hq]
    · have hrb : htCarryRawBits l = 101 ∨ htCarryRawBits l = 107 := by interval_cases l <;> decide
      have hmq : htCarryMaxQ l * 2 ^ htCarryRawBits l = MERKLE_RADIX := htCarryMaxQ_mul l
      have hlo_lt : w.toNat % 2 ^ htCarryRawBits l < 2 ^ htCarryRawBits l := Nat.mod_lt _ (by positivity)
      have hval_lt : w.toNat % 2 ^ htCarryRawBits l +
          (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l < MERKLE_RADIX := by
        rw [← hmq]
        have : (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l +
            2 ^ htCarryRawBits l ≤ htCarryMaxQ l * 2 ^ htCarryRawBits l := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
        omega
      have hlt128 : w.toNat % 2 ^ htCarryRawBits l +
          (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l < 2 ^ 128 :=
        lt_trans hval_lt (by unfold MERKLE_RADIX; norm_num)
      apply BitVec.eq_of_toNat_eq
      rw [nodeLo0_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hlt128 (by norm_num)),
        BitVec.toNat_ofNat]
      rcases hrb with hrb | hrb <;> rw [hrb] <;> omega
    · have hrb : htCarryRawBits l = 101 ∨ htCarryRawBits l = 107 := by interval_cases l <;> decide
      have hmq : htCarryMaxQ l * 2 ^ htCarryRawBits l = MERKLE_RADIX := htCarryMaxQ_mul l
      have hlo_lt : w.toNat % 2 ^ htCarryRawBits l < 2 ^ htCarryRawBits l := Nat.mod_lt _ (by positivity)
      have hval_lt : w.toNat % 2 ^ htCarryRawBits l +
          (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l < MERKLE_RADIX := by
        rw [← hmq]
        have : (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l +
            2 ^ htCarryRawBits l ≤ htCarryMaxQ l * 2 ^ htCarryRawBits l := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
        omega
      have hlt128 : w.toNat % 2 ^ htCarryRawBits l +
          (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l < 2 ^ 128 :=
        lt_trans hval_lt (by unfold MERKLE_RADIX; norm_num)
      apply BitVec.eq_of_toNat_eq
      rw [nodeLo1_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hlt128 (by norm_num))]
      rcases hrb with hrb | hrb
      · rw [hrb] at hq hq_lt64 hmq hlo_lt hval_lt hlt128 ⊢
        have hq_lt27 : carry + htCarryT l * (w.toNat / 2 ^ 101) < 2 ^ 27 := by
          have : htCarryMaxQ l ≤ 2 ^ 27 := by
            interval_cases l <;> first | decide | (simp [htCarryRawBits] at hrb)
          omega
        rw [show 101 - 64 = 37 by decide]
        have hlo1_lt : (BitVec.ofNat 64 (w.toNat % 2 ^ 101 / 2 ^ 64)).toNat < 2 ^ 37 := by
          rw [BitVec.toNat_ofNat]; omega
        rw [bv_or_shl_toNat _ _ 37 (by decide) hlo1_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hq_lt64]
        omega
      · rw [hrb] at hq hq_lt64 hmq hlo_lt hval_lt hlt128 ⊢
        have hq_lt21 : carry + htCarryT l * (w.toNat / 2 ^ 107) < 2 ^ 21 := by
          have : htCarryMaxQ l ≤ 2 ^ 21 := by
            interval_cases l <;> first | decide | (simp [htCarryRawBits] at hrb)
          omega
        rw [show 107 - 64 = 43 by decide]
        have hlo1_lt : (BitVec.ofNat 64 (w.toNat % 2 ^ 107 / 2 ^ 64)).toNat < 2 ^ 43 := by
          rw [BitVec.toNat_ofNat]; omega
        rw [bv_or_shl_toNat _ _ 43 (by decide) hlo1_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hq_lt64]
        omega
    · have hmq : htCarryMaxQ l * 2 ^ htCarryRawBits l = MERKLE_RADIX := htCarryMaxQ_mul l
      have hlo_lt : w.toNat % 2 ^ htCarryRawBits l < 2 ^ htCarryRawBits l := Nat.mod_lt _ (by positivity)
      have hval_lt : w.toNat % 2 ^ htCarryRawBits l +
          (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l < MERKLE_RADIX := by
        rw [← hmq]
        have : (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l +
            2 ^ htCarryRawBits l ≤ htCarryMaxQ l * 2 ^ htCarryRawBits l := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
        omega
      have hlt128 : w.toNat % 2 ^ htCarryRawBits l +
          (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l < 2 ^ 128 :=
        lt_trans hval_lt (by unfold MERKLE_RADIX; norm_num)
      rw [nodeHiBit_eq_div, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hlt128 (by norm_num)),
        Nat.div_eq_of_lt hlt128]
  · intro hnq; unfold auth0Reconstruct; dsimp only; rw [if_neg hnq]

/-- Auth-0 carried slots are valid for `p` (satisfied by `withAuth38 p a38` whenever `Encodable p`). -/
def Auth0Carried (p : ParsedSig) : Prop :=
  ∀ l : Nat, (hl : l < 4) → InCarried l ((htAuthOf p l).getD 0 0)

theorem htAuthOf_head (p : ParsedSig) {l : Nat} (hl : l < 4) :
    (htAuthOf p l).getD 0 0 = p.merkle ⟨htAuthBase l, by interval_cases l <;> decide⟩ := by
  have hpos : 0 < (htAuthOf p l).length := by rw [length_htAuthOf p l]; interval_cases l <;> decide
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
  have h := narr_htAuth_getElem p hl 0 hpos
  rw [Nat.add_zero] at h
  have hn : narrNodeOf p (141 + htAuthBase l) = p.merkle ⟨htAuthBase l, by interval_cases l <;> decide⟩ := by
    interval_cases l <;> rfl
  exact h.trans hn

theorem auth0Carried_withAuth38 (p : ParsedSig) (hp : Encodable p) (a38 : Node) :
    Auth0Carried (withAuth38 p a38) := by
  intro l hl
  rw [htAuthOf_head (withAuth38 p a38) hl]
  have hne : htAuthBase l ≠ HMSG_CARRY_SLOT := by interval_cases l <;> decide
  have hmi := hp.2.2.2 ⟨htAuthBase l, by interval_cases l <;> decide⟩
  unfold withAuth38; dsimp only; rw [if_neg hne]
  interval_cases l <;> simpa [InMerkleSlot, htAuthBase, merkleCarryLayer] using hmi

theorem narr_nonCarried_htAuth {l i : Nat} (hl : l < 4) (hi1 : 1 ≤ i) (hi : i < htHeight l) :
    narrCarryLayer (141 + htAuthBase l + i) = none := by
  have hall : ∀ l < 4, ∀ i < htHeight l, 1 ≤ i → narrCarryLayer (141 + htAuthBase l + i) = none := by
    intro l' hl' i' hi' h1
    interval_cases l' <;> {
      simp only [htHeight, htAuthBase] at hi' ⊢
      interval_cases i' <;> decide
    }
  exact hall l hl i hi hi1

theorem narrAt_of_post38_htAuth {s : MachineState} {p : ParsedSig} {l i : Nat}
    (hl : l < 4) (hi1 : 1 ≤ i) (hi : i < htHeight l)
    (h : NarrAtVerPost38 s (141 + htAuthBase l + i) (narrNodeOf p (141 + htAuthBase l + i))) :
    NarrAt s (141 + htAuthBase l + i) (narrNodeOf p (141 + htAuthBase l + i)) := by
  unfold NarrAtVerPost38 at h
  by_cases h180 : 141 + htAuthBase l + i = 180
  · rw [if_pos h180] at h; simpa [h180] using h
  · rw [if_neg h180] at h
    unfold NarrAtVer at h
    rw [narr_nonCarried_htAuth hl hi1 hi, if_neg h180] at h
    exact h

theorem htAuthBase_ne_of_lt {l l' : Nat} (hl : l < 4) (hl' : l' < l) :
    141 + htAuthBase l ≠ 141 + htAuthBase l' := by
  interval_cases l <;> interval_cases l' <;> decide

theorem htAuth_slot_ne_prev {l l' i : Nat} (hl : l < 4) (hl' : l' < l) (hi : i < htHeight l) :
    141 + htAuthBase l + i ≠ 141 + htAuthBase l' := by
  interval_cases l <;> interval_cases l' <;> simp only [htAuthBase, htHeight] at hi ⊢ <;> omega

theorem htAuth_slot_ne_head {l i : Nat} (hi1 : 1 ≤ i) :
    141 + htAuthBase l + i ≠ 141 + htAuthBase l := by omega

theorem chain_slot_ne_auth {l l' i : Nat} (hl : l < 4) (hl' : l' < 4) (hi : i < htL l)
    {s1 : Nat} (hs1 : s1 < htL l) : chainIdxNat l (13 + htOthBase l) s1 i ≠ 141 + htAuthBase l' := by
  have hlt : chainIdxNat l (13 + htOthBase l) s1 i < 141 := by
    unfold chainIdxNat
    split_ifs
    · omega
    · interval_cases l <;> simp [htOthBase, htL] at hi hs1 ⊢ <;> omega
    · interval_cases l <;> simp [htOthBase, htL] at hi hs1 ⊢ <;> omega
  omega

theorem chain_slot_nonCarried {l i : Nat} (hl : l < 4) (hi : i < htL l)
    {s1 : Nat} (hs1 : s1 < htL l) :
    narrCarryLayer (chainIdxNat l (13 + htOthBase l) s1 i) = none := by
  have hlt : chainIdxNat l (13 + htOthBase l) s1 i < 141 := by
    unfold chainIdxNat
    split_ifs
    · omega
    · interval_cases l <;> simp [htOthBase, htL] at hi hs1 ⊢ <;> omega
    · interval_cases l <;> simp [htOthBase, htL] at hi hs1 ⊢ <;> omega
  unfold narrCarryLayer; rw [if_pos hlt]

theorem chain_slot_ne_180 {l i : Nat} (hl : l < 4) (hi : i < htL l)
    {s1 : Nat} (hs1 : s1 < htL l) : chainIdxNat l (13 + htOthBase l) s1 i ≠ 180 := by
  have hlt : chainIdxNat l (13 + htOthBase l) s1 i < 141 := by
    unfold chainIdxNat
    split_ifs
    · omega
    · interval_cases l <;> simp [htOthBase, htL] at hi hs1 ⊢ <;> omega
    · interval_cases l <;> simp [htOthBase, htL] at hi hs1 ⊢ <;> omega
  omega

def htCarrySpliceClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x14, .x15, .x16, .x22, .x23, .x28, .x29, .x30]

/-- Carry-splice sub-proof (`_start` words `325..340`): saves `s6 = a1 (rankLo), s7 = a3 (rankHi)`,
    splices `a2 (carry)` into `NARR[AB_l]`, and either branches to `VR_PC_ver_fail` (`17` steps / `20` cycles)
    when `auth0Reconstruct l w carry = none`, or reaches `TP 341` (`30` steps / `33` cycles) with
    `NarrAt t AB_l auth0`, `t.getReg .x22 = s.getReg .x11`, `t.getReg .x23 = s.getReg .x13`,
    and every other memory word unchanged. -/
theorem htCarrySplice_spec (l : Nat) (hl : l < 4) (w : Node) (carry : Nat)
    (hw : InCarried l w) (hc : carry < htCarryT l) (s : MachineState)
    (hpc : s.pc = TP 325)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 carry)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l))
    (h26 : s.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l))
    (hpar : HtParamsTableAt s)
    (hnav : NarrAtVerPost38 s (141 + htAuthBase l) w) :
    match auth0Reconstruct l w carry with
    | none =>
      ∃ t, Steps verifyImage s 17 20 t ∧ t.pc = AutoLayout.VR_PC_ver_fail ∧
        RegsPreserved htCarrySpliceClob s t ∧ (∀ a, t.getMem a = s.getMem a)
    | some auth0 =>
      ∃ t, Steps verifyImage s 30 33 t ∧ t.pc = TP 341 ∧
        NarrAt t (141 + htAuthBase l) auth0 ∧
        t.getReg .x22 = s.getReg .x11 ∧ t.getReg .x23 = s.getReg .x13 ∧
        RegsPreserved htCarrySpliceClob s t ∧
        (∀ a : Word, a ≠ narrW (141 + htAuthBase l) 0 → a ≠ narrW (141 + htAuthBase l) 8 →
          a ≠ narrW (141 + htAuthBase l) 16 → t.getMem a = s.getMem a) := by
  have hsubA : CodeAt verifyImage (TP 325) vrBlkHtCarryA :=
    CodeAt.sub codeAt_verifyTop 325 4 (by rw [verifyTopCode_len]; decide)
  have hsubB : CodeAt verifyImage (TP 330) vrBlkHtCarryB :=
    CodeAt.sub codeAt_verifyTop 330 5 (by rw [verifyTopCode_len]; decide)
  have hsubC : CodeAt verifyImage (TP 335) vrBlkHtCarryC :=
    CodeAt.sub codeAt_verifyTop 335 5 (by rw [verifyTopCode_len]; decide)
  have hab_lt : 141 + htAuthBase l < N_NARR := by interval_cases l <;> decide
  have hab_ne180 : 141 + htAuthBase l ≠ 180 := by interval_cases l <;> decide
  have hcl : narrCarryLayer (141 + htAuthBase l) = some l := by interval_cases l <;> decide
  unfold NarrAtVerPost38 at hnav; rw [if_neg hab_ne180] at hnav
  unfold NarrAtVer at hnav; rw [hcl] at hnav
  obtain ⟨hm0, hm8, hm16⟩ := hnav
  -- [325..328] s6 = a1, s7 = a3, t5 = a2 (carry), a0 = s0 (AB_l)
  have hstA : Steps verifyImage s 4 4 _ := symRun_reloc vrSymHtCarryA vrIndepHtCarryA hsubA s hpc trivial
  set s1 := vrSymHtCarryA.res.st.toState s (vrSymHtCarryA.res.pc.eval s + (TP 325 - 0x1000#64)) with hs1d
  have hpc1 : s1.pc = TP 329 := by simp only [hs1d, SymState.toState_pc, vrSymHtCarryA.res, E.eval]; decide
  have hrA : RegsPreserved [.x10, .x22, .x23, .x30] s s1 := SymState.regsPreserved vrPresHtCarryA s _
  have hmA : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilHtCarryA s _
  have hs1_22 : s1.getReg .x22 = s.getReg .x11 := by simp [hs1d, vrSymHtCarryA.res, RegFile.get, E.eval]
  have hs1_23 : s1.getReg .x23 = s.getReg .x13 := by simp [hs1d, vrSymHtCarryA.res, RegFile.get, E.eval]
  have hs1_30 : s1.getReg .x30 = BitVec.ofNat 64 carry := by
    simp only [hs1d, SymState.toState_getReg, vrSymHtCarryA.res, RegFile.get, E.eval, BinOp.eval, h12]
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (141 + htAuthBase l) := by
    simp only [hs1d, SymState.toState_getReg, vrSymHtCarryA.res, RegFile.get, E.eval, BinOp.eval, h8]
  -- [329] call read_sig_node
  have hstJ1 := vrCallRsn s1 hpc1
  set s2 := (s1.setReg .x1 (TP 330)).setPC AutoLayout.VR_PC_read_sig_node with hs2d
  have hm2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
    rw [hs2d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmA]
  obtain ⟨s3, hstRsn, hpc3, hs3_14, hs3_15, hs3_16, hm3, hrRsn⟩ :=
    readSigNode_spec codeAt_readSigNode_verify s2 rfl (141 + htAuthBase l) hab_lt
      (by rw [hs2d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_10])
  have hpc3' : s3.pc = TP 330 := by
    rw [hpc3, hs2d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
  have hm3s : ∀ a, s3.getMem a = s.getMem a := fun a => (hm3 a).trans (hm2 a)
  have hs3_14' : s3.getReg .x14 = BitVec.ofNat 64 (w.toNat % 2 ^ 64) := by rw [hs3_14, hm2, hm0]
  have hs3_15' : s3.getReg .x15 = BitVec.ofNat 64 ((w.toNat % 2 ^ htCarryRawBits l) / 2 ^ 64) := by
    rw [hs3_15, hm2, hm8]
  have hs3_16' : s3.getReg .x16 = BitVec.ofNat 64 (w.toNat / 2 ^ htCarryRawBits l) := by rw [hs3_16, hm2, hm16]
  have hr_s_s3 : RegsPreserved htCarrySpliceClob s s3 := by
    refine RegsPreserved.trans_same ?_ (hrRsn.mono (by decide))
    refine RegsPreserved.trans_same (hrA.mono (by decide)) ?_
    exact ((setReg_regsPreserved (clob := [.x1]) (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)).mono (by decide)
  have hs3_22 : s3.getReg .x22 = s.getReg .x11 := by
    rw [hrRsn .x22 (by decide), hs2d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_22]
  have hs3_23 : s3.getReg .x23 = s.getReg .x13 := by
    rw [hrRsn .x23 (by decide), hs2d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_23]
  have hs3_30 : s3.getReg .x30 = BitVec.ofNat 64 carry := by
    rw [hrRsn .x30 (by decide), hs2d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_30]
  have hs3_26 : s3.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    rw [hr_s_s3 .x26 (by decide), h26]
  have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) := by
    rw [hr_s_s3 .x8 (by decide), h8]
  -- [330..334] compute hi = carry + T_l * sq, load max_hi from +96(s10), bgeu ver_fail
  have hoblB : vrSymHtCarryB.res.obligs s3 := by
    simp only [Result.obligs, vrSymHtCarryB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_26]
    interval_cases l <;> decide
  have hstB : Steps verifyImage s3 5 8 _ := symRun_reloc vrSymHtCarryB vrIndepHtCarryB hsubB s3 hpc3' hoblB
  set s4 := vrSymHtCarryB.res.st.toState s3 (vrSymHtCarryB.res.pc.eval s3 + (TP 330 - 0x1000#64)) with hs4d
  have hrB : RegsPreserved [.x7, .x28] s3 s4 := SymState.regsPreserved vrPresHtCarryB s3 _
  have hmB : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil vrMemNilHtCarryB s3 _
  have hm4s : ∀ a, s4.getMem a = s.getMem a := fun a => (hmB a).trans (hm3s a)
  have hr_s_s4 : RegsPreserved htCarrySpliceClob s s4 :=
    RegsPreserved.trans_same hr_s_s3 (hrB.mono (by decide))
  have hparl := hpar l hl
  simp only at hparl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpMaxQ, _, hpT, hpRb⟩ := hparl
  have hmMaxQ : s3.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 96#64) = BitVec.ofNat 64 (htCarryMaxQ l) := by
    rw [hm3s]; exact hpMaxQ
  have hmT : s3.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 112#64) = BitVec.ofNat 64 (htCarryT l) := by
    rw [hm3s]; exact hpT
  have hmRb : s3.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 120#64) =
      BitVec.ofNat 64 (htCarryRawBits l - 64) := by rw [hm3s]; exact hpRb
  obtain ⟨hq_lt64, hSome, hNone⟩ := carrySplice_arith l hl w carry hw hc
  set sq := w.toNat / 2 ^ htCarryRawBits l
  set q := carry + htCarryT l * sq
  have hT_mul : BitVec.ofNat 64 (htCarryT l) * BitVec.ofNat 64 sq + BitVec.ofNat 64 carry =
      BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, q]
    have hTlt : htCarryT l < 2 ^ 64 := by interval_cases l <;> decide
    have hsqlt : sq < 2 ^ 64 := lt_trans (hi_lt_of_inCarried hw) (by interval_cases l <;> decide)
    have hclt : carry < 2 ^ 64 := lt_trans hc hTlt
    rw [Nat.mod_eq_of_lt hTlt, Nat.mod_eq_of_lt hsqlt, Nat.mod_eq_of_lt hclt]
    have hm_lt : htCarryT l * sq < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hm_lt, Nat.add_comm]
  have hmax_lt64 : htCarryMaxQ l < 2 ^ 64 := by interval_cases l <;> decide
  have hs4_28 : s4.getReg .x28 = BitVec.ofNat 64 q := by
    simp only [hs4d, SymState.toState_getReg, vrSymHtCarryB.res, RegFile.get, E.eval, BinOp.eval,
      hs3_26, hs3_16', hs3_30, hmT]
    exact hT_mul
  have hcmp : (BitVec.ofNat 64 q).ult (BitVec.ofNat 64 (htCarryMaxQ l)) = decide (q < htCarryMaxQ l) :=
    bv_ult_ofNat hq_lt64 hmax_lt64
  have hst_to_s4 : Steps verifyImage s 17 20 s4 :=
    Steps.of_eq (((hstA.trans hstJ1).trans hstRsn).trans hstB) rfl rfl
  by_cases hq : q < htCarryMaxQ l
  · obtain ⟨auth0, hrec, hlo0, hlo1, hhi0⟩ := hSome hq
    rw [hrec]
    have hpc4 : s4.pc = TP 335 := by
      simp only [hs4d, SymState.toState_pc, vrSymHtCarryB.res, E.eval, CmpOp.eval, BinOp.eval,
        hs3_26, hs3_16', hs3_30, hmT, hmMaxQ, hT_mul, hcmp, hq, decide_true,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      decide
    -- [335..339] ld t4, 120(s10); splice hi << raw_lo1 into a5; a6 = 0; a0 = s0
    have hs4_26 : s4.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) :=
      (hrB .x26 (by decide)).trans hs3_26
    have hoblC : vrSymHtCarryC.res.obligs s4 := by
      simp only [Result.obligs, vrSymHtCarryC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs4_26]
      interval_cases l <;> decide
    have hstC : Steps verifyImage s4 5 5 _ := symRun_reloc vrSymHtCarryC vrIndepHtCarryC hsubC s4 hpc4 hoblC
    set s5 := vrSymHtCarryC.res.st.toState s4 (vrSymHtCarryC.res.pc.eval s4 + (TP 335 - 0x1000#64)) with hs5d
    have hpc5 : s5.pc = TP 340 := by simp only [hs5d, SymState.toState_pc, vrSymHtCarryC.res, E.eval]; decide
    have hrC : RegsPreserved [.x10, .x15, .x16, .x28, .x29] s4 s5 := SymState.regsPreserved vrPresHtCarryC s4 _
    have hmC : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil vrMemNilHtCarryC s4 _
    have hm5s : ∀ a, s5.getMem a = s.getMem a := fun a => (hmC a).trans (hm4s a)
    have hsh_rb : (BitVec.ofNat 64 (htCarryRawBits l - 64)).toNat % 64 = htCarryRawBits l - 64 := by
      interval_cases l <;> decide
    have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 (141 + htAuthBase l) := by
      simp only [hs5d, SymState.toState_getReg, vrSymHtCarryC.res, RegFile.get, E.eval, BinOp.eval,
        hrB .x8 (by decide), hs3_8]
    have hs5_14 : s5.getReg .x14 = nodeLo0 auth0 := by
      rw [hrC .x14 (by decide), hrB .x14 (by decide), hs3_14', hlo0]
    have hs5_15 : s5.getReg .x15 = nodeLo1 auth0 := by
      simp only [hs5d, SymState.toState_getReg, vrSymHtCarryC.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hrB .x15 (by decide), hs3_15', hs4_28, hs4_26, hmB, hmRb, hsh_rb]
      exact hlo1.symm
    have hs5_16 : s5.getReg .x16 = BitVec.ofNat 64 (nodeHiBit auth0) := by
      simp only [hs5d, SymState.toState_getReg, vrSymHtCarryC.res, RegFile.get, E.eval, BinOp.eval, hhi0]
    -- [340] call write_sig_node
    have hstJ2 := vrCallWsn s5 hpc5
    set s6 := (s5.setReg .x1 (TP 341)).setPC AutoLayout.VR_PC_write_sig_node with hs6d
    have hm6s : ∀ a, s6.getMem a = s.getMem a := fun a => by
      rw [hs6d, MachineState.getMem_setPC, MachineState.getMem_setReg, hm5s]
    obtain ⟨s7, hstWsn, hpc7, h7m0, h7m8, h7m16, h7mEq, hrWsn⟩ :=
      writeSigNode_spec codeAt_writeSigNode_verify s6 rfl (141 + htAuthBase l) hab_lt
        (by rw [hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_10])
    have hpc7' : s7.pc = TP 341 := by
      rw [hpc7, hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
    have h7narr : NarrAt s7 (141 + htAuthBase l) auth0 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [h7m0, hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_14]
      · rw [h7m8, hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_15]
      · rw [h7m16, hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_16]
    have hr_s_s7 : RegsPreserved htCarrySpliceClob s s7 := by
      refine RegsPreserved.trans_same ?_ (hrWsn.mono (by decide))
      refine RegsPreserved.trans_same (RegsPreserved.trans_same hr_s_s4 (hrC.mono (by decide))) ?_
      exact ((setReg_regsPreserved (clob := [.x1]) (by decide) s5 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)).mono (by decide)
    have hs7_22 : s7.getReg .x22 = s.getReg .x11 := by
      rw [hrWsn .x22 (by decide), hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hrC .x22 (by decide), hrB .x22 (by decide), hs3_22]
    have hs7_23 : s7.getReg .x23 = s.getReg .x13 := by
      rw [hrWsn .x23 (by decide), hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hrC .x23 (by decide), hrB .x23 (by decide), hs3_23]
    exact ⟨s7, Steps.of_eq (((hst_to_s4.trans hstC).trans hstJ2).trans hstWsn) rfl rfl,
      hpc7', h7narr, hs7_22, hs7_23, hr_s_s7, fun a h0 h8 h16 => (h7mEq a h0 h8 h16).trans (hm6s a)⟩
  · rw [hNone hq]
    have hpc4 : s4.pc = AutoLayout.VR_PC_ver_fail := by
      simp only [hs4d, SymState.toState_pc, vrSymHtCarryB.res, E.eval, CmpOp.eval, BinOp.eval,
        hs3_26, hs3_16', hs3_30, hmT, hmMaxQ, hT_mul, hcmp, hq, decide_false,
        Bool.not_false, ↓reduceIte]
      decide
    exact ⟨s4, hst_to_s4, hpc4, hr_s_s4, hm4s⟩

end ShrincsGolfCandidate.Bgs4.Machine.VerHtLoopPre
