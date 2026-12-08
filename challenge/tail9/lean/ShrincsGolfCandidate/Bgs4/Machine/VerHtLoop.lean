<<<<<<< tail8
import ShrincsGolfCandidate.Bgs4.Machine.VerHtLoopPre
-- Tail7: `verify_tail` (the callee of verify word 352) and the ideal `Tail7.verifyHtLoop7`.
import ShrincsGolfCandidate.Tail7.Machine.VerifyTail
||||||| parent403
import ShrincsGolfCandidate.Bgs4.Machine.VerHtLoopPre
=======
import ShrincsGolfCandidate.Bgs4.Machine.VerTree
import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
>>>>>>> parent883

/-!
<<<<<<< tail8
# Wave 9B Hypertree Verification Loop (`VerHtLoop.lean`)

Top-level lockstep simulation of `verify`'s `d = 4` hypertree loop (`ver_ht_loop`,
`_start` words `[270..357)`) against `Scheme.verifyHtLoop`, using:
- `VerHtLoopPre.htPre_spec` (`TP 271..321`)
- `UnrankWots.checkHwotsCarry_spec` (`TP 323`, `≤ 44` steps / `≤ 62` cycles)
- `VerHtLoopPre.htCarrySplice_spec` (`TP 325..340`, `30` steps / `33` cycles)
- `UnrankWots.wotsUnrank_spec_verify` (`TP 344`, `≤ 5200 / 4400` cycles, 96-byte stack)
- `VerTree.htVerTree_spec` (`TP 352`)

Tail7: verify word 352 calls `verify_tail` (`Tail7.Machine.VerifyTail.vw_spec`), and the loop is simulated against
`Tail7.verifyHtLoop7` (the top layer climbs by `Tail7.topClimb7`); the per-layer bounds use `vwMaxSteps` /
`vwMaxCycles` (`+3` on layers `0..2`, the parent's bound on layer `3`).
||||||| parent403
# Wave 9B Hypertree Verification Loop (`VerHtLoop.lean`)

Top-level lockstep simulation of `verify`'s `d = 4` hypertree loop (`ver_ht_loop`,
`_start` words `[270..357)`) against `Scheme.verifyHtLoop`, using:
- `VerHtLoopPre.htPre_spec` (`TP 271..321`)
- `UnrankWots.checkHwotsCarry_spec` (`TP 323`, `≤ 44` steps / `≤ 62` cycles)
- `VerHtLoopPre.htCarrySplice_spec` (`TP 325..340`, `30` steps / `33` cycles)
- `UnrankWots.wotsUnrank_spec_verify` (`TP 344`, `≤ 5200 / 4400` cycles, 96-byte stack)
- `VerTree.htVerTree_spec` (`TP 352`)
=======
# `S = 2,883 B` `verify` hypertree loop (`ver_ht_loop`, `_start` words `264..328`, `340..349`)

Proves `verHtLoop_spec`: from `ver_ht_loop = 0x1424` with `gp = l`, `tp = remPos`, the ordered merged-root
children `cur : Node × Node` at `CHILD` (`VerTree.ChildAt`) and the wire nodes of a `ParsedSig p` in `NARR`
(`NarrSigAt`), the `d = 4` HT loop lockstep-simulates `Scheme.verifyHtLoop p rem remPos cur`:

* per layer: `HT_PARAMS[l]` → `s3 = h`, `s5 = OB_l`, `s0 = AB_l = 139 + htAuthBase l`, `s4 = leaf`, `s2 = tree`;
  merged `H_wots` (`hwots_child_to_hbuf`): `lo128(CHILD[0])`, `lo128(CHILD[1])` in words `2..5`, the two
  `nodeHiBit`s in `w0[48..50)`, `CTRS[l + 1]` in `w0[24..48)`; `decode_wots` (`a1 = step1Idx` → `CTRS[6]`);
  `ht_ver_tree` (`VerTree.htVerTree_spec`, `verTreeM`) on `reconstructWotsChains l v (htStep1Of p l)
  (htOthersOf p l)` and `htAuthOf p l`;
* merged layers (`l < 3`) leave the next children in `CHILD`; the top layer (`l = 3`) leaves the raw root in
  `HOUT` and exits to the PK check (word `329`);
* the transmitted counter is `CTRS[l + 1] mod 0x4a000`; on a `decode_wots` failure the retry stub at word `340`
  (`0x1550`) adds `0x4a000` to `CTRS[l + 1]` and re-runs the layer body while the candidate is below `HT_PARAMS[l]+64`,
  else falls through to `ver_fail` (word `350`, `0x1578`). This lockstep-simulates `Scheme.resolveHWots`
  (`htResolve_spec`): the layer fails exactly when the ideal returns `none`.

Exact per-layer step / cycle bounds (`htLayerMaxSteps`, `htLayerMaxCycles`) built from
`VerTree.htVerTreeMaxSteps / MaxCycles` at `sumV = htV l`.
>>>>>>> parent883
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.VerHtLoop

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
open ShrincsGolfCandidate.Bgs4.Machine.VerTree
<<<<<<< tail8
open ShrincsGolfCandidate.Bgs4.Machine.UnrankWots
open ShrincsGolfCandidate.Bgs4.Machine.VerHtLoopPre
-- Tail7:
open ShrincsGolfCandidate.Tail7.Machine.VerifyTail (vw_spec vwM vwMaxSteps vwMaxCycles vwClob)
||||||| parent403
open ShrincsGolfCandidate.Bgs4.Machine.UnrankWots
open ShrincsGolfCandidate.Bgs4.Machine.VerHtLoopPre
=======
>>>>>>> parent883

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Bit / list helpers -/

private theorem RegsPreserved.trans_same {c : List Reg} {s t u : MachineState}
    (h₁ : RegsPreserved c s t) (h₂ : RegsPreserved c t u) :
    RegsPreserved c s u := fun r hr => (h₂ r hr).trans (h₁ r hr)

private theorem MemEqOutside.mono {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r₁ s t)
    (hsub : ∀ rng₁ ∈ r₁, ∃ rng₂ ∈ r₂, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2) :
    MemEqOutside r₂ s t := by
  intro a ha
  apply h a
  intro rng₁ hrng₁
  obtain ⟨rng₂, hrng₂, hlo, hhi⟩ := hsub rng₁ hrng₁
  have := ha rng₂ hrng₂
  omega

private theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

private theorem bv_ofNat_slt_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) :=
  bv_ofNat_slt (lt_trans ha (by decide)) (lt_trans hb (by decide))

private theorem bv_and_two_pow_sub_one {remPos hl : Nat} (hrem : remPos < 2 ^ 37) (hhl : hl ≤ 16) :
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
private theorem pack_hwots_w0_lo (l leaf ctrL : Nat) (hl : l < 16) (hlf : leaf < 4096) (hc : ctrL < 2 ^ 24) :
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

private theorem or_rot (x a b c d : Word) :
    ((((x ||| a) ||| b) ||| c) ||| d) = ((((a ||| b) ||| c) ||| d) ||| x) := by
  ac_rfl

/-- Merged `H_wots` header word `w0 = ((nhi(left) | nhi(right) << 1) << 48) | 4 | l << 8 | leaf << 12 |
    ctr << 24` (`hwots_child_to_hbuf` + `ori t0, t3, 4`). -/
private theorem pack_hwots_w0 (l leaf ctrL : Nat) (left right : Node) (hl : l < 16) (hlf : leaf < 4096)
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
      narrNodeOf p (chainIdxNat l (14 + htOthBase l) (step1Idx l v) i) := by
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
    rw [show 14 + htOthBase l + i = narrHtOther l i from rfl, narrNodeOf_htOther p hl (by omega)]
  · by_cases heq : i = si
    · subst heq
      rw [if_pos rfl]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), htk, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      rw [show 9 + l = narrStep1Ht l from rfl, narrNodeOf_step1Ht p hl]
    · have hgt : si < i := by omega
      rw [if_neg heq, if_pos hgt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), htk]
      rw [show i - si = (i - si - 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop,
        ← List.getD_eq_getElem?_getD]
      rw [show 14 + htOthBase l + i - 1 = narrHtOther l (i - 1) by unfold narrHtOther; omega,
        narrNodeOf_htOther p hl (by omega)]
      congr 1; omega

theorem narr_reconstruct_getElem (p : ParsedSig) {l : Nat} (hl : l < 4) (v : WotsDigits) (i : Nat)
    (hi : i < (reconstructWotsChains l v (htStep1Of p l) (htOthersOf p l)).length) :
    (reconstructWotsChains l v (htStep1Of p l) (htOthersOf p l))[i] =
      narrNodeOf p (chainIdxNat l (14 + htOthBase l) (step1Idx l v) i) := by
  have hL : (reconstructWotsChains l v (htStep1Of p l) (htOthersOf p l)).length = htL l :=
    length_reconstructWotsChains l v _ (length_htOthersOf p l)
  rw [← narr_reconstruct p hl v i (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]

theorem narr_htAuth_getElem (p : ParsedSig) {l : Nat} (hl : l < 4) (i : Nat)
    (hi : i < (htAuthOf p l).length) :
    (htAuthOf p l)[i] = narrNodeOf p (139 + htAuthBase l + i) := by
  have hL : (htAuthOf p l).length = htHeight l := length_htAuthOf p l
  rw [show 139 + htAuthBase l + i = narrHtAuth l i from rfl, narrNodeOf_htAuth p hl (by omega),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-! ### `_start` HT-loop blocks -/

private abbrev TP (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)

private def vrBlkHtInit  : List (BitVec 32) := (verifyTopCode.drop 264).take 1
private def vrBlkHtAddr  : List (BitVec 32) := (verifyTopCode.drop 265).take 12
private def vrBlkHtHdrA  : List (BitVec 32) := (verifyTopCode.drop 277).take 19
private def vrBlkHtCtr   : List (BitVec 32) := (verifyTopCode.drop 296).take 5
private def vrBlkHtHdrB  : List (BitVec 32) := (verifyTopCode.drop 301).take 13
private def vrBlkHtDw    : List (BitVec 32) := (verifyTopCode.drop 315).take 1
private def vrBlkHtChk   : List (BitVec 32) := (verifyTopCode.drop 317).take 1
private def vrBlkHtPreA  : List (BitVec 32) := (verifyTopCode.drop 318).take 2
private def vrBlkHtPreB  : List (BitVec 32) := (verifyTopCode.drop 320).take 4
private def vrBlkHtPost  : List (BitVec 32) := (verifyTopCode.drop 325).take 4

shrincs_block vrSymHtInit := symRun {} vrBlkHtInit 0x1000#64 4
shrincs_block vrSymHtAddr := symRun {} vrBlkHtAddr 0x1000#64 16
shrincs_block vrSymHtHdrA := symRun {} vrBlkHtHdrA 0x1000#64 24
shrincs_block vrSymHtCtr  := symRun {} vrBlkHtCtr  0x1000#64 8
shrincs_block vrSymHtHdrB := symRun {} vrBlkHtHdrB 0x1000#64 16
shrincs_block vrSymHtDw   := symRun {} vrBlkHtDw   0x1000#64 4
shrincs_block vrSymHtChk  := symRun {} vrBlkHtChk  0x1000#64 4
shrincs_block vrSymHtPreA := symRun {} vrBlkHtPreA 0x1000#64 4
shrincs_block vrSymHtPreB := symRun {} vrBlkHtPreB 0x1000#64 8
shrincs_block vrSymHtPost := symRun {} vrBlkHtPost 0x1000#64 8

private theorem vrIndepHtInit : allPcIndep vrBlkHtInit = true := rfl
private theorem vrIndepHtAddr : allPcIndep vrBlkHtAddr = true := rfl
private theorem vrIndepHtHdrA : allPcIndep vrBlkHtHdrA = true := rfl
private theorem vrIndepHtCtr  : allPcIndep vrBlkHtCtr  = true := rfl
private theorem vrIndepHtHdrB : allPcIndep vrBlkHtHdrB = true := rfl
private theorem vrIndepHtDw   : allPcIndep vrBlkHtDw   = true := rfl
private theorem vrIndepHtChk  : allPcIndep vrBlkHtChk  = true := rfl
private theorem vrIndepHtPreA : allPcIndep vrBlkHtPreA = true := rfl
private theorem vrIndepHtPreB : allPcIndep vrBlkHtPreB = true := rfl
private theorem vrIndepHtPost : allPcIndep vrBlkHtPost = true := rfl

private theorem vrPresHtInit : regFilePreserved [.x3] vrSymHtInit.res.st.regs = true := rfl
private theorem vrPresHtAddr : regFilePreserved [.x5, .x6, .x8, .x18, .x19, .x20, .x21, .x26]
    vrSymHtAddr.res.st.regs = true := rfl
private theorem vrPresHtHdrA : regFilePreserved [.x5, .x6, .x7, .x28] vrSymHtHdrA.res.st.regs = true := rfl
private theorem vrPresHtCtr  : regFilePreserved [.x5, .x7] vrSymHtCtr.res.st.regs = true := rfl
private theorem vrPresHtHdrB : regFilePreserved [.x5, .x10, .x11, .x12, .x28] vrSymHtHdrB.res.st.regs = true := rfl
private theorem vrPresHtDw   : regFilePreserved [.x10] vrSymHtDw.res.st.regs = true := rfl
private theorem vrPresHtChk  : regFilePreserved [] vrSymHtChk.res.st.regs = true := rfl
private theorem vrPresHtPreA : regFilePreserved [.x5] vrSymHtPreA.res.st.regs = true := rfl
private theorem vrPresHtPreB : regFilePreserved [.x9, .x24, .x25] vrSymHtPreB.res.st.regs = true := rfl
private theorem vrPresHtPost : regFilePreserved [.x3, .x4, .x5] vrSymHtPost.res.st.regs = true := rfl

private theorem vrMemNilHtInit : vrSymHtInit.res.st.mem = [] := rfl
private theorem vrMemNilHtAddr : vrSymHtAddr.res.st.mem = [] := rfl
private theorem vrMemNilHtCtr  : vrSymHtCtr.res.st.mem = [] := rfl
private theorem vrMemNilHtDw   : vrSymHtDw.res.st.mem = [] := rfl
private theorem vrMemNilHtChk  : vrSymHtChk.res.st.mem = [] := rfl
private theorem vrMemNilHtPreB : vrSymHtPreB.res.st.mem = [] := rfl
private theorem vrMemNilHtPost : vrSymHtPost.res.st.mem = [] := rfl

private theorem vrCallDw : ∀ s : MachineState, s.pc = TP 316 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 317)).setPC AutoLayout.VR_PC_decode_wots) :=
  Steps.of_jal_ra_code codeAt_verifyTop 316 0x650000ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallVt : ∀ s : MachineState, s.pc = TP 324 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 325)).setPC AutoLayout.VR_PC_ht_ver_tree) :=
  Steps.of_jal_ra_code codeAt_verifyTop 324 0x065000ef#32 _ rfl rfl _ _ rfl (by decide)

/-! ### The counter-retry stub (`0x1550`, `_start` words `340..349`)

`lui t0, 1; addi t0, t0, 856; slli t1, gp, 3; add t0, t0, t1; ld t1, 0(t0); lui t2, 0x4a; add t1, t1, t2;
sd t1, 0(t0); ld t2, 64(s10); bltu t1, t2, ver_ht_loop` (falls through to `ver_fail = 0x1578`, word `350`). -/

private def vrBlkRetryA : List (BitVec 32) := (verifyTopCode.drop 340).take 8
private def vrBlkRetryB : List (BitVec 32) := (verifyTopCode.drop 348).take 2

shrincs_block vrSymRetryA := symRun {} vrBlkRetryA 0x1000#64 16
shrincs_block vrSymRetryB := symRun {} vrBlkRetryB 0x1000#64 8

private theorem vrIndepRetryA : allPcIndep vrBlkRetryA = true := rfl
private theorem vrIndepRetryB : allPcIndep vrBlkRetryB = true := rfl
private theorem vrPresRetryA  : regFilePreserved [.x5, .x6, .x7] vrSymRetryA.res.st.regs = true := rfl
private theorem vrPresRetryB  : regFilePreserved [.x5, .x6, .x7] vrSymRetryB.res.st.regs = true := rfl

private theorem codeAt_retryA : CodeAt verifyImage (TP 340) vrBlkRetryA :=
  CodeAt.sub codeAt_verifyTop 340 8 (by rw [verifyTopCode_len]; decide)
private theorem codeAt_retryB : CodeAt verifyImage (TP 348) vrBlkRetryB :=
  CodeAt.sub codeAt_verifyTop 348 2 (by rw [verifyTopCode_len]; decide)

/-! ### Hypertree-phase memory invariant -/

/-- `unpack_sig`'s HT counters at `CTRS[l + 1] = ADDR_CTRS + 8 (l + 1)`. -/
def CtrsHtAt (p : ParsedSig) (s : MachineState) : Prop :=
  ∀ l : Fin D_LAYERS, s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) = BitVec.ofNat 64 (p.ctrsHt l)

/-- Memory invariant of the hypertree phase: wire nodes in `NARR`, `HT_PARAMS`, HT counters. -/
def HtInv (p : ParsedSig) (s : MachineState) : Prop :=
  NarrSigAt s p ∧ HtParamsTableAt s ∧ CtrsHtAt p s

/-- Ranges avoiding `CTRS[1..5)`, `HT_PARAMS` and `NARR`. -/
def HtSafe (ranges : List (Nat × Nat)) : Prop :=
  ∀ rng ∈ ranges, (rng.2 ≤ 0x1358 ∨ 0x1378 ≤ rng.1) ∧ (rng.2 ≤ 0x2c00 ∨ 0x2e00 ≤ rng.1) ∧
    (rng.2 ≤ 0x3000 ∨ 0x4680 ≤ rng.1)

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
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h13⟩ := hpl
  exact ⟨hw0.trans h0, (hw 8 (by decide)).trans h1, (hw 16 (by decide)).trans h2,
    (hw 24 (by decide)).trans h3, (hw 32 (by decide)).trans h4, (hw 40 (by decide)).trans h5,
    (hw 48 (by decide)).trans h6, (hw 56 (by decide)).trans h7,
    (hw 64 (by decide)).trans h8, (hw 72 (by decide)).trans h9, (hw 80 (by decide)).trans h10,
    (hw 104 (by decide)).trans h13⟩

theorem ctrsHt_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {p : ParsedSig}
    (hctr : CtrsHtAt p s) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1358 ∨ 0x1378 ≤ rng.1) : CtrsHtAt p t := by
  intro l
  have hl : l.val < 4 := l.isLt
  rw [hm (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) (fun rng hrng => by
    have := hs rng hrng
    rw [bv_ofNat_toNat_small (by omega)]; omega)]
  exact hctr l

theorem NarrSigAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {p : ParsedSig}
    (h : NarrSigAt s p) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x3000 ∨ 0x4680 ≤ rng.1) : NarrSigAt t p :=
  fun i hi => NarrAt.of_memEqOutside hi hm hs (h i hi)

theorem HtInv.of_memEqOutside {ranges : List (Nat × Nat)} {p : ParsedSig} {s t : MachineState}
    (h : HtInv p s) (hm : MemEqOutside ranges s t) (hs : HtSafe ranges) : HtInv p t :=
  ⟨NarrSigAt.of_memEqOutside h.1 hm (fun rng hrng => (hs rng hrng).2.2),
   htParams_of_memEqOutside h.2.1 hm (fun rng hrng => (hs rng hrng).2.1),
   ctrsHt_of_memEqOutside h.2.2 hm (fun rng hrng => (hs rng hrng).1)⟩

theorem HtInv.of_memEq {p : ParsedSig} {s t : MachineState}
    (h : HtInv p s) (hm : ∀ a, t.getMem a = s.getMem a) : HtInv p t :=
  h.of_memEqOutside (ranges := []) (fun a _ => hm a) (fun _ h => by simp at h)

/-- Memory written while the counter of layer `l` is resolved: `HBUF`, `HOUT`, `DIGITS` and the counter cell
    `CTRS[l + 1]`. -/
def htResMem (l : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x1300, 0x1318), (0x1358 + 8 * l, 0x1360 + 8 * l)]

/-- The counters of the layers `≥ l0` (not yet resolved) are still `unpack_sig`'s. -/
def CtrsFrom (p : ParsedSig) (l0 : Nat) (s : MachineState) : Prop :=
  ∀ l : Fin D_LAYERS, l0 ≤ l.val →
    s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) = BitVec.ofNat 64 (p.ctrsHt l)

/-- Hypertree invariant for the layers `≥ l0`: wire nodes in `NARR`, `HT_PARAMS`, the counters not yet resolved. -/
def HtInvFrom (p : ParsedSig) (l0 : Nat) (s : MachineState) : Prop :=
  NarrSigAt s p ∧ HtParamsTableAt s ∧ CtrsFrom p l0 s

theorem HtInv.from0 {p : ParsedSig} {s : MachineState} (h : HtInv p s) : HtInvFrom p 0 s :=
  ⟨h.1, h.2.1, fun l _ => h.2.2 l⟩

theorem HtInvFrom.of_memEqOutside {ranges : List (Nat × Nat)} {p : ParsedSig} {l0 : Nat} {s t : MachineState}
    (h : HtInvFrom p l0 s) (hm : MemEqOutside ranges s t) (hs : HtSafe ranges) : HtInvFrom p l0 t :=
  ⟨NarrSigAt.of_memEqOutside h.1 hm (fun rng hrng => (hs rng hrng).2.2),
   htParams_of_memEqOutside h.2.1 hm (fun rng hrng => (hs rng hrng).2.1),
   fun l hl0 => by
     have hl : l.val < 4 := l.isLt
     rw [hm (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) (fun rng hrng => by
       have := (hs rng hrng).1
       rw [bv_ofNat_toNat_small (by omega)]; omega)]
     exact h.2.2 l hl0⟩

theorem HtInvFrom.of_memEq {p : ParsedSig} {l0 : Nat} {s t : MachineState}
    (h : HtInvFrom p l0 s) (hm : ∀ a, t.getMem a = s.getMem a) : HtInvFrom p l0 t :=
  h.of_memEqOutside (ranges := []) (fun a _ => hm a) (fun _ h => by simp at h)

/-- Resolving the counter of layer `l` keeps the invariant for the later layers. -/
theorem HtInvFrom.resolve {p : ParsedSig} {l : Nat} {s t : MachineState} (hl : l < 4)
    (h : HtInvFrom p l s) (hm : MemEqOutside (htResMem l) s t) : HtInvFrom p (l + 1) t := by
  refine ⟨NarrSigAt.of_memEqOutside h.1 hm ?_, htParams_of_memEqOutside h.2.1 hm ?_, fun j hj => ?_⟩
  · intro rng hrng
    simp only [htResMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · intro rng hrng
    simp only [htResMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · have hj4 : j.val < 4 := j.isLt
    rw [hm (BitVec.ofNat 64 (0x1350 + 8 * (j.val + 1))) (fun rng hrng => by
      rw [bv_ofNat_toNat_small (by omega)]
      simp only [htResMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)]
    exact h.2.2 j (by omega)

private theorem htSafe_hbuf : HtSafe [(0x1000, 0x1040)] := by unfold HtSafe; decide
private theorem htSafe_hout : HtSafe [(0x1200, 0x1220)] := by unfold HtSafe; decide
private theorem htSafe_dw : HtSafe decodeWotsMem := by unfold HtSafe decodeWotsMem; decide
private theorem htSafe_preA : HtSafe [(0x1380, 0x1388)] := by unfold HtSafe; decide
private theorem htSafe_vt {sp : Word} (hsp : 0x6000 ≤ sp.toNat) : HtSafe (htVerTreeMem sp) := by
  intro rng hrng
  simp only [htVerTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

/-! ### Per-layer pre-hash (`ver_ht_loop` → `ecall`, `49` steps) -/

private theorem htPre_spec (l remPos ctrL : Nat) (cur : Node × Node) (s : MachineState)
    (hl : l < 4) (hrem : remPos < 2 ^ 37) (hctrB : ctrL < 2 ^ 24)
    (hpc : s.pc = TP 265)
    (hs3 : s.getReg .x3 = BitVec.ofNat 64 l) (hs4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hC : ChildAt s cur) (hpar0 : HtParamsTableAt s)
    (hcell : s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) = BitVec.ofNat 64 ctrL) :
    ∃ s4 : MachineState, Steps verifyImage s 49 49 s4 ∧
      s4.pc = TP 314 ∧
      hashInput s4 = wireHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) ctrL
        cur.1 cur.2 ∧
      hashArgumentsValid s4 = true ∧ s4.getReg .x5 = 0#64 ∧ s4.getReg .x12 = ADDR_HOUT ∧
      s4.getReg .x8 = BitVec.ofNat 64 (139 + htAuthBase l) ∧
      s4.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
      s4.getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
      s4.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
      s4.getReg .x21 = BitVec.ofNat 64 (14 + htOthBase l) ∧
      s4.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x10, .x11, .x12, .x18, .x19, .x20, .x21, .x26, .x28] s s4 ∧
      MemEqOutside [(0x1000, 0x1040)] s s4 := by
  have hsubAddr : CodeAt verifyImage (TP 265) vrBlkHtAddr :=
    CodeAt.sub codeAt_verifyTop 265 12 (by rw [verifyTopCode_len]; decide)
  have hsubHdrA : CodeAt verifyImage (TP 277) vrBlkHtHdrA :=
    CodeAt.sub codeAt_verifyTop 277 19 (by rw [verifyTopCode_len]; decide)
  have hsubCtr : CodeAt verifyImage (TP 296) vrBlkHtCtr :=
    CodeAt.sub codeAt_verifyTop 296 5 (by rw [verifyTopCode_len]; decide)
  have hsubHdrB : CodeAt verifyImage (TP 301) vrBlkHtHdrB :=
    CodeAt.sub codeAt_verifyTop 301 13 (by rw [verifyTopCode_len]; decide)
  have hpar := hpar0 l hl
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
  have hcaddr : BitVec.ofNat 64 l <<< 3 + 4952#64 = BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) := by
    interval_cases l <;> decide
  have hhl_le : htHeight l ≤ 10 := by interval_cases l <;> decide
  have hmod : (BitVec.ofNat 64 (htHeight l)).toNat % 64 = htHeight l := by
    rw [bv_ofNat_toNat_small (by omega)]; omega
  -- 1. HtAddr [265..276]
  have hoblA : vrSymHtAddr.res.obligs s := by
    simp only [Result.obligs, vrSymHtAddr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3, hsh7]
    interval_cases l <;> decide
  have hst1 : Steps verifyImage s 12 12 _ := symRun_reloc vrSymHtAddr vrIndepHtAddr hsubAddr s hpc hoblA
  set s1 := vrSymHtAddr.res.st.toState s (vrSymHtAddr.res.pc.eval s + (TP 265 - 0x1000#64)) with hs1d
  have hpc1 : s1.pc = TP 277 := by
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
  have hs1_21 : s1.getReg .x21 = BitVec.ofNat 64 (14 + htOthBase l) := by
    simp only [hs1d, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh7,
      haddr72, hp72]
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 (139 + htAuthBase l) := by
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
  -- 2. HtHdrA [277..295] (`hwots_child_to_hbuf`): lo128 of CHILD[0], CHILD[1] → HBUF[16..48), zero
  --    HBUF[48..64), `t3 = (nhi0 | nhi1 << 1) << 48`, tree → HBUF[8]
  have hst2 : Steps verifyImage s1 19 19 _ := symRun_reloc vrSymHtHdrA vrIndepHtHdrA hsubHdrA s1 hpc1 trivial
  set s2 := vrSymHtHdrA.res.st.toState s1 (vrSymHtHdrA.res.pc.eval s1 + (TP 277 - 0x1000#64)) with hs2d
  have hpc2 : s2.pc = TP 296 := by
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
  -- 3. HtCtr [296..300]: t2 = CTRS[l + 1]
  have hoblC : vrSymHtCtr.res.obligs s2 := by
    have hs2_3 : s2.getReg .x3 = BitVec.ofNat 64 l := by
      rw [hregs2 .x3 (by decide), hregs1 .x3 (by decide), hs3]
    simp only [Result.obligs, vrSymHtCtr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs2_3, hsh3]
    interval_cases l <;> decide
  have hst3 : Steps verifyImage s2 5 5 _ := symRun_reloc vrSymHtCtr vrIndepHtCtr hsubCtr s2 hpc2 hoblC
  set s3 := vrSymHtCtr.res.st.toState s2 (vrSymHtCtr.res.pc.eval s2 + (TP 296 - 0x1000#64)) with hs3d
  have hpc3 : s3.pc = TP 301 := by
    simp only [hs3d, SymState.toState_pc, vrSymHtCtr.res, E.eval]; decide
  have hregs3 : RegsPreserved [.x5, .x7] s2 s3 := SymState.regsPreserved vrPresHtCtr s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil vrMemNilHtCtr s2 _
  have hs3_7 : s3.getReg .x7 = BitVec.ofNat 64 ctrL := by
    have hs2_3 : s2.getReg .x3 = BitVec.ofNat 64 l := by
      rw [hregs2 .x3 (by decide), hregs1 .x3 (by decide), hs3]
    have hc := hcell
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
  -- 4. HtHdrB [301..313]: w0 → HBUF[0], a0 = HBUF, a1 = 64, a2 = HOUT
  have hs3_6 : s3.getReg .x6 = 0x1000#64 := by rw [hregs3 .x6 (by decide), hs2_6]
  have hoblB : vrSymHtHdrB.res.obligs s3 := by
    simp only [Result.obligs, vrSymHtHdrB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_6]
    decide
  have hst4 : Steps verifyImage s3 13 13 _ := symRun_reloc vrSymHtHdrB vrIndepHtHdrB hsubHdrB s3 hpc3 hoblB
  set s4 := vrSymHtHdrB.res.st.toState s3 (vrSymHtHdrB.res.pc.eval s3 + (TP 301 - 0x1000#64)) with hs4d
  have hpc4 : s4.pc = TP 314 := by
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
      ctrL cur.1 cur.2 := by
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

/-! ### `ver_ht_loop` (`verifyHtLoop`) -/

/-- Memory written by the HT loop: `HBUF`, `HOUT`, `DIGITS`, `CTRS[1..5)` (the counter candidates), `CTRS[6]`,
    `EBUF`, `CHILD` and `ht_ver_tree`'s frame. -/
def verHtMem (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1300, 0x1318), (0x1358, 0x1378), (0x1380, 0x1388), (0x2800, 0x2980),
    (0x2a40, 0x2a78), (sp.toNat - 32, sp.toNat)]

<<<<<<< tail8
/-- Per-layer step bound: `144` (`51` pre-hash + `H_wots`, `47` `check_hwots_carry`, `30` carry splice,
    `16` glue) + `wotsUnrankMaxCycles l` + `ht_ver_tree` at `sumV = htV l`. -/
def htLayerMaxSteps (l : Nat) : Nat :=
  -- Tail7: `verify_tail`'s bound in place of `ht_ver_tree`'s.
  144 + wotsUnrankMaxCycles l + vwMaxSteps l (htL l) (htV l)
||||||| parent403
/-- Per-layer step bound: `144` (`51` pre-hash + `H_wots`, `47` `check_hwots_carry`, `30` carry splice,
    `16` glue) + `wotsUnrankMaxCycles l` + `ht_ver_tree` at `sumV = htV l`. -/
def htLayerMaxSteps (l : Nat) : Nat :=
  144 + wotsUnrankMaxCycles l + htVerTreeMaxSteps (htL l) (htHeight l) (htV l)
=======
/-- Per-layer step bound: `2092` for the counter resolution (`HT_CANDS = 4` candidates of `≤ 523` steps each:
    `50` pre-hash + `H_wots`, `3` glue, `decode_wots ≤ 460`, `≤ 10` retry stub), `11` glue (`7` before and `4`
    after `ht_ver_tree`) + `ht_ver_tree` at `sumV = htV l`. -/
def htLayerMaxSteps (l : Nat) : Nat := 2103 + htVerTreeMaxSteps (htL l) (htHeight l) (htV l)
>>>>>>> parent883

<<<<<<< tail8
/-- Per-layer cycle bound: `294` (`50` + `130` `H_wots`, `65` `check_hwots_carry`, `33` carry splice,
    `16` glue) + `wotsUnrankMaxCycles l` + `ht_ver_tree`. -/
def htLayerMaxCycles (l : Nat) : Nat :=
  -- Tail7: `verify_tail`'s bound in place of `ht_ver_tree`'s.
  294 + wotsUnrankMaxCycles l + vwMaxCycles l (htL l) (htV l)
||||||| parent403
/-- Per-layer cycle bound: `294` (`50` + `130` `H_wots`, `65` `check_hwots_carry`, `33` carry splice,
    `16` glue) + `wotsUnrankMaxCycles l` + `ht_ver_tree`. -/
def htLayerMaxCycles (l : Nat) : Nat :=
  294 + wotsUnrankMaxCycles l + htVerTreeMaxCycles (htL l) (htHeight l) (htV l)
=======
/-- Per-layer cycle bound: `2952` for the counter resolution (`4` candidates of `≤ 738` cycles each: `49` + the
    `130`-cycle `H_wots` block, `3`, `decode_wots ≤ 546`, `≤ 10`), `11` glue + `ht_ver_tree`. -/
def htLayerMaxCycles (l : Nat) : Nat := 2963 + htVerTreeMaxCycles (htL l) (htHeight l) (htV l)
>>>>>>> parent883

def htLoopMaxSteps : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, l => htLayerMaxSteps l + htLoopMaxSteps rem (l + 1)

def htLoopMaxCycles : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, l => htLayerMaxCycles l + htLoopMaxCycles rem (l + 1)


private theorem htLayerMaxSteps_ge (l : Nat) : 2103 ≤ htLayerMaxSteps l := by unfold htLayerMaxSteps; omega
private theorem htLayerMaxCycles_ge (l : Nat) : 2963 ≤ htLayerMaxCycles l := by unfold htLayerMaxCycles; omega

private theorem writeHash_memEqOutside_hout (s : MachineState) (mAns : BitVec 256)
    (hs12 : s.getReg .x12 = ADDR_HOUT) :
    MemEqOutside [(0x1200, 0x1220)] s (writeHash s mAns) := by
  apply writeHash_memEqOutside s mAns
  intro k hk addr haddr
  rw [hs12]
  have ha := haddr (0x1200, 0x1220) List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> intro heq <;> rw [heq] at ha <;> revert ha <;> decide

private theorem cover_one {sp : Word} {a b : Nat} (h : (a, b) ∈ verHtMem sp) :
    ∀ rng₁ ∈ [(a, b)], ∃ rng₂ ∈ verHtMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := by
  intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
  exact ⟨(a, b), h, le_rfl, le_rfl⟩

private theorem cover_hbuf (sp : Word) :
    ∀ rng₁ ∈ [((0x1000 : Nat), (0x1040 : Nat))], ∃ rng₂ ∈ verHtMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := by
  intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
  exact ⟨(0x1000, 0x11c0), by simp [verHtMem], le_rfl, by decide⟩

private theorem cover_vt (sp : Word) :
    ∀ rng₁ ∈ htVerTreeMem sp, ∃ rng₂ ∈ verHtMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := by
  intro rng hr
  simp only [htVerTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0x1000, 0x11c0), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1200, 0x1220), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2800, 0x2980), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2a40, 0x2a78), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(sp.toNat - 32, sp.toNat), by simp [verHtMem], le_rfl, le_rfl⟩

private theorem cover_res (sp : Word) (l : Nat) (hl : l < 4) :
    ∀ rng₁ ∈ htResMem l, ∃ rng₂ ∈ verHtMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := by
  intro rng hr
  simp only [htResMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨(0x1000, 0x11c0), by simp [verHtMem], le_rfl, by decide⟩
  · exact ⟨(0x1200, 0x1220), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1300, 0x1318), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1358, 0x1378), by simp [verHtMem], by dsimp only; omega, by dsimp only; omega⟩

/-! ### Counter resolution of one layer (`Scheme.resolveHWots`) -/

private theorem bv_ofNat_ult_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [BitVec.ult, bv_ofNat_toNat_small ha, bv_ofNat_toNat_small hb]

private theorem resolveHWots_zero (l tree leaf c0 : Nat) (cur : Node × Node) (k : Nat) :
    resolveHWots l tree leaf c0 cur 0 k = pure none := rfl

private theorem resolveHWots_succ (l tree leaf c0 : Nat) (cur : Node × Node) (fuel k : Nat)
    (hc : c0 + k * htWireRadix l < htMaxCtr l) :
    resolveHWots l tree leaf c0 cur (fuel + 1) k =
      qQuery (wireHWots l tree leaf (c0 + k * htWireRadix l) cur.1 cur.2) >>= fun wAns =>
        match decodeHWots l wAns with
        | some vHt => pure (some vHt)
        | none => resolveHWots l tree leaf c0 cur fuel (k + 1) := by
  simp [resolveHWots, hc, qQuery, hQuery]; rfl

private theorem resolveHWots_of_ge (l tree leaf c0 : Nat) (cur : Node × Node) (fuel k : Nat)
    (hc : ¬ c0 + k * htWireRadix l < htMaxCtr l) :
    resolveHWots l tree leaf c0 cur fuel k = pure none := by
  cases fuel <;> simp [resolveHWots, hc]

/-- Registers clobbered while a counter is resolved: the pre-hash registers, `ra` and `decode_wots`'s. -/
def htAttClob : List Reg := [.x1, .x8, .x18, .x19, .x20, .x21, .x26] ++ decodeWotsClob

/-- The state at `[318]` once a candidate's `H_wots` answer has decoded to `vHt`: `a1 = step1Idx`, the digits in
    `DIGITS`, and the layer registers of the pre-hash block. -/
def HtDecoded (l remPos : Nat) (vHt : WotsDigits) (t : MachineState) : Prop :=
  t.pc = TP 318 ∧ wotsValid l vHt ∧ t.getReg .x11 = BitVec.ofNat 64 (step1Idx l vHt) ∧
  (∀ ci < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = wotsNat vHt ci) ∧
  t.getReg .x3 = BitVec.ofNat 64 l ∧
  t.getReg .x8 = BitVec.ofNat 64 (139 + htAuthBase l) ∧
  t.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
  t.getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
  t.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
  t.getReg .x21 = BitVec.ofNat 64 (14 + htOthBase l) ∧
  t.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)

/-- Postcondition of the counter resolution of layer `l` started in `s`. -/
def ResPost (l remPos : Nat) (s t : MachineState) (res : Option WotsDigits) : Prop :=
  MemEqOutside (htResMem l) s t ∧ RegsPreserved htAttClob s t ∧
  match res with
  | none => t.pc = AutoLayout.VR_PC_ver_fail
  | some vHt => HtDecoded l remPos vHt t

/-- `[315..317]` with the `H_wots` answer in `HOUT`: `mv a0, gp; call decode_wots; beqz a0, retry`. -/
private theorem htDecode_steps (l : Nat) (wAns : BitVec 256) (u : MachineState)
    (hl4 : l < 4) (hpcH : u.pc = TP 315) (hHu : HoutAt u wAns) (hparU : HtParamsTableAt u)
    (hu3 : u.getReg .x3 = BitVec.ofNat 64 l) :
    ∃ (s8 : MachineState) (n c : Nat), Steps verifyImage u n c s8 ∧ n ≤ 463 ∧ c ≤ 549 ∧
      RegsPreserved (.x1 :: decodeWotsClob) u s8 ∧ MemEqOutside decodeWotsMem u s8 ∧
      match decodeHWots l wAns with
      | none => s8.pc = TP 340
      | some vHt => s8.pc = TP 318 ∧ s8.getReg .x11 = BitVec.ofNat 64 (step1Idx l vHt) ∧
          ∀ ci < htL l, (s8.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = wotsNat vHt ci := by
  have hsubDw : CodeAt verifyImage (TP 315) vrBlkHtDw :=
    CodeAt.sub codeAt_verifyTop 315 1 (by rw [verifyTopCode_len]; decide)
  have hsubChk : CodeAt verifyImage (TP 317) vrBlkHtChk :=
    CodeAt.sub codeAt_verifyTop 317 1 (by rw [verifyTopCode_len]; decide)
  -- [315] mv a0, gp
  have hstDw : Steps verifyImage u 1 1 _ := symRun_reloc vrSymHtDw vrIndepHtDw hsubDw u hpcH trivial
  set s5 := vrSymHtDw.res.st.toState u (vrSymHtDw.res.pc.eval u + (TP 315 - 0x1000#64)) with hs5d
  have hpc5 : s5.pc = TP 316 := by simp only [hs5d, SymState.toState_pc, vrSymHtDw.res, E.eval]; decide
  have hregs5 : RegsPreserved [.x10] u s5 := SymState.regsPreserved vrPresHtDw u _
  have hmem5 : ∀ a, s5.getMem a = u.getMem a := SymState.memEq_of_nil vrMemNilHtDw u _
  have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 l := by
    simp only [hs5d, SymState.toState_getReg, vrSymHtDw.res, RegFile.get, E.eval, hu3]
  -- [316] call decode_wots
  have hstJ := vrCallDw s5 hpc5
  set s6 := (s5.setReg .x1 (TP 317)).setPC AutoLayout.VR_PC_decode_wots with hs6d
  have hm6 : ∀ a, s6.getMem a = u.getMem a := fun a => by
    rw [hs6d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem5]
  have hs6_10 : s6.getReg .x10 = BitVec.ofNat 64 l := by
    rw [hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_10]
  have hpar6 : HtParamsTableAt s6 :=
    htParams_of_memEqOutside (ranges := []) hparU (fun a _ => hm6 a) (fun _ h => by simp at h)
  obtain ⟨s7, nDw, cDw, hstDwR, hnDw, hcDw, hpc7', hdwSome, hdwNone, hregs7, hmem7⟩ :=
    decodeWots_spec codeAt_decodeWots_verify l hl4 wAns s6 rfl hs6_10 hpar6
      (by rw [hm6]; exact hHu.1) (by rw [hm6]; exact hHu.2.1) (by rw [hm6]; exact hHu.2.2.1)
  have hpc7 : s7.pc = TP 317 := by
    rw [hpc7', hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
  -- [317] beqz a0, retry
  have hstChk : Steps verifyImage s7 1 1 _ := symRun_reloc vrSymHtChk vrIndepHtChk hsubChk s7 hpc7 trivial
  set s8 := vrSymHtChk.res.st.toState s7 (vrSymHtChk.res.pc.eval s7 + (TP 317 - 0x1000#64)) with hs8d
  have hregs8 : RegsPreserved [] s7 s8 := SymState.regsPreserved vrPresHtChk s7 _
  have hmem8 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil vrMemNilHtChk s7 _
  have hDwAll : Steps verifyImage u (1 + 1 + nDw + 1) (1 + 1 + cDw + 1) s8 :=
    Steps.of_eq (((hstDw.trans hstJ).trans hstDwR).trans hstChk) (by omega) (by omega)
  have hregs_u8 : RegsPreserved (.x1 :: decodeWotsClob) u s8 := by
    refine RegsPreserved.trans_same ?_ (hregs8.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs7.mono (by decide))
    refine RegsPreserved.trans_same ?_ ((setReg_regsPreserved (by decide) s5 _).trans
      (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp))
    exact hregs5.mono (by decide)
  have hmem_u8 : MemEqOutside decodeWotsMem u s8 := by
    intro a ha; rw [hmem8, hmem7 a ha, hm6]
  refine ⟨s8, _, _, hDwAll, by omega, by omega, hregs_u8, hmem_u8, ?_⟩
  cases hdw : decodeHWots l wAns with
  | none =>
    have h7_10 : s7.getReg .x10 = 0#64 := hdwNone hdw
    show s8.pc = TP 340
    simp only [hs8d, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, h7_10,
      beq_self_eq_true, ↓reduceIte]
    decide
  | some vHt =>
    obtain ⟨h7_10, h7_11, h7dig⟩ := hdwSome vHt hdw
    refine ⟨?_, ?_, ?_⟩
    · simp only [hs8d, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, h7_10,
        show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
      decide
    · rw [hregs8 .x11 (by decide)]; exact h7_11
    · intro ci hci
      have hgb : s8.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) =
          s7.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
        unfold MachineState.getByte; rw [hmem8]
      rw [hgb]; exact h7dig ci hci

/-- The retry stub up to its `bltu` (`0x1550`, `10` instructions): `CTRS[l + 1] += 0x4a000`, then back to
    `ver_ht_loop` if the new candidate is below `bound` (`HT_PARAMS[l] + 64`), else fall through to `ver_fail` (`TP 350`). -/
private theorem htRetry_steps (l cv bound : Nat) (s : MachineState) (hl : l < 4) (hcv : cv < 2 ^ 24)
    (hb : bound < 2 ^ 24)
    (hpc : s.pc = TP 340) (hs3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hs26 : s.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l))
    (hpar8 : s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64) = BitVec.ofNat 64 bound)
    (hcell : s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) = BitVec.ofNat 64 cv) :
    ∃ t : MachineState, Steps verifyImage s 10 10 t ∧
      t.pc = (if cv + 303104 < bound then TP 265 else TP 350) ∧
      RegsPreserved [.x5, .x6, .x7] s t ∧
      (∀ a, t.getMem a = if a = BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) then BitVec.ofNat 64 (cv + 303104)
        else s.getMem a) := by
  have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have hcaddr : BitVec.ofNat 64 l <<< 3 + 4952#64 = BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) := by
    interval_cases l <;> decide
  have hsum : BitVec.ofNat 64 cv + 303104#64 = BitVec.ofNat 64 (cv + 303104) := by
    rw [show (303104#64 : Word) = BitVec.ofNat 64 303104 from rfl, bv_ofNat_add]
  have hoblA : vrSymRetryA.res.obligs s := by
    simp only [Result.obligs, vrSymRetryA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3, hsh3]
    interval_cases l <;> decide
  have hstA : Steps verifyImage s 8 8 _ := symRun_reloc vrSymRetryA vrIndepRetryA codeAt_retryA s hpc hoblA
  set s1 := vrSymRetryA.res.st.toState s (vrSymRetryA.res.pc.eval s + (TP 340 - 0x1000#64)) with hs1d
  have hpc1 : s1.pc = TP 348 := by
    simp only [hs1d, SymState.toState_pc, vrSymRetryA.res, E.eval]; decide
  have hs1_26 : s1.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    rw [SymState.regsPreserved vrPresRetryA s _ .x26 (by decide), hs26]
  have hs1_6 : s1.getReg .x6 = BitVec.ofNat 64 (cv + 303104) := by
    simp only [hs1d, SymState.toState_getReg, RegFile.get, vrSymRetryA.res, E.eval, BinOp.eval,
      hs3, hsh3, hcaddr, hcell, hsum]
  have hm1 : ∀ a, s1.getMem a = if a = BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) then BitVec.ofNat 64 (cv + 303104)
      else s.getMem a := by
    intro a
    simp only [hs1d, SymState.toState_getMem, vrSymRetryA.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3, hsh3,
      hcaddr, hcell, hsum]
  have hne_par : ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64 ≠ BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) := by
    interval_cases l <;> decide
  have hp8 : s1.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64) = BitVec.ofNat 64 bound := by
    rw [hm1, if_neg hne_par, hpar8]
  have hoblB : vrSymRetryB.res.obligs s1 := by
    simp only [Result.obligs, vrSymRetryB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_26]
    interval_cases l <;> decide
  have hstB : Steps verifyImage s1 2 2 _ := symRun_reloc vrSymRetryB vrIndepRetryB codeAt_retryB s1 hpc1 hoblB
  set t := vrSymRetryB.res.st.toState s1 (vrSymRetryB.res.pc.eval s1 + (TP 348 - 0x1000#64)) with htd
  refine ⟨t, hstA.trans hstB, ?_, ?_, ?_⟩
  · simp only [htd, SymState.toState_pc, vrSymRetryB.res, E.eval, CmpOp.eval, BinOp.eval, hs1_6, hs1_26, hp8]
    rw [bv_ofNat_ult_small (by omega) (by omega)]
    by_cases h : cv + 303104 < bound
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · exact (SymState.regsPreserved vrPresRetryA s _).trans (SymState.regsPreserved vrPresRetryB s1 _)
      (fun _ h => h) (by decide)
  · intro a
    rw [show t.getMem a = s1.getMem a from by simp only [htd, SymState.toState_getMem, vrSymRetryB.res, memEval]]
    exact hm1 a

private theorem htParamsBounds (l : Nat) (hl : l < 4) :
    14 + htOthBase l + htL l ≤ N_NARR ∧ 139 + htAuthBase l + htHeight l ≤ N_NARR ∧
    1 ≤ htHeight l ∧ htHeight l < 32 ∧ 1 ≤ htW l := by
  interval_cases l <;> decide

private theorem SimRun.of_eq' {image : Image} {s : MachineState} {α : Type}
    {i₁ i₂ : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (h : i₁ = i₂) (hr : SimRun image s i₂ m P) : SimRun image s i₁ m P := h ▸ hr

/-- **Counter resolution**: from `ver_ht_loop` with `CTRS[l + 1] = c0 + k · 0x4a000` (candidate `k`) and `fuel`
    candidates left (`k + fuel = HT_CANDS = 4`), the layer body and the retry stub lockstep-simulate
    `Scheme.resolveHWots … fuel k`: each candidate costs one `H_wots` query; the first whose answer decodes leaves
    `HtDecoded` at `[318]`, and after the last failure the stub falls through to `ver_fail`. -/
private theorem htResolve_spec (l remPos : Nat) (cur : Node × Node) (c0 : Nat)
    (hl4 : l < 4) (hremPos : remPos < 2 ^ 37) (hc0 : c0 < htWireRadix l) :
    ∀ (fuel k : Nat) (s : MachineState), 1 ≤ fuel → k + fuel = 4 →
      c0 + k * htWireRadix l < htMaxCtr l →
      s.pc = TP 265 → s.getReg .x3 = BitVec.ofNat 64 l → s.getReg .x4 = BitVec.ofNat 64 remPos →
      ChildAt s cur → HtParamsTableAt s →
      s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) = BitVec.ofNat 64 (c0 + k * htWireRadix l) →
      SimRun verifyImage s
        (resolveHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) c0 cur fuel k) (523 * fuel)
        (fun t res c => ResPost l remPos s t res ∧ c.steps ≤ 523 * fuel ∧ c.cycles ≤ 738 * fuel) := by
  have hr : htWireRadix l = 303104 := rfl
  have hecall_code : verifyTopCode[314]? = some 0x00000073#32 := rfl
  have hcellN : (BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) : Word).toNat = 0x1358 + 8 * l := by
    rw [bv_ofNat_toNat_small (by omega)]; omega
  have hresChild : ∀ r ∈ htResMem l, r.2 ≤ 0x2a40 ∨ 0x2a78 ≤ r.1 := by
    intro rng hrng
    simp only [htResMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  have hresPar : ∀ r ∈ htResMem l, r.2 ≤ 0x2c00 ∨ 0x2e00 ≤ r.1 := by
    intro rng hrng
    simp only [htResMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ fuel ih =>
    intro k s _ hk hc hpc hs3 hs4 hC hpar hcell
    have hmaxB : htMaxCtr l < 2 ^ 24 := Nat.lt_of_le_of_lt (htMaxCtr_le l) (by decide)
    have hctrB : c0 + k * htWireRadix l < 2 ^ 24 := by omega
    obtain ⟨s4, hst4, hpc4, hq4, hv4, hs4_5, hs4_12, hs4_8, hs4_18, hs4_19, hs4_20, hs4_21, hs4_26,
        hregs4, hmem4⟩ :=
      htPre_spec l remPos (c0 + k * htWireRadix l) cur s hl4 hremPos hctrB hpc hs3 hs4 hC hpar hcell
    have hpar4 : HtParamsTableAt s4 := htParams_of_memEqOutside hpar hmem4 (by decide)
    have hs4_3 : s4.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs4 .x3 (by decide), hs3]
    have hfEcall : fetch verifyImage s4 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at codeAt_verifyTop 314 _ hecall_code s4 hpc4, decode_ecall]
    have hPreHash := SimRun.steps_then hst4 (SimRun.of_hash hfEcall hs4_5 hv4 hq4)
    refine SimRun.of_eq' (resolveHWots_succ l _ _ c0 cur fuel k hc) ?_
    refine (SimRun.bind hPreHash (m₂ := 473 + 523 * fuel)
      (P₂ := fun _ _ _ t res c =>
        ResPost l remPos s t res ∧ c.steps ≤ 473 + 523 * fuel ∧ c.cycles ≤ 559 + 738 * fuel)
      (fun sH wAns _ ⟨_, ⟨hsH, _⟩, _, _⟩ _ => by
      subst hsH
      set u := writeHash s4 wAns with hu
      have hpcH : u.pc = TP 315 := by rw [hu, writeHash_pc, hpc4]; decide
      have hHu : HoutAt u wAns := HoutAt.writeHash wAns hs4_12
      have hmemU : MemEqOutside [(0x1200, 0x1220)] s4 u := writeHash_memEqOutside_hout s4 wAns hs4_12
      have hregsU : ∀ r, u.getReg r = s4.getReg r := fun r => by rw [hu, writeHash_getReg]
      have hparU : HtParamsTableAt u := htParams_of_memEqOutside hpar4 hmemU (by decide)
      obtain ⟨s8, n8, c8, hst8, hn8, hc8, hregs8, hmem8, hmatch8⟩ :=
        htDecode_steps l wAns u hl4 hpcH hHu hparU (by rw [hregsU, hs4_3])
      -- frames `s → s8`
      have hmem_s8 : MemEqOutside (htResMem l) s s8 := by
        intro a ha
        have h1 := ha (0x1000, 0x1040) (by simp [htResMem])
        have h2 := ha (0x1200, 0x1220) (by simp [htResMem])
        have h3 := ha (0x1300, 0x1318) (by simp [htResMem])
        rw [hmem8 a (fun rng hrng => by
              simp only [decodeWotsMem, List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact h3),
          hmemU a (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact h2),
          hmem4 a (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact h1)]
      have hregs48 : RegsPreserved (.x1 :: decodeWotsClob) s4 s8 := fun r hr => (hregs8 r hr).trans (hregsU r)
      have hregs_s8 : RegsPreserved htAttClob s s8 := hregs4.trans hregs48 (by decide) (by decide)
      cases hdw : decodeHWots l wAns with
      | some vHt =>
        rw [hdw] at hmatch8
        obtain ⟨hpc8, h8_11, h8dig⟩ := hmatch8
        refine (SimRun.of_steps_val (some vHt) hst8).conseq (m₂ := 473 + 523 * fuel) (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        refine ⟨⟨hmem_s8, hregs_s8, ?_⟩, by dsimp only; omega, by dsimp only; omega⟩
        exact ⟨hpc8, decodeHWots_valid hdw, h8_11, h8dig,
          by rw [hregs_s8 .x3 (by decide), hs3],
          by rw [hregs48 .x8 (by decide), hs4_8],
          by rw [hregs48 .x18 (by decide), hs4_18],
          by rw [hregs48 .x19 (by decide), hs4_19],
          by rw [hregs48 .x20 (by decide), hs4_20],
          by rw [hregs48 .x21 (by decide), hs4_21],
          by rw [hregs48 .x26 (by decide), hs4_26]⟩
      | none =>
        rw [hdw] at hmatch8
        have hpc8 : s8.pc = TP 340 := hmatch8
        have hs8_3 : s8.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs_s8 .x3 (by decide), hs3]
        have hs8_26 : s8.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
          rw [hregs48 .x26 (by decide), hs4_26]
        have hpar8 := htParams_of_memEqOutside hpar hmem_s8 (fun rng hrng => by
          simp only [htResMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)
        obtain ⟨_, _, _, _, _, _, _, _, hp64, _, _, _⟩ := hpar8 l hl4
        have hcell8 : s8.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) =
            BitVec.ofNat 64 (c0 + k * htWireRadix l) := by
          rw [hmem8 _ (fun rng hrng => by
                simp only [decodeWotsMem, List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
                rw [hcellN]; dsimp only; omega),
            hmemU _ (fun rng hrng => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
                rw [hcellN]; dsimp only; omega),
            hmem4 _ (fun rng hrng => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
                rw [hcellN]; dsimp only; omega)]
          exact hcell
        obtain ⟨s9, hst9, hpc9, hregs9, hm9⟩ :=
          htRetry_steps l (c0 + k * htWireRadix l) (htMaxCtr l) s8 hl4 hctrB
            hmaxB hpc8 hs8_3 hs8_26 hp64 hcell8
        have hmem_s9 : MemEqOutside (htResMem l) s s9 := by
          intro a ha
          have h4 := ha (0x1358 + 8 * l, 0x1360 + 8 * l) (by simp [htResMem])
          rw [hm9, if_neg (fun he => by rw [he, hcellN] at h4; dsimp only at h4; omega)]
          exact hmem_s8 a ha
        have hregs_s9 : RegsPreserved htAttClob s s9 := hregs_s8.trans hregs9 (fun _ h => h) (by decide)
        have hnext_eq : c0 + k * htWireRadix l + 303104 = c0 + (k + 1) * htWireRadix l := by
          rw [hr]; omega
        by_cases hnext : c0 + (k + 1) * htWireRadix l < htMaxCtr l
        · have hfne : fuel ≠ 0 := by
            rintro rfl
            have hmc := htMaxCtr_le_cands l
            rw [show k + 1 = HT_CANDS from by unfold HT_CANDS; omega] at hnext
            omega
          have hpc9' : s9.pc = TP 265 := by
            rw [hpc9, hnext_eq, if_pos hnext]
          have hcell9 : s9.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) =
              BitVec.ofNat 64 (c0 + (k + 1) * htWireRadix l) := by
            rw [hm9, if_pos rfl, hnext_eq]
          have hrec := ih (k + 1) s9 (by omega) (by omega) hnext hpc9'
            (by rw [hregs_s9 .x3 (by decide), hs3]) (by rw [hregs_s9 .x4 (by decide), hs4])
            (ChildAt.of_memEqOutside hmem_s9 hresChild hC)
            (htParams_of_memEqOutside hpar hmem_s9 hresPar) hcell9
          refine (SimRun.steps_then (hst8.trans hst9) hrec).conseq (m₂ := 473 + 523 * fuel) (by omega) ?_
          rintro t res c ⟨c', ⟨⟨hmemT, hregsT, hmatchT⟩, hstT, hcyT⟩, _, rfl⟩ _
          exact ⟨⟨fun a ha => by rw [hmemT a ha, hmem_s9 a ha],
            hregs_s9.trans hregsT (fun _ h => h) (fun _ h => h), hmatchT⟩,
            by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
        · have hpc9' : s9.pc = AutoLayout.VR_PC_ver_fail := by
            rw [hpc9, hnext_eq, if_neg hnext]; decide
          refine SimRun.of_eq' (resolveHWots_of_ge l _ _ c0 cur fuel (k + 1) hnext) ?_
          refine (SimRun.of_steps_val (none : Option WotsDigits) (hst8.trans hst9)).conseq
            (m₂ := 473 + 523 * fuel) (by omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          exact ⟨⟨hmem_s9, hregs_s9, hpc9'⟩, by dsimp only; omega, by dsimp only; omega⟩)).conseq
      (m₂ := 523 * (fuel + 1)) (by omega) ?_
    rintro t res cost ⟨sHash, wAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hpost, hst2, hcy2⟩, _, rfl⟩ _
    refine ⟨hpost, ?_, ?_⟩
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add, blocks_wireHWots, ORACLE_QUERY_RISCV_CYCLES] at *; omega

/-- **`ver_ht_loop` spec**: exact lockstep simulation of the `d = 4` hypertree loop of `verify`'s
    `_start` against `Scheme.verifyHtLoop p rem remPos cur` (`cur` = ordered merged-root children at
    `CHILD`). The counters of the layers `≥ l` are `unpack_sig`'s; each layer first resolves its counter
    (`htResolve_spec`). -/
theorem verHtLoop_spec (p : ParsedSig) (sp : Word)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < htWireRadix l.val) :
    ∀ (rem l remPos : Nat) (cur : Node × Node) (s : MachineState),
      1 ≤ rem → l + rem = D_LAYERS → remPos < 2 ^ 37 →
      s.pc = AutoLayout.VR_PC_ver_ht_loop →
      s.getReg .x2 = sp →
      s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x4 = BitVec.ofNat 64 remPos →
<<<<<<< tail8
      ChildAt s cur → HtInvFrom l p s →
      -- Tail7: against `verifyHtLoop7`.
      SimRun verifyImage s (Tail7.verifyHtLoop7 p rem remPos cur) (htLoopMaxSteps rem l)
||||||| parent403
      ChildAt s cur → HtInvFrom l p s →
      SimRun verifyImage s (verifyHtLoop p rem remPos cur) (htLoopMaxSteps rem l)
=======
      ChildAt s cur → HtInvFrom p l s →
      SimRun verifyImage s (verifyHtLoop p rem remPos cur) (htLoopMaxSteps rem l)
>>>>>>> parent883
        (fun t res cost =>
          MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
          cost.steps ≤ htLoopMaxSteps rem l ∧ cost.cycles ≤ htLoopMaxCycles rem l ∧
          match res with
          | none => t.pc = AutoLayout.VR_PC_ver_fail
          | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) ∧ HoutAt t topRoot) := by
  have hsubPreA : CodeAt verifyImage (TP 318) vrBlkHtPreA :=
    CodeAt.sub codeAt_verifyTop 318 2 (by rw [verifyTopCode_len]; decide)
  have hsubPreB : CodeAt verifyImage (TP 320) vrBlkHtPreB :=
    CodeAt.sub codeAt_verifyTop 320 4 (by rw [verifyTopCode_len]; decide)
  have hsubPost : CodeAt verifyImage (TP 325) vrBlkHtPost :=
    CodeAt.sub codeAt_verifyTop 325 4 (by rw [verifyTopCode_len]; decide)
  have hspN : sp.toNat < 2 ^ 64 := sp.isLt
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro l remPos cur s _ hlrem hremPos hpc hsp hs3 hs4 hC hinv
    have hlD : l < D_LAYERS := by unfold D_LAYERS at *; omega
    have hl4 : l < 4 := hlD
    have hl_eq : D_LAYERS - (rem' + 1) = l := by omega
    obtain ⟨hob, hab, hhl_ge, hhl_lt, hw1⟩ := htParamsBounds l hl4
    have hhl_le : htHeight l ≤ 10 := by interval_cases l <;> decide
    have hleaf_lt : remPos % 2 ^ htHeight l < 4096 :=
<<<<<<< tail8
      lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (by interval_cases l <;> decide)
    have hob : (13 + htOthBase l) + htL l ≤ N_NARR := by interval_cases l <;> decide
    have hab : (141 + htAuthBase l) + htHeight l ≤ N_NARR := by interval_cases l <;> decide
    have hab_lt : 141 + htAuthBase l < N_NARR := by omega
    have hw1 : 1 ≤ htW l := by interval_cases l <;> decide
    -- Unfold one iteration of `verifyHtLoop7` (Tail7)
    unfold Tail7.verifyHtLoop7; dsimp only
    simp only [hldef]
    let Ptail : MachineState → Option (BitVec 256) → ExecCost → Prop := fun t res c =>
||||||| parent403
      lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (by interval_cases l <;> decide)
    have hob : (13 + htOthBase l) + htL l ≤ N_NARR := by interval_cases l <;> decide
    have hab : (141 + htAuthBase l) + htHeight l ≤ N_NARR := by interval_cases l <;> decide
    have hab_lt : 141 + htAuthBase l < N_NARR := by omega
    have hw1 : 1 ≤ htW l := by interval_cases l <;> decide
    -- Unfold one iteration of `verifyHtLoop`
    unfold verifyHtLoop; dsimp only
    simp only [hldef]
    let Ptail : MachineState → Option (BitVec 256) → ExecCost → Prop := fun t res c =>
=======
      lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (le_trans (Nat.pow_le_pow_right (by decide) hhl_le) (by decide))
    have hcell0 : s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) =
        BitVec.ofNat 64 (p.ctrsHt ⟨l, hlD⟩ + 0 * htWireRadix l) := by
      rw [Nat.zero_mul, Nat.add_zero]; exact hinv.2.2 ⟨l, hlD⟩ le_rfl
    have hRes := htResolve_spec l remPos cur (p.ctrsHt ⟨l, hlD⟩) hl4 hremPos (hctrs ⟨l, hlD⟩) 4 0 s
      (by decide) (by decide)
      (by rw [Nat.zero_mul, Nat.add_zero]; exact lt_of_lt_of_le (hctrs ⟨l, hlD⟩) (htWireRadix_le l))
      (by rw [hpc]; decide) hs3 hs4 hC hinv.2.1 hcell0
    unfold verifyHtLoop
    simp only [hl_eq]
    let Pht2 : MachineState → Option (BitVec 256) → ExecCost → Prop := fun t res c =>
>>>>>>> parent883
      MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
      c.steps ≤ (htLayerMaxSteps l - 2092) + htLoopMaxSteps rem' (l + 1) ∧
      c.cycles ≤ (htLayerMaxCycles l - 2952) + htLoopMaxCycles rem' (l + 1) ∧
      match res with
      | none => t.pc = AutoLayout.VR_PC_ver_fail
<<<<<<< tail8
      | some topRoot => t.pc = TP 357 ∧ HoutAt t topRoot
    refine (SimRun.bind hHashRun (m₂ := htLoopMaxSteps (rem' + 1) l - 51) (P₂ := fun _ _ _ => Ptail)
      (fun u wAns _ ⟨huEq, _⟩ _ => by
        subst huEq
        set u := writeHash s4 wAns with huDef
        have hpcU : u.pc = TP 322 := by rw [huDef, writeHash_pc, hpc4]; decide
        have hregsU : ∀ r, u.getReg r = s4.getReg r := fun r => by
          rw [huDef, writeHash_getReg]
        have hmemU : MemEqOutside [(0x1200, 0x1220)] s4 u := by
          apply writeHash_memEqOutside s4 wAns
          intro k hk addr haddr
          rw [h12_4]
          have ha := haddr (0x1200, 0x1220) List.mem_cons_self
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl <;> intro heq <;> rw [heq] at ha <;> revert ha <;> decide
        have hinvU : HtInvFrom l p u := hinv4.of_memEqOutside hmemU htSafe_hout
        have hmem_s_u : MemEqOutside (verHtMem sp) s u := by
          have h4' := MemEqOutside.mono hmem4 (cover_hbuf sp)
          have hu' : MemEqOutside (verHtMem sp) s4 u := MemEqOutside.mono hmemU (cover_one (by simp [verHtMem]))
          intro a ha; rw [hu' a ha, h4' a ha]
        -- [322] addi a0, gp, 0
        have hst5 : Steps verifyImage u 1 1 _ := symRun_reloc vrSymHtDw vrIndepHtDw hsubDw u hpcU trivial
        set s5 := vrSymHtDw.res.st.toState u (vrSymHtDw.res.pc.eval u + (TP 322 - 0x1000#64)) with hs5d
        have hpc5 : s5.pc = TP 323 := by simp only [hs5d, SymState.toState_pc, vrSymHtDw.res, E.eval]; decide
        have hregs5 : RegsPreserved [.x10] u s5 := SymState.regsPreserved vrPresHtDw u _
        have hmem5 : ∀ a, s5.getMem a = u.getMem a := SymState.memEq_of_nil vrMemNilHtDw u _
        have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 l := by
          simp only [hs5d, SymState.toState_getReg, vrSymHtDw.res, RegFile.get, E.eval, BinOp.eval, hregsU, hs4_3, BitVec.add_zero]
        -- [323] call check_hwots_carry
        have hstJ1 := vrCallChc s5 hpc5
        set s6 := (s5.setReg .x1 (TP 324)).setPC AutoLayout.VR_PC_check_hwots_carry with hs6d
        have hregsJ1 : RegsPreserved [.x1] s5 s6 :=
          (setReg_regsPreserved (by decide) s5 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        have hmem6 : ∀ a, s6.getMem a = u.getMem a := fun a => by
          rw [hs6d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem5]
        have hs6_10 : s6.getReg .x10 = BitVec.ofNat 64 l := (hregsJ1 .x10 (by decide)).trans hs5_10
        have hs6_ra : s6.getReg .x1 = TP 324 := by
          rw [hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
        have h6ht : HtParamsTableAt s6 :=
          htParams_of_memEqOutside (ranges := []) hinvU.2.1 (fun a _ => hmem6 a) (by intro _ h; cases h)
        have hwh := writeHash_getMem_words s4 wAns
        rw [h12_4] at hwh
        have h6m0 : s6.getMem ADDR_HOUT = wAns.extractLsb' 0 64 := (hmem6 _).trans hwh.1
        have h6m1 : s6.getMem (ADDR_HOUT + 8#64) = wAns.extractLsb' 64 64 := (hmem6 _).trans hwh.2.1
        have h6m2 : s6.getMem (ADDR_HOUT + 16#64) = wAns.extractLsb' 128 64 := (hmem6 _).trans hwh.2.2.1
        obtain ⟨kChc, cChc, s7, hkChc, hcChc, hstChc, hpc7, hs7_10, hs7_ok, hregs7, hmem7⟩ :=
          checkHwotsCarry_spec codeAt_checkHwotsCarry_verify l hl4 wAns s6 rfl hs6_10 h6ht h6m0 h6m1 h6m2
        have hpc7' : s7.pc = TP 324 := by rw [hpc7, hs6_ra]; decide
        have hmem7u : ∀ a, s7.getMem a = u.getMem a := fun a => (hmem7 a).trans (hmem6 a)
        -- [324] beqz a0, ver_fail
        have hst8 : Steps verifyImage s7 1 1 _ := symRun_reloc vrSymHtChk vrIndepHtChk hsubChk s7 hpc7' trivial
        set s8 := vrSymHtChk.res.st.toState s7 (vrSymHtChk.res.pc.eval s7 + (TP 324 - 0x1000#64)) with hs8d
        have hregs8 : RegsPreserved [] s7 s8 := SymState.regsPreserved vrPresHtChk s7 _
        have hmem8 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil vrMemNilHtChk s7 _
        have hmem8u : ∀ a, s8.getMem a = u.getMem a := fun a => (hmem8 a).trans (hmem7u a)
        have hChcAll : Steps verifyImage u (1 + 1 + kChc + 1) (1 + 1 + cChc + 1) s8 :=
          Steps.of_eq (((hst5.trans hstJ1).trans hstChc).trans hst8) rfl rfl
        have hregs_u8 : RegsPreserved (.x1 :: checkHwotsCarryClob) u s8 := by
          refine RegsPreserved.trans_same ?_ (hregs8.mono (by decide))
          refine RegsPreserved.trans_same ?_ (hregs7.mono (by decide))
          exact RegsPreserved.trans_same (hregs5.mono (by decide)) (hregsJ1.mono (by decide))
        have hinv8 : HtInvFrom l p s8 := hinvU.of_memEq hmem8u
        -- Branch on `hwotsCarryOk l wAns`
        by_cases hok : hwotsCarryOk l wAns
        · -- Accepted `H_wots`
          have hdw : decodeHWotsCarry l wAns =
              some (unrankWots l (hWotsX136 wAns % N_HTX l), (hWotsX136 wAns / N_HTX l) % htCarryT l) := by
            unfold decodeHWotsCarry
            exact if_pos hok
          rw [hdw]; dsimp only
          set rank := hWotsX136 wAns % N_HTX l
          set carry := (hWotsX136 wAns / N_HTX l) % htCarryT l
          set vHt := unrankWots l rank
          have hrank_lt : rank < N_HTX l := Nat.mod_lt _ (by interval_cases l <;> decide)
          have hcarry_lt : carry < htCarryT l := Nat.mod_lt _ (htCarryT_pos l)
          have hkChc' : kChc ≤ 44 := by simpa [hok] using hkChc
          have hcChc' : cChc ≤ 62 := by simpa [hok] using hcChc
          obtain ⟨hs7_11, hs7_12, hs7_13⟩ := hs7_ok hok
          have hs7_10' : s7.getReg .x10 = 1#64 := by simpa [hok] using hs7_10
          have hpc8 : s8.pc = TP 325 := by
            simp only [hs8d, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, hs7_10']; decide
          have hs8_11 : s8.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64) :=
            (hregs8 .x11 (by decide)).trans hs7_11
          have hs8_12 : s8.getReg .x12 = BitVec.ofNat 64 carry :=
            (hregs8 .x12 (by decide)).trans hs7_12
          have hs8_13 : s8.getReg .x13 = BitVec.ofNat 64 (rank / 2 ^ 64) :=
            (hregs8 .x13 (by decide)).trans hs7_13
          have hs8_8 : s8.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) := by
            rw [hregs_u8 .x8 (by decide), hregsU, hs4_8]
          have hs8_26 : s8.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
            rw [hregs_u8 .x26 (by decide), hregsU, hs4_26]
          have hs8_3 : s8.getReg .x3 = BitVec.ofNat 64 l := by
            rw [hregs_u8 .x3 (by decide), hregsU, hs4_3]
          have hs8_2 : s8.getReg .x2 = sp := by
            rw [hregs_u8 .x2 (by decide), hregsU, hs4_2]
          -- [325..340] `htCarrySplice_spec`
          have hnav8 : NarrAtVerPost38 s8 (141 + htAuthBase l) ((htAuthOf p l).getD 0 0) := by
            have hhead : (htAuthOf p l).getD 0 0 = BgsTree.narrNodeOf p (141 + htAuthBase l) := by
              rw [htAuthOf_head p hl4]
              unfold BgsTree.narrNodeOf
              have h1 : ¬ (141 + htAuthBase l < 12) := by omega
              have h2 : 141 + htAuthBase l ≠ 12 := by omega
              have h3 : ¬ (141 + htAuthBase l < 141) := by omega
              have h4 : 141 + htAuthBase l < 181 := by unfold N_NARR at hab_lt; omega
              simp [h1, h2, h3, h4]
            rw [hhead]
            exact hinv8.1 (141 + htAuthBase l) hab_lt (fun l' hl' => htAuthBase_ne_of_lt hl4 hl')
          have hCarrySpec := htCarrySplice_spec l hl4 ((htAuthOf p l).getD 0 0) carry
            (hauth0 l hl4) hcarry_lt s8 hpc8 hs8_12 hs8_8 hs8_26 hinv8.2.1 hnav8
          cases hrec : auth0Reconstruct l ((htAuthOf p l).getD 0 0) carry with
          | none =>
            rw [hrec] at hCarrySpec; dsimp only at hCarrySpec
            obtain ⟨s9f, hstCf, hpc9f, hrCf, hmCf⟩ := hCarrySpec
            have hAllF : Steps verifyImage u (1 + 1 + kChc + 1 + 17) (1 + 1 + cChc + 1 + 20) s9f :=
              Steps.of_eq (hChcAll.trans hstCf) rfl rfl
            refine (SimRun.of_steps_val none hAllF).conseq (m₂ := htLoopMaxSteps (rem' + 1) l - 51)
              (by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega) ?_
            rintro t res c ⟨rfl, rfl, rfl⟩ _
            refine ⟨fun a ha => by rw [hmCf a, hmem8u a, hmem_s_u a ha],
              by rw [hrCf .x2 (by decide), hs8_2],
              by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega,
              by simp only [htLoopMaxCycles, ORACLE_QUERY_RISCV_CYCLES]
                 have := htLayerMaxCycles_ge l; omega,
              hpc9f⟩
          | some auth0 =>
            rw [hrec] at hCarrySpec; dsimp only at hCarrySpec
            obtain ⟨s9c, hstC, hpc9c, h9cAuth0, hs9c_22, hs9c_23, hrC, hmC⟩ := hCarrySpec
            have hmem9c_out : MemEqOutside [(0x3000, 0x46a0)] s8 s9c := by
              intro a ha
              have h1 := ha (0x3000, 0x46a0) (by simp)
              have hne : ∀ k < 32, a ≠ narrW (141 + htAuthBase l) k := fun k hk heq => by
                rw [heq, narrW_toNat hab_lt hk] at h1; unfold N_NARR at hab_lt; omega
              exact hmC a (hne 0 (by decide)) (hne 8 (by decide)) (hne 16 (by decide))
            have hpar9c : HtParamsTableAt s9c :=
              htParams_of_memEqOutside hinv8.2.1 hmem9c_out (by intro r hr; simp at hr; rcases hr with ⟨rfl, rfl⟩; decide)
            have hctr9c : CtrsHtAt p s9c :=
              ctrsHt_of_memEqOutside hinv8.2.2.1 hmem9c_out (by intro r hr; simp at hr; rcases hr with ⟨rfl, rfl⟩; decide)
            have hdp0_9c : WotsDpTableAt 0 s9c :=
              WotsDpTableAt.of_memEqOutside hinv8.2.2.2.1 hmem9c_out (by intro r hr; simp at hr; rcases hr with ⟨rfl, rfl⟩; unfold wotsGrpDpBase wotsGrpEnd; decide)
            have hdp1_9c : WotsDpTableAt 1 s9c :=
              WotsDpTableAt.of_memEqOutside hinv8.2.2.2.2 hmem9c_out (by intro r hr; simp at hr; rcases hr with ⟨rfl, rfl⟩; unfold wotsGrpDpBase wotsGrpEnd; decide)
            have hnarr9c_from : NarrSigFrom (l + 1) s9c p := by
              intro i hi hne
              have hneL : i ≠ 141 + htAuthBase l := hne l (by omega)
              have hnePrev : ∀ l' < l, i ≠ 141 + htAuthBase l' := fun l' hl' => hne l' (by omega)
              have hprev := hinv8.1 i hi hnePrev
              have hneqW : ∀ k < 32, ∀ k' < 32, narrW i k ≠ narrW (141 + htAuthBase l) k' := fun k hk k' hk' heq => by
                have := congrArg BitVec.toNat heq
                rw [narrW_toNat hi hk, narrW_toNat hab_lt hk'] at this; omega
              have hget : ∀ k < 32, s9c.getMem (narrW i k) = s8.getMem (narrW i k) := fun k hk =>
                hmC (narrW i k) (hneqW k hk 0 (by decide)) (hneqW k hk 8 (by decide)) (hneqW k hk 16 (by decide))
              unfold NarrAtVerPost38 at hprev ⊢
              by_cases hi180 : i = 180
              · subst hi180
                simp only [↓reduceIte] at hprev ⊢
                exact ⟨(hget 0 (by decide)).trans hprev.1, (hget 8 (by decide)).trans hprev.2.1,
                  (hget 16 (by decide)).trans hprev.2.2⟩
              · rw [if_neg hi180] at hprev ⊢
                unfold NarrAtVer at hprev ⊢
                cases hc : narrCarryLayer i <;> simp only [hc, hi180, ↓reduceIte] at hprev ⊢
                · exact ⟨(hget 0 (by decide)).trans hprev.1, (hget 8 (by decide)).trans hprev.2.1,
                    (hget 16 (by decide)).trans hprev.2.2⟩
                · exact ⟨(hget 0 (by decide)).trans hprev.1, (hget 8 (by decide)).trans hprev.2.1,
                    (hget 16 (by decide)).trans hprev.2.2⟩
            have hinv9c : HtInvFrom (l + 1) p s9c := ⟨hnarr9c_from, hpar9c, hctr9c, hdp0_9c, hdp1_9c⟩
            have hs9c_3 : s9c.getReg .x3 = BitVec.ofNat 64 l := (hrC .x3 (by decide)).trans hs8_3
            have hs9c_2 : s9c.getReg .x2 = sp := (hrC .x2 (by decide)).trans hs8_2
            have hs9c_22' : s9c.getReg .x22 = BitVec.ofNat 64 (rank % 2 ^ 64) := hs9c_22.trans hs8_11
            have hs9c_23' : s9c.getReg .x23 = BitVec.ofNat 64 (rank / 2 ^ 64) := hs9c_23.trans hs8_13
            -- [341..343] a0 = gp, a1 = s6 (rank_lo), a2 = s7 (rank_hi)
            have hstUnrPre : Steps verifyImage s9c 3 3 _ :=
              symRun_reloc vrSymHtUnrPre vrIndepHtUnrPre hsubUnrPre s9c hpc9c trivial
            set s9u := vrSymHtUnrPre.res.st.toState s9c (vrSymHtUnrPre.res.pc.eval s9c + (TP 341 - 0x1000#64)) with hs9ud
            have hpc9u : s9u.pc = TP 344 := by
              simp only [hs9ud, SymState.toState_pc, vrSymHtUnrPre.res, E.eval]; decide
            have hregs9u : RegsPreserved [.x10, .x11, .x12] s9c s9u := SymState.regsPreserved vrPresHtUnrPre s9c _
            have hmem9u : ∀ a, s9u.getMem a = s9c.getMem a := SymState.memEq_of_nil vrMemNilHtUnrPre s9c _
            have hs9u_10 : s9u.getReg .x10 = BitVec.ofNat 64 l := by
              simp only [hs9ud, SymState.toState_getReg, vrSymHtUnrPre.res, RegFile.get, E.eval, BinOp.eval, hs9c_3, BitVec.add_zero]
            have hs9u_11 : s9u.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64) := by
              simp only [hs9ud, SymState.toState_getReg, vrSymHtUnrPre.res, RegFile.get, E.eval, BinOp.eval, hs9c_22', BitVec.add_zero]
            have hs9u_12 : s9u.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64) := by
              simp only [hs9ud, SymState.toState_getReg, vrSymHtUnrPre.res, RegFile.get, E.eval, BinOp.eval, hs9c_23', BitVec.add_zero]
            -- [344] call wots_unrank
            have hstJUnr := vrCallUnr s9u hpc9u
            set s9j := (s9u.setReg .x1 (TP 345)).setPC AutoLayout.VR_PC_wots_unrank with hs9jd
            have hregsJUnr : RegsPreserved [.x1] s9u s9j :=
              (setReg_regsPreserved (by decide) s9u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
            have hmem9j : ∀ a, s9j.getMem a = s9c.getMem a := fun a => by
              rw [hs9jd, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem9u]
            have hinv9j : HtInvFrom (l + 1) p s9j := hinv9c.of_memEq hmem9j
            have hs9j_2 : s9j.getReg .x2 = sp :=
              (hregsJUnr .x2 (by decide)).trans ((hregs9u .x2 (by decide)).trans hs9c_2)
            have hs9j_ra : s9j.getReg .x1 = TP 345 := by
              rw [hs9jd, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
            have hpar9jl := hinv9j.2.1 l hl4
            dsimp only at hpar9jl
            obtain ⟨_, _, _, _, hmNlo, hmNhi, _, _, _, _, _, _, _, _, _, _⟩ := hpar9jl
            obtain ⟨kUnr, cUnr, s9w, hkUnr, hcUnr, hstUnr, hpc9w, hs9w_10, hregs9w, hmem9w, h9wDig⟩ :=
              wotsUnrank_spec_verify l rank hl4 hrank_lt s9j rfl (wotsDp_of_htInv hinv9j)
                (by rw [hs9j_2]; exact hsp_ok) hmNlo hmNhi
                ((hregsJUnr .x10 (by decide)).trans hs9u_10)
                ((hregsJUnr .x11 (by decide)).trans hs9u_11)
                ((hregsJUnr .x12 (by decide)).trans hs9u_12)
            rw [hs9j_2] at hmem9w
            have hpc9w' : s9w.pc = TP 345 := by rw [hpc9w, hs9j_ra]; decide
            have hinv9w : HtInvFrom (l + 1) p s9w := hinv9j.of_memEqOutside hmem9w (htSafe_unr hsp_lo_unr)
            -- [345..347] store step1Idx (a0) to 0x1380 (`ADDR_CTRS + 48`)
            have hoblA : vrSymHtPreA.res.obligs s9w := by
              simp only [Result.obligs, vrSymHtPreA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
            have hstPA : Steps verifyImage s9w 3 3 _ :=
              symRun_reloc vrSymHtPreA vrIndepHtPreA hsubPreA s9w hpc9w' hoblA
            set s9a := vrSymHtPreA.res.st.toState s9w (vrSymHtPreA.res.pc.eval s9w + (TP 345 - 0x1000#64)) with hs9ad
            have hpc9a : s9a.pc = TP 348 := by
              simp only [hs9ad, SymState.toState_pc, vrSymHtPreA.res, E.eval]; decide
            have hregs9a : RegsPreserved [.x5] s9w s9a := SymState.regsPreserved vrPresHtPreA s9w _
            have hmem9a : MemEqOutside [(0x1380, 0x1388)] s9w s9a := by
              apply SymState.memEqOutside
              intro kv hkv a ha
              have ha' := ha (0x1380, 0x1388) List.mem_cons_self
              simp only [vrSymHtPreA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
              subst hkv; intro heq; simp only [Addr.eval] at heq; rw [heq] at ha'; revert ha'; decide
            have hs9a_ctr : s9a.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 (step1Idx l vHt) := by
              simp only [hs9ad, SymState.toState_getMem, vrSymHtPreA.res, memEval, Addr.eval, E.eval, BinOp.eval, hs9w_10]
              rw [if_pos (by decide)]
            have hinv9a : HtInvFrom (l + 1) p s9a := hinv9w.of_memEqOutside hmem9a htSafe_preA
            -- [348..351] s1 = gp, s8 = L, s9 = w - 1
            have hs9a_26 : s9a.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
              rw [hregs9a .x26 (by decide), hregs9w .x26 (by decide), hregsJUnr .x26 (by decide),
                hregs9u .x26 (by decide), hrC .x26 (by decide), hs8_26]
            have hs9a_3 : s9a.getReg .x3 = BitVec.ofNat 64 l := by
              rw [hregs9a .x3 (by decide), hregs9w .x3 (by decide), hregsJUnr .x3 (by decide),
                hregs9u .x3 (by decide), hs9c_3]
            have hparl := hinv9a.2.1 l hl4
            dsimp only at hparl
            obtain ⟨_, hpL, hpW, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hparl
            have hoblB : vrSymHtPreB.res.obligs s9a := by
              simp only [Result.obligs, vrSymHtPreB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs9a_26]
              interval_cases l <;> decide
            have hstPB : Steps verifyImage s9a 4 4 _ := symRun_reloc vrSymHtPreB vrIndepHtPreB hsubPreB s9a hpc9a hoblB
            set s10 := vrSymHtPreB.res.st.toState s9a (vrSymHtPreB.res.pc.eval s9a + (TP 348 - 0x1000#64)) with hs10d
            have hpc10 : s10.pc = TP 352 := by
              simp only [hs10d, SymState.toState_pc, vrSymHtPreB.res, E.eval]; decide
            have hregs10 : RegsPreserved [.x9, .x24, .x25] s9a s10 := SymState.regsPreserved vrPresHtPreB s9a _
            have hmem10 : ∀ a, s10.getMem a = s9a.getMem a := SymState.memEq_of_nil vrMemNilHtPreB s9a _
            have hs10_9 : s10.getReg .x9 = BitVec.ofNat 64 l := by
              simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, hs9a_3]
            have hs10_24 : s10.getReg .x24 = BitVec.ofNat 64 (htL l) := by
              simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, BinOp.eval, hs9a_26]
              exact hpL
            have hs10_25 : s10.getReg .x25 = BitVec.ofNat 64 (htW l - 1) := by
              simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, BinOp.eval, hs9a_26]
              rw [hpW]
              have h := bv_ofNat_add_neg1 (n := htW l - 1) (by interval_cases l <;> decide)
              rwa [Nat.sub_add_cancel hw1] at h
            -- [352] call verify_tail (Tail7; the parent called ht_ver_tree)
            have hstJ2 := vrCallVt s10 hpc10
            set s11 := (s10.setReg .x1 (TP 353)).setPC AutoLayout.VR_PC_verify_tail with hs11d
            have hm11 : ∀ a, s11.getMem a = s9a.getMem a := fun a => by
              rw [hs11d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem10]
            have hinv11 : HtInvFrom (l + 1) p s11 := hinv9a.of_memEq hm11
            let allClob : List Reg :=
              .x1 :: .x5 :: .x9 :: .x24 :: .x25 :: (wotsUnrankClob ++ htCarrySpliceClob ++ checkHwotsCarryClob)
            have hregs_u11 : RegsPreserved allClob u s11 := by
              have hregsJ2 : RegsPreserved [.x1] s10 s11 :=
                (setReg_regsPreserved (by decide) s10 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
              refine RegsPreserved.trans_same ?_ (hregsJ2.mono (by decide))
              refine RegsPreserved.trans_same ?_ (hregs10.mono (by decide))
              refine RegsPreserved.trans_same ?_ (hregs9a.mono (by decide))
              refine RegsPreserved.trans_same ?_ (hregs9w.mono (by decide))
              refine RegsPreserved.trans_same ?_ (hregsJUnr.mono (by decide))
              refine RegsPreserved.trans_same ?_ (hregs9u.mono (by decide))
              refine RegsPreserved.trans_same ?_ (hrC.mono (by decide))
              exact hregs_u8.mono (by decide)
            have hr11 : ∀ r, r ∉ allClob → s11.getReg r = s4.getReg r :=
              fun r hr => by rw [hregs_u11 r hr, hregsU]
            have hs11_r : ∀ r, r ≠ .x1 → s11.getReg r = s10.getReg r := fun r hr => by
              rw [hs11d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
            have hs11_ra : s11.getReg .x1 = TP 353 := by
              rw [hs11d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
            have hvalidW : wotsValid l vHt := (unrankWots_validX hrank_lt).1
            have hsumV : (∑ i ∈ Finset.range (htL l), htVf vHt i) = htV l := htVf_sum hvalidW
            have hL24 : htL l ≤ 24 := by interval_cases l <;> decide
            have hdig11 : ∀ ci < htL l,
                (s11.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf vHt ci := fun ci hci => by
              have hgb : s11.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) =
                  s9w.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
                have haddr_lt : (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat < 0x1380 := by
                  rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add]
                  have h1 : (alignToDword (BitVec.ofNat 64 (0x1300 + ci))).toNat ≤ (BitVec.ofNat 64 (0x1300 + ci)).toNat := by
                    unfold alignToDword; simp [BitVec.toNat_and]; exact Nat.and_le_left
                  rw [bv_ofNat_toNat_small (by omega)] at h1
                  omega
                unfold MachineState.getByte
                rw [hm11, hmem9a _ (fun rng hrng => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact Or.inl haddr_lt)]
              rw [hgb, h9wDig ci hci]
              have hv_lt : (vHt ⟨ci, by omega⟩).val < 256 := by have := (vHt ⟨ci, by omega⟩).isLt; omega
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt]; unfold htVf; simp [show ci < 24 by omega]
            have hctr11 : s11.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 (step1Idx l vHt) := by
              rw [hm11]; exact hs9a_ctr
            have hmem_s9c_s11_narr : ∀ a : Word, 0x3000 ≤ a.toNat → a.toNat < 0x46a0 →
                s11.getMem a = s9c.getMem a := fun a hlo hhi => by
              rw [hm11, hmem9a a (fun r hr => by simp at hr; subst hr; omega),
                hmem9w a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> omega), hmem9j a]
            let auth := auth0 :: (htAuthOf p l).tail
            have hauthLen : auth.length = htHeight l := by
              have h0 := length_htAuthOf p l
              simp only [auth, List.length_cons, List.length_tail, h0]; omega
            -- Tail7: the call at word 352 runs `verify_tail` (`vw_spec`), entered with `ra = TP 353`.
            have hvt := vw_spec l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l)
              (13 + htOthBase l) (141 + htAuthBase l) (step1Idx l vHt) (htVf vHt)
              (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)) auth
              hl4 (Nat.mod_lt _ (Nat.two_pow_pos _)) (length_reconstructWotsChains l vHt _ (length_htOthersOf p l))
              hauthLen hob hab (step1Idx_lt l vHt) (fun ci hci => htVf_le hvalidW ci hci)
              s11 rfl (by rw [hs11_ra]; decide) (by rw [hr11 .x3 (by decide), hs4_3])
              (by rw [hr11 .x8 (by decide), hs4_8])
              (by rw [hs11_r .x9 (by decide), hs10_9])
              (by rw [hr11 .x18 (by decide), hs4_18])
              (by rw [hr11 .x19 (by decide), hs4_19])
              (by rw [hr11 .x20 (by decide), hs4_20])
              (by rw [hr11 .x21 (by decide), hs4_21])
              (by rw [hs11_r .x24 (by decide), hs10_24])
              (by rw [hs11_r .x25 (by decide), hs10_25])
              (by rw [hr11 .x2 (by decide), hs4_2]; exact hsp_al)
              (by rw [hr11 .x2 (by decide), hs4_2]; exact hsp_lo)
              (by rw [hr11 .x2 (by decide), hs4_2]; exact hsp_hi)
              hctr11 hdig11
              (fun i hi => by
                have hL := length_reconstructWotsChains l vHt (htStep1Of p l) (length_htOthersOf p l)
                have hiL : i < htL l := by omega
                rw [narr_reconstruct_getElem p hl4 vHt i hi]
                have hv1 := hinv11.1 _ (chainIdxNat_lt hl4 hiL hob)
                  (fun l' hl' => chain_slot_ne_auth hl4 (by omega) hiL (step1Idx_lt l vHt))
                unfold NarrAtVerPost38 at hv1
                rw [if_neg (chain_slot_ne_180 hl4 hiL (step1Idx_lt l vHt))] at hv1
                unfold NarrAtVer at hv1
                rw [chain_slot_nonCarried hl4 hiL (step1Idx_lt l vHt),
                  if_neg (chain_slot_ne_180 hl4 hiL (step1Idx_lt l vHt))] at hv1
                exact hv1)
              (fun i hi => by
                cases i with
                | zero =>
                  simp only [auth, Nat.add_zero, List.getElem_cons_zero]
                  have hm0 := hmem_s9c_s11_narr (narrW (141 + htAuthBase l) 0)
                    (by rw [narrW_toNat hab_lt (by decide)]; omega)
                    (by rw [narrW_toNat hab_lt (by decide)]; unfold N_NARR at hab_lt; omega)
                  have hm8 := hmem_s9c_s11_narr (narrW (141 + htAuthBase l) 8)
                    (by rw [narrW_toNat hab_lt (by decide)]; omega)
                    (by rw [narrW_toNat hab_lt (by decide)]; unfold N_NARR at hab_lt; omega)
                  have hm16 := hmem_s9c_s11_narr (narrW (141 + htAuthBase l) 16)
                    (by rw [narrW_toNat hab_lt (by decide)]; omega)
                    (by rw [narrW_toNat hab_lt (by decide)]; unfold N_NARR at hab_lt; omega)
                  exact ⟨hm0.trans h9cAuth0.1, hm8.trans h9cAuth0.2.1, hm16.trans h9cAuth0.2.2⟩
                | succ j =>
                  have hj1 : j + 1 < htHeight l := by omega
                  have hget : auth[j + 1] = (htAuthOf p l)[j + 1]'(by rw [length_htAuthOf]; exact hj1) := by
                    simp only [auth, List.getElem_cons_succ, List.getElem_tail]
                  rw [hget, narr_htAuth_getElem p hl4 (j + 1) (by rw [length_htAuthOf]; exact hj1)]
                  have hv1 := hinv11.1 (141 + htAuthBase l + (j + 1)) (by omega) (fun l' hl' => by
                    by_cases he : l' = l
                    · subst he; exact htAuth_slot_ne_head (by omega)
                    · exact htAuth_slot_ne_prev hl4 (by omega) hj1)
                  exact narrAt_of_post38_htAuth hl4 (by omega) hj1 hv1)
            rw [hsumV] at hvt
            have hPrep : Steps verifyImage u
                (1 + 1 + kChc + 1 + 30 + 3 + 1 + kUnr + 3 + 4 + 1)
                (1 + 1 + cChc + 1 + 33 + 3 + 1 + cUnr + 3 + 4 + 1) s11 :=
              Steps.of_eq (((((((hChcAll.trans hstC).trans hstUnrPre).trans hstJUnr).trans hstUnr).trans hstPA).trans hstPB).trans hstJ2)
                (by omega) (by omega)
            have hVtRun := SimRun.steps_then hPrep hvt
            have hmem_s_s11 : MemEqOutside (verHtMem sp) s s11 := by
              have h9c : MemEqOutside (verHtMem sp) s8 s9c := MemEqOutside.mono hmem9c_out (cover_one (by simp [verHtMem]))
              have h9w : MemEqOutside (verHtMem sp) s9j s9w := MemEqOutside.mono hmem9w (cover_unr sp)
              have h9a : MemEqOutside (verHtMem sp) s9w s9a := MemEqOutside.mono hmem9a (cover_one (by simp [verHtMem]))
              intro a ha
              rw [hm11, h9a a ha, h9w a ha, hmem9j a, h9c a ha, hmem8u a, hmem_s_u a ha]
            let PhtTail : MachineState → Option (BitVec 256) → ExecCost → Prop := fun t res c =>
              MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
              c.steps ≤ 4 + htLoopMaxSteps rem' (l + 1) ∧
              c.cycles ≤ 4 + htLoopMaxCycles rem' (l + 1) ∧
              match res with
              | none => t.pc = AutoLayout.VR_PC_ver_fail
              | some topRoot => t.pc = TP 357 ∧ HoutAt t topRoot
            have heqIde : (verifyLeafM l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (htVf vHt)
                  (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)) >>= fun leafAns =>
                  if htMerged l then
                    authClimbM l (remPos / 2 ^ htHeight l) 0 (remPos % 2 ^ htHeight l)
                      (auth.take (htHeight l - 1)) leafAns >>= fun top =>
                    Tail7.verifyHtLoop7 p rem' (remPos / 2 ^ htHeight l)
                      (mergedChildren (remPos % 2 ^ htHeight l / 2 ^ (htHeight l - 1)) top
                        (auth.getD (htHeight l - 1) 0))
                  else
                    Tail7.topClimb7 l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) auth leafAns >>= fun top =>
                    pure (some top)) =
                (vwM l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l)
                  (htVf vHt) (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)) auth >>=
                fun top => if htMerged l then
                    Tail7.verifyHtLoop7 p rem' (remPos / 2 ^ htHeight l)
                      (mergedChildren (remPos % 2 ^ htHeight l / 2 ^ (htHeight l - 1)) top
                        (auth.getD (htHeight l - 1) 0))
                  else pure (some top)) := by
              by_cases hl3 : l = 3
              · subst hl3
                unfold vwM
                rw [if_pos rfl]
                simp only [show htMerged 3 = false from rfl, Bool.false_eq_true, ↓reduceIte, bind_assoc]
              · have hm : htMerged l = true := by unfold htMerged; simp only [decide_eq_true_eq]; omega
                unfold vwM
                rw [if_neg hl3, verTreeM_merged hl3]
                simp only [hm, ↓reduceIte, bind_assoc]
            dsimp only
            rw [heqIde]
            refine (SimRun.bind hVtRun (m₂ := 4 + htLoopMaxSteps rem' (l + 1)) (P₂ := fun _ _ _ => PhtTail)
              (fun s12 top _ ⟨_, ⟨hpc12, hH12, hCh12, hregs12, hmem12, _, _⟩, _, _⟩ _ => by
                have hpc12' : s12.pc = TP 353 := by rw [hpc12]; decide
                have hs11_2 : s11.getReg .x2 = sp := by rw [hr11 .x2 (by decide), hs4_2]
                rw [hs11_2] at hmem12
                have hinv12 : HtInvFrom (l + 1) p s12 := hinv11.of_memEqOutside hmem12 (htSafe_vt hsp_lo_vt)
                -- [353..356] tp = s2, gp++, blt gp, 4
                have hstPost : Steps verifyImage s12 4 4 _ :=
                  symRun_reloc vrSymHtPost vrIndepHtPost hsubPost s12 hpc12' trivial
                set s13 := vrSymHtPost.res.st.toState s12 (vrSymHtPost.res.pc.eval s12 + (TP 353 - 0x1000#64))
                  with hs13d
                have hregs13 : RegsPreserved [.x3, .x4, .x5] s12 s13 := SymState.regsPreserved vrPresHtPost s12 _
                have hmem13 : ∀ a, s13.getMem a = s12.getMem a := SymState.memEq_of_nil vrMemNilHtPost s12 _
                have hs12_3 : s12.getReg .x3 = BitVec.ofNat 64 l := by
                  rw [hregs12 .x3 (by decide), hr11 .x3 (by decide), hs4_3]
                have hs12_18 : s12.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
                  rw [hregs12 .x18 (by decide), hr11 .x18 (by decide), hs4_18]
                have hs13_2 : s13.getReg .x2 = sp := by
                  rw [hregs13 .x2 (by decide), hregs12 .x2 (by decide), hs11_2]
                have hs13_3 : s13.getReg .x3 = BitVec.ofNat 64 (l + 1) := by
                  simp only [hs13d, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, BinOp.eval, hs12_3]
                  rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
                have hs13_4 : s13.getReg .x4 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
                  simp only [hs13d, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, BinOp.eval, hs12_18]
                have hmem_s_s13 : MemEqOutside (verHtMem sp) s s13 := by
                  have h12 : MemEqOutside (verHtMem sp) s11 s12 := MemEqOutside.mono hmem12 (cover_vt sp)
                  intro a ha; rw [hmem13, h12 a ha, hmem_s_s11 a ha]
                cases rem' with
                | zero =>
                  have hl3 : l = 3 := by unfold D_LAYERS at hlrem; omega
                  subst hl3
                  simp only [show htMerged 3 = false from rfl, Bool.false_eq_true, ↓reduceIte]
                  have hpc13 : s13.pc = TP 357 := by
                    simp only [hs13d, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval, hs12_3]
                    decide
                  refine (SimRun.of_steps_val (some top) hstPost).conseq (m₂ := 4 + htLoopMaxSteps 0 4)
                    (by simp [htLoopMaxSteps]) ?_
                  rintro t res c ⟨rfl, rfl, rfl⟩ _
                  refine ⟨hmem_s_s13, hs13_2, by simp [htLoopMaxSteps], by simp [htLoopMaxCycles], hpc13, ?_⟩
                  have hH12' : HoutAt s12 top := hH12
                  exact ⟨by rw [hmem13]; exact hH12'.1, by rw [hmem13]; exact hH12'.2.1,
                    by rw [hmem13]; exact hH12'.2.2.1, by rw [hmem13]; exact hH12'.2.2.2⟩
                | succ rem'' =>
                  have hlt3 : l < 3 := by unfold D_LAYERS at hlrem; omega
                  have hne3 : l ≠ 3 := by omega
                  have hm : htMerged l = true := by unfold htMerged; simp only [decide_eq_true_eq]; omega
                  simp only [hm, ↓reduceIte]
                  have hC13 : ChildAt s13 (mergedChildren (remPos % 2 ^ htHeight l / 2 ^ (htHeight l - 1)) top
                      (auth.getD (htHeight l - 1) 0)) := ChildAt.of_memEq hmem13 (hCh12 hne3)
                  have hlt4 : l + 1 < 4 := by omega
                  have hslt : BitVec.slt (BitVec.ofNat 64 l + 1#64) 4#64 = true := by
                    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
                      show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
                      bv_ofNat_slt_small (a := l + 1) (b := 4) (by omega) (by decide)]
                    simp [hlt4]
                  have hpc13 : s13.pc = AutoLayout.VR_PC_ver_ht_loop := by
                    simp only [hs13d, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval,
                      hs12_3, hslt, ↓reduceIte]
                    decide
                  have htree_lt : remPos / 2 ^ htHeight l < 2 ^ 37 :=
                    lt_of_le_of_lt (Nat.div_le_self _ _) hremPos
                  have hrec := ih (l + 1) (remPos / 2 ^ htHeight l) _ s13 (by omega) (by omega)
                    htree_lt hpc13 hs13_2 hs13_3 hs13_4 hC13 (hinv12.of_memEq hmem13)
                  refine (SimRun.steps_then hstPost hrec).conseq (m₂ := 4 + htLoopMaxSteps (rem'' + 1) (l + 1))
                    le_rfl ?_
                  rintro t res c ⟨c', ⟨hmemT, hspT, hst', hcy', hmatch⟩, _, rfl⟩ _
                  refine ⟨fun a ha => by rw [hmemT a ha, hmem_s_s13 a ha], hspT,
                    by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, hmatch⟩)).conseq
              (m₂ := htLoopMaxSteps (rem' + 1) l - 51)
              (by simp only [htLoopMaxSteps]; unfold htLayerMaxSteps; omega) ?_
            rintro t res c ⟨s12, nextRoot, cVt, cTail, ⟨cV, ⟨_, _, _, _, _, hstV, hcyV⟩, _, rfl⟩, _,
              ⟨hmemT, hspT, hstT, hcyT, hmatch⟩, _, rfl⟩ _
            refine ⟨hmemT, hspT, ?_, ?_, hmatch⟩
            · simp only [ExecCost.add, htLoopMaxSteps] at *; unfold htLayerMaxSteps; omega
            · simp only [ExecCost.add, htLoopMaxCycles, ORACLE_QUERY_RISCV_CYCLES] at *
              unfold htLayerMaxCycles; omega
        · -- Rejected `H_wots`
          have hdw : decodeHWotsCarry l wAns = none := by
            unfold decodeHWotsCarry
            exact if_neg hok
          rw [hdw]; dsimp only
          have hkChc' : kChc ≤ 33 := by simpa [hok] using hkChc
          have hcChc' : cChc ≤ 48 := by simpa [hok] using hcChc
          have hs7_10' : s7.getReg .x10 = 0#64 := by simpa [hok] using hs7_10
          have hpc8 : s8.pc = AutoLayout.VR_PC_ver_fail := by
            simp only [hs8d, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, hs7_10']; decide
          refine (SimRun.of_steps_val none hChcAll).conseq (m₂ := htLoopMaxSteps (rem' + 1) l - 51)
            (by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          refine ⟨fun a ha => by rw [hmem8u a, hmem_s_u a ha],
            by rw [hregs_u8 .x2 (by decide), hregsU, hs4_2],
            by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega,
            by simp only [htLoopMaxCycles, ORACLE_QUERY_RISCV_CYCLES]
               have := htLayerMaxCycles_ge l; omega,
            hpc8⟩)).conseq
        (m₂ := htLoopMaxSteps (rem' + 1) l) (by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega) ?_
    rintro t res cost ⟨sHash, wAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _,
      ⟨hmemT, hspT, hst2, hcy2, hmatch⟩, _, rfl⟩ _
||||||| parent403
      | some topRoot => t.pc = TP 357 ∧ HoutAt t topRoot
    refine (SimRun.bind hHashRun (m₂ := htLoopMaxSteps (rem' + 1) l - 51) (P₂ := fun _ _ _ => Ptail)
      (fun u wAns _ ⟨huEq, _⟩ _ => by
        subst huEq
        set u := writeHash s4 wAns with huDef
        have hpcU : u.pc = TP 322 := by rw [huDef, writeHash_pc, hpc4]; decide
        have hregsU : ∀ r, u.getReg r = s4.getReg r := fun r => by
          rw [huDef, writeHash_getReg]
        have hmemU : MemEqOutside [(0x1200, 0x1220)] s4 u := by
          apply writeHash_memEqOutside s4 wAns
          intro k hk addr haddr
          rw [h12_4]
          have ha := haddr (0x1200, 0x1220) List.mem_cons_self
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl <;> intro heq <;> rw [heq] at ha <;> revert ha <;> decide
        have hinvU : HtInvFrom l p u := hinv4.of_memEqOutside hmemU htSafe_hout
        have hmem_s_u : MemEqOutside (verHtMem sp) s u := by
          have h4' := MemEqOutside.mono hmem4 (cover_hbuf sp)
          have hu' : MemEqOutside (verHtMem sp) s4 u := MemEqOutside.mono hmemU (cover_one (by simp [verHtMem]))
          intro a ha; rw [hu' a ha, h4' a ha]
        -- [322] addi a0, gp, 0
        have hst5 : Steps verifyImage u 1 1 _ := symRun_reloc vrSymHtDw vrIndepHtDw hsubDw u hpcU trivial
        set s5 := vrSymHtDw.res.st.toState u (vrSymHtDw.res.pc.eval u + (TP 322 - 0x1000#64)) with hs5d
        have hpc5 : s5.pc = TP 323 := by simp only [hs5d, SymState.toState_pc, vrSymHtDw.res, E.eval]; decide
        have hregs5 : RegsPreserved [.x10] u s5 := SymState.regsPreserved vrPresHtDw u _
        have hmem5 : ∀ a, s5.getMem a = u.getMem a := SymState.memEq_of_nil vrMemNilHtDw u _
        have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 l := by
          simp only [hs5d, SymState.toState_getReg, vrSymHtDw.res, RegFile.get, E.eval, BinOp.eval, hregsU, hs4_3, BitVec.add_zero]
        -- [323] call check_hwots_carry
        have hstJ1 := vrCallChc s5 hpc5
        set s6 := (s5.setReg .x1 (TP 324)).setPC AutoLayout.VR_PC_check_hwots_carry with hs6d
        have hregsJ1 : RegsPreserved [.x1] s5 s6 :=
          (setReg_regsPreserved (by decide) s5 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        have hmem6 : ∀ a, s6.getMem a = u.getMem a := fun a => by
          rw [hs6d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem5]
        have hs6_10 : s6.getReg .x10 = BitVec.ofNat 64 l := (hregsJ1 .x10 (by decide)).trans hs5_10
        have hs6_ra : s6.getReg .x1 = TP 324 := by
          rw [hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
        have h6ht : HtParamsTableAt s6 :=
          htParams_of_memEqOutside (ranges := []) hinvU.2.1 (fun a _ => hmem6 a) (by intro _ h; cases h)
        have hwh := writeHash_getMem_words s4 wAns
        rw [h12_4] at hwh
        have h6m0 : s6.getMem ADDR_HOUT = wAns.extractLsb' 0 64 := (hmem6 _).trans hwh.1
        have h6m1 : s6.getMem (ADDR_HOUT + 8#64) = wAns.extractLsb' 64 64 := (hmem6 _).trans hwh.2.1
        have h6m2 : s6.getMem (ADDR_HOUT + 16#64) = wAns.extractLsb' 128 64 := (hmem6 _).trans hwh.2.2.1
        obtain ⟨kChc, cChc, s7, hkChc, hcChc, hstChc, hpc7, hs7_10, hs7_ok, hregs7, hmem7⟩ :=
          checkHwotsCarry_spec codeAt_checkHwotsCarry_verify l hl4 wAns s6 rfl hs6_10 h6ht h6m0 h6m1 h6m2
        have hpc7' : s7.pc = TP 324 := by rw [hpc7, hs6_ra]; decide
        have hmem7u : ∀ a, s7.getMem a = u.getMem a := fun a => (hmem7 a).trans (hmem6 a)
        -- [324] beqz a0, ver_fail
        have hst8 : Steps verifyImage s7 1 1 _ := symRun_reloc vrSymHtChk vrIndepHtChk hsubChk s7 hpc7' trivial
        set s8 := vrSymHtChk.res.st.toState s7 (vrSymHtChk.res.pc.eval s7 + (TP 324 - 0x1000#64)) with hs8d
        have hregs8 : RegsPreserved [] s7 s8 := SymState.regsPreserved vrPresHtChk s7 _
        have hmem8 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil vrMemNilHtChk s7 _
        have hmem8u : ∀ a, s8.getMem a = u.getMem a := fun a => (hmem8 a).trans (hmem7u a)
        have hChcAll : Steps verifyImage u (1 + 1 + kChc + 1) (1 + 1 + cChc + 1) s8 :=
          Steps.of_eq (((hst5.trans hstJ1).trans hstChc).trans hst8) rfl rfl
        have hregs_u8 : RegsPreserved (.x1 :: checkHwotsCarryClob) u s8 := by
          refine RegsPreserved.trans_same ?_ (hregs8.mono (by decide))
          refine RegsPreserved.trans_same ?_ (hregs7.mono (by decide))
          exact RegsPreserved.trans_same (hregs5.mono (by decide)) (hregsJ1.mono (by decide))
        have hinv8 : HtInvFrom l p s8 := hinvU.of_memEq hmem8u
        -- Branch on `hwotsCarryOk l wAns`
        by_cases hok : hwotsCarryOk l wAns
        · -- Accepted `H_wots`
          have hdw : decodeHWotsCarry l wAns =
              some (unrankWots l (hWotsX136 wAns % N_HTX l), (hWotsX136 wAns / N_HTX l) % htCarryT l) := by
            unfold decodeHWotsCarry
            exact if_pos hok
          rw [hdw]; dsimp only
          set rank := hWotsX136 wAns % N_HTX l
          set carry := (hWotsX136 wAns / N_HTX l) % htCarryT l
          set vHt := unrankWots l rank
          have hrank_lt : rank < N_HTX l := Nat.mod_lt _ (by interval_cases l <;> decide)
          have hcarry_lt : carry < htCarryT l := Nat.mod_lt _ (htCarryT_pos l)
          have hkChc' : kChc ≤ 44 := by simpa [hok] using hkChc
          have hcChc' : cChc ≤ 62 := by simpa [hok] using hcChc
          obtain ⟨hs7_11, hs7_12, hs7_13⟩ := hs7_ok hok
          have hs7_10' : s7.getReg .x10 = 1#64 := by simpa [hok] using hs7_10
          have hpc8 : s8.pc = TP 325 := by
            simp only [hs8d, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, hs7_10']; decide
          have hs8_11 : s8.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64) :=
            (hregs8 .x11 (by decide)).trans hs7_11
          have hs8_12 : s8.getReg .x12 = BitVec.ofNat 64 carry :=
            (hregs8 .x12 (by decide)).trans hs7_12
          have hs8_13 : s8.getReg .x13 = BitVec.ofNat 64 (rank / 2 ^ 64) :=
            (hregs8 .x13 (by decide)).trans hs7_13
          have hs8_8 : s8.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) := by
            rw [hregs_u8 .x8 (by decide), hregsU, hs4_8]
          have hs8_26 : s8.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
            rw [hregs_u8 .x26 (by decide), hregsU, hs4_26]
          have hs8_3 : s8.getReg .x3 = BitVec.ofNat 64 l := by
            rw [hregs_u8 .x3 (by decide), hregsU, hs4_3]
          have hs8_2 : s8.getReg .x2 = sp := by
            rw [hregs_u8 .x2 (by decide), hregsU, hs4_2]
          -- [325..340] `htCarrySplice_spec`
          have hnav8 : NarrAtVerPost38 s8 (141 + htAuthBase l) ((htAuthOf p l).getD 0 0) := by
            have hhead : (htAuthOf p l).getD 0 0 = BgsTree.narrNodeOf p (141 + htAuthBase l) := by
              rw [htAuthOf_head p hl4]
              unfold BgsTree.narrNodeOf
              have h1 : ¬ (141 + htAuthBase l < 12) := by omega
              have h2 : 141 + htAuthBase l ≠ 12 := by omega
              have h3 : ¬ (141 + htAuthBase l < 141) := by omega
              have h4 : 141 + htAuthBase l < 181 := by unfold N_NARR at hab_lt; omega
              simp [h1, h2, h3, h4]
            rw [hhead]
            exact hinv8.1 (141 + htAuthBase l) hab_lt (fun l' hl' => htAuthBase_ne_of_lt hl4 hl')
          have hCarrySpec := htCarrySplice_spec l hl4 ((htAuthOf p l).getD 0 0) carry
            (hauth0 l hl4) hcarry_lt s8 hpc8 hs8_12 hs8_8 hs8_26 hinv8.2.1 hnav8
          cases hrec : auth0Reconstruct l ((htAuthOf p l).getD 0 0) carry with
          | none =>
            rw [hrec] at hCarrySpec; dsimp only at hCarrySpec
            obtain ⟨s9f, hstCf, hpc9f, hrCf, hmCf⟩ := hCarrySpec
            have hAllF : Steps verifyImage u (1 + 1 + kChc + 1 + 17) (1 + 1 + cChc + 1 + 20) s9f :=
              Steps.of_eq (hChcAll.trans hstCf) rfl rfl
            refine (SimRun.of_steps_val none hAllF).conseq (m₂ := htLoopMaxSteps (rem' + 1) l - 51)
              (by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega) ?_
            rintro t res c ⟨rfl, rfl, rfl⟩ _
            refine ⟨fun a ha => by rw [hmCf a, hmem8u a, hmem_s_u a ha],
              by rw [hrCf .x2 (by decide), hs8_2],
              by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega,
              by simp only [htLoopMaxCycles, ORACLE_QUERY_RISCV_CYCLES]
                 have := htLayerMaxCycles_ge l; omega,
              hpc9f⟩
          | some auth0 =>
            rw [hrec] at hCarrySpec; dsimp only at hCarrySpec
            obtain ⟨s9c, hstC, hpc9c, h9cAuth0, hs9c_22, hs9c_23, hrC, hmC⟩ := hCarrySpec
            have hmem9c_out : MemEqOutside [(0x3000, 0x46a0)] s8 s9c := by
              intro a ha
              have h1 := ha (0x3000, 0x46a0) (by simp)
              have hne : ∀ k < 32, a ≠ narrW (141 + htAuthBase l) k := fun k hk heq => by
                rw [heq, narrW_toNat hab_lt hk] at h1; unfold N_NARR at hab_lt; omega
              exact hmC a (hne 0 (by decide)) (hne 8 (by decide)) (hne 16 (by decide))
            have hpar9c : HtParamsTableAt s9c :=
              htParams_of_memEqOutside hinv8.2.1 hmem9c_out (by intro r hr; simp at hr; rcases hr with ⟨rfl, rfl⟩; decide)
            have hctr9c : CtrsHtAt p s9c :=
              ctrsHt_of_memEqOutside hinv8.2.2.1 hmem9c_out (by intro r hr; simp at hr; rcases hr with ⟨rfl, rfl⟩; decide)
            have hdp0_9c : WotsDpTableAt 0 s9c :=
              WotsDpTableAt.of_memEqOutside hinv8.2.2.2.1 hmem9c_out (by intro r hr; simp at hr; rcases hr with ⟨rfl, rfl⟩; unfold wotsGrpDpBase wotsGrpEnd; decide)
            have hdp1_9c : WotsDpTableAt 1 s9c :=
              WotsDpTableAt.of_memEqOutside hinv8.2.2.2.2 hmem9c_out (by intro r hr; simp at hr; rcases hr with ⟨rfl, rfl⟩; unfold wotsGrpDpBase wotsGrpEnd; decide)
            have hnarr9c_from : NarrSigFrom (l + 1) s9c p := by
              intro i hi hne
              have hneL : i ≠ 141 + htAuthBase l := hne l (by omega)
              have hnePrev : ∀ l' < l, i ≠ 141 + htAuthBase l' := fun l' hl' => hne l' (by omega)
              have hprev := hinv8.1 i hi hnePrev
              have hneqW : ∀ k < 32, ∀ k' < 32, narrW i k ≠ narrW (141 + htAuthBase l) k' := fun k hk k' hk' heq => by
                have := congrArg BitVec.toNat heq
                rw [narrW_toNat hi hk, narrW_toNat hab_lt hk'] at this; omega
              have hget : ∀ k < 32, s9c.getMem (narrW i k) = s8.getMem (narrW i k) := fun k hk =>
                hmC (narrW i k) (hneqW k hk 0 (by decide)) (hneqW k hk 8 (by decide)) (hneqW k hk 16 (by decide))
              unfold NarrAtVerPost38 at hprev ⊢
              by_cases hi180 : i = 180
              · subst hi180
                simp only [↓reduceIte] at hprev ⊢
                exact ⟨(hget 0 (by decide)).trans hprev.1, (hget 8 (by decide)).trans hprev.2.1,
                  (hget 16 (by decide)).trans hprev.2.2⟩
              · rw [if_neg hi180] at hprev ⊢
                unfold NarrAtVer at hprev ⊢
                cases hc : narrCarryLayer i <;> simp only [hc, hi180, ↓reduceIte] at hprev ⊢
                · exact ⟨(hget 0 (by decide)).trans hprev.1, (hget 8 (by decide)).trans hprev.2.1,
                    (hget 16 (by decide)).trans hprev.2.2⟩
                · exact ⟨(hget 0 (by decide)).trans hprev.1, (hget 8 (by decide)).trans hprev.2.1,
                    (hget 16 (by decide)).trans hprev.2.2⟩
            have hinv9c : HtInvFrom (l + 1) p s9c := ⟨hnarr9c_from, hpar9c, hctr9c, hdp0_9c, hdp1_9c⟩
            have hs9c_3 : s9c.getReg .x3 = BitVec.ofNat 64 l := (hrC .x3 (by decide)).trans hs8_3
            have hs9c_2 : s9c.getReg .x2 = sp := (hrC .x2 (by decide)).trans hs8_2
            have hs9c_22' : s9c.getReg .x22 = BitVec.ofNat 64 (rank % 2 ^ 64) := hs9c_22.trans hs8_11
            have hs9c_23' : s9c.getReg .x23 = BitVec.ofNat 64 (rank / 2 ^ 64) := hs9c_23.trans hs8_13
            -- [341..343] a0 = gp, a1 = s6 (rank_lo), a2 = s7 (rank_hi)
            have hstUnrPre : Steps verifyImage s9c 3 3 _ :=
              symRun_reloc vrSymHtUnrPre vrIndepHtUnrPre hsubUnrPre s9c hpc9c trivial
            set s9u := vrSymHtUnrPre.res.st.toState s9c (vrSymHtUnrPre.res.pc.eval s9c + (TP 341 - 0x1000#64)) with hs9ud
            have hpc9u : s9u.pc = TP 344 := by
              simp only [hs9ud, SymState.toState_pc, vrSymHtUnrPre.res, E.eval]; decide
            have hregs9u : RegsPreserved [.x10, .x11, .x12] s9c s9u := SymState.regsPreserved vrPresHtUnrPre s9c _
            have hmem9u : ∀ a, s9u.getMem a = s9c.getMem a := SymState.memEq_of_nil vrMemNilHtUnrPre s9c _
            have hs9u_10 : s9u.getReg .x10 = BitVec.ofNat 64 l := by
              simp only [hs9ud, SymState.toState_getReg, vrSymHtUnrPre.res, RegFile.get, E.eval, BinOp.eval, hs9c_3, BitVec.add_zero]
            have hs9u_11 : s9u.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64) := by
              simp only [hs9ud, SymState.toState_getReg, vrSymHtUnrPre.res, RegFile.get, E.eval, BinOp.eval, hs9c_22', BitVec.add_zero]
            have hs9u_12 : s9u.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64) := by
              simp only [hs9ud, SymState.toState_getReg, vrSymHtUnrPre.res, RegFile.get, E.eval, BinOp.eval, hs9c_23', BitVec.add_zero]
            -- [344] call wots_unrank
            have hstJUnr := vrCallUnr s9u hpc9u
            set s9j := (s9u.setReg .x1 (TP 345)).setPC AutoLayout.VR_PC_wots_unrank with hs9jd
            have hregsJUnr : RegsPreserved [.x1] s9u s9j :=
              (setReg_regsPreserved (by decide) s9u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
            have hmem9j : ∀ a, s9j.getMem a = s9c.getMem a := fun a => by
              rw [hs9jd, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem9u]
            have hinv9j : HtInvFrom (l + 1) p s9j := hinv9c.of_memEq hmem9j
            have hs9j_2 : s9j.getReg .x2 = sp :=
              (hregsJUnr .x2 (by decide)).trans ((hregs9u .x2 (by decide)).trans hs9c_2)
            have hs9j_ra : s9j.getReg .x1 = TP 345 := by
              rw [hs9jd, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
            have hpar9jl := hinv9j.2.1 l hl4
            dsimp only at hpar9jl
            obtain ⟨_, _, _, _, hmNlo, hmNhi, _, _, _, _, _, _, _, _, _, _⟩ := hpar9jl
            obtain ⟨kUnr, cUnr, s9w, hkUnr, hcUnr, hstUnr, hpc9w, hs9w_10, hregs9w, hmem9w, h9wDig⟩ :=
              wotsUnrank_spec_verify l rank hl4 hrank_lt s9j rfl (wotsDp_of_htInv hinv9j)
                (by rw [hs9j_2]; exact hsp_ok) hmNlo hmNhi
                ((hregsJUnr .x10 (by decide)).trans hs9u_10)
                ((hregsJUnr .x11 (by decide)).trans hs9u_11)
                ((hregsJUnr .x12 (by decide)).trans hs9u_12)
            rw [hs9j_2] at hmem9w
            have hpc9w' : s9w.pc = TP 345 := by rw [hpc9w, hs9j_ra]; decide
            have hinv9w : HtInvFrom (l + 1) p s9w := hinv9j.of_memEqOutside hmem9w (htSafe_unr hsp_lo_unr)
            -- [345..347] store step1Idx (a0) to 0x1380 (`ADDR_CTRS + 48`)
            have hoblA : vrSymHtPreA.res.obligs s9w := by
              simp only [Result.obligs, vrSymHtPreA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
            have hstPA : Steps verifyImage s9w 3 3 _ :=
              symRun_reloc vrSymHtPreA vrIndepHtPreA hsubPreA s9w hpc9w' hoblA
            set s9a := vrSymHtPreA.res.st.toState s9w (vrSymHtPreA.res.pc.eval s9w + (TP 345 - 0x1000#64)) with hs9ad
            have hpc9a : s9a.pc = TP 348 := by
              simp only [hs9ad, SymState.toState_pc, vrSymHtPreA.res, E.eval]; decide
            have hregs9a : RegsPreserved [.x5] s9w s9a := SymState.regsPreserved vrPresHtPreA s9w _
            have hmem9a : MemEqOutside [(0x1380, 0x1388)] s9w s9a := by
              apply SymState.memEqOutside
              intro kv hkv a ha
              have ha' := ha (0x1380, 0x1388) List.mem_cons_self
              simp only [vrSymHtPreA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
              subst hkv; intro heq; simp only [Addr.eval] at heq; rw [heq] at ha'; revert ha'; decide
            have hs9a_ctr : s9a.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 (step1Idx l vHt) := by
              simp only [hs9ad, SymState.toState_getMem, vrSymHtPreA.res, memEval, Addr.eval, E.eval, BinOp.eval, hs9w_10]
              rw [if_pos (by decide)]
            have hinv9a : HtInvFrom (l + 1) p s9a := hinv9w.of_memEqOutside hmem9a htSafe_preA
            -- [348..351] s1 = gp, s8 = L, s9 = w - 1
            have hs9a_26 : s9a.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
              rw [hregs9a .x26 (by decide), hregs9w .x26 (by decide), hregsJUnr .x26 (by decide),
                hregs9u .x26 (by decide), hrC .x26 (by decide), hs8_26]
            have hs9a_3 : s9a.getReg .x3 = BitVec.ofNat 64 l := by
              rw [hregs9a .x3 (by decide), hregs9w .x3 (by decide), hregsJUnr .x3 (by decide),
                hregs9u .x3 (by decide), hs9c_3]
            have hparl := hinv9a.2.1 l hl4
            dsimp only at hparl
            obtain ⟨_, hpL, hpW, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hparl
            have hoblB : vrSymHtPreB.res.obligs s9a := by
              simp only [Result.obligs, vrSymHtPreB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs9a_26]
              interval_cases l <;> decide
            have hstPB : Steps verifyImage s9a 4 4 _ := symRun_reloc vrSymHtPreB vrIndepHtPreB hsubPreB s9a hpc9a hoblB
            set s10 := vrSymHtPreB.res.st.toState s9a (vrSymHtPreB.res.pc.eval s9a + (TP 348 - 0x1000#64)) with hs10d
            have hpc10 : s10.pc = TP 352 := by
              simp only [hs10d, SymState.toState_pc, vrSymHtPreB.res, E.eval]; decide
            have hregs10 : RegsPreserved [.x9, .x24, .x25] s9a s10 := SymState.regsPreserved vrPresHtPreB s9a _
            have hmem10 : ∀ a, s10.getMem a = s9a.getMem a := SymState.memEq_of_nil vrMemNilHtPreB s9a _
            have hs10_9 : s10.getReg .x9 = BitVec.ofNat 64 l := by
              simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, hs9a_3]
            have hs10_24 : s10.getReg .x24 = BitVec.ofNat 64 (htL l) := by
              simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, BinOp.eval, hs9a_26]
              exact hpL
            have hs10_25 : s10.getReg .x25 = BitVec.ofNat 64 (htW l - 1) := by
              simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, BinOp.eval, hs9a_26]
              rw [hpW]
              have h := bv_ofNat_add_neg1 (n := htW l - 1) (by interval_cases l <;> decide)
              rwa [Nat.sub_add_cancel hw1] at h
            -- [352] call ht_ver_tree
            have hstJ2 := vrCallVt s10 hpc10
            set s11 := (s10.setReg .x1 (TP 353)).setPC AutoLayout.VR_PC_ht_ver_tree with hs11d
            have hm11 : ∀ a, s11.getMem a = s9a.getMem a := fun a => by
              rw [hs11d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem10]
            have hinv11 : HtInvFrom (l + 1) p s11 := hinv9a.of_memEq hm11
            let allClob : List Reg :=
              .x1 :: .x5 :: .x9 :: .x24 :: .x25 :: (wotsUnrankClob ++ htCarrySpliceClob ++ checkHwotsCarryClob)
            have hregs_u11 : RegsPreserved allClob u s11 := by
              have hregsJ2 : RegsPreserved [.x1] s10 s11 :=
                (setReg_regsPreserved (by decide) s10 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
              refine RegsPreserved.trans_same ?_ (hregsJ2.mono (by decide))
              refine RegsPreserved.trans_same ?_ (hregs10.mono (by decide))
              refine RegsPreserved.trans_same ?_ (hregs9a.mono (by decide))
              refine RegsPreserved.trans_same ?_ (hregs9w.mono (by decide))
              refine RegsPreserved.trans_same ?_ (hregsJUnr.mono (by decide))
              refine RegsPreserved.trans_same ?_ (hregs9u.mono (by decide))
              refine RegsPreserved.trans_same ?_ (hrC.mono (by decide))
              exact hregs_u8.mono (by decide)
            have hr11 : ∀ r, r ∉ allClob → s11.getReg r = s4.getReg r :=
              fun r hr => by rw [hregs_u11 r hr, hregsU]
            have hs11_r : ∀ r, r ≠ .x1 → s11.getReg r = s10.getReg r := fun r hr => by
              rw [hs11d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
            have hs11_ra : s11.getReg .x1 = TP 353 := by
              rw [hs11d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
            have hvalidW : wotsValid l vHt := (unrankWots_validX hrank_lt).1
            have hsumV : (∑ i ∈ Finset.range (htL l), htVf vHt i) = htV l := htVf_sum hvalidW
            have hL24 : htL l ≤ 24 := by interval_cases l <;> decide
            have hdig11 : ∀ ci < htL l,
                (s11.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf vHt ci := fun ci hci => by
              have hgb : s11.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) =
                  s9w.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
                have haddr_lt : (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat < 0x1380 := by
                  rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add]
                  have h1 : (alignToDword (BitVec.ofNat 64 (0x1300 + ci))).toNat ≤ (BitVec.ofNat 64 (0x1300 + ci)).toNat := by
                    unfold alignToDword; simp [BitVec.toNat_and]; exact Nat.and_le_left
                  rw [bv_ofNat_toNat_small (by omega)] at h1
                  omega
                unfold MachineState.getByte
                rw [hm11, hmem9a _ (fun rng hrng => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact Or.inl haddr_lt)]
              rw [hgb, h9wDig ci hci]
              have hv_lt : (vHt ⟨ci, by omega⟩).val < 256 := by have := (vHt ⟨ci, by omega⟩).isLt; omega
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt]; unfold htVf; simp [show ci < 24 by omega]
            have hctr11 : s11.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 (step1Idx l vHt) := by
              rw [hm11]; exact hs9a_ctr
            have hmem_s9c_s11_narr : ∀ a : Word, 0x3000 ≤ a.toNat → a.toNat < 0x46a0 →
                s11.getMem a = s9c.getMem a := fun a hlo hhi => by
              rw [hm11, hmem9a a (fun r hr => by simp at hr; subst hr; omega),
                hmem9w a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> omega), hmem9j a]
            let auth := auth0 :: (htAuthOf p l).tail
            have hauthLen : auth.length = htHeight l := by
              have h0 := length_htAuthOf p l
              simp only [auth, List.length_cons, List.length_tail, h0]; omega
            have hvt := htVerTree_spec l (remPos / 2 ^ htHeight l) (htHeight l) (remPos % 2 ^ htHeight l)
              (13 + htOthBase l) (141 + htAuthBase l) (step1Idx l vHt) (htVf vHt)
              (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)) auth
              hl4 hhl_ge hhl_lt hleaf_lt (length_reconstructWotsChains l vHt _ (length_htOthersOf p l))
              hauthLen hob hab (step1Idx_lt l vHt) (fun ci hci => htVf_le hvalidW ci hci)
              s11 rfl
              (by rw [hr11 .x8 (by decide), hs4_8])
              (by rw [hs11_r .x9 (by decide), hs10_9])
              (by rw [hr11 .x18 (by decide), hs4_18])
              (by rw [hr11 .x19 (by decide), hs4_19])
              (by rw [hr11 .x20 (by decide), hs4_20])
              (by rw [hr11 .x21 (by decide), hs4_21])
              (by rw [hs11_r .x24 (by decide), hs10_24])
              (by rw [hs11_r .x25 (by decide), hs10_25])
              (by rw [hr11 .x2 (by decide), hs4_2]; exact hsp_al)
              (by rw [hr11 .x2 (by decide), hs4_2]; exact hsp_lo)
              (by rw [hr11 .x2 (by decide), hs4_2]; exact hsp_hi)
              hctr11 hdig11
              (fun i hi => by
                have hL := length_reconstructWotsChains l vHt (htStep1Of p l) (length_htOthersOf p l)
                have hiL : i < htL l := by omega
                rw [narr_reconstruct_getElem p hl4 vHt i hi]
                have hv1 := hinv11.1 _ (chainIdxNat_lt hl4 hiL hob)
                  (fun l' hl' => chain_slot_ne_auth hl4 (by omega) hiL (step1Idx_lt l vHt))
                unfold NarrAtVerPost38 at hv1
                rw [if_neg (chain_slot_ne_180 hl4 hiL (step1Idx_lt l vHt))] at hv1
                unfold NarrAtVer at hv1
                rw [chain_slot_nonCarried hl4 hiL (step1Idx_lt l vHt),
                  if_neg (chain_slot_ne_180 hl4 hiL (step1Idx_lt l vHt))] at hv1
                exact hv1)
              (fun i hi => by
                cases i with
                | zero =>
                  simp only [auth, Nat.add_zero, List.getElem_cons_zero]
                  have hm0 := hmem_s9c_s11_narr (narrW (141 + htAuthBase l) 0)
                    (by rw [narrW_toNat hab_lt (by decide)]; omega)
                    (by rw [narrW_toNat hab_lt (by decide)]; unfold N_NARR at hab_lt; omega)
                  have hm8 := hmem_s9c_s11_narr (narrW (141 + htAuthBase l) 8)
                    (by rw [narrW_toNat hab_lt (by decide)]; omega)
                    (by rw [narrW_toNat hab_lt (by decide)]; unfold N_NARR at hab_lt; omega)
                  have hm16 := hmem_s9c_s11_narr (narrW (141 + htAuthBase l) 16)
                    (by rw [narrW_toNat hab_lt (by decide)]; omega)
                    (by rw [narrW_toNat hab_lt (by decide)]; unfold N_NARR at hab_lt; omega)
                  exact ⟨hm0.trans h9cAuth0.1, hm8.trans h9cAuth0.2.1, hm16.trans h9cAuth0.2.2⟩
                | succ j =>
                  have hj1 : j + 1 < htHeight l := by omega
                  have hget : auth[j + 1] = (htAuthOf p l)[j + 1]'(by rw [length_htAuthOf]; exact hj1) := by
                    simp only [auth, List.getElem_cons_succ, List.getElem_tail]
                  rw [hget, narr_htAuth_getElem p hl4 (j + 1) (by rw [length_htAuthOf]; exact hj1)]
                  have hv1 := hinv11.1 (141 + htAuthBase l + (j + 1)) (by omega) (fun l' hl' => by
                    by_cases he : l' = l
                    · subst he; exact htAuth_slot_ne_head (by omega)
                    · exact htAuth_slot_ne_prev hl4 (by omega) hj1)
                  exact narrAt_of_post38_htAuth hl4 (by omega) hj1 hv1)
            dsimp only at hvt
            rw [hsumV] at hvt
            have hPrep : Steps verifyImage u
                (1 + 1 + kChc + 1 + 30 + 3 + 1 + kUnr + 3 + 4 + 1)
                (1 + 1 + cChc + 1 + 33 + 3 + 1 + cUnr + 3 + 4 + 1) s11 :=
              Steps.of_eq (((((((hChcAll.trans hstC).trans hstUnrPre).trans hstJUnr).trans hstUnr).trans hstPA).trans hstPB).trans hstJ2)
                (by omega) (by omega)
            have hVtRun := SimRun.steps_then hPrep hvt
            have hmem_s_s11 : MemEqOutside (verHtMem sp) s s11 := by
              have h9c : MemEqOutside (verHtMem sp) s8 s9c := MemEqOutside.mono hmem9c_out (cover_one (by simp [verHtMem]))
              have h9w : MemEqOutside (verHtMem sp) s9j s9w := MemEqOutside.mono hmem9w (cover_unr sp)
              have h9a : MemEqOutside (verHtMem sp) s9w s9a := MemEqOutside.mono hmem9a (cover_one (by simp [verHtMem]))
              intro a ha
              rw [hm11, h9a a ha, h9w a ha, hmem9j a, h9c a ha, hmem8u a, hmem_s_u a ha]
            let PhtTail : MachineState → Option (BitVec 256) → ExecCost → Prop := fun t res c =>
              MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
              c.steps ≤ 4 + htLoopMaxSteps rem' (l + 1) ∧
              c.cycles ≤ 4 + htLoopMaxCycles rem' (l + 1) ∧
              match res with
              | none => t.pc = AutoLayout.VR_PC_ver_fail
              | some topRoot => t.pc = TP 357 ∧ HoutAt t topRoot
            have heqIde : (verifyLeafM l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (htVf vHt)
                  (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)) >>= fun leafAns =>
                  if htMerged l then
                    authClimbM l (remPos / 2 ^ htHeight l) 0 (remPos % 2 ^ htHeight l)
                      (auth.take (htHeight l - 1)) leafAns >>= fun top =>
                    verifyHtLoop p rem' (remPos / 2 ^ htHeight l)
                      (mergedChildren (remPos % 2 ^ htHeight l / 2 ^ (htHeight l - 1)) top
                        (auth.getD (htHeight l - 1) 0))
                  else
                    authClimbM l (remPos / 2 ^ htHeight l) 0 (remPos % 2 ^ htHeight l) auth leafAns >>= fun top =>
                    pure (some top)) =
                (verTreeM l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (htHeight l)
                  (htVf vHt) (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)) auth >>=
                fun top => if htMerged l then
                    verifyHtLoop p rem' (remPos / 2 ^ htHeight l)
                      (mergedChildren (remPos % 2 ^ htHeight l / 2 ^ (htHeight l - 1)) top
                        (auth.getD (htHeight l - 1) 0))
                  else pure (some top)) := by
              by_cases hl3 : l = 3
              · subst hl3
                rw [verTreeM_top _ _ _ _ _ _ hauthLen]
                simp only [show htMerged 3 = false from rfl, Bool.false_eq_true, ↓reduceIte, bind_assoc]
              · have hm : htMerged l = true := by unfold htMerged; simp only [decide_eq_true_eq]; omega
                rw [verTreeM_merged hl3]
                simp only [hm, ↓reduceIte, bind_assoc]
            dsimp only
            rw [heqIde]
            refine (SimRun.bind hVtRun (m₂ := 4 + htLoopMaxSteps rem' (l + 1)) (P₂ := fun _ _ _ => PhtTail)
              (fun s12 top _ ⟨_, ⟨hpc12, hH12, hCh12, hregs12, hmem12, _, _, _, _⟩, _, _⟩ _ => by
                have hpc12' : s12.pc = TP 353 := by rw [hpc12, hs11_ra]; decide
                have hs11_2 : s11.getReg .x2 = sp := by rw [hr11 .x2 (by decide), hs4_2]
                rw [hs11_2] at hmem12
                have hinv12 : HtInvFrom (l + 1) p s12 := hinv11.of_memEqOutside hmem12 (htSafe_vt hsp_lo_vt)
                -- [353..356] tp = s2, gp++, blt gp, 4
                have hstPost : Steps verifyImage s12 4 4 _ :=
                  symRun_reloc vrSymHtPost vrIndepHtPost hsubPost s12 hpc12' trivial
                set s13 := vrSymHtPost.res.st.toState s12 (vrSymHtPost.res.pc.eval s12 + (TP 353 - 0x1000#64))
                  with hs13d
                have hregs13 : RegsPreserved [.x3, .x4, .x5] s12 s13 := SymState.regsPreserved vrPresHtPost s12 _
                have hmem13 : ∀ a, s13.getMem a = s12.getMem a := SymState.memEq_of_nil vrMemNilHtPost s12 _
                have hs12_3 : s12.getReg .x3 = BitVec.ofNat 64 l := by
                  rw [hregs12 .x3 (by decide), hr11 .x3 (by decide), hs4_3]
                have hs12_18 : s12.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
                  rw [hregs12 .x18 (by decide), hr11 .x18 (by decide), hs4_18]
                have hs13_2 : s13.getReg .x2 = sp := by
                  rw [hregs13 .x2 (by decide), hregs12 .x2 (by decide), hs11_2]
                have hs13_3 : s13.getReg .x3 = BitVec.ofNat 64 (l + 1) := by
                  simp only [hs13d, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, BinOp.eval, hs12_3]
                  rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
                have hs13_4 : s13.getReg .x4 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
                  simp only [hs13d, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, BinOp.eval, hs12_18]
                have hmem_s_s13 : MemEqOutside (verHtMem sp) s s13 := by
                  have h12 : MemEqOutside (verHtMem sp) s11 s12 := MemEqOutside.mono hmem12 (cover_vt sp)
                  intro a ha; rw [hmem13, h12 a ha, hmem_s_s11 a ha]
                cases rem' with
                | zero =>
                  have hl3 : l = 3 := by unfold D_LAYERS at hlrem; omega
                  subst hl3
                  simp only [show htMerged 3 = false from rfl, Bool.false_eq_true, ↓reduceIte]
                  have hpc13 : s13.pc = TP 357 := by
                    simp only [hs13d, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval, hs12_3]
                    decide
                  refine (SimRun.of_steps_val (some top) hstPost).conseq (m₂ := 4 + htLoopMaxSteps 0 4)
                    (by simp [htLoopMaxSteps]) ?_
                  rintro t res c ⟨rfl, rfl, rfl⟩ _
                  refine ⟨hmem_s_s13, hs13_2, by simp [htLoopMaxSteps], by simp [htLoopMaxCycles], hpc13, ?_⟩
                  have hH12' : HoutAt s12 top := hH12
                  exact ⟨by rw [hmem13]; exact hH12'.1, by rw [hmem13]; exact hH12'.2.1,
                    by rw [hmem13]; exact hH12'.2.2.1, by rw [hmem13]; exact hH12'.2.2.2⟩
                | succ rem'' =>
                  have hlt3 : l < 3 := by unfold D_LAYERS at hlrem; omega
                  have hne3 : l ≠ 3 := by omega
                  have hm : htMerged l = true := by unfold htMerged; simp only [decide_eq_true_eq]; omega
                  simp only [hm, ↓reduceIte]
                  have hC13 : ChildAt s13 (mergedChildren (remPos % 2 ^ htHeight l / 2 ^ (htHeight l - 1)) top
                      (auth.getD (htHeight l - 1) 0)) := ChildAt.of_memEq hmem13 (hCh12 hne3)
                  have hlt4 : l + 1 < 4 := by omega
                  have hslt : BitVec.slt (BitVec.ofNat 64 l + 1#64) 4#64 = true := by
                    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
                      show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
                      bv_ofNat_slt_small (a := l + 1) (b := 4) (by omega) (by decide)]
                    simp [hlt4]
                  have hpc13 : s13.pc = AutoLayout.VR_PC_ver_ht_loop := by
                    simp only [hs13d, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval,
                      hs12_3, hslt, ↓reduceIte]
                    decide
                  have htree_lt : remPos / 2 ^ htHeight l < 2 ^ 37 :=
                    lt_of_le_of_lt (Nat.div_le_self _ _) hremPos
                  have hrec := ih (l + 1) (remPos / 2 ^ htHeight l) _ s13 (by omega) (by omega)
                    htree_lt hpc13 hs13_2 hs13_3 hs13_4 hC13 (hinv12.of_memEq hmem13)
                  refine (SimRun.steps_then hstPost hrec).conseq (m₂ := 4 + htLoopMaxSteps (rem'' + 1) (l + 1))
                    le_rfl ?_
                  rintro t res c ⟨c', ⟨hmemT, hspT, hst', hcy', hmatch⟩, _, rfl⟩ _
                  refine ⟨fun a ha => by rw [hmemT a ha, hmem_s_s13 a ha], hspT,
                    by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, hmatch⟩)).conseq
              (m₂ := htLoopMaxSteps (rem' + 1) l - 51)
              (by simp only [htLoopMaxSteps]; unfold htLayerMaxSteps; omega) ?_
            rintro t res c ⟨s12, nextRoot, cVt, cTail, ⟨cV, ⟨_, _, _, _, _, hstV, hcyV, _, _⟩, _, rfl⟩, _,
              ⟨hmemT, hspT, hstT, hcyT, hmatch⟩, _, rfl⟩ _
            refine ⟨hmemT, hspT, ?_, ?_, hmatch⟩
            · simp only [ExecCost.add, htLoopMaxSteps] at *; unfold htLayerMaxSteps; omega
            · simp only [ExecCost.add, htLoopMaxCycles, ORACLE_QUERY_RISCV_CYCLES] at *
              unfold htLayerMaxCycles; omega
        · -- Rejected `H_wots`
          have hdw : decodeHWotsCarry l wAns = none := by
            unfold decodeHWotsCarry
            exact if_neg hok
          rw [hdw]; dsimp only
          have hkChc' : kChc ≤ 33 := by simpa [hok] using hkChc
          have hcChc' : cChc ≤ 48 := by simpa [hok] using hcChc
          have hs7_10' : s7.getReg .x10 = 0#64 := by simpa [hok] using hs7_10
          have hpc8 : s8.pc = AutoLayout.VR_PC_ver_fail := by
            simp only [hs8d, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, hs7_10']; decide
          refine (SimRun.of_steps_val none hChcAll).conseq (m₂ := htLoopMaxSteps (rem' + 1) l - 51)
            (by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          refine ⟨fun a ha => by rw [hmem8u a, hmem_s_u a ha],
            by rw [hregs_u8 .x2 (by decide), hregsU, hs4_2],
            by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega,
            by simp only [htLoopMaxCycles, ORACLE_QUERY_RISCV_CYCLES]
               have := htLayerMaxCycles_ge l; omega,
            hpc8⟩)).conseq
        (m₂ := htLoopMaxSteps (rem' + 1) l) (by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega) ?_
    rintro t res cost ⟨sHash, wAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _,
      ⟨hmemT, hspT, hst2, hcy2, hmatch⟩, _, rfl⟩ _
=======
      | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) ∧ HoutAt t topRoot
    refine (SimRun.bind hRes (m₂ := (htLayerMaxSteps l - 2092) + htLoopMaxSteps rem' (l + 1))
      (P₂ := fun _ _ _ => Pht2)
      (fun s8 res _ ⟨⟨hmemR, hregsR, hmatchR⟩, _, _⟩ _ => by
      have hmem_s_s8 : MemEqOutside (verHtMem sp) s s8 := MemEqOutside.mono hmemR (cover_res sp l hl4)
      have hs8_2 : s8.getReg .x2 = sp := by rw [hregsR .x2 (by decide), hsp]
      cases res with
      | none =>
        have hpc8 : s8.pc = AutoLayout.VR_PC_ver_fail := hmatchR
        refine (SimRun.of_steps_val (none : Option (BitVec 256)) (Steps.refl s8)).conseq
          (m₂ := (htLayerMaxSteps l - 2092) + htLoopMaxSteps rem' (l + 1)) (Nat.zero_le _) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨hmem_s_s8, hs8_2, Nat.zero_le _, Nat.zero_le _, hpc8⟩
      | some vHt =>
        obtain ⟨hpc8, hvalidW, h8_11, h8dig, hs8_3, hs8_8, hs8_18, hs8_19, hs8_20, hs8_21, hs8_26⟩ := hmatchR
        have hinv8 : HtInvFrom p (l + 1) s8 := hinv.resolve hl4 hmemR
        -- [318..319] CTRS[6] = step1Idx
        have hoblA : vrSymHtPreA.res.obligs s8 := by
          simp only [Result.obligs, vrSymHtPreA.res, Oblig.all]; try decide
        have hstPA : Steps verifyImage s8 2 2 _ := symRun_reloc vrSymHtPreA vrIndepHtPreA hsubPreA s8 hpc8 hoblA
        set s9 := vrSymHtPreA.res.st.toState s8 (vrSymHtPreA.res.pc.eval s8 + (TP 318 - 0x1000#64)) with hs9d
        have hpc9 : s9.pc = TP 320 := by simp only [hs9d, SymState.toState_pc, vrSymHtPreA.res, E.eval]; decide
        have hregs9 : RegsPreserved [.x5] s8 s9 := SymState.regsPreserved vrPresHtPreA s8 _
        have hm9 : ∀ a, s9.getMem a = if a = 4992#64 then s8.getReg .x11 else s8.getMem a := fun a => by
          simp only [hs9d, SymState.toState_getMem, vrSymHtPreA.res, memEval]; rfl
        have hs9_ctr : s9.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 (step1Idx l vHt) := by
          rw [hm9, if_pos (show ADDR_CTRS + 48#64 = 4992#64 from rfl)]; exact h8_11
        have hmem9 : MemEqOutside [(0x1380, 0x1388)] s8 s9 := by
          intro a ha
          have h1 := ha (0x1380, 0x1388) List.mem_cons_self
          rw [hm9, if_neg (fun heq => by rw [heq] at h1; revert h1; decide)]
        have hinv9 : HtInvFrom p (l + 1) s9 := hinv8.of_memEqOutside hmem9 htSafe_preA
        -- [320..323] s1 = gp, s8 = L, s9 = w - 1
        have hs9_26 : s9.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
          rw [hregs9 .x26 (by decide), hs8_26]
        have hs9_3 : s9.getReg .x3 = BitVec.ofNat 64 l := by
          rw [hregs9 .x3 (by decide), hs8_3]
        have hparl := hinv9.2.1 l hl4
        simp only at hparl
        obtain ⟨_, hpL, hpW, _, _, _, _, _, _, _, _, _⟩ := hparl
        have hoblB : vrSymHtPreB.res.obligs s9 := by
          simp only [Result.obligs, vrSymHtPreB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs9_26]
          interval_cases l <;> decide
        have hstPB : Steps verifyImage s9 4 4 _ := symRun_reloc vrSymHtPreB vrIndepHtPreB hsubPreB s9 hpc9 hoblB
        set s10 := vrSymHtPreB.res.st.toState s9 (vrSymHtPreB.res.pc.eval s9 + (TP 320 - 0x1000#64)) with hs10d
        have hpc10 : s10.pc = TP 324 := by
          simp only [hs10d, SymState.toState_pc, vrSymHtPreB.res, E.eval]; decide
        have hregs10 : RegsPreserved [.x9, .x24, .x25] s9 s10 := SymState.regsPreserved vrPresHtPreB s9 _
        have hmem10 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil vrMemNilHtPreB s9 _
        have hs10_9 : s10.getReg .x9 = BitVec.ofNat 64 l := by
          simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, hs9_3]
        have hs10_24 : s10.getReg .x24 = BitVec.ofNat 64 (htL l) := by
          simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, BinOp.eval, hs9_26]
          exact hpL
        have hs10_25 : s10.getReg .x25 = BitVec.ofNat 64 (htW l - 1) := by
          simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, BinOp.eval, hs9_26]
          rw [hpW]
          have h := bv_ofNat_add_neg1 (n := htW l - 1) (by interval_cases l <;> decide)
          rwa [Nat.sub_add_cancel hw1] at h
        -- [324] call ht_ver_tree
        have hstJ2 := vrCallVt s10 hpc10
        set s11 := (s10.setReg .x1 (TP 325)).setPC AutoLayout.VR_PC_ht_ver_tree with hs11d
        have hm11 : ∀ a, s11.getMem a = s9.getMem a := fun a => by
          rw [hs11d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem10]
        have hinv11 : HtInvFrom p (l + 1) s11 := hinv9.of_memEq hm11
        have hregs_8_11 : RegsPreserved [.x1, .x5, .x9, .x24, .x25] s8 s11 := by
          have hregsJ2 : RegsPreserved [.x1] s10 s11 :=
            (setReg_regsPreserved (by decide) s10 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          refine RegsPreserved.trans_same ?_ (hregsJ2.mono (by decide))
          refine RegsPreserved.trans_same ?_ (hregs10.mono (by decide))
          exact hregs9.mono (by decide)
        have hr11 : ∀ r, r ∉ [Reg.x1, .x5, .x9, .x24, .x25] → s11.getReg r = s8.getReg r :=
          fun r hr => hregs_8_11 r hr
        have hs11_r : ∀ r, r ≠ .x1 → s11.getReg r = s10.getReg r := fun r hr => by
          rw [hs11d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
        have hs11_ra : s11.getReg .x1 = TP 325 := by
          rw [hs11d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
        have hsumV : (∑ i ∈ Finset.range (htL l), htVf vHt i) = htV l := htVf_sum hvalidW
        have hL24 : htL l ≤ 24 := by interval_cases l <;> decide
        have hdig11 : ∀ ci < htL l,
            (s11.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf vHt ci := fun ci hci => by
          have hgb : s11.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) =
              s8.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
            have hm9' : ∀ a, (a.toNat < 0x1380 ∨ 0x1388 ≤ a.toNat) → s9.getMem a = s8.getMem a :=
              fun a ha => hmem9 a (fun rng hrng => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact ha)
            unfold MachineState.getByte
            rw [hm11, hm9' _ (by
              left
              rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add]
              have hal := (alignToDword_add_byteOffset (BitVec.ofNat 64 (0x1300 + ci)))
              have h1 : (alignToDword (BitVec.ofNat 64 (0x1300 + ci))).toNat ≤ (BitVec.ofNat 64 (0x1300 + ci)).toNat := by
                unfold alignToDword; simp [BitVec.toNat_and]; exact Nat.and_le_left
              rw [bv_ofNat_toNat_small (by omega)] at h1
              omega)]
          rw [hgb, h8dig ci hci]
          simp [wotsNat, htVf, show ci < 24 by omega]
        have hvt := htVerTree_spec l (remPos / 2 ^ htHeight l) (htHeight l) (remPos % 2 ^ htHeight l)
          (14 + htOthBase l) (139 + htAuthBase l) (step1Idx l vHt) (htVf vHt)
          (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)) (htAuthOf p l)
          hl4 hhl_ge hhl_lt hleaf_lt (length_reconstructWotsChains l vHt _ (length_htOthersOf p l))
          (length_htAuthOf p l) hob hab (step1Idx_lt l vHt) (fun ci hci => htVf_le hvalidW ci hci)
          s11 rfl
          (by rw [hr11 .x8 (by decide), hs8_8])
          (by rw [hs11_r .x9 (by decide), hs10_9])
          (by rw [hr11 .x18 (by decide), hs8_18])
          (by rw [hr11 .x19 (by decide), hs8_19])
          (by rw [hr11 .x20 (by decide), hs8_20])
          (by rw [hr11 .x21 (by decide), hs8_21])
          (by rw [hs11_r .x24 (by decide), hs10_24])
          (by rw [hs11_r .x25 (by decide), hs10_25])
          (by rw [hr11 .x2 (by decide), hs8_2]; exact hsp_al)
          (by rw [hr11 .x2 (by decide), hs8_2]; exact hsp_lo)
          (by rw [hr11 .x2 (by decide), hs8_2]; exact hsp_hi)
          (by rw [hm11]; exact hs9_ctr)
          hdig11
          (fun i hi => by
            rw [narr_reconstruct_getElem p hl4 vHt i hi]
            have hL := length_reconstructWotsChains l vHt (htStep1Of p l) (length_htOthersOf p l)
            exact hinv11.1 _ (chainIdxNat_lt hl4 (by omega) hob))
          (fun i hi => by
            rw [narr_htAuth_getElem p hl4 i hi]
            have hL := length_htAuthOf p l
            exact hinv11.1 _ (by omega))
        dsimp only at hvt
        rw [hsumV] at hvt
        have hPrep : Steps verifyImage s8 (2 + 4 + 1) (2 + 4 + 1) s11 := (hstPA.trans hstPB).trans hstJ2
        have hVtRun := SimRun.steps_then hPrep hvt
        have hmem_s_s11 : MemEqOutside (verHtMem sp) s s11 := by
          have h9 : MemEqOutside (verHtMem sp) s8 s9 := MemEqOutside.mono hmem9 (cover_one (by simp [verHtMem]))
          intro a ha; rw [hm11, h9 a ha, hmem_s_s8 a ha]
        let PhtTail : MachineState → Option (BitVec 256) → ExecCost → Prop := fun t res c =>
          MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
          c.steps ≤ 4 + htLoopMaxSteps rem' (l + 1) ∧
          c.cycles ≤ 4 + htLoopMaxCycles rem' (l + 1) ∧
          match res with
          | none => t.pc = AutoLayout.VR_PC_ver_fail
          | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) ∧ HoutAt t topRoot
        have hauthLen := length_htAuthOf p l
        refine SimRun.of_eq' (i₂ := verTreeM l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (htHeight l)
            (htVf vHt) (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)) (htAuthOf p l) >>=
          fun top => if htMerged l then
              verifyHtLoop p rem' (remPos / 2 ^ htHeight l)
                (mergedChildren (remPos % 2 ^ htHeight l / 2 ^ (htHeight l - 1)) top
                  ((htAuthOf p l).getD (htHeight l - 1) 0))
            else pure (some top)) ?_ ?_
        · by_cases hl3 : l = 3
          · subst hl3
            rw [verTreeM_top _ _ _ _ _ _ hauthLen]
            simp only [show htMerged 3 = false from rfl, Bool.false_eq_true, ↓reduceIte, bind_assoc]
          · have hm : htMerged l = true := by unfold htMerged; simp only [decide_eq_true_eq]; omega
            rw [verTreeM_merged hl3]
            simp only [hm, ↓reduceIte, bind_assoc]
        refine (SimRun.bind hVtRun (m₂ := 4 + htLoopMaxSteps rem' (l + 1)) (P₂ := fun _ _ _ => PhtTail)
          (fun s12 top _ ⟨_, ⟨hpc12, hH12, hCh12, hregs12, hmem12, _, _, _, _⟩, _, _⟩ _ => by
            have hpc12' : s12.pc = TP 325 := by rw [hpc12, hs11_ra]; decide
            have hs11_2 : s11.getReg .x2 = sp := by rw [hr11 .x2 (by decide), hs8_2]
            rw [hs11_2] at hmem12
            have hinv12 : HtInvFrom p (l + 1) s12 := hinv11.of_memEqOutside hmem12 (htSafe_vt hsp_lo)
            -- [325..328] tp = s2, gp++, blt gp, 4
            have hstPost : Steps verifyImage s12 4 4 _ :=
              symRun_reloc vrSymHtPost vrIndepHtPost hsubPost s12 hpc12' trivial
            set s13 := vrSymHtPost.res.st.toState s12 (vrSymHtPost.res.pc.eval s12 + (TP 325 - 0x1000#64))
              with hs13d
            have hregs13 : RegsPreserved [.x3, .x4, .x5] s12 s13 := SymState.regsPreserved vrPresHtPost s12 _
            have hmem13 : ∀ a, s13.getMem a = s12.getMem a := SymState.memEq_of_nil vrMemNilHtPost s12 _
            have hs12_3 : s12.getReg .x3 = BitVec.ofNat 64 l := by
              rw [hregs12 .x3 (by decide), hr11 .x3 (by decide), hs8_3]
            have hs12_18 : s12.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
              rw [hregs12 .x18 (by decide), hr11 .x18 (by decide), hs8_18]
            have hs12_2 : s12.getReg .x2 = sp := by
              rw [hregs12 .x2 (by decide), hr11 .x2 (by decide), hs8_2]
            have hs13_3 : s13.getReg .x3 = BitVec.ofNat 64 (l + 1) := by
              simp only [hs13d, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, BinOp.eval, hs12_3]
              rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
            have hs13_4 : s13.getReg .x4 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
              simp only [hs13d, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, hs12_18]
            have hs13_2 : s13.getReg .x2 = sp := by rw [hregs13 .x2 (by decide), hs12_2]
            have hmem_s_s13 : MemEqOutside (verHtMem sp) s s13 := by
              have h12 : MemEqOutside (verHtMem sp) s11 s12 := MemEqOutside.mono hmem12 (cover_vt sp)
              intro a ha; rw [hmem13, h12 a ha, hmem_s_s11 a ha]
            cases rem' with
            | zero =>
              have hl3 : l = 3 := by unfold D_LAYERS at hlrem; omega
              subst hl3
              have hH13 : HoutAt s13 top := HoutAt.of_memEq hmem13 hH12
              have hpc13 : s13.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) := by
                simp only [hs13d, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval, hs12_3]
                decide
              simp only [show htMerged 3 = false from rfl, Bool.false_eq_true, ↓reduceIte]
              refine (SimRun.of_steps_val (some top) hstPost).conseq (m₂ := 4 + htLoopMaxSteps 0 (3 + 1))
                (by simp [htLoopMaxSteps]) ?_
              rintro t res c ⟨rfl, rfl, rfl⟩ _
              exact ⟨hmem_s_s13, hs13_2, by simp [htLoopMaxSteps], by simp [htLoopMaxCycles], hpc13, hH13⟩
            | succ rem'' =>
              have hlt4 : l + 1 < 4 := by unfold D_LAYERS at hlrem; omega
              have hl3 : l ≠ 3 := by omega
              have hm : htMerged l = true := by unfold htMerged; simp only [decide_eq_true_eq]; omega
              simp only [hm, ↓reduceIte]
              have hC13 := ChildAt.of_memEq hmem13 (hCh12 hl3)
              have hslt : BitVec.slt (BitVec.ofNat 64 l + 1#64) 4#64 = true := by
                rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
                  show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
                  bv_ofNat_slt_small (a := l + 1) (b := 4) (by omega) (by decide)]
                simp [hlt4]
              have hpc13 : s13.pc = AutoLayout.VR_PC_ver_ht_loop := by
                simp only [hs13d, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval,
                  hs12_3, hslt, ↓reduceIte]
                decide
              have htree_lt : remPos / 2 ^ htHeight l < 2 ^ 37 :=
                lt_of_le_of_lt (Nat.div_le_self _ _) hremPos
              have hrec := ih (l + 1) (remPos / 2 ^ htHeight l) _ s13 (by omega) (by omega)
                htree_lt hpc13 hs13_2 hs13_3 hs13_4 hC13 (hinv12.of_memEq hmem13)
              refine (SimRun.steps_then hstPost hrec).conseq (m₂ := 4 + htLoopMaxSteps (rem'' + 1) (l + 1))
                le_rfl ?_
              rintro t res c ⟨c', ⟨hmemT, hspT, hst', hcy', hmatch⟩, _, rfl⟩ _
              refine ⟨fun a ha => by rw [hmemT a ha, hmem_s_s13 a ha], hspT,
                by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, hmatch⟩)).conseq
          (m₂ := (htLayerMaxSteps l - 2092) + htLoopMaxSteps rem' (l + 1))
          (by unfold htLayerMaxSteps; omega) ?_
        rintro t res c ⟨s12, nextRoot, cVt, cTail, ⟨cV, ⟨_, _, _, _, _, hstV, hcyV, _, _⟩, _, rfl⟩, _,
          ⟨hmemT, hspT, hstT, hcyT, hmatch⟩, _, rfl⟩ _
        refine ⟨hmemT, hspT, ?_, ?_, hmatch⟩
        · simp only [ExecCost.add] at *; unfold htLayerMaxSteps; omega
        · simp only [ExecCost.add] at *; unfold htLayerMaxCycles; omega)).conseq
      (m₂ := htLoopMaxSteps (rem' + 1) l) (by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega) ?_
    rintro t res cost ⟨sR, resR, c1, c2, ⟨_, hst1, hcy1⟩, _, ⟨hmemT, hspT, hst2, hcy2, hmatch⟩, _, rfl⟩ _
>>>>>>> parent883
    refine ⟨hmemT, hspT, ?_, ?_, hmatch⟩
    · simp only [ExecCost.add, htLoopMaxSteps] at *; have := htLayerMaxSteps_ge l; omega
    · simp only [ExecCost.add, htLoopMaxCycles] at *; have := htLayerMaxCycles_ge l; omega

<<<<<<< tail8
/-- Exact values of the HT-loop bounds for the full `d = 4` loop.
    Tail7: `+9` steps and cycles against the parent's `76,153` / `330,549` (`+3` on each merged layer). -/
theorem htLoopMax_four : htLoopMaxSteps 4 0 = 76162 ∧ htLoopMaxCycles 4 0 = 330558 := by decide
||||||| parent403
/-- Exact values of the HT-loop bounds for the full `d = 4` loop. -/
theorem htLoopMax_four : htLoopMaxSteps 4 0 = 76153 ∧ htLoopMaxCycles 4 0 = 330549 := by decide
=======
/-- Exact values of the HT-loop bounds for the full `d = 4` loop. -/
theorem htLoopMax_four : htLoopMaxSteps 4 0 = 64373 ∧ htLoopMaxCycles 4 0 = 319497 := by decide
>>>>>>> parent883

/-- **HT phase entry** (`_start` word `264` = `ver_ht_init`, `li gp, 0`, then `ver_ht_loop`): simulates
    `Scheme.verifyHtLoop p D_LAYERS pos cur` (`cur` = the merged forest root's children at `CHILD`). -/
theorem verHt_spec (p : ParsedSig) (sp : Word)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < htWireRadix l.val)
    (pos : Nat) (cur : Node × Node) (s : MachineState) (hpos : pos < 2 ^ 37)
    (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 264))
    (hsp : s.getReg .x2 = sp) (hs4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hC : ChildAt s cur) (hinv : HtInv p s) :
    -- Tail7: against `verifyHtLoop7`.
    SimRun verifyImage s (Tail7.verifyHtLoop7 p D_LAYERS pos cur) (1 + htLoopMaxSteps 4 0)
      (fun t res cost =>
        MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
        cost.steps ≤ 1 + htLoopMaxSteps 4 0 ∧ cost.cycles ≤ 1 + htLoopMaxCycles 4 0 ∧
        match res with
        | none => t.pc = AutoLayout.VR_PC_ver_fail
        | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) ∧ HoutAt t topRoot) := by
  have hsubInit : CodeAt verifyImage (TP 264) vrBlkHtInit :=
    CodeAt.sub codeAt_verifyTop 264 1 (by rw [verifyTopCode_len]; decide)
  have hst0 : Steps verifyImage s 1 1 _ := symRun_reloc vrSymHtInit vrIndepHtInit hsubInit s hpc trivial
  set s1 := vrSymHtInit.res.st.toState s (vrSymHtInit.res.pc.eval s + (TP 264 - 0x1000#64)) with hs1d
  have hpc1 : s1.pc = AutoLayout.VR_PC_ver_ht_loop := by
    simp only [hs1d, SymState.toState_pc, vrSymHtInit.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x3] s s1 := SymState.regsPreserved vrPresHtInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilHtInit s _
  have hs1_3 : s1.getReg .x3 = BitVec.ofNat 64 0 := by simp [hs1d, vrSymHtInit.res, RegFile.get, E.eval]
  have hloop := verHtLoop_spec p sp hsp_al hsp_lo hsp_hi hctrs 4 0 pos cur s1 (by omega) (by decide) hpos
    hpc1 (by rw [hregs1 .x2 (by decide), hsp]) hs1_3 (by rw [hregs1 .x4 (by decide), hs4])
    (ChildAt.of_memEq hmem1 hC) (hinv.from0.of_memEq hmem1)
  refine (SimRun.steps_then hst0 hloop).conseq le_rfl ?_
  rintro t res c ⟨c', ⟨hmemT, hspT, hst', hcy', hmatch⟩, _, rfl⟩ _
  exact ⟨fun a ha => by rw [hmemT a ha, hmem1], hspT, by simp [ExecCost.add]; omega,
    by simp [ExecCost.add]; omega, hmatch⟩

end ShrincsGolfCandidate.Bgs4.Machine.VerHtLoop
