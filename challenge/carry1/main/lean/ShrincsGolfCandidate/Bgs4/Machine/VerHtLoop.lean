import ShrincsGolfCandidate.Bgs4.Machine.VerTree

/-!
# `S = 2,883 B` `verify` hypertree loop (`ver_ht_loop`, `_start` words `264..328`, `340..349`)

Carry1 (`S = 2,874 B`): a patched copy of the accepted 2,881-byte leader's `Bgs4/Machine/VerHtLoop.lean` (the
organizer's repository, Apache License 2.0). One probe per layer: word `316` calls `vdec` (`VerCarry.vdec_spec`,
taken here as the hypothesis `hvdec`), word `317` branches to `ver_fail` on a rejected digest (the retry stub at
words `340..349` is unreachable); the digits read so far are kept in `DIGV` (`CarryAt`); layer 3 runs the splice
(`VerTree.htVerTreeTop_none` / `htVerTreeTop_some`). `HT_PARAMS`: only the layer fields the loop reads
(`HtLayerParamsAt`, a projection of `TablesAndCtrs.HtParamsCarryAt`); `NARR`: every wire node but slot `179`
(`NarrExcept`), which holds the gate and raw bits until the splice. The text below this note is the leader's where
it was kept.

Proves `verHtLoop_spec`: from `ver_ht_loop = 0x1424` with `gp = l`, `tp = remPos`, the ordered merged-root
children `cur : Node × Node` at `CHILD` (`VerTree.ChildAt`), the wire nodes of a `ParsedSig p` in `NARR` but slot
`179` (`NarrExcept`) and the carry (`CarryAt cin ds`), the `d = 4` HT loop lockstep-simulates
`Scheme.verifyHtLoop p cin rem remPos cur ds`:

* per layer: `HT_PARAMS[l]` → `s3 = h`, `s5 = OB_l`, `s0 = AB_l = 139 + htAuthBase l`, `s4 = leaf`, `s2 = tree`;
  merged `H_wots` (`hwots_child_to_hbuf`): `lo128(CHILD[0])`, `lo128(CHILD[1])` in words `2..5`, the two
  `nodeHiBit`s in `w0[48..50)`, the full counter `CTRS[l + 1]` in `w0[24..48)` (below `htMaxCtr l`, the hypothesis
  `hctrs`: the radix is never a literal here); `vdec` (reject, or `DIGV[l] = d`, the digits at `DIGITS`,
  `a1 = step1Idx` → `CTRS[6]`); `ht_ver_tree` (`VerTree.htVerTree_spec`, `verTreeM`) on `reconstructWotsChains l v
  (htStep1Of p l) (htOthersOf p l)` and `htAuthOf p l`;
* merged layers (`l < 3`) leave the next children in `CHILD`; the top layer (`l = 3`) runs the splice
  (`htVerTreeTop_none` / `htVerTreeTop_some`), leaves the raw root in `HOUT` and exits to the PK check (word `329`);
* a digest `vdec` rejects goes to `ver_fail` (word `350`, `0x1578`) at once, as `Scheme.probeHWots` returns `none`.

Exact per-layer step / cycle bounds (`htLayerMaxSteps`, `htLayerMaxCycles`) built from
`VerTree.htVerTreeMaxSteps / MaxCycles` at `sumV = htV l`; `verHt_spec` is the entry at word `264`.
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
open ShrincsGolfCandidate.Bgs4.Machine.VerTree
open ShrincsGolfCandidate.Bgs4.Machine.VerCarry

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

private theorem vrCallVdec : ∀ s : MachineState, s.pc = TP 316 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 317)).setPC AutoLayout.VR_PC_vdec) :=
  Steps.of_jal_ra_code codeAt_verifyTop 316 0x6fd000ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallVt : ∀ s : MachineState, s.pc = TP 324 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 325)).setPC AutoLayout.VR_PC_ht_ver_tree) :=
  Steps.of_jal_ra_code codeAt_verifyTop 324 0x065000ef#32 _ rfl rfl _ _ rfl (by decide)

/-! ### Hypertree-phase memory invariant -/

/-- `unpack_sig`'s HT counters at `CTRS[l + 1] = ADDR_CTRS + 8 (l + 1)`. -/
def CtrsHtAt (p : ParsedSig) (s : MachineState) : Prop :=
  ∀ l : Fin D_LAYERS, s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) = BitVec.ofNat 64 (p.ctrsHt l)

/-- `HT_PARAMS[l]`'s layer fields the loop reads (`+0` height, `+8` `L`, `+16` `w`, `+72` `OB`, `+104` `AB`):
    a projection of `TablesAndCtrs.HtParamsCarryAt` (the invariant after `cinit`). -/
def HtLayerParamsAt (s : MachineState) : Prop :=
  ∀ l < 4,
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
    s.getMem b = BitVec.ofNat 64 (htHeight l) ∧
    s.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
    s.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
    s.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase l) ∧
    s.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase l)

/-- `NARR` holds the wire nodes of `p`, except slot `TOP_IDX = 179` (completed at layer 3 by `rsn179`). -/
def NarrExcept (s : MachineState) (p : ParsedSig) : Prop :=
  ∀ i < N_NARR, i ≠ TOP_IDX → NarrAt s i (narrNodeOf p i)

/-- Memory invariant of the hypertree phase: wire nodes in `NARR` (but slot `179`), `HT_PARAMS`, HT counters. -/
def HtInv (p : ParsedSig) (s : MachineState) : Prop :=
  NarrExcept s p ∧ HtLayerParamsAt s ∧ CtrsHtAt p s

/-- Ranges avoiding `CTRS[1..5)`, `HT_PARAMS` and `NARR`. -/
def HtSafe (ranges : List (Nat × Nat)) : Prop :=
  ∀ rng ∈ ranges, (rng.2 ≤ 0x1358 ∨ 0x1378 ≤ rng.1) ∧ (rng.2 ≤ 0x2c00 ∨ 0x2e00 ≤ rng.1) ∧
    (rng.2 ≤ 0x3000 ∨ 0x4680 ≤ rng.1)

private theorem htParams_word_toNat (l k : Nat) (hl : l < 4) (hk : k < 128) :
    (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k).toNat = 0x2c00 + 128 * l + k := by
  rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add, bv_ofNat_add,
    bv_ofNat_toNat_small (by omega)]

theorem htParams_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (hpar : HtLayerParamsAt s) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x2c00 ∨ 0x2e00 ≤ rng.1) : HtLayerParamsAt t := by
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
  obtain ⟨h0, h1, h2, h9, h13⟩ := hpl
  exact ⟨hw0.trans h0, (hw 8 (by decide)).trans h1, (hw 16 (by decide)).trans h2,
    (hw 72 (by decide)).trans h9, (hw 104 (by decide)).trans h13⟩

theorem ctrsHt_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {p : ParsedSig}
    (hctr : CtrsHtAt p s) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1358 ∨ 0x1378 ≤ rng.1) : CtrsHtAt p t := by
  intro l
  have hl : l.val < 4 := l.isLt
  rw [hm (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) (fun rng hrng => by
    have := hs rng hrng
    rw [bv_ofNat_toNat_small (by omega)]; omega)]
  exact hctr l

theorem NarrExcept.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {p : ParsedSig}
    (h : NarrExcept s p) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x3000 ∨ 0x4680 ≤ rng.1) : NarrExcept t p :=
  fun i hi hne => NarrAt.of_memEqOutside hi hm hs (h i hi hne)

theorem HtInv.of_memEqOutside {ranges : List (Nat × Nat)} {p : ParsedSig} {s t : MachineState}
    (h : HtInv p s) (hm : MemEqOutside ranges s t) (hs : HtSafe ranges) : HtInv p t :=
  ⟨NarrExcept.of_memEqOutside h.1 hm (fun rng hrng => (hs rng hrng).2.2),
   htParams_of_memEqOutside h.2.1 hm (fun rng hrng => (hs rng hrng).2.1),
   ctrsHt_of_memEqOutside h.2.2 hm (fun rng hrng => (hs rng hrng).1)⟩

theorem HtInv.of_memEq {p : ParsedSig} {s t : MachineState}
    (h : HtInv p s) (hm : ∀ a, t.getMem a = s.getMem a) : HtInv p t :=
  h.of_memEqOutside (ranges := []) (fun a _ => hm a) (fun _ h => by simp at h)

/-- Memory written while the digest of layer `l` is probed: `HBUF`, `HOUT`, `DIGITS`, `DIGV[l]` and `vdec`'s
    stack (`112` bytes below `sp`). -/
def htResMem (sp : Word) (l : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x1300, 0x1318), (0x2ec0 + 8 * l, 0x2ec8 + 8 * l),
    (sp.toNat - 112, sp.toNat)]

/-- The counters of the layers `≥ l0` (not yet resolved) are still `unpack_sig`'s. -/
def CtrsFrom (p : ParsedSig) (l0 : Nat) (s : MachineState) : Prop :=
  ∀ l : Fin D_LAYERS, l0 ≤ l.val →
    s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) = BitVec.ofNat 64 (p.ctrsHt l)

/-- Hypertree invariant for the layers `≥ l0`: wire nodes in `NARR` (but slot `179`), `HT_PARAMS`, the counters. -/
def HtInvFrom (p : ParsedSig) (l0 : Nat) (s : MachineState) : Prop :=
  NarrExcept s p ∧ HtLayerParamsAt s ∧ CtrsFrom p l0 s

theorem HtInv.from0 {p : ParsedSig} {s : MachineState} (h : HtInv p s) : HtInvFrom p 0 s :=
  ⟨h.1, h.2.1, fun l _ => h.2.2 l⟩

theorem HtInvFrom.of_memEqOutside {ranges : List (Nat × Nat)} {p : ParsedSig} {l0 : Nat} {s t : MachineState}
    (h : HtInvFrom p l0 s) (hm : MemEqOutside ranges s t) (hs : HtSafe ranges) : HtInvFrom p l0 t :=
  ⟨NarrExcept.of_memEqOutside h.1 hm (fun rng hrng => (hs rng hrng).2.2),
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

/-- Probing the digest of layer `l` keeps the invariant for the later layers. -/
theorem HtInvFrom.resolve {p : ParsedSig} {l : Nat} {sp : Word} {s t : MachineState} (hl : l < 4)
    (hsp : 0x6000 ≤ sp.toNat)
    (h : HtInvFrom p l s) (hm : MemEqOutside (htResMem sp l) s t) : HtInvFrom p (l + 1) t := by
  refine ⟨NarrExcept.of_memEqOutside h.1 hm ?_, htParams_of_memEqOutside h.2.1 hm ?_, fun j hj => ?_⟩
  · intro rng hrng
    simp only [htResMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · intro rng hrng
    simp only [htResMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · have hj4 : j.val < 4 := j.isLt
    rw [hm (BitVec.ofNat 64 (0x1350 + 8 * (j.val + 1))) (fun rng hrng => by
      rw [bv_ofNat_toNat_small (by omega)]
      simp only [htResMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega)]
    exact h.2.2 j (by omega)

private theorem htSafe_hbuf : HtSafe [(0x1000, 0x1040)] := by unfold HtSafe; decide
private theorem htSafe_hout : HtSafe [(0x1200, 0x1220)] := by unfold HtSafe; decide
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
    (hC : ChildAt s cur) (hpar0 : HtLayerParamsAt s)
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
  obtain ⟨hp0, _, _, hp72, hp104⟩ := hpar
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

/-- Memory written by the HT loop: `HBUF`, `HOUT`, `DIGITS`, `CTRS[6]`, `EBUF`, `CHILD`, `DIGV`, the two low words
    of `NARR[179]` (the splice) and the stack below `sp` (`vdec` and the unrank: `112` bytes). -/
def verHtMem (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1300, 0x1318), (0x1380, 0x1388), (0x2800, 0x2980),
    (0x2a40, 0x2a78), (0x2ec0, 0x2ee0), (0x4660, 0x4670), (sp.toNat - 112, sp.toNat)]

/-- `wots_unrank`'s bound (M1's `wotsUnrankMaxCycles`, steps and cycles). -/
def vdecU (l : Nat) : Nat := if l < 2 then 4985 else 4192

/-- Per-layer step bound: the probe (`49` pre-hash + `H_wots`, `mv a0, gp`, `jal vdec`, `vdec ≤ 60 + U`, `beqz`),
    `11` glue (`7` before and `4` after `ht_ver_tree`), `ht_ver_tree` at `sumV = htV l`, and at layer `3` the
    splice (`38`). -/
def htLayerMaxSteps (l : Nat) : Nat :=
  (53 + (60 + vdecU l)) + 11 + htVerTreeMaxSteps (htL l) (htHeight l) (htV l) + (if l = 3 then 38 else 0)

/-- Per-layer cycle bound: the probe (`49` + the `130`-cycle `H_wots` block + `3` glue + `vdec ≤ 78 + U`), `11`
    glue, `ht_ver_tree`, and at layer `3` the splice (`53`). -/
def htLayerMaxCycles (l : Nat) : Nat :=
  (182 + (78 + vdecU l)) + 11 + htVerTreeMaxCycles (htL l) (htHeight l) (htV l) + (if l = 3 then 53 else 0)

def htLoopMaxSteps : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, l => htLayerMaxSteps l + htLoopMaxSteps rem (l + 1)

def htLoopMaxCycles : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, l => htLayerMaxCycles l + htLoopMaxCycles rem (l + 1)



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
  · exact ⟨(sp.toNat - 112, sp.toNat), by simp [verHtMem], by dsimp only; omega, le_rfl⟩

private theorem cover_res (sp : Word) (l : Nat) (hl : l < 4) :
    ∀ rng₁ ∈ htResMem sp l, ∃ rng₂ ∈ verHtMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := by
  intro rng hr
  simp only [htResMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0x1000, 0x11c0), by simp [verHtMem], le_rfl, by decide⟩
  · exact ⟨(0x1200, 0x1220), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1300, 0x1318), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2ec0, 0x2ee0), by simp [verHtMem], by dsimp only; omega, by dsimp only; omega⟩
  · exact ⟨(sp.toNat - 112, sp.toNat), by simp [verHtMem], le_rfl, le_rfl⟩

/-! ### One probe of a layer digest (`Scheme.probeHWots`, `_start` words `265..317`) -/

/-- `vdec`'s contract as the loop uses it: the conclusion of `VerCarry.vdec_spec` at `U = vdecU l`, for every state
    at `vdec`'s entry that keeps the loop's invariant `VInv` (the callee tables) with the layer digest in `HOUT`.
    `VerifyProof` discharges it from `vdec_spec` and M1's `checkHwotsCarry_spec` / `wotsUnrank_spec_verify`. -/
def VdecContract (sp : Word) (VInv : MachineState → Prop) : Prop :=
  ∀ (l : Nat) (ans : BitVec 256) (u : MachineState), l < 4 → u.pc = AutoLayout.VR_PC_vdec →
    u.getReg .x3 = BitVec.ofNat 64 l → u.getReg .x10 = BitVec.ofNat 64 l → u.getReg .x2 = sp →
    HoutAt u ans → VInv u →
    ∃ (k c : Nat) (t : MachineState), k ≤ 60 + vdecU l ∧ c ≤ 78 + vdecU l ∧ Steps verifyImage u k c t ∧
      t.pc = u.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved vdecClob u t ∧
      MemEqOutside [(0x1300, 0x1318), (0x2ec0 + 8 * l, 0x2ec8 + 8 * l), (sp.toNat - 112, sp.toNat)] u t ∧
      match Carry1.decodePairC l ans with
      | none => t.getReg .x10 = 0#64
      | some (v, d) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 (step1Idx l v) ∧
          t.getMem (BitVec.ofNat 64 (0x2ec0 + 8 * l)) = BitVec.ofNat 64 d ∧
          ∀ ci < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = wotsNat v ci

/-- Registers clobbered while a layer's digest is probed: the pre-hash registers, `ra` and `vdec`'s. -/
def htAttClob : List Reg := [.x1, .x8, .x18, .x19, .x20, .x21, .x26] ++ vdecClob

/-- The state at `[318]` once the probe of layer `l` has accepted `(vHt, d)`: `a1 = step1Idx`, the digits in
    `DIGITS`, `DIGV[l] = d`, and the layer registers of the pre-hash block. -/
def HtProbed (l remPos : Nat) (vHt : WotsDigits) (d : Nat) (t : MachineState) : Prop :=
  t.pc = TP 318 ∧ wotsValid l vHt ∧ d < Carry1.htDigitRadix l ∧ t.getReg .x11 = BitVec.ofNat 64 (step1Idx l vHt) ∧
  (∀ ci < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = wotsNat vHt ci) ∧
  t.getMem (BitVec.ofNat 64 (0x2ec0 + 8 * l)) = BitVec.ofNat 64 d ∧
  t.getReg .x3 = BitVec.ofNat 64 l ∧
  t.getReg .x8 = BitVec.ofNat 64 (139 + htAuthBase l) ∧
  t.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
  t.getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
  t.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
  t.getReg .x21 = BitVec.ofNat 64 (14 + htOthBase l) ∧
  t.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)

/-- Postcondition of the probe of layer `l` started in `s`. -/
def ProbePost (sp : Word) (l remPos : Nat) (s t : MachineState) (res : Option (WotsDigits × Nat)) : Prop :=
  MemEqOutside (htResMem sp l) s t ∧ RegsPreserved htAttClob s t ∧
  match res with
  | none => t.pc = AutoLayout.VR_PC_ver_fail
  | some (vHt, d) => HtProbed l remPos vHt d t

/-- **One probe**: from `ver_ht_loop` with the full counter `c < htMaxCtr l` at `CTRS[l + 1]`, the pre-hash block,
    the `H_wots` query, `mv a0, gp; call vdec; beqz a0, ver_fail` lockstep-simulate `Scheme.probeHWots`: one query,
    then `decodePairC`; a rejected digest reaches `ver_fail`. -/
theorem htProbe_spec (sp : Word) (VInv : MachineState → Prop) (hvdec : VdecContract sp VInv)
    (hVInv : ∀ u v, VInv u → MemEqOutside (verHtMem sp) u v → VInv v)
    (l remPos c : Nat) (cur : Node × Node) (s : MachineState)
    (hl4 : l < 4) (hremPos : remPos < 2 ^ 37) (hc : c < htMaxCtr l) (hc24 : c < 2 ^ 24)
    (hpc : s.pc = TP 265) (hs2 : s.getReg .x2 = sp) (hs3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hs4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hC : ChildAt s cur) (hpar : HtLayerParamsAt s)
    (hcell : s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) = BitVec.ofNat 64 c) (hinv : VInv s) :
    SimRun verifyImage s
      (probeHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) c cur) (53 + (60 + vdecU l))
      (fun t res cost => ProbePost sp l remPos s t res ∧ cost.steps ≤ 53 + (60 + vdecU l) ∧
        cost.cycles ≤ 182 + (78 + vdecU l)) := by
  have hecall_code : verifyTopCode[314]? = some 0x00000073#32 := rfl
  have hsubDw : CodeAt verifyImage (TP 315) vrBlkHtDw :=
    CodeAt.sub codeAt_verifyTop 315 1 (by rw [verifyTopCode_len]; decide)
  have hsubChk : CodeAt verifyImage (TP 317) vrBlkHtChk :=
    CodeAt.sub codeAt_verifyTop 317 1 (by rw [verifyTopCode_len]; decide)
  obtain ⟨s4, hst4, hpc4, hq4, hv4, hs4_5, hs4_12, hs4_8, hs4_18, hs4_19, hs4_20, hs4_21, hs4_26,
      hregs4, hmem4⟩ :=
    htPre_spec l remPos c cur s hl4 hremPos hc24 hpc hs3 hs4 hC hpar hcell
  have hs4_3 : s4.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs4 .x3 (by decide), hs3]
  have hs4_2 : s4.getReg .x2 = sp := by rw [hregs4 .x2 (by decide), hs2]
  have hfEcall : fetch verifyImage s4 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_verifyTop 314 _ hecall_code s4 hpc4, decode_ecall]
  have hPreHash := SimRun.steps_then hst4 (SimRun.of_hash hfEcall hs4_5 hv4 hq4)
  have hprobe : probeHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) c cur =
      (qQuery (wireHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) c cur.1 cur.2) >>= fun wAns =>
        pure (Carry1.decodePairC l wAns)) := by
    unfold probeHWots; rw [if_pos hc]; rfl
  rw [hprobe]
  refine (SimRun.bind hPreHash (m₂ := 3 + (60 + vdecU l))
    (P₂ := fun _ _ _ t res cost =>
      ProbePost sp l remPos s t res ∧ cost.steps ≤ 3 + (60 + vdecU l) ∧ cost.cycles ≤ 3 + (78 + vdecU l))
    (fun sH wAns _ ⟨_, ⟨hsH, _⟩, _, _⟩ _ => by
    subst hsH
    set u := writeHash s4 wAns with hu
    have hpcH : u.pc = TP 315 := by rw [hu, writeHash_pc, hpc4]; decide
    have hHu : HoutAt u wAns := HoutAt.writeHash wAns hs4_12
    have hmemU : MemEqOutside [(0x1200, 0x1220)] s4 u := writeHash_memEqOutside_hout s4 wAns hs4_12
    have hregsU : ∀ r, u.getReg r = s4.getReg r := fun r => by rw [hu, writeHash_getReg]
    -- [315] mv a0, gp
    have hstDw : Steps verifyImage u 1 1 _ := symRun_reloc vrSymHtDw vrIndepHtDw hsubDw u hpcH trivial
    set s5 := vrSymHtDw.res.st.toState u (vrSymHtDw.res.pc.eval u + (TP 315 - 0x1000#64)) with hs5d
    have hpc5 : s5.pc = TP 316 := by simp only [hs5d, SymState.toState_pc, vrSymHtDw.res, E.eval]; decide
    have hregs5 : RegsPreserved [.x10] u s5 := SymState.regsPreserved vrPresHtDw u _
    have hmem5 : ∀ a, s5.getMem a = u.getMem a := SymState.memEq_of_nil vrMemNilHtDw u _
    have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 l := by
      simp only [hs5d, SymState.toState_getReg, vrSymHtDw.res, RegFile.get, E.eval, hregsU, hs4_3]
    -- [316] call vdec
    have hstJ := vrCallVdec s5 hpc5
    set s6 := (s5.setReg .x1 (TP 317)).setPC AutoLayout.VR_PC_vdec with hs6d
    have hm6 : ∀ a, s6.getMem a = u.getMem a := fun a => by
      rw [hs6d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem5]
    have hs6_r : ∀ r, r ≠ .x1 → r ≠ .x10 → s6.getReg r = s4.getReg r := fun r h1 h10 => by
      rw [hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),
        hregs5 r (by simp [h10]), hregsU]
    have hs6_10 : s6.getReg .x10 = BitVec.ofNat 64 l := by
      rw [hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_10]
    have hinv6 : VInv s6 := by
      refine hVInv s s6 hinv (fun a ha => ?_)
      rw [hm6 a, hmemU a (fun rng hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          exact ha (0x1200, 0x1220) (by simp [verHtMem])),
        hmem4 a (fun rng hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          have := ha (0x1000, 0x11c0) (by simp [verHtMem]); simp only at this ⊢; omega)]
    obtain ⟨kV, cV, s7, hkV, hcV, hstV, hpcV, hregsV, hmemV, hres⟩ :=
      hvdec l wAns s6 hl4 rfl (by rw [hs6_r .x3 (by decide) (by decide), hs4_3]) hs6_10
        (by rw [hs6_r .x2 (by decide) (by decide), hs4_2])
        (HoutAt.of_memEq hm6 hHu) hinv6
    have hpc7 : s7.pc = TP 317 := by
      rw [hpcV, hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
    -- [317] beqz a0, ver_fail
    have hstChk : Steps verifyImage s7 1 1 _ := symRun_reloc vrSymHtChk vrIndepHtChk hsubChk s7 hpc7 trivial
    set s8 := vrSymHtChk.res.st.toState s7 (vrSymHtChk.res.pc.eval s7 + (TP 317 - 0x1000#64)) with hs8d
    have hregs8 : RegsPreserved [] s7 s8 := SymState.regsPreserved vrPresHtChk s7 _
    have hmem8 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil vrMemNilHtChk s7 _
    have hAll : Steps verifyImage u (1 + 1 + kV + 1) (1 + 1 + cV + 1) s8 :=
      Steps.of_eq (((hstDw.trans hstJ).trans hstV).trans hstChk) (by omega) (by omega)
    have hregs_s8 : RegsPreserved htAttClob s s8 := by
      intro r hr
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      have hr10 : r ≠ .x10 := fun h => hr (by subst h; decide)
      have hrV : r ∉ vdecClob := fun h => hr (List.mem_append_right _ h)
      rw [hregs8 r (by simp), hregsV r hrV, hs6_r r hr1 hr10,
        hregs4 r (fun h => hr (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))]
    have hmem_s8 : MemEqOutside (htResMem sp l) s s8 := by
      intro a ha
      have h1 := ha (0x1000, 0x1040) (by simp [htResMem])
      have h2 := ha (0x1200, 0x1220) (by simp [htResMem])
      rw [hmem8 a, hmemV a (fun rng hr => ha rng (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> simp [htResMem])),
        hm6 a,
        hmemU a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact h2),
        hmem4 a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact h1)]
    have hregs48 : ∀ r, r ≠ .x1 → r ∉ vdecClob → s8.getReg r = s4.getReg r := fun r h1 hV => by
      rw [hregs8 r (by simp), hregsV r hV, hs6_r r h1 (fun h => hV (by subst h; decide))]
    cases hdec : Carry1.decodePairC l wAns with
    | none =>
      rw [hdec] at hres
      have hpc8 : s8.pc = AutoLayout.VR_PC_ver_fail := by
        simp only [hs8d, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, hres,
          beq_self_eq_true, ↓reduceIte]
        decide
      refine (SimRun.of_steps_val (none : Option (WotsDigits × Nat)) hAll).conseq (by omega) ?_
      rintro t res c' ⟨rfl, rfl, rfl⟩ _
      exact ⟨⟨hmem_s8, hregs_s8, hpc8⟩, by dsimp only; omega, by dsimp only; omega⟩
    | some vd =>
      obtain ⟨vHt, d⟩ := vd
      rw [hdec] at hres
      obtain ⟨h7_10, h7_11, h7_dv, h7dig⟩ := hres
      have hpc8 : s8.pc = TP 318 := by
        simp only [hs8d, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, h7_10,
          show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
        decide
      refine (SimRun.of_steps_val (some (vHt, d)) hAll).conseq (by omega) ?_
      rintro t res c' ⟨rfl, rfl, rfl⟩ _
      refine ⟨⟨hmem_s8, hregs_s8, ?_⟩, by dsimp only; omega, by dsimp only; omega⟩
      refine ⟨hpc8, Carry1.decodePairC_valid hdec, Carry1.decodePairC_digit_lt hdec,
        by rw [hregs8 .x11 (by simp)]; exact h7_11, ?_,
        by rw [hmem8]; exact h7_dv,
        by rw [hregs_s8 .x3 (by decide), hs3],
        by rw [hregs48 .x8 (by decide) (by decide), hs4_8],
        by rw [hregs48 .x18 (by decide) (by decide), hs4_18],
        by rw [hregs48 .x19 (by decide) (by decide), hs4_19],
        by rw [hregs48 .x20 (by decide) (by decide), hs4_20],
        by rw [hregs48 .x21 (by decide) (by decide), hs4_21],
        by rw [hregs48 .x26 (by decide) (by decide), hs4_26]⟩
      intro ci hci
      have hgb : s8.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s7.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
        unfold MachineState.getByte; rw [hmem8]
      rw [hgb]; exact h7dig ci hci)).conseq (m₂ := 53 + (60 + vdecU l)) (by omega) ?_
  rintro t res cost ⟨sHash, wAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hpost, hst2, hcy2⟩, _, rfl⟩ _
  refine ⟨hpost, ?_, ?_⟩
  · simp only [ExecCost.add] at *; omega
  · simp only [ExecCost.add, blocks_wireHWots, ORACLE_QUERY_RISCV_CYCLES] at *; omega

/-! ### The carried inputs in memory, and the glue after a probe (`_start` words `318..324`) -/

/-- The carried inputs during the HT phase: `NARR[179] = gate + 2^16 raw` (until the splice), `HIDIG[178] = sq`, and
    the digits read so far at `DIGV[0 .. |ds|)`. -/
def CarryAt (cin : Carry1.TopCarry) (ds : List Nat) (s : MachineState) : Prop :=
  NarrAt s TOP_IDX (BitVec.ofNat 129 (cin.gate + 2 ^ 16 * cin.raw)) ∧
  s.getByte 0x49b2#64 = BitVec.ofNat 8 cin.sq ∧
  ∀ j < ds.length, s.getMem (BitVec.ofNat 64 (0x2ec0 + 8 * j)) = BitVec.ofNat 64 (ds.getD j 0)

theorem CarryAt.of_memEqOutside {ranges : List (Nat × Nat)} {cin : Carry1.TopCarry} {ds : List Nat}
    {s t : MachineState} (h : CarryAt cin ds s) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, (rng.2 ≤ 0x2ec0 ∨ 0x2ec0 + 8 * ds.length ≤ rng.1) ∧ (rng.2 ≤ 0x4660 ∨ 0x4678 ≤ rng.1) ∧
      (rng.2 ≤ 0x49b0 ∨ 0x49b8 ≤ rng.1)) (hds : ds.length ≤ 4) : CarryAt cin ds t := by
  obtain ⟨hN, hQ, hD⟩ := h
  have hw : ∀ a : Word, 0x4660 ≤ a.toNat → a.toNat < 0x4678 → t.getMem a = s.getMem a := fun a h1 h2 =>
    hm a (fun rng hr => by have := (hs rng hr).2.1; omega)
  refine ⟨⟨(hw (narrW TOP_IDX 0) (by decide) (by decide)).trans hN.1,
    (hw (narrW TOP_IDX 8) (by decide) (by decide)).trans hN.2.1,
    (hw (narrW TOP_IDX 16) (by decide) (by decide)).trans hN.2.2⟩, ?_, ?_⟩
  · unfold MachineState.getByte
    rw [hm (alignToDword 0x49b2#64) (fun rng hr => by
      have := (hs rng hr).2.2
      have e : (alignToDword 0x49b2#64).toNat = 0x49b0 := by decide
      rw [e]; omega)]
    exact hQ
  · intro j hj
    rw [hm (BitVec.ofNat 64 (0x2ec0 + 8 * j)) (fun rng hr => by
      have := (hs rng hr).1
      rw [bv_ofNat_toNat_small (by omega)]; omega)]
    exact hD j hj

theorem CarryAt.of_memEq {cin : Carry1.TopCarry} {ds : List Nat} {s t : MachineState}
    (h : CarryAt cin ds s) (hm : ∀ a, t.getMem a = s.getMem a) (hds : ds.length ≤ 4) : CarryAt cin ds t :=
  h.of_memEqOutside (ranges := []) (fun a _ => hm a) (fun _ h => by simp at h) hds

/-- `[318..324]` after an accepted probe: `CTRS[6] = step1Idx`, `s1 = gp`, `s8 = L`, `s9 = w - 1`, `call ht_ver_tree`. -/
private theorem htPrep_spec (l remPos : Nat) (vHt : WotsDigits) (d : Nat) (s8 : MachineState)
    (hl4 : l < 4) (h8 : HtProbed l remPos vHt d s8) (hpar : HtLayerParamsAt s8) :
    ∃ s11 : MachineState, Steps verifyImage s8 7 7 s11 ∧ s11.pc = AutoLayout.VR_PC_ht_ver_tree ∧
      s11.getReg .x1 = TP 325 ∧
      s11.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 (step1Idx l vHt) ∧
      MemEqOutside [(0x1380, 0x1388)] s8 s11 ∧
      s11.getReg .x9 = BitVec.ofNat 64 l ∧
      s11.getReg .x24 = BitVec.ofNat 64 (htL l) ∧
      s11.getReg .x25 = BitVec.ofNat 64 (htW l - 1) ∧
      (∀ r, r ∉ [Reg.x1, .x5, .x9, .x24, .x25] → s11.getReg r = s8.getReg r) ∧
      ∀ ci < htL l, (s11.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf vHt ci := by
  obtain ⟨hpc8, hvalidW, _, h8_11, h8dig, _, hs8_3, _, _, _, _, _, hs8_26⟩ := h8
  have hw1 : 1 ≤ htW l := by interval_cases l <;> decide
  have hsubPreA : CodeAt verifyImage (TP 318) vrBlkHtPreA :=
    CodeAt.sub codeAt_verifyTop 318 2 (by rw [verifyTopCode_len]; decide)
  have hsubPreB : CodeAt verifyImage (TP 320) vrBlkHtPreB :=
    CodeAt.sub codeAt_verifyTop 320 4 (by rw [verifyTopCode_len]; decide)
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
  have hs9_26 : s9.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    rw [hregs9 .x26 (by decide), hs8_26]
  have hs9_3 : s9.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs9 .x3 (by decide), hs8_3]
  have hpar9 : HtLayerParamsAt s9 := htParams_of_memEqOutside hpar hmem9 (by
    intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; decide)
  have hparl := hpar9 l hl4
  simp only at hparl
  obtain ⟨_, hpL, hpW, _, _⟩ := hparl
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
  have hstJ2 := vrCallVt s10 hpc10
  set s11 := (s10.setReg .x1 (TP 325)).setPC AutoLayout.VR_PC_ht_ver_tree with hs11d
  have hm11 : ∀ a, s11.getMem a = s9.getMem a := fun a => by
    rw [hs11d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem10]
  have hs11_r : ∀ r, r ≠ .x1 → s11.getReg r = s10.getReg r := fun r hr => by
    rw [hs11d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  refine ⟨s11, Steps.of_eq ((hstPA.trans hstPB).trans hstJ2) rfl rfl, rfl, ?_, by rw [hm11]; exact hs9_ctr,
    fun a ha => by rw [hm11, hmem9 a ha], by rw [hs11_r .x9 (by decide), hs10_9],
    by rw [hs11_r .x24 (by decide), hs10_24], by rw [hs11_r .x25 (by decide), hs10_25], ?_, ?_⟩
  · rw [hs11d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  · intro r hr
    have h1 : r ≠ .x1 := fun h => hr (by simp [h])
    rw [hs11_r r h1, hregs10 r (fun h => hr (by simp at h ⊢; tauto)), hregs9 r (fun h => hr (by simp at h ⊢; tauto))]
  · intro ci hci
    have hgb : s11.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s8.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
      have hm9' : ∀ a, (a.toNat < 0x1380 ∨ 0x1388 ≤ a.toNat) → s9.getMem a = s8.getMem a :=
        fun a ha => hmem9 a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact ha)
      have hL24 : htL l ≤ 24 := by interval_cases l <;> decide
      unfold MachineState.getByte
      rw [hm11, hm9' _ (by
        left
        rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add]
        have h1 : (alignToDword (BitVec.ofNat 64 (0x1300 + ci))).toNat ≤ (BitVec.ofNat 64 (0x1300 + ci)).toNat := by
          unfold alignToDword; simp [BitVec.toNat_and]; exact Nat.and_le_left
        rw [bv_ofNat_toNat_small (by omega)] at h1
        omega)]
    rw [hgb, h8dig ci hci]
    have hL24 : htL l ≤ 24 := by interval_cases l <;> decide
    simp [wotsNat, htVf, show ci < 24 by omega]

private theorem htParamsBounds (l : Nat) (hl : l < 4) :
    14 + htOthBase l + htL l ≤ N_NARR ∧ 139 + htAuthBase l + htHeight l ≤ N_NARR ∧
    1 ≤ htHeight l ∧ htHeight l < 32 ∧ 1 ≤ htW l := by
  interval_cases l <;> decide

private theorem SimRun.of_eq' {image : Image} {s : MachineState} {α : Type}
    {i₁ i₂ : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (h : i₁ = i₂) (hr : SimRun image s i₂ m P) : SimRun image s i₁ m P := h ▸ hr

private theorem chainIdx_ne_top {l si ci : Nat} (hl : l < 4) (hci : ci < htL l) :
    chainIdxNat l (14 + htOthBase l) si ci ≠ TOP_IDX := by
  unfold chainIdxNat TOP_IDX
  interval_cases l <;> simp [htOthBase, htL] at hci ⊢ <;> split_ifs <;> omega

/-- The top layer's exit: after `ht_ver_tree` (any ideal `X` with the `htVerTreeTop_some` post), `[325..328]`
    (`tp = s2`, `gp++`, `blt gp, 4` falls through) reaches the PK check with the root in `HOUT`. -/
private theorem verHtTop_post (sp : Word) (s s8 s11 : MachineState) (X : OracleComp HashSpec (BitVec 256))
    (M1 C1 : Nat) (hst11 : Steps verifyImage s8 7 7 s11) (hra11 : s11.getReg .x1 = TP 325)
    (hs11_3 : s11.getReg .x3 = BitVec.ofNat 64 3) (hs11_2 : s11.getReg .x2 = sp) (hsp_lo : 0x6000 ≤ sp.toNat)
    (hmem_s_s11 : MemEqOutside (verHtMem sp) s s11)
    (hT : SimRun verifyImage s11 X M1 (fun t root cost => t.pc = s11.getReg .x1 &&& ~~~1#64 ∧ HoutAt t root ∧
        RegsPreserved htVerTreeClob s11 t ∧
        MemEqOutside (htVerTreeMem (s11.getReg .x2) ++ [(0x4660, 0x4670)]) s11 t ∧
        cost.steps ≤ M1 ∧ cost.cycles ≤ C1)) :
    SimRun verifyImage s8 (X >>= fun top => (pure (some top) : OracleComp HashSpec (Option (BitVec 256))))
      (7 + M1 + 4)
      (fun t res c => c.steps ≤ 7 + M1 + 4 ∧ c.cycles ≤ 7 + C1 + 4 ∧
        match res with
        | none => t.pc = AutoLayout.VR_PC_ver_fail
        | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) ∧ HoutAt t topRoot ∧
            MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp) := by
  have hsubPost : CodeAt verifyImage (TP 325) vrBlkHtPost :=
    CodeAt.sub codeAt_verifyTop 325 4 (by rw [verifyTopCode_len]; decide)
  refine (SimRun.bind (SimRun.steps_then hst11 hT) (m₂ := 4)
    (P₂ := fun _ _ _ t res c => c.steps ≤ 4 ∧ c.cycles ≤ 4 ∧
      match res with
      | none => t.pc = AutoLayout.VR_PC_ver_fail
      | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) ∧ HoutAt t topRoot ∧
          MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp)
    (fun s12 top _ hP _ => by
      obtain ⟨c', ⟨hpc12, hH12, hregs12, hmem12, _, _⟩, _, _⟩ := hP
      have hpc12' : s12.pc = TP 325 := by rw [hpc12, hra11]; decide
      have hstPost : Steps verifyImage s12 4 4 _ :=
        symRun_reloc vrSymHtPost vrIndepHtPost hsubPost s12 hpc12' trivial
      set s13 := vrSymHtPost.res.st.toState s12 (vrSymHtPost.res.pc.eval s12 + (TP 325 - 0x1000#64)) with hs13d
      have hregs13 : RegsPreserved [.x3, .x4, .x5] s12 s13 := SymState.regsPreserved vrPresHtPost s12 _
      have hmem13 : ∀ a, s13.getMem a = s12.getMem a := SymState.memEq_of_nil vrMemNilHtPost s12 _
      have hs12_3 : s12.getReg .x3 = BitVec.ofNat 64 3 := by rw [hregs12 .x3 (by decide), hs11_3]
      have hs12_2 : s12.getReg .x2 = sp := by rw [hregs12 .x2 (by decide), hs11_2]
      have hpc13 : s13.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) := by
        simp only [hs13d, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval, hs12_3]
        decide
      rw [hs11_2] at hmem12
      have hmem_s_s13 : MemEqOutside (verHtMem sp) s s13 := by
        intro a ha
        rw [hmem13, hmem12 a (fun rng hr => by
          simp only [htVerTreeMem, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ha _ (by simp [verHtMem])
          · exact ha _ (by simp [verHtMem])
          · exact ha _ (by simp [verHtMem])
          · exact ha _ (by simp [verHtMem])
          · have := ha (sp.toNat - 112, sp.toNat) (by simp [verHtMem]); simp only at this ⊢; omega
          · exact ha _ (by simp [verHtMem])), hmem_s_s11 a ha]
      refine (SimRun.of_steps_val (some top) hstPost).conseq le_rfl ?_
      rintro t res c ⟨rfl, rfl, rfl⟩ _
      exact ⟨le_rfl, le_rfl, hpc13, HoutAt.of_memEq hmem13 hH12, hmem_s_s13,
        by rw [hregs13 .x2 (by decide), hs12_2]⟩)).conseq (le_refl _) ?_
  rintro t res cost ⟨s12, top, c1, c2, ⟨c', ⟨_, _, _, _, hst1, hcy1⟩, _, rfl⟩, _, ⟨hst2, hcy2, hmatch⟩, _, rfl⟩ _
  exact ⟨by simp only [ExecCost.add] at *; omega, by simp only [ExecCost.add] at *; omega, hmatch⟩

/-- Layer 3's accepted-splice cost (`[318..324]` + `htVerTreeTop_some` + `[325..328]`) fits the layer budget less
    the probe: steps `845 + 57 L + 26 V` on both sides at `B = 6`. Stated for variables (small context for `omega`). -/
private theorem htTop_steps_le (L V B : Nat) (hL : L = htL 3) (hV : V = htV 3) (hB : B ≤ 6) :
    7 + (7 + (51 * L + 26 * V + (37 + 6 * L + 24 * B)) + 641 + 5) + 4 ≤
      (htLayerMaxSteps 3 - (53 + (60 + vdecU 3))) + htLoopMaxSteps 0 (3 + 1) := by
  have hH : htHeight 3 = 9 := rfl
  simp only [htLayerMaxSteps, htVerTreeMaxSteps, htLoopMaxSteps, ↓reduceIte, hH, ← hL, ← hV]
  omega

/-- Cycles: `2830 + 57 L + 158 V` on both sides at `B = 6`. -/
private theorem htTop_cycles_le (L V B : Nat) (hL : L = htL 3) (hV : V = htV 3) (hB : B ≤ 6) :
    7 + (7 + (51 * L + 158 * V + (39 + 6 * L + 154 * B)) + 1844 + 5) + 4 ≤
      (htLayerMaxCycles 3 - (182 + (78 + vdecU 3))) + htLoopMaxCycles 0 (3 + 1) := by
  have hH : htHeight 3 = 9 := rfl
  simp only [htLayerMaxCycles, htVerTreeMaxCycles, htLoopMaxCycles, ↓reduceIte, hH, ← hL, ← hV]
  omega

/-- Layer 3 after an accepted probe: `[318..324]`, then `ht_ver_tree` with the splice (`htVerTreeTop_none` /
    `htVerTreeTop_some` on `topRecomp ⟨gate, raw, ds ++ [d], sq⟩`), then `[325..328]` (exit to the PK check). The
    ideal `I` is the layer-3 branch of `Scheme.verifyHtLoop` after the probe, given by its two shapes. -/
private theorem verHtTop_tail (p : ParsedSig) (cin : Carry1.TopCarry) (sp : Word)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hcg : cin.gate < 2 ^ 16) (hcr : cin.raw < 2 ^ 42) (hcs : cin.sq < 64)
    (l remPos : Nat) (hl3 : l = 3) (hl4 : l < 4) (hremPos : remPos < 2 ^ 37) (s s8 : MachineState)
    (ds : List Nat) (vHt : WotsDigits) (d : Nat)
    (hdsl : ds.length = l) (hdsr : ∀ j, j < l → ds.getD j 0 < Carry1.htDigitRadix j)
    (hmatchR : HtProbed l remPos vHt d s8) (hmemR : MemEqOutside (htResMem sp l) s s8)
    (hinv : HtInvFrom p l s) (hcar : CarryAt cin ds s) (hs8_2 : s8.getReg .x2 = sp)
    (hmem_s_s8 : MemEqOutside (verHtMem sp) s s8)
    (hob : 14 + htOthBase l + htL l ≤ N_NARR) (hab : 139 + htAuthBase l + htHeight l ≤ N_NARR)
    (hleaf_lt : remPos % 2 ^ htHeight l < 4096)
    (I : OracleComp HashSpec (Option (BitVec 256)))
    (hI_none : Carry1.topRecomp ⟨cin.gate, cin.raw, ds ++ [d], cin.sq⟩ = none →
      I = (verifyLeafM 3 (remPos / 2 ^ htHeight 3) (remPos % 2 ^ htHeight 3) (htVf vHt)
        (reconstructWotsChains 3 vHt (htStep1Of p 3) (htOthersOf p 3)) >>= fun _ =>
          (pure none : OracleComp HashSpec (Option (BitVec 256)))))
    (hI_some : ∀ node, Carry1.topRecomp ⟨cin.gate, cin.raw, ds ++ [d], cin.sq⟩ = some node →
      I = ((verifyLeafM 3 (remPos / 2 ^ htHeight 3) (remPos % 2 ^ htHeight 3)
        (htVf vHt) (reconstructWotsChains 3 vHt (htStep1Of p 3) (htOthersOf p 3)) >>= fun la =>
          authClimbM 3 (remPos / 2 ^ htHeight 3) 0 (remPos % 2 ^ htHeight 3)
            (topSpliceAuth (htAuthOf p 3) node) la) >>= fun top =>
          (pure (some top) : OracleComp HashSpec (Option (BitVec 256))))) :
    SimRun verifyImage s8 I ((htLayerMaxSteps l - (53 + (60 + vdecU l))) + htLoopMaxSteps 0 (l + 1))
      (fun t res c =>
        c.steps ≤ (htLayerMaxSteps l - (53 + (60 + vdecU l))) + htLoopMaxSteps 0 (l + 1) ∧
        c.cycles ≤ (htLayerMaxCycles l - (182 + (78 + vdecU l))) + htLoopMaxCycles 0 (l + 1) ∧
        match res with
        | none => t.pc = AutoLayout.VR_PC_ver_fail
        | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) ∧ HoutAt t topRoot ∧
            MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp) := by
  have hsubPost : CodeAt verifyImage (TP 325) vrBlkHtPost :=
    CodeAt.sub codeAt_verifyTop 325 4 (by rw [verifyTopCode_len]; decide)
  have h8 := hmatchR
  obtain ⟨hpc8, hvalidW, hdT, h8_11, h8dig, h8_dv, hs8_3, hs8_8, hs8_18, hs8_19, hs8_20, hs8_21,
    hs8_26⟩ := hmatchR
  have hinv8 : HtInvFrom p (l + 1) s8 := hinv.resolve hl4 hsp_lo hmemR
  have hcar8 : CarryAt cin (ds ++ [d]) s8 := by
    obtain ⟨hN, hQ, hD⟩ := hcar.of_memEqOutside hmemR (fun rng hr => by
      simp only [htResMem, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega) (by omega)
    refine ⟨hN, hQ, fun j hj => ?_⟩
    rw [List.length_append, List.length_singleton] at hj
    by_cases hjl : j < ds.length
    · rw [hD j hjl]
      congr 1
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjl]
    · have hj' : j = ds.length := by omega
      subst hj'
      have hg : (ds ++ [d]).getD ds.length 0 = d := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
      rw [hg, hdsl]; exact h8_dv
  obtain ⟨s11, hst11, hpc11, hra11, hctr11, hmem811, hs11_9, hs11_24, hs11_25, hr11, hdig11⟩ :=
    htPrep_spec l remPos vHt d s8 hl4 h8 hinv8.2.1
  have hinv11 : HtInvFrom p (l + 1) s11 := hinv8.of_memEqOutside hmem811 htSafe_preA
  have hcar11 : CarryAt cin (ds ++ [d]) s11 := hcar8.of_memEqOutside hmem811 (fun rng hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; simp only; omega)
    (by simp only [List.length_append, List.length_singleton]; omega)
  have hs11_2 : s11.getReg .x2 = sp := by rw [hr11 .x2 (by decide), hs8_2]
  have hsumV : (∑ i ∈ Finset.range (htL l), htVf vHt i) = htV l := htVf_sum hvalidW
  have hmem_s_s11 : MemEqOutside (verHtMem sp) s s11 := by
    have h9 : MemEqOutside (verHtMem sp) s8 s11 := MemEqOutside.mono hmem811 (cover_one (by simp [verHtMem]))
    intro a ha; rw [h9 a ha, hmem_s_s8 a ha]
  have hauthLen := length_htAuthOf p l
  have hchains : ∀ i (hi : i < (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)).length),
      NarrAt s11 (chainIdxNat l (14 + htOthBase l) (step1Idx l vHt) i)
        (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l))[i] := fun i hi => by
    rw [narr_reconstruct_getElem p hl4 vHt i hi]
    have hL := length_reconstructWotsChains l vHt (htStep1Of p l) (length_htOthersOf p l)
    exact hinv11.1 _ (chainIdxNat_lt hl4 (by omega) hob) (chainIdx_ne_top hl4 (by omega))
  have hB6 := htWotsLeafBlocks_le l
  subst hl3
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, ds = [a, b, c] := by
    match ds, hdsl with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  have ha := hdsr 0 (by decide)
  have hb := hdsr 1 (by decide)
  have hcc := hdsr 2 (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at ha hb hcc
  obtain ⟨hN179, hQ, hD⟩ := hcar11
  have hd0 : s11.getMem 0x2ec0#64 = BitVec.ofNat 64 a := hD 0 (by simp)
  have hd1 : s11.getMem 0x2ec8#64 = BitVec.ofNat 64 b := hD 1 (by simp)
  have hd2 : s11.getMem 0x2ed0#64 = BitVec.ofNat 64 c := hD 2 (by simp)
  have hd3 : s11.getMem 0x2ed8#64 = BitVec.ofNat 64 d := hD 3 (by simp)
  have hT0 : Carry1.htDigitRadix 0 = 58099 := rfl
  have hT1 : Carry1.htDigitRadix 1 = 58099 := rfl
  have hT2 : Carry1.htDigitRadix 2 = 54666 := rfl
  have hT3 : Carry1.htDigitRadix 3 = 54666 := rfl
  rw [hT0] at ha; rw [hT1] at hb; rw [hT2] at hcc; rw [hT3] at hdT
  have hsp11 := (show (s11.getReg .x2).toNat = sp.toNat by rw [hs11_2])
  cases hrec : Carry1.topRecomp ⟨cin.gate, cin.raw, [a, b, c] ++ [d], cin.sq⟩ with
  | none =>
    have hT := htVerTreeTop_none (remPos / 2 ^ htHeight 3) (remPos % 2 ^ htHeight 3) (14 + htOthBase 3)
      (step1Idx 3 vHt) (htVf vHt) (reconstructWotsChains 3 vHt (htStep1Of p 3) (htOthersOf p 3))
      cin.gate cin.raw a b c d cin.sq hrec hcg hcr ha hb hcc hdT hcs hleaf_lt
      (length_reconstructWotsChains 3 vHt _ (length_htOthersOf p 3)) hob (step1Idx_lt 3 vHt)
      (fun ci hci => htVf_le hvalidW ci hci) s11 hpc11
      (by rw [hr11 .x8 (by decide), hs8_8]; rfl) hs11_9
      (by rw [hr11 .x18 (by decide), hs8_18]) (by rw [hr11 .x19 (by decide), hs8_19]; rfl)
      (by rw [hr11 .x20 (by decide), hs8_20]) (by rw [hr11 .x21 (by decide), hs8_21])
      hs11_24 hs11_25 (by rw [hs11_2]; exact hsp_al) (by rw [hs11_2]; exact hsp_lo)
      (by rw [hs11_2]; exact hsp_hi) hctr11 hdig11 hchains hd0 hd1 hd2 hd3 hQ hN179
      (narrNodeOf p RSN_HOOK) (hinv11.1 RSN_HOOK (by decide) (by decide))
    rw [hI_none hrec]
    rw [hsumV] at hT
    refine (SimRun.steps_then hst11 hT).conseq (by
        simp only [htLayerMaxSteps, htVerTreeMaxSteps, htLoopMaxSteps, ↓reduceIte]; omega) ?_
    rintro t res cost ⟨c', ⟨hres, hpcT, hstT, hcyT⟩, _, rfl⟩ _
    subst hres
    refine ⟨?_, ?_, hpcT⟩
    · simp only [ExecCost.add, htLayerMaxSteps, htVerTreeMaxSteps, htLoopMaxSteps, ↓reduceIte]; omega
    · simp only [ExecCost.add, htLayerMaxCycles, htVerTreeMaxCycles, htLoopMaxCycles, ↓reduceIte]; omega
  | some node =>
    have hrec' : Carry1.topRecomp ⟨cin.gate, cin.raw, [a, b, c, d], cin.sq⟩ = some node := by
      simpa only [List.cons_append, List.nil_append] using hrec
    have htk : (List.take 8 (htAuthOf p 3)).length = 8 := by
      rw [List.length_take, hauthLen]; decide
    have hlenA : (topSpliceAuth (htAuthOf p 3) node).length = 9 := by
      unfold topSpliceAuth GC_LEVEL; rw [List.length_append, htk]; rfl
    have hA8 : (topSpliceAuth (htAuthOf p 3) node).getD 8 0 = node := by
      unfold topSpliceAuth GC_LEVEL
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [htk]), htk]; rfl
    have hAmem : ∀ i, i < 8 → NarrAt s11 (171 + i) ((topSpliceAuth (htAuthOf p 3) node).getD i 0) := by
      intro i hi
      have hi' : i < (htAuthOf p 3).length := by rw [hauthLen]; simp [htHeight]; omega
      have hg : (topSpliceAuth (htAuthOf p 3) node).getD i 0 = (htAuthOf p 3)[i] := by
        have hlt : i < (List.take 8 (htAuthOf p 3)).length := by simp; omega
        rw [List.getD_eq_getElem?_getD]
        unfold topSpliceAuth GC_LEVEL
        rw [List.getElem?_append_left hlt, List.getElem?_take_of_lt hi, List.getElem?_eq_getElem hi',
          Option.getD_some]
      rw [hg, narr_htAuth_getElem p hl4 i hi']
      exact hinv11.1 (171 + i) (by unfold N_NARR; omega) (by unfold TOP_IDX; omega)
    have hT := htVerTreeTop_some (remPos / 2 ^ htHeight 3) (remPos % 2 ^ htHeight 3) (14 + htOthBase 3)
      (step1Idx 3 vHt) (htVf vHt) (reconstructWotsChains 3 vHt (htStep1Of p 3) (htOthersOf p 3))
      (topSpliceAuth (htAuthOf p 3) node)
      cin.gate cin.raw a b c d cin.sq node hrec' hcg hcr ha hb hcc hdT hcs hleaf_lt
      (length_reconstructWotsChains 3 vHt _ (length_htOthersOf p 3)) hob (step1Idx_lt 3 vHt)
      (fun ci hci => htVf_le hvalidW ci hci) hlenA hA8 s11 hpc11
      (by rw [hr11 .x8 (by decide), hs8_8]; rfl) hs11_9
      (by rw [hr11 .x18 (by decide), hs8_18]) (by rw [hr11 .x19 (by decide), hs8_19]; rfl)
      (by rw [hr11 .x20 (by decide), hs8_20]) (by rw [hr11 .x21 (by decide), hs8_21])
      hs11_24 hs11_25 (by rw [hs11_2]; exact hsp_al) (by rw [hs11_2]; exact hsp_lo)
      (by rw [hs11_2]; exact hsp_hi) hctr11 hdig11 hchains hd0 hd1 hd2 hd3 hQ hN179 hAmem
    rw [hsumV] at hT
    have hs11_3 : s11.getReg .x3 = BitVec.ofNat 64 3 := by rw [hr11 .x3 (by decide), hs8_3]
    have hP := verHtTop_post sp s s8 s11 _ _ _ hst11 hra11 hs11_3 hs11_2 hsp_lo hmem_s_s11 hT
    have hmS := htTop_steps_le (htL 3) (htV 3) (htWotsLeafBlocks 3) rfl rfl hB6
    have hmC := htTop_cycles_le (htL 3) (htV 3) (htWotsLeafBlocks 3) rfl rfl hB6
    rw [hI_some node hrec]
    refine hP.conseq hmS ?_
    rintro t res cost ⟨hst, hcy, hmatch⟩ _
    exact ⟨le_trans hst hmS, le_trans hcy hmC, hmatch⟩

/-- **`ver_ht_loop` spec** (carry1): exact lockstep simulation of the hypertree loop against
    `Scheme.verifyHtLoop p cin rem remPos cur ds`: per layer one probe (`htProbe_spec`, `vdec` through `hvdec`),
    then `ht_ver_tree` (layers `0..2`: `htVerTree_spec`; layer `3`: `htVerTreeTop_none` / `htVerTreeTop_some` on
    `topRecomp ⟨gate, raw, ds ++ [d], sq⟩`). The digits read so far sit at `DIGV` (`CarryAt`). -/
theorem verHtLoop_spec (p : ParsedSig) (cin : Carry1.TopCarry) (sp : Word)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (VInv : MachineState → Prop) (hvdec : VdecContract sp VInv)
    (hVInv : ∀ u v, VInv u → MemEqOutside (verHtMem sp) u v → VInv v)
    (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < htMaxCtr l.val)
    (hcg : cin.gate < 2 ^ 16) (hcr : cin.raw < 2 ^ 42) (hcs : cin.sq < 64) :
    ∀ (rem l remPos : Nat) (cur : Node × Node) (ds : List Nat) (s : MachineState),
      1 ≤ rem → l + rem = D_LAYERS → ds.length = l →
      (∀ j, j < l → ds.getD j 0 < Carry1.htDigitRadix j) → remPos < 2 ^ 37 →
      s.pc = AutoLayout.VR_PC_ver_ht_loop →
      s.getReg .x2 = sp →
      s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x4 = BitVec.ofNat 64 remPos →
      ChildAt s cur → HtInvFrom p l s → CarryAt cin ds s → VInv s →
      SimRun verifyImage s (verifyHtLoop p cin rem remPos cur ds) (htLoopMaxSteps rem l)
        (fun t res cost =>
          cost.steps ≤ htLoopMaxSteps rem l ∧ cost.cycles ≤ htLoopMaxCycles rem l ∧
          match res with
          | none => t.pc = AutoLayout.VR_PC_ver_fail
          | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) ∧ HoutAt t topRoot ∧
              MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp) := by
  have hsubPost : CodeAt verifyImage (TP 325) vrBlkHtPost :=
    CodeAt.sub codeAt_verifyTop 325 4 (by rw [verifyTopCode_len]; decide)
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro l remPos cur ds s _ hlrem hdsl hdsr hremPos hpc hsp hs3 hs4 hC hinv hcar hV
    have hlD : l < D_LAYERS := by unfold D_LAYERS at *; omega
    have hl4 : l < 4 := hlD
    have hl_eq : D_LAYERS - (rem' + 1) = l := by omega
    obtain ⟨hob, hab, hhl_ge, hhl_lt, hw1⟩ := htParamsBounds l hl4
    have hhl_le : htHeight l ≤ 10 := by interval_cases l <;> decide
    have hleaf_lt : remPos % 2 ^ htHeight l < 4096 :=
      lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (le_trans (Nat.pow_le_pow_right (by decide) hhl_le) (by decide))
    have hc := hctrs ⟨l, hlD⟩
    have hc24 : p.ctrsHt ⟨l, hlD⟩ < 2 ^ 24 := lt_of_lt_of_le hc (le_trans (htMaxCtr_le l) (by decide))
    have hProbe := htProbe_spec sp VInv hvdec hVInv l remPos (p.ctrsHt ⟨l, hlD⟩) cur s hl4 hremPos hc hc24
      (by rw [hpc]; decide) hsp hs3 hs4 hC hinv.2.1 (hinv.2.2 ⟨l, hlD⟩ le_rfl) hV
    unfold verifyHtLoop
    simp only [hl_eq]
    refine (SimRun.bind hProbe (m₂ := (htLayerMaxSteps l - (53 + (60 + vdecU l))) + htLoopMaxSteps rem' (l + 1))
      (P₂ := fun _ _ _ t res c =>
        c.steps ≤ (htLayerMaxSteps l - (53 + (60 + vdecU l))) + htLoopMaxSteps rem' (l + 1) ∧
        c.cycles ≤ (htLayerMaxCycles l - (182 + (78 + vdecU l))) + htLoopMaxCycles rem' (l + 1) ∧
        match res with
        | none => t.pc = AutoLayout.VR_PC_ver_fail
        | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) ∧ HoutAt t topRoot ∧
            MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp)
      (fun s8 res _ ⟨⟨hmemR, hregsR, hmatchR⟩, _, _⟩ _ => by
      have hmem_s_s8 : MemEqOutside (verHtMem sp) s s8 := MemEqOutside.mono hmemR (cover_res sp l hl4)
      have hs8_2 : s8.getReg .x2 = sp := by rw [hregsR .x2 (by decide), hsp]
      rcases res with _ | ⟨vHt, d⟩
      · have hpc8 : s8.pc = AutoLayout.VR_PC_ver_fail := hmatchR
        refine (SimRun.of_steps_val (none : Option (BitVec 256)) (Steps.refl s8)).conseq (Nat.zero_le _) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨Nat.zero_le _, Nat.zero_le _, hpc8⟩
      · have h8 := hmatchR
        obtain ⟨hpc8, hvalidW, hdT, h8_11, h8dig, h8_dv, hs8_3, hs8_8, hs8_18, hs8_19, hs8_20, hs8_21,
          hs8_26⟩ := hmatchR
        have hinv8 : HtInvFrom p (l + 1) s8 := hinv.resolve hl4 hsp_lo hmemR
        have hV8 : VInv s8 := hVInv s s8 hV hmem_s_s8
        have hcar8 : CarryAt cin (ds ++ [d]) s8 := by
          obtain ⟨hN, hQ, hD⟩ := hcar.of_memEqOutside hmemR (fun rng hr => by
            simp only [htResMem, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega) (by omega)
          refine ⟨hN, hQ, fun j hj => ?_⟩
          rw [List.length_append, List.length_singleton] at hj
          by_cases hjl : j < ds.length
          · rw [hD j hjl]
            congr 1
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjl]
          · have hj' : j = ds.length := by omega
            subst hj'
            have hg : (ds ++ [d]).getD ds.length 0 = d := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
            rw [hg, hdsl]; exact h8_dv
        obtain ⟨s11, hst11, hpc11, hra11, hctr11, hmem811, hs11_9, hs11_24, hs11_25, hr11, hdig11⟩ :=
          htPrep_spec l remPos vHt d s8 hl4 h8 hinv8.2.1
        have hinv11 : HtInvFrom p (l + 1) s11 := hinv8.of_memEqOutside hmem811 htSafe_preA
        have hcar11 : CarryAt cin (ds ++ [d]) s11 := hcar8.of_memEqOutside hmem811 (fun rng hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; simp only; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
        have hs11_2 : s11.getReg .x2 = sp := by rw [hr11 .x2 (by decide), hs8_2]
        have hsumV : (∑ i ∈ Finset.range (htL l), htVf vHt i) = htV l := htVf_sum hvalidW
        have hmem_s_s11 : MemEqOutside (verHtMem sp) s s11 := by
          have h9 : MemEqOutside (verHtMem sp) s8 s11 := MemEqOutside.mono hmem811 (cover_one (by simp [verHtMem]))
          intro a ha; rw [h9 a ha, hmem_s_s8 a ha]
        have hV11 : VInv s11 := hVInv s s11 hV hmem_s_s11
        have hauthLen := length_htAuthOf p l
        have hchains : ∀ i (hi : i < (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)).length),
            NarrAt s11 (chainIdxNat l (14 + htOthBase l) (step1Idx l vHt) i)
              (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l))[i] := fun i hi => by
          rw [narr_reconstruct_getElem p hl4 vHt i hi]
          have hL := length_reconstructWotsChains l vHt (htStep1Of p l) (length_htOthersOf p l)
          exact hinv11.1 _ (chainIdxNat_lt hl4 (by omega) hob) (chainIdx_ne_top hl4 (by omega))
        have hB6 := htWotsLeafBlocks_le l
        by_cases hl3 : l = 3
        · subst hl3
          have hrem0 : rem' = 0 := by unfold D_LAYERS at hlrem; omega
          subst hrem0
          exact verHtTop_tail p cin sp hsp_al hsp_lo hsp_hi hcg hcr hcs 3 remPos rfl (by decide) hremPos s s8 ds vHt d
            hdsl hdsr h8 hmemR hinv hcar hs8_2 hmem_s_s8 hob hab hleaf_lt _
            (fun h => by simp only [show htMerged 3 = false from rfl, Bool.false_eq_true, ↓reduceIte, h])
            (fun node h => by
              simp only [show htMerged 3 = false from rfl, Bool.false_eq_true, ↓reduceIte, h, bind_assoc])
        · -- layers 0..2: `ht_ver_tree` on a merged layer, then the next layer
          have hl3' : l < 3 := by omega
          have hlast : 139 + htAuthBase l + htHeight l ≤ 171 := by interval_cases l <;> decide
          have hvt := htVerTree_spec l (remPos / 2 ^ htHeight l) (htHeight l) (remPos % 2 ^ htHeight l)
            (14 + htOthBase l) (139 + htAuthBase l) (step1Idx l vHt) (htVf vHt)
            (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)) (htAuthOf p l)
            hl4 hhl_ge hhl_lt hleaf_lt (length_reconstructWotsChains l vHt _ (length_htOthersOf p l))
            hauthLen hob hab (step1Idx_lt l vHt) (fun ci hci => htVf_le hvalidW ci hci)
            s11 hpc11 (by rw [hr11 .x8 (by decide), hs8_8]) hs11_9 (by rw [hr11 .x18 (by decide), hs8_18])
            (by rw [hr11 .x19 (by decide), hs8_19]) (by rw [hr11 .x20 (by decide), hs8_20])
            (by rw [hr11 .x21 (by decide), hs8_21]) hs11_24 hs11_25
            (by rw [hs11_2]; exact hsp_al) (by rw [hs11_2]; exact hsp_lo) (by rw [hs11_2]; exact hsp_hi)
            hctr11 hdig11 hchains
            (fun i hi => by unfold RSN_HOOK; omega)
            (fun i hi => by
              rw [narr_htAuth_getElem p hl4 i hi]
              exact hinv11.1 (139 + htAuthBase l + i) (by unfold N_NARR; omega) (by unfold TOP_IDX; omega))
          dsimp only at hvt
          rw [hsumV] at hvt
          have hVtRun := SimRun.steps_then hst11 hvt
          have hm : htMerged l = true := by unfold htMerged; simp only [decide_eq_true_eq]; omega
          refine SimRun.of_eq' (i₂ := verTreeM l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (htHeight l)
              (htVf vHt) (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)) (htAuthOf p l) >>=
            fun top => verifyHtLoop p cin rem' (remPos / 2 ^ htHeight l)
              (mergedChildren (remPos % 2 ^ htHeight l / 2 ^ (htHeight l - 1)) top
                ((htAuthOf p l).getD (htHeight l - 1) 0)) (ds ++ [d])) ?_ ?_
          · rw [verTreeM_merged hl3]
            simp only [hm, ↓reduceIte, bind_assoc]
          obtain ⟨rem'', rfl⟩ : ∃ r, rem' = r + 1 := ⟨rem' - 1, by unfold D_LAYERS at hlrem; omega⟩
          refine (SimRun.bind hVtRun (m₂ := 4 + htLoopMaxSteps (rem'' + 1) (l + 1))
            (P₂ := fun _ _ _ t res c => c.steps ≤ 4 + htLoopMaxSteps (rem'' + 1) (l + 1) ∧
              c.cycles ≤ 4 + htLoopMaxCycles (rem'' + 1) (l + 1) ∧
              match res with
              | none => t.pc = AutoLayout.VR_PC_ver_fail
              | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) ∧ HoutAt t topRoot ∧
                  MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp)
            (fun s12 top _ ⟨_, ⟨hpc12, hH12, hCh12, hregs12, hmem12, _, _, _, _⟩, _, _⟩ _ => by
              have hpc12' : s12.pc = TP 325 := by rw [hpc12, hra11]; decide
              rw [hs11_2] at hmem12
              have hinv12 : HtInvFrom p (l + 1) s12 := hinv11.of_memEqOutside hmem12 (htSafe_vt hsp_lo)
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
              have hs12_2 : s12.getReg .x2 = sp := by rw [hregs12 .x2 (by decide), hs11_2]
              have hs13_3 : s13.getReg .x3 = BitVec.ofNat 64 (l + 1) := by
                simp only [hs13d, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, BinOp.eval, hs12_3]
                rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
              have hs13_4 : s13.getReg .x4 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
                simp only [hs13d, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, hs12_18]
              have hs13_2 : s13.getReg .x2 = sp := by rw [hregs13 .x2 (by decide), hs12_2]
              have hmem_s_s13 : MemEqOutside (verHtMem sp) s s13 := by
                have h12 : MemEqOutside (verHtMem sp) s11 s12 := MemEqOutside.mono hmem12 (cover_vt sp)
                intro a ha; rw [hmem13, h12 a ha, hmem_s_s11 a ha]
              have hC13 := ChildAt.of_memEq hmem13 (hCh12 hl3)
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
              have htree_lt : remPos / 2 ^ htHeight l < 2 ^ 37 := lt_of_le_of_lt (Nat.div_le_self _ _) hremPos
              have hcar13 : CarryAt cin (ds ++ [d]) s13 :=
                (hcar11.of_memEqOutside hmem12 (fun rng hr => by
                  simp only [htVerTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
                    simp only [List.length_append, List.length_singleton] <;> omega)
                  (by simp only [List.length_append, List.length_singleton]; omega)).of_memEq hmem13
                  (by simp only [List.length_append, List.length_singleton]; omega)
              have hrec := ih (l + 1) (remPos / 2 ^ htHeight l) _ (ds ++ [d]) s13 (by omega) (by omega)
                (by simp [hdsl]) (fun j hj => by
                  by_cases hjl : j < l
                  · have := hdsr j hjl
                    have hg : (ds ++ [d]).getD j 0 = ds.getD j 0 := by
                      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                        List.getElem?_append_left (show j < ds.length by omega)]
                    rw [hg]; exact this
                  · have hj' : j = l := by omega
                    subst hj'
                    have hg : (ds ++ [d]).getD j 0 = d := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
                        show j - ds.length = 0 by omega]; rfl
                    rw [hg]; exact hdT)
                htree_lt hpc13 hs13_2 hs13_3 hs13_4 hC13 (hinv12.of_memEq hmem13) hcar13
                (hVInv s s13 hV hmem_s_s13)
              refine (SimRun.steps_then hstPost hrec).conseq le_rfl ?_
              rintro t res c ⟨c', ⟨hst', hcy', hmatch⟩, _, rfl⟩ _
              refine ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, ?_⟩
              cases res with
              | none => exact hmatch
              | some topRoot =>
                obtain ⟨h1, h2, h3, h4⟩ := hmatch
                exact ⟨h1, h2, fun a ha => by rw [h3 a ha, hmem_s_s13 a ha], h4⟩)).conseq
            (by unfold htLayerMaxSteps; rw [if_neg hl3]; omega) ?_
          rintro t res c ⟨s12, nextRoot, cVt, cTail, ⟨cV, ⟨_, _, _, _, _, hstV, hcyV, _, _⟩, _, rfl⟩, _,
            ⟨hstT, hcyT, hmatch⟩, _, rfl⟩ _
          refine ⟨?_, ?_, hmatch⟩
          · simp only [ExecCost.add] at *; unfold htLayerMaxSteps; rw [if_neg hl3]; omega
          · simp only [ExecCost.add] at *; unfold htLayerMaxCycles; rw [if_neg hl3]; omega)).conseq (m₂ := htLoopMaxSteps (rem' + 1) l) (by
          simp only [htLoopMaxSteps]; unfold htLayerMaxSteps; omega) ?_
    rintro t res cost ⟨sR, resR, c1, c2, ⟨_, hst1, hcy1⟩, _, ⟨hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨?_, ?_, hmatch⟩
    · simp only [ExecCost.add, htLoopMaxSteps] at *; unfold htLayerMaxSteps at *; omega
    · simp only [ExecCost.add, htLoopMaxCycles] at *; unfold htLayerMaxCycles at *; omega

/-- The four layers' bounds (carry1): steps `20,591 + 20,591 + 16,885 + 16,856`, cycles `91,480 + 91,480 + 72,198 +
    72,052`. -/
theorem htLoopMax_four : htLoopMaxSteps 4 0 = 74923 ∧ htLoopMaxCycles 4 0 = 327210 := by decide

/-- **HT phase entry** (`_start` word `264` = `ver_ht_init`, `li gp, 0`, then `ver_ht_loop`): simulates
    `Scheme.verifyHtLoop p cin D_LAYERS pos cur []` (`cur` = the merged forest root's children at `CHILD`; no digit
    read yet). -/
theorem verHt_spec (p : ParsedSig) (cin : Carry1.TopCarry) (sp : Word)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (VInv : MachineState → Prop) (hvdec : VdecContract sp VInv)
    (hVInv : ∀ u v, VInv u → MemEqOutside (verHtMem sp) u v → VInv v)
    (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < htMaxCtr l.val)
    (hcg : cin.gate < 2 ^ 16) (hcr : cin.raw < 2 ^ 42) (hcs : cin.sq < 64)
    (pos : Nat) (cur : Node × Node) (s : MachineState) (hpos : pos < 2 ^ 37)
    (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 264))
    (hsp : s.getReg .x2 = sp) (hs4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hC : ChildAt s cur) (hinv : HtInv p s) (hcar : CarryAt cin [] s) (hV : VInv s) :
    SimRun verifyImage s (verifyHtLoop p cin D_LAYERS pos cur []) (1 + htLoopMaxSteps 4 0)
      (fun t res cost =>
        cost.steps ≤ 1 + htLoopMaxSteps 4 0 ∧ cost.cycles ≤ 1 + htLoopMaxCycles 4 0 ∧
        match res with
        | none => t.pc = AutoLayout.VR_PC_ver_fail
        | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) ∧ HoutAt t topRoot ∧
            MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp) := by
  have hsubInit : CodeAt verifyImage (TP 264) vrBlkHtInit :=
    CodeAt.sub codeAt_verifyTop 264 1 (by rw [verifyTopCode_len]; decide)
  have hst0 : Steps verifyImage s 1 1 _ := symRun_reloc vrSymHtInit vrIndepHtInit hsubInit s hpc trivial
  set s1 := vrSymHtInit.res.st.toState s (vrSymHtInit.res.pc.eval s + (TP 264 - 0x1000#64)) with hs1d
  have hpc1 : s1.pc = AutoLayout.VR_PC_ver_ht_loop := by
    simp only [hs1d, SymState.toState_pc, vrSymHtInit.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x3] s s1 := SymState.regsPreserved vrPresHtInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilHtInit s _
  have hs1_3 : s1.getReg .x3 = BitVec.ofNat 64 0 := by simp [hs1d, vrSymHtInit.res, RegFile.get, E.eval]
  have hloop := verHtLoop_spec p cin sp hsp_al hsp_lo hsp_hi VInv hvdec hVInv hctrs hcg hcr hcs 4 0 pos cur [] s1
    (by omega) (by decide) rfl (fun j hj => absurd hj (Nat.not_lt_zero j)) hpos hpc1
    (by rw [hregs1 .x2 (by decide), hsp]) hs1_3 (by rw [hregs1 .x4 (by decide), hs4])
    (ChildAt.of_memEq hmem1 hC) (hinv.from0.of_memEq hmem1) (hcar.of_memEq hmem1 (by simp))
    (hVInv s s1 hV (fun a _ => hmem1 a))
  refine (SimRun.steps_then hst0 hloop).conseq le_rfl ?_
  rintro t res c ⟨c', ⟨hst', hcy', hmatch⟩, _, rfl⟩ _
  refine ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, ?_⟩
  cases res with
  | none => exact hmatch
  | some topRoot =>
    obtain ⟨h1, h2, h3, h4⟩ := hmatch
    exact ⟨h1, h2, fun a ha => by rw [h3 a ha, hmem1], h4⟩

end ShrincsGolfCandidate.Bgs4.Machine.VerHtLoop
