import ShrincsGolfCandidate.Bgs4.Machine.BuildL3Cache
import ShrincsGolfCandidate.Tail7.Machine.Code

/-!
# Tail7 key generation K1: the cache-mode `ht_build_tree` layout and the glue's blocks (package M-keygen)

* `htBuildTreeLayout_keygen7`: the layout bundle `HtBuildTreeLayout keygenImage7 KG7_PC_ht_build_tree
  KG7_PC_run_chain KG7_PC_write_sig_node KG7_PC_hout_red 13` (model: the parent's `htBuildTreeLayout_sign`,
  `BuildTreeDefs.lean`). K1 holds the sign image's `run_chain` (47 words on the parent #403, its step-1 tail
  included), `hout_red`, `write_sig_node`, `ht_build_tree` with the 13-word cache hook and `hbt_pad_leaf`
  (`ht_build_tree` at `0x11a8`, image word `106`). The relinked words (`AutoLayout.KG7_CODE_ht_build_tree_eq`):
  the calls of `run_chain` at rel `75, 93, 97` are `0xdc1ff0ef`, `0xd79ff0ef`, `0xd69ff0ef`; of
  `write_sig_node` at rel `83, 158` `0xe99ff0ef`, `0xd6dff0ef`; of `hout_red` at rel `145, 241`
  `0xd65ff0ef`, `0xbe5ff0ef`; rel `15` (`bgeu s6, t0, hbt_pad_leaf`) is `0x3a5b7c63`, and pad word `40`
  (`j hbt_wl`) is `0xd29ff06f`.
* `codeAt_glue`: any slice of the 37-word glue (`keygenGlueCode`, `Tail7/Machine/Code.lean`) at its address.
* The glue's straight-line blocks, run symbolically at their own addresses (`symRun_sound`): the prelude
  (words `0..8`), the exit test (word `11`), the root frame (words `12..32`, stopping at the `ecall` of word
  `33`), the success tail (words `34, 35`) and the failure tail (word `35`), both stopping at the `ecall` of
  word `36`.
-/

namespace ShrincsGolfCandidate.Tail7.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BuildTree
open ShrincsGolfCandidate.Bgs4.Machine.AutoLayout

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. The leaf routines in K1 -/

set_option maxRecDepth 100000 in
theorem codeAt_runChain_keygen7 : CodeAt keygenImage7 KG7_PC_run_chain runChainCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 100000 in
theorem codeAt_houtRed_keygen7 : CodeAt keygenImage7 KG7_PC_hout_red houtRedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 100000 in
theorem codeAt_writeSigNode_keygen7 : CodeAt keygenImage7 KG7_PC_write_sig_node writeSigNodeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 100000 in
theorem codeAt_chainIdxBuild_keygen7 : CodeAt keygenImage7 0x12d8#64 chainIdxBuildCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-! ### 2. The layout bundle -/

set_option maxRecDepth 100000 in
theorem htBuildTreeLayout_keygen7 :
    HtBuildTreeLayout keygenImage7 KG7_PC_ht_build_tree KG7_PC_run_chain
      KG7_PC_write_sig_node KG7_PC_hout_red 13 where
  hBaseAl := by decide
  hSeg0a := CodeAt.of_take (by decide) (by decide) (by rw [List.length_take, hbtSeg0_len]; decide) rfl
  hSeg0b := CodeAt.of_take (by decide) (by decide) (by rw [List.length_drop, hbtSeg0_len]; decide) rfl
  hSeg1 := by
    rw [show KG7_PC_ht_build_tree + BitVec.ofNat 64 (4 * 76) = 0x12d8#64 by decide]
    exact codeAt_chainIdxBuild_keygen7
  hSeg2 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg2_len]; decide) rfl
  hSeg3 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg3_len]; decide) rfl
  hSeg4 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg4_len]; decide) rfl
  hSeg5 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg5_len]; decide) rfl
  hCache := Or.inr ⟨rfl, CodeAt.of_take (by decide) (by decide) (by rw [hbtCacheCode_len]; decide) rfl⟩
  hSeg6a := CodeAt.of_take (by decide) (by decide) (by rw [List.length_take, hbtSeg6_len]; decide) rfl
  hSeg6b := CodeAt.of_take (by decide) (by decide) (by rw [List.length_drop, hbtSeg6_len]; decide) rfl
  hSeg7_0 := CodeAt.of_take (by decide) (by decide) (by rw [List.length_take, hbtSeg7_len]; decide) rfl
  hJmpClimb2 := fun s hpc => by
    have hf : fetch keygenImage7 s = some (.base (.JAL .x0 0x1ffe94#21)) := by
      rw [fetch_at_word (idx := 349) rfl s (by simpa [KG7_PC_ht_build_tree] using hpc) (by decide)]; rfl
    have h := Steps.of_j0 hf
    rwa [hpc, show KG7_PC_ht_build_tree + BitVec.ofNat 64 (4 * (230 + 13)) + signExtend21 0x1ffe94#21 =
        KG7_PC_ht_build_tree + BitVec.ofNat 64 (4 * 152) by decide] at h
  hSeg7_2 := CodeAt.of_take (by decide) (by decide)
    (by rw [List.length_take, List.length_drop, hbtSeg7_len]; decide) rfl
  hBltLeaf := fun s hpc => by
    have hf : fetch keygenImage7 s = some (.base (.BLT .x22 .x23 0x1c54#13)) := by
      rw [fetch_at_word (idx := 351) rfl s (by simpa [KG7_PC_ht_build_tree] using hpc) (by decide)]; rfl
    have h := Steps.of_blt hf
    rwa [hpc, show KG7_PC_ht_build_tree + BitVec.ofNat 64 (4 * (232 + 13)) + signExtend13 0x1c54#13 =
        KG7_PC_ht_build_tree + BitVec.ofNat 64 (4 * 10) by decide,
      show KG7_PC_ht_build_tree + BitVec.ofNat 64 (4 * (232 + 13)) + 4#64 =
        KG7_PC_ht_build_tree + BitVec.ofNat 64 (4 * (233 + 13)) by decide] at h
  hSeg7_tail := CodeAt.of_take (by decide) (by decide) (by rw [List.length_drop, hbtSeg7_len]; decide) rfl
  hRunChain := codeAt_runChain_keygen7
  hWriteSig := codeAt_writeSigNode_keygen7
  hHoutRed := codeAt_houtRed_keygen7
  hCallRC1 := fun s hpc => jal_step_of_word (w := 0xdc1ff0ef#32) (off := 0x1ffdc0#21)
    (fetch_at_word (idx := 181) rfl s (by simpa [KG7_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallWSN1 := fun s hpc => jal_step_of_word (w := 0xe99ff0ef#32) (off := 0x1ffe98#21)
    (fetch_at_word (idx := 189) rfl s (by simpa [KG7_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallRC2 := fun s hpc => jal_step_of_word (w := 0xd79ff0ef#32) (off := 0x1ffd78#21)
    (fetch_at_word (idx := 199) rfl s (by simpa [KG7_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallRC3 := fun s hpc => jal_step_of_word (w := 0xd69ff0ef#32) (off := 0x1ffd68#21)
    (fetch_at_word (idx := 203) rfl s (by simpa [KG7_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallHR1 := fun s hpc => jal_step_of_word (w := 0xd65ff0ef#32) (off := 0x1ffd64#21)
    (fetch_at_word (idx := 251) rfl s (by simpa [KG7_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallWSN2 := fun s hpc => jal_step_of_word (w := 0xd6dff0ef#32) (off := 0x1ffd6c#21)
    (fetch_at_word (idx := 264) rfl s (by simpa [KG7_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallHR2 := fun s hpc => jal_step_of_word (w := 0xbe5ff0ef#32) (off := 0x1ffbe4#21)
    (fetch_at_word (idx := 347) rfl s (by simpa [KG7_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hPad := ⟨KG7_PC_hbt_pad_leaf,
    CodeAt.of_take (by decide) (by decide) (by rw [hbtPadCode_len]; decide) rfl,
    fun s hpc => by
      have hf : fetch keygenImage7 s = some (.base (.BGEU .x22 .x5 0x3b8#13)) := by
        rw [fetch_at_word (idx := 121) rfl s (by simpa [KG7_PC_ht_build_tree] using hpc) (by decide)]; rfl
      have h := Steps.of_bgeu hf
      rwa [hpc, show KG7_PC_ht_build_tree + BitVec.ofNat 64 (4 * 15) + 4#64 =
          KG7_PC_ht_build_tree + BitVec.ofNat 64 (4 * 16) by decide,
        show KG7_PC_ht_build_tree + BitVec.ofNat 64 (4 * 15) + signExtend13 0x3b8#13 =
          KG7_PC_hbt_pad_leaf by decide] at h,
    fun s hpc => by
      have hf : fetch keygenImage7 s = some (.base (.JAL .x0 0x1ffd28#21)) := by
        rw [fetch_at_word (idx := 399) rfl s (by simpa [KG7_PC_hbt_pad_leaf] using hpc) (by decide)]; rfl
      have h := Steps.of_j0 hf
      rwa [hpc, show KG7_PC_hbt_pad_leaf + BitVec.ofNat 64 (4 * 40) + signExtend21 0x1ffd28#21 =
          KG7_PC_ht_build_tree + BitVec.ofNat 64 (4 * 111) by decide] at h⟩

/-- `match_search` in K1 (the frozen words of `Code.lean`). -/
theorem codeAt_matchSearch_keygen7 : CodeAt keygenImage7 KG7_PC_match_search matchSearchCode := by
  have h := codeAt_KG7_match_search
  rw [KG7_CODE_match_search_eq] at h
  exact h

/-! ### 3. The glue -/

theorem codeAt_glue_full : CodeAt keygenImage7 0x1000#64 keygenGlueCode := by
  have h := codeAt_KG7_keygen_glue
  rw [KG7_CODE_keygen_glue_eq] at h
  exact h

theorem codeAt_glue (i n : Nat) (h : i + n ≤ 37) :
    CodeAt keygenImage7 (BitVec.ofNat 64 (0x1000 + 4 * i)) ((keygenGlueCode.drop i).take n) := by
  have h1 := CodeAt.sub codeAt_glue_full i n (by rw [keygenGlueCode_length]; exact h)
  rwa [show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add] at h1

/-- One glue word, fetched and decoded. -/
theorem fetch_glue (idx : Nat) (w : BitVec 32) (hw : keygenGlueCode[idx]? = some w) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx)) :
    fetch keygenImage7 s = decodeInstruction w := by
  have hpc' : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * idx) := by
    rw [hpc, show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add]
  exact CodeAt.fetch_at codeAt_glue_full idx w hw s hpc'

/-- Words `0..8`: `s1 = 3`, `s3 = 9`, `s4 = -1`, `s10 = 22`, `s11 = 42`, `HT_PARAMS[3].N = 416`. -/
def kg7BlkPre : List (BitVec 32) := (keygenGlueCode.drop 0).take 9
/-- Word `11`: `bne a0, zero, kg_halt`. -/
def kg7BlkBr : List (BitVec 32) := (keygenGlueCode.drop 11).take 1
/-- Words `12..32` and the `ecall` of word `33`: the root frame in HBUF and the HASH arguments. -/
def kg7BlkRoot : List (BitVec 32) := (keygenGlueCode.drop 12).take 22
/-- Words `34, 35` and the `ecall` of word `36`: `a0 = 0`, `t0 = 1`. -/
def kg7BlkFin : List (BitVec 32) := (keygenGlueCode.drop 34).take 3
/-- Word `35` and the `ecall` of word `36` (entered from the exit test with `a0 = 1`): `t0 = 1`. -/
def kg7BlkFail : List (BitVec 32) := (keygenGlueCode.drop 35).take 2

shrincs_block kg7SymPre := symRun {} kg7BlkPre 0x1000#64 16
shrincs_block kg7SymBr := symRun {} kg7BlkBr 0x102c#64 4
shrincs_block kg7SymRoot := symRun {} kg7BlkRoot 0x1030#64 32
shrincs_block kg7SymFin := symRun {} kg7BlkFin 0x1088#64 8
shrincs_block kg7SymFail := symRun {} kg7BlkFail 0x108c#64 8

theorem codeAt_kg7BlkPre : CodeAt keygenImage7 0x1000#64 kg7BlkPre := codeAt_glue 0 9 (by decide)
theorem codeAt_kg7BlkBr : CodeAt keygenImage7 0x102c#64 kg7BlkBr := codeAt_glue 11 1 (by decide)
theorem codeAt_kg7BlkRoot : CodeAt keygenImage7 0x1030#64 kg7BlkRoot := codeAt_glue 12 22 (by decide)
theorem codeAt_kg7BlkFin : CodeAt keygenImage7 0x1088#64 kg7BlkFin := codeAt_glue 34 3 (by decide)
theorem codeAt_kg7BlkFail : CodeAt keygenImage7 0x108c#64 kg7BlkFail := codeAt_glue 35 2 (by decide)

theorem kg7PresPre : regFilePreserved [.x5, .x6, .x9, .x19, .x20, .x26, .x27] kg7SymPre.res.st.regs = true := by
  decide
theorem kg7PresBr : regFilePreserved [] kg7SymBr.res.st.regs = true := by decide
theorem kg7PresRoot : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12] kg7SymRoot.res.st.regs = true := by
  decide
theorem kg7PresFin : regFilePreserved [.x5, .x10] kg7SymFin.res.st.regs = true := by decide
theorem kg7PresFail : regFilePreserved [.x5] kg7SymFail.res.st.regs = true := by decide

theorem kg7MemNilBr : kg7SymBr.res.st.mem = [] := rfl
theorem kg7MemNilFin : kg7SymFin.res.st.mem = [] := rfl
theorem kg7MemNilFail : kg7SymFail.res.st.mem = [] := rfl

theorem kg7StopRoot : kg7SymRoot.res.stop = .ecall := rfl
theorem kg7StopFin : kg7SymFin.res.stop = .ecall := rfl
theorem kg7StopFail : kg7SymFail.res.stop = .ecall := rfl

theorem kg7ObligPre : kg7SymPre.res.st.obl = [] := rfl
theorem kg7ObligBr : kg7SymBr.res.st.obl = [] := rfl
theorem kg7ObligRoot : kg7SymRoot.res.st.obl = [] := rfl
theorem kg7ObligFin : kg7SymFin.res.st.obl = [] := rfl
theorem kg7ObligFail : kg7SymFail.res.st.obl = [] := rfl

end ShrincsGolfCandidate.Tail7.Machine
