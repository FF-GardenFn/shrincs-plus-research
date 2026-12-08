import ShrincsGolfCandidate.Bgs4.Machine.SignHMsg
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase
import ShrincsGolfCandidate.Bgs4.Machine.BuildL3Cache
import ShrincsGolfCandidate.Bgs4.Machine.UnrankWots
-- Tail7: the search's statement (`MatchSearchSpec`), `matchSearch` and the trampoline's words.
import ShrincsGolfCandidate.Tail7.Machine.SearchStmt

/-!
# Wave 9B (`S = 2,888 B`) signer: entry prefix and accept path of `_start` (`SignStart.lean`)

Tail7 (package M-sign): word `44` is `jal ra, sign_tramp`; `sign_tramp` calls `ht_build_tree`, then `match_search`,
and continues at `0x10b4` on a match or jumps to `sign_fail` at the cap. `signStartIdeal` is
`wirePrfMsg >>= buildL3CacheM >>= matchSearch`, `none` at the cap, and `start_spec` (under `MatchSearchSpec`) has
two exits (`StartPost`): `sign_fail`, or `sign_hmsg_loop` with the searched cache.

- `SignStatic`: what every phase of the signer keeps intact (`sp = SEL_BASE`, the D180 `blk=32` select table,
  the secret seed and message inputs, `CCAP` / `HT_PARAMS` / BGS-DP / MitM WOTS-DP 0 & 1 / upfront `32 KiB`
  `L3_CACHE` / `ADDR_TC0` & `ADDR_TC1`), with a `StaticFree` frame lemma.
- `start_spec`: `_start` words `0..77` (`init_tables`, `bgs_build_dp`, `wots_build_dp 0/1`, `PRF_msg`,
  `ht_build_tree` L3 cache, `ADDR_TC0/1`, first `sign_hmsg_setup`) against `wirePrfMsg >>= buildL3CacheM`,
  ending at `sign_hmsg_loop` with trial `0`, `R_0 = rOfAns ans`, an empty memo, and `REJ_CNT = 0`.
- `hmsgOk_spec`: `_start` words `107..129` (`bgs_extract_ranks` via `GammaSelect`, save `RSTATE`,
  `NARR[12] ← R`, load `tp = ADDR_POS`, `s11 = DIG[1]`, BGS loop init) → `sign_bgs_layer`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignStart

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.UnrankWots
open ShrincsGolfCandidate.Bgs4.Machine.BuildTree
open ShrincsGolfCandidate.Bgs4.Machine.BuildL3Cache
open ShrincsGolfCandidate.Bgs4.Machine.SignMemo
open ShrincsGolfCandidate.Bgs4.Machine.SignHMsg
open ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase (SkSeedAt)
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree (Steps.of_jal_ra_code)
-- Tail7: the search and the trampoline.
open ShrincsGolfCandidate.Tail7 (matchSearch)
open ShrincsGolfCandidate.Tail7.Machine (MatchSearchSpec MS_MAX_STEPS MS_MAX_CYCLES matchSearchMem
  matchSearchCode signTrampCode signWord44 signWord44_decode)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. The static invariant -/

/-- What every phase of the signer keeps intact after startup. -/
structure SignStatic (sk : SecretKey) (msg : Message) (l3Cache : MerkleTree) (s : MachineState) : Prop where
  sp : s.getReg .x2 = SEL_BASE
  sel : SelTableAt s
  seed : SkSeedAt s (skSeedOf sk)
  msg : MsgAt s msg
  ccap : CCapTableAt s
  ht : HtParamsTableAt s
  dp : BgsDpTableAt s
  wdp0 : WotsDpTableAt 0 s
  wdp1 : WotsDpTableAt 1 s
  l3 : L3CacheAt s l3Cache
  tc : TargetCarryAt s l3Cache

/-- A written range that avoids the inputs `[0, 80)`, the tables, WOTS DP, `L3_CACHE`, `ADDR_TC0/1`, and select table. -/
def StaticFree (r : Nat × Nat) : Prop :=
  80 ≤ r.1 ∧
  (r.2 ≤ 0x1320 ∨ 0x1328 ≤ r.1) ∧
  (r.2 ≤ 0x1390 ∨ 0x13a0 ≤ r.1) ∧
  (r.2 ≤ 0x1400 ∨ 0x1600 ≤ r.1) ∧
  (r.2 ≤ 0x2c00 ∨ 0x2e00 ≤ r.1) ∧
  (r.2 ≤ 0x40000 ∨ 0x5d000 ≤ r.1) ∧
  (r.2 ≤ 0x80000 ∨ 0x88000 ≤ r.1) ∧
  r.2 ≤ SEL_LO

theorem getByte_of_getMem {s t : MachineState} {a : Word}
    (h : t.getMem (alignToDword a) = s.getMem (alignToDword a)) : t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

theorem getHalfword_of_getMem {s t : MachineState} {a : Word}
    (h : t.getMem (alignToDword a) = s.getMem (alignToDword a)) : t.getHalfword a = s.getHalfword a := by
  unfold MachineState.getHalfword; rw [h]

theorem SignStatic.of_memEqOutside {sk : SecretKey} {msg : Message} {l3Cache : MerkleTree} {s t : MachineState}
    {ranges : List (Nat × Nat)} (h : SignStatic sk msg l3Cache s) (hsp : t.getReg .x2 = s.getReg .x2)
    (hm : MemEqOutside ranges s t) (hr : ∀ r ∈ ranges, StaticFree r) :
    SignStatic sk msg l3Cache t := by
  have low : ∀ a : Word, a.toNat < 80 → t.getMem a = s.getMem a := fun a ha =>
    hm a fun r hrr => Or.inl (by have := (hr r hrr).1; omega)
  refine ⟨hsp.trans h.sp, h.sel.of_memEqOutside hm (fun r hrr => (hr r hrr).2.2.2.2.2.2.2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(low 16#64 (by decide)).trans h.seed.1, (low 24#64 (by decide)).trans h.seed.2⟩
  · exact ⟨(low 48#64 (by decide)).trans h.msg.1, (low 56#64 (by decide)).trans h.msg.2.1,
      (low 64#64 (by decide)).trans h.msg.2.2.1, (low 72#64 (by decide)).trans h.msg.2.2.2⟩
  · intro j hj
    rw [← h.ccap j hj]
    apply getByte_of_getMem; apply hm; intro r hrr
    have hf := hr r hrr
    have ha : (alignToDword (ADDR_CCAP + BitVec.ofNat 64 j)).toNat = 0x1320 := by
      rw [alignToDword_toNat]
      have : (ADDR_CCAP + BitVec.ofNat 64 j).toNat = 0x1320 + j := by
        simp only [ADDR_CCAP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [this]; omega
    rw [ha]; unfold StaticFree at hf; omega
  · intro l hl
    have hb := h.ht l hl
    simp only at hb ⊢
    have key : ∀ c : Word, c.toNat ≤ 120 →
        t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c) =
          s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c) := by
      intro c hc; apply hm; intro r hrr
      have hf := hr r hrr
      have htn : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c).toNat = 0x2c00 + 128 * l + c.toNat := by
        simp only [ADDR_HT_PARAMS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [htn]; unfold StaticFree at hf; omega
    have key0 := key 0#64 (by decide)
    rw [BitVec.add_zero] at key0
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hb
    exact ⟨key0.trans h1, (key _ (by decide)).trans h2, (key _ (by decide)).trans h3,
      (key _ (by decide)).trans h4, (key _ (by decide)).trans h5, (key _ (by decide)).trans h6,
      (key _ (by decide)).trans h7, (key _ (by decide)).trans h8, (key _ (by decide)).trans h9,
      (key _ (by decide)).trans h10, (key _ (by decide)).trans h11, (key _ (by decide)).trans h12,
      (key _ (by decide)).trans h13, (key _ (by decide)).trans h14, (key _ (by decide)).trans h15,
      (key _ (by decide)).trans h16⟩
  · intro m hm7 rem hrem
    rw [← h.dp m hm7 rem hrem]
    congr 1
    apply getHalfword_of_getMem; apply hm; intro r hrr
    have hf := hr r hrr
    have hE : BGS_E = 16 := rfl
    have ha : (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)).toNat = 0x1400 + (64 * m + 2 * rem) := by
      simp only [ADDR_DP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [alignToDword_toNat, ha]; unfold StaticFree at hf; omega
  · exact h.wdp0.of_memEqOutside hm (fun r hrr => by
      have hf := (hr r hrr).2.2.2.2.2.1; unfold wotsGrpDpBase wotsGrpEnd; simp; omega)
  · exact h.wdp1.of_memEqOutside hm (fun r hrr => by
      have hf := (hr r hrr).2.2.2.2.2.1; unfold wotsGrpDpBase wotsGrpEnd; simp; omega)
  · exact h.l3.of_memEqOutside hm (fun r hrr => (hr r hrr).2.2.2.2.2.2.1)
  · exact h.tc.of_memEqOutside hm (fun r hrr => (hr r hrr).2.2.1)

/-- Frame lemma for `HighMemEqOutside` (which may also modify `NARR = [0x3000, 0x46c0)`). -/
theorem SignStatic.of_highMemEqOutside {sk : SecretKey} {msg : Message} {l3Cache : MerkleTree} {s t : MachineState}
    {ranges : List (Nat × Nat)} (h : SignStatic sk msg l3Cache s) (hsp : t.getReg .x2 = s.getReg .x2)
    (hm : HighMemEqOutside ranges s t) (hr : ∀ r ∈ ranges, StaticFree r) :
    SignStatic sk msg l3Cache t := by
  apply h.of_memEqOutside (ranges := (0x3000, 0x46c0) :: ranges) hsp
  · intro a ha
    have hlo : a.toNat < 0x3000 ∨ 0x46c0 ≤ a.toNat := ha (0x3000, 0x46c0) (by simp)
    exact hm a hlo (fun r hrr => ha r (List.mem_cons_of_mem _ hrr))
  · intro r hrr
    rcases List.mem_cons.mp hrr with rfl | hrr'
    · simp [StaticFree, SEL_LO]
    · exact hr r hrr'

/-! ### 2. `initialState` of `sign` -/

theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      exact (ih _ (show ((b :: bs').drop 8).length < (b :: bs').length by simp) _ _).trans rfl

theorem initialState_sign_eq (sk : SecretKey) (msg : Message) :
    initialState submission .sign (sk, msg) =
      (((Riscv.initialMachine.writeBytesAsWords SEL_BASE d180GammaData).writeBytesAsWords 0#64 (bytes sk)).writeBytesAsWords
        48#64 (bytes msg)).setReg .x2 SEL_BASE := by
  unfold initialState inputBuffers
  simp only [submission, bgs4Layout, LAYOUT_SK, LAYOUT_MSG, List.foldl_cons, List.foldl_nil, signImage_data,
    dataBase_sign]
  rfl

private theorem bytes_len {n : Nat} (v : Bytes n) : (bytes v).length = n := by simp [bytes]

/-- What `initialState` provides before startup routines run. -/
structure SignInit (sk : SecretKey) (msg : Message) (s : MachineState) : Prop where
  sp : s.getReg .x2 = SEL_BASE
  sel : SelTableAt s
  seed : SkSeedAt s (skSeedOf sk)
  prf : s.getMem 0#64 = (skPrfOf sk).extractLsb' 0 64 ∧ s.getMem 8#64 = (skPrfOf sk).extractLsb' 64 64
  msg : MsgAt s msg
  zero : ∀ a : Word, 80 ≤ a.toNat → a.toNat < SEL_LO → s.getMem a = 0#64

private theorem toNat_add_small (b k : Nat) (hb : b + k < 2 ^ 64) :
    (BitVec.ofNat 64 b + BitVec.ofNat 64 k).toNat = b + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem initialState_sign_props (sk : SecretKey) (msg : Message) :
    (initialState submission .sign (sk, msg)).pc = 0x1000#64 ∧
      SignInit sk msg (initialState submission .sign (sk, msg)) := by
  rw [initialState_sign_eq]
  have hsk_len := bytes_len sk
  have hmsg_len := bytes_len msg
  have hsel_len := d180GammaData_length
  set s1 := Riscv.initialMachine.writeBytesAsWords SEL_BASE d180GammaData
  set s2 := s1.writeBytesAsWords 0#64 (bytes sk)
  set s3 := s2.writeBytesAsWords 48#64 (bytes msg)
  have hskw : ∀ k, k < 4 → s3.getMem (BitVec.ofNat 64 (8 * k)) = sk.extractLsb' (64 * k) 64 := by
    intro k hk
    rw [getMem_writeBytesAsWords_ne s2 48#64 (bytes msg) _ (by
      intro j hj heq; rw [hmsg_len] at hj
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, show (48#64 : Word) = BitVec.ofNat 64 48 from rfl,
        toNat_add_small 48 (8 * j) (by omega)] at this
      omega)]
    have h := getMem_of_getByte s2 0#64 sk (by decide) (by decide)
      (fun i hi => getByte_writeBytesAsWords_bytes s1 0#64 sk (by decide) (by decide) i hi) k (by omega)
    rwa [show (0#64 : Word) + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (8 * k) by
      rw [BitVec.zero_add]] at h
  have hmw : ∀ k, k < 4 → s3.getMem (48#64 + BitVec.ofNat 64 (8 * k)) = msg.extractLsb' (64 * k) 64 := by
    intro k hk
    exact getMem_of_getByte s3 48#64 msg (by decide) (by decide)
      (fun i hi => getByte_writeBytesAsWords_bytes s2 48#64 msg (by decide) (by decide) i hi) k (by omega)
  refine ⟨?_, ⟨MachineState.getReg_setReg_eq (by decide), ?_, ?_, ?_, ?_, ?_⟩⟩
  · change s3.pc = _
    rw [pc_writeBytesAsWords, pc_writeBytesAsWords, pc_writeBytesAsWords]; rfl
  · refine SelTableAt.setReg ?_ _ _
    refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by rw [hmsg_len]; decide)
    refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by rw [hsk_len]; decide)
    exact SelTableAt.of_writeBytesAsWords _
  · constructor
    · rw [MachineState.getMem_setReg]
      have h := hskw 2 (by decide); rw [show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl] at h; rw [h]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skSeedOf, hi, show i < 128 by omega]
    · rw [MachineState.getMem_setReg]
      have h := hskw 3 (by decide); rw [show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl] at h; rw [h]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [skSeedOf, hi, show 64 + i < 128 by omega, show 128 + (64 + i) = 192 + i by omega]
  · constructor
    · rw [MachineState.getMem_setReg]
      have h := hskw 0 (by decide); rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl] at h; rw [h]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skPrfOf, hi, show i < 128 by omega]
    · rw [MachineState.getMem_setReg]
      have h := hskw 1 (by decide); rw [show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at h; rw [h]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skPrfOf, hi, show 64 + i < 128 by omega]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [MachineState.getMem_setReg]
    · have h := hmw 0 (by decide); rwa [show (48#64 : Word) + BitVec.ofNat 64 (8 * 0) = 48#64 from rfl] at h
    · have h := hmw 1 (by decide); rwa [show (48#64 : Word) + BitVec.ofNat 64 (8 * 1) = 56#64 from rfl] at h
    · have h := hmw 2 (by decide); rwa [show (48#64 : Word) + BitVec.ofNat 64 (8 * 2) = 64#64 from rfl] at h
    · have h := hmw 3 (by decide); rwa [show (48#64 : Word) + BitVec.ofNat 64 (8 * 3) = 72#64 from rfl] at h
  · intro a ha1 ha2
    rw [MachineState.getMem_setReg]
    rw [getMem_writeBytesAsWords_ne s2 48#64 (bytes msg) a (by
      intro j hj heq; rw [hmsg_len] at hj
      rw [heq, show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, toNat_add_small 48 (8 * j) (by omega)] at ha1
      omega)]
    rw [getMem_writeBytesAsWords_ne s1 0#64 (bytes sk) a (by
      intro j hj heq; rw [hsk_len] at hj
      rw [heq, show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, toNat_add_small 0 (8 * j) (by omega)] at ha1
      omega)]
    rw [getMem_writeBytesAsWords_ne _ SEL_BASE d180GammaData a (by
      intro j hj heq; rw [hsel_len] at hj
      rw [heq, show SEL_BASE = BitVec.ofNat 64 0xfff760 from rfl, toNat_add_small 0xfff760 (8 * j) (by omega)] at ha2
      unfold SEL_LO at ha2; omega)]
    rfl

/-! ### 3. Entry prefix: `init_tables`, `bgs_build_dp`, `wots_build_dp 0/1`, `PRF_msg`, `L3_CACHE`, `ADDR_TC0/1`, `sign_hmsg_setup` -/

shrincs_block sSymLi0    := symRun {} (sb 2 1)  0x1000#64 4
shrincs_block sSymLi1    := symRun {} (sb 4 1)  0x1000#64 4
shrincs_block sSymPrf    := symRun {} (sb 6 21) 0x1000#64 30
shrincs_block sSymSaveL3 := symRun {} (sb 28 16) 0x1000#64 24
shrincs_block sSymPostL3 := symRun {} (sb 45 20) 0x1000#64 28

theorem sIndepLi0    : allPcIndep (sb 2 1)   = true := rfl
theorem sIndepLi1    : allPcIndep (sb 4 1)   = true := rfl
theorem sIndepPrf    : allPcIndep (sb 6 21)  = true := rfl
theorem sIndepSaveL3 : allPcIndep (sb 28 16) = true := rfl
theorem sIndepPostL3 : allPcIndep (sb 45 20) = true := rfl

theorem sPresLi0    : regFilePreserved [.x10] sSymLi0.res.st.regs = true := rfl
theorem sPresLi1    : regFilePreserved [.x10] sSymLi1.res.st.regs = true := rfl
theorem sPresPrf    : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] sSymPrf.res.st.regs = true := rfl
theorem sPresSaveL3 : regFilePreserved [.x6, .x8, .x9, .x18, .x19, .x20, .x26, .x27] sSymSaveL3.res.st.regs = true := rfl
theorem sPresPostL3 : regFilePreserved [.x5, .x6, .x7, .x8, .x9, .x19, .x21, .x28] sSymPostL3.res.st.regs = true := rfl

theorem sMemNilLi0 : sSymLi0.res.st.mem = [] := rfl
theorem sMemNilLi1 : sSymLi1.res.st.mem = [] := rfl

theorem codeAt_c0     : CodeAt signImage 0x1000#64 (sb 0 1)   := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_c1     : CodeAt signImage 0x1004#64 (sb 1 1)   := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_li0    : CodeAt signImage 0x1008#64 (sb 2 1)   := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_c3     : CodeAt signImage 0x100c#64 (sb 3 1)   := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_li1    : CodeAt signImage 0x1010#64 (sb 4 1)   := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_c5     : CodeAt signImage 0x1014#64 (sb 5 1)   := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_prf    : CodeAt signImage 0x1018#64 (sb 6 21)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_e27    : CodeAt signImage 0x106c#64 (sb 27 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_saveL3 : CodeAt signImage 0x1070#64 (sb 28 16) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_c44    : CodeAt signImage 0x10b0#64 (sb 44 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_postL3 : CodeAt signImage 0x10b4#64 (sb 45 20) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

-- Tail7: the appended `sign_tramp` and `match_search`, and the steps of the trampoline's branch and jumps.
theorem codeAt_tramp : CodeAt signImage AutoLayout.SG_PC_sign_tramp signTrampCode := by
  rw [← AutoLayout.SG_CODE_sign_tramp_eq]; exact AutoLayout.codeAt_SG_sign_tramp

theorem codeAt_matchSearch : CodeAt signImage AutoLayout.SG_PC_match_search matchSearchCode := by
  rw [← AutoLayout.SG_CODE_match_search_eq]; exact AutoLayout.codeAt_SG_match_search

/-- Tail7: one step of `bne a, b, off`. -/
theorem steps_bne {image : Image} {s : MachineState} {a b : Reg} {off : BitVec 13}
    (hf : fetch image s = some (.base (.BNE a b off))) :
    Steps image s 1 1 (s.setPC (if s.getReg a = s.getReg b then s.pc + 4#64 else s.pc + signExtend13 off)) := by
  have hs : ordinaryStep s (.base (.BNE a b off)) =
      some (s.setPC (if s.getReg a = s.getReg b then s.pc + 4#64 else s.pc + signExtend13 off)) := by
    by_cases hu : s.getReg a = s.getReg b <;>
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hu]
  exact Steps.step hf hs (Steps.refl _)

theorem bv_ofNat_toNat_self (x : Word) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.isLt)

theorem rAt_zero (r0 : RVal) : rAt r0 0 = r0 := by simp [rAt]

theorem merkleNode_toNat_lt128 (tr : MerkleTree) :
    tr.leftChild.toNat < 2 ^ 128 ∧ tr.rightChild.toNat < 2 ^ 128 := by
  have hm : ∀ a : BitVec 256, (merkleNodeOf a).toNat < 2 ^ 128 := fun a => by
    rw [merkleNodeOf_def, BitVec.toNat_ofNat]
    have h1 := (a.extractLsb' 0 120).isLt
    have h2 : (a.extractLsb' 128 64).toNat % 132 < 132 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  cases tr with
  | leaf _ => simp [MerkleTree.leftChild, MerkleTree.rightChild]
  | node _ l r => exact ⟨hm l.root, hm r.root⟩

private theorem htParams_of_getMem {s t : MachineState} (h : HtParamsTableAt s)
    (heq : ∀ a : Word, 0x2c00 ≤ a.toNat → a.toNat < 0x2e00 → t.getMem a = s.getMem a) :
    HtParamsTableAt t := by
  intro l hl
  have hl' := h l hl
  have hb : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)).toNat = 0x2c00 + 128 * l := by
    simp only [ADDR_HT_PARAMS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha : ∀ off : Nat, off < 128 →
      (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 off).toNat = 0x2c00 + 128 * l + off := fun off hoff => by
    rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat]; omega
  simp only at hl' ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq _ (by omega) (by omega)]; exact hl'.1
  · rw [heq _ (by rw [ha 8 (by decide)]; omega) (by rw [ha 8 (by decide)]; omega)]; exact hl'.2.1
  · rw [heq _ (by rw [ha 16 (by decide)]; omega) (by rw [ha 16 (by decide)]; omega)]; exact hl'.2.2.1
  · rw [heq _ (by rw [ha 24 (by decide)]; omega) (by rw [ha 24 (by decide)]; omega)]; exact hl'.2.2.2.1
  · rw [heq _ (by rw [ha 32 (by decide)]; omega) (by rw [ha 32 (by decide)]; omega)]; exact hl'.2.2.2.2.1
  · rw [heq _ (by rw [ha 40 (by decide)]; omega) (by rw [ha 40 (by decide)]; omega)]; exact hl'.2.2.2.2.2.1
  · rw [heq _ (by rw [ha 48 (by decide)]; omega) (by rw [ha 48 (by decide)]; omega)]; exact hl'.2.2.2.2.2.2.1
  · rw [heq _ (by rw [ha 56 (by decide)]; omega) (by rw [ha 56 (by decide)]; omega)]; exact hl'.2.2.2.2.2.2.2.1
  · rw [heq _ (by rw [ha 64 (by decide)]; omega) (by rw [ha 64 (by decide)]; omega)]; exact hl'.2.2.2.2.2.2.2.2.1
  · rw [heq _ (by rw [ha 72 (by decide)]; omega) (by rw [ha 72 (by decide)]; omega)]; exact hl'.2.2.2.2.2.2.2.2.2.1
  · rw [heq _ (by rw [ha 80 (by decide)]; omega) (by rw [ha 80 (by decide)]; omega)]; exact hl'.2.2.2.2.2.2.2.2.2.2.1
  · rw [heq _ (by rw [ha 88 (by decide)]; omega) (by rw [ha 88 (by decide)]; omega)]; exact hl'.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [heq _ (by rw [ha 96 (by decide)]; omega) (by rw [ha 96 (by decide)]; omega)]; exact hl'.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [heq _ (by rw [ha 104 (by decide)]; omega) (by rw [ha 104 (by decide)]; omega)]; exact hl'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [heq _ (by rw [ha 112 (by decide)]; omega) (by rw [ha 112 (by decide)]; omega)]; exact hl'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [heq _ (by rw [ha 120 (by decide)]; omega) (by rw [ha 120 (by decide)]; omega)]; exact hl'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem auth38Carry_of_nodeLo1 {nd : Node} (hlt : nd.toNat < 2 ^ 128) :
    rv64_remu (nodeLo1 nd >>> (32 : Nat)) (107400#64 : Word) = BitVec.ofNat 64 (auth38Carry nd) := by
  have hrem : rv64_remu (nodeLo1 nd >>> (32 : Nat)) 107400#64 = (nodeLo1 nd >>> (32 : Nat)) % 107400#64 := by
    unfold rv64_remu; simp
  rw [hrem]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (107400#64 : Word).toNat = HMSG_CARRY_T from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (auth38Carry_lt nd) (by decide))]
  have hlo1 : (nodeLo1 nd).toNat = nd.toNat / 2 ^ 64 := by
    unfold nodeLo1
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  rw [hlo1, Nat.div_div_eq_div_mul]
  unfold auth38Carry HMSG_CARRY_RAW_BITS
  rfl

/-- Startup steps/cycles before `sign_hmsg_loop` (includes `wots_build_dp 0/1`, `wirePrfMsg`, `buildL3CacheM`). -/
def START_PRE_STEPS : Nat :=
  1 + 173 + 1 + 15429 + 1 + 1 + wotsBuildDpMaxSteps 0 + 1 + 1 + wotsBuildDpMaxSteps 1 + 21 + 1
def START_PRE_CYCLES : Nat :=
  1 + 173 + 1 + 15429 + 1 + 1 + wotsBuildDpMaxCycles 0 + 1 + 1 + wotsBuildDpMaxCycles 1 + 21 +
    ORACLE_QUERY_RISCV_CYCLES
-- Tail7: `[44]` and `sign_tramp`'s first call (`1 + 1`), its second call (`1`), `match_search`, then the branch and
-- the jump (`2`) before the parent's `[45..76]` (`20 + 12`).
def START_STEPS : Nat :=
  START_PRE_STEPS + 16 + 1 + 1 + htBuildTreeMaxSteps 9 + 1 + MS_MAX_STEPS + 2 + 20 + 12
def START_CYCLES : Nat :=
  START_PRE_CYCLES + 16 + 1 + 1 + htBuildTreeMaxCycles 9 + 1 + MS_MAX_CYCLES + 2 + 26 + 12

-- Tail7: `matchSearch` after the cache build, `none` at the cap.
/-- Ideal startup oracle computation: `PRF_msg` FIRST, then `buildL3CacheM`, then `matchSearch`; the randomizer
    and the searched cache, or `none` when the search reaches its cap. -/
def signStartIdeal (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option (RVal × MerkleTree)) := do
  let ans ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  let t0 ← buildL3CacheM (skSeedOf sk)
  let found ← matchSearch t0
  pure (found.map fun l3Cache => (rOfAns ans, l3Cache))

-- Tail7: the two exits of the entry prefix.
/-- The state after the entry prefix: at the search's cap the machine is at `sign_fail`; otherwise it is the
    parent's state at `sign_hmsg_loop` (trial `0`, `R_0`, empty memo, `REJ_CNT = 0`) with the searched cache. -/
def StartPost (sk : SecretKey) (msg : Message) (t : MachineState) : Option (RVal × MerkleTree) → Prop
  | none => t.pc = AutoLayout.SG_PC_sign_fail
  | some (r0, l3Cache) =>
      t.pc = AutoLayout.SG_PC_sign_hmsg_loop ∧ SignStatic sk msg l3Cache t ∧ MemoAt t MemoPR.empty ∧
        t.getMem REJ_CNT = 0#64 ∧ RRegs t (rAt r0 0) ∧ t.getReg .x19 = BitVec.ofNat 64 0 ∧
        t.getReg .x18 = 0x1000#64 ∧ t.getReg .x20 = BitVec.ofNat 64 M_FTS ∧ t.getReg .x21 = 0#64 ∧
        HBufMsg t msg

-- Tail7: stated under `MatchSearchSpec`, against `signStartIdeal` with its two exits.
set_option maxHeartbeats 2400000 in
theorem start_spec (hms : MatchSearchSpec) (sk : SecretKey) (msg : Message) :
    SimRun signImage (initialState submission .sign (sk, msg)) (signStartIdeal sk msg) START_STEPS
      (fun t res c => StartPost sk msg t res ∧ c.steps ≤ START_STEPS ∧ c.cycles ≤ START_CYCLES) := by
  obtain ⟨hpc0, hinit⟩ := initialState_sign_props sk msg
  set s0 := initialState submission .sign (sk, msg)
  -- 1. `call init_tables`
  have hj0 : Steps signImage s0 1 1 ((s0.setReg .x1 0x1004#64).setPC AutoLayout.SG_PC_init_tables) :=
    Steps.of_jal_ra_code codeAt_c0 0 0x58c000ef#32 _ rfl rfl _ _ rfl (by decide) s0 (by rw [hpc0]; rfl)
  set s1 := (s0.setReg .x1 0x1004#64).setPC AutoLayout.SG_PC_init_tables
  obtain ⟨s2, hst2, hpc2, hccap2, hht2, hregs2, hmem2⟩ := initTables_spec codeAt_initTables_sign s1 rfl
  have hpc2' : s2.pc = 0x1004#64 := by
    rw [hpc2]; simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- 2. `call bgs_build_dp`
  have hj1 : Steps signImage s2 1 1 ((s2.setReg .x1 0x1008#64).setPC AutoLayout.SG_PC_bgs_build_dp) :=
    Steps.of_jal_ra_code codeAt_c1 0 0x03d000ef#32 _ rfl rfl _ _ rfl (by decide) s2 (by rw [hpc2']; rfl)
  set s3 := (s2.setReg .x1 0x1008#64).setPC AutoLayout.SG_PC_bgs_build_dp
  have hccap3 : CCapTableAt s3 := by
    intro j hj; rw [← hccap2 j hj]; simp only [s3]; unfold MachineState.getByte
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨k4, c4, s4, hk4, hc4, hst4, hpc4, hdp4, hregs4, hmem4⟩ :=
    bgsBuildDp_spec codeAt_bgsBuildDp_sign s3 rfl hccap3
  have hpc4' : s4.pc = 0x1008#64 := by
    rw [hpc4]; simp only [s3, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hm04 : MemEqOutside [(0x1320, 0x1328), (0x1400, 0x1600), (0x2c00, 0x2e00)] s0 s4 := by
    intro a ha
    rw [hmem4 a (fun r hr => by simp [bgsBuildDpMem] at hr; subst hr; exact ha _ (by simp))]
    simp only [s3, MachineState.getMem_setPC, MachineState.getMem_setReg]
    rw [hmem2 a (fun r hr => by simp [initTablesMem] at hr; rcases hr with rfl | rfl <;> exact ha _ (by simp))]
    simp only [s1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsp4 : s4.getReg .x2 = SEL_BASE := by
    rw [hregs4 .x2 (by decide)]
    simp only [s3, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide), hregs2 .x2 (by decide)]
    simp only [s1, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide), hinit.sp]
  -- 3. `li a0, 0; call wots_build_dp`
  have hstLi0 := symRun_reloc sSymLi0 sIndepLi0 codeAt_li0 s4 hpc4' trivial
  set s4a := sSymLi0.res.st.toState s4 (sSymLi0.res.pc.eval s4 + (0x1008#64 - 0x1000#64))
  have hpc4a : s4a.pc = 0x100c#64 := by simp only [s4a, SymState.toState_pc, sSymLi0.res, E.eval]; decide
  have hregs4a : RegsPreserved [.x10] s4 s4a := SymState.regsPreserved sPresLi0 s4 _
  have hmem4a : ∀ a, s4a.getMem a = s4.getMem a := SymState.memEq_of_nil sMemNilLi0 s4 _
  have hj3 : Steps signImage s4a 1 1 ((s4a.setReg .x1 0x1010#64).setPC AutoLayout.SG_PC_wots_build_dp) :=
    Steps.of_jal_ra_code codeAt_c3 0 0x39d000ef#32 _ rfl rfl _ _ rfl (by decide) s4a (by rw [hpc4a]; rfl)
  set s4b := (s4a.setReg .x1 0x1010#64).setPC AutoLayout.SG_PC_wots_build_dp
  have hsp4b : s4b.getReg .x2 = SEL_BASE := by
    simp only [s4b, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide), hregs4a .x2 (by decide), hsp4]
  have hspOk4b : SpWotsOk (s4b.getReg .x2) := by rw [hsp4b]; unfold SpWotsOk; refine ⟨by decide, by decide, by decide⟩
  have hzero0 : WotsDpZeroed 0 s4b := by
    intro a ha1 ha2 _
    simp only [wotsGrpDpBase, wotsGrpEnd, show (0 = 0) = True from by decide, show (1 = 0) = False from by decide, ite_true, ite_false] at ha1 ha2
    simp only [s4b, MachineState.getMem_setPC, MachineState.getMem_setReg]
    rw [hmem4a, hm04 a (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> (right; omega))]
    exact hinit.zero a (by omega) (by unfold SEL_LO; omega)
  obtain ⟨kw0, cw0, s4c, hkw0, hcw0, hstW0, hpc4c, hwdp0_4c, hregsW0, hmemW0⟩ :=
    wotsBuildDp_spec codeAt_wotsBuildDp_sign 0 (by decide) s4b rfl
      (by simp only [s4b, MachineState.getReg_setPC]
          rw [MachineState.getReg_setReg_ne _ .x1 .x10 _ (by decide)]
          simp [s4a, sSymLi0.res, RegFile.get, E.eval])
      hspOk4b hzero0
  have hpc4c' : s4c.pc = 0x1010#64 := by
    rw [hpc4c]; simp only [s4b, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hsp4c : s4c.getReg .x2 = SEL_BASE := (hregsW0 .x2 (by decide)).trans hsp4b
  -- 4. `li a0, 1; call wots_build_dp`
  have hstLi1 := symRun_reloc sSymLi1 sIndepLi1 codeAt_li1 s4c hpc4c' trivial
  set s4d := sSymLi1.res.st.toState s4c (sSymLi1.res.pc.eval s4c + (0x1010#64 - 0x1000#64))
  have hpc4d : s4d.pc = 0x1014#64 := by simp only [s4d, SymState.toState_pc, sSymLi1.res, E.eval]; decide
  have hregs4d : RegsPreserved [.x10] s4c s4d := SymState.regsPreserved sPresLi1 s4c _
  have hmem4d : ∀ a, s4d.getMem a = s4c.getMem a := SymState.memEq_of_nil sMemNilLi1 s4c _
  have hj5 : Steps signImage s4d 1 1 ((s4d.setReg .x1 0x1018#64).setPC AutoLayout.SG_PC_wots_build_dp) :=
    Steps.of_jal_ra_code codeAt_c5 0 0x395000ef#32 _ rfl rfl _ _ rfl (by decide) s4d (by rw [hpc4d]; rfl)
  set s4e := (s4d.setReg .x1 0x1018#64).setPC AutoLayout.SG_PC_wots_build_dp
  have hsp4e : s4e.getReg .x2 = SEL_BASE := by
    simp only [s4e, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide), hregs4d .x2 (by decide), hsp4c]
  have hspOk4e : SpWotsOk (s4e.getReg .x2) := by rw [hsp4e]; unfold SpWotsOk; refine ⟨by decide, by decide, by decide⟩
  have hm4_4e : MemEqOutside (wotsBuildDpMem 0 SEL_BASE) s4 s4e := fun a ha => by
    simp only [s4e, MachineState.getMem_setPC, MachineState.getMem_setReg]
    rw [hmem4d, hmemW0 a (by rwa [hsp4b])]
    simp only [s4b, MachineState.getMem_setPC, MachineState.getMem_setReg]
    exact hmem4a a
  have hzero1 : WotsDpZeroed 1 s4e := by
    intro a ha1 ha2 _
    simp only [wotsGrpDpBase, wotsGrpEnd, show (0 = 0) = True from by decide, show (1 = 0) = False from by decide, ite_true, ite_false] at ha1 ha2
    rw [hm4_4e a (fun r hr => by
      simp [wotsBuildDpMem, wotsGrpDpBase, wotsGrpEnd] at hr
      rcases hr with rfl | rfl
      · right; omega
      · left; simp [SEL_BASE]; omega),
      hm04 a (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> (right; omega))]
    exact hinit.zero a (by omega) (by unfold SEL_LO; omega)
  obtain ⟨kw1, cw1, s4f, hkw1, hcw1, hstW1, hpc4f, hwdp1_4f, hregsW1, hmemW1⟩ :=
    wotsBuildDp_spec codeAt_wotsBuildDp_sign 1 (by decide) s4e rfl
      (by simp only [s4e, MachineState.getReg_setPC]
          rw [MachineState.getReg_setReg_ne _ .x1 .x10 _ (by decide)]
          simp [s4d, sSymLi1.res, RegFile.get, E.eval])
      hspOk4e hzero1
  have hpc4f' : s4f.pc = 0x1018#64 := by
    rw [hpc4f]; simp only [s4e, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hsp4f : s4f.getReg .x2 = SEL_BASE := (hregsW1 .x2 (by decide)).trans hsp4e
  -- Combined memory frame from s0 to s4f
  let preRanges : List (Nat × Nat) :=
    [(0x1320, 0x1328), (0x1400, 0x1600), (0x2c00, 0x2e00), (0x40000, 0x5d000), (SEL_BASE.toNat - 48, SEL_BASE.toNat)]
  have hm04f : MemEqOutside preRanges s0 s4f := by
    intro a ha
    have h4f_4e : s4f.getMem a = s4e.getMem a := hmemW1 a (fun r hr => by
      rw [hsp4e] at hr; simp [wotsBuildDpMem, wotsGrpDpBase, wotsGrpEnd] at hr
      rcases hr with rfl | rfl
      · have h := ha (0x40000, 0x5d000) (by simp [preRanges]); omega
      · exact ha (SEL_BASE.toNat - 48, SEL_BASE.toNat) (by simp [preRanges]))
    have h4e_4 : s4e.getMem a = s4.getMem a := hm4_4e a (fun r hr => by
      simp [wotsBuildDpMem, wotsGrpDpBase, wotsGrpEnd] at hr
      rcases hr with rfl | rfl
      · have h := ha (0x40000, 0x5d000) (by simp [preRanges]); omega
      · exact ha (SEL_BASE.toNat - 48, SEL_BASE.toNat) (by simp [preRanges]))
    rw [h4f_4e, h4e_4]
    exact hm04 a (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> exact ha _ (by simp [preRanges]))
  have hm4_4f : MemEqOutside [(0x40000, 0x5d000), (SEL_BASE.toNat - 48, SEL_BASE.toNat)] s4 s4f := by
    intro a ha
    rw [hmemW1 a (fun r hr => by
      rw [hsp4e] at hr; simp [wotsBuildDpMem, wotsGrpDpBase, wotsGrpEnd] at hr
      rcases hr with rfl | rfl
      · have h := ha (0x40000, 0x5d000) (by simp); omega
      · exact ha (SEL_BASE.toNat - 48, SEL_BASE.toNat) (by simp))]
    exact hm4_4e a (fun r hr => by
      simp [wotsBuildDpMem, wotsGrpDpBase, wotsGrpEnd] at hr
      rcases hr with rfl | rfl
      · have h := ha (0x40000, 0x5d000) (by simp); omega
      · exact ha (SEL_BASE.toNat - 48, SEL_BASE.toNat) (by simp))
  have hwdp0_4f : WotsDpTableAt 0 s4f := by
    apply hwdp0_4c.of_getMem_eq; intro a ha1 ha2
    simp only [wotsGrpDpBase, wotsGrpEnd, show (0 = 0) = True from by decide, show (1 = 0) = False from by decide, ite_true, ite_false] at ha1 ha2
    rw [hmemW1 a (fun r hr => by
      rw [hsp4e] at hr; simp [wotsBuildDpMem, wotsGrpDpBase, wotsGrpEnd] at hr
      rcases hr with rfl | rfl
      · left; omega
      · left; simp [SEL_BASE]; omega)]
    simp only [s4e, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem4d]
  have hccap4f : CCapTableAt s4f := by
    intro j hj; rw [← hccap3 j hj]; apply getByte_of_getMem
    have ha : (alignToDword (ADDR_CCAP + BitVec.ofNat 64 j)).toNat = 0x1320 := by
      rw [alignToDword_toNat]
      have : (ADDR_CCAP + BitVec.ofNat 64 j).toNat = 0x1320 + j := by
        simp only [ADDR_CCAP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [this]; omega
    rw [hm4_4f _ (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (left; simp [ha, SEL_BASE]))]
    apply hmem4; intro r hr; simp [bgsBuildDpMem] at hr; subst hr; rw [ha]; omega
  have hht4f : HtParamsTableAt s4f := by
    have hht3 : HtParamsTableAt s3 := by
      intro l hl; have := hht2 l hl; simp only at this ⊢
      simp only [s3, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact this
    have hht4 : HtParamsTableAt s4 := htParams_of_getMem hht3 fun a h1 h2 =>
      hmem4 a fun r hr => by simp [bgsBuildDpMem] at hr; subst hr; right; omega
    exact htParams_of_getMem hht4 fun a h1 h2 =>
      hm4_4f a fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (left; simp [SEL_BASE]; omega)
  have hdp4f : BgsDpTableAt s4f := by
    intro m hm7 rem hrem; rw [← hdp4 m hm7 rem hrem]; congr 1; apply getHalfword_of_getMem
    apply hm4_4f; intro r hr
    have hE : BGS_E = 16 := rfl
    have ha : (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)).toNat = 0x1400 + (64 * m + 2 * rem) := by
      simp only [ADDR_DP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [alignToDword_toNat, ha]
    simp at hr; rcases hr with rfl | rfl <;> (left; simp [SEL_BASE]; omega)
  have hlow4f : ∀ a : Word, a.toNat < 80 → s4f.getMem a = s0.getMem a := fun a ha =>
    hm04f a fun r hr => by simp [preRanges] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (left; simp [SEL_BASE]; omega)
  -- 5. `PRF_msg` setup `[6..26]` & `ecall` `[27]`
  have hp0 : s4f.getMem 0#64 = (skPrfOf sk).extractLsb' 0 64 := (hlow4f 0#64 (by decide)).trans hinit.prf.1
  have hp1 : s4f.getMem 8#64 = (skPrfOf sk).extractLsb' 64 64 := (hlow4f 8#64 (by decide)).trans hinit.prf.2
  have hg0 : s4f.getMem 48#64 = msg.extractLsb' 0 64 := (hlow4f 48#64 (by decide)).trans hinit.msg.1
  have hg1 : s4f.getMem 56#64 = msg.extractLsb' 64 64 := (hlow4f 56#64 (by decide)).trans hinit.msg.2.1
  have hg2 : s4f.getMem 64#64 = msg.extractLsb' 128 64 := (hlow4f 64#64 (by decide)).trans hinit.msg.2.2.1
  have hg3 : s4f.getMem 72#64 = msg.extractLsb' 192 64 := (hlow4f 72#64 (by decide)).trans hinit.msg.2.2.2
  have hst5 := symRun_reloc sSymPrf sIndepPrf codeAt_prf s4f hpc4f' trivial
  set s5 := sSymPrf.res.st.toState s4f (sSymPrf.res.pc.eval s4f + (0x1018#64 - 0x1000#64))
  have hpc5 : s5.pc = 0x106c#64 := by simp only [s5, SymState.toState_pc, sSymPrf.res, E.eval]; decide
  have hregs5 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s4f s5 := SymState.regsPreserved sPresPrf s4f _
  have hmem5 : MemEqOutside [(0x1000, 0x1040)] s4f s5 := by
    apply SymState.memEqOutside s4f _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1040) (by simp)
    simp only [sSymPrf.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h0; simp at h0)
  have hs5_x5 : s5.getReg .x5 = 0#64 := by simp [s5, sSymPrf.res, RegFile.get, E.eval]
  have hs5_x10 : s5.getReg .x10 = ADDR_HBUF := by simp [s5, sSymPrf.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs5_x11 : s5.getReg .x11 = 64#64 := by simp [s5, sSymPrf.res, RegFile.get, E.eval]
  have hs5_x12 : s5.getReg .x12 = ADDR_HOUT := by simp [s5, sSymPrf.res, RegFile.get, E.eval, ADDR_HOUT]
  have hfE : fetch signImage s5 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_e27 0 _ rfl s5 (by rw [hpc5]; decide), decode_ecall]
  have hvalid : hashArgumentsValid s5 = true :=
    hashArgumentsValid_of s5 ADDR_HBUF ADDR_HOUT 1 hs5_x10 hs5_x11 hs5_x12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput s5 = wirePrfMsg (skPrfOf sk) msg := by
    rw [hashInput_eq_mkQuery s5 ADDR_HBUF 1 le_rfl hs5_x10 hs5_x11 (by decide) (by decide)]
    unfold wirePrfMsg
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [s5, sSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF, TAG_PRF_MSG]
    · simp [s5, sSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hp0]
    · simp [s5, sSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hp1]
    · simp [s5, sSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hg0]
    · simp [s5, sSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hg1]
    · simp [s5, sSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hg2]
    · simp [s5, sSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hg3]
    · simp [s5, sSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  have hPreSteps : Steps signImage s0 (1 + 173 + 1 + k4 + 1 + 1 + kw0 + 1 + 1 + kw1 + 21)
      (1 + 173 + 1 + c4 + 1 + 1 + cw0 + 1 + 1 + cw1 + 21) s5 :=
    Steps.of_eq ((((((((((hj0.trans hst2).trans hj1).trans hst4).trans hstLi0).trans hj3).trans hstW0).trans
      hstLi1).trans hj5).trans hstW1).trans hst5)
      (by simp [sSymLi0.res, sSymLi1.res, sSymPrf.res])
      (by simp [sSymLi0.res, sSymLi1.res, sSymPrf.res])
  have hPreHash := SimRun.steps_then hPreSteps (SimRun.of_hash hfE hs5_x5 hvalid hquery)
  -- Tail7: 6. Bind `buildL3CacheM` and `matchSearch` after `wirePrfMsg` (explicit `P₂`, the search's budget)
  unfold signStartIdeal
  have hBind := SimRun.bind hPreHash (m₂ := 16 + 1 + 1 + htBuildTreeMaxSteps 9 + (1 + MS_MAX_STEPS + 34))
    (P₂ := fun _ _ _ t res c => StartPost sk msg t res ∧
      c.steps ≤ 16 + 1 + 1 + htBuildTreeMaxSteps 9 + (1 + MS_MAX_STEPS + 34) ∧
      c.cycles ≤ 16 + 1 + 1 + htBuildTreeMaxCycles 9 + (1 + MS_MAX_CYCLES + 40))
    (fun s6 ans c₁ hP1 _ => by
      obtain ⟨c', ⟨hs6d, rfl⟩, _, _⟩ := hP1
      have hpc6 : s6.pc = 0x1070#64 := by rw [hs6d, writeHash_pc, hpc5]; decide
      have hw := writeHash_getMem_words s5 ans
      rw [hs5_x12] at hw
      -- `[28..43]`: load R0 from HOUT, mask s1 to 30b, save at 0x2b00, set L3 args
      have hst7 := symRun_reloc sSymSaveL3 sIndepSaveL3 codeAt_saveL3 s6 hpc6 trivial
      set s7 := sSymSaveL3.res.st.toState s6 (sSymSaveL3.res.pc.eval s6 + (0x1070#64 - 0x1000#64))
      have hpc7 : s7.pc = 0x10b0#64 := by simp only [s7, SymState.toState_pc, sSymSaveL3.res, E.eval]; decide
      have hregs7 : RegsPreserved [.x6, .x8, .x9, .x18, .x19, .x20, .x26, .x27] s6 s7 :=
        SymState.regsPreserved sPresSaveL3 s6 _
      have hmem7 : MemEqOutside [(0x2b00, 0x2b10)] s6 s7 := by
        apply SymState.memEqOutside s6 _
        intro kv hkv a ha
        have h0 := ha (0x2b00, 0x2b10) (by simp)
        simp only [sSymSaveL3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;> (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h0; simp at h0)
      have hw0 : s6.getMem 4608#64 = ans.extractLsb' 0 64 := by
        rw [hs6d, show (4608#64 : Word) = ADDR_HOUT from rfl]; exact hw.1
      have hw1 : s6.getMem 4616#64 = ans.extractLsb' 64 64 := by
        rw [hs6d, show (4616#64 : Word) = ADDR_HOUT + 8#64 from rfl]; exact hw.2.1
      have hs7_r0 : s7.getMem 0x2b00#64 = ans.extractLsb' 0 64 := by
        simp only [s7, SymState.toState_getMem, sSymSaveL3.res, memEval, Addr.eval, E.eval]
        simp only [show (11008#64 : Word) ≠ 11016#64 from by decide, ite_false, ite_true, hw0]
      have hs7_r1 : s7.getMem 0x2b08#64 = (ans.extractLsb' 64 64 <<< 34) >>> 34 := by
        simp only [s7, SymState.toState_getMem, sSymSaveL3.res, memEval, Addr.eval, E.eval, BinOp.eval]
        simp only [ite_true, hw1, show (34#64 : Word).toNat % 64 = 34 from rfl]
      have hsp7 : s7.getReg .x2 = SEL_BASE := by
        rw [hregs7 .x2 (by decide), hs6d, writeHash_getReg, hregs5 .x2 (by decide), hsp4f]
      have hm4f_7 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2b00, 0x2b10)] s4f s7 := by
        intro a ha
        have h1 := ha (0x1000, 0x1040) (by simp)
        have h2 := ha (0x1200, 0x1220) (by simp)
        have h3 := ha (0x2b00, 0x2b10) (by simp)
        rw [hmem7 a (by intro r hr; simp at hr; subst hr; exact h3), hs6d,
          writeHash_getMem_ne s5 ans a (by rw [hs5_x12]; intro e; rw [e] at h2; simp [ADDR_HOUT] at h2)
            (by rw [hs5_x12]; intro e; rw [e] at h2; simp [ADDR_HOUT] at h2)
            (by rw [hs5_x12]; intro e; rw [e] at h2; simp [ADDR_HOUT] at h2)
            (by rw [hs5_x12]; intro e; rw [e] at h2; simp [ADDR_HOUT] at h2),
          hmem5 a (by intro r hr; simp at hr; subst hr; exact h1)]
      -- Tail7: `[44]` is `call sign_tramp`; `sign_tramp[0]` is `call ht_build_tree` (`BuildL3Cache.htBuildL3Cache_spec`)
      -- Tail7: the call word is `signWord44` (`Code.lean`); return addresses inside `sign_tramp` by label.
      have hj44 : Steps signImage s7 1 1 ((s7.setReg .x1 0x10b4#64).setPC AutoLayout.SG_PC_sign_tramp) :=
        Steps.of_jal_ra_code codeAt_c44 0 signWord44 _ rfl signWord44_decode _ _ rfl (by decide) s7
          (by rw [hpc7]; rfl)
      set s7a := (s7.setReg .x1 0x10b4#64).setPC AutoLayout.SG_PC_sign_tramp
      have hpc7a : s7a.pc = AutoLayout.SG_PC_sign_tramp := rfl
      have hjT0 : Steps signImage s7a 1 1
          ((s7a.setReg .x1 (AutoLayout.SG_PC_sign_tramp + 4#64)).setPC AutoLayout.SG_PC_ht_build_tree) :=
        Steps.of_jal_ra_code codeAt_tramp 0 0xc08ff0ef#32 _ rfl rfl _ _ (by decide) (by decide) s7a
          (by rw [hpc7a]; decide)
      set s8 := (s7a.setReg .x1 (AutoLayout.SG_PC_sign_tramp + 4#64)).setPC AutoLayout.SG_PC_ht_build_tree
      have hs8r : ∀ r : Reg, r ≠ .x1 → s8.getReg r = s7.getReg r := fun r hr => by
        simp only [s8, s7a, MachineState.getReg_setPC]
        rw [MachineState.getReg_setReg_ne _ .x1 r _ (Ne.symm hr), MachineState.getReg_setPC,
          MachineState.getReg_setReg_ne _ .x1 r _ (Ne.symm hr)]
      have hs8m : ∀ a, s8.getMem a = s7.getMem a := fun a => by
        simp only [s8, s7a, MachineState.getMem_setPC, MachineState.getMem_setReg]
      have hsp8 : s8.getReg .x2 = SEL_BASE := by rw [hs8r .x2 (by decide), hsp7]
      have hs8_sk0 : s8.getMem 16#64 = (skSeedOf sk).extractLsb' 0 64 := by
        rw [hs8m, hm4f_7 16#64 (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> decide),
          hlow4f 16#64 (by decide)]; exact hinit.seed.1
      have hs8_sk1 : s8.getMem 24#64 = (skSeedOf sk).extractLsb' 64 64 := by
        rw [hs8m, hm4f_7 24#64 (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> decide),
          hlow4f 24#64 (by decide)]; exact hinit.seed.2
      have hs8_hN : s8.getMem (htNAddr 3) = BitVec.ofNat 64 (htN 3) := by
        rw [hs8m, hm4f_7 (htNAddr 3) (by
          intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> (right; simp [htNAddr, ADDR_HT_PARAMS]))]
        have h1 := (hht4f 3 (by decide)).2.2.2.2.2.2.2.2.2.2.1
        have haddr : ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 3) + 80#64 = htNAddr 3 := by decide
        rwa [haddr] at h1
      -- Tail7: the build's arguments through the two `jal`s (`hs8r`)
      have hL3 := htBuildL3Cache_spec (skSeedOf sk) (s7.getReg .x8).toNat s8 rfl
        (by rw [hsp8]; decide) (by rw [hsp8]; decide) (by rw [hsp8]; decide)
        (by rw [hs8r .x8 (by decide), bv_ofNat_toNat_self])
        (by rw [hs8r .x9 (by decide)]; simp [s7, sSymSaveL3.res, RegFile.get, E.eval])
        (by rw [hs8r .x18 (by decide)]; simp [s7, sSymSaveL3.res, RegFile.get, E.eval])
        (by rw [hs8r .x19 (by decide)]; simp [s7, sSymSaveL3.res, RegFile.get, E.eval])
        (by rw [hs8r .x20 (by decide)]; simp [s7, sSymSaveL3.res, RegFile.get, E.eval, targetLeafWord])
        (by rw [hs8r .x26 (by decide)]; simp [s7, sSymSaveL3.res, RegFile.get, E.eval, htL])
        (by rw [hs8r .x27 (by decide)]; simp [s7, sSymSaveL3.res, RegFile.get, E.eval, htW])
        hs8_sk0 hs8_sk1 hs8_hN
      have hstepSave : sSymSaveL3.res.steps = 16 ∧ sSymSaveL3.res.cycles = 16 := by decide
      -- Tail7: after the build, `sign_tramp[1]` calls `match_search`; `sign_tramp[2..4]` dispatch on `a0`.
      have hBody := SimRun.bind hL3
        (ideal₂ := fun t0 => matchSearch t0 >>= fun found =>
          pure (found.map fun l3Cache => (rOfAns ans, l3Cache)))
        (m₂ := 1 + MS_MAX_STEPS + 34)
        (P₂ := fun _ _ _ u res c => StartPost sk msg u res ∧
          c.steps ≤ 1 + MS_MAX_STEPS + 34 ∧ c.cycles ≤ 1 + MS_MAX_CYCLES + 40)
        (fun sB t0 cB hPB _ => by
          obtain ⟨hpcB, hspB, _, _, _, _, hl3B, _, hmemB, _, _⟩ := hPB
          have hpcB' : sB.pc = AutoLayout.SG_PC_sign_tramp + 4#64 := by
            rw [hpcB]; simp only [s8, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]
            decide
          have hspB' : sB.getReg .x2 = SEL_BASE := hspB.trans hsp8
          have hjT1 : Steps signImage sB 1 1
              ((sB.setReg .x1 (AutoLayout.SG_PC_sign_tramp + 8#64)).setPC AutoLayout.SG_PC_match_search) :=
            Steps.of_jal_ra_code codeAt_tramp 1 0x010000ef#32 _ rfl rfl _ _ (by decide) (by decide) sB
              (by rw [hpcB'])
          set sC := (sB.setReg .x1 (AutoLayout.SG_PC_sign_tramp + 8#64)).setPC AutoLayout.SG_PC_match_search
          have hsCm : ∀ a, sC.getMem a = sB.getMem a := fun a => by
            simp only [sC, MachineState.getMem_setPC, MachineState.getMem_setReg]
          have hl3C : L3CacheAt sC t0 :=
            L3CacheAt.of_memEqOutside hl3B (ranges := []) (fun a _ => hsCm a) (fun _ h => nomatch h)
          have hSV := SimRun.then_steps_var (M := 34)
            (Q := fun u found c => StartPost sk msg u (found.map fun l3Cache => (rOfAns ans, l3Cache)) ∧
              c.steps ≤ MS_MAX_STEPS + 34 ∧ c.cycles ≤ MS_MAX_CYCLES + 40)
            (hms codeAt_matchSearch t0 sC rfl hl3C)
            (fun uS found cS hPS _ => by
              obtain ⟨hpcS, hspS, _, hmemS, hres, hstS, hcyS⟩ := hPS
              have hpcS' : uS.pc = AutoLayout.SG_PC_sign_tramp + 8#64 := by
                rw [hpcS]; simp only [sC, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]
                decide
              have hfB : fetch signImage uS = some (.base (.BNE .x10 .x0 0x8#13)) := by
                rw [CodeAt.fetch_at codeAt_tramp 2 _ rfl uS (by rw [hpcS'])]; rfl
              have hbr := steps_bne hfB
              rcases found with _ | l3Cache
              · -- Tail7: the cap: `bne a0, zero` taken to `w_fail`, then `j sign_fail`
                obtain ⟨hx10, _⟩ := hres
                have hc : ¬ (uS.getReg .x10 = uS.getReg .x0) := by
                  rw [hx10]; show ¬ ((1#64 : Word) = 0#64); decide
                rw [if_neg hc, hpcS'] at hbr
                have hfJ : fetch signImage (uS.setPC (AutoLayout.SG_PC_sign_tramp + 8#64 + signExtend13 0x8#13)) =
                    some (.base (.JAL .x0 0x1fde8c#21)) := by
                  rw [CodeAt.fetch_at codeAt_tramp 4 _ rfl
                    (uS.setPC (AutoLayout.SG_PC_sign_tramp + 8#64 + signExtend13 0x8#13)) (by
                    show AutoLayout.SG_PC_sign_tramp + 8#64 + signExtend13 0x8#13 =
                      AutoLayout.SG_PC_sign_tramp + BitVec.ofNat 64 (4 * 4)
                    decide)]
                  rfl
                refine ⟨2, 2, _, by omega, Steps.of_eq (hbr.trans (Steps.of_j0 hfJ)) rfl rfl, ?_, ?_, ?_⟩
                · show AutoLayout.SG_PC_sign_tramp + 8#64 + signExtend13 0x8#13 + signExtend21 0x1fde8c#21 =
                    AutoLayout.SG_PC_sign_fail
                  decide
                · simp only [ExecCost.add]; omega
                · simp only [ExecCost.add]; omega
              · -- Tail7: a match: `bne a0, zero` falls through, `j 0x10b4`, then the parent's `[45..76]`
                obtain ⟨hx10, hl3S⟩ := hres
                have hc : uS.getReg .x10 = uS.getReg .x0 := by rw [hx10]; rfl
                rw [if_pos hc, hpcS'] at hbr
                have hfJ : fetch signImage (uS.setPC (AutoLayout.SG_PC_sign_tramp + 8#64 + 4#64)) =
                    some (.base (.JAL .x0 0x1fddc4#21)) := by
                  rw [CodeAt.fetch_at codeAt_tramp 3 _ rfl (uS.setPC (AutoLayout.SG_PC_sign_tramp + 8#64 + 4#64)) (by
                    show AutoLayout.SG_PC_sign_tramp + 8#64 + 4#64 =
                      AutoLayout.SG_PC_sign_tramp + BitVec.ofNat 64 (4 * 3)
                    decide)]
                  rfl
                have hjp := Steps.of_j0 hfJ
                -- Tail7: an opaque name for the state at `0x10b4` (the parent's binder `s9`)
                obtain ⟨s9, hs9_def⟩ : ∃ s9, (uS.setPC (AutoLayout.SG_PC_sign_tramp + 8#64 + 4#64)).setPC
                    ((uS.setPC (AutoLayout.SG_PC_sign_tramp + 8#64 + 4#64)).pc + signExtend21 0x1fddc4#21) = s9 :=
                  ⟨_, rfl⟩
                rw [hs9_def] at hjp
                have hpc9' : s9.pc = 0x10b4#64 := by
                  rw [← hs9_def]
                  show AutoLayout.SG_PC_sign_tramp + 8#64 + 4#64 + signExtend21 0x1fddc4#21 = 0x10b4#64
                  decide
                have hs9m : ∀ a, s9.getMem a = uS.getMem a := fun a => by
                  rw [← hs9_def]; simp only [MachineState.getMem_setPC]
                have hsp9' : s9.getReg .x2 = SEL_BASE := by
                  rw [← hs9_def]; simp only [MachineState.getReg_setPC]
                  rw [hspS]; simp only [sC, MachineState.getReg_setPC]
                  rw [MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide)]; exact hspB'
                have hl3_9 : L3CacheAt s9 l3Cache :=
                  L3CacheAt.of_memEqOutside hl3S (ranges := []) (fun a _ => hs9m a) (fun _ h => nomatch h)
                -- Tail7: the search writes only inside the build's own scratch (`[0x1000, 0x11c0)`, HOUT, the cache)
                have hdisj_l3 : ∀ a : Word, (a.toNat < 0x3000 ∨ 0x46c0 ≤ a.toNat) →
                    (∀ r ∈ htBuildL3CacheMem SEL_BASE, a.toNat < r.1 ∨ r.2 ≤ a.toNat) →
                    s9.getMem a = s7.getMem a := fun a h1 h2 => by
                  have hA := h2 (0x80000, 0x88000) (by simp [htBuildL3CacheMem])
                  have hB := h2 (0x1000, 0x11c0) (by simp [htBuildL3CacheMem, htBuildTreeMem])
                  have hC := h2 (0x1200, 0x1220) (by simp [htBuildL3CacheMem, htBuildTreeMem])
                  dsimp only at hA hB hC
                  have hms_out : ∀ r ∈ matchSearchMem, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                    intro r hr
                    simp only [matchSearchMem, List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
                  rw [hs9m, hmemS a hms_out, hsCm, hmemB a h1 (by rwa [hsp8]), hs8m]
                have htc_r : s9.getMem 0x80068#64 = nodeLo1 l3Cache.rightChild := by
                  have := hl3_9.rightChild.2.1
                  simpa [ADDR_L3_CACHE] using this
                have htc_l : s9.getMem 0x80048#64 = nodeLo1 l3Cache.leftChild := by
                  have := hl3_9.leftChild.2.1
                  simpa [ADDR_L3_CACHE] using this
                have hs9_r0 : s9.getMem 0x2b00#64 = ans.extractLsb' 0 64 := by
                  rw [hdisj_l3 0x2b00#64 (Or.inl (by decide)) (by
                    intro r hr; simp [htBuildL3CacheMem, htBuildTreeMem, htBuildTreeScratchMem, SEL_BASE_toNat, SEL_LO] at hr
                    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), hs7_r0]
                have hs9_r1 : s9.getMem 0x2b08#64 = (ans.extractLsb' 64 64 <<< 34) >>> 34 := by
                  rw [hdisj_l3 0x2b08#64 (Or.inl (by decide)) (by
                    intro r hr; simp [htBuildL3CacheMem, htBuildTreeMem, htBuildTreeScratchMem, SEL_BASE_toNat, SEL_LO] at hr
                    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), hs7_r1]
                -- `[45..64]`: compute ADDR_TC0/1, restore R0, s5=s3=t3=0
                have hst10 := symRun_reloc sSymPostL3 sIndepPostL3 codeAt_postL3 s9 hpc9' trivial
                set s10 := sSymPostL3.res.st.toState s9 (sSymPostL3.res.pc.eval s9 + (0x10b4#64 - 0x1000#64))
                have hpc10 : s10.pc = 0x1104#64 := by simp only [s10, SymState.toState_pc, sSymPostL3.res, E.eval]; decide
                have hregs10 : RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x19, .x21, .x28] s9 s10 :=
                  SymState.regsPreserved sPresPostL3 s9 _
                have hmem10 : MemEqOutside [(0x1390, 0x13a0)] s9 s10 := by
                  apply SymState.memEqOutside s9 _
                  intro kv hkv a ha
                  have h0 := ha (0x1390, 0x13a0) (by simp)
                  simp only [sSymPostL3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
                  rcases hkv with rfl | rfl <;> (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h0; simp at h0)
                -- `[65..76]`: `sign_hmsg_setup` (t3 = 0 → falls through to `sign_hmsg_loop`)
                have hst11 := symRun_reloc hSymSetup hIndepSetup codeAt_setup s10 hpc10 trivial
                set s11 := hSymSetup.res.st.toState s10 (hSymSetup.res.pc.eval s10 + (0x1104#64 - 0x1000#64))
                have hregs11 : RegsPreserved [.x7, .x18, .x20] s10 s11 := SymState.regsPreserved hPresSetup s10 _
                have hmem11 : MemEqOutside [(0x1018, 0x1040)] s10 s11 := by
                  apply SymState.memEqOutside s10 _
                  intro kv hkv a ha
                  have h0 := ha (0x1018, 0x1040) (by simp)
                  simp only [hSymSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
                  rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
                    (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h0; simp at h0)
                have hs10_x8 : s10.getReg .x8 = ans.extractLsb' 0 64 := by
                  simp only [s10, SymState.toState_getReg, sSymPostL3.res, RegFile.get, E.eval, Addr.eval]
                  rw [show (11008#64 : Word) = 0x2b00#64 from rfl, hs9_r0]
                have hs10_x9 : s10.getReg .x9 = (ans.extractLsb' 64 64 <<< 34) >>> 34 := by
                  simp only [s10, SymState.toState_getReg, sSymPostL3.res, RegFile.get, E.eval, Addr.eval]
                  rw [show (11016#64 : Word) = 0x2b08#64 from rfl, hs9_r1]
                have hs10_x19 : s10.getReg .x19 = 0#64 := by simp [s10, sSymPostL3.res, RegFile.get, E.eval]
                have hs10_x21 : s10.getReg .x21 = 0#64 := by simp [s10, sSymPostL3.res, RegFile.get, E.eval]
                have hs10_x28 : s10.getReg .x28 = 0#64 := by simp [s10, sSymPostL3.res, RegFile.get, E.eval]
                have htc10 : TargetCarryAt s10 l3Cache := by
                  obtain ⟨hltL, hltR⟩ := merkleNode_toNat_lt128 l3Cache
                  refine ⟨?_, ?_⟩
                  · simp only [s10, SymState.toState_getMem, sSymPostL3.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_TC0]
                    simp only [show (5008#64 : Word) ≠ 5016#64 from by decide, ite_false, ite_true,
                      show (524392#64 : Word) = 0x80068#64 from rfl, htc_r,
                      show (42#64 : Word).toNat % 64 = 42 from rfl]
                    exact auth38Carry_of_nodeLo1 hltR
                  · simp only [s10, SymState.toState_getMem, sSymPostL3.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_TC1]
                    simp only [ite_true,
                      show (524360#64 : Word) = 0x80048#64 from rfl, htc_l,
                      show (42#64 : Word).toNat % 64 = 42 from rfl]
                    exact auth38Carry_of_nodeLo1 hltL
                have hm4f_11 : ∀ a : Word, (a.toNat < 0x3000 ∨ 0x46c0 ≤ a.toNat) →
                    (∀ r ∈ [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1390, 0x13a0), (0x1600, 0x1740),
                            (0x2800, 0x2980), (0x2a00, 0x2b10), (0x80000, 0x88000),
                            (SEL_BASE.toNat - 48, SEL_BASE.toNat)], a.toNat < r.1 ∨ r.2 ≤ a.toNat) →
                    s11.getMem a = s4f.getMem a := fun a h1 h2 => by
                  rw [hmem11 a (fun r hr => by simp at hr; subst hr; have := h2 (0x1000, 0x11c0) (by simp); omega),
                      hmem10 a (fun r hr => by simp at hr; subst hr; exact h2 (0x1390, 0x13a0) (by simp)),
                      hdisj_l3 a h1 (fun r hr => by
                        simp [htBuildL3CacheMem, htBuildTreeMem, htBuildTreeScratchMem] at hr
                        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact h2 (0x80000, 0x88000) (by simp)
                        · exact h2 (0x1000, 0x11c0) (by simp)
                        · exact h2 (0x1200, 0x1220) (by simp)
                        · exact h2 (0x1600, 0x1740) (by simp)
                        · exact h2 (0x2800, 0x2980) (by simp)
                        · have := h2 (0x2a00, 0x2b10) (by simp); omega
                        · exact h2 (SEL_BASE.toNat - 48, SEL_BASE.toNat) (by simp)),
                      hm4f_7 a (fun r hr => by
                        simp at hr; rcases hr with rfl | rfl | rfl
                        · have := h2 (0x1000, 0x11c0) (by simp); omega
                        · exact h2 (0x1200, 0x1220) (by simp)
                        · have := h2 (0x2a00, 0x2b10) (by simp); omega)]
                have hsp11 : s11.getReg .x2 = SEL_BASE := by
                  rw [hregs11 .x2 (by decide), hregs10 .x2 (by decide), hsp9']
                have hstat11 : SignStatic sk msg l3Cache s11 := by
                  have hlow11 : ∀ a : Word, a.toNat < 80 → s11.getMem a = s4f.getMem a := fun a ha =>
                    hm4f_11 a (Or.inl (by omega)) (by
                      intro r hr; simp at hr
                      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [SEL_BASE]; omega))
                  refine ⟨hsp11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · exact (hinit.sel.of_memEqOutside hm04f (fun r hr => by
                      simp [preRanges] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [SEL_LO, SEL_BASE])).of_getMem_eq
                      fun a ha => hm4f_11 a (Or.inr (by unfold SEL_LO at ha; omega)) (fun r hr => by
                        simp at hr; unfold SEL_LO at ha
                        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (right; simp [SEL_BASE]; omega))
                  · exact ⟨(hlow11 16#64 (by decide)).trans ((hlow4f 16#64 (by decide)).trans hinit.seed.1),
                           (hlow11 24#64 (by decide)).trans ((hlow4f 24#64 (by decide)).trans hinit.seed.2)⟩
                  · exact ⟨(hlow11 48#64 (by decide)).trans hg0, (hlow11 56#64 (by decide)).trans hg1,
                           (hlow11 64#64 (by decide)).trans hg2, (hlow11 72#64 (by decide)).trans hg3⟩
                  · intro j hj; rw [← hccap4f j hj]; apply getByte_of_getMem
                    have ha : (alignToDword (ADDR_CCAP + BitVec.ofNat 64 j)).toNat = 0x1320 := by
                      rw [alignToDword_toNat]
                      have : (ADDR_CCAP + BitVec.ofNat 64 j).toNat = 0x1320 + j := by
                        simp only [ADDR_CCAP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                      rw [this]; omega
                    exact hm4f_11 _ (Or.inl (by omega)) (fun r hr => by
                      simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                        (simp only [ha, SEL_BASE_toNat, SEL_LO]; omega))
                  · exact htParams_of_getMem hht4f fun a h1 h2 =>
                      hm4f_11 a (Or.inl (by omega)) (fun r hr => by
                        simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                          (simp only [SEL_BASE_toNat, SEL_LO]; omega))
                  · intro m hm7 rem hrem; rw [← hdp4f m hm7 rem hrem]; congr 1; apply getHalfword_of_getMem
                    have hE : BGS_E = 16 := rfl
                    have ha : (alignToDword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem))).toNat =
                        0x1400 + (64 * m + 2 * rem) - (0x1400 + (64 * m + 2 * rem)) % 8 := by
                      rw [alignToDword_toNat]
                      have : (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)).toNat = 0x1400 + (64 * m + 2 * rem) := by
                        simp only [ADDR_DP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                      rw [this]
                    exact hm4f_11 _ (Or.inl (by omega)) (fun r hr => by
                      simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                        (simp only [SEL_BASE_toNat, SEL_LO]; omega))
                  · exact hwdp0_4f.of_getMem_eq fun a ha1 ha2 =>
                      hm4f_11 a (Or.inr (by simp only [wotsGrpDpBase, show (0 = 0) = True from by decide, show (1 = 0) = False from by decide, ite_true, ite_false] at ha1; omega)) (fun r hr => by
                        simp at hr; simp only [wotsGrpDpBase, wotsGrpEnd, show (0 = 0) = True from by decide, show (1 = 0) = False from by decide, ite_true, ite_false] at ha1 ha2
                        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                          (simp only [SEL_BASE_toNat, SEL_LO]; omega))
                  · exact hwdp1_4f.of_getMem_eq fun a ha1 ha2 =>
                      hm4f_11 a (Or.inr (by simp only [wotsGrpDpBase, show (0 = 0) = True from by decide, show (1 = 0) = False from by decide, ite_true, ite_false] at ha1; omega)) (fun r hr => by
                        simp at hr; simp only [wotsGrpDpBase, wotsGrpEnd, show (0 = 0) = True from by decide, show (1 = 0) = False from by decide, ite_true, ite_false] at ha1 ha2
                        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                          (simp only [SEL_BASE_toNat, SEL_LO]; omega))
                  · exact (hl3_9.of_memEqOutside hmem10 (by intro r hr; simp at hr; subst hr; left; decide)).of_memEqOutside
                      hmem11 (by intro r hr; simp at hr; subst hr; left; decide)
                  · exact htc10.of_memEqOutside hmem11 (by intro r hr; simp at hr; subst hr; left; decide)
                have hmemo11 : MemoAt s11 MemoPR.empty := MemoAt.empty fun a h1 h2 => by
                  rw [hm4f_11 a (Or.inr (by omega)) (fun r hr => by
                        simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                          (simp only [SEL_BASE_toNat, SEL_LO]; omega)),
                      hm04f a (fun r hr => by
                        simp [preRanges] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;>
                          (simp only [SEL_BASE_toNat, SEL_LO]; omega))]
                  exact hinit.zero a (by omega) (by unfold SEL_LO; omega)
                have hcnt11 : s11.getMem REJ_CNT = 0#64 := by
                  rw [hm4f_11 REJ_CNT (Or.inr (by decide)) (fun r hr => by
                        simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                          (simp only [REJ_CNT, SEL_BASE_toNat, SEL_LO]; decide)),
                      hm04f REJ_CNT (fun r hr => by
                        simp [preRanges] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;>
                          (simp only [REJ_CNT, SEL_BASE_toNat, SEL_LO]; decide))]
                  exact hinit.zero REJ_CNT (by decide) (by decide)
                obtain ⟨hrp, hhi⟩ := rPair_split ans
                have hstepPost : sSymPostL3.res.steps = 20 ∧ sSymPostL3.res.cycles = 26 := by decide
                have hstepSet : hSymSetup.res.steps = 12 ∧ hSymSetup.res.cycles = 12 := by decide
                -- Tail7: the branch and the jump before `[45..76]`; the post is `StartPost` and the search's budget
                refine ⟨34, 40, s11, le_rfl,
                  Steps.of_eq (hbr.trans (hjp.trans (hst10.trans hst11))) (by omega) (by omega), ?_⟩
                refine ⟨⟨?_, hstat11, hmemo11, hcnt11, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
                · simp only [s11, SymState.toState_pc, hSymSetup.res, E.eval, CmpOp.eval, hs10_x28]; decide
                · rw [rAt_zero]
                  refine ⟨(ans.extractLsb' 0 64).toNat, ((ans.extractLsb' 64 64 <<< 34) >>> 34).toNat,
                    (ans.extractLsb' 0 64).isLt, hhi, hrp.symm, ?_, ?_⟩
                  · rw [hregs11 .x8 (by decide), hs10_x8, bv_ofNat_toNat_self]
                  · rw [hregs11 .x9 (by decide), hs10_x9, bv_ofNat_toNat_self]
                · rw [hregs11 .x19 (by decide), hs10_x19]
                · simp [s11, hSymSetup.res, RegFile.get, E.eval]
                · (simp [s11, hSymSetup.res, RegFile.get, E.eval]) <;> rfl
                · rw [hregs11 .x21 (by decide), hs10_x21]
                · have hm10_low : ∀ a : Word, a.toNat < 80 → s10.getMem a = s4f.getMem a := fun a ha => by
                    rw [hmem10 a (fun r hr => by simp at hr; subst hr; left; omega),
                        hdisj_l3 a (Or.inl (by omega)) (fun r hr => by
                          simp [htBuildL3CacheMem, htBuildTreeMem, htBuildTreeScratchMem] at hr
                          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [SEL_BASE]; omega)),
                        hm4f_7 a (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> (left; omega))]
                  have e0 := (hm10_low 48#64 (by decide)).trans hg0
                  have e1 := (hm10_low 56#64 (by decide)).trans hg1
                  have e2 := (hm10_low 64#64 (by decide)).trans hg2
                  have e3 := (hm10_low 72#64 (by decide)).trans hg3
                  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [s11, hSymSetup.res, memEval, Addr.eval, E.eval, e0, e1, e2, e3]
                · simp only [ExecCost.add]; omega
                · simp only [ExecCost.add]; omega)
          -- Tail7: `call match_search`, the search, then the ideal's final `pure`
          refine (SimRun.bind (SimRun.steps_then hjT1 hSV) (m₂ := 0)
            (fun u found c _ _ => SimRun.of_steps_val (found.map fun l3Cache => (rOfAns ans, l3Cache))
              (Steps.refl u))).conseq (by omega) ?_
          rintro u res c ⟨u1, found, c1, c2, ⟨c', ⟨hQ, hsQ, hcQ⟩, _, rfl⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
          exact ⟨hQ, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩)
      -- Tail7: `[28..44]`, `sign_tramp[0]`, then the build and the search
      refine (SimRun.steps_then (hst7.trans (hj44.trans hjT0)) hBody).conseq (by omega) ?_
      rintro u res c ⟨c', ⟨sB, t0, cB, cS, ⟨_, _, _, _, _, _, _, _, _, hstB, hcyB⟩, _, ⟨hpost, hstS, hcyS⟩, _, rfl⟩,
        _, rfl⟩ _
      exact ⟨hpost, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩)
  refine hBind.conseq (m₂ := START_STEPS) (by unfold START_STEPS START_PRE_STEPS; omega) ?_
  -- Tail7: the explicit `P₂` of the bind
  rintro t res c ⟨s6, ans, c₁, c₂, hP1, _, ⟨hpost, hst2, hcy2⟩, _, rfl⟩ _
  obtain ⟨c', ⟨_, rfl⟩, _, rfl⟩ := hP1
  have hqb : (wirePrfMsg (skPrfOf sk) msg).blocks = 1 := rfl
  refine ⟨hpost, ?_, ?_⟩
  · simp only [ExecCost.add]; unfold START_STEPS START_PRE_STEPS; omega
  · simp only [ExecCost.add, hqb]; unfold START_CYCLES START_PRE_CYCLES ORACLE_QUERY_RISCV_CYCLES; omega

/-! ### 4. Accept path: `sign_hmsg_ok` → `sign_bgs_layer` (words `107..129`) -/

shrincs_block oSymSave := symRun {} (sb 108 10) 0x1000#64 14
shrincs_block oSymPre  := symRun {} (sb 119 10) 0x1000#64 14

theorem oIndepSave : allPcIndep (sb 108 10) = true := rfl
theorem oIndepPre  : allPcIndep (sb 119 10) = true := rfl
theorem oPresSave  : regFilePreserved [.x6, .x10, .x14, .x15, .x16] oSymSave.res.st.regs = true := rfl
theorem oPresPre   : regFilePreserved [.x4, .x5, .x8, .x18, .x20, .x21, .x27] oSymPre.res.st.regs = true := rfl
theorem oMemNilPre : oSymPre.res.st.mem = [] := rfl

theorem codeAt_c107 : CodeAt signImage 0x11ac#64 (sb 107 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_save : CodeAt signImage 0x11b0#64 (sb 108 10) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_c118 : CodeAt signImage 0x11d8#64 (sb 118 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_opre : CodeAt signImage 0x11dc#64 (sb 119 10) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-- The 8 unranked rank indices of `ans` in `RANKS` (as `d180Sel` codebook indices). -/
def RanksAt (s : MachineState) (ans : BitVec 256) : Prop :=
  ∀ idx : Fin BGS_R,
    (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (d180SelFin (extractRank ans idx)).val

def HMSG_OK_MAX_STEPS  : Nat := 107 + 8 * RANK_LOOKUP_MAX
def HMSG_OK_MAX_CYCLES : Nat := 161 + 8 * RANK_LOOKUP_MAX

theorem hmsgOk_spec (sk : SecretKey) (msg : Message) (l3Cache : MerkleTree) (r : RVal) (i : Nat)
    (ans : BitVec 256) (m : MemoPR) (s : MachineState)
    (hpc : s.pc = AutoLayout.SG_PC_sign_hmsg_ok) (hstat : SignStatic sk msg l3Cache s)
    (hmemo : MemoAt s m) (hdig : DigAt s ans)
    (hpos : s.getMem ADDR_POS = BitVec.ofNat 64 (mkGoodDigestOfAns ans).pos.toNat)
    (hr : RRegs s r) (hx21 : s.getReg .x21 = 0#64) (hx19 : s.getReg .x19 = BitVec.ofNat 64 i) :
    ∃ k c t, k ≤ HMSG_OK_MAX_STEPS ∧ c ≤ HMSG_OK_MAX_CYCLES ∧
      Steps signImage s k c t ∧ t.pc = AutoLayout.SG_PC_sign_bgs_layer ∧
      SignStatic sk msg l3Cache t ∧ MemoAt t m ∧ DigAt t ans ∧ RanksAt t ans ∧
      RStateAt t r i ∧ t.getMem 0x2b10#64 = 0#64 ∧ NarrAt t 12 (r.setWidth 129) ∧
      t.getReg .x4 = BitVec.ofNat 64 (mkGoodDigestOfAns ans).pos.toNat ∧ t.getReg .x27 = hMsgW1 ans ∧
      t.getReg .x8 = 7#64 ∧ t.getReg .x18 = 0#64 ∧ t.getReg .x21 = 0x2000#64 ∧ t.getReg .x20 = 55#64 ∧
      MemEqOutside [(0x1330, 0x1340), (0x2b00, 0x2b20), (0x3180, 0x3198)] s t := by
  obtain ⟨lo, hi, hlo, hhi, hrp, hx8, hx9⟩ := hr
  obtain ⟨hn0, hn1, hn2⟩ := rPair_regs r lo hi hrp.symm hlo hhi
  -- 1. `call bgs_extract_ranks` (`GammaSelect`)
  have hj0 : Steps signImage s 1 1 ((s.setReg .x1 0x11b0#64).setPC AutoLayout.SG_PC_bgs_extract_ranks) :=
    Steps.of_jal_ra_code codeAt_c107 0 0x075000ef#32 _ rfl rfl _ _ rfl (by decide) s (by rw [hpc]; rfl)
  set s1 := (s.setReg .x1 0x11b0#64).setPC AutoLayout.SG_PC_bgs_extract_ranks
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    simp only [s1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs1sp : s1.getReg .x2 = SEL_BASE := by
    simp only [s1, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide), hstat.sp]
  obtain ⟨s2, costEr, hst2, hcostEr, hpc2, hranks2, hregs2, hmem2⟩ :=
    bgsExtractRanks_spec_sign ans s1 rfl ((hs1m _).trans hdig.2.2.1)
      ((hs1m _).trans hdig.2.2.2) (hstat.sel.of_getMem_eq fun a _ => hs1m a) hs1sp
  have hpc2' : s2.pc = 0x11b0#64 := by
    rw [hpc2]; simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hrg12 : ∀ rg, rg ≠ .x1 → rg ∉ bgsExtractRanksClob → s2.getReg rg = s.getReg rg := fun rg h1 h2 => by
    rw [hregs2 rg h2]; simp only [s1, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h1)
  -- 2. save `RSTATE`, `a4..a6 = R`, `a0 = 12`
  have hs2_x8 := hrg12 .x8 (by decide) (by decide)
  have hs2_x9 := hrg12 .x9 (by decide) (by decide)
  have hs2_x19 := hrg12 .x19 (by decide) (by decide)
  have hs2_x21 := hrg12 .x21 (by decide) (by decide)
  have hst3 := symRun_reloc oSymSave oIndepSave codeAt_save s2 hpc2' trivial
  set s3 := oSymSave.res.st.toState s2 (oSymSave.res.pc.eval s2 + (0x11b0#64 - 0x1000#64))
  have hpc3 : s3.pc = 0x11d8#64 := by simp only [s3, SymState.toState_pc, oSymSave.res, E.eval]; decide
  have hregs3 : RegsPreserved [.x6, .x10, .x14, .x15, .x16] s2 s3 := SymState.regsPreserved oPresSave s2 _
  have hmem3 : MemEqOutside [(0x2b00, 0x2b20)] s2 s3 := by
    apply SymState.memEqOutside s2 _
    intro kv hkv a ha
    have h0 := ha (0x2b00, 0x2b20) (by simp)
    simp only [oSymSave.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;> (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h0; simp at h0)
  -- 3. `call write_sig_node` (`NARR[12] ← R`)
  have hj4 : Steps signImage s3 1 1 ((s3.setReg .x1 0x11dc#64).setPC AutoLayout.SG_PC_write_sig_node) :=
    Steps.of_jal_ra_code codeAt_c118 0 0x0b0010ef#32 _ rfl rfl _ _ rfl (by decide) s3 (by rw [hpc3]; rfl)
  set s4 := (s3.setReg .x1 0x11dc#64).setPC AutoLayout.SG_PC_write_sig_node
  have hs4r : ∀ rg, rg ≠ .x1 → s4.getReg rg = s3.getReg rg := fun rg h => by
    simp only [s4, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h)
  obtain ⟨s5, hst5, hpc5, hnarr5, _, hfar5, hregs5⟩ :=
    writeSigNode_narr codeAt_writeSigNode_sign s4 rfl 12 (by decide)
      (by rw [hs4r .x10 (by decide)]; simp [s3, oSymSave.res, RegFile.get, E.eval])
      (r.setWidth 129)
      (by rw [hs4r .x14 (by decide)]; simp [s3, oSymSave.res, RegFile.get, E.eval, hs2_x8, hx8, hn0])
      (by rw [hs4r .x15 (by decide)]; simp [s3, oSymSave.res, RegFile.get, E.eval, hs2_x9, hx9, hn1])
      (by rw [hs4r .x16 (by decide)]; simp [s3, oSymSave.res, RegFile.get, E.eval, hs2_x21, hx21, hn2])
  have hpc5' : s5.pc = 0x11dc#64 := by
    rw [hpc5]; simp only [s4, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- 4. `[119..128]`: load `tp = ADDR_POS`, `s11 = DIG[1]`, `s0 = 7`, `s2 = 0`, `s5 = 0x2000`, `s4 = 55`
  have hst6 := symRun_reloc oSymPre oIndepPre codeAt_opre s5 hpc5' trivial
  set s6 := oSymPre.res.st.toState s5 (oSymPre.res.pc.eval s5 + (0x11dc#64 - 0x1000#64))
  have hregs6 : RegsPreserved [.x4, .x5, .x8, .x18, .x20, .x21, .x27] s5 s6 :=
    SymState.regsPreserved oPresPre s5 _
  have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil oMemNilPre s5 _
  have hm05 : MemEqOutside [(0x1330, 0x1340), (0x2b00, 0x2b20), (0x3180, 0x3198)] s s5 := by
    intro a ha
    have h1 := ha (0x1330, 0x1340) (by simp)
    have h2 := ha (0x2b00, 0x2b20) (by simp)
    have h3 := ha (0x3180, 0x3198) (by simp)
    rw [hfar5 a (by simp at h3 ⊢; omega)]
    simp only [s4, MachineState.getMem_setPC, MachineState.getMem_setReg]
    rw [hmem3 a (fun r hr => by simp at hr; subst hr; exact h2),
      hmem2 a (fun r hr => by simp [bgsExtractRanksMem] at hr; subst hr; exact h1), hs1m]
  have hm06 : MemEqOutside [(0x1330, 0x1340), (0x2b00, 0x2b20), (0x3180, 0x3198)] s s6 :=
    fun a ha => (hmem6 a).trans (hm05 a ha)
  have hs5r : ∀ rg, rg ∉ writeSigNodeClob → rg ≠ .x1 → s5.getReg rg = s3.getReg rg := fun rg h1 h2 =>
    (hregs5 rg h1).trans (hs4r rg h2)
  have hs5_x2 : s5.getReg .x2 = s.getReg .x2 := by
    rw [hs5r .x2 (by decide) (by decide), hregs3 .x2 (by decide), hrg12 .x2 (by decide) (by decide)]
  have hpos5 : s5.getMem ADDR_POS = BitVec.ofNat 64 (mkGoodDigestOfAns ans).pos.toNat :=
    (hm05 ADDR_POS (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> decide)).trans hpos
  have hdig5_1 : s5.getMem 0x1248#64 = hMsgW1 ans :=
    (hm05 0x1248#64 (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> decide)).trans hdig.2.1
  refine ⟨1 + (78 + costEr) + 10 + 1 + 7 + 10, 1 + (132 + costEr) + 10 + 1 + 7 + 10, s6,
    by unfold HMSG_OK_MAX_STEPS; omega, by unfold HMSG_OK_MAX_CYCLES; omega,
    Steps.of_eq (hj0.trans (hst2.trans (hst3.trans (hj4.trans (hst5.trans hst6)))))
      (by simp [oSymSave.res, oSymPre.res]; omega) (by simp [oSymSave.res, oSymPre.res]; omega),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm06⟩
  · simp only [s6, SymState.toState_pc, oSymPre.res, E.eval]; decide
  · exact hstat.of_memEqOutside ((hregs6 .x2 (by decide)).trans hs5_x2) hm06
      (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [StaticFree, SEL_LO])
  · exact hmemo.of_memEqOutside hm06 (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hm06 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [ADDR_DIG])).trans hdig.1
    · exact (hm06 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [ADDR_DIG])).trans hdig.2.1
    · exact (hm06 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [ADDR_DIG])).trans hdig.2.2.1
    · exact (hm06 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [ADDR_DIG])).trans hdig.2.2.2
  · intro idx
    have hidx := idx.isLt; unfold BGS_R at hidx
    rw [← hranks2 idx]; congr 1; apply getHalfword_of_getMem
    rw [hmem6, hfar5 _ (by
        have : (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val)).toNat = 0x1330 + 2 * idx.val := by
          have := idx.isLt; simp only [ADDR_RANKS, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold BGS_R at this; omega
        rw [alignToDword_toNat, this]; omega)]
    simp only [s4, MachineState.getMem_setPC, MachineState.getMem_setReg]
    apply hmem3; intro r hr; simp at hr; subst hr
    have : (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val)).toNat = 0x1330 + 2 * idx.val := by
      have := idx.isLt; simp only [ADDR_RANKS, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold BGS_R at this; omega
    rw [alignToDword_toNat, this]; omega
  · have hsave : ∀ a : Word, (a = 0x2b00#64 ∨ a = 0x2b08#64 ∨ a = 0x2b10#64 ∨ a = 0x2b18#64) →
        s6.getMem a = s3.getMem a := by
      intro a ha
      rw [hmem6, hfar5 a (by rcases ha with rfl | rfl | rfl | rfl <;> simp)]
      simp only [s4, MachineState.getMem_setPC, MachineState.getMem_setReg]
    refine ⟨lo, hi, hlo, hhi, hrp, ?_, ?_, ?_⟩
    · rw [hsave _ (by simp)]; simp [s3, oSymSave.res, memEval, Addr.eval, E.eval, hs2_x8, hx8]
    · rw [hsave _ (by simp)]; simp [s3, oSymSave.res, memEval, Addr.eval, E.eval, hs2_x9, hx9]
    · rw [hsave _ (by simp)]; simp [s3, oSymSave.res, memEval, Addr.eval, E.eval, hs2_x19, hx19]
  · rw [hmem6, hfar5 _ (by simp)]
    simp only [s4, MachineState.getMem_setPC, MachineState.getMem_setReg]
    simp [s3, oSymSave.res, memEval, Addr.eval, E.eval, hs2_x21, hx21]
  · exact ⟨(hmem6 _).trans hnarr5.1, (hmem6 _).trans hnarr5.2.1, (hmem6 _).trans hnarr5.2.2⟩
  · simp only [s6, SymState.toState_getReg, oSymPre.res, RegFile.get, E.eval, Addr.eval]
    rw [show (5000#64 : Word) = ADDR_POS from rfl, hpos5]
  · simp only [s6, SymState.toState_getReg, oSymPre.res, RegFile.get, E.eval, Addr.eval, hdig5_1]
  · simp [s6, oSymPre.res, RegFile.get, E.eval]
  · simp [s6, oSymPre.res, RegFile.get, E.eval]
  · simp [s6, oSymPre.res, RegFile.get, E.eval]
  · simp [s6, oSymPre.res, RegFile.get, E.eval]

end ShrincsGolfCandidate.Bgs4.Machine.SignStart
