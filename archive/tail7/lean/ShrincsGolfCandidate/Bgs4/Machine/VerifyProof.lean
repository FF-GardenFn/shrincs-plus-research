import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
import ShrincsGolfCandidate.Bgs4.Machine.UnrankWots
import ShrincsGolfCandidate.Bgs4.Machine.GammaSelect
import ShrincsGolfCandidate.Bgs4.Machine.VerTree
import ShrincsGolfCandidate.Bgs4.Machine.VerHtLoop
import ShrincsGolfCandidate.Bgs4.Machine.BgsVerify
import ShrincsGolfCandidate.Bgs4.Machine.SigUnpack
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable
-- Tail7: the 2,887-byte submission, its ideal and initial state.
import ShrincsGolfCandidate.Tail7.Machine.Submission
import ShrincsGolfCandidate.Tail7.Machine.VerifyInit

/-!
# RV64IM verification proof for `submission.run .verify` (`S = 2,888 B`, `C = 577,600`)

Top-level lockstep simulation (`verify_execSim`) of
`Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify input)` against
`Scheme.verifyIdeal input`, and the `Certificate` verification requirements derived from it:
`verify_output`, `verify_compressions`, `verify_calls`, `verify_cycles` (`≤ 577,600 = 2,888 · 200`),
`verify_compressionLimit` (`≤ 2,367` blocks) and `verify_termination` (`< CYCLE_LIMIT`).
The sharper `verify_execSim_tight` / `verify_cycles_tight` give `≤ VERIFY_CYCLES_MAX = 567,000` cycles.

`_start` (`VerTree.verifyTopCode`, 370 words) is covered as follows:

| words | code | proof |
|---|---|---|
| `0..2` | `call init_tables`, `call bgs_build_dp`, `call unpack_sig` | `initTables_spec`, `bgsBuildDp_spec`, `SigUnpack.unpackSig_spec_bytes` |
| `3` | `bnez a0, ver_fail` | `decodeSig sig = none` ↔ `a0 = 1` |
| `4..26` | `li a0, 12; call read_sig_node`, the `H_msg` block in `HBUF`, `ecall` | `readSigNode_narr` (`NARR[12] = R`), `SimRun.of_hash` on `wireHMsg p.r msg` |
| `27..28` | `call bgs_check_hmsg; beqz a0, ver_fail` | `bgsCheckHMsg_spec`, `decodeHMsgCarry_isSome_iff_gateOk` |
| `29..42` | `auth[3][8]` (`NARR[180]`) carry reconstruction | `auth38Splice_spec` |
| `43..46` | `wots_build_dp 0`, `wots_build_dp 1` | `wotsBuildDp_spec` |
| `47` | `call bgs_extract_ranks` (`GammaSelect`) | `bgsExtractRanks_spec_verify` |
| `48..269` | BGS FTS | `BgsVerify.verBgsFts_spec` |
| `270..356` | HT loop | `VerHtLoop.verHt_spec` |
| `357..366` | PK check, `ecall` (accept) | `verify_phase_pk` |
| `367..369` | `ver_fail` | `verFail_simRun` |

Tail7: word 352 calls `verify_tail` (`VerHtLoop`), the ideal is `Tail7.verifyIdeal7` (the parent's flow on
`padByte sig`, with `verifyHtLoop7`), and the top-level theorems are stated for `Tail7.Machine.submission7`
(2,887-byte signatures, `VERIFY7_CYCLES = 577,400`): `verify7_output`, `verify7_compressions`, `verify7_calls`,
`verify7_termination`, `verify7_cycles`, `verify7_compressionLimit`. The initial-state lemmas below stay at
2,888 bytes; `VerifyInit.initialState_verify7_eq` brings the 2,887-byte state to them. The parent's theorems
about `Images.submission` and `idealProgram` are replaced.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.VerifyProof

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
open ShrincsGolfCandidate.Bgs4.Machine.GammaSelect
open ShrincsGolfCandidate.Bgs4.Machine.VerTree
open ShrincsGolfCandidate.Bgs4.Machine.VerHtLoopPre
open ShrincsGolfCandidate.Bgs4.Machine.VerHtLoop
open ShrincsGolfCandidate.Bgs4.Machine.BgsVerify
open ShrincsGolfCandidate.Bgs4.Machine.SigMem
open ShrincsGolfCandidate.Bgs4.Machine.SigCodec
open ShrincsGolfCandidate.Bgs4.Machine.SigUnpack
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
-- Tail7:
open ShrincsGolfCandidate.Tail7 (verifyHtLoop7 verifyIdeal7 idealProgram7 padByte S7_BYTES
  compBlocks_verifyIdeal7_le verify_blocks_le7)
open ShrincsGolfCandidate.Tail7.Machine (submission7 image_verify7 VERIFY7_CYCLES OutputAt CompAt CallsAt TermAt)
open ShrincsGolfCandidate.Tail7.Machine.VerifyInit (initialState_verify7_eq)

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ============================================================================
    SECTION 1: Addresses, invariants and small helpers
    ============================================================================ -/

private abbrev TP (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)

private theorem top_fetch_eq (idx : Nat) (w : BitVec 32) (hw : verifyTopCode[idx]? = some w)
    (s : MachineState) (hpc : s.pc = TP idx) :
    fetch verifyImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_verifyTop idx w hw s hpc

/-- Initial `sp` (`= dataBase verifyImage = SEL_BASE`). -/
private def SP_INIT : Word := SEL_BASE

private theorem spOK_init : SpOK SP_INIT := by unfold SpOK SP_INIT; decide
private theorem spWotsOk_init : SpWotsOk SP_INIT := by unfold SpWotsOk SP_INIT SEL_LO; decide
private theorem spWotsUnrankOk_init : SpWotsUnrankOk SP_INIT := by unfold SpWotsUnrankOk SP_INIT SEL_LO; decide

private theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

/-- Halting post-condition: at an `ecall` with `t0 = 1` whose `a0` encodes the ideal output. -/
private def HaltOut (t : MachineState) (o : Option Unit) : Prop :=
  fetch verifyImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
  (if t.getReg .x10 = 0#64 then some () else none) = o

/-- All memory words below `0x1000` (`pk`, `msg`, `sig`) are unchanged from `s₀`. -/
private def InputsIntact (s₀ s : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x1000 → s.getMem a = s₀.getMem a

private theorem InputsIntact.refl (s₀ : MachineState) : InputsIntact s₀ s₀ := fun _ _ => rfl

private theorem InputsIntact.of_memEqOutside {ranges : List (Nat × Nat)} {s₀ s t : MachineState}
    (h1 : InputsIntact s₀ s) (h2 : MemEqOutside ranges s t)
    (hlo : ∀ rng ∈ ranges, 0x1000 ≤ rng.1) : InputsIntact s₀ t :=
  fun a ha => (h2 a fun rng hrng => Or.inl (lt_of_lt_of_le ha (hlo rng hrng))).trans (h1 a ha)

private theorem InputsIntact.of_memEq {s₀ s t : MachineState} (h : InputsIntact s₀ s)
    (hm : ∀ a, t.getMem a = s.getMem a) : InputsIntact s₀ t :=
  fun a ha => (hm a).trans (h a ha)

private theorem InputsIntact.getByte {s₀ s : MachineState} (h : InputsIntact s₀ s)
    (a : Word) (ha : a.toNat < 0x1000) : s.getByte a = s₀.getByte a := by
  unfold MachineState.getByte
  rw [h (alignToDword a) (by rw [alignToDword_toNat]; omega)]

private theorem memEq_jal (s : MachineState) (v p : Word) :
    ∀ a, ((s.setReg .x1 v).setPC p).getMem a = s.getMem a := fun a => by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem regs_jal (s : MachineState) (v p : Word) :
    RegsPreserved [.x1] s ((s.setReg .x1 v).setPC p) :=
  (setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)

private theorem jal_ra (s : MachineState) (v p : Word) : ((s.setReg .x1 v).setPC p).getReg .x1 = v := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]

private theorem jal_pc (s : MachineState) (v p : Word) : ((s.setReg .x1 v).setPC p).pc = p := rfl

private theorem jal_getReg (s : MachineState) (v p : Word) (r : Reg) (hr : r ∉ [Reg.x1]) :
    ((s.setReg .x1 v).setPC p).getReg r = s.getReg r := regs_jal s v p r hr

/-- The `H_msg` answer at `DIG[0..32)`. -/
private def DigValid (ans : BitVec 256) (s : MachineState) : Prop :=
  s.getMem ADDR_DIG = hMsgW0 ans ∧ s.getMem (ADDR_DIG + 8#64) = hMsgW1 ans ∧
  s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans ∧ s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans

private theorem DigValid.of_memEq {ans : BitVec 256} {s t : MachineState} (h : DigValid ans s)
    (hm : ∀ a, t.getMem a = s.getMem a) : DigValid ans t := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨(hm _).trans h0, (hm _).trans h1, (hm _).trans h2, (hm _).trans h3⟩

private theorem DigValid.of_memEqOutside {ranges : List (Nat × Nat)} {ans : BitVec 256}
    {s t : MachineState} (h : DigValid ans s) (hm : MemEqOutside ranges s t)
    (hdisj : ∀ rng ∈ ranges, 0x1260 ≤ rng.1 ∨ rng.2 ≤ 0x1240) : DigValid ans t := by
  have hw : ∀ k : Nat, k < 32 → t.getMem (BitVec.ofNat 64 (0x1240 + k)) = s.getMem (BitVec.ofNat 64 (0x1240 + k)) :=
    fun k hk => hm _ (fun rng hrng => by
      rw [bv_ofNat_toNat_small (by omega)]
      rcases hdisj rng hrng with h | h <;> omega)
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨(hw 0 (by decide)).trans h0, (hw 8 (by decide)).trans h1,
    (hw 16 (by decide)).trans h2, (hw 24 (by decide)).trans h3⟩

/-- Pre-`auth[3][8]` invariant (between `unpack_sig` and `auth38Splice` + `wots_build_dp 0/1`). -/
private def PreHtInv (p : ParsedSig) (s : MachineState) : Prop :=
  NarrSigAtVer s p ∧ HtParamsTableAt s ∧ CtrsHtAt p s ∧ WotsDpZeroed 0 s ∧ WotsDpZeroed 1 s

private theorem wotsZero_of_memEq {g : Nat} {s t : MachineState} (h : WotsDpZeroed g s)
    (hm : ∀ a, t.getMem a = s.getMem a) : WotsDpZeroed g t :=
  fun a hlo hhi hal => (hm a).trans (h a hlo hhi hal)

private theorem wotsZero_of_memEqOutside {g : Nat} {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : WotsDpZeroed g s) (hm : MemEqOutside ranges s t)
    (hdisj : ∀ rng ∈ ranges, rng.2 ≤ wotsGrpDpBase g ∨ wotsGrpEnd g ≤ rng.1) : WotsDpZeroed g t :=
  fun a hlo hhi hal => (hm a fun rng hrng => by
    rcases hdisj rng hrng with hd | hd <;> omega).trans (h a hlo hhi hal)

private theorem PreHtInv.of_memEq {p : ParsedSig} {s t : MachineState} (h : PreHtInv p s)
    (hm : ∀ a, t.getMem a = s.getMem a) : PreHtInv p t :=
  ⟨fun i hi => NarrAtVer.of_memEqOutside (ranges := []) hi (fun a _ => hm a) (by simp) (h.1 i hi),
   htParams_of_memEqOutside (ranges := []) h.2.1 (fun a _ => hm a) (by simp),
   ctrsHt_of_memEqOutside (ranges := []) h.2.2.1 (fun a _ => hm a) (by simp),
   wotsZero_of_memEq h.2.2.2.1 hm,
   wotsZero_of_memEq h.2.2.2.2 hm⟩

private theorem PreHtInv.of_memEqOutside {ranges : List (Nat × Nat)} {p : ParsedSig}
    {s t : MachineState} (h : PreHtInv p s) (hm : MemEqOutside ranges s t) (hs : HtSafe ranges) :
    PreHtInv p t :=
  ⟨fun i hi => NarrAtVer.of_memEqOutside hi hm (fun r hr => (hs r hr).2.2.1) (h.1 i hi),
   htParams_of_memEqOutside h.2.1 hm (fun r hr => (hs r hr).2.1),
   ctrsHt_of_memEqOutside h.2.2.1 hm (fun r hr => (hs r hr).1),
   wotsZero_of_memEqOutside h.2.2.2.1 hm (fun r hr => by
     have hd := (hs r hr).2.2.2; simp only [wotsGrpDpBase, wotsGrpEnd, ↓reduceIte]; omega),
   wotsZero_of_memEqOutside h.2.2.2.2 hm (fun r hr => by
     have hd := (hs r hr).2.2.2; rw [show wotsGrpDpBase 1 = 0x50000 from rfl, show wotsGrpEnd 1 = 0x5ccb0 from rfl]; omega)⟩

private theorem ccap_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : CCapTableAt s) (hm : MemEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1320 ∨ 0x1328 ≤ rng.1) : CCapTableAt t := by
  intro j hj
  rw [hm.getByte hal (ADDR_CCAP + BitVec.ofNat 64 j) (fun rng hrng => by
    have := hs rng hrng
    rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_small (n := 0x1320 + j) (by omega)]
    omega)]
  exact h j hj

private theorem dp_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : BgsDpTableAt s) (hm : MemEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1400 ∨ 0x1600 ≤ rng.1) : BgsDpTableAt t := by
  intro m hm7 rem hrem
  have hrem' : rem ≤ BGS_E := hrem
  unfold BGS_E at hrem'
  rw [hm.getHalfword hal (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)) (fun rng hrng => by
    have := hs rng hrng
    rw [show ADDR_DP = BitVec.ofNat 64 0x1400 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_small (n := 0x1400 + (64 * m + 2 * rem)) (by omega)]
    omega)]
  exact h m hm7 rem hrem

private theorem ccap_of_memEq {s t : MachineState} (h : CCapTableAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : CCapTableAt t := fun j hj => by
  unfold MachineState.getByte; rw [hm]; exact h j hj

private theorem dp_of_memEq {s t : MachineState} (h : BgsDpTableAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : BgsDpTableAt t := fun m hm7 rem hrem => by
  unfold MachineState.getHalfword; rw [hm]; exact h m hm7 rem hrem

private theorem htParams_of_memEq {s t : MachineState} (h : HtParamsTableAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : HtParamsTableAt t :=
  htParams_of_memEqOutside (ranges := []) h (fun a _ => hm a) (fun _ h => by simp at h)

private theorem pkRootOf_eq_iff (r : BitVec 256) (pk : PublicKey) :
    pkRootOf r = pk ↔ r.extractLsb' 0 64 = pk.extractLsb' 0 64 ∧ r.extractLsb' 64 64 = pk.extractLsb' 64 64 := by
  unfold pkRootOf
  constructor
  · intro h; subst h
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi
                     simp [BitVec.getLsbD_extractLsb', hi, show i < 128 by omega, show 64 + i < 128 by omega])
  · rintro ⟨h0, h1⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h64 : i < 64
    · have hb := congrArg (fun w : Word => w.getLsbD i) h0
      simpa [BitVec.getLsbD_extractLsb', h64, hi] using hb
    · have hb := congrArg (fun w : Word => w.getLsbD (i - 64)) h1
      simpa [BitVec.getLsbD_extractLsb', show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega, hi] using hb

/-- The wire `R` node `R.setWidth 129` in registers is the `H_msg` pair `(R[0..64), R[64..94))`. -/
private theorem rVal_hmsg_regs (r : RVal) :
    nodeLo0 (r.setWidth 129) = r.extractLsb' 0 64 ∧
    nodeLo1 (r.setWidth 129) = (r.extractLsb' 64 30).setWidth 64 ∧
    BitVec.ofNat 64 (nodeHiBit (r.setWidth 129)) = 0#64 := by
  have hr : r.toNat = rPair (r.toNat % 2 ^ 64) (r.toNat / 2 ^ 64) := by
    unfold rPair; exact (Nat.mod_add_div _ _).symm
  have hlo : r.toNat % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hhi : r.toNat / 2 ^ 64 < 2 ^ 30 := by
    have h := r.isLt
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (lt_of_lt_of_le h (by decide))
  obtain ⟨a0, a1, a2⟩ := rPair_regs r _ _ hr hlo hhi
  obtain ⟨b0, b1⟩ := rPair_hmsg r _ _ hr hlo hhi
  exact ⟨a0.trans b0.symm, a1.trans b1.symm, a2⟩

private theorem htMaxCtr_lt_nat (l : Nat) (hl : l < 4) : 0 < htMaxCtr l ∧ htMaxCtr l ≤ 2 ^ 24 := by
  interval_cases l <;> decide

private theorem htMaxCtr_lt (l : Fin D_LAYERS) : 0 < htMaxCtr l.val ∧ htMaxCtr l.val ≤ 2 ^ 24 :=
  htMaxCtr_lt_nat l.val l.isLt

private theorem ctrsHt_lt {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p)
    (l : Fin D_LAYERS) : p.ctrsHt l < 2 ^ 24 :=
  lt_of_lt_of_le ((decodeSig_encodable h).1 l) (htMaxCtr_lt l).2

private theorem ctrW_eq (l : Nat) : ctrW l = BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) := by
  unfold ctrW; congr 1; omega

private theorem narrNodeOf_withAuth38 (p : ParsedSig) (a38 : Node) {i : Nat} (hi : i < N_NARR) :
    narrNodeOf (withAuth38 p a38) i = if i = 180 then a38 else narrNodeOf p i := by
  unfold N_NARR at hi
  unfold BgsTree.narrNodeOf withAuth38 HMSG_CARRY_SLOT
  dsimp only
  split_ifs <;> first | rfl | omega

/-! ============================================================================
    SECTION 2: Initial State Memory Layout (`initialState submission .verify`)
    ============================================================================ -/

private theorem initialState_verify_eq (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    initialState submission .verify (msg, pk, sig) =
      ((((Riscv.initialMachine.writeBytesAsWords SEL_BASE d180GammaData).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).setReg .x2 SP_INIT := by
  unfold initialState submission inputBuffers
  change (((((Riscv.initialMachine.writeBytesAsWords (dataBase verifyImage) verifyImage.data).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).setReg .x2 (dataBase verifyImage)) = _
  rw [dataBase_verify]; rfl

/-- The D180 Gamma select table is loaded at `SEL_BASE = dataBase verifyImage`; the inputs sit below it. -/
private theorem initialState_verify_sel (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    SelTableAt (initialState submission .verify (msg, pk, sig)) := by
  rw [initialState_verify_eq]
  refine SelTableAt.setReg ?_ _ _
  refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by simp [bytes, LAYOUT_SIG, S_BYTES, SEL_LO])
  refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by simp [bytes, LAYOUT_PK, SEL_LO])
  refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by simp [bytes, LAYOUT_MSG, SEL_LO])
  exact SelTableAt.of_writeBytesAsWords Riscv.initialMachine

private theorem initialState_verify_wotsZero (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (g : Nat) (hg : g < 2) :
    WotsDpZeroed g (initialState submission .verify (msg, pk, sig)) := by
  rw [initialState_verify_eq]
  intro a hlo hhi hal
  have hlo' : 0x40000 ≤ a.toNat := by
    unfold wotsGrpDpBase at hlo; split_ifs at hlo <;> omega
  have hhi' : a.toNat < 0x5d000 := by
    unfold wotsGrpEnd at hhi; split_ifs at hhi <;> omega
  rw [MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [getMem_writeBytesAsWords_ne]
    · rw [getMem_writeBytesAsWords_ne]
      · rw [getMem_writeBytesAsWords_ne]
        · rfl
        · intro j hj heq
          have hlen : d180GammaData.length = 2195 := d180GammaData_length
          rw [hlen] at hj
          have h1 := congrArg BitVec.toNat heq
          rw [sel_addr_toNat (8 * j) (by omega), SEL_LO] at h1
          omega
      · intro j hj heq
        simp only [bytes, List.length_map, List.length_range] at hj
        have h1 := congrArg BitVec.toNat heq
        rw [bv_ofNat_add, bv_ofNat_toNat_small (by simp [LAYOUT_MSG]; omega)] at h1
        simp [LAYOUT_MSG] at h1; omega
    · intro j hj heq
      simp only [bytes, List.length_map, List.length_range] at hj
      have h1 := congrArg BitVec.toNat heq
      rw [bv_ofNat_add, bv_ofNat_toNat_small (by simp [LAYOUT_PK]; omega)] at h1
      simp [LAYOUT_PK] at h1; omega
  · intro j hj heq
    simp only [bytes, List.length_map, List.length_range] at hj
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_add, bv_ofNat_toNat_small (by simp [LAYOUT_SIG, S_BYTES] at hj ⊢; omega)] at h1
    simp [LAYOUT_SIG, S_BYTES] at hj h1; omega

private theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      exact (ih _ (show ((b :: bs').drop 8).length < (b :: bs').length by simp) _ _).trans rfl

private theorem initialState_verify_pc (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    (initialState submission .verify (msg, pk, sig)).pc = 0x1000#64 := by
  rw [initialState_verify_eq]
  set s1 := Riscv.initialMachine.writeBytesAsWords SEL_BASE d180GammaData
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)
  set s3 := s2.writeBytesAsWords (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)
  set s4 := s3.writeBytesAsWords (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)
  change s4.pc = 0x1000#64
  rw [show s4.pc = s3.pc from pc_writeBytesAsWords s3 _ _,
      show s3.pc = s2.pc from pc_writeBytesAsWords s2 _ _,
      show s2.pc = s1.pc from pc_writeBytesAsWords s1 _ _,
      show s1.pc = Riscv.initialMachine.pc from pc_writeBytesAsWords _ _ _]
  rfl

private theorem initialState_verify_sp (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    (initialState submission .verify (msg, pk, sig)).getReg .x2 = SP_INIT := by
  rw [initialState_verify_eq, MachineState.getReg_setReg_eq (by decide)]

private theorem initialState_verify_sigBytes (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    SigBytesAt (initialState submission .verify (msg, pk, sig)) sig := by
  intro j hj
  rw [initialState_verify_eq]
  set baseSt := (((Riscv.initialMachine.writeBytesAsWords SEL_BASE d180GammaData).writeBytesAsWords
      (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)
  have h1 : (baseSt.setReg .x2 SP_INIT).getByte (BitVec.ofNat 64 (80 + j)) =
      baseSt.getByte (BitVec.ofNat 64 (80 + j)) := by
    unfold MachineState.getByte; rw [MachineState.getMem_setReg]
  rw [h1, show BitVec.ofNat 64 (80 + j) = BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 j by
    simp [LAYOUT_SIG, bv_ofNat_add]]
  exact getByte_writeBytesAsWords_bytes _ _ sig (by decide) (by decide) j hj

private theorem initialState_verify_pk (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (k : Nat) (hk : k < 2) :
    (initialState submission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) =
      pk.extractLsb' (64 * k) 64 := by
  rw [initialState_verify_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [← bv_ofNat_add]
    refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_PK) pk (by decide) (by decide) ?_ k (by omega)
    intro i hi
    exact getByte_writeBytesAsWords_bytes _ _ pk (by decide) (by decide) i hi
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_PK]; omega),
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG, S_BYTES] at hj ⊢; omega)] at h1
    simp [LAYOUT_PK, LAYOUT_SIG] at h1; omega

private theorem initialState_verify_msg (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (k : Nat) (hk : k < 4) :
    (initialState submission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) =
      msg.extractLsb' (64 * k) 64 := by
  rw [initialState_verify_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [getMem_writeBytesAsWords_ne]
    · rw [← bv_ofNat_add]
      refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_MSG) msg (by decide) (by decide) ?_ k (by omega)
      intro i hi
      exact getByte_writeBytesAsWords_bytes _ _ msg (by decide) (by decide) i hi
    · intro j hj
      simp only [bytes, List.length_map, List.length_range] at hj
      rw [bv_ofNat_add]
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_small (by simp [LAYOUT_MSG]; omega),
          bv_ofNat_toNat_small (by simp [LAYOUT_PK]; omega)] at h1
      simp [LAYOUT_MSG, LAYOUT_PK] at h1; omega
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_MSG]; omega),
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG, S_BYTES] at hj ⊢; omega)] at h1
    simp [LAYOUT_MSG, LAYOUT_SIG] at h1; omega

/-! ============================================================================
    SECTION 3: Symbolic Basic Blocks of `_start` (`[0..48)`, `[357..370)`)
    ============================================================================ -/

private def vrBlkPadChk  : List (BitVec 32) := (verifyTopCode.drop 3).take 1
private def vrBlkRIdx    : List (BitVec 32) := (verifyTopCode.drop 4).take 1
private def vrBlkHMsg    : List (BitVec 32) := (verifyTopCode.drop 6).take 20
private def vrBlkHMsgChk : List (BitVec 32) := (verifyTopCode.drop 28).take 1
private def vrBlkA38A    : List (BitVec 32) := (verifyTopCode.drop 29).take 2
private def vrBlkA38B    : List (BitVec 32) := (verifyTopCode.drop 32).take 6
private def vrBlkA38C    : List (BitVec 32) := (verifyTopCode.drop 38).take 4
private def vrBlkWdp0    : List (BitVec 32) := (verifyTopCode.drop 43).take 1
private def vrBlkWdp1    : List (BitVec 32) := (verifyTopCode.drop 45).take 1
private def vrBlkPk0     : List (BitVec 32) := (verifyTopCode.drop 357).take 4
private def vrBlkPk1     : List (BitVec 32) := (verifyTopCode.drop 361).take 3
private def vrBlkOk      : List (BitVec 32) := (verifyTopCode.drop 364).take 2
private def vrBlkFail    : List (BitVec 32) := (verifyTopCode.drop 367).take 2

shrincs_block vrSymPadChk  := symRun {} vrBlkPadChk  0x1000#64 8
shrincs_block vrSymRIdx    := symRun {} vrBlkRIdx    0x1000#64 8
shrincs_block vrSymHMsg    := symRun {} vrBlkHMsg    0x1000#64 28
shrincs_block vrSymHMsgChk := symRun {} vrBlkHMsgChk 0x1000#64 8
shrincs_block vrSymA38A    := symRun {} vrBlkA38A    0x1000#64 6
shrincs_block vrSymA38B    := symRun {} vrBlkA38B    0x1000#64 12
shrincs_block vrSymA38C    := symRun {} vrBlkA38C    0x1000#64 8
shrincs_block vrSymWdp0    := symRun {} vrBlkWdp0    0x1000#64 4
shrincs_block vrSymWdp1    := symRun {} vrBlkWdp1    0x1000#64 4
shrincs_block vrSymPk0     := symRun {} vrBlkPk0     0x1000#64 10
shrincs_block vrSymPk1     := symRun {} vrBlkPk1     0x1000#64 8
shrincs_block vrSymOk      := symRun {} vrBlkOk      0x1000#64 8
shrincs_block vrSymFail    := symRun {} vrBlkFail    0x1000#64 8

private theorem vrIndepPadChk  : allPcIndep vrBlkPadChk  = true := rfl
private theorem vrIndepRIdx    : allPcIndep vrBlkRIdx    = true := rfl
private theorem vrIndepHMsg    : allPcIndep vrBlkHMsg    = true := rfl
private theorem vrIndepHMsgChk : allPcIndep vrBlkHMsgChk = true := rfl
private theorem vrIndepA38A    : allPcIndep vrBlkA38A    = true := rfl
private theorem vrIndepA38B    : allPcIndep vrBlkA38B    = true := rfl
private theorem vrIndepA38C    : allPcIndep vrBlkA38C    = true := rfl
private theorem vrIndepWdp0    : allPcIndep vrBlkWdp0    = true := rfl
private theorem vrIndepWdp1    : allPcIndep vrBlkWdp1    = true := rfl
private theorem vrIndepPk0     : allPcIndep vrBlkPk0     = true := rfl
private theorem vrIndepPk1     : allPcIndep vrBlkPk1     = true := rfl
private theorem vrIndepOk      : allPcIndep vrBlkOk      = true := rfl
private theorem vrIndepFail    : allPcIndep vrBlkFail    = true := rfl

private theorem vrPresPadChk  : regFilePreserved [] vrSymPadChk.res.st.regs = true := rfl
private theorem vrPresRIdx    : regFilePreserved [.x10] vrSymRIdx.res.st.regs = true := rfl
private theorem vrPresHMsg    : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12] vrSymHMsg.res.st.regs = true := rfl
private theorem vrPresHMsgChk : regFilePreserved [] vrSymHMsgChk.res.st.regs = true := rfl
private theorem vrPresA38A    : regFilePreserved [.x10, .x30] vrSymA38A.res.st.regs = true := rfl
private theorem vrPresA38B    : regFilePreserved [.x7, .x28] vrSymA38B.res.st.regs = true := rfl
private theorem vrPresA38C    : regFilePreserved [.x10, .x15, .x16, .x28] vrSymA38C.res.st.regs = true := rfl
private theorem vrPresWdp0    : regFilePreserved [.x10] vrSymWdp0.res.st.regs = true := rfl
private theorem vrPresWdp1    : regFilePreserved [.x10] vrSymWdp1.res.st.regs = true := rfl
private theorem vrPresPk0     : regFilePreserved [.x5, .x6, .x7] vrSymPk0.res.st.regs = true := rfl
private theorem vrPresPk1     : regFilePreserved [.x5, .x7] vrSymPk1.res.st.regs = true := rfl

private theorem vrMemNilPadChk  : vrSymPadChk.res.st.mem  = [] := rfl
private theorem vrMemNilRIdx    : vrSymRIdx.res.st.mem    = [] := rfl
private theorem vrMemNilHMsgChk : vrSymHMsgChk.res.st.mem = [] := rfl
private theorem vrMemNilA38A    : vrSymA38A.res.st.mem    = [] := rfl
private theorem vrMemNilA38B    : vrSymA38B.res.st.mem    = [] := rfl
private theorem vrMemNilA38C    : vrSymA38C.res.st.mem    = [] := rfl
private theorem vrMemNilWdp0    : vrSymWdp0.res.st.mem    = [] := rfl
private theorem vrMemNilWdp1    : vrSymWdp1.res.st.mem    = [] := rfl
private theorem vrMemNilPk0     : vrSymPk0.res.st.mem     = [] := rfl
private theorem vrMemNilPk1     : vrSymPk1.res.st.mem     = [] := rfl

private theorem vrCallIT : ∀ s : MachineState, s.pc = TP 0 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 1)).setPC AutoLayout.VR_PC_init_tables) :=
  Steps.of_jal_ra_code codeAt_verifyTop 0 _ _ rfl rfl _ _ rfl (by decide)

private theorem vrCallDp : ∀ s : MachineState, s.pc = TP 1 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 2)).setPC AutoLayout.VR_PC_bgs_build_dp) :=
  Steps.of_jal_ra_code codeAt_verifyTop 1 _ _ rfl rfl _ _ rfl (by decide)

private theorem vrCallUs : ∀ s : MachineState, s.pc = TP 2 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 3)).setPC AutoLayout.VR_PC_unpack_sig) :=
  Steps.of_jal_ra_code codeAt_verifyTop 2 _ _ rfl rfl _ _ rfl (by decide)

private theorem vrCallRsn : ∀ s : MachineState, s.pc = TP 5 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 6)).setPC AutoLayout.VR_PC_read_sig_node) :=
  Steps.of_jal_ra_code codeAt_verifyTop 5 _ _ rfl rfl _ _ rfl (by decide)

private theorem vrCallChk : ∀ s : MachineState, s.pc = TP 27 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 28)).setPC AutoLayout.VR_PC_bgs_check_hmsg) :=
  Steps.of_jal_ra_code codeAt_verifyTop 27 _ _ rfl rfl _ _ rfl (by decide)

private theorem vrCallRsn38 : ∀ s : MachineState, s.pc = TP 31 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 32)).setPC AutoLayout.VR_PC_read_sig_node) :=
  Steps.of_jal_ra_code codeAt_verifyTop 31 _ _ rfl rfl _ _ rfl (by decide)

private theorem vrCallWsn38 : ∀ s : MachineState, s.pc = TP 42 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 43)).setPC AutoLayout.VR_PC_write_sig_node) :=
  Steps.of_jal_ra_code codeAt_verifyTop 42 _ _ rfl rfl _ _ rfl (by decide)

private theorem vrCallWdp0 : ∀ s : MachineState, s.pc = TP 44 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 45)).setPC AutoLayout.VR_PC_wots_build_dp) :=
  Steps.of_jal_ra_code codeAt_verifyTop 44 _ _ rfl rfl _ _ rfl (by decide)

private theorem vrCallWdp1 : ∀ s : MachineState, s.pc = TP 46 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 47)).setPC AutoLayout.VR_PC_wots_build_dp) :=
  Steps.of_jal_ra_code codeAt_verifyTop 46 _ _ rfl rfl _ _ rfl (by decide)

private theorem vrCallEr : ∀ s : MachineState, s.pc = TP 47 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 48)).setPC AutoLayout.VR_PC_bgs_extract_ranks) :=
  Steps.of_jal_ra_code codeAt_verifyTop 47 _ _ rfl rfl _ _ rfl (by decide)

/-! ============================================================================
    SECTION 4: `ver_fail` (words `367..369`)
    ============================================================================ -/

private theorem ver_fail_eq : AutoLayout.VR_PC_ver_fail = TP 367 := by decide

private theorem verFail_steps (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_ver_fail) :
    ∃ t : MachineState, Steps verifyImage s 2 2 t ∧
      fetch verifyImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 1#64 := by
  have hsub : CodeAt verifyImage (TP 367) vrBlkFail :=
    CodeAt.sub codeAt_verifyTop 367 2 (by rw [verifyTopCode_len]; decide)
  have hpc' : s.pc = TP 367 := hpc.trans ver_fail_eq
  have hst : Steps verifyImage s 2 2 _ := symRun_reloc vrSymFail vrIndepFail hsub s hpc' trivial
  set t := vrSymFail.res.st.toState s (vrSymFail.res.pc.eval s + (TP 367 - 0x1000#64)) with ht
  have htpc : t.pc = TP 369 := by
    simp only [ht, SymState.toState_pc, vrSymFail.res, E.eval] <;> decide
  refine ⟨t, hst, ?_, ?_, ?_⟩
  · rw [top_fetch_eq 369 _ rfl t htpc, decode_ecall]
  · simp [ht, vrSymFail.res, RegFile.get, E.eval]
  · simp [ht, vrSymFail.res, RegFile.get, E.eval]

private theorem verFail_simRun (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_ver_fail) :
    SimRun verifyImage s (pure (none : Option Unit)) 2
      (fun t res c => HaltOut t res ∧ res = none ∧ c = ⟨2, 2, 0, 0⟩) := by
  obtain ⟨t, hst, hf, hx5, hx10⟩ := verFail_steps s hpc
  refine (SimRun.of_steps_val (none : Option Unit) hst).conseq le_rfl ?_
  rintro u res c ⟨rfl, rfl, rfl⟩ _
  exact ⟨⟨hf, hx5, by simp [hx10]⟩, rfl, rfl⟩

/-! ============================================================================
    SECTION 4b: Early `auth[3][8]` (`NARR[180]`) carry reconstruction (`[29..43)`)
    ============================================================================ -/

private theorem bv_ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem auth38Splice_arith (w : Node) (carry : Nat)
    (hw : InHMsgCarried w) (hc : carry < HMSG_CARRY_T) :
    let lo0 := w.toNat % 2 ^ 64
    let lo1_part := (w.toNat % 2 ^ HMSG_CARRY_RAW_BITS) / 2 ^ 64
    let sq := w.toNat / 2 ^ HMSG_CARRY_RAW_BITS
    let q := carry + HMSG_CARRY_T * sq
    q < 2 ^ 64 ∧
    (q < HMSG_CARRY_MAX_Q →
      ∃ a38 : Node, auth38Reconstruct w carry = some a38 ∧
        BitVec.ofNat 64 lo0 = nodeLo0 a38 ∧
        nodeLo1 a38 = BitVec.ofNat 64 lo1_part ||| (BitVec.ofNat 64 q <<< 42) ∧
        nodeHiBit a38 = 0) ∧
    (¬ q < HMSG_CARRY_MAX_Q → auth38Reconstruct w carry = none) := by
  dsimp only
  set lo0 := w.toNat % 2 ^ 64
  set lo1_part := (w.toNat % 2 ^ HMSG_CARRY_RAW_BITS) / 2 ^ 64
  set sq := w.toNat / 2 ^ HMSG_CARRY_RAW_BITS
  set q := carry + HMSG_CARRY_T * sq
  have hsq_lt : sq < HMSG_CARRY_SQ_RADIX := hi_lt_of_inHMsgCarried hw
  have hq_lt64 : q < 2 ^ 64 := by
    have h1 : HMSG_CARRY_T * sq < HMSG_CARRY_T * HMSG_CARRY_SQ_RADIX :=
      Nat.mul_lt_mul_of_pos_left hsq_lt hmsgCarryT_pos
    have h2 : HMSG_CARRY_T * HMSG_CARRY_SQ_RADIX = 2214378 := by decide
    have h3 : HMSG_CARRY_T = 82014 := rfl
    omega
  refine ⟨hq_lt64, fun hq => ?_, fun hq => by unfold auth38Reconstruct; dsimp only; exact if_neg hq⟩
  set lo := w.toNat % 2 ^ HMSG_CARRY_RAW_BITS
  set v := lo + q * 2 ^ HMSG_CARRY_RAW_BITS
  have hmq : HMSG_CARRY_MAX_Q * 2 ^ HMSG_CARRY_RAW_BITS = MERKLE_RADIX := hmsgCarryMaxQ_mul
  have hlo_lt : lo < 2 ^ HMSG_CARRY_RAW_BITS := Nat.mod_lt _ (by decide)
  have hval_lt : v < MERKLE_RADIX := by
    rw [← hmq]
    have h3 : q * 2 ^ HMSG_CARRY_RAW_BITS + 2 ^ HMSG_CARRY_RAW_BITS ≤
        HMSG_CARRY_MAX_Q * 2 ^ HMSG_CARRY_RAW_BITS := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
    omega
  have hv_lt128 : v < 2 ^ 128 := lt_trans hval_lt (by unfold MERKLE_RADIX; norm_num)
  have hv_lt129 : v < 2 ^ 129 := lt_trans hv_lt128 (by norm_num)
  have hpow : 2 ^ HMSG_CARRY_RAW_BITS = 2 ^ 64 * 2 ^ 42 := by decide
  refine ⟨BitVec.ofNat 129 v, ?_, ?_, ?_, ?_⟩
  · unfold auth38Reconstruct; dsimp only; exact if_pos hq
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt129]
    have hv_mod : v % 2 ^ 64 = lo % 2 ^ 64 := by
      show (lo + q * 2 ^ HMSG_CARRY_RAW_BITS) % 2 ^ 64 = lo % 2 ^ 64
      rw [hpow, show q * (2 ^ 64 * 2 ^ 42) = 2 ^ 64 * (q * 2 ^ 42) by ring, Nat.add_mul_mod_self_left]
    have hlo_mod : lo % 2 ^ 64 = lo0 := by
      show (w.toNat % 2 ^ HMSG_CARRY_RAW_BITS) % 2 ^ 64 = w.toNat % 2 ^ 64
      rw [hpow, Nat.mod_mul_right_mod]
    rw [hv_mod, hlo_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt129]
    have hlo1_raw : lo1_part < 2 ^ 42 := by
      have h1 : lo < 2 ^ 64 * 2 ^ 42 := by rw [← hpow]; exact hlo_lt
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [Nat.mul_comm]; exact h1)
    have hlo1_lt : (BitVec.ofNat 64 lo1_part).toNat < 2 ^ 42 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hlo1_raw (by decide))]; exact hlo1_raw
    have hq_lt22 : q < 2 ^ 22 := lt_of_lt_of_le hq (by decide)
    rw [bv_or_shl_toNat _ _ 42 (by decide) hlo1_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_trans hlo1_raw (by decide)), Nat.mod_eq_of_lt hq_lt64]
    have hv_div : v / 2 ^ 64 = lo1_part + q * 2 ^ 42 := by
      show (lo + q * 2 ^ HMSG_CARRY_RAW_BITS) / 2 ^ 64 = lo1_part + q * 2 ^ 42
      rw [hpow, show q * (2 ^ 64 * 2 ^ 42) = (q * 2 ^ 42) * 2 ^ 64 by ring,
        Nat.add_mul_div_right _ _ (by decide)]
    have hsum_lt : lo1_part + q * 2 ^ 42 < 2 ^ 64 := by
      have : q * 2 ^ 42 + 2 ^ 42 ≤ 2 ^ 22 * 2 ^ 42 := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq_lt22
      have h2 : 2 ^ 22 * 2 ^ 42 = 2 ^ 64 := by decide
      omega
    rw [hv_div, Nat.mod_eq_of_lt hsum_lt, show 64 - 42 = 22 from rfl, Nat.mod_eq_of_lt hq_lt22]
  · unfold nodeHiBit nodeHi
    rw [BitVec.getLsbD_ofNat]
    simp only [show (128 : Nat) < 129 by decide, decide_true, Bool.true_and, Nat.testBit_lt_two_pow hv_lt128]; rfl

private def auth38SpliceClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x14, .x15, .x16, .x28, .x30]

private theorem auth38Splice_spec (w : Node) (carry : Nat)
    (hw : InHMsgCarried w) (hc : carry < HMSG_CARRY_T) (s : MachineState)
    (hpc : s.pc = TP 29)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 carry)
    (hnav : NarrAtVer s 180 w) :
    match auth38Reconstruct w carry with
    | none =>
      ∃ t, Steps verifyImage s 16 19 t ∧ t.pc = AutoLayout.VR_PC_ver_fail ∧
        RegsPreserved auth38SpliceClob s t ∧ (∀ a, t.getMem a = s.getMem a)
    | some a38 =>
      ∃ t, Steps verifyImage s 28 31 t ∧ t.pc = TP 43 ∧
        NarrAt t 180 a38 ∧
        RegsPreserved auth38SpliceClob s t ∧
        (∀ a : Word, a ≠ narrW 180 0 → a ≠ narrW 180 8 → a ≠ narrW 180 16 → t.getMem a = s.getMem a) := by
  have hsubA : CodeAt verifyImage (TP 29) vrBlkA38A :=
    CodeAt.sub codeAt_verifyTop 29 2 (by rw [verifyTopCode_len]; decide)
  have hsubB : CodeAt verifyImage (TP 32) vrBlkA38B :=
    CodeAt.sub codeAt_verifyTop 32 6 (by rw [verifyTopCode_len]; decide)
  have hsubC : CodeAt verifyImage (TP 38) vrBlkA38C :=
    CodeAt.sub codeAt_verifyTop 38 4 (by rw [verifyTopCode_len]; decide)
  have hcl : narrCarryLayer 180 = none := by decide
  unfold NarrAtVer at hnav; rw [hcl] at hnav; simp only [↓reduceIte] at hnav
  obtain ⟨hm0, hm8, hm16⟩ := hnav
  -- [29..30] t5 = a1 (carry), a0 = 180
  have hstA : Steps verifyImage s 2 2 _ := symRun_reloc vrSymA38A vrIndepA38A hsubA s hpc trivial
  set s1 := vrSymA38A.res.st.toState s (vrSymA38A.res.pc.eval s + (TP 29 - 0x1000#64)) with hs1d
  have hpc1 : s1.pc = TP 31 := by simp only [hs1d, SymState.toState_pc, vrSymA38A.res, E.eval]; decide
  have hrA : RegsPreserved [.x10, .x30] s s1 := SymState.regsPreserved vrPresA38A s _
  have hmA : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilA38A s _
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 180 := by
    simp only [hs1d, SymState.toState_getReg, vrSymA38A.res, RegFile.get, E.eval, BinOp.eval]
  have hs1_30 : s1.getReg .x30 = BitVec.ofNat 64 carry := by
    simp only [hs1d, SymState.toState_getReg, vrSymA38A.res, RegFile.get, E.eval, BinOp.eval, h11, BitVec.add_zero]
  -- [31] call read_sig_node
  have hstJ1 := vrCallRsn38 s1 hpc1
  set s2 := (s1.setReg .x1 (TP 32)).setPC AutoLayout.VR_PC_read_sig_node with hs2d
  have hrJ1 : RegsPreserved [.x1] s1 s2 := regs_jal s1 _ _
  have hm2s : ∀ a, s2.getMem a = s.getMem a := fun a => (memEq_jal s1 _ _ a).trans (hmA a)
  obtain ⟨s3, hstRsn, hpc3, hs3_14, hs3_15, hs3_16, hmRsn, hrRsn⟩ :=
    readSigNode_spec codeAt_readSigNode_verify s2 rfl 180 (by decide)
      ((hrJ1 .x10 (by decide)).trans hs1_10)
  have hpc3' : s3.pc = TP 32 := by rw [hpc3, jal_ra s1 _ _]; decide
  have hm3s : ∀ a, s3.getMem a = s.getMem a := fun a => (hmRsn a).trans (hm2s a)
  have hs3_14' : s3.getReg .x14 = BitVec.ofNat 64 (w.toNat % 2 ^ 64) := by rw [hs3_14, hm2s, hm0]
  have hs3_15' : s3.getReg .x15 = BitVec.ofNat 64 ((w.toNat % 2 ^ HMSG_CARRY_RAW_BITS) / 2 ^ 64) := by
    rw [hs3_15, hm2s, hm8]
  have hs3_16' : s3.getReg .x16 = BitVec.ofNat 64 (w.toNat / 2 ^ HMSG_CARRY_RAW_BITS) := by
    rw [hs3_16, hm2s, hm16]
  have hs3_30 : s3.getReg .x30 = BitVec.ofNat 64 carry :=
    (hrRsn .x30 (by decide)).trans ((hrJ1 .x30 (by decide)).trans hs1_30)
  -- [32..37] t3 = 82014 * a6 + t5; t2 = 2162688; bgeu t3, t2, ver_fail
  have hstB : Steps verifyImage s3 6 9 _ := symRun_reloc vrSymA38B vrIndepA38B hsubB s3 hpc3' trivial
  set s4 := vrSymA38B.res.st.toState s3 (vrSymA38B.res.pc.eval s3 + (TP 32 - 0x1000#64)) with hs4d
  have hrB : RegsPreserved [.x7, .x28] s3 s4 := SymState.regsPreserved vrPresA38B s3 _
  have hmB : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil vrMemNilA38B s3 _
  have hm4s : ∀ a, s4.getMem a = s.getMem a := fun a => (hmB a).trans (hm3s a)
  have hr_s_s4 : RegsPreserved auth38SpliceClob s s4 := by
    refine RegsPreserved.trans_same ?_ (hrB.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hrRsn.mono (by decide))
    exact RegsPreserved.trans_same (hrA.mono (by decide)) (hrJ1.mono (by decide))
  obtain ⟨hq_lt64, hSome, hNone⟩ := auth38Splice_arith w carry hw hc
  set sq := w.toNat / 2 ^ HMSG_CARRY_RAW_BITS
  set q := carry + HMSG_CARRY_T * sq
  have hT_const : (82014#64 : Word) = BitVec.ofNat 64 HMSG_CARRY_T := by decide
  have hMax_const : (2162688#64 : Word) = BitVec.ofNat 64 HMSG_CARRY_MAX_Q := by decide
  have hT_mul : (82014#64 : Word) * BitVec.ofNat 64 sq + BitVec.ofNat 64 carry =
      BitVec.ofNat 64 q := by
    rw [hT_const]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, q]
    have hTlt : HMSG_CARRY_T < 2 ^ 64 := by decide
    have hsqlt : sq < 2 ^ 64 := lt_trans (hi_lt_of_inHMsgCarried hw) (by decide)
    have hclt : carry < 2 ^ 64 := lt_trans hc hTlt
    rw [Nat.mod_eq_of_lt hTlt, Nat.mod_eq_of_lt hsqlt, Nat.mod_eq_of_lt hclt]
    have hm_lt : HMSG_CARRY_T * sq < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hm_lt, Nat.add_comm]
  have hmax_lt64 : HMSG_CARRY_MAX_Q < 2 ^ 64 := by decide
  have hs4_28 : s4.getReg .x28 = BitVec.ofNat 64 q := by
    simp only [hs4d, SymState.toState_getReg, vrSymA38B.res, RegFile.get, E.eval, BinOp.eval,
      hs3_16', hs3_30]
    exact hT_mul
  have hcmp : (BitVec.ofNat 64 q).ult (BitVec.ofNat 64 HMSG_CARRY_MAX_Q) = decide (q < HMSG_CARRY_MAX_Q) :=
    bv_ult_ofNat hq_lt64 hmax_lt64
  have hst_to_s4 : Steps verifyImage s 16 19 s4 :=
    Steps.of_eq (((hstA.trans hstJ1).trans hstRsn).trans hstB) rfl rfl
  by_cases hq : q < HMSG_CARRY_MAX_Q
  · obtain ⟨a38, hrec, hlo0, hlo1, hhi0⟩ := hSome hq
    rw [hrec]
    have hpc4 : s4.pc = TP 38 := by
      simp only [hs4d, SymState.toState_pc, vrSymA38B.res, E.eval, CmpOp.eval, BinOp.eval,
        hs3_16', hs3_30, hT_mul, hMax_const, hcmp, hq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, TP]
      decide
    -- [38..41] slli t3, t3, 42; or a5, a5, t3; a6 = 0; a0 = 180
    have hstC : Steps verifyImage s4 4 4 _ := symRun_reloc vrSymA38C vrIndepA38C hsubC s4 hpc4 trivial
    set s5 := vrSymA38C.res.st.toState s4 (vrSymA38C.res.pc.eval s4 + (TP 38 - 0x1000#64)) with hs5d
    have hpc5 : s5.pc = TP 42 := by simp only [hs5d, SymState.toState_pc, vrSymA38C.res, E.eval]; decide
    have hrC : RegsPreserved [.x10, .x15, .x16, .x28] s4 s5 := SymState.regsPreserved vrPresA38C s4 _
    have hmC : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil vrMemNilA38C s4 _
    have hm5s : ∀ a, s5.getMem a = s.getMem a := fun a => (hmC a).trans (hm4s a)
    have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 180 := by
      simp only [hs5d, SymState.toState_getReg, vrSymA38C.res, RegFile.get, E.eval, BinOp.eval]
    have hs5_14 : s5.getReg .x14 = nodeLo0 a38 := by
      rw [hrC .x14 (by decide), hrB .x14 (by decide), hs3_14', hlo0]
    have hs5_15 : s5.getReg .x15 = nodeLo1 a38 := by
      simp only [hs5d, SymState.toState_getReg, vrSymA38C.res, RegFile.get, E.eval, BinOp.eval,
        hrB .x15 (by decide), hs3_15', hs4_28]
      exact hlo1.symm
    have hs5_16 : s5.getReg .x16 = BitVec.ofNat 64 (nodeHiBit a38) := by
      simp only [hs5d, SymState.toState_getReg, vrSymA38C.res, RegFile.get, E.eval, BinOp.eval, hhi0]
    -- [42] call write_sig_node
    have hstJ2 := vrCallWsn38 s5 hpc5
    set s6 := (s5.setReg .x1 (TP 43)).setPC AutoLayout.VR_PC_write_sig_node with hs6d
    have hm6s : ∀ a, s6.getMem a = s.getMem a := fun a => (memEq_jal s5 _ _ a).trans (hm5s a)
    obtain ⟨s7, hstWsn, hpc7, h7m0, h7m8, h7m16, h7mEq, hrWsn⟩ :=
      writeSigNode_spec codeAt_writeSigNode_verify s6 rfl 180 (by decide)
        ((jal_getReg s5 _ _ .x10 (by decide)).trans hs5_10)
    have hpc7' : s7.pc = TP 43 := by rw [hpc7, jal_ra s5 _ _]; decide
    have h7narr : NarrAt s7 180 a38 :=
      ⟨by rw [h7m0, jal_getReg s5 _ _ .x14 (by decide), hs5_14],
       by rw [h7m8, jal_getReg s5 _ _ .x15 (by decide), hs5_15],
       by rw [h7m16, jal_getReg s5 _ _ .x16 (by decide), hs5_16]⟩
    have hr_s_s7 : RegsPreserved auth38SpliceClob s s7 := by
      refine RegsPreserved.trans_same ?_ (hrWsn.mono (by decide))
      refine RegsPreserved.trans_same (RegsPreserved.trans_same hr_s_s4 (hrC.mono (by decide))) ?_
      exact (regs_jal s5 _ _).mono (by decide)
    exact ⟨s7, Steps.of_eq (((hst_to_s4.trans hstC).trans hstJ2).trans hstWsn) rfl rfl,
      hpc7', h7narr, hr_s_s7, fun a h0 h8 h16 => (h7mEq a h0 h8 h16).trans (hm6s a)⟩
  · rw [hNone hq]
    have hpc4 : s4.pc = AutoLayout.VR_PC_ver_fail := by
      simp only [hs4d, SymState.toState_pc, vrSymA38B.res, E.eval, CmpOp.eval, BinOp.eval,
        hs3_16', hs3_30, hT_mul, hMax_const, hcmp, hq, decide_false, Bool.not_false, ↓reduceIte, TP]
      decide
    exact ⟨s4, hst_to_s4, hpc4, hr_s_s4, hm4s⟩

/-! ============================================================================
    SECTION 5: Final PK Check (words `357..366`)
    ============================================================================ -/

private theorem verify_phase_pk (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (htRes : Option (BitVec 256)) (s : MachineState)
    (hinp : InputsIntact s₀ s)
    (hmatch : match htRes with
      | none => s.pc = AutoLayout.VR_PC_ver_fail
      | some topRoot => s.pc = TP 357 ∧ HoutAt s topRoot) :
    SimRun verifyImage s
      (match htRes with
       | none => pure none
       | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none) 9
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles ≤ 9) := by
  have hsubPk0 : CodeAt verifyImage (TP 357) vrBlkPk0 :=
    CodeAt.sub codeAt_verifyTop 357 4 (by rw [verifyTopCode_len]; decide)
  have hsubPk1 : CodeAt verifyImage (TP 361) vrBlkPk1 :=
    CodeAt.sub codeAt_verifyTop 361 3 (by rw [verifyTopCode_len]; decide)
  have hsubOk : CodeAt verifyImage (TP 364) vrBlkOk :=
    CodeAt.sub codeAt_verifyTop 364 2 (by rw [verifyTopCode_len]; decide)
  have hpk0 : s.getMem 32#64 = pk.extractLsb' 0 64 := by
    rw [hinp 32#64 (by decide)]; simpa [LAYOUT_PK] using hpk₀ 0 (by decide)
  have hpk1 : s.getMem 40#64 = pk.extractLsb' 64 64 := by
    rw [hinp 40#64 (by decide)]; simpa [LAYOUT_PK] using hpk₀ 1 (by decide)
  cases htRes with
  | none =>
    refine (verFail_simRun s hmatch).conseq (by omega) ?_
    rintro t res c ⟨hh, rfl, rfl⟩ _
    exact ⟨hh, by simp⟩
  | some topRoot =>
    obtain ⟨hpc, hH0, hH8, _, _⟩ := hmatch
    have hh0 : s.getMem 4608#64 = topRoot.extractLsb' 0 64 := by
      rw [show (4608#64 : Word) = ADDR_HOUT by decide]; exact hH0
    have hh8 : s.getMem 4616#64 = topRoot.extractLsb' 64 64 := by
      rw [show (4616#64 : Word) = ADDR_HOUT + 8#64 by decide]; exact hH8
    have hstPk0 : Steps verifyImage s 4 4 _ := symRun_reloc vrSymPk0 vrIndepPk0 hsubPk0 s hpc trivial
    set s1 := vrSymPk0.res.st.toState s (vrSymPk0.res.pc.eval s + (TP 357 - 0x1000#64)) with hs1_def
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilPk0 s _
    have hs1_6 : s1.getReg .x6 = 0x1000#64 := by simp [hs1_def, vrSymPk0.res, RegFile.get, E.eval]
    have hpk1' : s1.getMem 40#64 = pk.extractLsb' 64 64 := by rw [hmem1, hpk1]
    have hh8' : s1.getMem 4616#64 = topRoot.extractLsb' 64 64 := by rw [hmem1, hh8]
    have ha520 : (4096#64 : Word) + 520#64 = 4616#64 := by decide
    have ha40 : (0#64 : Word) + 40#64 = 40#64 := by decide
    by_cases hlo0 : topRoot.extractLsb' 0 64 = pk.extractLsb' 0 64
    · have hpc1 : s1.pc = TP 361 := by
        simp only [hs1_def, SymState.toState_pc, vrSymPk0.res, E.eval, CmpOp.eval, BinOp.eval, hh0, hpk0, hlo0,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          <;> decide
      have hoblPk1 : vrSymPk1.res.obligs s1 := by
        simp only [Result.obligs, vrSymPk1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1_6]
        decide
      have hstPk1 : Steps verifyImage s1 3 3 _ := symRun_reloc vrSymPk1 vrIndepPk1 hsubPk1 s1 hpc1 hoblPk1
      set s2 := vrSymPk1.res.st.toState s1 (vrSymPk1.res.pc.eval s1 + (TP 361 - 0x1000#64)) with hs2_def
      by_cases hlo1 : topRoot.extractLsb' 64 64 = pk.extractLsb' 64 64
      · have hpk_eq : pkRootOf topRoot = pk := (pkRootOf_eq_iff topRoot pk).mpr ⟨hlo0, hlo1⟩
        simp only [hpk_eq, ↓reduceIte]
        have hpc2 : s2.pc = TP 364 := by
          simp only [hs2_def, SymState.toState_pc, vrSymPk1.res, E.eval, CmpOp.eval, BinOp.eval, hs1_6,
            ha520, hh8', hpk1', hlo1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            <;> decide
        have hstOk : Steps verifyImage s2 2 2 _ := symRun_reloc vrSymOk vrIndepOk hsubOk s2 hpc2 trivial
        set s3 := vrSymOk.res.st.toState s2 (vrSymOk.res.pc.eval s2 + (TP 364 - 0x1000#64)) with hs3_def
        have hpc3 : s3.pc = TP 366 := by
          simp only [hs3_def, SymState.toState_pc, vrSymOk.res, E.eval] <;> decide
        have hOkSteps : Steps verifyImage s 9 9 s3 :=
          Steps.of_eq ((hstPk0.trans hstPk1).trans hstOk) rfl rfl
        refine (SimRun.of_steps_val (some ()) hOkSteps).conseq le_rfl ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        refine ⟨⟨by rw [top_fetch_eq 366 _ rfl s3 hpc3, decode_ecall],
          by simp [hs3_def, vrSymOk.res, RegFile.get, E.eval],
          by simp [hs3_def, vrSymOk.res, RegFile.get, E.eval]⟩, by simp⟩
      · have hpk_ne : pkRootOf topRoot ≠ pk := fun h => hlo1 ((pkRootOf_eq_iff topRoot pk).mp h).2
        simp only [hpk_ne, ↓reduceIte]
        have hpc2 : s2.pc = AutoLayout.VR_PC_ver_fail := by
          simp only [hs2_def, SymState.toState_pc, vrSymPk1.res, E.eval, CmpOp.eval, BinOp.eval, hs1_6,
            ha520, hh8', hpk1', bne_iff_ne.mpr hlo1, ↓reduceIte]
            <;> decide
        have hP01 : Steps verifyImage s 7 7 s2 := Steps.of_eq (hstPk0.trans hstPk1) rfl rfl
        refine (SimRun.steps_then hP01 (verFail_simRun s2 hpc2)).conseq (by omega) ?_
        rintro t res c ⟨c', ⟨hh, rfl, rfl⟩, _, rfl⟩ _
        exact ⟨hh, by simp [ExecCost.add]⟩
    · have hpk_ne : pkRootOf topRoot ≠ pk := fun h => hlo0 ((pkRootOf_eq_iff topRoot pk).mp h).1
      simp only [hpk_ne, ↓reduceIte]
      have hpc1 : s1.pc = AutoLayout.VR_PC_ver_fail := by
        simp only [hs1_def, SymState.toState_pc, vrSymPk0.res, E.eval, CmpOp.eval, BinOp.eval, hh0, hpk0,
          bne_iff_ne.mpr hlo0, ↓reduceIte]
          <;> decide
      refine (SimRun.steps_then hstPk0 (verFail_simRun s1 hpc1)).conseq (by omega) ?_
      rintro t res c ⟨c', ⟨hh, rfl, rfl⟩, _, rfl⟩ _
      exact ⟨hh, by simp [ExecCost.add]⟩

/-! ============================================================================
    SECTION 6: BGS FTS (`[48..270)`) + HT loop (`[270..357)`) + PK check
    ============================================================================ -/

private theorem htSafe_bgs : HtSafe verBgsFtsMem := by unfold HtSafe verBgsFtsMem; decide

private theorem verify_tail (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (p' : ParsedSig) (hauth0 : Auth0Carried p') (hctrs : ∀ l : Fin D_LAYERS, p'.ctrsHt l < 2 ^ 24)
    (ans : BitVec 256) (gd : GoodDigest) (carryMsg : Nat)
    (hdec : decodeHMsgCarry ans = some (gd, carryMsg))
    (s : MachineState) (hpc : s.pc = TP 48) (hsp : s.getReg .x2 = SP_INIT)
    (hpos : s.getMem ADDR_POS = BitVec.ofNat 64 gd.pos.toNat)
    (hd1 : s.getMem (ADDR_DIG + 8#64) = hMsgW1 ans)
    (hinv : HtInv p' s) (hccap : CCapTableAt s) (hdp : BgsDpTableAt s)
    (hranks : RanksAt ans s) (hinp : InputsIntact s₀ s) :
    SimRun verifyImage s
      (do
        let children ← bgsVerifyFtsM gd (bgsNodesOf p')
        let topRes ← verifyHtLoop7 p' D_LAYERS gd.pos.toNat children -- Tail7
        match topRes with
        | none => pure none
        | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none)
      105000
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles ≤ 443000) := by
  have hnbgs : NarrBgsAt s p' := fun i hi => by
    have hnc : narrCarryLayer i = none := by
      unfold narrCarryLayer
      by_cases h141 : i < 141
      · rw [if_pos h141]
      · rw [if_neg h141]; have : i = 141 ∨ i = 142 ∨ i = 143 := by omega
        rcases this with rfl | rfl | rfl <;> decide
    have h1 := hinv.1 i (by unfold N_NARR; omega) (fun l' hl' => by omega)
    unfold NarrAtVerPost38 at h1
    rw [if_neg (by omega)] at h1
    unfold NarrAtVer at h1
    rw [hnc, if_neg (by omega)] at h1
    exact h1
  have hfts := verBgsFts_spec ans gd carryMsg hdec p' s hpc hpos hd1 hnbgs hccap hdp hranks
  have hframe_ht : ∀ rng ∈ verHtMem SP_INIT, 0x1000 ≤ rng.1 := by
    unfold verHtMem SP_INIT; decide
  have hframe_bgs : ∀ rng ∈ verBgsFtsMem, 0x1000 ≤ rng.1 := by
    unfold verBgsFtsMem; decide
  obtain ⟨hmS, hmC⟩ := bgsFtsMax_eq
  obtain ⟨hhS, hhC⟩ := htLoopMax_four
  refine (SimRun.bind hfts (m₂ := 1 + htLoopMaxSteps 4 0 + 9)
    (P₂ := fun _ _ _ t o c => HaltOut t o ∧ c.cycles ≤ 1 + htLoopMaxCycles 4 0 + 9)
    (fun s1 ch c1 ⟨hpc1, hC1, hx4, hrg1, hm1, _, _⟩ _ => by
      have hinv1 : HtInv p' s1 := hinv.of_memEqOutside hm1 htSafe_bgs
      have hinp1 : InputsIntact s₀ s1 := hinp.of_memEqOutside hm1 hframe_bgs
      have hsp1 : s1.getReg .x2 = SP_INIT := by
        rw [hrg1 .x2 (by unfold verBgsLayerClob; decide), hsp]
      have hht := verHt_spec p' hauth0 SP_INIT spWotsUnrankOk_init hctrs gd.pos.toNat ch s1 gd.pos.isLt
        hpc1 hsp1 hx4 hC1 hinv1
      exact (SimRun.bind hht (m₂ := 9) (P₂ := fun _ _ _ t o c => HaltOut t o ∧ c.cycles ≤ 9)
        (fun s2 res c2 ⟨hm2, _, _, _, hmatch⟩ _ =>
          verify_phase_pk s₀ pk hpk₀ res s2 (hinp1.of_memEqOutside hm2 hframe_ht) hmatch)).conseq
        le_rfl (by
          rintro t o c ⟨s2, res, c2, c3, ⟨_, _, _, hcy2, _⟩, _, ⟨hh, hcy3⟩, _, rfl⟩ _
          exact ⟨hh, by simp only [ExecCost.add]; omega⟩))).conseq
    (by omega) ?_
  rintro t o c ⟨s1, ch, c1, c2, ⟨_, _, _, _, _, _, hcy1⟩, _, ⟨hh, hcy2⟩, _, rfl⟩ _
  exact ⟨hh, by simp only [ExecCost.add]; omega⟩

/-! ============================================================================
    SECTION 7: `check_hmsg`, `auth[3][8]` splice, `wots_build_dp 0/1`, `extract_ranks` (`[27..48)`)
    ============================================================================ -/

private theorem htSafe_bch : HtSafe bgsCheckHMsgMem := by unfold HtSafe bgsCheckHMsgMem; decide
private theorem htSafe_er  : HtSafe bgsExtractRanksMem := by unfold HtSafe bgsExtractRanksMem; decide

private theorem wotsBuildDpMem_aligned (g : Nat) (hg : g < 2) :
    ∀ rng ∈ wotsBuildDpMem g SP_INIT, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
  interval_cases g <;> (unfold wotsBuildDpMem wotsGrpDpBase wotsGrpEnd SP_INIT SEL_BASE; decide)

private theorem verify_wotsDp_and_ranks (s₀ : MachineState) (p' : ParsedSig) (mAns : BitVec 256) (gd : GoodDigest)
    (s8 : MachineState) (hpc8 : s8.pc = TP 43) (hsp8 : s8.getReg .x2 = SP_INIT)
    (hpos8 : s8.getMem ADDR_POS = BitVec.ofNat 64 gd.pos.toNat) (hdig8 : DigValid mAns s8)
    (hnarr8 : NarrSigFrom 0 s8 p') (hpar8 : HtParamsTableAt s8) (hctr8 : CtrsHtAt p' s8)
    (hwz0_8 : WotsDpZeroed 0 s8) (hwz1_8 : WotsDpZeroed 1 s8)
    (hccap8 : CCapTableAt s8) (hdp8 : BgsDpTableAt s8) (hsel8 : SelTableAt s8) (hinp8 : InputsIntact s₀ s8) :
    ∃ (kWR cWR : Nat) (s9 : MachineState),
      kWR ≤ 72400 ∧ cWR ≤ 77800 ∧
      Steps verifyImage s8 kWR cWR s9 ∧
      s9.pc = TP 48 ∧ s9.getReg .x2 = SP_INIT ∧
      s9.getMem ADDR_POS = BitVec.ofNat 64 gd.pos.toNat ∧
      s9.getMem (ADDR_DIG + 8#64) = hMsgW1 mAns ∧
      HtInv p' s9 ∧ CCapTableAt s9 ∧ BgsDpTableAt s9 ∧ RanksAt mAns s9 ∧ InputsIntact s₀ s9 := by
  have hsubW0 : CodeAt verifyImage (TP 43) vrBlkWdp0 :=
    CodeAt.sub codeAt_verifyTop 43 1 (by rw [verifyTopCode_len]; decide)
  have hsubW1 : CodeAt verifyImage (TP 45) vrBlkWdp1 :=
    CodeAt.sub codeAt_verifyTop 45 1 (by rw [verifyTopCode_len]; decide)
  -- [43..44] li a0, 0; call wots_build_dp
  have hstW0a : Steps verifyImage s8 1 1 _ := symRun_reloc vrSymWdp0 vrIndepWdp0 hsubW0 s8 hpc8 trivial
  set s8a := vrSymWdp0.res.st.toState s8 (vrSymWdp0.res.pc.eval s8 + (TP 43 - 0x1000#64)) with hs8ad
  have hpc8a : s8a.pc = TP 44 := by simp only [hs8ad, SymState.toState_pc, vrSymWdp0.res, E.eval]; decide
  have hr8a : RegsPreserved [.x10] s8 s8a := SymState.regsPreserved vrPresWdp0 s8 _
  have hm8a : ∀ a, s8a.getMem a = s8.getMem a := SymState.memEq_of_nil vrMemNilWdp0 s8 _
  have hs8a_10 : s8a.getReg .x10 = BitVec.ofNat 64 0 := by
    simp only [hs8ad, SymState.toState_getReg, vrSymWdp0.res, RegFile.get, E.eval, BinOp.eval]
  have hstJW0 := vrCallWdp0 s8a hpc8a
  set s8b := (s8a.setReg .x1 (TP 45)).setPC AutoLayout.VR_PC_wots_build_dp with hs8bd
  have hm8b : ∀ a, s8b.getMem a = s8.getMem a := fun a => (memEq_jal s8a _ _ a).trans (hm8a a)
  have hsp8b : s8b.getReg .x2 = SP_INIT := (jal_getReg s8a _ _ .x2 (by decide)).trans ((hr8a .x2 (by decide)).trans hsp8)
  obtain ⟨kW0, cW0, s8c, hkW0, hcW0, hstW0, hpc8c, hwdp0_c, hrW0, hmW0⟩ :=
    wotsBuildDp_spec codeAt_wotsBuildDp_verify 0 (by decide) s8b rfl
      ((jal_getReg s8a _ _ .x10 (by decide)).trans hs8a_10)
      (by rw [hsp8b]; exact spWotsOk_init) (wotsZero_of_memEq hwz0_8 hm8b)
  rw [hsp8b] at hmW0
  have hpc8c' : s8c.pc = TP 45 := by rw [hpc8c, jal_ra s8a _ _]; decide
  have hsp8c : s8c.getReg .x2 = SP_INIT := (hrW0 .x2 (by unfold wotsBuildDpClob; decide)).trans hsp8b
  have hm8c : MemEqOutside (wotsBuildDpMem 0 SP_INIT) s8 s8c := fun a ha => (hmW0 a ha).trans (hm8b a)
  -- [45..46] li a0, 1; call wots_build_dp
  have hstW1a : Steps verifyImage s8c 1 1 _ := symRun_reloc vrSymWdp1 vrIndepWdp1 hsubW1 s8c hpc8c' trivial
  set s8d := vrSymWdp1.res.st.toState s8c (vrSymWdp1.res.pc.eval s8c + (TP 45 - 0x1000#64)) with hs8dd
  have hpc8d : s8d.pc = TP 46 := by simp only [hs8dd, SymState.toState_pc, vrSymWdp1.res, E.eval]; decide
  have hr8d : RegsPreserved [.x10] s8c s8d := SymState.regsPreserved vrPresWdp1 s8c _
  have hm8d : ∀ a, s8d.getMem a = s8c.getMem a := SymState.memEq_of_nil vrMemNilWdp1 s8c _
  have hs8d_10 : s8d.getReg .x10 = BitVec.ofNat 64 1 := by
    simp only [hs8dd, SymState.toState_getReg, vrSymWdp1.res, RegFile.get, E.eval, BinOp.eval]
  have hstJW1 := vrCallWdp1 s8d hpc8d
  set s8e := (s8d.setReg .x1 (TP 47)).setPC AutoLayout.VR_PC_wots_build_dp with hs8ed
  have hm8e : ∀ a, s8e.getMem a = s8c.getMem a := fun a => (memEq_jal s8d _ _ a).trans (hm8d a)
  have hsp8e : s8e.getReg .x2 = SP_INIT := (jal_getReg s8d _ _ .x2 (by decide)).trans ((hr8d .x2 (by decide)).trans hsp8c)
  have hwz1_e : WotsDpZeroed 1 s8e :=
    wotsZero_of_memEq (wotsZero_of_memEqOutside hwz1_8 hm8c (by unfold wotsBuildDpMem wotsGrpDpBase wotsGrpEnd SP_INIT SEL_BASE; decide)) hm8e
  obtain ⟨kW1, cW1, s8f, hkW1, hcW1, hstW1, hpc8f, hwdp1_f, hrW1, hmW1⟩ :=
    wotsBuildDp_spec codeAt_wotsBuildDp_verify 1 (by decide) s8e rfl
      ((jal_getReg s8d _ _ .x10 (by decide)).trans hs8d_10)
      (by rw [hsp8e]; exact spWotsOk_init) hwz1_e
  rw [hsp8e] at hmW1
  have hpc8f' : s8f.pc = TP 47 := by rw [hpc8f, jal_ra s8d _ _]; decide
  have hsp8f : s8f.getReg .x2 = SP_INIT := (hrW1 .x2 (by unfold wotsBuildDpClob; decide)).trans hsp8e
  have hm8f_c : MemEqOutside (wotsBuildDpMem 1 SP_INIT) s8c s8f := fun a ha => (hmW1 a ha).trans (hm8e a)
  have hwdp0_f : WotsDpTableAt 0 s8f :=
    WotsDpTableAt.of_memEqOutside hwdp0_c hm8f_c (by unfold wotsBuildDpMem wotsGrpDpBase wotsGrpEnd SP_INIT SEL_BASE; decide)
  let wdpBoth : List (Nat × Nat) := wotsBuildDpMem 0 SP_INIT ++ wotsBuildDpMem 1 SP_INIT
  have hm8f : MemEqOutside wdpBoth s8 s8f := fun a ha =>
    (hm8f_c a fun r hr => ha r (List.mem_append_right _ hr)).trans
      (hm8c a fun r hr => ha r (List.mem_append_left _ hr))
  have hal_wb : ∀ rng ∈ wdpBoth, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := fun r hr => by
    rcases List.mem_append.mp hr with h | h
    · exact wotsBuildDpMem_aligned 0 (by decide) r h
    · exact wotsBuildDpMem_aligned 1 (by decide) r h
  have hpos8f : s8f.getMem ADDR_POS = BitVec.ofNat 64 gd.pos.toNat := by
    rw [hm8f ADDR_POS (by unfold wdpBoth wotsBuildDpMem wotsGrpDpBase wotsGrpEnd SP_INIT SEL_BASE; decide), hpos8]
  have hdig8f : DigValid mAns s8f :=
    DigValid.of_memEqOutside hdig8 hm8f (by unfold wdpBoth wotsBuildDpMem wotsGrpDpBase wotsGrpEnd SP_INIT SEL_BASE; decide)
  have hccap8f : CCapTableAt s8f :=
    ccap_of_memEqOutside hccap8 hm8f hal_wb (by unfold wdpBoth wotsBuildDpMem wotsGrpDpBase wotsGrpEnd SP_INIT SEL_BASE; decide)
  have hdp8f : BgsDpTableAt s8f :=
    dp_of_memEqOutside hdp8 hm8f hal_wb (by unfold wdpBoth wotsBuildDpMem wotsGrpDpBase wotsGrpEnd SP_INIT SEL_BASE; decide)
  have hsel8f : SelTableAt s8f :=
    hsel8.of_memEqOutside hm8f (by unfold wdpBoth wotsBuildDpMem wotsGrpDpBase wotsGrpEnd SP_INIT SEL_BASE SEL_LO; decide)
  have hinp8f : InputsIntact s₀ s8f :=
    hinp8.of_memEqOutside hm8f (by unfold wdpBoth wotsBuildDpMem wotsGrpDpBase wotsGrpEnd SP_INIT SEL_BASE; decide)
  have hinv8f : HtInv p' s8f :=
    ⟨hnarr8.of_memEqOutside hm8f (by unfold wdpBoth wotsBuildDpMem wotsGrpDpBase wotsGrpEnd SP_INIT SEL_BASE; decide),
     htParams_of_memEqOutside hpar8 hm8f (by unfold wdpBoth wotsBuildDpMem wotsGrpDpBase wotsGrpEnd SP_INIT SEL_BASE; decide),
     ctrsHt_of_memEqOutside hctr8 hm8f (by unfold wdpBoth wotsBuildDpMem wotsGrpDpBase wotsGrpEnd SP_INIT SEL_BASE; decide),
     hwdp0_f, hwdp1_f⟩
  -- [47] call bgs_extract_ranks
  have hstJE := vrCallEr s8f hpc8f'
  set s8g := (s8f.setReg .x1 (TP 48)).setPC AutoLayout.VR_PC_bgs_extract_ranks with hs8gd
  have hm8g : ∀ a, s8g.getMem a = s8f.getMem a := memEq_jal s8f _ _
  have hsp8g : s8g.getReg .x2 = SEL_BASE := (jal_getReg s8f _ _ .x2 (by decide)).trans hsp8f
  obtain ⟨s9, kEr, hst9, hkEr, hpc9, hranks9, hregs9, hmem9⟩ :=
    bgsExtractRanks_spec_verify mAns s8g rfl
      (by rw [hm8g]; exact hdig8f.2.2.1) (by rw [hm8g]; exact hdig8f.2.2.2)
      (hsel8f.of_getMem_eq fun a _ => hm8g a) hsp8g
  have hpc9' : s9.pc = TP 48 := by rw [hpc9, jal_ra s8f _ _]; decide
  have hm9 : MemEqOutside bgsExtractRanksMem s8f s9 := fun a ha => (hmem9 a ha).trans (hm8g a)
  have hal_er : ∀ rng ∈ bgsExtractRanksMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by unfold bgsExtractRanksMem; decide
  have hsp9 : s9.getReg .x2 = SP_INIT := (hregs9 .x2 (by unfold bgsExtractRanksClob; decide)).trans hsp8g
  have hpos9 : s9.getMem ADDR_POS = BitVec.ofNat 64 gd.pos.toNat := by
    rw [hm9 ADDR_POS (by unfold bgsExtractRanksMem; decide), hpos8f]
  have hd1_9 : s9.getMem (ADDR_DIG + 8#64) = hMsgW1 mAns :=
    (DigValid.of_memEqOutside hdig8f hm9 (by unfold bgsExtractRanksMem; decide)).2.1
  have hrlm : 8 * RANK_LOOKUP_MAX = 14336 := by decide
  have hwdp0S : wotsBuildDpMaxSteps 0 = 32225 := rfl
  have hwdp1S : wotsBuildDpMaxSteps 1 = 25667 := rfl
  have hwdp0C : wotsBuildDpMaxCycles 0 = 35255 := rfl
  have hwdp1C : wotsBuildDpMaxCycles 1 = 28011 := rfl
  exact ⟨1 + 1 + kW0 + 1 + 1 + kW1 + 1 + (78 + kEr),
         1 + 1 + cW0 + 1 + 1 + cW1 + 1 + (132 + kEr),
         s9, by omega, by omega,
         Steps.of_eq ((((((hstW0a.trans hstJW0).trans hstW0).trans hstW1a).trans hstJW1).trans hstW1).trans (hstJE.trans hst9)) (by omega) (by omega),
         hpc9', hsp9, hpos9, hd1_9,
         hinv8f.of_memEqOutside hm9 htSafe_er,
         ccap_of_memEqOutside hccap8f hm9 hal_er (by unfold bgsExtractRanksMem; decide),
         dp_of_memEqOutside hdp8f hm9 hal_er (by unfold bgsExtractRanksMem; decide),
         hranks9,
         hinp8f.of_memEqOutside hm9 (by unfold bgsExtractRanksMem; decide)⟩

set_option maxHeartbeats 800000 in
private theorem verify_phase2 (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (p : ParsedSig) (hp : Encodable p) (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < 2 ^ 24) (mAns : BitVec 256)
    (s : MachineState) (hpc : s.pc = TP 27) (hsp : s.getReg .x2 = SP_INIT)
    (hdig : DigValid mAns s) (hpre : PreHtInv p s) (hccap : CCapTableAt s) (hdp : BgsDpTableAt s)
    (hsel : SelTableAt s) (hinp : InputsIntact s₀ s) :
    SimRun verifyImage s
      (match decodeHMsgCarry mAns with
       | none => pure none
       | some (gd, carryMsg) =>
           match auth38Reconstruct (p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩) carryMsg with
           | none => pure none
           | some a38 => do
               let p' := withAuth38 p a38
               let children ← bgsVerifyFtsM gd (bgsNodesOf p')
               let topRes ← verifyHtLoop7 p' D_LAYERS gd.pos.toNat children -- Tail7
               match topRes with
               | none => pure none
               | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none)
      178000
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles ≤ 521000) := by
  have hsubChk : CodeAt verifyImage (TP 28) vrBlkHMsgChk :=
    CodeAt.sub codeAt_verifyTop 28 1 (by rw [verifyTopCode_len]; decide)
  have hsubW0 : CodeAt verifyImage (TP 43) vrBlkWdp0 :=
    CodeAt.sub codeAt_verifyTop 43 1 (by rw [verifyTopCode_len]; decide)
  have hsubW1 : CodeAt verifyImage (TP 45) vrBlkWdp1 :=
    CodeAt.sub codeAt_verifyTop 45 1 (by rw [verifyTopCode_len]; decide)
  obtain ⟨hd0, hd1, hd2, hd3⟩ := hdig
  -- [27] call bgs_check_hmsg (`≤ 46` steps, `≤ 55` cycles)
  have hstJ := vrCallChk s hpc
  set sC0 := (s.setReg .x1 (TP 28)).setPC AutoLayout.VR_PC_bgs_check_hmsg with hsC0
  have hmemC0 : ∀ a, sC0.getMem a = s.getMem a := memEq_jal s _ _
  obtain ⟨kCh, cCh, sC1, hkCh, hcCh, hstCh, hpcC1, hsC1_a0, hsC1_ok, _, hregsCh, hmemCh⟩ :=
    bgsCheckHMsg_spec codeAt_bgsCheckHMsg_verify mAns sC0 (jal_pc s _ _)
      (by rw [hmemC0]; exact hd0) (by rw [hmemC0]; exact hd1) (by rw [hmemC0]; exact hd2)
      (by rw [hmemC0]; exact hd3)
  have hpcC1' : sC1.pc = TP 28 := by rw [hpcC1, jal_ra s _ _]; decide
  have hmC1 : MemEqOutside bgsCheckHMsgMem s sC1 := fun a ha => (hmemCh a ha).trans (hmemC0 a)
  have hspC1 : sC1.getReg .x2 = SP_INIT :=
    (hregsCh .x2 (by unfold bgsCheckHMsgClob; decide)).trans ((jal_getReg s _ _ .x2 (by decide)).trans hsp)
  -- [28] beqz a0, ver_fail
  have hstChk : Steps verifyImage sC1 1 1 _ :=
    symRun_reloc vrSymHMsgChk vrIndepHMsgChk hsubChk sC1 hpcC1' trivial
  set s7 := vrSymHMsgChk.res.st.toState sC1 (vrSymHMsgChk.res.pc.eval sC1 + (TP 28 - 0x1000#64)) with hs7d
  have hregs7 : RegsPreserved [] sC1 s7 := SymState.regsPreserved vrPresHMsgChk sC1 _
  have hm7_C1 : ∀ a, s7.getMem a = sC1.getMem a := SymState.memEq_of_nil vrMemNilHMsgChk sC1 _
  have hm7 : MemEqOutside bgsCheckHMsgMem s s7 := fun a ha => (hm7_C1 a).trans (hmC1 a ha)
  have hsp7 : s7.getReg .x2 = SP_INIT := (hregs7 .x2 (by decide)).trans hspC1
  have hChkAll : Steps verifyImage s (1 + kCh + 1) (1 + cCh + 1) s7 :=
    Steps.of_eq ((hstJ.trans hstCh).trans hstChk) (by omega) (by omega)
  have hiff := decodeHMsgCarry_isSome_iff_gateOk mAns
  cases hdm : decodeHMsgCarry mAns with
  | none =>
    have hg : ¬ hmsgGateOk mAns := fun hg => by
      have h1 := hiff.mpr hg; rw [hdm] at h1; simp at h1
    have hsC1_a0' : sC1.getReg .x10 = 0#64 := by rw [hsC1_a0, if_neg hg]
    have hpc7 : s7.pc = AutoLayout.VR_PC_ver_fail := by
      simp only [hs7d, SymState.toState_pc, vrSymHMsgChk.res, E.eval, CmpOp.eval, hsC1_a0',
        beq_self_eq_true, ↓reduceIte]
      decide
    refine (SimRun.steps_then hChkAll (verFail_simRun s7 hpc7)).conseq (by omega) ?_
    rintro t res c ⟨c', ⟨hh, rfl, rfl⟩, _, rfl⟩ _
    exact ⟨hh, by simp [ExecCost.add]; omega⟩
  | some pair =>
    obtain ⟨gd, carryMsg⟩ := pair
    dsimp only
    have hg : hmsgGateOk mAns := hiff.mp (by rw [hdm]; rfl)
    have hdm_eq : gd = mkGoodDigestOfAns mAns ∧ carryMsg = (hMsgX49 mAns / T_GATE) / htN 3 := by
      unfold decodeHMsgCarry at hdm
      have hcond : hMsgX49 mAns < HMSG_X49_LIM ∧ (hMsgW2 mAns).toNat < BGS_LIM4 ∧ (hMsgW3 mAns).toNat < BGS_LIM4 := hg
      rw [if_pos hcond] at hdm
      injection hdm with hpair; exact Prod.mk.inj hpair |>.imp Eq.symm Eq.symm
    have hcarry_lt : carryMsg < HMSG_CARRY_T := decodeHMsgCarry_carry_lt hdm
    obtain ⟨hsC1_a1, _, hsC1_pos⟩ := hsC1_ok hg
    have hsC1_a0' : sC1.getReg .x10 = 1#64 := by rw [hsC1_a0, if_pos hg]
    have hpc7 : s7.pc = TP 29 := by
      simp only [hs7d, SymState.toState_pc, vrSymHMsgChk.res, E.eval, CmpOp.eval, hsC1_a0',
        show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
      decide
    have hs7_11 : s7.getReg .x11 = BitVec.ofNat 64 carryMsg := by
      rw [hregs7 .x11 (by decide), hsC1_a1, hdm_eq.2]
    have hs7_pos : s7.getMem ADDR_POS = BitVec.ofNat 64 gd.pos.toNat := by
      rw [hm7_C1, hsC1_pos, hdm_eq.1]
    have hpre7 : PreHtInv p s7 := hpre.of_memEqOutside hm7 htSafe_bch
    have hdig7 : DigValid mAns s7 := DigValid.of_memEqOutside ⟨hd0, hd1, hd2, hd3⟩ hm7 (by unfold bgsCheckHMsgMem; decide)
    have hal_bch : ∀ rng ∈ bgsCheckHMsgMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by unfold bgsCheckHMsgMem; decide
    have hccap7 : CCapTableAt s7 := ccap_of_memEqOutside hccap hm7 hal_bch (by unfold bgsCheckHMsgMem; decide)
    have hdp7 : BgsDpTableAt s7 := dp_of_memEqOutside hdp hm7 hal_bch (by unfold bgsCheckHMsgMem; decide)
    have hsel7 : SelTableAt s7 := hsel.of_memEqOutside hm7 (by unfold bgsCheckHMsgMem SEL_LO; decide)
    have hinp7 : InputsIntact s₀ s7 := hinp.of_memEqOutside hm7 (by unfold bgsCheckHMsgMem; decide)
    -- [29..42] `auth38Splice_spec`
    have hw38_enc : InHMsgCarried (p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩) := by
      have h := hp.2.2.2 ⟨HMSG_CARRY_SLOT, by decide⟩
      unfold InMerkleSlot at h; simp [merkleCarryLayer, HMSG_CARRY_SLOT] at h; exact h
    have hnav7_180 : NarrAtVer s7 180 (p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩) := by
      have h := hpre7.1 180 (by decide)
      have heq : narrNodeOf p 180 = p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩ := by
        simp [narrNodeOf, HMSG_CARRY_SLOT]
      rwa [heq] at h
    have hA38 := auth38Splice_spec (p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩) carryMsg hw38_enc hcarry_lt
      s7 hpc7 hs7_11 hnav7_180
    cases hrec38 : auth38Reconstruct (p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩) carryMsg with
    | none =>
      dsimp only
      rw [hrec38] at hA38; dsimp only at hA38
      obtain ⟨s7f, hst38f, hpc7f, _, _⟩ := hA38
      have hAllF : Steps verifyImage s (1 + kCh + 1 + 16) (1 + cCh + 1 + 19) s7f :=
        Steps.of_eq (hChkAll.trans hst38f) (by omega) (by omega)
      refine (SimRun.steps_then hAllF (verFail_simRun s7f hpc7f)).conseq (by omega) ?_
      rintro t res c ⟨c', ⟨hh, rfl, rfl⟩, _, rfl⟩ _
      exact ⟨hh, by simp [ExecCost.add]; omega⟩
    | some a38 =>
      dsimp only
      rw [hrec38] at hA38; dsimp only at hA38
      obtain ⟨s8, hst38, hpc8, h8narr180, hr38, hm38⟩ := hA38
      set p' := withAuth38 p a38
      have hm38_out : MemEqOutside [(0x4680, 0x4698)] s7 s8 := by
        intro a ha
        have h1 := ha (0x4680, 0x4698) (by simp)
        have hne : ∀ k < 24, a ≠ narrW 180 k := fun k hk heq => by
          rw [heq, narrW_toNat (by decide) (by omega)] at h1; dsimp only at h1; omega
        exact hm38 a (hne 0 (by decide)) (hne 8 (by decide)) (hne 16 (by decide))
      have hsp8 : s8.getReg .x2 = SP_INIT := (hr38 .x2 (by decide)).trans hsp7
      have hpos8 : s8.getMem ADDR_POS = BitVec.ofNat 64 gd.pos.toNat := by
        rw [hm38_out ADDR_POS (by intro r hr; simp at hr; subst hr; decide), hs7_pos]
      have hdig8 : DigValid mAns s8 := DigValid.of_memEqOutside hdig7 hm38_out (by decide)
      have hal_38 : ∀ rng ∈ [((0x4680 : Nat), (0x4698 : Nat))], rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by decide
      have hccap8 : CCapTableAt s8 := ccap_of_memEqOutside hccap7 hm38_out hal_38 (by decide)
      have hdp8 : BgsDpTableAt s8 := dp_of_memEqOutside hdp7 hm38_out hal_38 (by decide)
      have hsel8 : SelTableAt s8 := hsel7.of_memEqOutside hm38_out (by unfold SEL_LO; decide)
      have hinp8 : InputsIntact s₀ s8 := hinp7.of_memEqOutside hm38_out (by decide)
      have hpar8 : HtParamsTableAt s8 := htParams_of_memEqOutside hpre7.2.1 hm38_out (by decide)
      have hctr8 : CtrsHtAt p' s8 := ctrsHt_of_memEqOutside hpre7.2.2.1 hm38_out (by decide)
      have hwz0_8 : WotsDpZeroed 0 s8 := wotsZero_of_memEqOutside hpre7.2.2.2.1 hm38_out (by unfold wotsGrpDpBase wotsGrpEnd; decide)
      have hwz1_8 : WotsDpZeroed 1 s8 := wotsZero_of_memEqOutside hpre7.2.2.2.2 hm38_out (by unfold wotsGrpDpBase wotsGrpEnd; decide)
      have hnarr8 : NarrSigFrom 0 s8 p' := by
        intro i hi _
        rw [narrNodeOf_withAuth38 p a38 hi]
        unfold NarrAtVerPost38
        split_ifs with hi180
        · subst hi180; exact h8narr180
        · have hprev := hpre7.1 i hi
          have hneqW : ∀ k < 32, ∀ k' < 32, narrW i k ≠ narrW 180 k' := fun k hk k' hk' heq => by
            have := congrArg BitVec.toNat heq
            rw [narrW_toNat hi hk, narrW_toNat (by decide) hk'] at this; omega
          have hget : ∀ k < 32, s8.getMem (narrW i k) = s7.getMem (narrW i k) := fun k hk =>
            hm38 (narrW i k) (hneqW k hk 0 (by decide)) (hneqW k hk 8 (by decide)) (hneqW k hk 16 (by decide))
          unfold NarrAtVer at hprev ⊢
          cases hc : narrCarryLayer i <;> simp only [hc] at hprev ⊢
          · rw [if_neg hi180] at hprev ⊢
            exact ⟨(hget 0 (by decide)).trans hprev.1, (hget 8 (by decide)).trans hprev.2.1,
              (hget 16 (by decide)).trans hprev.2.2⟩
          · exact ⟨(hget 0 (by decide)).trans hprev.1, (hget 8 (by decide)).trans hprev.2.1,
              (hget 16 (by decide)).trans hprev.2.2⟩
      -- [43..48) `wots_build_dp 0/1` + `bgs_extract_ranks`
      obtain ⟨kWR, cWR, s9, hkWR, hcWR, hstWR, hpc9', hsp9, hpos9, hd1_9, hinv9, hccap9, hdp9, hranks9, hinp9⟩ :=
        verify_wotsDp_and_ranks s₀ p' mAns gd s8 hpc8 hsp8 hpos8 hdig8 hnarr8 hpar8 hctr8 hwz0_8 hwz1_8
          hccap8 hdp8 hsel8 hinp8
      have hPre : Steps verifyImage s (1 + kCh + 1 + 28 + kWR) (1 + cCh + 1 + 31 + cWR) s9 :=
        Steps.of_eq ((hChkAll.trans hst38).trans hstWR) (by omega) (by omega)
      refine (SimRun.steps_then hPre
        (verify_tail s₀ pk hpk₀ p' (auth0Carried_withAuth38 p hp a38) hctrs mAns gd carryMsg hdm s9 hpc9' hsp9
          hpos9 hd1_9 hinv9 hccap9 hdp9 hranks9 hinp9)).conseq (by omega) ?_
      rintro t res c ⟨c', ⟨hh, hcy⟩, _, rfl⟩ _
      exact ⟨hh, by simp only [ExecCost.add]; omega⟩

/-! ============================================================================
    SECTION 8: `R` and `H_msg` (words `4..26`), then phase 2
    ============================================================================ -/

private theorem htSafe_hbuf : HtSafe [(0x1000, 0x1040)] := by unfold HtSafe; decide
private theorem htSafe_dig  : HtSafe [(0x1240, 0x1260)] := by unfold HtSafe; decide

private theorem writeHash_memEqOutside_dig (s : MachineState) (mAns : BitVec 256)
    (hs12 : s.getReg .x12 = ADDR_DIG) :
    MemEqOutside [(0x1240, 0x1260)] s (writeHash s mAns) := by
  apply writeHash_memEqOutside s mAns
  intro k hk addr haddr
  rw [hs12]
  have ha := haddr (0x1240, 0x1260) List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> intro heq <;> rw [heq] at ha <;> revert ha <;> decide

private theorem verify_phase1 (s₀ : MachineState) (msg : Message) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hmsg₀ : ∀ k < 4, s₀.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64)
    (p : ParsedSig) (hp : Encodable p) (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < 2 ^ 24)
    (s : MachineState) (hpc : s.pc = TP 4) (hsp : s.getReg .x2 = SP_INIT)
    (hpre : PreHtInv p s) (hccap : CCapTableAt s) (hdp : BgsDpTableAt s)
    (hsel : SelTableAt s) (hinp : InputsIntact s₀ s) :
    SimRun verifyImage s
      (do
        let hAns ← hQuery (wireHMsg p.r msg)
        match decodeHMsgCarry hAns with
        | none => pure none
        | some (gd, carryMsg) =>
            match auth38Reconstruct (p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩) carryMsg with
            | none => pure none
            | some a38 => do
                let p' := withAuth38 p a38
                let children ← bgsVerifyFtsM gd (bgsNodesOf p')
                let topRes ← verifyHtLoop7 p' D_LAYERS gd.pos.toNat children -- Tail7
                match topRes with
                | none => pure none
                | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none)
      178100
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles ≤ 521200) := by
  have hsubRI : CodeAt verifyImage (TP 4) vrBlkRIdx :=
    CodeAt.sub codeAt_verifyTop 4 1 (by rw [verifyTopCode_len]; decide)
  have hsubHM : CodeAt verifyImage (TP 6) vrBlkHMsg :=
    CodeAt.sub codeAt_verifyTop 6 20 (by rw [verifyTopCode_len]; decide)
  -- li a0, 12 (word 4)
  have hst1 : Steps verifyImage s 1 1 _ := symRun_reloc vrSymRIdx vrIndepRIdx hsubRI s hpc trivial
  set s1 := vrSymRIdx.res.st.toState s (vrSymRIdx.res.pc.eval s + (TP 4 - 0x1000#64)) with hs1_def
  have hpc1 : s1.pc = TP 5 := by simp only [hs1_def, SymState.toState_pc, vrSymRIdx.res, E.eval] <;> decide
  have hregs1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved vrPresRIdx s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilRIdx s _
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 12 := by simp [hs1_def, vrSymRIdx.res, RegFile.get, E.eval]
  -- call read_sig_node (word 5): `R` node = `NARR[12]`
  have hstJ := vrCallRsn s1 hpc1
  set s2 := (s1.setReg .x1 (TP 6)).setPC AutoLayout.VR_PC_read_sig_node with hs2_def
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => (memEq_jal s1 _ _ a).trans (hmem1 a)
  have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 12 := (jal_getReg s1 _ _ .x10 (by decide)).trans hs1_10
  have hnarr2 : NarrAt s2 12 (narrNodeOf p 12) := by
    have h := hpre.1 12 (by decide)
    unfold NarrAtVer at h; simp [narrCarryLayer] at h
    exact ⟨(hmem2 _).trans h.1, (hmem2 _).trans h.2.1, (hmem2 _).trans h.2.2⟩
  obtain ⟨s3, hst3, hpc3, h14, h15, h16, hmem3, hregs3⟩ :=
    readSigNode_narr codeAt_readSigNode_verify s2 (jal_pc s1 _ _) 12 (by decide) hs2_10 _ hnarr2
  have hR : narrNodeOf p 12 = p.r.setWidth 129 := narrNodeOf_R p
  rw [hR] at h14 h15 h16
  obtain ⟨hr0, hr1, hr2⟩ := rVal_hmsg_regs p.r
  rw [hr0] at h14; rw [hr1] at h15; rw [hr2] at h16
  have hpc3' : s3.pc = TP 6 := by rw [hpc3, jal_ra s1 _ _] <;> decide
  have hmem3' : ∀ a, s3.getMem a = s.getMem a := fun a => (hmem3 a).trans (hmem2 a)
  have hsp3 : s3.getReg .x2 = SP_INIT :=
    (hregs3 .x2 (by unfold readSigNodeClob; decide)).trans
      ((jal_getReg s1 _ _ .x2 (by decide)).trans ((hregs1 .x2 (by decide)).trans hsp))
  -- H_msg block (words 6..25)
  have hst4 : Steps verifyImage s3 20 20 _ := symRun_reloc vrSymHMsg vrIndepHMsg hsubHM s3 hpc3' trivial
  set s4 := vrSymHMsg.res.st.toState s3 (vrSymHMsg.res.pc.eval s3 + (TP 6 - 0x1000#64)) with hs4_def
  have hregs4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s3 s4 :=
    SymState.regsPreserved vrPresHMsg s3 _
  have hpc4 : s4.pc = TP 26 := by simp only [hs4_def, SymState.toState_pc, vrSymHMsg.res, E.eval] <;> decide
  have hs4_5 : s4.getReg .x5 = 0#64 := by simp [hs4_def, vrSymHMsg.res, RegFile.get, E.eval]
  have hs4_10 : s4.getReg .x10 = ADDR_HBUF := by
    simp [hs4_def, vrSymHMsg.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by
    simp [hs4_def, vrSymHMsg.res, RegFile.get, E.eval]
  have hs4_12 : s4.getReg .x12 = ADDR_DIG := by
    simp [hs4_def, vrSymHMsg.res, RegFile.get, E.eval, ADDR_DIG]
  have hm4 : MemEqOutside [(0x1000, 0x1040)] s3 s4 := by
    apply SymState.memEqOutside
    intro kv hkv a ha
    have ha' := ha (0x1000, 0x1040) List.mem_cons_self
    simp only [vrSymHMsg.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval] at heq; rw [heq] at ha'; revert ha'; decide)
  have hfEcall : fetch verifyImage s4 = some (.base .ECALL) := by
    rw [top_fetch_eq 26 _ rfl s4 hpc4, decode_ecall]
  have hvalid : hashArgumentsValid s4 = true :=
    hashArgumentsValid_of s4 ADDR_HBUF ADDR_DIG 1 hs4_10 hs4_11 hs4_12 le_rfl (by decide) (by decide)
      (by decide) (by decide)
  have hinp3 : InputsIntact s₀ s3 := hinp.of_memEq hmem3'
  have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
  have hquery : hashInput s4 = wireHMsg p.r msg := by
    rw [hashInput_eq_mkQuery s4 ADDR_HBUF 1 le_rfl hs4_10 hs4_11 (by decide) (by decide)]
    unfold wireHMsg
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, h16, hsh8, ↓reduceIte]
      decide
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      exact h14
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      exact h15
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 48#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 0 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 56#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 1 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 64#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 2 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 72#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 3 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, ↓reduceIte]
      simp
  have hal_hbuf : ∀ rng ∈ [((0x1000 : Nat), (0x1040 : Nat))], rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by decide
  have hpre4 : PreHtInv p s4 := (hpre.of_memEq hmem3').of_memEqOutside hm4 htSafe_hbuf
  have hccap4 : CCapTableAt s4 :=
    ccap_of_memEqOutside (ccap_of_memEq hccap hmem3') hm4 hal_hbuf (by decide)
  have hdp4 : BgsDpTableAt s4 := dp_of_memEqOutside (dp_of_memEq hdp hmem3') hm4 hal_hbuf (by decide)
  have hsel4 : SelTableAt s4 :=
    (hsel.of_getMem_eq (fun a _ => hmem3' a)).of_memEqOutside hm4 (by unfold SEL_LO; decide)
  have hinp4 : InputsIntact s₀ s4 := hinp3.of_memEqOutside hm4 (by decide)
  have hsp4 : s4.getReg .x2 = SP_INIT := by rw [hregs4 .x2 (by decide), hsp3]
  have hPre : Steps verifyImage s (1 + 1 + 7 + 20) (1 + 1 + 7 + 20) s4 :=
    Steps.of_eq (((hst1.trans hstJ).trans hst3).trans hst4) (by omega) (by omega)
  have hHMsgRun := SimRun.steps_then hPre (SimRun.of_hash hfEcall hs4_5 hvalid hquery)
  refine (SimRun.bind hHMsgRun (m₂ := 178000)
    (P₂ := fun _ _ _ t o c => HaltOut t o ∧ c.cycles ≤ 521000)
    (fun sHash mAns _ ⟨_, ⟨hsHash_eq, _⟩, _, _⟩ _ => by
      subst hsHash_eq
      have hpcH : (writeHash s4 mAns).pc = TP 27 := by rw [writeHash_pc, hpc4]; decide
      have hspH : (writeHash s4 mAns).getReg .x2 = SP_INIT := by rw [writeHash_getReg, hsp4]
      have hwDig := writeHash_getMem_words s4 mAns
      rw [hs4_12] at hwDig
      have hdigH : DigValid mAns (writeHash s4 mAns) :=
        ⟨hwDig.1, hwDig.2.1, hwDig.2.2.1, hwDig.2.2.2⟩
      have hmH := writeHash_memEqOutside_dig s4 mAns hs4_12
      have hal_dig : ∀ rng ∈ [((0x1240 : Nat), (0x1260 : Nat))], rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
        decide
      exact verify_phase2 s₀ pk hpk₀ p hp hctrs mAns (writeHash s4 mAns) hpcH hspH hdigH
        (hpre4.of_memEqOutside hmH htSafe_dig)
        (ccap_of_memEqOutside hccap4 hmH hal_dig (by decide))
        (dp_of_memEqOutside hdp4 hmH hal_dig (by decide))
        (hsel4.of_memEqOutside hmH (by unfold SEL_LO; decide))
        (hinp4.of_memEqOutside hmH (by decide)))).conseq (by omega) ?_
  rintro t idealOut cost ⟨sHash, mAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hh, hcy2⟩, _, rfl⟩ _
  refine ⟨hh, ?_⟩
  simp only [ExecCost.add, blocks_wireHMsg, ORACLE_QUERY_RISCV_CYCLES] at hcy2 ⊢
  omega

/-! ============================================================================
    SECTION 9: Tables, `unpack_sig` (words `0..3`) and the master `SimRun`
    ============================================================================ -/

/-- Proved worst-case `verify` cycle count (accept path; every reject path is cheaper):
    `(1 + 173) + (1 + 15,429) + (1 + 31,953) + 1` (tables, `unpack_sig`, `bnez`)
    `+ 1 + (1 + 7) + 20 + 130` (`R`, `H_msg` block and compression)
    `+ (1 + 55) + 1 + 31 + (2 + 35,255) + (2 + 28,011) + (1 + 132 + 14,336)` (gate, `auth[3][8]`, WOTS DP, ranks)
    `+ 112,258 + (1 + 328,609) + 9` (BGS FTS, HT loop, PK check) `+ 1` (halting `ecall`)
    `= 566,423 ≤ 567,000 ≤ C_LIMIT = 577,600`.
    Tail7: the HT loop's bound grows by `9` cycles (`htLoopMax_four`); `VERIFY_CYCLES_MAX` is unchanged and
    `≤ VERIFY7_CYCLES = 577,400`. -/
def VERIFY_CYCLES_MAX : Nat := 569000

theorem verify_cycles_max_le : VERIFY_CYCLES_MAX ≤ C_LIMIT := by decide

/-- Master `SimRun` from an abstract initial state `s₀` (keeps `initialState` out of the kernel).
    Tail7: a 2,887-byte `sig`, read in memory as `padByte sig`, against `verifyIdeal7`. -/
private theorem verify_simRun_aux (msg : Message) (pk : PublicKey) (sig : Bytes S7_BYTES)
    (s₀ : MachineState)
    (hpc₀ : s₀.pc = 0x1000#64)
    (hsp₀ : s₀.getReg .x2 = SP_INIT)
    (hsel₀ : SelTableAt s₀)
    (hwz0₀ : WotsDpZeroed 0 s₀)
    (hwz1₀ : WotsDpZeroed 1 s₀)
    (hsig₀ : SigBytesAt s₀ (padByte sig))
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hmsg₀ : ∀ k < 4, s₀.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64) :
    SimRun verifyImage s₀ (verifyIdeal7 (msg, pk, sig))
      220000
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles + 1 ≤ VERIFY_CYCLES_MAX) := by
  -- (a) jal init_tables + init_tables (173 steps, 173 cycles)
  have hstJ1 := vrCallIT s₀ (by rw [hpc₀]; decide)
  set sA := (s₀.setReg .x1 (TP 1)).setPC AutoLayout.VR_PC_init_tables with hsA
  obtain ⟨s1, hst1, hpc1, hccap1, hpar1, hregs1, hmem1⟩ :=
    initTables_spec codeAt_initTables_verify sA (jal_pc s₀ _ _)
  have hpc1' : s1.pc = TP 1 := by rw [hpc1, jal_ra s₀ _ _] <;> decide
  -- (b) jal bgs_build_dp + bgs_build_dp (≤ 15429)
  have hstJ2 := vrCallDp s1 hpc1'
  set sB := (s1.setReg .x1 (TP 2)).setPC AutoLayout.VR_PC_bgs_build_dp with hsB
  have hccapB : CCapTableAt sB := ccap_of_memEq hccap1 (memEq_jal s1 _ _)
  obtain ⟨kDp, cDp, s2, hkDp, hcDp, hst2, hpc2, hdp2, hregs2, hmem2⟩ :=
    bgsBuildDp_spec codeAt_bgsBuildDp_verify sB (jal_pc s1 _ _) hccapB
  have hpc2' : s2.pc = TP 2 := by rw [hpc2, jal_ra s1 _ _] <;> decide
  -- (c) jal unpack_sig + unpack_sig (`≤ US_STEPS`, `≤ US_CYCLES`)
  have hstJ3 := vrCallUs s2 hpc2'
  set sC := (s2.setReg .x1 (TP 3)).setPC AutoLayout.VR_PC_unpack_sig with hsC
  -- frames up to `sC`
  have hm0A : ∀ a, sA.getMem a = s₀.getMem a := memEq_jal s₀ _ _
  have hinpC : InputsIntact s₀ sC := by
    have h1 : InputsIntact s₀ s1 :=
      ((InputsIntact.refl s₀).of_memEq hm0A).of_memEqOutside hmem1 (by unfold initTablesMem; decide)
    have h2 : InputsIntact s₀ s2 :=
      (h1.of_memEq (memEq_jal s1 _ _)).of_memEqOutside hmem2 (by unfold bgsBuildDpMem; decide)
    exact h2.of_memEq (memEq_jal s2 _ _)
  have hspC : sC.getReg .x2 = SP_INIT :=
    (jal_getReg s2 _ _ .x2 (by decide)).trans ((hregs2 .x2 (by unfold bgsBuildDpClob; decide)).trans
      ((jal_getReg s1 _ _ .x2 (by decide)).trans ((hregs1 .x2 (by unfold initTablesClob; decide)).trans
        ((jal_getReg s₀ _ _ .x2 (by decide)).trans hsp₀))))
  have hparC : HtParamsTableAt sC := by
    have hB : HtParamsTableAt sB := htParams_of_memEq hpar1 (memEq_jal s1 _ _)
    have h2 := htParams_of_memEqOutside hB hmem2 (by unfold bgsBuildDpMem; decide)
    exact htParams_of_memEq h2 (memEq_jal s2 _ _)
  have hal_dp : ∀ rng ∈ bgsBuildDpMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by unfold bgsBuildDpMem; decide
  have hccapC : CCapTableAt sC :=
    ccap_of_memEq (ccap_of_memEqOutside hccapB hmem2 hal_dp (by unfold bgsBuildDpMem; decide))
      (memEq_jal s2 _ _)
  have hdpC : BgsDpTableAt sC := dp_of_memEq hdp2 (memEq_jal s2 _ _)
  have hselC : SelTableAt sC := by
    have h1 := (hsel₀.of_getMem_eq (fun a _ => hm0A a)).of_memEqOutside hmem1
      (by unfold initTablesMem SEL_LO; decide)
    have h2 := (h1.of_getMem_eq (fun a _ => memEq_jal s1 _ _ a)).of_memEqOutside hmem2
      (by unfold bgsBuildDpMem SEL_LO; decide)
    exact h2.of_getMem_eq (fun a _ => memEq_jal s2 _ _ a)
  have hwz0C : WotsDpZeroed 0 sC := by
    have h1 := wotsZero_of_memEqOutside (wotsZero_of_memEq hwz0₀ hm0A) hmem1 (by unfold initTablesMem wotsGrpDpBase wotsGrpEnd; decide)
    have h2 := wotsZero_of_memEqOutside (wotsZero_of_memEq h1 (memEq_jal s1 _ _)) hmem2 (by unfold bgsBuildDpMem wotsGrpDpBase wotsGrpEnd; decide)
    exact wotsZero_of_memEq h2 (memEq_jal s2 _ _)
  have hwz1C : WotsDpZeroed 1 sC := by
    have h1 := wotsZero_of_memEqOutside (wotsZero_of_memEq hwz1₀ hm0A) hmem1 (by unfold initTablesMem wotsGrpDpBase wotsGrpEnd; decide)
    have h2 := wotsZero_of_memEqOutside (wotsZero_of_memEq h1 (memEq_jal s1 _ _)) hmem2 (by unfold bgsBuildDpMem wotsGrpDpBase wotsGrpEnd; decide)
    exact wotsZero_of_memEq h2 (memEq_jal s2 _ _)
  have hsigC : SigBytesAt sC (padByte sig) := fun j hj => by
    rw [hinpC.getByte (BitVec.ofNat 64 (80 + j))
      (by rw [bv_ofNat_toNat_small (by unfold S_BYTES at hj; omega)]; unfold S_BYTES at hj; omega)]
    exact hsig₀ j hj
  obtain ⟨s3, k3, c3, hst3, hk3, hc3, hpc3, hregs3, hmem3, hnone3, hsome3⟩ :=
    unpackSig_spec_bytes sC (jal_pc s2 _ _) (padByte sig) hsigC hparC (by rw [hspC]; exact spOK_init)
  rw [hspC] at hmem3
  have hpc3' : s3.pc = TP 3 := by rw [hpc3, jal_ra s2 _ _] <;> decide
  have hsp3 : s3.getReg .x2 = SP_INIT := by rw [hregs3 .x2 (by unfold unpackSigClob; decide), hspC]
  have hus_lo : ∀ rng ∈ usMem SP_INIT, 0x1000 ≤ rng.1 := by unfold usMem usRegions SP_INIT SEL_BASE; decide
  have hinp3 : InputsIntact s₀ s3 := hinpC.of_memEqOutside hmem3 hus_lo
  have hal_us : ∀ rng ∈ usMem SP_INIT, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
    unfold usMem usRegions SP_INIT SEL_BASE; decide
  have hccap3 : CCapTableAt s3 :=
    ccap_of_memEqOutside hccapC hmem3 hal_us (by unfold usMem usRegions SP_INIT SEL_BASE; decide)
  have hdp3 : BgsDpTableAt s3 :=
    dp_of_memEqOutside hdpC hmem3 hal_us (by unfold usMem usRegions SP_INIT SEL_BASE; decide)
  have hpar3 : HtParamsTableAt s3 :=
    htParams_of_memEqOutside hparC hmem3 (by unfold usMem usRegions SP_INIT SEL_BASE; decide)
  have hsel3 : SelTableAt s3 := hselC.of_memEqOutside hmem3 (by unfold usMem usRegions SP_INIT SEL_BASE SEL_LO; decide)
  have hwz0_3 : WotsDpZeroed 0 s3 :=
    wotsZero_of_memEqOutside hwz0C hmem3 (by unfold usMem usRegions wotsGrpDpBase wotsGrpEnd SP_INIT SEL_BASE; decide)
  have hwz1_3 : WotsDpZeroed 1 s3 :=
    wotsZero_of_memEqOutside hwz1C hmem3 (by unfold usMem usRegions wotsGrpDpBase wotsGrpEnd SP_INIT SEL_BASE; decide)
  -- (c') bnez a0, ver_fail (word 3)
  have hsubPad : CodeAt verifyImage (TP 3) vrBlkPadChk :=
    CodeAt.sub codeAt_verifyTop 3 1 (by rw [verifyTopCode_len]; decide)
  have hstPad : Steps verifyImage s3 1 1 _ := symRun_reloc vrSymPadChk vrIndepPadChk hsubPad s3 hpc3' trivial
  set s3b := vrSymPadChk.res.st.toState s3 (vrSymPadChk.res.pc.eval s3 + (TP 3 - 0x1000#64)) with hs3b
  have hregs3b : RegsPreserved [] s3 s3b := SymState.regsPreserved vrPresPadChk s3 _
  have hmem3b : ∀ a, s3b.getMem a = s3.getMem a := SymState.memEq_of_nil vrMemNilPadChk s3 _
  have hPre3 : Steps verifyImage s₀ (1 + 173 + 1 + kDp + 1 + k3 + 1) (1 + 173 + 1 + cDp + 1 + c3 + 1) s3b :=
    Steps.of_eq ((((((hstJ1.trans hst1).trans hstJ2).trans hst2).trans hstJ3).trans hst3).trans hstPad)
      (by omega) (by omega)
  unfold verifyIdeal7
  dsimp only
  cases hdec : decodeSig (padByte sig) with
  | none =>
    have ha0 : s3.getReg .x10 = 1#64 := hnone3 hdec
    have hpc3b : s3b.pc = AutoLayout.VR_PC_ver_fail := by
      simp only [hs3b, SymState.toState_pc, vrSymPadChk.res, E.eval, CmpOp.eval, ha0]
        <;> decide
    refine (SimRun.steps_then hPre3 (verFail_simRun s3b hpc3b)).conseq (by unfold US_STEPS at hk3; omega) ?_
    rintro t res c ⟨c', ⟨hh, rfl, rfl⟩, _, rfl⟩ _
    refine ⟨hh, ?_⟩
    simp only [ExecCost.add, VERIFY_CYCLES_MAX]; unfold US_CYCLES at hc3; omega
  | some p =>
    obtain ⟨hk3e, hc3e, ha0, hnarr3, hctr3⟩ := hsome3 p hdec
    have hpc3b : s3b.pc = TP 4 := by
      simp only [hs3b, SymState.toState_pc, vrSymPadChk.res, E.eval, CmpOp.eval, ha0]
        <;> decide
    have hpre3b : PreHtInv p s3b := by
      refine PreHtInv.of_memEq ⟨hnarr3, hpar3, fun l => ?_, hwz0_3, hwz1_3⟩ hmem3b
      rw [← ctrW_eq]; exact hctr3 l
    refine (SimRun.steps_then hPre3
      (verify_phase1 s₀ msg pk hpk₀ hmsg₀ p (decodeSig_encodable hdec) (ctrsHt_lt hdec) s3b hpc3b
        (by rw [hregs3b .x2 (by decide), hsp3]) hpre3b
        (ccap_of_memEq hccap3 hmem3b) (dp_of_memEq hdp3 hmem3b)
        (hsel3.of_getMem_eq (fun a _ => hmem3b a)) (hinp3.of_memEq hmem3b))).conseq
      (by unfold US_STEPS at hk3; omega) ?_
    rintro t res c ⟨c', ⟨hh, hcy⟩, _, rfl⟩ _
    refine ⟨hh, ?_⟩
    simp only [ExecCost.add, VERIFY_CYCLES_MAX]; unfold US_CYCLES at hc3; omega

/-! ============================================================================
    SECTION 10: Entry Adapter, `verify_execSim` & Certificate Theorems
    ============================================================================ -/

-- Tail7: this section is replaced. The parent's adapter, `verify_execSim*` and the certificate theorems were
-- stated for `Images.submission` and `idealProgram`; they are stated here for `submission7` and `idealProgram7`.

/-- Entry adapter from `initialState submission7 .verify` (a 2,887-byte signature) to the abstract-state master
    simulation, through `initialState_verify7_eq` and the 2,888-byte initial-state lemmas on `padByte sig`. -/
private theorem verify7_simRun (msg : Message) (pk : PublicKey) (sig : Bytes S7_BYTES) :
    SimRun verifyImage (initialState submission7 .verify (msg, pk, sig)) (verifyIdeal7 (msg, pk, sig)) 220000
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles + 1 ≤ VERIFY_CYCLES_MAX) := by
  rw [initialState_verify7_eq]
  exact verify_simRun_aux msg pk sig _
    (initialState_verify_pc msg pk (padByte sig)) (initialState_verify_sp msg pk (padByte sig))
    (initialState_verify_sel msg pk (padByte sig))
    (initialState_verify_wotsZero msg pk (padByte sig) 0 (by decide))
    (initialState_verify_wotsZero msg pk (padByte sig) 1 (by decide))
    (initialState_verify_sigBytes msg pk (padByte sig))
    (fun k hk => initialState_verify_pk msg pk (padByte sig) k hk)
    (fun k hk => initialState_verify_msg msg pk (padByte sig) k hk)

/-- Lockstep simulation of the Tail7 verifier with the proved worst-case cycle count `VERIFY_CYCLES_MAX`. -/
theorem verify7_execSim_tight (input : Input submission7.sizes .verify) :
    ExecSim (fun e idealOut blks _calls =>
      (if e.exit = .success then some () else none) = idealOut ∧
      e.compressions = blks ∧
      e.cycles ≤ VERIFY_CYCLES_MAX)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission7 .verify input))
      (verifyIdeal7 input) := by
  rcases input with ⟨msg, pk, sig⟩
  refine (verify7_simRun msg pk sig).halt (by decide : 220000 + 1 ≤ CYCLE_LIMIT) ?_
  intro t idealOut c ⟨⟨hf, hx5, hout⟩, hcy⟩ _
  refine ⟨hf, hx5, ?_, rfl, hcy⟩
  by_cases h0 : t.getReg .x10 = 0#64
  · simpa [h0] using hout
  · simpa [h0] using hout

theorem verify7_cycles_max_le : VERIFY_CYCLES_MAX ≤ VERIFY7_CYCLES := by decide

/-- Lockstep simulation of the Tail7 verifier under `CYCLE_LIMIT` fuel, within `VERIFY7_CYCLES`. -/
theorem verify7_execSim (input : Input submission7.sizes .verify) :
    ExecSim (fun e idealOut blks _calls =>
      (if e.exit = .success then some () else none) = idealOut ∧
      e.compressions = blks ∧
      e.cycles ≤ VERIFY7_CYCLES)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission7 .verify input))
      (verifyIdeal7 input) :=
  (verify7_execSim_tight input).conseq fun _ _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, le_trans h3 verify7_cycles_max_le⟩

/-! ### Exported `Certificate` verification requirements of the Tail7 submission -/

private theorem run_verify_eval_fields (h : Hash) (sub : Submission) (input : Input sub.sizes .verify) :
    let e := evalWithAnswerFn h (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify input))
    (evalWithAnswerFn h (sub.run .verify input)).output = (if e.exit = .success then some () else none) ∧
    (evalWithAnswerFn h (sub.run .verify input)).compressions = e.compressions ∧
    (evalWithAnswerFn h (sub.run .verify input)).cycles = e.cycles := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact ⟨rfl, rfl, rfl⟩

private theorem calls_run_verify (h : Hash) (sub : Submission) (input : Input sub.sizes .verify) :
    calls h (sub.run .verify input) =
      hashCalls h (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify input)) := by
  unfold Submission.run
  rw [Security.FiniteTable.calls_bind]
  simp only [Security.FiniteTable.calls_pure, Nat.add_zero]
  rfl

private theorem idealProgram7_verify (input : Input submission7.sizes .verify) :
    idealProgram7 .verify input = verifyIdeal7 input := rfl

/-- The Tail7 verifier returns the output of `idealProgram7 .verify` on every oracle and input. -/
theorem verify7_output : OutputAt .verify := by
  intro h input
  rw [(run_verify_eval_fields h submission7 input).1, image_verify7, idealProgram7_verify]
  exact ((verify7_execSim input).eval h).1

/-- The Tail7 verifier spends exactly the compression blocks of `idealProgram7 .verify`. -/
theorem verify7_compressions : CompAt .verify := by
  intro h input
  rw [(run_verify_eval_fields h submission7 input).2.1, image_verify7, idealProgram7_verify]
  exact ((verify7_execSim input).eval h).2.1

/-- The Tail7 verifier makes the hash calls of `idealProgram7 .verify` (exactly; `≤` is what is asked). -/
theorem verify7_calls : CallsAt .verify := by
  intro h input
  rw [calls_run_verify, image_verify7, idealProgram7_verify]
  exact le_of_eq ((verify7_execSim input).hashCalls_eq h).symm

/-- Sharper than the claim: `≤ VERIFY_CYCLES_MAX = 569,000` cycles. -/
theorem verify7_cycles_tight : submission7.VerificationCycles VERIFY_CYCLES_MAX := by
  intro h input
  rw [(run_verify_eval_fields h submission7 input).2.2, image_verify7]
  exact ((verify7_execSim_tight input).eval h).2.2

/-- The claimed cycle bound `C = 577,400` (`200` cycles per signature byte). -/
theorem verify7_cycles : submission7.VerificationCycles VERIFY7_CYCLES :=
  fun h input => le_trans (verify7_cycles_tight h input) verify7_cycles_max_le

/-- `≤ 2,367` blocks: `5024 · 2367 ≤ 4121 · 2887`. -/
theorem verify7_compressionLimit : submission7.VerificationCompressionLimit := by
  intro h input
  rw [verify7_compressions h input, idealProgram7_verify]
  have hle : compBlocks h (verifyIdeal7 input) ≤ VERIFY_MAX_BLOCKS :=
    compBlocks_verifyIdeal7_le h input
  exact le_trans (Nat.mul_le_mul_left VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR hle)
    verify_blocks_le7

theorem verify7_termination : TermAt .verify :=
  fun h input => lt_of_le_of_lt (verify7_cycles h input) (by decide)

end ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
