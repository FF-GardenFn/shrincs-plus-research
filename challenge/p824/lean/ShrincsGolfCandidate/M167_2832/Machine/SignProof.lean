-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.Machine.SgTrialLoop
import ShrincsGolfCandidate.M167_2831.Machine.PilotSearch
import ShrincsGolfCandidate.M167_2831.Machine.PilotCompact

/-!
# `M167_2832` RV64IM Sign Bisimulation Proof, 2,831-byte pilot (`SignProof.lean`)

Proves exact RV64IM refinement of the pilot `signImage` (`10,636 B`) to the pilot
`M167_2832.Scheme.signIdeal : SecretKey → Message → OracleComp HashSpec (Option CompactSig)`:
the ordinary heap build, the stopped top search (exhaustion halts with failure before any salt
query), the accepted setup/trial loop on the frozen heap, and on success the Wide packer followed
by the in-place compaction, so the 2,831 bytes at `0x50` are `encodeCompactSig ps`.
- `sign_execSim` (exact lockstep `ExecSim` with `< CYCLE_LIMIT` cycles on EVERY oracle)
- `sign_output`, `sign_compBlocks`, `sign_cycles`, `sign_bounded`, `sign_termination`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
open ShrincsGolfCandidate.M167_2832.Machine.L3HeapLeaves
open ShrincsGolfCandidate.M167_2832.Machine.L3HeapProof
open ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsCumAProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.PackSigProof
open ShrincsGolfCandidate.M167_2832.Machine.SgTrialCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgTrialLoop
open ShrincsGolfCandidate.M167_2831.Machine.PilotSearch
open ShrincsGolfCandidate.M167_2831.Machine.PilotCompact

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

/-! ### 1. Symbolic Basic Blocks for `CODE_sg_start[0..64]` & `[175..181]` -/

private def sgSet0Blk : List (BitVec 32) := CODE_sg_start.take 2  -- `li a0, 0; j build_search`
private def sgSet1Blk : List (BitVec 32) := (CODE_sg_start.drop 2).take 9
private def sgSet2aBlk : List (BitVec 32) := (CODE_sg_start.drop 12).take 3
private def sgSet2bBlk : List (BitVec 32) := (CODE_sg_start.drop 15).take 3
private def sgSet3Blk : List (BitVec 32) := (CODE_sg_start.drop 19).take 7
private def sgSet4Blk : List (BitVec 32) := (CODE_sg_start.drop 27).take 4
private def sgSet5Blk : List (BitVec 32) := (CODE_sg_start.drop 33).take 20
private def sgSet6Blk : List (BitVec 32) := (CODE_sg_start.drop 54).take 11
private def sgFailBlk : List (BitVec 32) := (CODE_sg_start.drop 175).take 2
private def sgSuccBlk : List (BitVec 32) := (CODE_sg_start.drop 179).take 2
private def sgPackJBlk : List (BitVec 32) := (CODE_sg_start.drop 178).take 1  -- `j pack_compact`
private def sgExhJBlk  : List (BitVec 32) := (CODE_sg_tail.drop 32).take 1    -- `j sg_fail`
private def sgSelJBlk  : List (BitVec 32) := (CODE_sg_tail.drop 39).take 1    -- `j after_build`
private def sgCompJBlk : List (BitVec 32) := (CODE_sg_tail.drop 48).take 1    -- `j sg_ok`

shrincs_block sgSet0Sym := symRun {} sgSet0Blk 0x1000#64 5
shrincs_block sgSet1Sym := symRun {} sgSet1Blk 0x1000#64 14
shrincs_block sgSet2aSym := symRun {} sgSet2aBlk 0x1000#64 6
shrincs_block sgSet2bSym := symRun {} sgSet2bBlk 0x1000#64 6
shrincs_block sgSet3Sym := symRun {} sgSet3Blk 0x1000#64 12
shrincs_block sgSet4Sym := symRun {} sgSet4Blk 0x1000#64 8
shrincs_block sgSet5Sym := symRun {} sgSet5Blk 0x1000#64 25
shrincs_block sgSet6Sym := symRun {} sgSet6Blk 0x1000#64 16
shrincs_block sgFailSym := symRun {} sgFailBlk 0x1000#64 6
shrincs_block sgSuccSym := symRun {} sgSuccBlk 0x1000#64 6
shrincs_block sgPackJSym := symRun {} sgPackJBlk 0x1000#64 3
shrincs_block sgExhJSym  := symRun {} sgExhJBlk  0x1000#64 3
shrincs_block sgSelJSym  := symRun {} sgSelJBlk  0x1000#64 3
shrincs_block sgCompJSym := symRun {} sgCompJBlk 0x1000#64 3

private theorem sgIndepSet0 : allPcIndep sgSet0Blk = true := rfl
private theorem sgIndepSet1 : allPcIndep sgSet1Blk = true := rfl
private theorem sgIndepSet2a : allPcIndep sgSet2aBlk = true := rfl
private theorem sgIndepSet2b : allPcIndep sgSet2bBlk = true := rfl
private theorem sgIndepSet3 : allPcIndep sgSet3Blk = true := rfl
private theorem sgIndepSet4 : allPcIndep sgSet4Blk = true := rfl
private theorem sgIndepSet5 : allPcIndep sgSet5Blk = true := rfl
private theorem sgIndepSet6 : allPcIndep sgSet6Blk = true := rfl
private theorem sgIndepFail : allPcIndep sgFailBlk = true := rfl
private theorem sgIndepSucc : allPcIndep sgSuccBlk = true := rfl
private theorem sgIndepPackJ : allPcIndep sgPackJBlk = true := rfl
private theorem sgIndepExhJ  : allPcIndep sgExhJBlk  = true := rfl
private theorem sgIndepSelJ  : allPcIndep sgSelJBlk  = true := rfl
private theorem sgIndepCompJ : allPcIndep sgCompJBlk = true := rfl

private theorem sgPresSet0 : regFilePreserved [.x10] sgSet0Sym.res.st.regs = true := rfl
private theorem sgPresSet1 : regFilePreserved [.x8, .x9, .x10, .x11, .x12, .x18, .x19] sgSet1Sym.res.st.regs = true := rfl
private theorem sgPresSet2a : regFilePreserved [] sgSet2aSym.res.st.regs = true := rfl
private theorem sgPresSet2b : regFilePreserved [.x10, .x11, .x12] sgSet2bSym.res.st.regs = true := rfl
private theorem sgPresSet3 : regFilePreserved [.x10, .x11, .x12, .x13] sgSet3Sym.res.st.regs = true := rfl
private theorem sgPresSet4 : regFilePreserved [.x10, .x11, .x12, .x13] sgSet4Sym.res.st.regs = true := rfl
private theorem sgPresSet5 : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12] sgSet5Sym.res.st.regs = true := rfl
private theorem sgPresSet6 : regFilePreserved [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] sgSet6Sym.res.st.regs = true := rfl
private theorem sgPresFail : regFilePreserved [.x5, .x10] sgFailSym.res.st.regs = true := rfl
private theorem sgPresSucc : regFilePreserved [.x5, .x10] sgSuccSym.res.st.regs = true := rfl
private theorem sgPresPackJ : regFilePreserved [] sgPackJSym.res.st.regs = true := rfl
private theorem sgPresSelJ  : regFilePreserved [] sgSelJSym.res.st.regs = true := rfl
private theorem sgPresCompJ : regFilePreserved [] sgCompJSym.res.st.regs = true := rfl

private theorem sgMemSet0 : sgSet0Sym.res.st.mem = [] := rfl
private theorem sgMemSet1  : sgSet1Sym.res.st.mem  = [] := rfl
private theorem sgMemSet2b : sgSet2bSym.res.st.mem = [] := rfl
private theorem sgMemSet4 : sgSet4Sym.res.st.mem = [] := rfl
private theorem sgMemSet6 : sgSet6Sym.res.st.mem = [] := rfl
private theorem sgMemFail : sgFailSym.res.st.mem = [] := rfl
private theorem sgMemSucc : sgSuccSym.res.st.mem = [] := rfl
private theorem sgMemPackJ : sgPackJSym.res.st.mem = [] := rfl
private theorem sgMemExhJ  : sgExhJSym.res.st.mem = [] := rfl
private theorem sgMemSelJ  : sgSelJSym.res.st.mem = [] := rfl
private theorem sgMemCompJ : sgCompJSym.res.st.mem = [] := rfl

/-! ### 2. `initialState` Predicates & Small Pure Helpers -/

private def SkPrfInMem (s : MachineState) (skPrf : BitVec 128) : Prop :=
  s.getMem 0x0#64 = skPrf.extractLsb' 0 64 ∧
  s.getMem 0x8#64 = skPrf.extractLsb' 64 64

private theorem skPrfInMem_of_memEqOutside {rs : List (Nat × Nat)} {s t : MachineState} {skPrf : BitVec 128}
    (h : SkPrfInMem s skPrf) (hm : MemEqOutside rs s t) (hdisj : ∀ r ∈ rs, 0x10 ≤ r.1) :
    SkPrfInMem t skPrf :=
  ⟨(hm 0x0#64 (fun r hr => Or.inl (by have := hdisj r hr; simp; omega))).trans h.1,
   (hm 0x8#64 (fun r hr => Or.inl (by have := hdisj r hr; simp; omega))).trans h.2⟩

private theorem dp0Zeroed_of_memEqOutside {rs : List (Nat × Nat)} {s t : MachineState} {dpBase : Word}
    (h : Dp0Zeroed s dpBase) (hm : MemEqOutside rs s t) (hhi : dpBase.toNat + 0x18000 ≤ MEMORY_BYTES)
    (hdisj : ∀ r ∈ rs, dpBase.toNat + 0x18000 ≤ r.1 ∨ r.2 ≤ dpBase.toNat) :
    Dp0Zeroed t dpBase := fun off hoff => by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have ha : (dpBase + BitVec.ofNat 64 (8 * off)).toNat = dpBase.toNat + 8 * off := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hm _ (fun r hr => by rw [ha]; rcases hdisj r hr with h1 | h2; left; omega; right; omega)]
  exact h off hoff

private theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]; rfl

private theorem initialState_sign_pc (sk : SecretKey) (msg : Message) :
    (initialState submission .sign (sk, msg)).pc = 0x1000#64 := by
  unfold initialState inputBuffers
  dsimp only [submission, m167Layout, m167Images, List.foldl]
  rw [MachineState.pc_setReg, pc_writeBytesAsWords, pc_writeBytesAsWords, pc_writeBytesAsWords]; rfl

private theorem initialState_sign_sp (sk : SecretKey) (msg : Message) :
    (initialState submission .sign (sk, msg)).getReg .x2 = 0xfffbf0#64 := by
  unfold initialState; dsimp only [submission, m167Images]
  rw [dataBase_sign, MachineState.getReg_setReg_eq (by decide)]

private theorem initialState_sign_rodata (sk : SecretKey) (msg : Message) :
    RodataAt (initialState submission .sign (sk, msg)) := by
  unfold initialState inputBuffers
  dsimp only [submission, m167Layout, m167Images, List.foldl]
  rw [dataBase_sign]
  have h1 : RodataAt (initialMachine.writeBytesAsWords DATA_BASE rodataBytes) :=
    RodataAt.of_writeBytesAsWords initialMachine
  have h2 := h1.writeBytesAsWords_below (BitVec.ofNat 64 0) (bytes sk) (by simp [bytes, RODATA_LO])
  have h3 := h2.writeBytesAsWords_below (BitVec.ofNat 64 48) (bytes msg) (by simp [bytes, RODATA_LO])
  exact h3.setReg .x2 _

private theorem initialState_sign_sk_bytes (sk : SecretKey) (msg : Message) (i : Nat) (hi : i < 32) :
    (initialState submission .sign (sk, msg)).getByte (0x0#64 + BitVec.ofNat 64 i) = sk.extractLsb' (8 * i) 8 := by
  unfold initialState inputBuffers
  dsimp only [submission, m167Layout, m167Images, List.foldl]
  unfold MachineState.getByte; rw [MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne _ _ _ _ (fun k hk heq => by
    have hml : (bytes msg).length = 32 := by simp [bytes]
    rw [hml] at hk
    have h1 := congrArg BitVec.toNat heq
    rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_add] at h1
    simp only [BitVec.toNat_ofNat] at h1; omega)]
  exact getByte_writeBytesAsWords_bytes _ 0#64 sk (by decide) (by decide) i hi

private theorem initialState_sign_skPrf (sk : SecretKey) (msg : Message) :
    SkPrfInMem (initialState submission .sign (sk, msg)) (skPrfOf sk) := by
  set s0 := initialState submission .sign (sk, msg)
  have hb := initialState_sign_sk_bytes sk msg
  have hw0 := getMem_of_getByte s0 0x0#64 sk (by decide) (by decide) hb 0 (by decide)
  have hw1 := getMem_of_getByte s0 0x0#64 sk (by decide) (by decide) hb 1 (by decide)
  rw [show (0x0#64 : Word) + BitVec.ofNat 64 (8 * 0) = 0x0#64 from by decide] at hw0
  rw [show (0x0#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x8#64 from by decide] at hw1
  refine ⟨hw0.trans ?_, hw1.trans ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skPrfOf, hi, show i < 128 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skPrfOf, hi, show 64 + i < 128 by omega]

private theorem initialState_sign_skSeed (sk : SecretKey) (msg : Message) :
    SkSeedInMem (initialState submission .sign (sk, msg)) (skSeedOf sk) := by
  set s0 := initialState submission .sign (sk, msg)
  have hb := initialState_sign_sk_bytes sk msg
  have hw2 := getMem_of_getByte s0 0x0#64 sk (by decide) (by decide) hb 2 (by decide)
  have hw3 := getMem_of_getByte s0 0x0#64 sk (by decide) (by decide) hb 3 (by decide)
  rw [show (0x0#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x10#64 from by decide] at hw2
  rw [show (0x0#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x18#64 from by decide] at hw3
  refine ⟨hw2.trans ?_, hw3.trans ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skSeedOf, hi, show i < 128 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skSeedOf, hi, show 64 + i < 128 by omega, show 128 + (64 + i) = 192 + i by omega]

private theorem initialState_sign_msg (sk : SecretKey) (msg : Message) :
    MsgInMem (initialState submission .sign (sk, msg)) msg := by
  set s0 := initialState submission .sign (sk, msg)
  have hb : ∀ i < 32, s0.getByte (0x30#64 + BitVec.ofNat 64 i) = msg.extractLsb' (8 * i) 8 := fun i hi => by
    unfold s0 initialState inputBuffers
    dsimp only [submission, m167Layout, m167Images, List.foldl]
    unfold MachineState.getByte; rw [MachineState.getMem_setReg]
    exact getByte_writeBytesAsWords_bytes _ 0x30#64 msg (by decide) (by decide) i hi
  have hw0 := getMem_of_getByte s0 0x30#64 msg (by decide) (by decide) hb 0 (by decide)
  have hw1 := getMem_of_getByte s0 0x30#64 msg (by decide) (by decide) hb 1 (by decide)
  have hw2 := getMem_of_getByte s0 0x30#64 msg (by decide) (by decide) hb 2 (by decide)
  have hw3 := getMem_of_getByte s0 0x30#64 msg (by decide) (by decide) hb 3 (by decide)
  rw [show (0x30#64 : Word) + BitVec.ofNat 64 (8 * 0) = 0x30#64 from by decide] at hw0
  rw [show (0x30#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x38#64 from by decide] at hw1
  rw [show (0x30#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x40#64 from by decide] at hw2
  rw [show (0x30#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x48#64 from by decide] at hw3
  exact ⟨hw0, hw1, hw2, hw3⟩

private theorem initialState_sign_zero (sk : SecretKey) (msg : Message)
    (a : Word) (hlo : 0x50 ≤ a.toNat) (hhi : a.toNat < RODATA_LO) :
    (initialState submission .sign (sk, msg)).getMem a = 0#64 := by
  unfold initialState inputBuffers
  dsimp only [submission, m167Layout, m167Images, List.foldl]
  rw [dataBase_sign, MachineState.getMem_setReg]
  have hroL : signImage.data.length = 1040 := rodataBytes_length
  have hskL : (bytes sk).length = 32 := by simp [bytes]
  have hmsgL : (bytes msg).length = 32 := by simp [bytes]
  rw [getMem_writeBytesAsWords_ne _ _ _ a (fun k hk heq => by
      rw [hmsgL] at hk; have h1 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1; omega),
    getMem_writeBytesAsWords_ne _ _ _ a (fun k hk heq => by
      rw [hskL] at hk; have h1 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1; omega),
    getMem_writeBytesAsWords_ne _ _ _ a (fun k hk heq => by
      rw [hroL] at hk; have h1 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
      unfold RODATA_LO at hhi; omega)]
  rfl

private theorem node_lo_hi_toNat {nd : Node} (h128 : nd.toNat < 2 ^ 128) :
    (nd.extractLsb' 0 64).toNat + (nd.extractLsb' 64 64).toNat * 2 ^ 64 = nd.toNat := by
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : nd.toNat / 2 ^ 64 < 2 ^ 64)]
  omega

private theorem rOfAns_words (ans : BitVec 256) :
    ans.extractLsb' 0 64 = BitVec.ofNat 64 ((rOfAns ans).toNat % 2 ^ 64) ∧
    (((ans.extractLsb' 64 64) <<< ((32#64 : Word).toNat % 64)) >>> ((32#64 : Word).toNat % 64)) =
      BitVec.ofNat 64 ((rOfAns ans).toNat / 2 ^ 64) := by
  have hrN : (rOfAns ans).toNat = ans.toNat % 2 ^ 96 := by
    unfold rOfAns R_BITS; rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), hrN,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 64 ≤ 96))]
  · apply BitVec.eq_of_toNat_eq
    rw [show (32#64 : Word).toNat % 64 = 32 from rfl, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
      BitVec.extractLsb'_toNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_of_lt (by have := (rOfAns ans).isLt; omega), hrN]
    set q := ans.toNat / 2 ^ 64
    have hL : (q % 2 ^ 64 * 2 ^ 32 % 2 ^ 64) / 2 ^ 32 = q % 2 ^ 32 := by
      have h64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
      have hm : (q % 2 ^ 64 * 2 ^ 32) % 2 ^ 64 = ((q % 2 ^ 64) % 2 ^ 32) * 2 ^ 32 := by
        rw [show (q % 2 ^ 64 * 2 ^ 32) % 2 ^ 64 = (q % 2 ^ 64 * 2 ^ 32) % (2 ^ 32 * 2 ^ 32) by rw [h64]]
        exact Nat.mul_mod_mul_right (2 ^ 32) (q % 2 ^ 64) (2 ^ 32)
      rw [hm, Nat.mul_div_cancel _ (by decide), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
    have hR : ans.toNat % 2 ^ 96 / 2 ^ 64 = q % 2 ^ 32 := by
      rw [show (2 : Nat) ^ 96 = 2 ^ 32 * 2 ^ 64 by decide, Nat.mod_mul_left_div_self]
    exact hL.trans hR.symm

/-! ### 3. Deterministic Setup Mid-Section (`CODE_sg_start[2..52]`) -/

private theorem sg_setup_mid {image : Image} (hc : SignCode image)
    (skPrf skSeed : BitVec 128) (msg : Message) (l3Heap : L3Heap) (hl3M : L3HeapInMerkle l3Heap)
    (s : MachineState) (hpc : s.pc = 0x1008#64) (hsp : s.getReg .x2 = 0xfffbf0#64)
    (hro : RodataAt s) (hprf : SkPrfInMem s skPrf) (hsk : SkSeedInMem s skSeed) (hmsg : MsgInMem s msg)
    (hl3 : L3HeapInMem s l3Heap) (hzA : Dp0Zeroed s ADDR_DP0_A) (hzB : Dp0Zeroed s ADDR_DP0_B)
    (hb3 : BadL3InMem s []) (hb2 : BadL2InMem s []) :
    ∃ st cyc t, Steps image s st cyc t ∧ st ≤ 130000 ∧ cyc ≤ 130000 ∧
      t.pc = 0x10d4#64 ∧ t.getReg .x2 = 0xfffbf0#64 ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = 0x1040#64 ∧
      hashInput t = wirePrfMsg skPrf msg ∧
      RodataAt t ∧ SkSeedInMem t skSeed ∧ MsgInMem t msg ∧ L3HeapInMem t l3Heap ∧ TopTargetInMem t l3Heap ∧
      Dp0TableAt t ADDR_DP0_A 11 43 419 ∧ Dp0TableAt t ADDR_DP0_B 11 53 471 ∧ CumATableAt t ∧
      BadL3InMem t [] ∧ BadL2InMem t [] := by
  have hL : NodeAt s 0x50040#64 l3Heap.topLeft := by
    have h := (hl3.2 8 (by decide)).2 0 (by decide)
    simpa [L3Heap.topLeft, ADDR_L3_HEAP] using h
  have hR : NodeAt s 0x50060#64 l3Heap.topRight := by
    have h := (hl3.2 8 (by decide)).2 1 (by decide)
    simpa [L3Heap.topRight, ADDR_L3_HEAP] using h
  have hTmRo : s.getMem 0xfffe20#64 = BitVec.ofNat 64 HMSG_T_MSG := by
    have h := hro.hmsgConsts.2.2.2.2.2.2.1; simpa [DATA_BASE, RO_HMSG_CONSTS] using h
  -- 1. `sgSet1` (`2..10`) + `jal divmod_128_64` (`11`, topLeft)
  have hst1 := symRun_reloc sgSet1Sym sgIndepSet1 (CodeAt.sub hc.sg 2 9 (by decide)) s (by rw [hpc]; decide) (by trivial)
  set s1 := sgSet1Sym.res.st.toState s (sgSet1Sym.res.pc.eval s + ((0x1000#64 + BitVec.ofNat 64 (4 * 2)) - 0x1000#64))
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil sgMemSet1 s _
  have hs1pr : RegsPreserved [.x8, .x9, .x10, .x11, .x12, .x18, .x19] s s1 := regsPreserved_of_sym sgPresSet1 s _
  have hs1pc : s1.pc = 0x102c#64 := by rw [SymState.toState_pc]; dsimp only [sgSet1Sym.res, E.eval]; decide
  have hjal1 := sg_jal hc.sg 11 0x1cd000ef#32 0x9cc#21 rfl rfl s1 (by rw [hs1pc]; decide)
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x9cc#21)
  have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs1m]
  have hs2r : RegsPreserved [.x1] s1 s2 := fun r hr => by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  obtain ⟨s3, stD1, cycD1, hstD1Le, hcycD1Le, hstD1, hs3pc, hs3_10, hs3_11, hs3_12, hs3pr2, hs3m2⟩ :=
    divmod128_64_spec hc.dm128 s2 (by dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide)
      (l3Heap.topLeft.extractLsb' 0 64) (l3Heap.topLeft.extractLsb' 64 64) HMSG_T_MSG (by decide) (by decide)
      (by rw [hs2r .x10 (by simp), SymState.toState_getReg]; dsimp only [sgSet1Sym.res, RegFile.get, E.eval, Addr.eval]; exact hL.1)
      (by rw [hs2r .x11 (by simp), SymState.toState_getReg]; dsimp only [sgSet1Sym.res, RegFile.get, E.eval, Addr.eval]; exact hL.2.1)
      (by rw [hs2r .x12 (by simp), SymState.toState_getReg]; dsimp only [sgSet1Sym.res, RegFile.get, E.eval, Addr.eval]; exact hTmRo)
  rw [node_lo_hi_toNat (inMerkle_lt128 hl3M.topLeft_inMerkle)] at hs3_10 hs3_11 hs3_12
  have hs3pc' : s3.pc = 0x1030#64 := by
    rw [hs3pc]; dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]; decide
  have hs3m : ∀ a, s3.getMem a = s.getMem a := fun a => (hs3m2 a).trans (hs2m a)
  have hs3_8 : s3.getReg .x8 = 0x50000#64 := (hs3pr2 .x8 (by decide)).trans ((hs2r .x8 (by simp)).trans (by rw [SymState.toState_getReg]; rfl))
  have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 HMSG_T_MSG :=
    (hs3pr2 .x18 (by decide)).trans ((hs2r .x18 (by simp)).trans (by rw [SymState.toState_getReg]; dsimp only [sgSet1Sym.res, RegFile.get, E.eval, Addr.eval]; exact hTmRo))
  have hs3_19 : s3.getReg .x19 = 0x1380#64 := (hs3pr2 .x19 (by decide)).trans ((hs2r .x19 (by simp)).trans (by rw [SymState.toState_getReg]; rfl))
  -- 2. `sgSet2a` (`12..14`) + `sgSet2b` (`15..17`) + `jal divmod_128_64` (`18`, topRight)
  have hst2a := symRun_reloc sgSet2aSym sgIndepSet2a (CodeAt.sub hc.sg 12 3 (by decide)) s3 (by rw [hs3pc']; decide)
    (by dsimp only [Result.obligs, Oblig.all, sgSet2aSym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs3_19]; decide)
  set s4a := sgSet2aSym.res.st.toState s3 (sgSet2aSym.res.pc.eval s3 + ((0x1000#64 + BitVec.ofNat 64 (4 * 12)) - 0x1000#64))
  have hs4apc : s4a.pc = 0x103c#64 := by rw [SymState.toState_pc]; dsimp only [sgSet2aSym.res, E.eval]; decide
  have hs4apr : RegsPreserved [] s3 s4a := regsPreserved_of_sym sgPresSet2a s3 _
  have hs4am3 : MemEqOutside [(0x1380, 0x13a0)] s3 s4a := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [sgSet2aSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (dsimp only [Addr.eval, E.eval]; rw [hs3_19]; intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; simp at h))
  have hs4a_8 : s4a.getReg .x8 = 0x50000#64 := (hs4apr .x8 (by simp)).trans hs3_8
  have hst2b := symRun_reloc sgSet2bSym sgIndepSet2b (CodeAt.sub hc.sg 15 3 (by decide)) s4a (by rw [hs4apc]; decide)
    (by dsimp only [Result.obligs, Oblig.all, sgSet2bSym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs4a_8]; decide)
  set s4 := sgSet2bSym.res.st.toState s4a (sgSet2bSym.res.pc.eval s4a + ((0x1000#64 + BitVec.ofNat 64 (4 * 15)) - 0x1000#64))
  have hst2 := hst2a.trans hst2b
  have hs4pc : s4.pc = 0x1048#64 := by rw [SymState.toState_pc]; dsimp only [sgSet2bSym.res, E.eval]; decide
  have hs4pr3 : RegsPreserved [.x10, .x11, .x12] s3 s4 :=
    (hs4apr.sgWeaken (by simp)).sgComp (regsPreserved_of_sym sgPresSet2b s4a _)
  have hs4m4a : ∀ a, s4.getMem a = s4a.getMem a := SymState.memEq_of_nil sgMemSet2b s4a _
  have hs4m3 : MemEqOutside [(0x1380, 0x13a0)] s3 s4 := fun a ha => (hs4m4a a).trans (hs4am3 a ha)
  have hs4_t1 : s4.getMem 0x1380#64 = BitVec.ofNat 64 (authTopStrip l3Heap.topLeft).2 ∧
      s4.getMem 0x1390#64 = BitVec.ofNat 64 ((authTopStrip l3Heap.topLeft).1 % 2 ^ 64) ∧
      s4.getMem 0x1398#64 = BitVec.ofNat 64 ((authTopStrip l3Heap.topLeft).1 / 2 ^ 64) := by
    refine ⟨(hs4m4a _).trans ?_, (hs4m4a _).trans ?_, (hs4m4a _).trans ?_⟩
    · rw [SymState.toState_getMem]; simp only [sgSet2aSym.res, memEval, Addr.eval, E.eval, hs3_19, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]; exact hs3_12
    · rw [SymState.toState_getMem]; simp only [sgSet2aSym.res, memEval, Addr.eval, E.eval, hs3_19, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]; exact hs3_10
    · rw [SymState.toState_getMem]; simp only [sgSet2aSym.res, memEval, Addr.eval, E.eval, hs3_19, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]; exact hs3_11
  have hjal2 := sg_jal hc.sg 18 0x1b1000ef#32 0x9b0#21 rfl rfl s4 (by rw [hs4pc]; decide)
  set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 0x9b0#21)
  have hs5m4 : ∀ a, s5.getMem a = s4.getMem a := fun a => by dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs5r : RegsPreserved [.x1] s4 s5 := fun r hr => by
    dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  obtain ⟨s6, stD2, cycD2, hstD2Le, hcycD2Le, hstD2, hs6pc, hs6_10, hs6_11, hs6_12, hs6pr5, hs6m5⟩ :=
    divmod128_64_spec hc.dm128 s5 (by dsimp only [s5, MachineState.setPC]; rw [hs4pc]; decide)
      (l3Heap.topRight.extractLsb' 0 64) (l3Heap.topRight.extractLsb' 64 64) HMSG_T_MSG (by decide) (by decide)
      (by rw [hs5r .x10 (by simp), SymState.toState_getReg]; dsimp only [sgSet2bSym.res, RegFile.get, E.eval, Addr.eval]
          rw [hs4a_8, hs4am3 _ (fun r hr => by simp at hr; subst hr; right; decide), hs3m]; exact hR.1)
      (by rw [hs5r .x11 (by simp), SymState.toState_getReg]; dsimp only [sgSet2bSym.res, RegFile.get, E.eval, Addr.eval]
          rw [hs4a_8, hs4am3 _ (fun r hr => by simp at hr; subst hr; right; decide), hs3m]; exact hR.2.1)
      (by rw [hs5r .x12 (by simp), SymState.toState_getReg]; dsimp only [sgSet2bSym.res, RegFile.get, E.eval]
          exact (hs4apr .x18 (by simp)).trans hs3_18)
  rw [node_lo_hi_toNat (inMerkle_lt128 hl3M.topRight_inMerkle)] at hs6_10 hs6_11 hs6_12
  have hs6pc' : s6.pc = 0x104c#64 := by
    rw [hs6pc]; dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs4pc]; decide
  have hs6m4 : ∀ a, s6.getMem a = s4.getMem a := fun a => (hs6m5 a).trans (hs5m4 a)
  have hs6_19 : s6.getReg .x19 = 0x1380#64 := (hs6pr5 .x19 (by decide)).trans ((hs5r .x19 (by simp)).trans ((hs4pr3 .x19 (by simp)).trans hs3_19))
  -- 3. `sgSet3` (`19..25`) -> establishes `TopTargetInMem` + `jal build_dp0_only` A (`26`)
  have hst3 := symRun_reloc sgSet3Sym sgIndepSet3 (CodeAt.sub hc.sg 19 7 (by decide)) s6 (by rw [hs6pc']; decide)
    (by dsimp only [Result.obligs, Oblig.all, sgSet3Sym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs6_19]; decide)
  set s7 := sgSet3Sym.res.st.toState s6 (sgSet3Sym.res.pc.eval s6 + ((0x1000#64 + BitVec.ofNat 64 (4 * 19)) - 0x1000#64))
  have hs7pc : s7.pc = 0x1068#64 := by rw [SymState.toState_pc]; dsimp only [sgSet3Sym.res, E.eval]; decide
  have hs7pr6 : RegsPreserved [.x10, .x11, .x12, .x13] s6 s7 := regsPreserved_of_sym sgPresSet3 s6 _
  have hs7m6 : MemEqOutside [(0x1388, 0x1390), (0x13a0, 0x13b0)] s6 s7 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [sgSet3Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl
    · dsimp only [Addr.eval, E.eval]; rw [hs6_19]; intro heq; subst heq; rcases ha (0x13a0, 0x13b0) (by simp) with h | h <;> (dsimp only at h; simp at h)
    · dsimp only [Addr.eval, E.eval]; rw [hs6_19]; intro heq; subst heq; rcases ha (0x13a0, 0x13b0) (by simp) with h | h <;> (dsimp only at h; simp at h)
    · dsimp only [Addr.eval, E.eval]; rw [hs6_19]; intro heq; subst heq; rcases ha (0x1388, 0x1390) (by simp) with h | h <;> (dsimp only at h; simp at h)
  have hs7m : MemEqOutside [(0x1380, 0x13b0)] s s7 := fun a ha => by
    have ha' := ha (0x1380, 0x13b0) (by simp)
    rw [hs7m6 a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> exact Or.elim ha' (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
      hs6m4 a, hs4m3 a (fun r hr => by simp at hr; subst hr; exact Or.elim ha' (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), hs3m a]
  have hs7_top : TopTargetInMem s7 l3Heap := by
    refine ⟨(hs7m6 0x1380#64 (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (left; decide))).trans ((hs6m4 _).trans hs4_t1.1), ?_,
      (hs7m6 0x1390#64 (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; decide)).trans ((hs6m4 _).trans hs4_t1.2.1),
      (hs7m6 0x1398#64 (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; decide)).trans ((hs6m4 _).trans hs4_t1.2.2), ?_, ?_⟩
    · rw [SymState.toState_getMem]; simp only [sgSet3Sym.res, memEval, Addr.eval, E.eval, hs6_19, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]; exact hs6_12
    · rw [SymState.toState_getMem]; simp only [sgSet3Sym.res, memEval, Addr.eval, E.eval, hs6_19, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]; exact hs6_10
    · rw [SymState.toState_getMem]; simp only [sgSet3Sym.res, memEval, Addr.eval, E.eval, hs6_19, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]; exact hs6_11
  have hs7_sp : s7.getReg .x2 = 0xfffbf0#64 :=
    (hs7pr6 .x2 (by simp)).trans ((hs6pr5 .x2 (by decide)).trans ((hs5r .x2 (by simp)).trans ((hs4pr3 .x2 (by simp)).trans ((hs3pr2 .x2 (by decide)).trans ((hs2r .x2 (by simp)).trans ((hs1pr .x2 (by simp)).trans hsp))))))
  have hjalA := sg_jal hc.sg 26 0x4ad000ef#32 0xcac#21 rfl rfl s7 (by rw [hs7pc]; decide)
  set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 0xcac#21)
  have hs8m7 : ∀ a, s8.getMem a = s7.getMem a := fun a => by dsimp only [s8]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs8r : RegsPreserved [.x1] s7 s8 := fun r hr => by
    dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  obtain ⟨stA, cycA, s9, hstA, hcycA, hs9pc, hs9pr8, hs9m8, hs9_dpA⟩ :=
    buildDp0Only_spec hc.dp0 11 43 419 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) s8 (by dsimp only [s8, MachineState.setPC]; rw [hs7pc]; decide)
      (dp0Zeroed_of_memEqOutside hzA (fun a ha => (hs8m7 a).trans (hs7m a ha)) (by decide) (fun r hr => by simp at hr; subst hr; right; decide))
      (by rw [hs8r .x10 (by simp), SymState.toState_getReg]; rfl)
      (by rw [hs8r .x11 (by simp), SymState.toState_getReg]; rfl)
      (by rw [hs8r .x12 (by simp), SymState.toState_getReg]; rfl)
      (by rw [hs8r .x13 (by simp), SymState.toState_getReg]; rfl)
  have hstA_le : stA ≤ cycA := steps_le_cycles hstA
  have hs9pc' : s9.pc = 0x106c#64 := by
    rw [hs9pc]; dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs7pc]; decide
  have hs9m7 : MemEqOutside [dp0Range ADDR_DP0_A] s7 s9 := fun a ha => (hs9m8 a ha).trans (hs8m7 a)
  -- 4. `sgSet4` (`27..30`) + `jal build_dp0_only` B (`31`) + `jal build_cum_a` (`32`)
  have hst4 := symRun_reloc sgSet4Sym sgIndepSet4 (CodeAt.sub hc.sg 27 4 (by decide)) s9 (by rw [hs9pc']; decide) (by trivial)
  set s10 := sgSet4Sym.res.st.toState s9 (sgSet4Sym.res.pc.eval s9 + ((0x1000#64 + BitVec.ofNat 64 (4 * 27)) - 0x1000#64))
  have hs10pc : s10.pc = 0x107c#64 := by rw [SymState.toState_pc]; dsimp only [sgSet4Sym.res, E.eval]; decide
  have hs10m9 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil sgMemSet4 s9 _
  have hs10pr9 : RegsPreserved [.x10, .x11, .x12, .x13] s9 s10 := regsPreserved_of_sym sgPresSet4 s9 _
  have hjalB := sg_jal hc.sg 31 0x499000ef#32 0xc98#21 rfl rfl s10 (by rw [hs10pc]; decide)
  set s11 := (s10.setReg .x1 (s10.pc + 4#64)).setPC (s10.pc + signExtend21 0xc98#21)
  have hs11m9 : ∀ a, s11.getMem a = s9.getMem a := fun a => by dsimp only [s11]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs10m9]
  have hs11r : RegsPreserved [.x1] s10 s11 := fun r hr => by
    dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  obtain ⟨stB, cycB, s12, hstB, hcycB, hs12pc, hs12pr11, hs12m11, hs12_dpB⟩ :=
    buildDp0Only_spec hc.dp0 11 53 471 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) s11 (by dsimp only [s11, MachineState.setPC]; rw [hs10pc]; decide)
      (dp0Zeroed_of_memEqOutside
        (dp0Zeroed_of_memEqOutside hzB hs7m (by decide) (fun r hr => by simp at hr; subst hr; right; decide))
        (fun a ha => (hs11m9 a).trans (hs9m7 a ha)) (by decide) (fun r hr => by simp at hr; subst hr; right; decide))
      (by rw [hs11r .x10 (by simp), SymState.toState_getReg]; rfl)
      (by rw [hs11r .x11 (by simp), SymState.toState_getReg]; rfl)
      (by rw [hs11r .x12 (by simp), SymState.toState_getReg]; rfl)
      (by rw [hs11r .x13 (by simp), SymState.toState_getReg]; rfl)
  have hstB_le : stB ≤ cycB := steps_le_cycles hstB
  have hs12pc' : s12.pc = 0x1080#64 := by
    rw [hs12pc]; dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs10pc]; decide
  have hs12m9 : MemEqOutside [dp0Range ADDR_DP0_B] s9 s12 := fun a ha => (hs12m11 a ha).trans (hs11m9 a)
  have hs12_dpA : Dp0TableAt s12 ADDR_DP0_A 11 43 419 :=
    hs9_dpA.of_memEqOutside hs12m9 le_rfl (by decide) (by decide) (fun r hr => by simp at hr; subst hr; left; decide)
  have hjalC := sg_jal hc.sg 32 0x571000ef#32 0xd70#21 rfl rfl s12 (by rw [hs12pc']; decide)
  set s13 := (s12.setReg .x1 (s12.pc + 4#64)).setPC (s12.pc + signExtend21 0xd70#21)
  have hs13m12 : ∀ a, s13.getMem a = s12.getMem a := fun a => by dsimp only [s13]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs13r : RegsPreserved [.x1] s12 s13 := fun r hr => by
    dsimp only [s13]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  obtain ⟨stC, cycC, s14, hstC, hcycC, hs14pc, hs14pr13, hs14m13, hs14_cum⟩ :=
    buildCumA_spec hc.cuma s13 (by dsimp only [s13, MachineState.setPC]; rw [hs12pc']; decide)
      (hs12_dpA.of_memEqOutside (ranges := []) (fun a _ => hs13m12 a) le_rfl (by decide) (by decide) (by simp))
  have hstC_le : stC ≤ cycC := steps_le_cycles hstC
  have hs14pc' : s14.pc = 0x1084#64 := by
    rw [hs14pc]; dsimp only [s13]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs12pc']; decide
  have hs14m12 : MemEqOutside [cumARange] s12 s14 := fun a ha => (hs14m13 a ha).trans (hs13m12 a)
  have hs14m7 : MemEqOutside [dp0Range ADDR_DP0_A, dp0Range ADDR_DP0_B, cumARange] s7 s14 := fun a ha => by
    rw [hs14m12 a (fun r hr => by simp at hr; subst hr; exact ha cumARange (by simp)),
      hs12m9 a (fun r hr => by simp at hr; subst hr; exact ha (dp0Range ADDR_DP0_B) (by simp)),
      hs9m7 a (fun r hr => by simp at hr; subst hr; exact ha (dp0Range ADDR_DP0_A) (by simp))]
  have hs14m : MemEqOutside [(0x1380, 0x13b0), dp0Range ADDR_DP0_A, dp0Range ADDR_DP0_B, cumARange] s s14 := fun a ha => by
    rw [hs14m7 a (fun r hr => ha r (by simp at hr ⊢; tauto)),
      hs7m a (fun r hr => by simp at hr; subst hr; exact ha (0x1380, 0x13b0) (by simp))]
  have hs14_prf : SkPrfInMem s14 skPrf :=
    skPrfInMem_of_memEqOutside hprf hs14m (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide)
  have hs14_msg : MsgInMem s14 msg :=
    msgInMem_of_memEqOutside hmsg hs14m (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (left; decide))
  -- 5. `sgSet5` (`33..52`): build `wirePrfMsg skPrf msg` in `0x1000..0x1040`
  have hst5 := symRun_reloc sgSet5Sym sgIndepSet5 (CodeAt.sub hc.sg 33 20 (by decide)) s14 (by rw [hs14pc']; decide) (by trivial)
  set s15 := sgSet5Sym.res.st.toState s14 (sgSet5Sym.res.pc.eval s14 + ((0x1000#64 + BitVec.ofNat 64 (4 * 33)) - 0x1000#64))
  have hs15pc : s15.pc = 0x10d4#64 := by rw [SymState.toState_pc]; dsimp only [sgSet5Sym.res, E.eval]; decide
  have hs15pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s14 s15 := regsPreserved_of_sym sgPresSet5 s14 _
  have hs15m14 : MemEqOutside [(0x1000, 0x1040)] s14 s15 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [sgSet5Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; simp at h))
  have hs15m : MemEqOutside [(0x1000, 0x1040), (0x1380, 0x13b0), dp0Range ADDR_DP0_A, dp0Range ADDR_DP0_B, cumARange] s s15 := fun a ha => by
    rw [hs15m14 a (fun r hr => by simp at hr; subst hr; exact ha (0x1000, 0x1040) (by simp)),
      hs14m a (fun r hr => ha r (by simp at hr ⊢; tauto))]
  have hs15_10 : s15.getReg .x10 = 0x1000#64 := by rw [SymState.toState_getReg]; rfl
  have hs15_11 : s15.getReg .x11 = 64#64 := by rw [SymState.toState_getReg]; rfl
  have hq : hashInput s15 = wirePrfMsg skPrf msg := by
    unfold wirePrfMsg
    refine hashInput_eq_mkQuery s15 0x1000#64 1 le_rfl _ hs15_10 hs15_11 (by decide) (by decide) (fun j hj => ?_)
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j'
    · rw [SymState.toState_getMem]; dsimp only [sgSet5Sym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte]; rfl
    · rw [SymState.toState_getMem]; dsimp only [sgSet5Sym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte, E.eval]; exact hs14_prf.1
    · rw [SymState.toState_getMem]; dsimp only [sgSet5Sym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte, E.eval]; exact hs14_prf.2
    · rw [SymState.toState_getMem]; dsimp only [sgSet5Sym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte, E.eval]; exact hs14_msg.1
    · rw [SymState.toState_getMem]; dsimp only [sgSet5Sym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte, E.eval]; exact hs14_msg.2.1
    · rw [SymState.toState_getMem]; dsimp only [sgSet5Sym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte, E.eval]; exact hs14_msg.2.2.1
    · rw [SymState.toState_getMem]; dsimp only [sgSet5Sym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte, E.eval]; exact hs14_msg.2.2.2
    · rw [show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 7) = 0x1038#64 from rfl, SymState.toState_getMem]
      simp only [sgSet5Sym.res, memEval, Addr.eval, BitVec.reduceEq, ↓reduceIte]; rfl
    · omega
  have hs15_sp : s15.getReg .x2 = 0xfffbf0#64 :=
    (hs15pr .x2 (by simp)).trans ((hs14pr13 .x2 (by decide)).trans ((hs13r .x2 (by simp)).trans ((hs12pr11 .x2 (by decide)).trans ((hs11r .x2 (by simp)).trans ((hs10pr9 .x2 (by simp)).trans ((hs9pr8 .x2 (by decide)).trans ((hs8r .x2 (by simp)).trans hs7_sp)))))))
  have hs15m7 : MemEqOutside [(0x1000, 0x1040), dp0Range ADDR_DP0_A, dp0Range ADDR_DP0_B, cumARange] s7 s15 := fun a ha => by
    rw [hs15m14 a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ha (0x1000, 0x1040) (by simp)),
      hs14m7 a (fun r hr => ha r (List.mem_cons_of_mem _ hr))]
  have hs15m12 : MemEqOutside [(0x1000, 0x1040), cumARange] s12 s15 := fun a ha => by
    rw [hs15m14 a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ha (0x1000, 0x1040) (by simp)),
      hs14m12 a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ha cumARange (by simp))]
  have hall := (((((((((((hst1.trans hjal1).trans hstD1).trans hst2).trans hjal2).trans hstD2).trans hst3).trans hjalA).trans hstA).trans hst4).trans hjalB).trans hstB).trans hjalC
  refine ⟨_, _, s15, (hall.trans hstC).trans hst5,
    by dsimp only [sgSet1Sym.res, sgSet2aSym.res, sgSet2bSym.res, sgSet3Sym.res, sgSet4Sym.res, sgSet5Sym.res]; omega,
    by dsimp only [sgSet1Sym.res, sgSet2aSym.res, sgSet2bSym.res, sgSet3Sym.res, sgSet4Sym.res, sgSet5Sym.res]; omega,
    hs15pc, hs15_sp, by rw [SymState.toState_getReg]; rfl, hs15_10, hs15_11, by rw [SymState.toState_getReg]; rfl, hq,
    hro.of_memEqOutside hs15m (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide),
    hsk.of_memEqOutside hs15m (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (left; decide))
      (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (left; decide)),
    msgInMem_of_memEqOutside hmsg hs15m (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (left; decide)),
    l3HeapInMem_of_memEqOutside hl3 hs15m (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (right; decide)),
    topTargetInMem_of_memEqOutside hs7_top hs15m7
      (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide)),
    hs12_dpA.of_memEqOutside hs15m12 le_rfl (by decide) (by decide)
      (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; decide),
    hs12_dpB.of_memEqOutside hs15m12 le_rfl (by decide) (by decide)
      (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; decide),
    hs14_cum.of_memEqOutside hs15m14 (fun r hr => by simp at hr; subst hr; right; decide),
    badL3InMem_of_memEqOutside hb3 hs15m (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (right; decide)),
    badL2InMem_of_memEqOutside hb2 hs15m (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (right; decide))⟩

/-! ### 4. Top-Level `sign_execSim` & Required Exports -/

private theorem execSim_map_right {α β : Type} (f : α → β)
    {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec α}
    (h : ExecSim (fun e a blks calls => R e (f a) blks calls) exec ideal) :
    ExecSim R exec (f <$> ideal) := by
  have aux : ∀ (R' : Execution → α → Nat → Nat → Prop) (ex : OracleComp HashSpec Execution) (id : OracleComp HashSpec α),
      ExecSim R' ex id → ∀ (R0 : Execution → β → Nat → Nat → Prop),
        (∀ e a blks calls, R' e a blks calls → R0 e (f a) blks calls) →
        ExecSim R0 ex (f <$> id) := by
    intro R' ex id hsim
    induction hsim with
    | pure hr => intro R0 himp; simpa using ExecSim.pure (himp _ _ _ _ hr)
    | query_bind _ ih =>
      intro R0 himp
      rw [map_bind]
      exact ExecSim.query_bind fun a => ih a _ fun e x blks calls h' => himp e x _ _ h'
  exact aux _ _ _ h R (fun _ _ _ _ h' => h')

/-- Setup, salt, trial loop and terminal from `0x1008` (accepted budget `+ 1,069` for the pilot's
    `j pack_compact` hook and the compaction). -/
private def SG_REST_STEPS  : Nat := 130025 + SG_LOOP_MAX_STEPS M_FTS 0 + 46074
private def SG_REST_CYCLES : Nat := 130160 + SG_LOOP_MAX_CYCLES M_FTS 0 + 56074

/-- The parsed pilot signer as the machine runs it: ordinary build, stopped search, then (only on
    success) the accepted salt query and trial loop on the frozen heap. -/
theorem signIdealParsed_eq (sk : SecretKey) (msg : Message) : signIdealParsed sk msg = (do
    let res ← buildL3HeapOrdM (skSeedOf sk) false
    let r ← searchL3SpineM res.1
    match r with
    | .exhausted => pure none
    | .found w =>
        let prfR ← hQuery (wirePrfMsg (skPrfOf sk) msg)
        signTryLoopParsed (skSeedOf sk) msg (res.1.freeze w) (rOfAns prfR) M_FTS 0 0 [] []) := by
  unfold signIdealParsed
  rw [buildL3HeapM_eq_ord]
  simp only [bind_assoc]
  apply congrArg (Bind.bind _); funext res
  apply congrArg (Bind.bind _); funext r
  cases r with
  | exhausted => simp
  | found w =>
    simp only [l3RootM, pure_bind]
    try rfl

/-- The search's writes lie inside `build_l3_heap`'s own frame. -/
private theorem memEq_bl3_search {s u v : MachineState} (h1 : MemEqOutside (bl3Range 0xfffbf0#64) s u)
    (h2 : MemEqOutside searchRange u v) : MemEqOutside (bl3Range 0xfffbf0#64) s v := fun a ha => by
  have hb := ha (0x1000, 0x1060) (by simp [bl3Range])
  have hh := ha (0x50000, 0x58000) (by simp [bl3Range])
  rw [h2 a (fun rng hr => by
    simp only [searchRange, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hb
    · rcases hh with h | h <;> [left; right] <;> (dsimp only at h ⊢; omega)
    · rcases hh with h | h <;> [left; right] <;> (dsimp only at h ⊢; omega)
    · rcases hh with h | h <;> [left; right] <;> (dsimp only at h ⊢; omega)), h1 a ha]

private theorem sign_rest (sk : SecretKey) (msg : Message) (s0 : MachineState)
    (hs0_ro : RodataAt s0) (hs0_prf : SkPrfInMem s0 (skPrfOf sk)) (hs0_sk : SkSeedInMem s0 (skSeedOf sk))
    (hs0_msg : MsgInMem s0 msg) (hs0_zA : Dp0Zeroed s0 ADDR_DP0_A) (hs0_zB : Dp0Zeroed s0 ADDR_DP0_B)
    (hs0_b3 : BadL3InMem s0 []) (hs0_b2 : BadL2InMem s0 [])
    (l3Heap : L3Heap) (hl3M : L3HeapInMerkle l3Heap)
    (u2 : MachineState) (hu2pc' : u2.pc = 0x1008#64) (hu2sp : u2.getReg .x2 = 0xfffbf0#64)
    (hu2_l3 : L3HeapInMem u2 l3Heap) (hu2m : MemEqOutside (bl3Range 0xfffbf0#64) s0 u2) :
    SimRun signImage u2 (do
        let prfR ← hQuery (wirePrfMsg (skPrfOf sk) msg)
        signTryLoopParsed (skSeedOf sk) msg l3Heap (rOfAns prfR) M_FTS 0 0 [] [])
      SG_REST_STEPS
      (fun t opt c2 =>
        c2.steps ≤ SG_REST_STEPS ∧ c2.cycles ≤ SG_REST_CYCLES ∧
        fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
        match opt with
        | none => t.getReg .x10 = 1#64
        | some ps => t.getReg .x10 = 0#64 ∧
            (Encodable ps → readOutput submission.sizes submission.layout .sign t = encodeCompactSig ps)) := by
  have hc : SignCode signImage := signCode_SG
  obtain ⟨stM, cycM, u3, hstM, hstMLe, hcycMLe, hu3pc, hu3sp, hu3_5, hu3_10, hu3_11, hu3_12, hu3q,
    hu3_ro, hu3_sk, hu3_msg, hu3_l3, hu3_top, hu3_dpA, hu3_dpB, hu3_cum, hu3_b3, hu3_b2⟩ :=
    sg_setup_mid hc (skPrfOf sk) (skSeedOf sk) msg l3Heap hl3M u2 hu2pc' hu2sp
      (hs0_ro.of_memEqOutside hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide))
      (skPrfInMem_of_memEqOutside hs0_prf hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide))
      (hs0_sk.of_memEqOutside hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (left; decide))
        (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (left; decide)))
      (msgInMem_of_memEqOutside hs0_msg hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (left; decide)))
      hu2_l3
      (dp0Zeroed_of_memEqOutside hs0_zA hu2m (by decide) (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide)))
      (dp0Zeroed_of_memEqOutside hs0_zB hu2m (by decide) (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide)))
      (badL3InMem_of_memEqOutside hs0_b3 hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide)))
      (badL2InMem_of_memEqOutside hs0_b2 hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide)))
  have hf_prf : fetch signImage u3 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hc.sg 53 0x00000073#32 rfl u3 (by rw [hu3pc]; decide), decode_ecall]
  have hval_prf : hashArgumentsValid u3 = true :=
    hashArgumentsValid_of u3 0x1000#64 0x1040#64 1 hu3_10 hu3_11 hu3_12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hrunP := SimRun.steps_then hstM (SimRun.of_hash hf_prf hu3_5 hval_prf hu3q)
  have hblksP : (wirePrfMsg (skPrfOf sk) msg).blocks = 1 := blocks_wirePrfMsg _ _
  -- Bind `prfR` -> `sgSet6` (`54..64`) + `sg_prep_hbuf` (`65..76`) + `sg_trial_loop` + terminal exit
  have hbindP := hrunP.bind
    (ideal₂ := fun prfR => signTryLoopParsed (skSeedOf sk) msg l3Heap (rOfAns prfR) M_FTS 0 0 [] [])
    (m₂ := 24 + SG_LOOP_MAX_STEPS M_FTS 0 + 46074)
    (P₂ := fun _ _ _ t opt c3 =>
      c3.steps ≤ 24 + SG_LOOP_MAX_STEPS M_FTS 0 + 46074 ∧
      c3.cycles ≤ 24 + SG_LOOP_MAX_CYCLES M_FTS 0 + 56074 ∧
      fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
      match opt with
      | none => t.getReg .x10 = 1#64
      | some ps => t.getReg .x10 = 0#64 ∧
          (Encodable ps → readOutput submission.sizes submission.layout .sign t = encodeCompactSig ps))
    (fun u4 prfR _ hPu4 _ => by
      obtain ⟨_, ⟨rfl, rfl⟩, _, rfl⟩ := hPu4
      set u4' := writeHash u3 prfR
      have hu4pc : u4'.pc = 0x10d8#64 := by dsimp only [u4']; rw [writeHash_pc, hu3pc]; decide
      have hu4m : MemEqOutside [(0x1040, 0x1060)] u3 u4' := fun a ha => by
        have hne := ha (0x1040, 0x1060) (by simp)
        exact writeHash_getMem_ne u3 prfR a
          (by rw [hu3_12]; intro h; subst h; simp at hne) (by rw [hu3_12]; intro h; subst h; simp at hne)
          (by rw [hu3_12]; intro h; subst h; simp at hne) (by rw [hu3_12]; intro h; subst h; simp at hne)
      have hu4_12 : u4'.getReg .x12 = 0x1040#64 := (writeHash_getReg u3 prfR .x12).trans hu3_12
      have hu4_out : u4'.getMem 0x1040#64 = prfR.extractLsb' 0 64 ∧ u4'.getMem 0x1048#64 = prfR.extractLsb' 64 64 := by
        have hw := writeHash_getMem_words u3 prfR; rw [hu3_12] at hw; exact ⟨hw.1, hw.2.1⟩
      have hu4_top : TopTargetInMem u4' l3Heap :=
        topTargetInMem_of_memEqOutside hu3_top hu4m (fun r hr => by simp at hr; subst hr; right; decide)
      have hst6 := symRun_reloc sgSet6Sym sgIndepSet6 (CodeAt.sub hc.sg 54 11 (by decide)) u4' (by rw [hu4pc]; decide)
        (by dsimp only [Result.obligs, Oblig.all, sgSet6Sym.res, Oblig.holds, Addr.eval, E.eval]; rw [hu4_12]; decide)
      set u5 := sgSet6Sym.res.st.toState u4' (sgSet6Sym.res.pc.eval u4' + ((0x1000#64 + BitVec.ofNat 64 (4 * 54)) - 0x1000#64))
      have hu5pc : u5.pc = 0x1104#64 := by rw [SymState.toState_pc]; dsimp only [sgSet6Sym.res, E.eval]; decide
      have hu5m4 : ∀ a, u5.getMem a = u4'.getMem a := SymState.memEq_of_nil sgMemSet6 u4' _
      have hu5m : MemEqOutside [(0x1040, 0x1060)] u3 u5 := fun a ha => (hu5m4 a).trans (hu4m a ha)
      have hu5pr : RegsPreserved [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] u4' u5 := regsPreserved_of_sym sgPresSet6 u4' _
      have hrW := rOfAns_words prfR
      have hu5_env : SgLoopEnv u5 (skSeedOf sk) msg l3Heap (rOfAns prfR) 0 0 [] [] :=
        { ro   := hu3_ro.of_memEqOutside hu5m (fun r hr => by simp at hr; subst hr; decide)
          sk   := hu3_sk.of_memEqOutside hu5m (fun r hr => by simp at hr; subst hr; left; decide) (fun r hr => by simp at hr; subst hr; left; decide)
          msgM := msgInMem_of_memEqOutside hu3_msg hu5m (fun r hr => by simp at hr; subst hr; left; decide)
          l3   := l3HeapInMem_of_memEqOutside hu3_l3 hu5m (fun r hr => by simp at hr; subst hr; right; decide)
          topT := topTargetInMem_of_memEqOutside hu4_top (rs := []) (fun a _ => hu5m4 a) (by simp)
          dpA  := hu3_dpA.of_memEqOutside hu5m le_rfl (by decide) (by decide) (fun r hr => by simp at hr; subst hr; right; decide)
          dpB  := hu3_dpB.of_memEqOutside hu5m le_rfl (by decide) (by decide) (fun r hr => by simp at hr; subst hr; right; decide)
          cum  := hu3_cum.of_memEqOutside hu5m (fun r hr => by simp at hr; subst hr; right; decide)
          bL3  := badL3InMem_of_memEqOutside hu3_b3 hu5m (fun r hr => by simp at hr; subst hr; right; decide)
          bL2  := badL2InMem_of_memEqOutside hu3_b2 hu5m (fun r hr => by simp at hr; subst hr; right; decide)
          sp   := (hu5pr .x2 (by simp)).trans ((writeHash_getReg u3 prfR .x2).trans hu3sp)
          s0   := by rw [SymState.toState_getReg]; dsimp only [sgSet6Sym.res, RegFile.get, E.eval, Addr.eval]; rw [hu4_12, hu4_out.1]; exact hrW.1
          s1   := by rw [SymState.toState_getReg]; dsimp only [sgSet6Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]; rw [hu4_12, show (0x1040#64 : Word) + 8#64 = 0x1048#64 from rfl, hu4_out.2]; exact hrW.2
          s2   := by rw [SymState.toState_getReg]; rfl
          s3   := by rw [SymState.toState_getReg]; rfl
          s4   := by rw [SymState.toState_getReg]; rfl
          s5   := by rw [SymState.toState_getReg]; rfl
          s6   := by rw [SymState.toState_getReg]; dsimp only [sgSet6Sym.res, RegFile.get, E.eval, Addr.eval]; exact hu4_top.1
          s7   := by rw [SymState.toState_getReg]; dsimp only [sgSet6Sym.res, RegFile.get, E.eval, Addr.eval]; exact hu4_top.2.1 }
      obtain ⟨u6, hstPH, hu6pc, hu6pr, hu6m, hu6buf⟩ := sg_prep_hbuf_spec hc.sg msg u5 hu5pc hu5_env.msgM
      have hu6_env : SgLoopEnv u6 (skSeedOf sk) msg l3Heap (rOfAns prfR) 0 0 [] [] :=
        hu5_env.preserve hu6pr (by decide) hu6m (fun r hr => by simp at hr; subst hr; decide)
          (fun r hr => by simp at hr; subst hr; decide) (fun r hr => by simp at hr; subst hr; right; decide)
          (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
      have hloop := sg_trial_loop_spec hc (skSeedOf sk) msg l3Heap hl3M (rOfAns prfR) (M_FTS - 1)
        0 0 [] [] u6 (by decide) (by decide) hu6pc hu6_env hu6buf
      have hmf : M_FTS - 1 + 1 = M_FTS := by decide
      rw [hmf] at hloop
      have hrunL := SimRun.steps_then (hst6.trans hstPH) hloop
      -- Bind loop output -> terminal halt prep (`175..176` for `none`; `178..180` + `pack_sig` for `some ps`)
      have hfin := hrunL.bind
        (ideal₂ := fun opt => pure opt)
        (m₂ := 46074)
        (P₂ := fun _ opt _ t opt' c4 =>
          opt' = opt ∧ c4.steps ≤ 46074 ∧ c4.cycles ≤ 56074 ∧
          fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
          match opt with
          | none => t.getReg .x10 = 1#64
          | some ps => t.getReg .x10 = 0#64 ∧
              (Encodable ps → readOutput submission.sizes submission.layout .sign t = encodeCompactSig ps))
        (fun u7 opt _ hPu7 _ => by
          obtain ⟨_, ⟨_, _, hpost⟩, _, rfl⟩ := hPu7
          cases opt with
          | none =>
            have hstF := symRun_reloc sgFailSym sgIndepFail (CodeAt.sub hc.sg 175 2 (by decide)) u7 (by rw [hpost]; decide) (by trivial)
            set t := sgFailSym.res.st.toState u7 (sgFailSym.res.pc.eval u7 + ((0x1000#64 + BitVec.ofNat 64 (4 * 175)) - 0x1000#64))
            have htpc : t.pc = 0x12c4#64 := by rw [SymState.toState_pc]; dsimp only [sgFailSym.res, E.eval]; decide
            have hft : fetch signImage t = some (.base .ECALL) := by
              rw [CodeAt.fetch_at hc.sg 177 0x00000073#32 rfl t (by rw [htpc]; decide), decode_ecall]
            refine (SimRun.of_steps_val none hstF).conseq (by dsimp only [sgFailSym.res]; decide) ?_
            rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
            exact ⟨rfl, by dsimp only [sgFailSym.res]; decide, by dsimp only [sgFailSym.res]; decide, hft,
              by rw [SymState.toState_getReg]; rfl, by rw [SymState.toState_getReg]; rfl⟩
          | some ps =>
            obtain ⟨hu7pc, hu7sp, hu7ro, hu7pm⟩ := hpost
            -- `0x12c8`: `j pack_compact` (pilot hook)
            have hstPJ := symRun_reloc sgPackJSym sgIndepPackJ (CodeAt.sub hc.sg 178 1 (by decide)) u7
              (by rw [hu7pc]; decide) (by trivial)
            set u7a := sgPackJSym.res.st.toState u7
              (sgPackJSym.res.pc.eval u7 + ((0x1000#64 + BitVec.ofNat 64 (4 * 178)) - 0x1000#64)) with hu7a
            have hu7apc : u7a.pc = 0x3558#64 := by
              rw [hu7a, SymState.toState_pc]; dsimp only [sgPackJSym.res, E.eval]; decide
            have hu7areg : RegsPreserved [] u7 u7a := SymState.regsPreserved sgPresPackJ u7 _
            have hu7amem : ∀ a, u7a.getMem a = u7.getMem a := SymState.memEq_of_nil sgMemPackJ u7 _
            -- `0x3558`: `jal ra, pack_sig`
            have hjalPS := sg_jal codeAt_SG_sg_tail 40 0xbadff0ef#32 0x1ffbac#21 rfl rfl u7a
              (by rw [hu7apc]; decide)
            set u8 := (u7a.setReg .x1 (u7a.pc + 4#64)).setPC (u7a.pc + signExtend21 0x1ffbac#21)
            have hu8m : ∀ a, u8.getMem a = u7.getMem a := fun a => by
              dsimp only [u8]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hu7amem]
            have hu8r : RegsPreserved [.x1] u7a u8 := fun r hr => by
              dsimp only [u8]
              rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
            obtain ⟨stP, cycP, u9, hstP, hstPLe, hcycPLe, hu9pc, _, _, hu9buf⟩ :=
              packSig_spec_cond hc.ps ps 0xfffbf0#64 (by decide) (by decide) (by decide)
                u8 (by dsimp only [u8, MachineState.setPC]; rw [hu7apc]; decide)
                ((hu8r .x2 (by simp)).trans ((hu7areg .x2 (by simp)).trans hu7sp))
                (hu7ro.of_memEqOutside (ranges := []) (fun a _ => hu8m a) (by simp))
                (hu7pm.of_memEqOutside (rs := []) (fun a _ => hu8m a) (by simp) (by simp) (by simp) (by simp))
            have hu9pc' : u9.pc = 0x355c#64 := by
              rw [hu9pc]; dsimp only [u8]
              rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu7apc]; decide
            -- `0x355c`: delete Wide byte 2565 in place
            obtain ⟨u10, hstCp, hu10pc, _, hu10b, _⟩ := compact_spec
              (CodeAt.congr' (CodeAt.sub codeAt_SG_sg_tail 41 7 (by decide)) (by decide) (by decide)) u9 hu9pc'
            -- `0x3578`: `j sg_ok`
            have hstCJ := symRun_reloc sgCompJSym sgIndepCompJ
              (CodeAt.congr' (CodeAt.sub codeAt_SG_sg_tail 48 1 (by decide)) (by decide) rfl) u10 hu10pc (by trivial)
            set u11 := sgCompJSym.res.st.toState u10
              (sgCompJSym.res.pc.eval u10 + ((0x355c#64 + 28#64) - 0x1000#64)) with hu11
            have hu11pc : u11.pc = 0x12cc#64 := by
              rw [hu11, SymState.toState_pc]; dsimp only [sgCompJSym.res, E.eval]; decide
            have hu11m : ∀ a, u11.getMem a = u10.getMem a := SymState.memEq_of_nil sgMemCompJ u10 _
            have hstS := symRun_reloc sgSuccSym sgIndepSucc (CodeAt.sub hc.sg 179 2 (by decide)) u11
              (by rw [hu11pc]; decide) (by trivial)
            set t := sgSuccSym.res.st.toState u11
              (sgSuccSym.res.pc.eval u11 + ((0x1000#64 + BitVec.ofNat 64 (4 * 179)) - 0x1000#64))
            have htpc : t.pc = 0x12d4#64 := by
              rw [SymState.toState_pc]; dsimp only [sgSuccSym.res, E.eval]; decide
            have htm : ∀ a, t.getMem a = u10.getMem a := fun a =>
              (SymState.memEq_of_nil sgMemSucc u11 _ a).trans (hu11m a)
            have hft : fetch signImage t = some (.base .ECALL) := by
              rw [CodeAt.fetch_at hc.sg 181 0x00000073#32 rfl t (by rw [htpc]; decide), decode_ecall]
            have htbuf : Encodable ps →
                readOutput submission.sizes submission.layout .sign t = encodeCompactSig ps := fun henc => by
              have hrb : readBuffer t 80 2831 = readBuffer u10 80 2831 := by
                unfold readBuffer; apply congrArg (BitVec.ofNat _)
                apply Finset.sum_congr rfl; intro i _
                unfold MachineState.getByte; rw [htm]
              show readBuffer t 80 2831 = compactWide (encodeSig ps)
              rw [hrb, readBuffer_compact hu10b, hu9buf henc]
            refine (SimRun.of_steps_val (some ps)
              (((((hstPJ.trans hjalPS).trans hstP).trans hstCp).trans hstCJ).trans hstS)).conseq
              (by dsimp only [sgPackJSym.res, sgCompJSym.res, sgSuccSym.res]; omega) ?_
            rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
            exact ⟨rfl, by dsimp only [sgPackJSym.res, sgCompJSym.res, sgSuccSym.res]; omega,
              by dsimp only [sgPackJSym.res, sgCompJSym.res, sgSuccSym.res]; omega, hft,
              by rw [SymState.toState_getReg]; rfl, by rw [SymState.toState_getReg]; rfl, htbuf⟩)
      rw [bind_pure] at hfin
      exact hfin.conseq (by dsimp only [sgSet6Sym.res]; omega) (by
        rintro t opt c3 ⟨_, _, _, _, ⟨_, ⟨hstL, hcycL, _⟩, _, rfl⟩, _, ⟨rfl, hst4, hcyc4, hft, ht5, hres⟩, _, rfl⟩ _
        exact ⟨by dsimp only [ExecCost.add, sgSet6Sym.res]; omega,
          by dsimp only [ExecCost.add, sgSet6Sym.res]; omega, hft, ht5, hres⟩))
  have hleRest : stM + 1 + (24 + SG_LOOP_MAX_STEPS M_FTS 0 + 46074) ≤ SG_REST_STEPS := by
    unfold SG_REST_STEPS; generalize SG_LOOP_MAX_STEPS M_FTS 0 = L; clear *- hstMLe; omega
  exact hbindP.conseq hleRest (by
    rintro t opt c2 ⟨_, _, _, _, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _, ⟨hst3, hcyc3, hft, ht5, hres⟩, _, rfl⟩ _
    exact ⟨by dsimp only [ExecCost.add]; unfold SG_REST_STEPS; generalize SG_LOOP_MAX_STEPS M_FTS 0 = L at hst3 ⊢; clear *- hstMLe hst3; omega,
      by dsimp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES]; unfold SG_REST_CYCLES; rw [hblksP]; generalize SG_LOOP_MAX_CYCLES M_FTS 0 = L at hcyc3 ⊢; clear *- hcycMLe hcyc3; omega,
      hft, ht5, hres⟩)

/-- After the ordinary build and the search: the tail and its cost (search cost `cs`, tail `c3`). -/
private abbrev SgTail (cs : ExecCost) (t : MachineState) (opt : Option ParsedSig) (c3 : ExecCost) : Prop :=
  cs.cycles ≤ 353 * 32767 + 11 ∧ c3.cycles ≤ 1 + SG_REST_CYCLES ∧
  fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
  match opt with
  | none => t.getReg .x10 = 1#64
  | some ps => t.getReg .x10 = 0#64 ∧
      (Encodable ps → readOutput submission.sizes submission.layout .sign t = encodeCompactSig ps)

private abbrev SgFinal (t : MachineState) (opt : Option ParsedSig) (c : ExecCost) : Prop :=
  c.cycles ≤ 3 + BL3_MAX_CYCLES + ((353 * 32767 + 11) + (1 + SG_REST_CYCLES)) ∧
  fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
  match opt with
  | none => t.getReg .x10 = 1#64
  | some ps => t.getReg .x10 = 0#64 ∧
      (Encodable ps → readOutput submission.sizes submission.layout .sign t = encodeCompactSig ps)

private theorem sign_execSim_parsed (sk : SecretKey) (msg : Message) :
    ExecSim
      (fun e opt blks _ =>
        e.cycles < CYCLE_LIMIT ∧
        e.compressions = blks ∧
        match opt with
        | none => e.exit = .failure
        | some ps => e.exit = .success ∧
            (Encodable ps → readOutput submission.sizes submission.layout .sign e.state = encodeCompactSig ps))
      (Riscv.execute signImage CYCLE_LIMIT (initialState submission .sign (sk, msg)))
      (signIdealParsed sk msg) := by
  set s0 := initialState submission .sign (sk, msg)
  have hc : SignCode signImage := signCode_SG
  have hs0_pc := initialState_sign_pc sk msg
  have hs0_sp := initialState_sign_sp sk msg
  have hs0_ro := initialState_sign_rodata sk msg
  have hs0_prf := initialState_sign_skPrf sk msg
  have hs0_sk := initialState_sign_skSeed sk msg
  have hs0_msg := initialState_sign_msg sk msg
  have hs0_zA : Dp0Zeroed s0 ADDR_DP0_A := fun off hoff =>
    initialState_sign_zero sk msg _ (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_DP0_A]; omega)
      (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_DP0_A, RODATA_LO]; omega)
  have hs0_zB : Dp0Zeroed s0 ADDR_DP0_B := fun off hoff =>
    initialState_sign_zero sk msg _ (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_DP0_B]; omega)
      (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_DP0_B, RODATA_LO]; omega)
  have hs0_b3 : BadL3InMem s0 [] := fun i hi => by
    rw [initialState_sign_zero sk msg _ (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, RODATA_LO]; omega)]; simp
  have hs0_b2 : BadL2InMem s0 [] := fun l3 h3 l2 h2 => by
    rw [initialState_sign_zero sk msg _ (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, RODATA_LO]; omega)]; simp
  have htail : CodeAt signImage 0x34b8#64 CODE_sg_tail := codeAt_SG_sg_tail
  have hO := oracle_cycles
  -- 1. `li a0, 0` + `j build_search` (`0x1000..0x1004`)
  have hst0 := symRun_reloc sgSet0Sym sgIndepSet0 (CodeAt.sub hc.sg 0 2 (by decide)) s0 hs0_pc (by trivial)
  set u0 := sgSet0Sym.res.st.toState s0 (sgSet0Sym.res.pc.eval s0 + (0x1000#64 - 0x1000#64))
  have hu0pc : u0.pc = 0x34b8#64 := by rw [SymState.toState_pc]; dsimp only [sgSet0Sym.res, E.eval]; decide
  have hu0m : ∀ a, u0.getMem a = s0.getMem a := SymState.memEq_of_nil sgMemSet0 s0 _
  have hu0pr : RegsPreserved [.x10] s0 u0 := regsPreserved_of_sym sgPresSet0 s0 _
  -- 2. `build_search`: `jal ra, build_l3_heap` (`0x34b8`)
  have hjalL3 := sg_jal htail 0 0xb70fe0ef#32 0x1fe370#21 rfl rfl u0 (by rw [hu0pc]; decide)
  set u1 := (u0.setReg .x1 (u0.pc + 4#64)).setPC (u0.pc + signExtend21 0x1fe370#21)
  have hu1m : ∀ a, u1.getMem a = s0.getMem a := fun a => by
    dsimp only [u1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hu0m]
  have hu1r : RegsPreserved [.x1] u0 u1 := fun r hr => by
    dsimp only [u1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  have hu1_1 : u1.getReg .x1 = 0x34bc#64 := by
    dsimp only [u1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu0pc]; decide
  have hbl3 := buildL3Heap_spec hc.htl (skSeedOf sk) false 0xfffbf0#64 (by decide) (by decide) (by decide)
    u1 (by dsimp only [u1, MachineState.setPC]; rw [hu0pc]; decide)
    (by rw [hu1r .x2 (by simp), hu0pr .x2 (by simp), hs0_sp])
    (by rw [hu1r .x10 (by simp), SymState.toState_getReg]; rfl)
    ⟨(hu1m _).trans hs0_sk.1, (hu1m _).trans hs0_sk.2⟩
  have hrun1 := SimRun.steps_then (Steps.of_eq (k' := 3) (c' := 3) (hst0.trans hjalL3) rfl rfl) hbl3
  rw [signIdealParsed_eq]
  have hrunAll := hrun1.bind
    (ideal₂ := fun res => do
      let r ← searchL3SpineM res.1
      match r with
      | .exhausted => pure none
      | .found w =>
          let prfR ← hQuery (wirePrfMsg (skPrfOf sk) msg)
          signTryLoopParsed (skSeedOf sk) msg (res.1.freeze w) (rOfAns prfR) M_FTS 0 0 [] [])
    (m₂ := SEARCH_MAX_STEPS + (1 + SG_REST_STEPS))
    (P₂ := fun _ _ c1 t opt c2 => SgFinal t opt (c1.add c2))
    (fun u2 res c1 hPu2 _ => by
      obtain ⟨c1', ⟨hu2pc, ⟨hu2_l3, hu2_l3M⟩, _, hu2pr1, hu2m1, _, hcyc1, _, _⟩, _, rfl⟩ := hPu2
      have hu2pc' : u2.pc = 0x34bc#64 := by rw [hu2pc, hu1_1]; decide
      have hu2m : MemEqOutside (bl3Range 0xfffbf0#64) s0 u2 := fun a ha => (hu2m1 a ha).trans (hu1m a)
<<<<<<< ours
      have hu2sp : u2.getReg .x2 = 0xfffbf0#64 :=
        (hu2pr1 .x2 (by decide)).trans ((hu1r .x2 (by simp)).trans ((hu0pr .x2 (by simp)).trans hs0_sp))
      have hs := search_spec searchCode_SG res.1 hu2_l3M u2 hu2pc' hu2_l3
      have hb := hs.bind
        (ideal₂ := fun r => match r with
          | .exhausted => pure none
          | .found w => do
              let prfR ← hQuery (wirePrfMsg (skPrfOf sk) msg)
              signTryLoopParsed (skSeedOf sk) msg (res.1.freeze w) (rOfAns prfR) M_FTS 0 0 [] [])
        (m₂ := 1 + SG_REST_STEPS)
        (P₂ := fun _ _ cs t opt c3 => SgTail cs t opt c3)
        (fun u3 r cs hP2 _ => by
          obtain ⟨hreg3, _, _, _, hmem3, hex, hfd⟩ := hP2
          cases r with
          | exhausted =>
            obtain ⟨hpc3, _, _, hcs⟩ := hex rfl
            show SimRun signImage u3 (pure none) _ _
            -- `0x3538`: `j sg_fail`; `0x12bc`: `li t0, 1; li a0, 1`; `ecall` at `0x12c4`
            have hstJ := symRun_reloc sgExhJSym sgIndepExhJ
              (CodeAt.congr' (CodeAt.sub htail 32 1 (by decide)) (by decide) rfl) u3 hpc3 (by trivial)
            set u4 := sgExhJSym.res.st.toState u3 (sgExhJSym.res.pc.eval u3 + ((0x34bc#64 + 124#64) - 0x1000#64))
            have hu4pc : u4.pc = 0x12bc#64 := by
              rw [SymState.toState_pc]; dsimp only [sgExhJSym.res, E.eval]; decide
            have hstF := symRun_reloc sgFailSym sgIndepFail (CodeAt.sub hc.sg 175 2 (by decide)) u4
              (by rw [hu4pc]; decide) (by trivial)
            set t := sgFailSym.res.st.toState u4 (sgFailSym.res.pc.eval u4 + ((0x1000#64 + BitVec.ofNat 64 (4 * 175)) - 0x1000#64))
            have htpc : t.pc = 0x12c4#64 := by rw [SymState.toState_pc]; dsimp only [sgFailSym.res, E.eval]; decide
            have hft : fetch signImage t = some (.base .ECALL) := by
              rw [CodeAt.fetch_at hc.sg 177 0x00000073#32 rfl t (by rw [htpc]; decide), decode_ecall]
            refine (SimRun.of_steps_val none (Steps.of_eq (k' := 3) (c' := 3) (hstJ.trans hstF) rfl rfl)).conseq
              (by unfold SG_REST_STEPS; generalize SG_LOOP_MAX_STEPS M_FTS 0 = L; omega) ?_
            rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
            subst hcs
            exact ⟨by dsimp only; omega,
              by dsimp only; unfold SG_REST_CYCLES; generalize SG_LOOP_MAX_CYCLES M_FTS 0 = L; omega, hft,
              by rw [SymState.toState_getReg]; rfl, by rw [SymState.toState_getReg]; rfl⟩
          | found w =>
            obtain ⟨hpc3, hfrz, hfrzM, htw, hcs⟩ := hfd w rfl
            show SimRun signImage u3 (do
                let prfR ← hQuery (wirePrfMsg (skPrfOf sk) msg)
                signTryLoopParsed (skSeedOf sk) msg (res.1.freeze w) (rOfAns prfR) M_FTS 0 0 [] []) _ _
            -- `0x3554`: `j after_build` (`0x1008`), then the accepted signer on the frozen heap
            have hstJ := symRun_reloc sgSelJSym sgIndepSelJ
              (CodeAt.congr' (CodeAt.sub htail 39 1 (by decide)) (by decide) rfl) u3 hpc3 (by trivial)
            set u4 := sgSelJSym.res.st.toState u3 (sgSelJSym.res.pc.eval u3 + ((0x353c#64 + 24#64) - 0x1000#64))
            have hu4pc : u4.pc = 0x1008#64 := by
              rw [SymState.toState_pc]; dsimp only [sgSelJSym.res, E.eval]; decide
            have hu4r : RegsPreserved [] u3 u4 := SymState.regsPreserved sgPresSelJ u3 _
            have hu4m : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil sgMemSelJ u3 _
            have hu4sp : u4.getReg .x2 = 0xfffbf0#64 := by
              rw [hu4r .x2 (by decide), hreg3 .x2 (by decide), hu2sp]
            have hu4_l3 : L3HeapInMem u4 (res.1.freeze w) :=
              l3HeapInMem_of_memEq hfrz (rs := []) (fun a _ => hu4m a) (by simp)
            have hu4m0 : MemEqOutside (bl3Range 0xfffbf0#64) s0 u4 := fun a ha =>
              (hu4m a).trans (memEq_bl3_search hu2m hmem3 a ha)
            have hrest := sign_rest sk msg s0 hs0_ro hs0_prf hs0_sk hs0_msg hs0_zA hs0_zB hs0_b3 hs0_b2
              (res.1.freeze w) hfrzM u4 hu4pc hu4sp hu4_l3 hu4m0
            refine (SimRun.steps_then (Steps.of_eq (k' := 1) (c' := 1) hstJ rfl rfl) hrest).conseq le_rfl ?_
            rintro t opt c3 ⟨c', ⟨hst', hcyc', hft, ht5, hres⟩, _, rfl⟩ _
            subst hcs
            refine ⟨?_, by dsimp only [ExecCost.add]; omega, hft, ht5, hres⟩
            dsimp only
            split_ifs <;> omega)
      refine hb.conseq (by unfold SEARCH_MAX_STEPS; omega) ?_
      rintro t opt c2 ⟨u3, r, cs, c3, _, _, ⟨hcs, hc3, hft, ht5, hres⟩, _, rfl⟩ _
      exact ⟨by dsimp only [ExecCost.add] at *; omega, hft, ht5, hres⟩)
||||||| base
      have hu2sp : u2.getReg .x2 = 0xfffbf0#64 := (hu2pr1 .x2 (by decide)).trans ((hu1r .x2 (by simp)).trans ((hu0pr .x2 (by simp)).trans hs0_sp))
      obtain ⟨stM, cycM, u3, hstM, hstMLe, hcycMLe, hu3pc, hu3sp, hu3_5, hu3_10, hu3_11, hu3_12, hu3q,
        hu3_ro, hu3_sk, hu3_msg, hu3_l3, hu3_top, hu3_dpA, hu3_dpB, hu3_cum, hu3_b3, hu3_b2⟩ :=
        sg_setup_mid hc (skPrfOf sk) (skSeedOf sk) msg res.1 hu2_l3M u2 hu2pc' hu2sp
          (hs0_ro.of_memEqOutside hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide))
          (skPrfInMem_of_memEqOutside hs0_prf hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide))
          (hs0_sk.of_memEqOutside hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (left; decide))
            (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (left; decide)))
          (msgInMem_of_memEqOutside hs0_msg hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (left; decide)))
          hu2_l3
          (dp0Zeroed_of_memEqOutside hs0_zA hu2m (by decide) (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide)))
          (dp0Zeroed_of_memEqOutside hs0_zB hu2m (by decide) (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide)))
          (badL3InMem_of_memEqOutside hs0_b3 hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide)))
          (badL2InMem_of_memEqOutside hs0_b2 hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide)))
      have hf_prf : fetch signImage u3 = some (.base .ECALL) := by
        rw [CodeAt.fetch_at hc.sg 53 0x00000073#32 rfl u3 (by rw [hu3pc]; decide), decode_ecall]
      have hval_prf : hashArgumentsValid u3 = true :=
        hashArgumentsValid_of u3 0x1000#64 0x1040#64 1 hu3_10 hu3_11 hu3_12 le_rfl (by decide) (by decide) (by decide) (by decide)
      have hrunP := SimRun.steps_then hstM (SimRun.of_hash hf_prf hu3_5 hval_prf hu3q)
      have hblksP : (wirePrfMsg (skPrfOf sk) msg).blocks = 1 := blocks_wirePrfMsg _ _
      -- Bind `prfR` -> `sgSet6` (`54..64`) + `sg_prep_hbuf` (`65..76`) + `sg_trial_loop` + terminal exit
      have hbindP := hrunP.bind
        (ideal₂ := fun prfR => signTryLoopParsed (skSeedOf sk) msg res.1 (rOfAns prfR) M_FTS 0 0 [] [])
        (m₂ := 24 + SG_LOOP_MAX_STEPS M_FTS 0 + 45005)
        (P₂ := fun _ _ _ t opt c3 =>
          c3.steps ≤ 24 + SG_LOOP_MAX_STEPS M_FTS 0 + 45005 ∧
          c3.cycles ≤ 24 + SG_LOOP_MAX_CYCLES M_FTS 0 + 55005 ∧
          fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
          match opt with
          | none => t.getReg .x10 = 1#64
          | some ps => t.getReg .x10 = 0#64 ∧
              (Encodable ps → readOutput submission.sizes submission.layout .sign t = encodeSig ps))
        (fun u4 prfR _ hPu4 _ => by
          obtain ⟨_, ⟨rfl, rfl⟩, _, rfl⟩ := hPu4
          set u4' := writeHash u3 prfR
          have hu4pc : u4'.pc = 0x10d8#64 := by dsimp only [u4']; rw [writeHash_pc, hu3pc]; decide
          have hu4m : MemEqOutside [(0x1040, 0x1060)] u3 u4' := fun a ha => by
            have hne := ha (0x1040, 0x1060) (by simp)
            exact writeHash_getMem_ne u3 prfR a
              (by rw [hu3_12]; intro h; subst h; simp at hne) (by rw [hu3_12]; intro h; subst h; simp at hne)
              (by rw [hu3_12]; intro h; subst h; simp at hne) (by rw [hu3_12]; intro h; subst h; simp at hne)
          have hu4_12 : u4'.getReg .x12 = 0x1040#64 := (writeHash_getReg u3 prfR .x12).trans hu3_12
          have hu4_out : u4'.getMem 0x1040#64 = prfR.extractLsb' 0 64 ∧ u4'.getMem 0x1048#64 = prfR.extractLsb' 64 64 := by
            have hw := writeHash_getMem_words u3 prfR; rw [hu3_12] at hw; exact ⟨hw.1, hw.2.1⟩
          have hu4_top : TopTargetInMem u4' res.1 :=
            topTargetInMem_of_memEqOutside hu3_top hu4m (fun r hr => by simp at hr; subst hr; right; decide)
          have hst6 := symRun_reloc sgSet6Sym sgIndepSet6 (CodeAt.sub hc.sg 54 11 (by decide)) u4' (by rw [hu4pc]; decide)
            (by dsimp only [Result.obligs, Oblig.all, sgSet6Sym.res, Oblig.holds, Addr.eval, E.eval]; rw [hu4_12]; decide)
          set u5 := sgSet6Sym.res.st.toState u4' (sgSet6Sym.res.pc.eval u4' + ((0x1000#64 + BitVec.ofNat 64 (4 * 54)) - 0x1000#64))
          have hu5pc : u5.pc = 0x1104#64 := by rw [SymState.toState_pc]; dsimp only [sgSet6Sym.res, E.eval]; decide
          have hu5m4 : ∀ a, u5.getMem a = u4'.getMem a := SymState.memEq_of_nil sgMemSet6 u4' _
          have hu5m : MemEqOutside [(0x1040, 0x1060)] u3 u5 := fun a ha => (hu5m4 a).trans (hu4m a ha)
          have hu5pr : RegsPreserved [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] u4' u5 := regsPreserved_of_sym sgPresSet6 u4' _
          have hrW := rOfAns_words prfR
          have hu5_env : SgLoopEnv u5 (skSeedOf sk) msg res.1 (rOfAns prfR) 0 0 [] [] :=
            { ro   := hu3_ro.of_memEqOutside hu5m (fun r hr => by simp at hr; subst hr; decide)
              sk   := hu3_sk.of_memEqOutside hu5m (fun r hr => by simp at hr; subst hr; left; decide) (fun r hr => by simp at hr; subst hr; left; decide)
              msgM := msgInMem_of_memEqOutside hu3_msg hu5m (fun r hr => by simp at hr; subst hr; left; decide)
              l3   := l3HeapInMem_of_memEqOutside hu3_l3 hu5m (fun r hr => by simp at hr; subst hr; right; decide)
              topT := topTargetInMem_of_memEqOutside hu4_top (rs := []) (fun a _ => hu5m4 a) (by simp)
              dpA  := hu3_dpA.of_memEqOutside hu5m le_rfl (by decide) (by decide) (fun r hr => by simp at hr; subst hr; right; decide)
              dpB  := hu3_dpB.of_memEqOutside hu5m le_rfl (by decide) (by decide) (fun r hr => by simp at hr; subst hr; right; decide)
              cum  := hu3_cum.of_memEqOutside hu5m (fun r hr => by simp at hr; subst hr; right; decide)
              bL3  := badL3InMem_of_memEqOutside hu3_b3 hu5m (fun r hr => by simp at hr; subst hr; right; decide)
              bL2  := badL2InMem_of_memEqOutside hu3_b2 hu5m (fun r hr => by simp at hr; subst hr; right; decide)
              sp   := (hu5pr .x2 (by simp)).trans ((writeHash_getReg u3 prfR .x2).trans hu3sp)
              s0   := by rw [SymState.toState_getReg]; dsimp only [sgSet6Sym.res, RegFile.get, E.eval, Addr.eval]; rw [hu4_12, hu4_out.1]; exact hrW.1
              s1   := by rw [SymState.toState_getReg]; dsimp only [sgSet6Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]; rw [hu4_12, show (0x1040#64 : Word) + 8#64 = 0x1048#64 from rfl, hu4_out.2]; exact hrW.2
              s2   := by rw [SymState.toState_getReg]; rfl
              s3   := by rw [SymState.toState_getReg]; rfl
              s4   := by rw [SymState.toState_getReg]; rfl
              s5   := by rw [SymState.toState_getReg]; rfl
              s6   := by rw [SymState.toState_getReg]; dsimp only [sgSet6Sym.res, RegFile.get, E.eval, Addr.eval]; exact hu4_top.1
              s7   := by rw [SymState.toState_getReg]; dsimp only [sgSet6Sym.res, RegFile.get, E.eval, Addr.eval]; exact hu4_top.2.1 }
          obtain ⟨u6, hstPH, hu6pc, hu6pr, hu6m, hu6buf⟩ := sg_prep_hbuf_spec hc.sg msg u5 hu5pc hu5_env.msgM
          have hu6_env : SgLoopEnv u6 (skSeedOf sk) msg res.1 (rOfAns prfR) 0 0 [] [] :=
            hu5_env.preserve hu6pr (by decide) hu6m (fun r hr => by simp at hr; subst hr; decide)
              (fun r hr => by simp at hr; subst hr; decide) (fun r hr => by simp at hr; subst hr; right; decide)
              (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
          have hloop := sg_trial_loop_spec hc (skSeedOf sk) msg res.1 hu2_l3M (rOfAns prfR) (M_FTS - 1)
            0 0 [] [] u6 (by decide) (by decide) hu6pc hu6_env hu6buf
          have hmf : M_FTS - 1 + 1 = M_FTS := by decide
          rw [hmf] at hloop
          have hrunL := SimRun.steps_then (hst6.trans hstPH) hloop
          -- Bind loop output -> terminal halt prep (`175..176` for `none`; `178..180` + `pack_sig` for `some ps`)
          have hfin := hrunL.bind
            (ideal₂ := fun opt => pure opt)
            (m₂ := 45005)
            (P₂ := fun _ opt _ t opt' c4 =>
              opt' = opt ∧ c4.steps ≤ 45005 ∧ c4.cycles ≤ 55005 ∧
              fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
              match opt with
              | none => t.getReg .x10 = 1#64
              | some ps => t.getReg .x10 = 0#64 ∧
                  (Encodable ps → readOutput submission.sizes submission.layout .sign t = encodeSig ps))
            (fun u7 opt _ hPu7 _ => by
              obtain ⟨_, ⟨_, _, hpost⟩, _, rfl⟩ := hPu7
              cases opt with
              | none =>
                have hstF := symRun_reloc sgFailSym sgIndepFail (CodeAt.sub hc.sg 175 2 (by decide)) u7 (by rw [hpost]; decide) (by trivial)
                set t := sgFailSym.res.st.toState u7 (sgFailSym.res.pc.eval u7 + ((0x1000#64 + BitVec.ofNat 64 (4 * 175)) - 0x1000#64))
                have htpc : t.pc = 0x12c4#64 := by rw [SymState.toState_pc]; dsimp only [sgFailSym.res, E.eval]; decide
                have hft : fetch signImage t = some (.base .ECALL) := by
                  rw [CodeAt.fetch_at hc.sg 177 0x00000073#32 rfl t (by rw [htpc]; decide), decode_ecall]
                refine (SimRun.of_steps_val none hstF).conseq (by dsimp only [sgFailSym.res]; decide) ?_
                rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
                exact ⟨rfl, by dsimp only [sgFailSym.res]; decide, by dsimp only [sgFailSym.res]; decide, hft,
                  by rw [SymState.toState_getReg]; rfl, by rw [SymState.toState_getReg]; rfl⟩
              | some ps =>
                obtain ⟨hu7pc, hu7sp, hu7ro, hu7pm⟩ := hpost
                have hjalPS := sg_jal hc.sg 178 0x63d010ef#32 0x1e3c#21 rfl rfl u7 (by rw [hu7pc]; decide)
                set u8 := (u7.setReg .x1 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 0x1e3c#21)
                have hu8m : ∀ a, u8.getMem a = u7.getMem a := fun a => by dsimp only [u8]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
                have hu8r : RegsPreserved [.x1] u7 u8 := fun r hr => by
                  dsimp only [u8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
                obtain ⟨stP, cycP, u9, hstP, hstPLe, hcycPLe, hu9pc, _, _, hu9buf⟩ :=
                  packSig_spec_cond hc.ps ps 0xfffbf0#64 (by decide) (by decide) (by decide)
                    u8 (by dsimp only [u8, MachineState.setPC]; rw [hu7pc]; decide)
                    ((hu8r .x2 (by simp)).trans hu7sp)
                    (hu7ro.of_memEqOutside (ranges := []) (fun a _ => hu8m a) (by simp))
                    (hu7pm.of_memEqOutside (rs := []) (fun a _ => hu8m a) (by simp) (by simp) (by simp) (by simp))
                have hu9pc' : u9.pc = 0x12cc#64 := by
                  rw [hu9pc]; dsimp only [u8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu7pc]; decide
                have hstS := symRun_reloc sgSuccSym sgIndepSucc (CodeAt.sub hc.sg 179 2 (by decide)) u9 (by rw [hu9pc']; decide) (by trivial)
                set t := sgSuccSym.res.st.toState u9 (sgSuccSym.res.pc.eval u9 + ((0x1000#64 + BitVec.ofNat 64 (4 * 179)) - 0x1000#64))
                have htpc : t.pc = 0x12d4#64 := by rw [SymState.toState_pc]; dsimp only [sgSuccSym.res, E.eval]; decide
                have htm : ∀ a, t.getMem a = u9.getMem a := SymState.memEq_of_nil sgMemSucc u9 _
                have hft : fetch signImage t = some (.base .ECALL) := by
                  rw [CodeAt.fetch_at hc.sg 181 0x00000073#32 rfl t (by rw [htpc]; decide), decode_ecall]
                have htbuf : Encodable ps → readOutput submission.sizes submission.layout .sign t = encodeSig ps := fun henc => by
                  have hrb : readBuffer t 0x50 2832 = readBuffer u9 0x50 2832 := by
                    unfold readBuffer; apply congrArg (BitVec.ofNat _)
                    apply Finset.sum_congr rfl; intro i _
                    unfold MachineState.getByte; rw [htm]
                  exact hrb.trans (hu9buf henc)
                refine (SimRun.of_steps_val (some ps) ((hjalPS.trans hstP).trans hstS)).conseq
                  (by dsimp only [sgSuccSym.res]; omega) ?_
                rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
                exact ⟨rfl, by dsimp only [sgSuccSym.res]; omega, by dsimp only [sgSuccSym.res]; omega, hft,
                  by rw [SymState.toState_getReg]; rfl, by rw [SymState.toState_getReg]; rfl, htbuf⟩)
          rw [bind_pure] at hfin
          exact hfin.conseq (by dsimp only [sgSet6Sym.res]; omega) (by
            rintro t opt c3 ⟨_, _, _, _, ⟨_, ⟨hstL, hcycL, _⟩, _, rfl⟩, _, ⟨rfl, hst4, hcyc4, hft, ht5, hres⟩, _, rfl⟩ _
            exact ⟨by dsimp only [ExecCost.add, sgSet6Sym.res]; omega,
              by dsimp only [ExecCost.add, sgSet6Sym.res]; omega, hft, ht5, hres⟩))
      have hleRest : stM + 1 + (24 + SG_LOOP_MAX_STEPS M_FTS 0 + 45005) ≤ SG_REST_STEPS := by
        unfold SG_REST_STEPS; generalize SG_LOOP_MAX_STEPS M_FTS 0 = L; clear *- hstMLe; omega
      exact hbindP.conseq hleRest (by
        rintro t opt c2 ⟨_, _, _, _, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _, ⟨hst3, hcyc3, hft, ht5, hres⟩, _, rfl⟩ _
        exact ⟨by dsimp only [ExecCost.add]; unfold SG_REST_STEPS; generalize SG_LOOP_MAX_STEPS M_FTS 0 = L at hst3 ⊢; clear *- hstMLe hst3; omega,
          by dsimp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES]; unfold SG_REST_CYCLES; rw [hblksP]; generalize SG_LOOP_MAX_CYCLES M_FTS 0 = L at hcyc3 ⊢; clear *- hcycMLe hcyc3; omega,
          hft, ht5, hres⟩))
=======
      have hu2sp : u2.getReg .x2 = 0xfffbf0#64 := (hu2pr1 .x2 (by decide)).trans ((hu1r .x2 (by simp)).trans ((hu0pr .x2 (by simp)).trans hs0_sp))
      obtain ⟨stM, cycM, u3, hstM, hstMLe, hcycMLe, hu3pc, hu3sp, hu3_5, hu3_10, hu3_11, hu3_12, hu3q,
        hu3_ro, hu3_sk, hu3_msg, hu3_l3, hu3_top, hu3_dpA, hu3_dpB, hu3_cum, hu3_b3, hu3_b2⟩ :=
        sg_setup_mid hc (skPrfOf sk) (skSeedOf sk) msg res.1 hu2_l3M u2 hu2pc' hu2sp
          (hs0_ro.of_memEqOutside hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide))
          (skPrfInMem_of_memEqOutside hs0_prf hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide))
          (hs0_sk.of_memEqOutside hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (left; decide))
            (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (left; decide)))
          (msgInMem_of_memEqOutside hs0_msg hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (left; decide)))
          hu2_l3
          (dp0Zeroed_of_memEqOutside hs0_zA hu2m (by decide) (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide)))
          (dp0Zeroed_of_memEqOutside hs0_zB hu2m (by decide) (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide)))
          (badL3InMem_of_memEqOutside hs0_b3 hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide)))
          (badL2InMem_of_memEqOutside hs0_b2 hu2m (fun r hr => by unfold bl3Range at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide)))
      have hf_prf : fetch signImage u3 = some (.base .ECALL) := by
        rw [CodeAt.fetch_at hc.sg 53 0x00000073#32 rfl u3 (by rw [hu3pc]; decide), decode_ecall]
      have hval_prf : hashArgumentsValid u3 = true :=
        hashArgumentsValid_of u3 0x1000#64 0x1040#64 1 hu3_10 hu3_11 hu3_12 le_rfl (by decide) (by decide) (by decide) (by decide)
      have hrunP := SimRun.steps_then hstM (SimRun.of_hash hf_prf hu3_5 hval_prf hu3q)
      have hblksP : (wirePrfMsg (skPrfOf sk) msg).blocks = 1 := blocks_wirePrfMsg _ _
      -- Bind `prfR` -> `sgSet6` (`54..64`) + `sg_prep_hbuf` (`65..76`) + `sg_trial_loop` + terminal exit
      have hbindP := hrunP.bind
        (ideal₂ := fun prfR => signTryLoopParsed (skSeedOf sk) msg res.1 (rOfAns prfR) M_FTS 0 0 [] [])
        (m₂ := 24 + SG_LOOP_MAX_STEPS M_FTS 0 + 45005)
        (P₂ := fun _ _ _ t opt c3 =>
          c3.steps ≤ 24 + SG_LOOP_MAX_STEPS M_FTS 0 + 45005 ∧
          c3.cycles ≤ 24 + SG_LOOP_MAX_CYCLES M_FTS 0 + 55005 ∧
          fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
          match opt with
          | none => t.getReg .x10 = 1#64
          | some ps => t.getReg .x10 = 0#64 ∧
              (Encodable ps → readOutput submission.sizes submission.layout .sign t = encodeSig ps))
        (fun u4 prfR _ hPu4 _ => by
          obtain ⟨_, ⟨rfl, rfl⟩, _, rfl⟩ := hPu4
          set u4' := writeHash u3 prfR
          have hu4pc : u4'.pc = 0x10d8#64 := by dsimp only [u4']; rw [writeHash_pc, hu3pc]; decide
          have hu4m : MemEqOutside [(0x1040, 0x1060)] u3 u4' := fun a ha => by
            have hne := ha (0x1040, 0x1060) (by simp)
            exact writeHash_getMem_ne u3 prfR a
              (by rw [hu3_12]; intro h; subst h; simp at hne) (by rw [hu3_12]; intro h; subst h; simp at hne)
              (by rw [hu3_12]; intro h; subst h; simp at hne) (by rw [hu3_12]; intro h; subst h; simp at hne)
          have hu4_12 : u4'.getReg .x12 = 0x1040#64 := (writeHash_getReg u3 prfR .x12).trans hu3_12
          have hu4_out : u4'.getMem 0x1040#64 = prfR.extractLsb' 0 64 ∧ u4'.getMem 0x1048#64 = prfR.extractLsb' 64 64 := by
            have hw := writeHash_getMem_words u3 prfR; rw [hu3_12] at hw; exact ⟨hw.1, hw.2.1⟩
          have hu4_top : TopTargetInMem u4' res.1 :=
            topTargetInMem_of_memEqOutside hu3_top hu4m (fun r hr => by simp at hr; subst hr; right; decide)
          have hst6 := symRun_reloc sgSet6Sym sgIndepSet6 (CodeAt.sub hc.sg 54 11 (by decide)) u4' (by rw [hu4pc]; decide)
            (by dsimp only [Result.obligs, Oblig.all, sgSet6Sym.res, Oblig.holds, Addr.eval, E.eval]; rw [hu4_12]; decide)
          set u5 := sgSet6Sym.res.st.toState u4' (sgSet6Sym.res.pc.eval u4' + ((0x1000#64 + BitVec.ofNat 64 (4 * 54)) - 0x1000#64))
          have hu5pc : u5.pc = 0x1104#64 := by rw [SymState.toState_pc]; dsimp only [sgSet6Sym.res, E.eval]; decide
          have hu5m4 : ∀ a, u5.getMem a = u4'.getMem a := SymState.memEq_of_nil sgMemSet6 u4' _
          have hu5m : MemEqOutside [(0x1040, 0x1060)] u3 u5 := fun a ha => (hu5m4 a).trans (hu4m a ha)
          have hu5pr : RegsPreserved [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] u4' u5 := regsPreserved_of_sym sgPresSet6 u4' _
          have hrW := rOfAns_words prfR
          have hu5_env : SgLoopEnv u5 (skSeedOf sk) msg res.1 (rOfAns prfR) 0 0 [] [] :=
            { ro   := hu3_ro.of_memEqOutside hu5m (fun r hr => by simp at hr; subst hr; decide)
              sk   := hu3_sk.of_memEqOutside hu5m (fun r hr => by simp at hr; subst hr; left; decide) (fun r hr => by simp at hr; subst hr; left; decide)
              msgM := msgInMem_of_memEqOutside hu3_msg hu5m (fun r hr => by simp at hr; subst hr; left; decide)
              l3   := l3HeapInMem_of_memEqOutside hu3_l3 hu5m (fun r hr => by simp at hr; subst hr; right; decide)
              topT := topTargetInMem_of_memEqOutside hu4_top (rs := []) (fun a _ => hu5m4 a) (by simp)
              dpA  := hu3_dpA.of_memEqOutside hu5m le_rfl (by decide) (by decide) (fun r hr => by simp at hr; subst hr; right; decide)
              dpB  := hu3_dpB.of_memEqOutside hu5m le_rfl (by decide) (by decide) (fun r hr => by simp at hr; subst hr; right; decide)
              cum  := hu3_cum.of_memEqOutside hu5m (fun r hr => by simp at hr; subst hr; right; decide)
              bL3  := badL3InMem_of_memEqOutside hu3_b3 hu5m (fun r hr => by simp at hr; subst hr; right; decide)
              bL2  := badL2InMem_of_memEqOutside hu3_b2 hu5m (fun r hr => by simp at hr; subst hr; right; decide)
              sp   := (hu5pr .x2 (by simp)).trans ((writeHash_getReg u3 prfR .x2).trans hu3sp)
              s0   := by rw [SymState.toState_getReg]; dsimp only [sgSet6Sym.res, RegFile.get, E.eval, Addr.eval]; rw [hu4_12, hu4_out.1]; exact hrW.1
              s1   := by rw [SymState.toState_getReg]; dsimp only [sgSet6Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]; rw [hu4_12, show (0x1040#64 : Word) + 8#64 = 0x1048#64 from rfl, hu4_out.2]; exact hrW.2
              s2   := by rw [SymState.toState_getReg]; rfl
              s3   := by rw [SymState.toState_getReg]; rfl
              s4   := by rw [SymState.toState_getReg]; rfl
              s5   := by rw [SymState.toState_getReg]; rfl
              s6   := by rw [SymState.toState_getReg]; dsimp only [sgSet6Sym.res, RegFile.get, E.eval, Addr.eval]; exact hu4_top.1
              s7   := by rw [SymState.toState_getReg]; dsimp only [sgSet6Sym.res, RegFile.get, E.eval, Addr.eval]; exact hu4_top.2.1 }
          obtain ⟨u6, hstPH, hu6pc, hu6pr, hu6m, hu6buf⟩ := sg_prep_hbuf_spec hc.sg msg u5 hu5pc hu5_env.msgM
          have hu6_env : SgLoopEnv u6 (skSeedOf sk) msg res.1 (rOfAns prfR) 0 0 [] [] :=
            hu5_env.preserve hu6pr (by decide) hu6m (fun r hr => by simp at hr; subst hr; decide)
              (fun r hr => by simp at hr; subst hr; decide) (fun r hr => by simp at hr; subst hr; right; decide)
              (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
          have hloop := sg_trial_loop_spec hc (skSeedOf sk) msg res.1 hu2_l3M (rOfAns prfR) (M_FTS - 1)
            0 0 [] [] u6 (by decide) (by decide) hu6pc hu6_env hu6buf
          have hmf : M_FTS - 1 + 1 = M_FTS := by decide
          rw [hmf] at hloop
          have hrunL := SimRun.steps_then (hst6.trans hstPH) hloop
          -- Bind loop output -> terminal halt prep (`175..176` for `none`; `178..180` + `pack_sig` for `some ps`)
          have hfin := hrunL.bind
            (ideal₂ := fun opt => pure opt)
            (m₂ := 45005)
            (P₂ := fun _ opt _ t opt' c4 =>
              opt' = opt ∧ c4.steps ≤ 45005 ∧ c4.cycles ≤ 55005 ∧
              fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
              match opt with
              | none => t.getReg .x10 = 1#64
              | some ps => t.getReg .x10 = 0#64 ∧
                  (Encodable ps → readOutput submission.sizes submission.layout .sign t = encodeSig ps))
            (fun u7 opt _ hPu7 _ => by
              obtain ⟨_, ⟨_, _, hpost⟩, _, rfl⟩ := hPu7
              cases opt with
              | none =>
                have hstF := symRun_reloc sgFailSym sgIndepFail (CodeAt.sub hc.sg 175 2 (by decide)) u7 (by rw [hpost]; decide) (by trivial)
                set t := sgFailSym.res.st.toState u7 (sgFailSym.res.pc.eval u7 + ((0x1000#64 + BitVec.ofNat 64 (4 * 175)) - 0x1000#64))
                have htpc : t.pc = 0x12c4#64 := by rw [SymState.toState_pc]; dsimp only [sgFailSym.res, E.eval]; decide
                have hft : fetch signImage t = some (.base .ECALL) := by
                  rw [CodeAt.fetch_at hc.sg 177 0x00000073#32 rfl t (by rw [htpc]; decide), decode_ecall]
                refine (SimRun.of_steps_val none hstF).conseq (by dsimp only [sgFailSym.res]; decide) ?_
                rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
                exact ⟨rfl, by dsimp only [sgFailSym.res]; decide, by dsimp only [sgFailSym.res]; decide, hft,
                  by rw [SymState.toState_getReg]; rfl, by rw [SymState.toState_getReg]; rfl⟩
              | some ps =>
                obtain ⟨hu7pc, hu7sp, hu7ro, hu7pm⟩ := hpost
                have hjalPS := sg_jal hc.sg 178 0x63d010ef#32 0x1e3c#21 rfl rfl u7 (by rw [hu7pc]; decide)
                set u8 := (u7.setReg .x1 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 0x1e3c#21)
                have hu8m : ∀ a, u8.getMem a = u7.getMem a := fun a => by dsimp only [u8]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
                have hu8r : RegsPreserved [.x1] u7 u8 := fun r hr => by
                  dsimp only [u8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
                obtain ⟨stP, cycP, u9, hstP, hstPLe, hcycPLe, hu9pc, _, _, hu9buf⟩ :=
                  packSig_spec_cond hc.ps ps 0xfffbf0#64 (by decide) (by decide) (by decide)
                    u8 (by dsimp only [u8, MachineState.setPC]; rw [hu7pc]; decide)
                    ((hu8r .x2 (by simp)).trans hu7sp)
                    (hu7ro.of_memEqOutside (ranges := []) (fun a _ => hu8m a) (by simp))
                    (hu7pm.of_memEqOutside (rs := []) (fun a _ => hu8m a) (by simp) (by simp) (by simp) (by simp))
                have hu9pc' : u9.pc = 0x12cc#64 := by
                  rw [hu9pc]; dsimp only [u8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu7pc]; decide
                have hstS := symRun_reloc sgSuccSym sgIndepSucc (CodeAt.sub hc.sg 179 2 (by decide)) u9 (by rw [hu9pc']; decide) (by trivial)
                set t := sgSuccSym.res.st.toState u9 (sgSuccSym.res.pc.eval u9 + ((0x1000#64 + BitVec.ofNat 64 (4 * 179)) - 0x1000#64))
                have htpc : t.pc = 0x12d4#64 := by rw [SymState.toState_pc]; dsimp only [sgSuccSym.res, E.eval]; decide
                have htm : ∀ a, t.getMem a = u9.getMem a := SymState.memEq_of_nil sgMemSucc u9 _
                have hft : fetch signImage t = some (.base .ECALL) := by
                  rw [CodeAt.fetch_at hc.sg 181 0x00000073#32 rfl t (by rw [htpc]; decide), decode_ecall]
                have htbuf : Encodable ps → readOutput submission.sizes submission.layout .sign t = encodeSig ps := fun henc => by
                  have hrb : readBuffer t 0x50 2825 = readBuffer u9 0x50 2825 := by
                    unfold readBuffer; apply congrArg (BitVec.ofNat _)
                    apply Finset.sum_congr rfl; intro i _
                    unfold MachineState.getByte; rw [htm]
                  exact hrb.trans (hu9buf henc)
                refine (SimRun.of_steps_val (some ps) ((hjalPS.trans hstP).trans hstS)).conseq
                  (by dsimp only [sgSuccSym.res]; omega) ?_
                rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
                exact ⟨rfl, by dsimp only [sgSuccSym.res]; omega, by dsimp only [sgSuccSym.res]; omega, hft,
                  by rw [SymState.toState_getReg]; rfl, by rw [SymState.toState_getReg]; rfl, htbuf⟩)
          rw [bind_pure] at hfin
          exact hfin.conseq (by dsimp only [sgSet6Sym.res]; omega) (by
            rintro t opt c3 ⟨_, _, _, _, ⟨_, ⟨hstL, hcycL, _⟩, _, rfl⟩, _, ⟨rfl, hst4, hcyc4, hft, ht5, hres⟩, _, rfl⟩ _
            exact ⟨by dsimp only [ExecCost.add, sgSet6Sym.res]; omega,
              by dsimp only [ExecCost.add, sgSet6Sym.res]; omega, hft, ht5, hres⟩))
      have hleRest : stM + 1 + (24 + SG_LOOP_MAX_STEPS M_FTS 0 + 45005) ≤ SG_REST_STEPS := by
        unfold SG_REST_STEPS; generalize SG_LOOP_MAX_STEPS M_FTS 0 = L; clear *- hstMLe; omega
      exact hbindP.conseq hleRest (by
        rintro t opt c2 ⟨_, _, _, _, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _, ⟨hst3, hcyc3, hft, ht5, hres⟩, _, rfl⟩ _
        exact ⟨by dsimp only [ExecCost.add]; unfold SG_REST_STEPS; generalize SG_LOOP_MAX_STEPS M_FTS 0 = L at hst3 ⊢; clear *- hstMLe hst3; omega,
          by dsimp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES]; unfold SG_REST_CYCLES; rw [hblksP]; generalize SG_LOOP_MAX_CYCLES M_FTS 0 = L at hcyc3 ⊢; clear *- hcycMLe hcyc3; omega,
          hft, ht5, hres⟩))
>>>>>>> theirs
  -- 3. Halt at `CYCLE_LIMIT`
  have htotSteps : 3 + BL3_MAX_STEPS + (SEARCH_MAX_STEPS + (1 + SG_REST_STEPS)) + 1 ≤ CYCLE_LIMIT := by
    unfold SG_REST_STEPS BL3_MAX_STEPS BL3_LEAF_STEPS SG_LOOP_MAX_STEPS SEARCH_MAX_STEPS M_FTS CYCLE_LIMIT
    omega
  have htotCycles : 3 + BL3_MAX_CYCLES + ((353 * 32767 + 11) + (1 + SG_REST_CYCLES)) + 1 < CYCLE_LIMIT := by
    unfold SG_REST_CYCLES BL3_MAX_CYCLES BL3_LEAF_CYCLES SG_LOOP_MAX_CYCLES ORACLE_QUERY_RISCV_CYCLES M_FTS CYCLE_LIMIT
    omega
  exact hrunAll.halt htotSteps (by
    rintro t opt c ⟨_, _, c1, c2, _, _, ⟨hcyc, hft, ht5, hres⟩, _, rfl⟩ _
    refine ⟨hft, ht5, ?_, rfl, ?_⟩
    · show (c1.add c2).cycles + 1 < CYCLE_LIMIT
      omega
    · cases opt with
      | none => simp [hres]
      | some ps => simp [hres.1]; exact hres.2)

theorem sign_execSim (sk : SecretKey) (msg : Message) :
    ExecSim
      (fun e opt blks _ =>
        e.cycles < CYCLE_LIMIT ∧
        e.compressions = blks ∧
        match opt with
        | none => e.exit = .failure
        | some sig => e.exit = .success ∧
            readOutput submission.sizes submission.layout .sign e.state = sig)
      (Riscv.execute signImage CYCLE_LIMIT (initialState submission .sign (sk, msg)))
      (signIdeal sk msg) := by
  have h1 := SgIdealInv.ExecSim.with_idealInv (sign_execSim_parsed sk msg) (idealInv_signIdealParsed sk msg)
  have h2 : ExecSim
      (fun e opt blks _ =>
        e.cycles < CYCLE_LIMIT ∧
        e.compressions = blks ∧
        match Option.map encodeCompactSig opt with
        | none => e.exit = .failure
        | some sig => e.exit = .success ∧
            readOutput submission.sizes submission.layout .sign e.state = sig)
      (Riscv.execute signImage CYCLE_LIMIT (initialState submission .sign (sk, msg)))
      (signIdealParsed sk msg) :=
    h1.conseq fun e opt blks calls ⟨⟨hcyc, hblks, hmatch⟩, hinv⟩ => by
      refine ⟨hcyc, hblks, ?_⟩
      cases opt with
      | none => exact hmatch
      | some ps => exact ⟨hmatch.1, hmatch.2 (hinv ps rfl)⟩
  rw [← signIdeal_eq_map_parsed sk msg]
  exact execSim_map_right (Option.map encodeCompactSig) h2

private theorem eval_run_output (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).output =
      let e := evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))
      if e.exit = .success then some (readOutput sub.sizes sub.layout prog e.state) else none := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem eval_run_compressions (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).compressions =
      (evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))).compressions := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem eval_run_cycles (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).cycles =
      (evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))).cycles := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem allQueriesBounded_bind_local {α β : Type} {p : OracleComp HashSpec α}
    {k : α → OracleComp HashSpec β} (hp : AllQueriesBounded p) (hk : ∀ a, AllQueriesBounded (k a)) :
    AllQueriesBounded (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa using hk a
  | query_bind q f ih => rw [bind_assoc]; exact ⟨hp.1, fun v => ih v (hp.2 v)⟩

theorem sign_output (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).output =
      evalWithAnswerFn h (signIdeal sk msg) := by
  have h1 := eval_run_output submission .sign (sk, msg) h
  have himg : submission.image .sign = signImage := rfl
  rw [himg] at h1
  obtain ⟨_, _, hmatch⟩ := (sign_execSim sk msg).eval h
  rw [h1]
  generalize evalWithAnswerFn h (signIdeal sk msg) = opt at hmatch ⊢
  cases opt with
  | none => dsimp only at hmatch ⊢; rw [hmatch]; rfl
  | some sig => dsimp only at hmatch ⊢; rw [hmatch.1, hmatch.2]; rfl

theorem sign_compBlocks (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).compressions =
      compBlocks h (signIdeal sk msg) := by
  have h1 := eval_run_compressions submission .sign (sk, msg) h
  have himg : submission.image .sign = signImage := rfl
  rw [himg] at h1
  exact h1.trans ((sign_execSim sk msg).eval h).2.1

theorem sign_cycles (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).cycles < CYCLE_LIMIT := by
  have h1 := eval_run_cycles submission .sign (sk, msg) h
  have himg : submission.image .sign = signImage := rfl
  rw [himg] at h1
  exact h1 ▸ ((sign_execSim sk msg).eval h).1

theorem sign_bounded (sk : SecretKey) (msg : Message) :
    AllQueriesBounded (submission.run .sign (sk, msg)) := by
  unfold Submission.run
  exact allQueriesBounded_bind_local (allQueriesBounded_execute _ _ _) (fun _ => trivial)

theorem sign_termination (h : Hash) (sk : SecretKey) (msg : Message) :
    let e := evalWithAnswerFn h (Riscv.execute (submission.image .sign) CYCLE_LIMIT
      (initialState submission .sign (sk, msg)))
    e.exit ≠ .unfinished ∧
    (e.exit = .success ↔ (evalWithAnswerFn h (signIdeal sk msg)).isSome) := by
  have himg : submission.image .sign = signImage := rfl
  dsimp only; rw [himg]
  obtain ⟨_, _, hmatch⟩ := (sign_execSim sk msg).eval h
  generalize evalWithAnswerFn h (signIdeal sk msg) = opt at hmatch ⊢
  cases opt with
  | none => dsimp only at hmatch ⊢; simp [hmatch]
  | some sig => dsimp only at hmatch ⊢; simp [hmatch.1]

end ShrincsGolfCandidate.M167_2832.Machine.SignProof
