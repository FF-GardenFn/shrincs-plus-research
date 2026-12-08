import ShrincsGolfCandidate.M167_2832.Machine.SVLowerCode
import ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
import ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
import ShrincsGolfCandidate.M167_2832.Machine.HtPadLeafProof

/-!
# `M167_2832` Recursive HT Subtree Sign Proof (`HtTreeSignProof.lean`)

Proves `htSubtree_spec` (`CODE_ht_subtree`, 88 insns at `SG_PC_ht_subtree = 0x2a10`),
matching `Scheme.htSubtreeM` for HT layers `0..2` (`h ≤ 9`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.HtPadLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

/-! ### Code Bundle & Symbolic Basic Blocks -/

structure HtSubtreeCode (image : Image) : Prop where
  htl : HtLeafCode image SG_PC_hout_nodem
  hts : CodeAt image SG_PC_ht_subtree CODE_ht_subtree
  retain : CodeAt image 0x358c#64 SVLowerCode.retainWords

theorem htSubtreeCode_SG : HtSubtreeCode signImage :=
  ⟨htLeafCode_SG, SVLowerCode.codeAt_subtree, SVLowerCode.codeAt_retain⟩

def htsEntry  : List (BitVec 32) := CODE_ht_subtree.take 1
def htsPreChk : List (BitVec 32) := (CODE_ht_subtree.drop 1).take 1
def htsPreLd  : List (BitVec 32) := (CODE_ht_subtree.drop 2).take 5
def htsBPro   : List (BitVec 32) := (CODE_ht_subtree.drop 8).take 3
def htsBSel   : List (BitVec 32) := (CODE_ht_subtree.drop 11).take 2
def htsBSet1  : List (BitVec 32) := (CODE_ht_subtree.drop 13).take 1
def htsBLfArg : List (BitVec 32) := (CODE_ht_subtree.drop 14).take 5
def htsBPadArg : List (BitVec 32) := (CODE_ht_subtree.drop 21).take 3
def htsBRet   : List (BitVec 32) := (CODE_ht_subtree.drop 25).take 2
def htsRPro   : List (BitVec 32) := (CODE_ht_subtree.drop 28).take 11
def htsRMid   : List (BitVec 32) := (CODE_ht_subtree.drop 40).take 5
def htsRPost  : List (BitVec 32) := (CODE_ht_subtree.drop 46).take 7
def htsRHiChk : List (BitVec 32) := (CODE_ht_subtree.drop 53).take 3
def htsRAuthC : List (BitVec 32) := (CODE_ht_subtree.drop 56).take 7
def htsRStR   : List (BitVec 32) := (CODE_ht_subtree.drop 63).take 3
def htsRStL   : List (BitVec 32) := (CODE_ht_subtree.drop 67).take 3
def htsRHdr   : List (BitVec 32) := (CODE_ht_subtree.drop 70).take 10
def htsREp    : List (BitVec 32) := (CODE_ht_subtree.drop 83).take 4

/-- The hook, two stores, replayed load and backward jump are separate steps.
    In particular the load is not in the block used at 0x2b5c. -/
def htsKeep := SVLowerCode.retainWords.take 2
def htsReplay := (SVLowerCode.retainWords.drop 2).take 1
shrincs_block htsKeepSym := symRun {} htsKeep 0x1000#64 4
shrincs_block htsReplaySym := symRun {} htsReplay 0x1000#64 3

shrincs_block htsEntrySym   := symRun {} htsEntry   0x1000#64 4
shrincs_block htsPreChkSym  := symRun {} htsPreChk  0x1000#64 4
shrincs_block htsPreLdSym   := symRun {} htsPreLd   0x1000#64 8
shrincs_block htsBProSym    := symRun {} htsBPro    0x1000#64 6
shrincs_block htsBSelSym    := symRun {} htsBSel    0x1000#64 4
shrincs_block htsBSet1Sym   := symRun {} htsBSet1   0x1000#64 4
shrincs_block htsBLfArgSym  := symRun {} htsBLfArg  0x1000#64 8
shrincs_block htsBPadArgSym := symRun {} htsBPadArg 0x1000#64 6
shrincs_block htsBRetSym    := symRun {} htsBRet    0x1000#64 4
shrincs_block htsRProSym    := symRun {} htsRPro    0x1000#64 14
shrincs_block htsRMidSym    := symRun {} htsRMid    0x1000#64 8
shrincs_block htsRPostSym   := symRun {} htsRPost   0x1000#64 10
shrincs_block htsRHiChkSym  := symRun {} htsRHiChk  0x1000#64 6
shrincs_block htsRAuthCSym  := symRun {} htsRAuthC  0x1000#64 10
shrincs_block htsRStRSym    := symRun {} htsRStR    0x1000#64 6
shrincs_block htsRStLSym    := symRun {} htsRStL    0x1000#64 6
shrincs_block htsRHdrSym    := symRun {} htsRHdr    0x1000#64 14
shrincs_block htsREpSym     := symRun {} htsREp     0x1000#64 8

theorem htsIndepEntry   : allPcIndep htsEntry   = true := rfl
theorem htsIndepPreChk  : allPcIndep htsPreChk  = true := rfl
theorem htsIndepPreLd   : allPcIndep htsPreLd   = true := rfl
theorem htsIndepBPro    : allPcIndep htsBPro    = true := rfl
theorem htsIndepBSel    : allPcIndep htsBSel    = true := rfl
theorem htsIndepBSet1   : allPcIndep htsBSet1   = true := rfl
theorem htsIndepBLfArg  : allPcIndep htsBLfArg  = true := rfl
theorem htsIndepBPadArg : allPcIndep htsBPadArg = true := rfl
theorem htsIndepBRet    : allPcIndep htsBRet    = true := rfl
theorem htsIndepRPro    : allPcIndep htsRPro    = true := rfl
theorem htsIndepRMid    : allPcIndep htsRMid    = true := rfl
theorem htsIndepRPost   : allPcIndep htsRPost   = true := rfl
theorem htsIndepRHiChk  : allPcIndep htsRHiChk  = true := rfl
theorem htsIndepRAuthC  : allPcIndep htsRAuthC  = true := rfl
theorem htsIndepRStR    : allPcIndep htsRStR    = true := rfl
theorem htsIndepRStL    : allPcIndep htsRStL    = true := rfl
theorem htsIndepRHdr    : allPcIndep htsRHdr    = true := rfl
theorem htsIndepREp     : allPcIndep htsREp     = true := rfl

theorem htsPresEntry   : regFilePreserved [] htsEntrySym.res.st.regs = true := rfl
theorem htsPresPreChk  : regFilePreserved [] htsPreChkSym.res.st.regs = true := rfl
theorem htsPresPreLd   : regFilePreserved [.x5, .x10, .x11, .x12] htsPreLdSym.res.st.regs = true := rfl
theorem htsPresBPro    : regFilePreserved [.x2] htsBProSym.res.st.regs = true := rfl
theorem htsPresBSel    : regFilePreserved [.x13] htsBSelSym.res.st.regs = true := rfl
theorem htsPresBSet1   : regFilePreserved [.x13] htsBSet1Sym.res.st.regs = true := rfl
theorem htsPresBLfArg  : regFilePreserved [.x10, .x11, .x12, .x14, .x15] htsBLfArgSym.res.st.regs = true := rfl
theorem htsPresBPadArg : regFilePreserved [.x10, .x11, .x12] htsBPadArgSym.res.st.regs = true := rfl
theorem htsPresBRet    : regFilePreserved [.x1, .x2] htsBRetSym.res.st.regs = true := rfl
theorem htsPresRPro    : regFilePreserved [.x2, .x5, .x8, .x9, .x10, .x11, .x18] htsRProSym.res.st.regs = true := rfl
theorem htsPresRMid    : regFilePreserved [.x10, .x11] htsRMidSym.res.st.regs = true := rfl
theorem htsPresRPost   : regFilePreserved [.x12, .x13, .x14, .x15, .x16, .x17] htsRPostSym.res.st.regs = true := rfl
theorem htsPresRHiChk  : regFilePreserved [.x5] htsRHiChkSym.res.st.regs = true := rfl
theorem htsPresRAuthC  : regFilePreserved [.x5, .x6, .x7] htsRAuthCSym.res.st.regs = true := rfl
theorem htsPresRStR    : regFilePreserved [] htsRStRSym.res.st.regs = true := rfl
theorem htsPresRStL    : regFilePreserved [] htsRStLSym.res.st.regs = true := rfl
theorem htsPresRHdr    : regFilePreserved [.x5, .x10, .x11] htsRHdrSym.res.st.regs = true := rfl
theorem htsPresREp     : regFilePreserved [.x1, .x2, .x8, .x9, .x18] htsREpSym.res.st.regs = true := rfl

theorem htsMemEntry   : htsEntrySym.res.st.mem = [] := rfl
theorem htsMemPreChk  : htsPreChkSym.res.st.mem = [] := rfl
theorem htsMemPreLd   : htsPreLdSym.res.st.mem = [] := rfl
theorem htsMemBSel    : htsBSelSym.res.st.mem = [] := rfl
theorem htsMemBSet1   : htsBSet1Sym.res.st.mem = [] := rfl
theorem htsMemBLfArg  : htsBLfArgSym.res.st.mem = [] := rfl
theorem htsMemBPadArg : htsBPadArgSym.res.st.mem = [] := rfl
theorem htsMemBRet    : htsBRetSym.res.st.mem = [] := rfl
theorem htsMemRPost   : htsRPostSym.res.st.mem = [] := rfl
theorem htsMemRHiChk  : htsRHiChkSym.res.st.mem = [] := rfl
theorem htsMemRAuthC  : htsRAuthCSym.res.st.mem = [] := rfl
theorem htsMemRHdr    : htsRHdrSym.res.st.mem = [] := rfl
theorem htsMemREp     : htsREpSym.res.st.mem = [] := rfl

/-! A returned frame is not a NodeAt: the third left limb is dead when the
right two words are retained. Heights are child heights, not base leaves. -/
abbrev RightRows := Nat → Node × Node

def frameAt (p : Word) (h k : Nat) : Word :=
  BitVec.ofNat 64 (p.toNat - 64 * (h-k))

def twoAt (s : MachineState) (f : Word) (off : Nat) (x : Node) : Prop :=
  s.getMem (f + BitVec.ofNat 64 off) = nodeLo0 x ∧
  s.getMem (f + BitVec.ofNat 64 (off+8)) = nodeLo1 x

/-- The four fixed left operands and D: exactly ten words read after 2f4c. -/
def RightSpineAt (p : Word) (s : MachineState) (w : RightRows) : Prop :=
  (∀ k, 5 ≤ k → k < 9 → twoAt s (frameAt p 9 k) 32 (w k).1) ∧
  twoAt s (frameAt p 9 5) 48 (w 5).2

def emptyRows : RightRows := fun _ => (0,0)

def extendRows (rs : RightRows) (k : Nat) (l r : Node) : RightRows :=
  if k < 5 then rs else fun j => if j = k then (l,r) else rs j

def ReturnedRows (p : Word) (s : MachineState) (h : Nat) (w : RightRows) : Prop :=
  ∀ k, 5 ≤ k → k < h →
    twoAt s (frameAt p h k) 32 (w k).1 ∧
    twoAt s (frameAt p h k) 48 (w k).2 ∧ InMerkle (w k).1 ∧ InMerkle (w k).2

theorem ReturnedRows.spine {p s w} (hr : ReturnedRows p s 9 w) : RightSpineAt p s w :=
  ⟨fun k hk hh => (hr k hk hh).1, (hr 5 (by decide) (by decide)).2.1⟩

/-! ### Ranges, Bounds & Arithmetic Helpers -/

def htsLeafSteps (maxStep : Nat) : Nat := 250 + 11 * (260 + 38 * maxStep)

def htsLeafCycles (maxStep : Nat) : Nat :=
  250 + 11 * (260 + (42 + 2 * ORACLE_QUERY_RISCV_CYCLES) * maxStep + ORACLE_QUERY_RISCV_CYCLES) +
    6 * ORACLE_QUERY_RISCV_CYCLES

def htsStepBound (maxStep h : Nat) : Nat :=
  2 ^ h * (htsLeafSteps maxStep + 104) - 104

def htsCycBound (maxStep h : Nat) : Nat :=
  2 ^ h * (htsLeafCycles maxStep + 104 + ORACLE_QUERY_RISCV_CYCLES) - (104 + ORACLE_QUERY_RISCV_CYCLES)

/-- Memory footprint written by `ht_subtree` at height `h`. When `inSub = false`,
    neither `ADDR_SG_AUTH` nor `ADDR_SG_CHAINS` is touched! -/
def htsRange (sp : Word) (h : Nat) (inSub : Bool) : List (Nat × Nat) :=
  if inSub then
    [(0x1000, 0x1060), (0x1600, 0x1780), (0x5c600, 0x5c600 + 32 * h),
     (0x5c800, 0x5cac0), (sp.toNat - (64 * h + 144), sp.toNat)]
  else
    [(0x1000, 0x1060), (0x1600, 0x1780), (sp.toNat - (64 * h + 144), sp.toNat)]

theorem htsStepBound_zero (maxStep : Nat) : htsStepBound maxStep 0 = htsLeafSteps maxStep := by
  unfold htsStepBound; simp

theorem htsCycBound_zero (maxStep : Nat) : htsCycBound maxStep 0 = htsLeafCycles maxStep := by
  unfold htsCycBound; omega

theorem htsStepBound_succ (maxStep h : Nat) :
    htsStepBound maxStep (h + 1) = 2 * htsStepBound maxStep h + 104 := by
  unfold htsStepBound
  have hp : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
  have hge : 104 ≤ 2 ^ h * (htsLeafSteps maxStep + 104) := by nlinarith
  rw [Nat.pow_succ', Nat.mul_assoc]; omega

theorem htsCycBound_succ (maxStep h : Nat) :
    htsCycBound maxStep (h + 1) = 2 * htsCycBound maxStep h + (104 + ORACLE_QUERY_RISCV_CYCLES) := by
  unfold htsCycBound
  have hp : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
  have hge : 104 + ORACLE_QUERY_RISCV_CYCLES ≤
      2 ^ h * (htsLeafCycles maxStep + 104 + ORACLE_QUERY_RISCV_CYCLES) := by nlinarith
  rw [Nat.pow_succ', Nat.mul_assoc]; omega

theorem hts_j {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x0 imm)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 imm)) :=
  Steps.of_j (by rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec])

theorem hts_sp_off (sp : Word) (k : Nat) (negC : Word)
    (hspLo : k ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000) (hc : negC.toNat + k = 2 ^ 64)
    (off : Nat) (hoff : off ≤ k) :
    (sp + negC + BitVec.ofNat 64 off).toNat = sp.toNat - k + off := by
  have hsp' : sp + negC = BitVec.ofNat 64 (sp.toNat - k) := bv_add_neg_const sp negC k hspHi hspLo hc
  rw [hsp', BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem hts_packHdr0_hHt (layer idx h : Nat) (hly : layer < 3) (hidx : idx < 1024) (hh : h < 10) :
    ((((0x200#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 idx <<< 16)) |||
      (BitVec.ofNat 64 h <<< 28))) = packHdr0 0 KIND_H_HT layer idx h 0 0 := by
  have hm := packHdr0_or_fields 0 KIND_H_HT layer idx h 0 (by decide) (by decide) (by omega) (by omega) (by omega) (by decide)
  simpa [KIND_H_HT, show (0#64 ||| (2#64 <<< 8) : Word) = 0x200#64 from by decide] using hm

theorem hts_auth_addr (h : Nat) (hh : h < 10) :
    ADDR_SG_AUTH + (BitVec.ofNat 64 h <<< 5) = ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h) :=
  bv_outptr_eq ADDR_SG_AUTH h (by omega)

theorem hts_auth_toNat (h off : Nat) (hh : h < 10) (hoff : off ≤ 16) :
    (ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h) + BitVec.ofNat 64 off).toNat = 0x5c600 + 32 * h + off := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_AUTH]; omega

theorem hts_wotsDigs_toNat (c : Nat) (hc : c < 22) :
    (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)).toNat = 0x1260 + 8 * c := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_WOTS_DIGS]; omega

theorem hts_range_weaken {sp1 sp2 : Word} {h1 h2 : Nat} {b1 b2 : Bool}
    {s t : MachineState} (hm : MemEqOutside (htsRange sp1 h1 b1) s t)
    (hlo : sp2.toNat - (64 * h2 + 144) ≤ sp1.toNat - (64 * h1 + 144))
    (hhi : sp1.toNat ≤ sp2.toNat) (hh : h1 ≤ h2) (hb : b1 = true → b2 = true) :
    MemEqOutside (htsRange sp2 h2 b2) s t := by
  refine hm.sgWeaken (fun r hr => ?_)
  cases b1 <;> cases b2
  · simp only [htsRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hlo, hhi⟩
  · simp only [htsRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
    · exact ⟨(sp2.toNat - (64 * h2 + 144), sp2.toNat), by simp [htsRange], hlo, hhi⟩
  · exact absurd (hb rfl) (by decide)
  · simp only [htsRange, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨(0x1000, 0x1060), by simp [htsRange], le_rfl, le_rfl⟩
    · exact ⟨(0x1600, 0x1780), by simp [htsRange], le_rfl, le_rfl⟩
    · exact ⟨(0x5c600, 0x5c600 + 32 * h2), by simp [htsRange], le_rfl, by omega⟩
    · exact ⟨(0x5c800, 0x5cac0), by simp [htsRange], le_rfl, le_rfl⟩
    · exact ⟨(sp2.toNat - (64 * h2 + 144), sp2.toNat), by simp [htsRange], hlo, hhi⟩

theorem hts_preserve_inputs {sp : Word} {h : Nat} {inSub : Bool} {s t : MachineState}
    {skSeed : BitVec 128} {digs : WotsDigits} {layer : Nat} {preNode : Node}
    (hm : MemEqOutside (htsRange sp h inSub) s t)
    (hspLo : 0x100000 + 64 * h + 16 ≤ sp.toNat) (hly : layer < 3)
    (hsk : SkSeedInMem s skSeed) (hdigs : WotsDigsInMem s digs (htL layer))
    (hpre : NodeAt s ADDR_AUTH0 preNode) :
    SkSeedInMem t skSeed ∧ WotsDigsInMem t digs (htL layer) ∧ NodeAt t ADDR_AUTH0 preNode := by
  have hL : htL layer ≤ 22 := by
    unfold htL; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 by omega) with rfl | rfl | rfl <;> decide
  have hlow : ∀ a : Nat, a < 0x15f0 → a < 0x1000 ∨ 0x1060 ≤ a →
      ∀ r ∈ htsRange sp h inSub, a < r.1 ∨ r.2 ≤ a := fun a ha1 ha2 r hr => by
    cases inSub <;> simp only [htsRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl | rfl <;> omega
    · rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega
  refine ⟨hsk.of_memEqOutside hm (hlow 0x10 (by omega) (by omega)) (hlow 0x18 (by omega) (by omega)),
          hdigs.of_memEqOutside hm (fun c hc => by
            rw [hts_wotsDigs_toNat c (by omega)]; exact hlow _ (by omega) (by omega)),
          hpre.of_memEqOutside hm
            (by rw [show (ADDR_AUTH0 : Word).toNat = 0x1360 from rfl]; exact hlow 0x1360 (by omega) (by omega))
            (by rw [show (ADDR_AUTH0 + 8#64 : Word).toNat = 0x1368 from rfl]; exact hlow 0x1368 (by omega) (by omega))
            (by rw [show (ADDR_AUTH0 + 16#64 : Word).toNat = 0x1370 from rfl]; exact hlow 0x1370 (by omega) (by omega))⟩

theorem sgChains_of_memEq_hts {s t : MachineState} {xs : List Node} {sp : Word} {h : Nat}
    (hxs : SgChainsInMem s xs) (hm : MemEqOutside (htsRange sp h false) s t)
    (hlen : xs.length ≤ 22) (hspLo : 0x100000 + 64 * h + 16 ≤ sp.toNat) :
    SgChainsInMem t xs := fun j hj => by
  have hnd := hxs j hj
  have h0 : (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * j)).toNat = 0x5c800 + 32 * j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega
  have h8 : (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * j) + 8#64).toNat = 0x5c800 + 32 * j + 8 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega
  have h16 : (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * j) + 16#64).toNat = 0x5c800 + 32 * j + 16 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega
  have hout : ∀ a : Nat, 0x5c800 ≤ a → a ≤ 0x5cac0 → ∀ r ∈ htsRange sp h false, a < r.1 ∨ r.2 ≤ a :=
    fun a ha1 ha2 r hr => by
      simp only [htsRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> omega
  exact hnd.of_memEqOutside hm
    (by rw [h0]; exact hout _ (by omega) (by omega))
    (by rw [h8]; exact hout _ (by omega) (by omega))
    (by rw [h16]; exact hout _ (by omega) (by omega))

/-! ### Recursive `ht_subtree` Specification (`h ≤ 9`) -/

theorem htSubtree_base_spec {image : Image} (hc : HtSubtreeCode image)
    (skSeed : BitVec 128) (layer tree targetLf : Nat) (digs : WotsDigits)
    (precompSib : Nat) (precompNode : Node)
    (hly : layer < 3) (htgt : targetLf < htN layer) (hpre_ne : precompSib ≠ targetLf)
    (hpre_lt : precompSib < 1024)
    (hdigB : ∀ c < htL layer, wotsNat digs c ≤ htW layer - 1)
    (baseIdx : Nat) (sp : Word) (s : MachineState)
    (hbase : baseIdx + 2 ^ 0 ≤ 1024)
    (hsp8 : sp.toNat % 8 = 0)
    (hspLo : 0x100000 + 64 * 0 + 16 ≤ sp.toNat)
    (hspHi : sp.toNat ≤ 0x1000000)
    (hpc : s.pc = SG_PC_ht_subtree)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 baseIdx)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 layer)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 targetLf)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 precompSib)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 (htN layer))
    (h25 : s.getReg .x25 = BitVec.ofNat 64 (htL layer))
    (h26 : s.getReg .x26 = BitVec.ofNat 64 (htW layer - 1))
    (hsk : SkSeedInMem s skSeed)
    (hdigs : WotsDigsInMem s digs (htL layer))
    (hpre : NodeAt s ADDR_AUTH0 precompNode) :
    SimRun image s (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode 0 baseIdx)
      (htsStepBound (htW layer - 1) 0)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 res.1 ∧
        t.getReg .x11 = nodeLo1 res.1 ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ 0 →
          NodeArrayAt t ADDR_SG_AUTH 0 res.2.1 ∧
          ∃ chs, res.2.2 = some chs ∧ chs.length = htL layer ∧ SgChainsInMem t chs) ∧
        (¬ (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ 0) →
          res.2.1 = [] ∧ res.2.2 = none) ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside (htsRange sp 0 (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ 0))) s t ∧
        c.steps ≤ htsStepBound (htW layer - 1) 0 ∧
        c.cycles ≤ htsCycBound (htW layer - 1) 0) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set pcBase := SG_PC_ht_subtree
  have hN_le : htN layer ≤ 992 := by
    unfold htN; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 by omega) with rfl | rfl | rfl <;> decide
  have hW_ge : 41 ≤ htW layer - 1 := by
    unfold htW; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 by omega) with rfl | rfl | rfl <;> decide
  have hL_le : htL layer ≤ 22 := by
    unfold htL; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 by omega) with rfl | rfl | rfl <;> decide

  rw [htsStepBound_zero, htsCycBound_zero]
  -- 0. `bnez a0, hts_rec` (not taken since h = 0)
  have hsubE : CodeAt image pcBase htsEntry := by simpa [htsEntry] using CodeAt.sub hc.hts 0 1 (by decide)
  have hstE := symRun_reloc htsEntrySym htsIndepEntry hsubE s hpc (by trivial)
  set s1 := htsEntrySym.res.st.toState s (htsEntrySym.res.pc.eval s + (pcBase - 0x1000#64))
  have hs1pc : s1.pc = pcBase + 4#64 := by
    rw [SymState.toState_pc]; dsimp only [htsEntrySym.res]
    rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [ha0]; decide)]
    dsimp only [E.eval]; exact bv_reloc_eq pcBase 0x1004#64 4#64 (by decide)
  have hs1r : ∀ r, s1.getReg r = s.getReg r := fun r => regsPreserved_of_sym htsPresEntry s _ r (by simp)
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil htsMemEntry s _
  -- 1. `bne a1, s7, hts_not_pre`
  have hstP := symRun_reloc htsPreChkSym htsIndepPreChk (CodeAt.sub hc.hts 1 1 (by decide)) s1 hs1pc (by trivial)
  set s2 := htsPreChkSym.res.st.toState s1 (htsPreChkSym.res.pc.eval s1 + ((pcBase + 4#64) - 0x1000#64))
  have hs2r : ∀ r, s2.getReg r = s.getReg r := fun r =>
    (regsPreserved_of_sym htsPresPreChk s1 _ r (by simp)).trans (hs1r r)
  have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil htsMemPreChk s1 _ a).trans (hs1m a)
  simp only [htSubtreeM]
  by_cases hpreEq : baseIdx = precompSib
  · -- Precomputed sibling hit (`2..7`)
    rw [if_pos hpreEq]
    have hnotTgt : ¬ (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ 0) := by omega
    have hs2pc : s2.pc = pcBase + 8#64 := by
      rw [SymState.toState_pc]; dsimp only [htsPreChkSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1r, hs1r, ha1, h23, hpreEq]; simp)]
      dsimp only [E.eval]; exact bv_reloc_off pcBase 4#64 0x1004#64 8#64 (by decide)
    have hstLd := symRun_reloc htsPreLdSym htsIndepPreLd (CodeAt.sub hc.hts 2 5 (by decide)) s2 hs2pc
      (by dsimp only [Result.obligs, Oblig.all, htsPreLdSym.res, Oblig.holds, Addr.eval, E.eval])
    set s3 := htsPreLdSym.res.st.toState s2 (htsPreLdSym.res.pc.eval s2 + ((pcBase + 8#64) - 0x1000#64))
    have hs3pc : s3.pc = pcBase + 0x1c#64 := by
      rw [SymState.toState_pc]; dsimp only [htsPreLdSym.res, E.eval]
      exact bv_reloc_off pcBase 8#64 0x1014#64 0x1c#64 (by decide)
    have hret := Steps.of_ret hc.hts 7 rfl s3 (by rw [hs3pc])
    have hs3pr : RegsPreserved [.x5, .x10, .x11, .x12] s2 s3 := regsPreserved_of_sym htsPresPreLd s2 _
    have hs3m : ∀ a, s3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil htsMemPreLd s2 _ a).trans (hs2m a)
    refine (SimRun.of_steps_val (precompNode, [], none) (((hstE.trans hstP).trans hstLd).trans hret)).conseq
      (by dsimp only [htsEntrySym.res, htsPreChkSym.res, htsPreLdSym.res, htsLeafSteps]; omega) ?_
    rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
    refine ⟨?_, ?_, ?_, ?_, fun h => absurd h hnotTgt, fun _ => ⟨rfl, rfl⟩, ?_, ?_,
      by dsimp only [htsEntrySym.res, htsPreChkSym.res, htsPreLdSym.res, htsLeafSteps]; omega,
      by dsimp only [htsEntrySym.res, htsPreChkSym.res, htsPreLdSym.res, htsLeafCycles]; omega⟩
    · dsimp only [MachineState.setPC]; rw [hs3pr .x1 (by simp), hs2r]
    · rw [MachineState.getReg_setPC, SymState.toState_getReg]
      dsimp only [htsPreLdSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs2m]; exact hpre.1
    · rw [MachineState.getReg_setPC, SymState.toState_getReg]
      dsimp only [htsPreLdSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs2m]; exact hpre.2.1
    · rw [MachineState.getReg_setPC, SymState.toState_getReg]
      dsimp only [htsPreLdSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs2m]; exact hpre.2.2
    · intro r hr; rw [MachineState.getReg_setPC, hs3pr r (by revert hr; cases r <;> decide), hs2r]
    · intro a _; rw [MachineState.getMem_setPC, hs3m]
  · -- Not precomputed sibling (`8..27`)
    rw [if_neg hpreEq]
    have hne_bv : BitVec.ofNat 64 baseIdx ≠ BitVec.ofNat 64 precompSib := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hpreEq this
    have hs2pc : s2.pc = pcBase + 0x20#64 := by
      rw [SymState.toState_pc]; dsimp only [htsPreChkSym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1r, hs1r, ha1, h23]; simp [hne_bv])]
      dsimp only [E.eval]; exact bv_reloc_off pcBase 4#64 0x101c#64 0x20#64 (by decide)
    set sp16 := sp + 0xfffffffffffffff0#64
    have hsp16_n : sp16.toNat = sp.toNat - 16 := by
      have h := hts_sp_off sp 16 0xfffffffffffffff0#64 (by omega) hspHi (by decide) 0 (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
    have hsp16_back : sp16 + 16#64 = sp := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hsp16_n, show (16#64 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    have hstBP := symRun_reloc htsBProSym htsIndepBPro (CodeAt.sub hc.hts 8 3 (by decide)) s2 hs2pc
      (by dsimp only [Result.obligs, Oblig.all, htsBProSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [hs2r, hsp]
          have hraw : (sp + 0xfffffffffffffff0#64).toNat = sp.toNat - 16 := hsp16_n
          exact bgsAccessValid8 (by rw [hraw]; omega) (by rw [hraw]; omega))
    set s3 := htsBProSym.res.st.toState s2 (htsBProSym.res.pc.eval s2 + ((pcBase + 0x20#64) - 0x1000#64))
    have hs3pr2 : RegsPreserved [.x2] s2 s3 := regsPreserved_of_sym htsPresBPro s2 _
    have hs3_2 : s3.getReg .x2 = sp16 := by
      rw [SymState.toState_getReg]; dsimp only [htsBProSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2r, hsp]
    have hs3m2 : MemEqOutside [(sp.toNat - 16, sp.toNat)] s2 s3 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [htsBProSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs2r, hsp]; intro heq; subst heq
      have hraw : (sp + 0xfffffffffffffff0#64).toNat = sp.toNat - 16 := hsp16_n
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hraw] at h; omega)
    have hs3m : MemEqOutside [(sp.toNat - 16, sp.toNat)] s s3 := fun a ha => (hs3m2 a ha).trans (hs2m a)
    have hs3_ra : s3.getMem sp16 = s.getReg .x1 := by
      rw [SymState.toState_getMem]; dsimp only [htsBProSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs2r, hsp])]
      exact hs2r .x1
    have hsk3 : SkSeedInMem s3 skSeed := hsk.of_memEqOutside hs3m
      (fun r hr => by simp at hr; subst hr; omega) (fun r hr => by simp at hr; subst hr; omega)
    have hdigs3 : WotsDigsInMem s3 digs (htL layer) := hdigs.of_memEqOutside hs3m
      (fun c hc' r hr => by simp at hr; subst hr; left; rw [hts_wotsDigs_toNat c (by omega)]; omega)
    by_cases hltN : baseIdx < htN layer
    · -- Real WOTS+C leaf (`11..20, 25..27`)
      rw [if_pos hltN]
      have hs3pc : s3.pc = pcBase + 0x2c#64 := by
        rw [SymState.toState_pc]; dsimp only [htsBProSym.res]
        rw [sgEval_ite_false (by
          dsimp only [CmpOp.eval, E.eval]; rw [hs2r, hs2r, ha1, h24]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : baseIdx < 2 ^ 64),
            bv_ofNat_toNat_of_lt (by omega : htN layer < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off pcBase 0x20#64 0x100c#64 0x2c#64 (by decide)
      have hstSel := symRun_reloc htsBSelSym htsIndepBSel (CodeAt.sub hc.hts 11 2 (by decide)) s3 hs3pc (by trivial)
      set s4 := htsBSelSym.res.st.toState s3 (htsBSelSym.res.pc.eval s3 + ((pcBase + 0x2c#64) - 0x1000#64))
      have hs4pr3 : RegsPreserved [.x13] s3 s4 := regsPreserved_of_sym htsPresBSel s3 _
      have hs4m3 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil htsMemBSel s3 _
      -- Merge `baseIdx = targetLf` (a3=1) and `baseIdx ≠ targetLf` (a3=0) at `pc = pcBase + 0x38`
      set digsOpt : Option WotsDigits := if baseIdx = targetLf then some digs else none
      have hreach14 : ∃ s5 : MachineState, ∃ k5 : Nat, k5 ≤ 1 ∧
          Steps image s4 k5 k5 s5 ∧
          s5.pc = pcBase + 0x38#64 ∧
          s5.getReg .x13 = (if digsOpt.isSome then 1#64 else 0#64) ∧
          RegsPreserved [.x13] s3 s5 ∧
          (∀ a, s5.getMem a = s3.getMem a) := by
        by_cases htEq : baseIdx = targetLf
        · have hs4pc : s4.pc = pcBase + 0x34#64 := by
            rw [SymState.toState_pc]; dsimp only [htsBSelSym.res]
            rw [sgEval_ite_false (by
              dsimp only [CmpOp.eval, E.eval]
              rw [hs3pr2 .x11 (by simp), hs2r, ha1, hs3pr2 .x22 (by simp), hs2r, h22, htEq]; simp)]
            dsimp only [E.eval]; exact bv_reloc_off pcBase 0x2c#64 0x1008#64 0x34#64 (by decide)
          have hst1 := symRun_reloc htsBSet1Sym htsIndepBSet1 (CodeAt.sub hc.hts 13 1 (by decide)) s4 hs4pc (by trivial)
          set s5 := htsBSet1Sym.res.st.toState s4 (htsBSet1Sym.res.pc.eval s4 + ((pcBase + 0x34#64) - 0x1000#64))
          refine ⟨s5, 1, le_rfl, Steps.of_eq hst1 rfl rfl, ?_, ?_, ?_, ?_⟩
          · rw [SymState.toState_pc]; dsimp only [htsBSet1Sym.res, E.eval]
            exact bv_reloc_off pcBase 0x34#64 0x1004#64 0x38#64 (by decide)
          · simp only [digsOpt, if_pos htEq, Option.isSome_some, ↓reduceIte]
            rw [SymState.toState_getReg]; rfl
          · exact hs4pr3.sgComp (regsPreserved_of_sym htsPresBSet1 s4 _)
          · intro a; rw [SymState.memEq_of_nil htsMemBSet1 s4 _ a, hs4m3 a]
        · have hneT : BitVec.ofNat 64 baseIdx ≠ BitVec.ofNat 64 targetLf :=
            bv_ofNat_ne_of_lt (by omega) (by omega) htEq
          have hs4pc : s4.pc = pcBase + 0x38#64 := by
            rw [SymState.toState_pc]; dsimp only [htsBSelSym.res]
            rw [sgEval_ite_true (by
              dsimp only [CmpOp.eval, E.eval]
              rw [hs3pr2 .x11 (by simp), hs2r, ha1, hs3pr2 .x22 (by simp), hs2r, h22]; simp [hneT])]
            dsimp only [E.eval]; exact bv_reloc_off pcBase 0x2c#64 0x100c#64 0x38#64 (by decide)
          refine ⟨s4, 0, by omega, Steps.refl s4, hs4pc, ?_, hs4pr3, hs4m3⟩
          simp only [digsOpt, if_neg htEq, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          rw [SymState.toState_getReg]; rfl
      obtain ⟨s5, k5, hk5, hst5, hs5pc, hs5_13, hs5pr3, hs5m3⟩ := hreach14
      have hstArg := symRun_reloc htsBLfArgSym htsIndepBLfArg (CodeAt.sub hc.hts 14 5 (by decide)) s5 hs5pc (by trivial)
      set s6 := htsBLfArgSym.res.st.toState s5 (htsBLfArgSym.res.pc.eval s5 + ((pcBase + 0x38#64) - 0x1000#64))
      have hs6pc : s6.pc = pcBase + 0x4c#64 := by
        rw [SymState.toState_pc]; dsimp only [htsBLfArgSym.res, E.eval]
        exact bv_reloc_off pcBase 0x38#64 0x1014#64 0x4c#64 (by decide)
      have hs6pr5 : RegsPreserved [.x10, .x11, .x12, .x14, .x15] s5 s6 := regsPreserved_of_sym htsPresBLfArg s5 _
      have hs6m5 : ∀ a, s6.getMem a = s3.getMem a := fun a =>
        (SymState.memEq_of_nil htsMemBLfArg s5 _ a).trans (hs5m3 a)
      have hjal := sg_jal hc.hts 19 0x9e5fe0ef#32 0x1fe9e4#21 rfl rfl s6 hs6pc
      set s7 := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 0x1fe9e4#21)
      have hs7pc : s7.pc = SG_PC_hout_nodem + 0x138#64 := by dsimp only [s7, MachineState.setPC]; rw [hs6pc]; decide
      have hs7_ra : s7.getReg .x1 = pcBase + 0x50#64 := by
        dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs6pc]; decide
      have hs7m3 : ∀ a, s7.getMem a = s3.getMem a := fun a => by
        dsimp only [s7]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs6m5 a]
      have hhl := htLeaf_spec hc.htl skSeed layer tree baseIdx digsOpt (by omega) (by omega)
        sp16 (by omega) (by omega) (by omega) s7 hs7pc
        (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hs6pr5 .x2 (by simp), hs5pr3 .x2 (by simp), hs3_2])
        (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              SymState.toState_getReg]; dsimp only [htsBLfArgSym.res, RegFile.get, E.eval]
            rw [hs5pr3 .x20 (by simp), hs3pr2 .x20 (by simp), hs2r, h20])
        (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              SymState.toState_getReg]; dsimp only [htsBLfArgSym.res, RegFile.get, E.eval]
            rw [hs5pr3 .x21 (by simp), hs3pr2 .x21 (by simp), hs2r, h21])
        (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              SymState.toState_getReg]; dsimp only [htsBLfArgSym.res, RegFile.get, E.eval]
            rw [hs5pr3 .x11 (by simp), hs3pr2 .x11 (by simp), hs2r, ha1])
        (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hs6pr5 .x13 (by simp), hs5_13])
        (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              SymState.toState_getReg]; dsimp only [htsBLfArgSym.res, RegFile.get, E.eval]
            rw [hs5pr3 .x25 (by simp), hs3pr2 .x25 (by simp), hs2r, h25])
        (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              SymState.toState_getReg]; dsimp only [htsBLfArgSym.res, RegFile.get, E.eval]
            rw [hs5pr3 .x26 (by simp), hs3pr2 .x26 (by simp), hs2r, h26])
        ⟨by rw [hs7m3]; exact hsk3.1, by rw [hs7m3]; exact hsk3.2⟩
        (fun v hv => by
          have hvEq : v = digs := by
            by_cases htEq : baseIdx = targetLf
            · simp [digsOpt, htEq] at hv; exact hv.symm
            · simp [digsOpt, htEq] at hv
          subst hvEq; exact ⟨fun c hc' => by rw [hs7m3]; exact hdigs3 c hc', hdigB⟩)
      have hpreSteps := (((((hstE.trans hstP).trans hstBP).trans hstSel).trans hst5).trans hstArg).trans hjal
      have hrun1 := SimRun.steps_then hpreSteps hhl
      -- Map `(raw, chs)` to `(merkleNodeOf raw, [], if baseIdx = targetLf then some chs else none)`
      have hmap_eq : (if baseIdx = targetLf then do
            let (raw, chs) ← htLeafM skSeed layer tree baseIdx (some digs)
            pure (merkleNodeOf raw, ([] : List Node), some chs)
          else do
            let (raw, _) ← htLeafM skSeed layer tree baseIdx none
            pure (merkleNodeOf raw, ([] : List Node), (none : Option (List Node)))) =
          (do let p ← htLeafM skSeed layer tree baseIdx digsOpt
              pure (merkleNodeOf p.1, ([] : List Node), if baseIdx = targetLf then some p.2 else none)) := by
        by_cases htEq : baseIdx = targetLf <;> simp [digsOpt, htEq]
      rw [hmap_eq]
      have hbind := hrun1.bind
        (ideal₂ := fun p => pure (merkleNodeOf p.1, ([] : List Node), if baseIdx = targetLf then some p.2 else none))
        (m₂ := 4)
        (P₂ := fun _ p c1 t res c2 =>
          res = (merkleNodeOf p.1, [], if baseIdx = targetLf then some p.2 else none) ∧
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          t.getReg .x10 = nodeLo0 (merkleNodeOf p.1) ∧
          t.getReg .x11 = nodeLo1 (merkleNodeOf p.1) ∧
          t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf p.1)) ∧
          (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ 0 →
            NodeArrayAt t ADDR_SG_AUTH 0 [] ∧
            ∃ chs, (if baseIdx = targetLf then some p.2 else none) = some chs ∧
              chs.length = htL layer ∧ SgChainsInMem t chs) ∧
          (¬ (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ 0) →
            ([] : List Node) = [] ∧ (if baseIdx = targetLf then some p.2 else none) = none) ∧
          RegsPreserved callerClob s t ∧
          MemEqOutside (htsRange sp 0 (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ 0))) s t ∧
          c2.steps = 4 ∧ c2.cycles = 4)
        (fun s8 p _ hP8 _ => by
          obtain ⟨c8', ⟨hs8pc, h10, h11, h12, _, _, _, _, hs8ch, _, hs8pr7, hs8m7, _, _, _, _⟩, _, rfl⟩ := hP8
          have hs8pc' : s8.pc = pcBase + 0x50#64 := by rw [hs8pc, hs7_ra]; decide
          have hj := hts_j hc.hts 20 0x0140006f#32 0x14#21 rfl rfl s8 hs8pc'
          set s9 := s8.setPC (s8.pc + signExtend21 0x14#21)
          have hs9pc : s9.pc = pcBase + 0x64#64 := by dsimp only [s9, MachineState.setPC]; rw [hs8pc']; decide
          have hs9_2 : s9.getReg .x2 = sp16 := by
            dsimp only [s9]; rw [MachineState.getReg_setPC, hs8pr7 .x2 (by decide)]
            dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hs6pr5 .x2 (by simp), hs5pr3 .x2 (by simp), hs3_2]
          have hstRet := symRun_reloc htsBRetSym htsIndepBRet (CodeAt.sub hc.hts 25 2 (by decide)) s9 hs9pc
            (by dsimp only [Result.obligs, Oblig.all, htsBRetSym.res, Oblig.holds, Addr.eval, E.eval]
                rw [hs9_2, BitVec.add_zero]
                have hraw : (sp + 0xfffffffffffffff0#64).toNat = sp.toNat - 16 := hsp16_n
                exact bgsAccessValid8 (by rw [hraw]; omega) (by rw [hraw]; omega))
          set s10 := htsBRetSym.res.st.toState s9 (htsBRetSym.res.pc.eval s9 + ((pcBase + 0x64#64) - 0x1000#64))
          have hs10pc : s10.pc = pcBase + 0x6c#64 := by
            rw [SymState.toState_pc]; dsimp only [htsBRetSym.res, E.eval]
            exact bv_reloc_off pcBase 0x64#64 0x1008#64 0x6c#64 (by decide)
          have hret := Steps.of_ret hc.hts 27 rfl s10 (by rw [hs10pc])
          have hs10pr9 : RegsPreserved [.x1, .x2] s9 s10 := regsPreserved_of_sym htsPresBRet s9 _
          have hs10m9 : ∀ a, s10.getMem a = s8.getMem a := fun a => by
            rw [SymState.memEq_of_nil htsMemBRet s9 _ a]; dsimp only [s9]; rw [MachineState.getMem_setPC]
          have hds_eq : digsOpt.isSome = decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ 0) := by
            by_cases htEq : baseIdx = targetLf <;> simp [digsOpt, htEq] <;> omega
          have hsp16_out : ∀ r ∈ htlRange sp16 digsOpt.isSome, sp16.toNat < r.1 ∨ r.2 ≤ sp16.toNat := fun r hr => by
            cases hds : digsOpt.isSome <;>
              simp only [hds, Bool.false_eq_true, ↓reduceIte, htlRange, List.mem_cons, List.not_mem_nil, or_false] at hr
            · rcases hr with rfl | rfl | rfl <;> omega
            · rcases hr with rfl | rfl | rfl | rfl <;> omega
          have hs8_ra : s8.getMem sp16 = s.getReg .x1 := (hs8m7 sp16 hsp16_out).trans ((hs7m3 sp16).trans hs3_ra)
          have hs8m_s : MemEqOutside (htsRange sp 0 (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ 0))) s s8 := by
            rw [← hds_eq]
            intro a ha
            have ha_hl : ∀ r ∈ htlRange sp16 digsOpt.isSome, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
              intro r hr
              cases hds : digsOpt.isSome <;>
                simp only [hds, Bool.false_eq_true, ↓reduceIte, htlRange, htsRange, List.mem_cons, List.not_mem_nil, or_false] at hr ha
              · rcases hr with rfl | rfl | rfl
                · exact ha _ (Or.inl rfl)
                · exact ha _ (Or.inr (Or.inl rfl))
                · have hst := ha _ (Or.inr (Or.inr rfl)); rw [hsp16_n]; omega
              · rcases hr with rfl | rfl | rfl | rfl
                · exact ha _ (Or.inl rfl)
                · exact ha _ (Or.inr (Or.inl rfl))
                · exact ha _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                · have hst := ha _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))); rw [hsp16_n]; omega
            rw [hs8m7 a ha_hl, hs7m3 a]
            exact hs3m a (fun r hr => by
              simp at hr; subst hr
              cases hds : digsOpt.isSome <;> simp only [hds, Bool.false_eq_true, ↓reduceIte, htsRange] at ha
              · have hst := ha (sp.toNat - 144, sp.toNat) (by simp); omega
              · have hst := ha (sp.toNat - 144, sp.toNat) (by simp); omega)
          refine (SimRun.of_steps_val (merkleNodeOf p.1, [], if baseIdx = targetLf then some p.2 else none)
            ((hj.trans hstRet).trans hret)).conseq (by dsimp only [htsBRetSym.res]; omega) ?_
          rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
          refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
          · change s10.getReg .x1 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64
            exact congrArg (· &&& ~~~1#64) (by
              rw [SymState.toState_getReg]; dsimp only [htsBRetSym.res, RegFile.get, E.eval, Addr.eval]
              rw [hs9_2]; dsimp only [s9]; rw [MachineState.getMem_setPC, hs8_ra])
          · rw [MachineState.getReg_setPC, hs10pr9 .x10 (by simp)]; dsimp only [s9]; rw [MachineState.getReg_setPC, h10]
          · rw [MachineState.getReg_setPC, hs10pr9 .x11 (by simp)]; dsimp only [s9]; rw [MachineState.getReg_setPC, h11]
          · rw [MachineState.getReg_setPC, hs10pr9 .x12 (by simp)]; dsimp only [s9]; rw [MachineState.getReg_setPC, h12]
          · intro hIn
            have htEq : baseIdx = targetLf := by omega
            obtain ⟨hlen2, hch2⟩ := hs8ch digs (by simp [digsOpt, htEq])
            refine ⟨nodeArrayAt_nil _ _, p.2, by simp [htEq], hlen2, fun j hj => ?_⟩
            have hnd := hch2 j hj
            exact ⟨by rw [MachineState.getMem_setPC, hs10m9]; exact hnd.1,
                   by rw [MachineState.getMem_setPC, hs10m9]; exact hnd.2.1,
                   by rw [MachineState.getMem_setPC, hs10m9]; exact hnd.2.2⟩
          · intro hNot; have htNe : baseIdx ≠ targetLf := by omega
            exact ⟨rfl, by simp [htNe]⟩
          · intro r hr; rw [MachineState.getReg_setPC]
            by_cases hr2 : r = .x2
            · subst hr2; rw [SymState.toState_getReg]; dsimp only [htsBRetSym.res, RegFile.get, E.eval, BinOp.eval]
              rw [hs9_2, hsp16_back, hsp]
            · have hne1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
              rw [hs10pr9 r (by simp [hne1, hr2])]; dsimp only [s9]; rw [MachineState.getReg_setPC, hs8pr7 r hr]
              dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm]
              have h6 : r ∉ [.x10, .x11, .x12, .x14, .x15] := fun h => hr (by revert h; cases r <;> decide)
              have h5 : r ≠ .x13 := fun h => hr (h ▸ by decide)
              rw [hs6pr5 r h6, hs5pr3 r (by simp [h5]), hs3pr2 r (by simp [hr2]), hs2r]
          · intro a ha; rw [MachineState.getMem_setPC, hs10m9, hs8m_s a ha])
      refine hbind.conseq (m₂ := htsLeafSteps (htW layer - 1))
        (by dsimp only [htsEntrySym.res, htsPreChkSym.res, htsBProSym.res, htsBSelSym.res,
              htsBLfArgSym.res, htsLeafSteps]; omega) ?_
      rintro t res c ⟨_, p, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, _, _, _, _, hst1, hcyc1, _, _⟩, _, rfl⟩, _,
        ⟨rfl, htpc, h10, h11, h12, hin, hout, htpr, htm, hst2, hcyc2⟩, _, rfl⟩ _
      exact ⟨htpc, h10, h11, h12, hin, hout, htpr, htm,
        by dsimp only [ExecCost.add, htsEntrySym.res, htsPreChkSym.res, htsBProSym.res, htsBSelSym.res,
             htsBLfArgSym.res, htsLeafSteps] at *; omega,
        by dsimp only [ExecCost.add, htsEntrySym.res, htsPreChkSym.res, htsBProSym.res, htsBSelSym.res,
             htsBLfArgSym.res, htsLeafCycles] at *; omega⟩
    · -- Secret-pad leaf (`21..27`)
      rw [if_neg hltN]
      have hnotTgt : ¬ (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ 0) := by omega
      have hs3pc : s3.pc = pcBase + 0x54#64 := by
        rw [SymState.toState_pc]; dsimp only [htsBProSym.res]
        rw [sgEval_ite_true (by
          dsimp only [CmpOp.eval, E.eval]; rw [hs2r, hs2r, ha1, h24]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : baseIdx < 2 ^ 64),
            bv_ofNat_toNat_of_lt (by omega : htN layer < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off pcBase 0x20#64 0x1034#64 0x54#64 (by decide)
      have hstPad := symRun_reloc htsBPadArgSym htsIndepBPadArg (CodeAt.sub hc.hts 21 3 (by decide)) s3 hs3pc (by trivial)
      set s4 := htsBPadArgSym.res.st.toState s3 (htsBPadArgSym.res.pc.eval s3 + ((pcBase + 0x54#64) - 0x1000#64))
      have hs4pc : s4.pc = pcBase + 0x60#64 := by
        rw [SymState.toState_pc]; dsimp only [htsBPadArgSym.res, E.eval]
        exact bv_reloc_off pcBase 0x54#64 0x100c#64 0x60#64 (by decide)
      have hs4pr3 : RegsPreserved [.x10, .x11, .x12] s3 s4 := regsPreserved_of_sym htsPresBPadArg s3 _
      have hs4m3 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil htsMemBPadArg s3 _
      have hjal := sg_jal hc.hts 24 0xcd1fe0ef#32 0x1fecd0#21 rfl rfl s4 hs4pc
      set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 0x1fecd0#21)
      have hs5pc : s5.pc = SG_PC_hout_nodem + 0x438#64 := by dsimp only [s5, MachineState.setPC]; rw [hs4pc]; decide
      have hs5_ra : s5.getReg .x1 = pcBase + 0x64#64 := by
        dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs4pc]; decide
      have hs5m3 : ∀ a, s5.getMem a = s3.getMem a := fun a => by
        dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs4m3 a]
      have hhpl := htPadLeaf_spec hc.htl skSeed layer tree baseIdx (by omega) (by omega) s5 sp16
        (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hs4pr3 .x2 (by simp), hs3_2])
        (by omega) (by omega) (by omega) hs5pc
        (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              SymState.toState_getReg]; dsimp only [htsBPadArgSym.res, RegFile.get, E.eval]
            rw [hs3pr2 .x20 (by simp), hs2r, h20])
        (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              SymState.toState_getReg]; dsimp only [htsBPadArgSym.res, RegFile.get, E.eval]
            rw [hs3pr2 .x21 (by simp), hs2r, h21])
        (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              SymState.toState_getReg]; dsimp only [htsBPadArgSym.res, RegFile.get, E.eval]
            rw [hs3pr2 .x11 (by simp), hs2r, ha1])
        ⟨by rw [hs5m3]; exact hsk3.1, by rw [hs5m3]; exact hsk3.2⟩
      have hrun1 := SimRun.steps_then ((((hstE.trans hstP).trans hstBP).trans hstPad).trans hjal) hhpl
      have hbind := hrun1.bind
        (ideal₂ := fun raw => pure (merkleNodeOf raw, ([] : List Node), (none : Option (List Node))))
        (m₂ := 3)
        (P₂ := fun _ raw _ t res c2 =>
          res = (merkleNodeOf raw, [], none) ∧
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          t.getReg .x10 = nodeLo0 (merkleNodeOf raw) ∧
          t.getReg .x11 = nodeLo1 (merkleNodeOf raw) ∧
          t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf raw)) ∧
          RegsPreserved callerClob s t ∧
          MemEqOutside (htsRange sp 0 false) s t ∧
          c2.steps = 3 ∧ c2.cycles = 3)
        (fun s6 raw _ hP6 _ => by
          obtain ⟨c6', ⟨hs6pc, h10, h11, h12, _, _, _, _, hs6pr5, hs6m5, _⟩, _, rfl⟩ := hP6
          have hs6pc' : s6.pc = pcBase + 0x64#64 := by rw [hs6pc, hs5_ra]; decide
          have hs6_2 : s6.getReg .x2 = sp16 := by
            rw [hs6pr5 .x2 (by decide)]; dsimp only [s5]
            rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hs4pr3 .x2 (by simp), hs3_2]
          have hstRet := symRun_reloc htsBRetSym htsIndepBRet (CodeAt.sub hc.hts 25 2 (by decide)) s6 hs6pc'
            (by dsimp only [Result.obligs, Oblig.all, htsBRetSym.res, Oblig.holds, Addr.eval, E.eval]
                rw [hs6_2, BitVec.add_zero]
                have hraw : (sp + 0xfffffffffffffff0#64).toNat = sp.toNat - 16 := hsp16_n
                exact bgsAccessValid8 (by rw [hraw]; omega) (by rw [hraw]; omega))
          set s7 := htsBRetSym.res.st.toState s6 (htsBRetSym.res.pc.eval s6 + ((pcBase + 0x64#64) - 0x1000#64))
          have hs7pc : s7.pc = pcBase + 0x6c#64 := by
            rw [SymState.toState_pc]; dsimp only [htsBRetSym.res, E.eval]
            exact bv_reloc_off pcBase 0x64#64 0x1008#64 0x6c#64 (by decide)
          have hret := Steps.of_ret hc.hts 27 rfl s7 (by rw [hs7pc])
          have hs7pr6 : RegsPreserved [.x1, .x2] s6 s7 := regsPreserved_of_sym htsPresBRet s6 _
          have hs7m6 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil htsMemBRet s6 _
          have hs6_ra : s6.getMem sp16 = s.getReg .x1 :=
            (hs6m5 sp16 (fun r hr => by
              simp only [hplRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl <;> omega)).trans ((hs5m3 sp16).trans hs3_ra)
          have hs6m_s : MemEqOutside (htsRange sp 0 false) s s6 := fun a ha => by
            have ha_hpl : ∀ r ∈ hplRange sp16, a.toNat < r.1 ∨ r.2 ≤ a.toNat := fun r hr => by
              simp only [hplRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              simp only [htsRange, Bool.false_eq_true, ↓reduceIte] at ha
              rcases hr with rfl | rfl | rfl
              · exact ha _ (by simp)
              · exact ha _ (by simp)
              · have hst := ha (sp.toNat - 144, sp.toNat) (by simp); rw [hsp16_n]; omega
            rw [hs6m5 a ha_hpl, hs5m3 a]
            exact hs3m a (fun r hr => by
              simp at hr; subst hr
              have hst := ha (sp.toNat - 144, sp.toNat) (by simp [htsRange]); omega)
          refine (SimRun.of_steps_val (merkleNodeOf raw, [], none) (hstRet.trans hret)).conseq
            (by dsimp only [htsBRetSym.res]; omega) ?_
          rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
          refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
          · change s7.getReg .x1 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64
            exact congrArg (· &&& ~~~1#64) (by
              rw [SymState.toState_getReg]; dsimp only [htsBRetSym.res, RegFile.get, E.eval, Addr.eval]
              rw [hs6_2, hs6_ra])
          · rw [MachineState.getReg_setPC, hs7pr6 .x10 (by simp), h10]
          · rw [MachineState.getReg_setPC, hs7pr6 .x11 (by simp), h11]
          · rw [MachineState.getReg_setPC, hs7pr6 .x12 (by simp), h12]
          · intro r hr; rw [MachineState.getReg_setPC]
            by_cases hr2 : r = .x2
            · subst hr2; rw [SymState.toState_getReg]; dsimp only [htsBRetSym.res, RegFile.get, E.eval, BinOp.eval]
              rw [hs6_2, hsp16_back, hsp]
            · have hne1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
              rw [hs7pr6 r (by simp [hne1, hr2]), hs6pr5 r hr]; dsimp only [s5]
              rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm]
              have h4 : r ∉ [.x10, .x11, .x12] := fun h => hr (by revert h; cases r <;> decide)
              rw [hs4pr3 r h4, hs3pr2 r (by simp [hr2]), hs2r]
          · intro a ha; rw [MachineState.getMem_setPC, hs7m6, hs6m_s a ha])
      refine hbind.conseq (m₂ := htsLeafSteps (htW layer - 1))
        (by dsimp only [htsEntrySym.res, htsPreChkSym.res, htsBProSym.res, htsBPadArgSym.res, htsLeafSteps]; omega) ?_
      rintro t res c ⟨_, raw, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, _, _, hc1eq⟩, _, rfl⟩, _,
        ⟨rfl, htpc, h10, h11, h12, htpr, htm, hst2, hcyc2⟩, _, rfl⟩ _
      subst hc1eq
      have hdecF : decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ 0) = false := decide_eq_false hnotTgt
      rw [hdecF]
      exact ⟨htpc, h10, h11, h12, fun h => absurd h hnotTgt, fun _ => ⟨rfl, rfl⟩, htpr, htm,
        by dsimp only [ExecCost.add, htsEntrySym.res, htsPreChkSym.res, htsBProSym.res, htsBPadArgSym.res, htsLeafSteps] at *; omega,
        by dsimp only [ExecCost.add, htsEntrySym.res, htsPreChkSym.res, htsBProSym.res, htsBPadArgSym.res, htsLeafCycles] at *; omega⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
