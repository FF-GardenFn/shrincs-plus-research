import ShrincsGolfCandidate.M167_2832.Machine.SgHtSignLayer

/-!
# `M167_2832` Full 4-Layer HT Signing Proof (`HtSignProof.lean`)

Proves `htSign_spec` (`CODE_ht_sign`, 256 insns at `SG_PC_ht_sign = 0x2d04`),
matching `signHtAllM` (the 4-layer `Scheme.signHtLayerM` sequence inside `Scheme.signAttemptM`),
with `steps ≤ 421_000_000` and `cycles ≤ 1_620_000_000`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.HtSignProof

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
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignGrind
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignBody
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignLayer

open ShrincsGolfCandidate.M167_2832.Machine.SVLowerSearch

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Ideal 4-Layer HT Program (`signHtAllM`) -/

abbrev HtAllOut := List Nat × List Nat × List Node × List Node × List Node

inductive HtSignResult where
  | ok (value : HtAllOut)
  | retry (layer : Nat)
  | abort

/-- The 4-layer HT signing sequence extracted verbatim from `Scheme.signAttemptM`. -/
def signHtAllM (skSeed : BitVec 128) (l3Heap : L3Heap) (gd : GoodDigest) (bgsL bgsR : Node) :
    OracleComp HashSpec HtSignResult := do
  match ← signHtLayerM skSeed l3Heap gd 0 bgsL bgsR with
  | .exhausted => pure HtSignResult.abort
  | .found none => pure (HtSignResult.retry 0)
  | .found (some (r0, a0, s0, c0, m0, l0, r0n)) =>
    match ← signHtLayerM skSeed l3Heap gd 1 l0 r0n with
    | .exhausted => pure HtSignResult.abort
    | .found none => pure (HtSignResult.retry 1)
    | .found (some (r1, a1, s1, c1, m1, l1, r1n)) =>
      match ← signHtLayerM skSeed l3Heap gd 2 l1 r1n with
      | .exhausted => pure HtSignResult.abort
      | .found none => pure (HtSignResult.retry 2)
      | .found (some (r2, a2, s2, c2, m2, l2, r2n)) =>
        match ← signHtLayerM skSeed l3Heap gd 3 l2 r2n with
        | .exhausted => pure HtSignResult.abort
        | .found none => pure (HtSignResult.retry 3)
        | .found (some (r3, a3, s3, c3, m3, _, _)) =>
          pure (HtSignResult.ok ([r0, r1, r2, r3], [a0, a1, a2, a3], [s0, s1, s2, s3],
            c0 ++ c1 ++ c2 ++ c3, m0 ++ m1 ++ m2 ++ m3))

attribute [local irreducible] bgsSignFtsM signHtLayerM encodeCompactSig

theorem signAttemptM_eq_bind_signHtAllM (skSeed : BitVec 128) (l3Heap : L3Heap)
    (r : RVal) (gd : GoodDigest) :
    signAttemptM skSeed l3Heap r gd = (do
      let topSib := l3Heap.topSib gd.lf3.val
      let authTopRem := (authTopStrip topSib).1
      let ((bgsL, bgsR), step1Guard, bgsEdges, bgsMerkle) ← bgsSignFtsM skSeed gd
      match ← signHtAllM skSeed l3Heap gd bgsL bgsR with
      | .abort => pure PadResult.exhausted
      | .retry fl => pure (PadResult.found (Sum.inl fl))
      | .ok (rHts, a0Rems, s1s, htChs, htMks) =>
        pure (PadResult.found (Sum.inr (encodeCompactSig (mkParsedSig r rHts authTopRem a0Rems
          (step1Guard :: s1s) (bgsEdges ++ htChs) (bgsMerkle ++ htMks)))))) := by
  unfold signAttemptM signAttemptWith signHtAllM
  dsimp only
  apply congrArg (Bind.bind _); funext ⟨⟨bgsL,bgsR⟩,guard,edges,mks⟩
  simp only [bind_assoc]
  apply congrArg (Bind.bind _); funext v; rcases v with _ | (_ | ⟨r0,a0,s0,c0,m0,l0,y0⟩)
  · simp only [pure_bind]
  · simp only [pure_bind]
  · simp only [bind_assoc]
    apply congrArg (Bind.bind _); funext v; rcases v with _ | (_ | ⟨r1,a1,s1,c1,m1,l1,y1⟩)
    · simp only [pure_bind]
    · simp only [pure_bind]
    · simp only [bind_assoc]
      apply congrArg (Bind.bind _); funext v; rcases v with _ | (_ | ⟨r2,a2,s2,c2,m2,l2,y2⟩)
      · simp only [pure_bind]
      · simp only [pure_bind]
      · simp only [bind_assoc]
        apply congrArg (Bind.bind _); funext v; rcases v with _ | (_ | ⟨r3,a3,s3,c3,m3,l3,y3⟩) <;>
          simp only [pure_bind,List.append_assoc]

/-! ### Symbolic Blocks (`0..20`, `237..254`) -/

private def hsProA     : List (BitVec 32) := CODE_ht_sign.take 10
private def hsProB     : List (BitVec 32) := (CODE_ht_sign.drop 10).take 11
private def hsLoopNext : List (BitVec 32) := (CODE_ht_sign.drop 237).take 3
private def hsOkRet    : List (BitVec 32) := (CODE_ht_sign.drop 240).take 1
private def hsEpA      : List (BitVec 32) := (CODE_ht_sign.drop 241).take 7
private def hsEpB      : List (BitVec 32) := (CODE_ht_sign.drop 248).take 7

shrincs_block hsProASym     := symRun {} hsProA     0x1000#64 14
shrincs_block hsProBSym     := symRun {} hsProB     0x1000#64 15
shrincs_block hsLoopNextSym := symRun {} hsLoopNext 0x1000#64 6
shrincs_block hsOkRetSym    := symRun {} hsOkRet    0x1000#64 4
shrincs_block hsEpASym      := symRun {} hsEpA      0x1000#64 10
shrincs_block hsEpBSym      := symRun {} hsEpB      0x1000#64 10

private theorem hsIndepProA     : allPcIndep hsProA     = true := rfl
private theorem hsIndepProB     : allPcIndep hsProB     = true := rfl
private theorem hsIndepLoopNext : allPcIndep hsLoopNext = true := rfl
private theorem hsIndepOkRet    : allPcIndep hsOkRet    = true := rfl
private theorem hsIndepEpA      : allPcIndep hsEpA      = true := rfl
private theorem hsIndepEpB      : allPcIndep hsEpB      = true := rfl

private theorem hsPresProA     : regFilePreserved [.x2] hsProASym.res.st.regs = true := rfl
private theorem hsPresProB     : regFilePreserved [.x20] hsProBSym.res.st.regs = true := rfl
private theorem hsPresLoopNext : regFilePreserved [.x5, .x20] hsLoopNextSym.res.st.regs = true := rfl
private theorem hsPresOkRet    : regFilePreserved [.x10] hsOkRetSym.res.st.regs = true := rfl
private theorem hsPresEpA      : regFilePreserved [.x1, .x8, .x9, .x18, .x19, .x20, .x21] hsEpASym.res.st.regs = true := rfl
private theorem hsPresEpB      : regFilePreserved [.x2, .x22, .x23, .x24, .x25, .x26, .x27] hsEpBSym.res.st.regs = true := rfl

private theorem hsMemLoopNext : hsLoopNextSym.res.st.mem = [] := rfl
private theorem hsMemOkRet    : hsOkRetSym.res.st.mem    = [] := rfl
private theorem hsMemEpA      : hsEpASym.res.st.mem      = [] := rfl
private theorem hsMemEpB      : hsEpBSym.res.st.mem      = [] := rfl

/-! ### Frame, Environment & Memory Range Helpers -/

def hsFrameSaved (s0 s : MachineState) (sp192 : Word) : Prop :=
  s.getMem sp192 = s0.getReg .x1 ∧
  s.getMem (sp192 + 8#64)  = s0.getReg .x8 ∧
  s.getMem (sp192 + 16#64) = s0.getReg .x9 ∧
  s.getMem (sp192 + 24#64) = s0.getReg .x18 ∧
  s.getMem (sp192 + 32#64) = s0.getReg .x19 ∧
  s.getMem (sp192 + 40#64) = s0.getReg .x20 ∧
  s.getMem (sp192 + 48#64) = s0.getReg .x21 ∧
  s.getMem (sp192 + 56#64) = s0.getReg .x22 ∧
  s.getMem (sp192 + 64#64) = s0.getReg .x23 ∧
  s.getMem (sp192 + 72#64) = s0.getReg .x24 ∧
  s.getMem (sp192 + 80#64) = s0.getReg .x25 ∧
  s.getMem (sp192 + 88#64) = s0.getReg .x26 ∧
  s.getMem (sp192 + 96#64) = s0.getReg .x27

def htSignRange (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1070, 0x1090), (0x10a0, 0x10e0),
   (0x1260, 0x1318), (0x1360, 0x1378), (0x1600, 0x1780),
   (0x2020, 0x20a0), (0x2660, 0x30c0), (0x3140, 0x3560),
   (0x5c600, 0x5cac0), (sp.toNat - 960, sp.toNat)]

private structure HsEnv (s0 s : MachineState) (skSeed : BitVec 128) (l3Heap : L3Heap)
    (gd : GoodDigest) (carry sp192 : Word) : Prop where
  ro  : RodataAt s
  sk  : SkSeedInMem s skSeed
  l3  : L3HeapInMem s l3Heap
  gdM : DecodedHMsgAt s gd carry
  dpA : Dp0TableAt s ADDR_DP0_A 11 43 418
  dpB : Dp0TableAt s ADDR_DP0_B 11 53 471
  cum : CumATableAt s
  fr  : hsFrameSaved s0 s sp192

private structure HsLayerOut (s : MachineState) (ly rCtr a0Rem : Nat)
    (s1Nd : Node) (restChs midAuth : List Node) : Prop where
  ctrLt : rCtr < htMaxCtr ly
  ctrM  : s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) = BitVec.ofNat 64 rCtr
  rem0  : s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem % 2 ^ 64)
  rem8  : s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem / 2 ^ 64)
  s1M   : NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) s1Nd
  chsM  : NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 1) restChs
  mkM   : NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) midAuth

private theorem hsFrameSaved_of_memEq {s0 s1 s2 : MachineState} {sp192 : Word} {rs : List (Nat × Nat)}
    (hspHi : sp192.toNat + 192 ≤ 0x1000000)
    (hfr : hsFrameSaved s0 s1 sp192) (hm : MemEqOutside rs s1 s2)
    (hdisj : ∀ r ∈ rs, sp192.toNat + 104 ≤ r.1 ∨ r.2 ≤ sp192.toNat) :
    hsFrameSaved s0 s2 sp192 := by
  have hoff : ∀ off : Nat, off ≤ 96 → s2.getMem (sp192 + BitVec.ofNat 64 off) = s1.getMem (sp192 + BitVec.ofNat 64 off) :=
    fun off ho => hm _ (fun r hr => by
      have htn : (sp192 + BitVec.ofNat 64 off).toNat = sp192.toNat + off := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [htn]; rcases hdisj r hr with h | h <;> omega)
  have h0 : s2.getMem sp192 = s1.getMem sp192 := by
    have h := hoff 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h; exact h
  exact ⟨h0.trans hfr.1, (hoff 8 (by omega)).trans hfr.2.1, (hoff 16 (by omega)).trans hfr.2.2.1,
    (hoff 24 (by omega)).trans hfr.2.2.2.1, (hoff 32 (by omega)).trans hfr.2.2.2.2.1,
    (hoff 40 (by omega)).trans hfr.2.2.2.2.2.1, (hoff 48 (by omega)).trans hfr.2.2.2.2.2.2.1,
    (hoff 56 (by omega)).trans hfr.2.2.2.2.2.2.2.1, (hoff 64 (by omega)).trans hfr.2.2.2.2.2.2.2.2.1,
    (hoff 72 (by omega)).trans hfr.2.2.2.2.2.2.2.2.2.1, (hoff 80 (by omega)).trans hfr.2.2.2.2.2.2.2.2.2.2.1,
    (hoff 88 (by omega)).trans hfr.2.2.2.2.2.2.2.2.2.2.2.1, (hoff 96 (by omega)).trans hfr.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem hsEnv_of_layer {s0 s t : MachineState} {skSeed : BitVec 128} {l3Heap : L3Heap}
    {gd : GoodDigest} {carry sp192 : Word} {ly : Nat} (hly : ly < 4)
    (hspLo : 0x100000 + 768 ≤ sp192.toNat) (hspHi : sp192.toNat + 192 ≤ RODATA_LO)
    (he : HsEnv s0 s skSeed l3Heap gd carry sp192)
    (hm : MemEqOutside (hsLayerRange ly sp192) s t) :
    HsEnv s0 t skSeed l3Heap gd carry sp192 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  have hch : 51 ≤ htChainNarrOff ly ∧ htChainNarrOff ly + htL ly - 1 ≤ 134 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hmk : 138 ≤ htMerkleNarrOff ly ∧ htMerkleNarrOff ly + hsLayerMerkleLen ly ≤ 171 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hdisj : ∀ a : Nat,
      (a < 0x1000 ∨ (0x10e0 ≤ a ∧ a < 0x1260) ∨ (0x10000 ≤ a ∧ a < 0x5c600) ∨
       (sp192.toNat ≤ a ∧ a < sp192.toNat + 104) ∨ RODATA_LO ≤ a) →
      ∀ r ∈ hsLayerRange ly sp192, a < r.1 ∨ r.2 ≤ a := fun a ha r hr => by
    simp only [hsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  refine ⟨he.ro.of_memEqOutside hm (fun r hr => by
      simp only [hsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega),
    he.sk.of_memEqOutside hm (fun r hr => by have := hdisj 0x10 (by omega) r hr; omega)
      (fun r hr => by have := hdisj 0x18 (by omega) r hr; omega),
    ⟨he.l3.1, fun lv hlv => ⟨(he.l3.2 lv hlv).1, fun idx hidx =>
      have h2p : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9)
      ((he.l3.2 lv hlv).2 idx hidx).of_memEqOutside hm
        (fun r hr => hdisj _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega) r hr)
        (fun r hr => hdisj _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega) r hr)
        (fun r hr => hdisj _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega) r hr)⟩⟩,
    he.gdM.of_memEqOutside hm (fun r hr => by
      simp only [hsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega),
    he.dpA.of_memEqOutside hm (by decide) (by decide) (by simp [ADDR_DP0_A, MEMORY_BYTES]) (fun r hr => by
      simp only [hsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_DP0_A]; try omega)),
    he.dpB.of_memEqOutside hm (by decide) (by decide) (by simp [ADDR_DP0_B, MEMORY_BYTES]) (fun r hr => by
      simp only [hsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_DP0_B]; try omega)),
    he.cum.of_memEqOutside hm (fun r hr => by
      simp only [hsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega),
    hsFrameSaved_of_memEq (by omega) he.fr hm (fun r hr => by
      simp only [hsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)⟩

private theorem hsLayerOut_of_layer {s t : MachineState} {sp192 : Word}
    {ly1 ly2 rCtr a0Rem : Nat} {s1Nd : Node} {restChs midAuth : List Node}
    (hlt : ly1 < ly2) (hly2 : ly2 < 4) (hspLo : 0x100000 + 768 ≤ sp192.toNat)
    (ho : HsLayerOut s ly1 rCtr a0Rem s1Nd restChs midAuth)
    (hm : MemEqOutside (hsLayerRange ly2 sp192) s t) :
    HsLayerOut t ly1 rCtr a0Rem s1Nd restChs midAuth := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hsep :
      51 ≤ htChainNarrOff ly1 ∧ 1 ≤ htL ly1 ∧ htChainNarrOff ly1 + htL ly1 - 1 ≤ htChainNarrOff ly2 ∧
      1 ≤ htL ly2 ∧ htChainNarrOff ly2 + htL ly2 - 1 ≤ htMerkleNarrOff ly1 ∧
      htMerkleNarrOff ly1 + hsLayerMerkleLen ly1 ≤ htMerkleNarrOff ly2 ∧
      htMerkleNarrOff ly2 + hsLayerMerkleLen ly2 ≤ 171 := by
    rcases (show ly1 = 0 ∨ ly1 = 1 ∨ ly1 = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show ly2 = 1 ∨ ly2 = 2 ∨ ly2 = 3 by omega) with rfl | rfl | rfl <;>
    first | omega | decide
  have hctrN : (ADDR_CTRS + BitVec.ofNat 64 (8 * ly1)).toNat = 0x1070 + 8 * ly1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CTRS]; omega
  have hcr0N : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly1)).toNat = 0x10a0 + 16 * ly1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega
  have hcr8N : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly1) + 8#64).toNat = 0x10a8 + 16 * ly1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega
  have hs1N : ∀ off : Nat, off ≤ 16 → (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly1)) + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * (1 + ly1) + off :=
    fun off hoff => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
  have hs1N0 : (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly1))).toNat = 0x2000 + 32 * (1 + ly1) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
  have hchk : ∀ a : Nat,
      (a = 0x1070 + 8 * ly1 ∨ a = 0x10a0 + 16 * ly1 ∨ a = 0x10a8 + 16 * ly1 ∨
       (0x2000 + 32 * (1 + ly1) ≤ a ∧ a ≤ 0x2000 + 32 * (1 + ly1) + 16)) →
      ∀ r ∈ hsLayerRange ly2 sp192, a < r.1 ∨ r.2 ≤ a := fun a ha r hr => by
    simp only [hsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  refine ⟨ho.ctrLt,
    (hm _ (by rw [hctrN]; exact hchk _ (Or.inl rfl))).trans ho.ctrM,
    (hm _ (by rw [hcr0N]; exact hchk _ (Or.inr (Or.inl rfl)))).trans ho.rem0,
    (hm _ (by rw [hcr8N]; exact hchk _ (Or.inr (Or.inr (Or.inl rfl))))).trans ho.rem8,
    ho.s1M.of_memEqOutside hm
      (by rw [hs1N0]; exact hchk _ (by omega))
      (by rw [hs1N 8 (by omega)]; exact hchk _ (by omega))
      (by rw [hs1N 16 (by omega)]; exact hchk _ (by omega)),
    ho.chsM.of_memEqOutside hm (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega) (fun r hr => by
      simp only [hsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega)),
    ho.mkM.of_memEqOutside hm (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega) (fun r hr => by
      simp only [hsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega))⟩

private theorem hs_layerRange_sub {ly : Nat} {sp : Word} (hly : ly < 4)
    (hspLo : 0x100400 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) :
    let sp192 := sp + 0xffffffffffffff40#64
    ∀ r ∈ hsLayerRange ly sp192, ∃ r' ∈ htSignRange sp, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  have hsp192_n : (sp + 0xffffffffffffff40#64).toNat = sp.toNat - 192 := by
    have h := hts_sp_off sp 192 0xffffffffffffff40#64 (by omega) (by omega) (by decide) 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  have hch : 51 ≤ htChainNarrOff ly ∧ htChainNarrOff ly + htL ly - 1 ≤ 134 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hmk : 138 ≤ htMerkleNarrOff ly ∧ htMerkleNarrOff ly + hsLayerMerkleLen ly ≤ 171 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  dsimp only
  intro r hr
  simp only [hsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0x1000, 0x1060), List.mem_cons_self .., le_rfl, le_rfl⟩
  · exact ⟨(0x1070, 0x1090), List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega, by omega⟩
  · exact ⟨(0x10a0, 0x10e0), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by omega, by omega⟩
  · exact ⟨(0x1260, 0x1318), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), le_rfl, le_rfl⟩
  · exact ⟨(0x1360, 0x1378), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), le_rfl, le_rfl⟩
  · exact ⟨(0x1600, 0x1780), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), le_rfl, le_rfl⟩
  · exact ⟨(0x2020, 0x20a0), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))), by omega, by omega⟩
  · exact ⟨(0x2660, 0x30c0), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))), by omega, by omega⟩
  · exact ⟨(0x3140, 0x3560), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))), by omega, by omega⟩
  · exact ⟨(0x5c600, 0x5cac0), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))), le_rfl, le_rfl⟩
  · exact ⟨(sp.toNat - 960, sp.toNat), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))), by rw [hsp192_n]; omega, by rw [hsp192_n]; omega⟩
  · exact ⟨(sp.toNat - 960, sp.toNat), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))), by rw [hsp192_n]; omega, by rw [hsp192_n]; omega⟩

/-! ### Prologue (`0..20`), Loop Increment (`237..240`), & Epilogue (`241..255`) -/

private theorem hs_prologue {image : Image} (hc : CodeAt image SG_PC_ht_sign CODE_ht_sign)
    (bgsL bgsR : Node) (sp : Word)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100400 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign) (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = nodeLo0 bgsL) (ha1 : s.getReg .x11 = nodeLo1 bgsL)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit bgsL))
    (ha3 : s.getReg .x13 = nodeLo0 bgsR) (ha4 : s.getReg .x14 = nodeLo1 bgsR)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (nodeHiBit bgsR)) :
    let sp192 := sp + 0xffffffffffffff40#64
    ∃ s1, Steps image s 21 21 s1 ∧
      s1.pc = SG_PC_ht_sign + 0x54#64 ∧
      s1.getReg .x2 = sp192 ∧
      s1.getReg .x20 = 0#64 ∧
      RegsPreserved [.x2, .x20] s s1 ∧
      MemEqOutside [(sp.toNat - 192, sp.toNat)] s s1 ∧
      hsFrameSaved s s1 sp192 ∧
      hsCurPair s1 sp192 bgsL bgsR := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_ht_sign
  set sp192 := sp + 0xffffffffffffff40#64
  have hoffN : ∀ off : Nat, off ≤ 192 → (sp192 + BitVec.ofNat 64 off).toNat = sp.toNat - 192 + off :=
    fun off ho => hts_sp_off sp 192 0xffffffffffffff40#64 (by omega) (by omega) (by decide) off ho
  have hspN : sp192.toNat = sp.toNat - 192 := by
    have h := hoffN 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  have hadd : ∀ (c : Word) (off : Nat), off ≤ 184 → c = 0xffffffffffffff40#64 + BitVec.ofNat 64 off →
      sp + c = sp192 + BitVec.ofNat 64 off := by
    intro c off _ hceq; rw [hceq, ← BitVec.add_assoc]
  have hstA := symRun_reloc hsProASym hsIndepProA (CodeAt.sub hc 0 10 (by decide)) s (by simpa using hpc)
    (by dsimp only [Result.obligs, Oblig.all, hsProASym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hsp,
          hadd 0xffffffffffffff80#64 64 (by omega) (by decide),
          hadd 0xffffffffffffff78#64 56 (by omega) (by decide),
          hadd 0xffffffffffffff70#64 48 (by omega) (by decide),
          hadd 0xffffffffffffff68#64 40 (by omega) (by decide),
          hadd 0xffffffffffffff60#64 32 (by omega) (by decide),
          hadd 0xffffffffffffff58#64 24 (by omega) (by decide),
          hadd 0xffffffffffffff50#64 16 (by omega) (by decide),
          hadd 0xffffffffffffff48#64 8 (by omega) (by decide)]
        refine ⟨bgsAccessValid8 (by rw [hoffN 64 (by omega)]; omega) (by rw [hoffN 64 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 56 (by omega)]; omega) (by rw [hoffN 56 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 48 (by omega)]; omega) (by rw [hoffN 48 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 40 (by omega)]; omega) (by rw [hoffN 40 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 32 (by omega)]; omega) (by rw [hoffN 32 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 24 (by omega)]; omega) (by rw [hoffN 24 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 16 (by omega)]; omega) (by rw [hoffN 16 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 8 (by omega)]; omega) (by rw [hoffN 8 (by omega)]; omega),
                bgsAccessValid8 (by rw [show (sp + 0xffffffffffffff40#64 : Word) = sp192 from rfl, hspN]; omega)
                  (by rw [show (sp + 0xffffffffffffff40#64 : Word) = sp192 from rfl, hspN]; omega)⟩)
  set s0 := hsProASym.res.st.toState s (hsProASym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
  have hs0pc : s0.pc = base + 0x28#64 := by
    rw [SymState.toState_pc]; dsimp only [hsProASym.res, E.eval]
    exact bv_reloc_off base 0#64 0x1028#64 0x28#64 (by decide)
  have hs0_2 : s0.getReg .x2 = sp192 := by
    rw [SymState.toState_getReg]; dsimp only [hsProASym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp]
  have hs0pr : RegsPreserved [.x2] s s0 := regsPreserved_of_sym hsPresProA s _
  have hs0m : MemEqOutside [(sp.toNat - 192, sp.toNat - 120)] s s0 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsProASym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; rw [hsp]
      (first | rw [hadd 0xffffffffffffff80#64 64 (by omega) (by decide)]
             | rw [hadd 0xffffffffffffff78#64 56 (by omega) (by decide)]
             | rw [hadd 0xffffffffffffff70#64 48 (by omega) (by decide)]
             | rw [hadd 0xffffffffffffff68#64 40 (by omega) (by decide)]
             | rw [hadd 0xffffffffffffff60#64 32 (by omega) (by decide)]
             | rw [hadd 0xffffffffffffff58#64 24 (by omega) (by decide)]
             | rw [hadd 0xffffffffffffff50#64 16 (by omega) (by decide)]
             | rw [hadd 0xffffffffffffff48#64 8 (by omega) (by decide)] | skip)
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hoffN 64 (by omega)] at h | rw [hoffN 56 (by omega)] at h
               | rw [hoffN 48 (by omega)] at h | rw [hoffN 40 (by omega)] at h
               | rw [hoffN 32 (by omega)] at h | rw [hoffN 24 (by omega)] at h
               | rw [hoffN 16 (by omega)] at h | rw [hoffN 8 (by omega)] at h | rw [hspN] at h)
        omega))
  have hstB := symRun_reloc hsProBSym hsIndepProB (CodeAt.sub hc 10 11 (by decide)) s0 hs0pc
    (by dsimp only [Result.obligs, Oblig.all, hsProBSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs0_2]
        refine ⟨bgsAccessValid8 (by rw [hoffN 144 (by omega)]; omega) (by rw [hoffN 144 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 136 (by omega)]; omega) (by rw [hoffN 136 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 128 (by omega)]; omega) (by rw [hoffN 128 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 120 (by omega)]; omega) (by rw [hoffN 120 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 112 (by omega)]; omega) (by rw [hoffN 112 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 104 (by omega)]; omega) (by rw [hoffN 104 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 96 (by omega)]; omega) (by rw [hoffN 96 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 88 (by omega)]; omega) (by rw [hoffN 88 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 80 (by omega)]; omega) (by rw [hoffN 80 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 72 (by omega)]; omega) (by rw [hoffN 72 (by omega)]; omega)⟩)
  set s1 := hsProBSym.res.st.toState s0 (hsProBSym.res.pc.eval s0 + ((base + 0x28#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x54#64 := by
    rw [SymState.toState_pc]; dsimp only [hsProBSym.res, E.eval]
    exact bv_reloc_off base 0x28#64 0x102c#64 0x54#64 (by decide)
  have hs1pr : RegsPreserved [.x20] s0 s1 := regsPreserved_of_sym hsPresProB s0 _
  have hs1m : MemEqOutside [(sp.toNat - 120, sp.toNat - 40)] s0 s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsProBSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; rw [hs0_2]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hoffN 144 (by omega)] at h | rw [hoffN 136 (by omega)] at h
               | rw [hoffN 128 (by omega)] at h | rw [hoffN 120 (by omega)] at h
               | rw [hoffN 112 (by omega)] at h | rw [hoffN 104 (by omega)] at h
               | rw [hoffN 96 (by omega)] at h  | rw [hoffN 88 (by omega)] at h
               | rw [hoffN 80 (by omega)] at h  | rw [hoffN 72 (by omega)] at h)
        omega))
  have hslotA : ∀ k v, (k, v) ∈ [(128, s.getReg .x23), (136, s.getReg .x22), (144, s.getReg .x21),
      (152, s.getReg .x20), (160, s.getReg .x19), (168, s.getReg .x18), (176, s.getReg .x9),
      (184, s.getReg .x8), (192, s.getReg .x1)] → s0.getMem (BitVec.ofNat 64 (sp.toNat - k)) = v := fun k v hmem => by
    rw [SymState.toState_getMem]
    refine memEval_sp_slot (by omega) (by omega) ?_ (by simp [List.nodup_cons]) (by intro q hq; simp at hq; rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) hmem
    dsimp only [hsProASym.res, List.map, Addr.eval, E.eval]; rw [hsp]
    have hspSub : ∀ (c : Word) (k' : Nat), k' ≤ 192 → c.toNat + k' = 2 ^ 64 → sp + c = BitVec.ofNat 64 (sp.toNat - k') :=
      fun c k' hk hc' => bv_add_neg_const sp c k' (by omega) (by omega) hc'
    rw [hspSub 0xffffffffffffff80#64 128 (by omega) (by decide), hspSub 0xffffffffffffff78#64 136 (by omega) (by decide),
        hspSub 0xffffffffffffff70#64 144 (by omega) (by decide), hspSub 0xffffffffffffff68#64 152 (by omega) (by decide),
        hspSub 0xffffffffffffff60#64 160 (by omega) (by decide), hspSub 0xffffffffffffff58#64 168 (by omega) (by decide),
        hspSub 0xffffffffffffff50#64 176 (by omega) (by decide), hspSub 0xffffffffffffff48#64 184 (by omega) (by decide),
        hspSub 0xffffffffffffff40#64 192 (by omega) (by decide)]
  have hspOffEq : ∀ off : Nat, off ≤ 144 → sp192 + BitVec.ofNat 64 off = BitVec.ofNat 64 (sp.toNat - (192 - off)) := fun off ho => by
    apply BitVec.eq_of_toNat_eq; rw [hoffN off (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  have hslotB : ∀ k v, (k, v) ∈ [(48, s0.getReg .x15), (56, s0.getReg .x14), (64, s0.getReg .x13),
      (72, s0.getReg .x12), (80, s0.getReg .x11), (88, s0.getReg .x10), (96, s0.getReg .x27),
      (104, s0.getReg .x26), (112, s0.getReg .x25), (120, s0.getReg .x24)] →
      s1.getMem (BitVec.ofNat 64 (sp.toNat - k)) = v := fun k v hmem => by
    rw [SymState.toState_getMem]
    refine memEval_sp_slot (by omega) (by omega) ?_ (by simp [List.nodup_cons]) (by intro q hq; simp at hq; rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) hmem
    dsimp only [hsProBSym.res, List.map, Addr.eval, E.eval]; rw [hs0_2]
    rw [hspOffEq 144 (by omega), hspOffEq 136 (by omega), hspOffEq 128 (by omega), hspOffEq 120 (by omega),
        hspOffEq 112 (by omega), hspOffEq 104 (by omega), hspOffEq 96 (by omega), hspOffEq 88 (by omega),
        hspOffEq 80 (by omega), hspOffEq 72 (by omega)]
  have hs1_A : ∀ off : Nat, off ≤ 64 → s1.getMem (sp192 + BitVec.ofNat 64 off) = s0.getMem (BitVec.ofNat 64 (sp.toNat - (192 - off))) :=
    fun off ho => by rw [hs1m _ (fun r hr => by simp at hr; subst hr; left; rw [hoffN off (by omega)]; omega), hspOffEq off (by omega)]
  refine ⟨s1, Steps.of_eq (hstA.trans hstB) (by dsimp only [hsProASym.res, hsProBSym.res]) (by dsimp only [hsProASym.res, hsProBSym.res]),
    hs1pc, (hs1pr .x2 (by simp)).trans hs0_2, by rw [SymState.toState_getReg]; rfl,
    (hs0pr.sgWeaken (by decide)).sgComp (hs1pr.sgWeaken (by decide)),
    (hs0m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
      (hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, by omega⟩)),
    ?_, ?_⟩
  · refine ⟨?_, (hs1_A 8 (by omega)).trans (hslotA 184 _ (by simp)), (hs1_A 16 (by omega)).trans (hslotA 176 _ (by simp)),
      (hs1_A 24 (by omega)).trans (hslotA 168 _ (by simp)), (hs1_A 32 (by omega)).trans (hslotA 160 _ (by simp)),
      (hs1_A 40 (by omega)).trans (hslotA 152 _ (by simp)), (hs1_A 48 (by omega)).trans (hslotA 144 _ (by simp)),
      (hs1_A 56 (by omega)).trans (hslotA 136 _ (by simp)), (hs1_A 64 (by omega)).trans (hslotA 128 _ (by simp)),
      by rw [hspOffEq 72 (by omega)]; exact (hslotB 120 _ (by simp)).trans (hs0pr .x24 (by simp)),
      by rw [hspOffEq 80 (by omega)]; exact (hslotB 112 _ (by simp)).trans (hs0pr .x25 (by simp)),
      by rw [hspOffEq 88 (by omega)]; exact (hslotB 104 _ (by simp)).trans (hs0pr .x26 (by simp)),
      by rw [hspOffEq 96 (by omega)]; exact (hslotB 96 _ (by simp)).trans (hs0pr .x27 (by simp))⟩
    have h := hs1_A 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h.trans (hslotA 192 _ (by simp))
  · exact ⟨⟨by rw [hspOffEq 104 (by omega)]; exact (hslotB 88 _ (by simp)).trans ((hs0pr .x10 (by simp)).trans ha0),
            by rw [hspOffEq 112 (by omega)]; exact (hslotB 80 _ (by simp)).trans ((hs0pr .x11 (by simp)).trans ha1),
            by rw [hspOffEq 120 (by omega)]; exact (hslotB 72 _ (by simp)).trans ((hs0pr .x12 (by simp)).trans ha2)⟩,
           ⟨by rw [hspOffEq 128 (by omega)]; exact (hslotB 64 _ (by simp)).trans ((hs0pr .x13 (by simp)).trans ha3),
            by rw [hspOffEq 136 (by omega)]; exact (hslotB 56 _ (by simp)).trans ((hs0pr .x14 (by simp)).trans ha4),
            by rw [hspOffEq 144 (by omega)]; exact (hslotB 48 _ (by simp)).trans ((hs0pr .x15 (by simp)).trans ha5)⟩⟩

private theorem hs_loop_next_lt3 {image : Image} (hc : CodeAt image SG_PC_ht_sign CODE_ht_sign)
    (ly : Nat) (hly : ly < 3) (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x3b4#64)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly) :
    ∃ s1, Steps image s 3 3 s1 ∧
      s1.pc = SG_PC_ht_sign + 0x54#64 ∧
      s1.getReg .x20 = BitVec.ofNat 64 (ly + 1) ∧
      RegsPreserved [.x5, .x20] s s1 ∧
      (∀ a, s1.getMem a = s.getMem a) := by
  set base := SG_PC_ht_sign
  have hst := symRun_reloc hsLoopNextSym hsIndepLoopNext (CodeAt.sub hc 237 3 (by decide)) s hpc (by trivial)
  set s1 := hsLoopNextSym.res.st.toState s (hsLoopNextSym.res.pc.eval s + ((base + 0x3b4#64) - 0x1000#64))
  have hinc : BitVec.ofNat 64 ly + 1#64 = BitVec.ofNat 64 (ly + 1) := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  refine ⟨s1, Steps.of_eq hst (by dsimp only [hsLoopNextSym.res]) (by dsimp only [hsLoopNextSym.res]), ?_, ?_,
    regsPreserved_of_sym hsPresLoopNext s _, SymState.memEq_of_nil hsMemLoopNext s _⟩
  · rw [SymState.toState_pc]; dsimp only [hsLoopNextSym.res]
    rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h20, hinc]; rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide)]
    dsimp only [E.eval]; exact bv_reloc_off base 0x3b4#64 0x0ca0#64 0x54#64 (by decide)
  · rw [SymState.toState_getReg]; dsimp only [hsLoopNextSym.res, RegFile.get, E.eval, BinOp.eval]; rw [h20, hinc]

private theorem hs_loop_done_l3 {image : Image} (hc : CodeAt image SG_PC_ht_sign CODE_ht_sign)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x3b4#64) (h20 : s.getReg .x20 = 3#64) :
    ∃ s1, Steps image s 4 4 s1 ∧
      s1.pc = SG_PC_ht_sign + 0x3c4#64 ∧
      s1.getReg .x10 = 0xffffffffffffffff#64 ∧
      RegsPreserved [.x5, .x10, .x20] s s1 ∧
      (∀ a, s1.getMem a = s.getMem a) := by
  set base := SG_PC_ht_sign
  have hst1 := symRun_reloc hsLoopNextSym hsIndepLoopNext (CodeAt.sub hc 237 3 (by decide)) s hpc (by trivial)
  set s0 := hsLoopNextSym.res.st.toState s (hsLoopNextSym.res.pc.eval s + ((base + 0x3b4#64) - 0x1000#64))
  have hs0pc : s0.pc = base + 0x3c0#64 := by
    rw [SymState.toState_pc]; dsimp only [hsLoopNextSym.res]
    rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h20]; decide)]
    dsimp only [E.eval]; exact bv_reloc_off base 0x3b4#64 0x100c#64 0x3c0#64 (by decide)
  have hst2 := symRun_reloc hsOkRetSym hsIndepOkRet (CodeAt.sub hc 240 1 (by decide)) s0 hs0pc (by trivial)
  set s1 := hsOkRetSym.res.st.toState s0 (hsOkRetSym.res.pc.eval s0 + ((base + 0x3c0#64) - 0x1000#64))
  refine ⟨s1, Steps.of_eq (hst1.trans hst2) (by dsimp only [hsLoopNextSym.res, hsOkRetSym.res]) (by dsimp only [hsLoopNextSym.res, hsOkRetSym.res]),
    by rw [SymState.toState_pc]; dsimp only [hsOkRetSym.res, E.eval]; exact bv_reloc_off base 0x3c0#64 0x1004#64 0x3c4#64 (by decide),
    by rw [SymState.toState_getReg]; rfl,
    ((regsPreserved_of_sym hsPresLoopNext s _).sgWeaken (by decide)).sgComp ((regsPreserved_of_sym hsPresOkRet s0 _).sgWeaken (by decide)),
    fun a => (SymState.memEq_of_nil hsMemOkRet s0 _ a).trans (SymState.memEq_of_nil hsMemLoopNext s _ a)⟩

private theorem hs_epilogue {image : Image} (hc : CodeAt image SG_PC_ht_sign CODE_ht_sign)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100400 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s0 s : MachineState) (hsp0 : s0.getReg .x2 = sp)
    (hpc : s.pc = SG_PC_ht_sign + 0x3c4#64) (hsp : s.getReg .x2 = sp + 0xffffffffffffff40#64)
    (hfr : hsFrameSaved s0 s (sp + 0xffffffffffffff40#64))
    (hpr : RegsPreserved (.x2 :: .x8 :: .x9 :: .x18 :: .x19 :: .x20 :: .x21 :: .x22 :: .x23 :: .x24 :: .x25 :: .x26 :: .x27 :: callerClob) s0 s) :
    ∃ t, Steps image s 15 15 t ∧
      t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = s.getReg .x10 ∧
      RegsPreserved callerClob s0 t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_ht_sign
  set sp192 := sp + 0xffffffffffffff40#64
  have hoffN : ∀ off : Nat, off ≤ 96 → (sp192 + BitVec.ofNat 64 off).toNat = sp.toNat - 192 + off :=
    fun off ho => hts_sp_off sp 192 0xffffffffffffff40#64 (by omega) (by omega) (by decide) off (by omega)
  have hspN : sp192.toNat = sp.toNat - 192 := by
    have h := hoffN 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  have hstA := symRun_reloc hsEpASym hsIndepEpA (CodeAt.sub hc 241 7 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, hsEpASym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hsp]
        refine ⟨bgsAccessValid8 (by rw [hoffN 48 (by omega)]; omega) (by rw [hoffN 48 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 40 (by omega)]; omega) (by rw [hoffN 40 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 32 (by omega)]; omega) (by rw [hoffN 32 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 24 (by omega)]; omega) (by rw [hoffN 24 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 16 (by omega)]; omega) (by rw [hoffN 16 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 8 (by omega)]; omega) (by rw [hoffN 8 (by omega)]; omega),
                bgsAccessValid8 (by rw [BitVec.add_zero, hspN]; omega) (by rw [BitVec.add_zero, hspN]; omega)⟩)
  set s1 := hsEpASym.res.st.toState s (hsEpASym.res.pc.eval s + ((base + 0x3c4#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x3e0#64 := by
    rw [SymState.toState_pc]; dsimp only [hsEpASym.res, E.eval]
    exact bv_reloc_off base 0x3c4#64 0x101c#64 0x3e0#64 (by decide)
  have hs1pr : RegsPreserved [.x1, .x8, .x9, .x18, .x19, .x20, .x21] s s1 := regsPreserved_of_sym hsPresEpA s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsMemEpA s _
  have hs1_2 : s1.getReg .x2 = sp192 := (hs1pr .x2 (by simp)).trans hsp
  have hstB := symRun_reloc hsEpBSym hsIndepEpB (CodeAt.sub hc 248 7 (by decide)) s1 hs1pc
    (by dsimp only [Result.obligs, Oblig.all, hsEpBSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs1_2]
        refine ⟨bgsAccessValid8 (by rw [hoffN 96 (by omega)]; omega) (by rw [hoffN 96 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 88 (by omega)]; omega) (by rw [hoffN 88 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 80 (by omega)]; omega) (by rw [hoffN 80 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 72 (by omega)]; omega) (by rw [hoffN 72 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 64 (by omega)]; omega) (by rw [hoffN 64 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 56 (by omega)]; omega) (by rw [hoffN 56 (by omega)]; omega)⟩)
  set s2 := hsEpBSym.res.st.toState s1 (hsEpBSym.res.pc.eval s1 + ((base + 0x3e0#64) - 0x1000#64))
  have hs2pc : s2.pc = base + 0x3fc#64 := by
    rw [SymState.toState_pc]; dsimp only [hsEpBSym.res, E.eval]
    exact bv_reloc_off base 0x3e0#64 0x101c#64 0x3fc#64 (by decide)
  have hs2pr : RegsPreserved [.x2, .x22, .x23, .x24, .x25, .x26, .x27] s1 s2 := regsPreserved_of_sym hsPresEpB s1 _
  have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil hsMemEpB s1 _ a).trans (hs1m a)
  have hret := Steps.of_ret hc 255 rfl s2 (by rw [hs2pc])
  have hsp_back : sp192 + 192#64 = sp := by
    dsimp only [sp192]; rw [BitVec.add_assoc, show (0xffffffffffffff40#64 + 192#64 : Word) = 0#64 from by decide, BitVec.add_zero]
  refine ⟨s2.setPC (s2.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((hstA.trans hstB).trans hret) (by dsimp only [hsEpASym.res, hsEpBSym.res]) (by dsimp only [hsEpASym.res, hsEpBSym.res]),
    ?_, by rw [MachineState.getReg_setPC, hs2pr .x10 (by simp), hs1pr .x10 (by simp)], ?_,
    fun a => (MachineState.getMem_setPC ..).trans (hs2m a)⟩
  · change s2.getReg .x1 &&& ~~~1#64 = s0.getReg .x1 &&& ~~~1#64
    exact congrArg (· &&& ~~~1#64) (by
      rw [hs2pr .x1 (by simp), SymState.toState_getReg]; dsimp only [hsEpASym.res, RegFile.get, E.eval, Addr.eval]
      rw [hsp]; exact hfr.1)
  · intro r hr; rw [MachineState.getReg_setPC]
    by_cases hsav : r ∈ ([.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List Reg)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsav
      rcases hsav with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [SymState.toState_getReg]; dsimp only [hsEpBSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs1_2, hsp_back, hsp0]
      · rw [hs2pr .x8 (by simp), SymState.toState_getReg]; dsimp only [hsEpASym.res, RegFile.get, E.eval, Addr.eval]; rw [hsp]; exact hfr.2.1
      · rw [hs2pr .x9 (by simp), SymState.toState_getReg]; dsimp only [hsEpASym.res, RegFile.get, E.eval, Addr.eval]; rw [hsp]; exact hfr.2.2.1
      · rw [hs2pr .x18 (by simp), SymState.toState_getReg]; dsimp only [hsEpASym.res, RegFile.get, E.eval, Addr.eval]; rw [hsp]; exact hfr.2.2.2.1
      · rw [hs2pr .x19 (by simp), SymState.toState_getReg]; dsimp only [hsEpASym.res, RegFile.get, E.eval, Addr.eval]; rw [hsp]; exact hfr.2.2.2.2.1
      · rw [hs2pr .x20 (by simp), SymState.toState_getReg]; dsimp only [hsEpASym.res, RegFile.get, E.eval, Addr.eval]; rw [hsp]; exact hfr.2.2.2.2.2.1
      · rw [hs2pr .x21 (by simp), SymState.toState_getReg]; dsimp only [hsEpASym.res, RegFile.get, E.eval, Addr.eval]; rw [hsp]; exact hfr.2.2.2.2.2.2.1
      · rw [SymState.toState_getReg]; dsimp only [hsEpBSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_2, hs1m]; exact hfr.2.2.2.2.2.2.2.1
      · rw [SymState.toState_getReg]; dsimp only [hsEpBSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_2, hs1m]; exact hfr.2.2.2.2.2.2.2.2.1
      · rw [SymState.toState_getReg]; dsimp only [hsEpBSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_2, hs1m]; exact hfr.2.2.2.2.2.2.2.2.2.1
      · rw [SymState.toState_getReg]; dsimp only [hsEpBSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_2, hs1m]; exact hfr.2.2.2.2.2.2.2.2.2.2.1
      · rw [SymState.toState_getReg]; dsimp only [hsEpBSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_2, hs1m]; exact hfr.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [SymState.toState_getReg]; dsimp only [hsEpBSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_2, hs1m]; exact hfr.2.2.2.2.2.2.2.2.2.2.2.2
    · have h1 : r ∉ [.x2, .x22, .x23, .x24, .x25, .x26, .x27] := by revert hr hsav; cases r <;> decide
      have h2 : r ∉ [.x1, .x8, .x9, .x18, .x19, .x20, .x21] := by revert hr hsav; cases r <;> decide
      have h3 : r ∉ (.x2 :: .x8 :: .x9 :: .x18 :: .x19 :: .x20 :: .x21 :: .x22 :: .x23 :: .x24 :: .x25 :: .x26 :: .x27 :: callerClob) := by revert hr hsav; cases r <;> decide
      rw [hs2pr r h1, hs1pr r h2, hpr r h3]

/-! ### Top-Level Specification `htSign_spec` (`SG_PC_ht_sign`) -/

def HtSignOkMem (t : MachineState) (rHts a0Rems : List Nat) (s1s htChs htMks : List Node) : Prop :=
  rHts.length = 4 ∧ a0Rems.length = 4 ∧ s1s.length = 4 ∧ htChs.length = 83 ∧ htMks.length = 33 ∧
  (∀ l < 4, rHts.getD l 0 < htMaxCtr l ∧
    t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 (rHts.getD l 0)) ∧
  (∀ l < 4,
    t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * l)) = BitVec.ofNat 64 (a0Rems.getD l 0 % 2 ^ 64) ∧
    t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * l) + 8#64) = BitVec.ofNat 64 (a0Rems.getD l 0 / 2 ^ 64)) ∧
  NodeArrayAt t (ADDR_NARR + 32#64) 4 s1s ∧
  NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 51)) 83 htChs ∧
  NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 138)) 33 htMks

private theorem htSignOkMem_of_4 {t : MachineState}
    {r0 a0 r1 a1 r2 a2 r3 a3 : Nat} {s0 s1 s2 s3 : Node} {c0 m0 c1 m1 c2 m2 c3 m3 : List Node}
    (ho0 : HsLayerOut t 0 r0 a0 s0 c0 m0) (ho1 : HsLayerOut t 1 r1 a1 s1 c1 m1)
    (ho2 : HsLayerOut t 2 r2 a2 s2 c2 m2) (ho3 : HsLayerOut t 3 r3 a3 s3 c3 m3) :
    HtSignOkMem t [r0, r1, r2, r3] [a0, a1, a2, a3] [s0, s1, s2, s3]
      (c0 ++ c1 ++ c2 ++ c3) (m0 ++ m1 ++ m2 ++ m3) := by
  have hc0 : c0.length = 21 := ho0.chsM.1
  have hc1 : c1.length = 21 := ho1.chsM.1
  have hc2 : c2.length = 20 := ho2.chsM.1
  have hc3 : c3.length = 21 := ho3.chsM.1
  have hm0 : m0.length = 9  := ho0.mkM.1
  have hm1 : m1.length = 9  := ho1.mkM.1
  have hm2 : m2.length = 8  := ho2.mkM.1
  have hm3 : m3.length = 7  := ho3.mkM.1
  have hs1Arr : NodeArrayAt t (ADDR_NARR + 32#64) 4 [s0, s1, s2, s3] := by
    refine ⟨rfl, fun j hj => ?_⟩
    rcases j with _ | _ | _ | _ | k
    · simpa using ho0.s1M
    · simpa [BitVec.add_assoc] using ho1.s1M
    · simpa [BitVec.add_assoc] using ho2.s1M
    · simpa [BitVec.add_assoc] using ho3.s1M
    · omega
  have hchArr : NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 51)) 83 (c0 ++ c1 ++ c2 ++ c3) := by
    have h01 := nodeArrayAt_append ho0.chsM (by simpa [BitVec.add_assoc, htChainNarrOff, htL] using ho1.chsM)
    have h012 := nodeArrayAt_append h01 (by simpa [BitVec.add_assoc, htChainNarrOff, htL] using ho2.chsM)
    have h0123 := nodeArrayAt_append h012 (by simpa [BitVec.add_assoc, htChainNarrOff, htL] using ho3.chsM)
    simpa [htChainNarrOff, htL] using h0123
  have hmkArr : NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 138)) 33 (m0 ++ m1 ++ m2 ++ m3) := by
    have h01 := nodeArrayAt_append ho0.mkM (by simpa [BitVec.add_assoc, htMerkleNarrOff, hsLayerMerkleLen, htHeight] using ho1.mkM)
    have h012 := nodeArrayAt_append h01 (by simpa [BitVec.add_assoc, htMerkleNarrOff, hsLayerMerkleLen, htHeight] using ho2.mkM)
    have h0123 := nodeArrayAt_append h012 (by simpa [BitVec.add_assoc, htMerkleNarrOff, hsLayerMerkleLen, htHeight] using ho3.mkM)
    simpa [htMerkleNarrOff, hsLayerMerkleLen, htHeight] using h0123
  refine ⟨rfl, rfl, rfl, by simp [hc0, hc1, hc2, hc3], by simp [hm0, hm1, hm2, hm3], ?_, ?_, hs1Arr, hchArr, hmkArr⟩
  · intro l hl; rcases l with _ | _ | _ | _ | k
    · exact ⟨ho0.ctrLt, ho0.ctrM⟩
    · exact ⟨ho1.ctrLt, ho1.ctrM⟩
    · exact ⟨ho2.ctrLt, ho2.ctrM⟩
    · exact ⟨ho3.ctrLt, ho3.ctrM⟩
    · omega
  · intro l hl; rcases l with _ | _ | _ | _ | k
    · exact ⟨ho0.rem0, ho0.rem8⟩
    · exact ⟨ho1.rem0, ho1.rem8⟩
    · exact ⟨ho2.rem0, ho2.rem8⟩
    · exact ⟨ho3.rem0, ho3.rem8⟩
    · omega

private theorem htSignOkMem_of_memEq {s t : MachineState} {rHts a0Rems : List Nat} {s1s htChs htMks : List Node}
    (h : HtSignOkMem s rHts a0Rems s1s htChs htMks) (hm : ∀ a, t.getMem a = s.getMem a) :
    HtSignOkMem t rHts a0Rems s1s htChs htMks :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
   fun l hl => ⟨(h.2.2.2.2.2.1 l hl).1, (hm _).trans (h.2.2.2.2.2.1 l hl).2⟩,
   fun l hl => ⟨(hm _).trans (h.2.2.2.2.2.2.1 l hl).1, (hm _).trans (h.2.2.2.2.2.2.1 l hl).2⟩,
   ⟨h.2.2.2.2.2.2.2.1.1, fun j hj => ⟨(hm _).trans (h.2.2.2.2.2.2.2.1.2 j hj).1, (hm _).trans (h.2.2.2.2.2.2.2.1.2 j hj).2.1, (hm _).trans (h.2.2.2.2.2.2.2.1.2 j hj).2.2⟩⟩,
   ⟨h.2.2.2.2.2.2.2.2.1.1, fun j hj => ⟨(hm _).trans (h.2.2.2.2.2.2.2.2.1.2 j hj).1, (hm _).trans (h.2.2.2.2.2.2.2.2.1.2 j hj).2.1, (hm _).trans (h.2.2.2.2.2.2.2.2.1.2 j hj).2.2⟩⟩,
   ⟨h.2.2.2.2.2.2.2.2.2.1, fun j hj => ⟨(hm _).trans (h.2.2.2.2.2.2.2.2.2.2 j hj).1, (hm _).trans (h.2.2.2.2.2.2.2.2.2.2 j hj).2.1, (hm _).trans (h.2.2.2.2.2.2.2.2.2.2 j hj).2.2⟩⟩⟩

theorem htSign_spec {image : Image} (hc : HtSignCode image) (eqs : PadEquations) (layerEq : LayerEquation)
    (skSeed : BitVec 128) (l3Heap : L3Heap) (gd : GoodDigest) (carry : Word)
    (bgsL bgsR : Node) (sp : Word)
    (hL3Lt : ∀ j < 512, ((l3Heap.level 0).getD j 0).toNat < 2 ^ 128)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100400 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign)
    (hro : RodataAt s) (hsk : SkSeedInMem s skSeed) (hl3 : L3HeapInMem s l3Heap)
    (hgd : DecodedHMsgAt s gd carry)
    (hdpA : Dp0TableAt s ADDR_DP0_A 11 43 418) (hdpB : Dp0TableAt s ADDR_DP0_B 11 53 471)
    (hcum : CumATableAt s)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = nodeLo0 bgsL) (ha1 : s.getReg .x11 = nodeLo1 bgsL)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit bgsL))
    (ha3 : s.getReg .x13 = nodeLo0 bgsR) (ha4 : s.getReg .x14 = nodeLo1 bgsR)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (nodeHiBit bgsR)) :
    SimRun image s (signHtAllM skSeed l3Heap gd bgsL bgsR) 421000000
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside (htSignRange sp) s t ∧
        (match res with
         | .abort => t.getReg .x10 = 0xfffffffffffffffe#64
         | .retry fl => fl < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 fl
         | .ok (rHts, a0Rems, s1s, htChs, htMks) =>
           t.getReg .x10 = 0xffffffffffffffff#64 ∧ HtSignOkMem t rHts a0Rems s1s htChs htMks) ∧
        c.steps ≤ 421000000 ∧
        c.cycles ≤ 1620000000) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_ht_sign
  set sp192 := sp + 0xffffffffffffff40#64
  have hsp192_n : sp192.toNat = sp.toNat - 192 := by
    have h := hts_sp_off sp 192 0xffffffffffffff40#64 (by omega) (by omega) (by decide) 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  have hsp192_8 : sp192.toNat % 8 = 0 := by omega
  have hsp192_Lo : 0x100000 + 768 ≤ sp192.toNat := by omega
  have hsp192_Hi : sp192.toNat + 192 ≤ RODATA_LO := by omega
  let hsAllClob : List Reg := .x2 :: .x8 :: .x9 :: .x18 :: .x19 :: .x20 :: .x21 :: .x22 :: .x23 :: .x24 :: .x25 :: .x26 :: .x27 :: callerClob
  -- Helper: finish via epilogue at `base + 0x3c4`
  have hfinishFail : ∀ (fl : Nat) (sF : MachineState), fl < 4 →
      sF.pc = base + 0x3c4#64 → sF.getReg .x2 = sp192 → sF.getReg .x10 = BitVec.ofNat 64 fl →
      hsFrameSaved s sF sp192 → RegsPreserved hsAllClob s sF → MemEqOutside (htSignRange sp) s sF →
      SimRun image sF (pure (HtSignResult.retry fl)) 15 (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s t ∧ MemEqOutside (htSignRange sp) s t ∧
        (match res with
         | .abort => t.getReg .x10 = 0xfffffffffffffffe#64
         | .retry fl' => fl' < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 fl'
         | .ok (rHts, a0Rems, s1s, htChs, htMks) =>
           t.getReg .x10 = 0xffffffffffffffff#64 ∧ HtSignOkMem t rHts a0Rems s1s htChs htMks) ∧
        c.steps ≤ 15 ∧ c.cycles ≤ 15) := by
    intro fl sF hfl hpcF hspF h10F hfrF hprF hmF
    obtain ⟨t, hstE, htpc, ht10, htpr, htmE⟩ := hs_epilogue hc.hs sp hsp8 hspLo hspHi s sF hsp hpcF hspF hfrF hprF
    refine (SimRun.of_steps_val (HtSignResult.retry fl) hstE).conseq le_rfl ?_
    rintro t' _ _ ⟨ht'eq, rfl, rfl⟩ _; rw [ht'eq]
    exact ⟨htpc, htpr, fun a ha => (htmE a).trans (hmF a ha), ⟨hfl, ht10.trans h10F⟩, le_rfl, le_rfl⟩
  have hfinishAbort : ∀ (sF : MachineState),
      sF.pc = base + 0x3c4#64 → sF.getReg .x2 = sp192 → sF.getReg .x10 = 0xfffffffffffffffe#64 →
      hsFrameSaved s sF sp192 → RegsPreserved hsAllClob s sF → MemEqOutside (htSignRange sp) s sF →
      SimRun image sF (pure HtSignResult.abort) 15 (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s t ∧ MemEqOutside (htSignRange sp) s t ∧
        (match res with
         | .abort => t.getReg .x10 = 0xfffffffffffffffe#64
         | .retry fl' => fl' < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 fl'
         | .ok (rHts, a0Rems, s1s, htChs, htMks) =>
           t.getReg .x10 = 0xffffffffffffffff#64 ∧ HtSignOkMem t rHts a0Rems s1s htChs htMks) ∧
        c.steps ≤ 15 ∧ c.cycles ≤ 15) := by
    intro sF hpcF hspF h10F hfrF hprF hmF
    obtain ⟨t, hstE, htpc, ht10, htpr, htmE⟩ := hs_epilogue hc.hs sp hsp8 hspLo hspHi s sF hsp hpcF hspF hfrF hprF
    refine (SimRun.of_steps_val HtSignResult.abort hstE).conseq le_rfl ?_
    rintro t' _ _ ⟨ht'eq, rfl, rfl⟩ _; rw [ht'eq]
    exact ⟨htpc, htpr, fun a ha => (htmE a).trans (hmF a ha), ht10.trans h10F, le_rfl, le_rfl⟩
  -- 1. Prologue (`0..20`)
  obtain ⟨s0, hstPro, hs0pc, hs0_2, hs0_20, hs0pr, hs0m, hs0fr, hs0cur⟩ :=
    hs_prologue hc.hs bgsL bgsR sp hsp8 hspLo hspHi s hpc hsp ha0 ha1 ha2 ha3 ha4 ha5
  have hs0m_ht : MemEqOutside (htSignRange sp) s s0 :=
    hs0m.sgWeaken (fun r hr => by
      simp at hr; subst hr
      exact ⟨(sp.toNat - 960, sp.toNat),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))),
        by omega, le_rfl⟩)
  have hs0env : HsEnv s s0 skSeed l3Heap gd carry sp192 :=
    ⟨hro.of_memEqOutside hs0m (fun r hr => by simp at hr; subst hr; omega),
     hsk.of_memEqOutside hs0m (fun r hr => by simp at hr; subst hr; left; omega) (fun r hr => by simp at hr; subst hr; left; omega),
     ⟨hl3.1, fun lv hlv => ⟨(hl3.2 lv hlv).1, fun idx hidx =>
       have h2p : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9)
       ((hl3.2 lv hlv).2 idx hidx).of_memEqOutside hs0m
         (fun r hr => by simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega)
         (fun r hr => by simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega)
         (fun r hr => by simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega)⟩⟩,
     hgd.of_memEqOutside hs0m (fun r hr => by simp at hr; subst hr; right; omega),
     hdpA.of_memEqOutside hs0m (by decide) (by decide) (by simp [ADDR_DP0_A, MEMORY_BYTES]) (fun r hr => by simp at hr; subst hr; left; simp [ADDR_DP0_A]; omega),
     hdpB.of_memEqOutside hs0m (by decide) (by decide) (by simp [ADDR_DP0_B, MEMORY_BYTES]) (fun r hr => by simp at hr; subst hr; left; simp [ADDR_DP0_B]; omega),
     hcum.of_memEqOutside hs0m (fun r hr => by simp at hr; subst hr; left; omega),
     hs0fr⟩
  have hs0pr_all : RegsPreserved hsAllClob s s0 := hs0pr.sgWeaken (by decide)
  -- 2. Layer 0
  unfold signHtAllM
  have hly0 := SimRun.steps_then hstPro
    (hs_one_layer_spec hc eqs layerEq skSeed l3Heap gd carry 0 bgsL bgsR sp192 (by decide) hL3Lt
      hsp192_8 hsp192_Lo hsp192_Hi s0 hs0pc hs0env.ro hs0env.sk hs0env.l3 hs0env.gdM
      hs0env.dpA hs0env.dpB hs0env.cum hs0_2 hs0_20 hs0cur)
  have hbind0 := hly0.bind
    (ideal₂ := fun res0 => do
      match res0 with
      | .exhausted => pure HtSignResult.abort
      | .found none => pure (HtSignResult.retry 0)
      | .found (some (r0, a0, s0n, c0, m0, l0, r0n)) =>
        match ← signHtLayerM skSeed l3Heap gd 1 l0 r0n with
        | .exhausted => pure HtSignResult.abort
        | .found none => pure (HtSignResult.retry 1)
        | .found (some (r1, a1, s1n, c1, m1, l1, r1n)) =>
          match ← signHtLayerM skSeed l3Heap gd 2 l1 r1n with
          | .exhausted => pure HtSignResult.abort
          | .found none => pure (HtSignResult.retry 2)
          | .found (some (r2, a2, s2n, c2, m2, l2, r2n)) =>
            match ← signHtLayerM skSeed l3Heap gd 3 l2 r2n with
            | .exhausted => pure HtSignResult.abort
            | .found none => pure (HtSignResult.retry 3)
            | .found (some (r3, a3, s3n, c3, m3, _, _)) =>
              pure (HtSignResult.ok ([r0, r1, r2, r3], [a0, a1, a2, a3], [s0n, s1n, s2n, s3n],
                c0 ++ c1 ++ c2 ++ c3, m0 ++ m1 ++ m2 ++ m3)))
    (m₂ := 327500000)
    (P₂ := fun _ _ _ t res c2 =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s t ∧ MemEqOutside (htSignRange sp) s t ∧
      (match res with
       | .abort => t.getReg .x10 = 0xfffffffffffffffe#64
       | .retry fl => fl < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 fl
       | .ok (rHts, a0Rems, s1s, htChs, htMks) =>
         t.getReg .x10 = 0xffffffffffffffff#64 ∧ HtSignOkMem t rHts a0Rems s1s htChs htMks) ∧
      c2.steps ≤ 327500000 ∧ c2.cycles ≤ 1273100000)
    (fun s1 res0 _ hP1 _ => by
      obtain ⟨c1', ⟨hs1pr0, hs1m0, hs1match, _, _⟩, _, rfl⟩ := hP1
      have hs1pr_all : RegsPreserved hsAllClob s s1 := hs0pr_all.sgComp (hs1pr0.sgWeaken (by decide))
      have hs1m_ht : MemEqOutside (htSignRange sp) s s1 := hs0m_ht.trans (hs1m0.sgWeaken (hs_layerRange_sub (by decide) hspLo hspHi))
      have hs1env := hsEnv_of_layer (by decide) hsp192_Lo hsp192_Hi hs0env hs1m0
      have hs1_2 : s1.getReg .x2 = sp192 := (hs1pr0 .x2 (by decide)).trans hs0_2
      rcases res0 with _ | (_ | v0)
      · exact (hfinishAbort s1 hs1match.1 hs1_2 hs1match.2 hs1env.fr hs1pr_all hs1m_ht).conseq (by omega)
          (fun _ _ _ ⟨h1, h2, h3, h4, h5, h6⟩ _ => ⟨h1, h2, h3, h4, by omega, by omega⟩)
      · exact (hfinishFail 0 s1 (by decide) hs1match.1 hs1_2 hs1match.2 hs1env.fr hs1pr_all hs1m_ht).conseq (by omega)
          (fun _ _ _ ⟨h1, h2, h3, h4, h5, h6⟩ _ => ⟨h1, h2, h3, h4, by omega, by omega⟩)
      ·
        rcases v0 with ⟨r0, a0, s0n, c0, m0, l0, r0n⟩
        obtain ⟨hs1pc, h0ctrLt, h0ctrM, h0rem0, h0rem8, h0s1M, h0chsM, h0mkM, h0cur⟩ := hs1match
        have ho0 : HsLayerOut s1 0 r0 a0 s0n c0 m0 := ⟨h0ctrLt, h0ctrM, h0rem0, h0rem8, h0s1M, h0chsM, h0mkM⟩
        obtain ⟨s1n, hstN0, hs1npc, hs1n_20, hs1npr, hs1nm⟩ :=
          hs_loop_next_lt3 hc.hs 0 (by decide) s1 hs1pc ((hs1pr0 .x20 (by decide)).trans hs0_20)
        have hs1n_env : HsEnv s s1n skSeed l3Heap gd carry sp192 := hsEnv_of_layer (ly := 0) (by decide) hsp192_Lo hsp192_Hi hs1env (fun a _ => hs1nm a)
        have hs1n_cur : hsCurPair s1n sp192 l0 r0n :=
          let hc := h0cur (by decide)
          ⟨⟨(hs1nm _).trans hc.1.1, (hs1nm _).trans hc.1.2.1, (hs1nm _).trans hc.1.2.2⟩,
           ⟨(hs1nm _).trans hc.2.1, (hs1nm _).trans hc.2.2.1, (hs1nm _).trans hc.2.2.2⟩⟩
        have hs1n_2 : s1n.getReg .x2 = sp192 := (hs1npr .x2 (by simp)).trans hs1_2
        have hs1npr_all : RegsPreserved hsAllClob s s1n := hs1pr_all.sgComp (hs1npr.sgWeaken (by decide))
        have hs1nm_ht : MemEqOutside (htSignRange sp) s s1n := fun a ha => (hs1nm a).trans (hs1m_ht a ha)
        have ho0_n : HsLayerOut s1n 0 r0 a0 s0n c0 m0 :=
          ⟨ho0.ctrLt, (hs1nm _).trans ho0.ctrM, (hs1nm _).trans ho0.rem0, (hs1nm _).trans ho0.rem8,
           ⟨(hs1nm _).trans ho0.s1M.1, (hs1nm _).trans ho0.s1M.2.1, (hs1nm _).trans ho0.s1M.2.2⟩,
           ⟨ho0.chsM.1, fun j hj => ⟨(hs1nm _).trans (ho0.chsM.2 j hj).1, (hs1nm _).trans (ho0.chsM.2 j hj).2.1, (hs1nm _).trans (ho0.chsM.2 j hj).2.2⟩⟩,
           ⟨ho0.mkM.1, fun j hj => ⟨(hs1nm _).trans (ho0.mkM.2 j hj).1, (hs1nm _).trans (ho0.mkM.2 j hj).2.1, (hs1nm _).trans (ho0.mkM.2 j hj).2.2⟩⟩⟩
        -- 3. Layer 1
        have hly1 := SimRun.steps_then hstN0
          (hs_one_layer_spec hc eqs layerEq skSeed l3Heap gd carry 1 l0 r0n sp192 (by decide) hL3Lt
            hsp192_8 hsp192_Lo hsp192_Hi s1n hs1npc hs1n_env.ro hs1n_env.sk hs1n_env.l3 hs1n_env.gdM
            hs1n_env.dpA hs1n_env.dpB hs1n_env.cum hs1n_2 hs1n_20 hs1n_cur)
        have hbind1 := hly1.bind
          (ideal₂ := fun res1 => do
            match res1 with
            | .exhausted => pure HtSignResult.abort
            | .found none => pure (HtSignResult.retry 1)
            | .found (some (r1, a1, s1n', c1, m1, l1, r1n)) =>
              match ← signHtLayerM skSeed l3Heap gd 2 l1 r1n with
              | .exhausted => pure HtSignResult.abort
              | .found none => pure (HtSignResult.retry 2)
              | .found (some (r2, a2, s2n, c2, m2, l2, r2n)) =>
                match ← signHtLayerM skSeed l3Heap gd 3 l2 r2n with
                | .exhausted => pure HtSignResult.abort
                | .found none => pure (HtSignResult.retry 3)
                | .found (some (r3, a3, s3n, c3, m3, _, _)) =>
                  pure (HtSignResult.ok ([r0, r1, r2, r3], [a0, a1, a2, a3], [s0n, s1n', s2n, s3n],
                    c0 ++ c1 ++ c2 ++ c3, m0 ++ m1 ++ m2 ++ m3)))
          (m₂ := 234200000)
          (P₂ := fun _ _ _ t res c3 =>
            t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s t ∧ MemEqOutside (htSignRange sp) s t ∧
            (match res with
             | .abort => t.getReg .x10 = 0xfffffffffffffffe#64
             | .retry fl => fl < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 fl
             | .ok (rHts, a0Rems, s1s, htChs, htMks) =>
               t.getReg .x10 = 0xffffffffffffffff#64 ∧ HtSignOkMem t rHts a0Rems s1s htChs htMks) ∧
            c3.steps ≤ 234200000 ∧ c3.cycles ≤ 930600000)
          (fun s2 res1 _ hP2 _ => by
            obtain ⟨c2', ⟨hs2pr1, hs2m1, hs2match, _, _⟩, _, rfl⟩ := hP2
            have hs2pr_all : RegsPreserved hsAllClob s s2 := hs1npr_all.sgComp (hs2pr1.sgWeaken (by decide))
            have hs2m_ht : MemEqOutside (htSignRange sp) s s2 := hs1nm_ht.trans (hs2m1.sgWeaken (hs_layerRange_sub (by decide) hspLo hspHi))
            have hs2env := hsEnv_of_layer (by decide) hsp192_Lo hsp192_Hi hs1n_env hs2m1
            have hs2_2 : s2.getReg .x2 = sp192 := (hs2pr1 .x2 (by decide)).trans hs1n_2
            rcases res1 with _ | (_ | v1)
            · exact (hfinishAbort s2 hs2match.1 hs2_2 hs2match.2 hs2env.fr hs2pr_all hs2m_ht).conseq (by omega)
                (fun _ _ _ ⟨h1, h2, h3, h4, h5, h6⟩ _ => ⟨h1, h2, h3, h4, by omega, by omega⟩)
            · exact (hfinishFail 1 s2 (by decide) hs2match.1 hs2_2 hs2match.2 hs2env.fr hs2pr_all hs2m_ht).conseq (by omega)
                (fun _ _ _ ⟨h1, h2, h3, h4, h5, h6⟩ _ => ⟨h1, h2, h3, h4, by omega, by omega⟩)
            ·
              rcases v1 with ⟨r1, a1, s1n', c1, m1, l1, r1n⟩
              obtain ⟨hs2pc, h1ctrLt, h1ctrM, h1rem0, h1rem8, h1s1M, h1chsM, h1mkM, h1cur⟩ := hs2match
              have ho0_2 := hsLayerOut_of_layer (by decide) (by decide) hsp192_Lo ho0_n hs2m1
              have ho1_2 : HsLayerOut s2 1 r1 a1 s1n' c1 m1 := ⟨h1ctrLt, h1ctrM, h1rem0, h1rem8, h1s1M, h1chsM, h1mkM⟩
              obtain ⟨s2n, hstN1, hs2npc, hs2n_20, hs2npr, hs2nm⟩ :=
                hs_loop_next_lt3 hc.hs 1 (by decide) s2 hs2pc ((hs2pr1 .x20 (by decide)).trans hs1n_20)
              have hs2n_env : HsEnv s s2n skSeed l3Heap gd carry sp192 := hsEnv_of_layer (ly := 1) (by decide) hsp192_Lo hsp192_Hi hs2env (fun a _ => hs2nm a)
              have hs2n_cur : hsCurPair s2n sp192 l1 r1n :=
                let hc := h1cur (by decide)
                ⟨⟨(hs2nm _).trans hc.1.1, (hs2nm _).trans hc.1.2.1, (hs2nm _).trans hc.1.2.2⟩,
                 ⟨(hs2nm _).trans hc.2.1, (hs2nm _).trans hc.2.2.1, (hs2nm _).trans hc.2.2.2⟩⟩
              have hs2n_2 : s2n.getReg .x2 = sp192 := (hs2npr .x2 (by simp)).trans hs2_2
              have hs2npr_all : RegsPreserved hsAllClob s s2n := hs2pr_all.sgComp (hs2npr.sgWeaken (by decide))
              have hs2nm_ht : MemEqOutside (htSignRange sp) s s2n := fun a ha => (hs2nm a).trans (hs2m_ht a ha)
              have ho0_2n : HsLayerOut s2n 0 r0 a0 s0n c0 m0 := hsLayerOut_of_layer (ly2 := 2) (by decide) (by decide) hsp192_Lo ho0_2 (fun a _ => hs2nm a)
              have ho1_2n : HsLayerOut s2n 1 r1 a1 s1n' c1 m1 := hsLayerOut_of_layer (ly2 := 2) (by decide) (by decide) hsp192_Lo ho1_2 (fun a _ => hs2nm a)
              -- 4. Layer 2
              have hly2 := SimRun.steps_then hstN1
                (hs_one_layer_spec hc eqs layerEq skSeed l3Heap gd carry 2 l1 r1n sp192 (by decide) hL3Lt
                  hsp192_8 hsp192_Lo hsp192_Hi s2n hs2npc hs2n_env.ro hs2n_env.sk hs2n_env.l3 hs2n_env.gdM
                  hs2n_env.dpA hs2n_env.dpB hs2n_env.cum hs2n_2 hs2n_20 hs2n_cur)
              have hbind2 := hly2.bind
                (ideal₂ := fun res2 => do
                  match res2 with
                  | .exhausted => pure HtSignResult.abort
                  | .found none => pure (HtSignResult.retry 2)
                  | .found (some (r2, a2, s2n', c2, m2, l2, r2n)) =>
                    match ← signHtLayerM skSeed l3Heap gd 3 l2 r2n with
                    | .exhausted => pure HtSignResult.abort
                    | .found none => pure (HtSignResult.retry 3)
                    | .found (some (r3, a3, s3n, c3, m3, _, _)) =>
                      pure (HtSignResult.ok ([r0, r1, r2, r3], [a0, a1, a2, a3], [s0n, s1n', s2n', s3n],
                        c0 ++ c1 ++ c2 ++ c3, m0 ++ m1 ++ m2 ++ m3)))
                (m₂ := 173100000)
                (P₂ := fun _ _ _ t res c4 =>
                  t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s t ∧ MemEqOutside (htSignRange sp) s t ∧
                  (match res with
                   | .abort => t.getReg .x10 = 0xfffffffffffffffe#64
                   | .retry fl => fl < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 fl
                   | .ok (rHts, a0Rems, s1s, htChs, htMks) =>
                     t.getReg .x10 = 0xffffffffffffffff#64 ∧ HtSignOkMem t rHts a0Rems s1s htChs htMks) ∧
                  c4.steps ≤ 173100000 ∧ c4.cycles ≤ 658500000)
                (fun s3 res2 _ hP3 _ => by
                  obtain ⟨c3', ⟨hs3pr2, hs3m2, hs3match, _, _⟩, _, rfl⟩ := hP3
                  have hs3pr_all : RegsPreserved hsAllClob s s3 := hs2npr_all.sgComp (hs3pr2.sgWeaken (by decide))
                  have hs3m_ht : MemEqOutside (htSignRange sp) s s3 := hs2nm_ht.trans (hs3m2.sgWeaken (hs_layerRange_sub (by decide) hspLo hspHi))
                  have hs3env := hsEnv_of_layer (by decide) hsp192_Lo hsp192_Hi hs2n_env hs3m2
                  have hs3_2 : s3.getReg .x2 = sp192 := (hs3pr2 .x2 (by decide)).trans hs2n_2
                  rcases res2 with _ | (_ | v2)
                  · exact (hfinishAbort s3 hs3match.1 hs3_2 hs3match.2 hs3env.fr hs3pr_all hs3m_ht).conseq (by omega)
                      (fun _ _ _ ⟨h1, h2, h3, h4, h5, h6⟩ _ => ⟨h1, h2, h3, h4, by omega, by omega⟩)
                  · exact (hfinishFail 2 s3 (by decide) hs3match.1 hs3_2 hs3match.2 hs3env.fr hs3pr_all hs3m_ht).conseq (by omega)
                      (fun _ _ _ ⟨h1, h2, h3, h4, h5, h6⟩ _ => ⟨h1, h2, h3, h4, by omega, by omega⟩)
                  ·
                    rcases v2 with ⟨r2, a2, s2n', c2, m2, l2, r2n⟩
                    obtain ⟨hs3pc, h2ctrLt, h2ctrM, h2rem0, h2rem8, h2s1M, h2chsM, h2mkM, h2cur⟩ := hs3match
                    have ho0_3 := hsLayerOut_of_layer (by decide) (by decide) hsp192_Lo ho0_2n hs3m2
                    have ho1_3 := hsLayerOut_of_layer (by decide) (by decide) hsp192_Lo ho1_2n hs3m2
                    have ho2_3 : HsLayerOut s3 2 r2 a2 s2n' c2 m2 := ⟨h2ctrLt, h2ctrM, h2rem0, h2rem8, h2s1M, h2chsM, h2mkM⟩
                    obtain ⟨s3n, hstN2, hs3npc, hs3n_20, hs3npr, hs3nm⟩ :=
                      hs_loop_next_lt3 hc.hs 2 (by decide) s3 hs3pc ((hs3pr2 .x20 (by decide)).trans hs2n_20)
                    have hs3n_env : HsEnv s s3n skSeed l3Heap gd carry sp192 := hsEnv_of_layer (ly := 2) (by decide) hsp192_Lo hsp192_Hi hs3env (fun a _ => hs3nm a)
                    have hs3n_cur : hsCurPair s3n sp192 l2 r2n :=
                      let hc := h2cur (by decide)
                      ⟨⟨(hs3nm _).trans hc.1.1, (hs3nm _).trans hc.1.2.1, (hs3nm _).trans hc.1.2.2⟩,
                       ⟨(hs3nm _).trans hc.2.1, (hs3nm _).trans hc.2.2.1, (hs3nm _).trans hc.2.2.2⟩⟩
                    have hs3n_2 : s3n.getReg .x2 = sp192 := (hs3npr .x2 (by simp)).trans hs3_2
                    have hs3npr_all : RegsPreserved hsAllClob s s3n := hs3pr_all.sgComp (hs3npr.sgWeaken (by decide))
                    have hs3nm_ht : MemEqOutside (htSignRange sp) s s3n := fun a ha => (hs3nm a).trans (hs3m_ht a ha)
                    have ho0_3n := hsLayerOut_of_layer (ly2 := 3) (by decide) (by decide) hsp192_Lo ho0_3 (fun a _ => hs3nm a)
                    have ho1_3n := hsLayerOut_of_layer (ly2 := 3) (by decide) (by decide) hsp192_Lo ho1_3 (fun a _ => hs3nm a)
                    have ho2_3n := hsLayerOut_of_layer (ly2 := 3) (by decide) (by decide) hsp192_Lo ho2_3 (fun a _ => hs3nm a)
                    -- 5. Layer 3
                    have hly3 := SimRun.steps_then hstN2
                      (hs_one_layer_spec hc eqs layerEq skSeed l3Heap gd carry 3 l2 r2n sp192 (by decide) hL3Lt
                        hsp192_8 hsp192_Lo hsp192_Hi s3n hs3npc hs3n_env.ro hs3n_env.sk hs3n_env.l3 hs3n_env.gdM
                        hs3n_env.dpA hs3n_env.dpB hs3n_env.cum hs3n_2 hs3n_20 hs3n_cur)
                    have hbind3 := hly3.bind
                      (ideal₂ := fun res3 =>
                        match res3 with
                        | .exhausted => pure HtSignResult.abort
                        | .found none => pure (HtSignResult.retry 3)
                        | .found (some (r3, a3, s3n', c3, m3, _, _)) =>
                          pure (HtSignResult.ok ([r0, r1, r2, r3], [a0, a1, a2, a3], [s0n, s1n', s2n', s3n'],
                            c0 ++ c1 ++ c2 ++ c3, m0 ++ m1 ++ m2 ++ m3)))
                      (m₂ := 19)
                      (P₂ := fun _ _ _ t res c5 =>
                        t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s t ∧ MemEqOutside (htSignRange sp) s t ∧
                        (match res with
                         | .abort => t.getReg .x10 = 0xfffffffffffffffe#64
                         | .retry fl => fl < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 fl
                         | .ok (rHts, a0Rems, s1s, htChs, htMks) =>
                           t.getReg .x10 = 0xffffffffffffffff#64 ∧ HtSignOkMem t rHts a0Rems s1s htChs htMks) ∧
                        c5.steps ≤ 19 ∧ c5.cycles ≤ 19)
                      (fun s4 res3 _ hP4 _ => by
                        obtain ⟨c4', ⟨hs4pr3, hs4m3, hs4match, _, _⟩, _, rfl⟩ := hP4
                        have hs4pr_all : RegsPreserved hsAllClob s s4 := hs3npr_all.sgComp (hs4pr3.sgWeaken (by decide))
                        have hs4m_ht : MemEqOutside (htSignRange sp) s s4 := hs3nm_ht.trans (hs4m3.sgWeaken (hs_layerRange_sub (by decide) hspLo hspHi))
                        have hs4env := hsEnv_of_layer (by decide) hsp192_Lo hsp192_Hi hs3n_env hs4m3
                        have hs4_2 : s4.getReg .x2 = sp192 := (hs4pr3 .x2 (by decide)).trans hs3n_2
                        rcases res3 with _ | (_ | v3)
                        · exact (hfinishAbort s4 hs4match.1 hs4_2 hs4match.2 hs4env.fr hs4pr_all hs4m_ht).conseq (by omega)
                            (fun _ _ _ ⟨h1, h2, h3, h4, h5, h6⟩ _ => ⟨h1, h2, h3, h4, by omega, by omega⟩)
                        · exact (hfinishFail 3 s4 (by decide) hs4match.1 hs4_2 hs4match.2 hs4env.fr hs4pr_all hs4m_ht).conseq (by omega)
                            (fun _ _ _ ⟨h1, h2, h3, h4, h5, h6⟩ _ => ⟨h1, h2, h3, h4, by omega, by omega⟩)
                        ·
                          rcases v3 with ⟨r3, a3, s3n', c3, m3, _, _⟩
                          obtain ⟨hs4pc, h3ctrLt, h3ctrM, h3rem0, h3rem8, h3s1M, h3chsM, h3mkM, _⟩ := hs4match
                          have ho0_4 := hsLayerOut_of_layer (by decide) (by decide) hsp192_Lo ho0_3n hs4m3
                          have ho1_4 := hsLayerOut_of_layer (by decide) (by decide) hsp192_Lo ho1_3n hs4m3
                          have ho2_4 := hsLayerOut_of_layer (by decide) (by decide) hsp192_Lo ho2_3n hs4m3
                          have ho3_4 : HsLayerOut s4 3 r3 a3 s3n' c3 m3 := ⟨h3ctrLt, h3ctrM, h3rem0, h3rem8, h3s1M, h3chsM, h3mkM⟩
                          obtain ⟨s4d, hstD, hs4dpc, hs4d10, hs4dpr, hs4dm⟩ :=
                            hs_loop_done_l3 hc.hs s4 hs4pc ((hs4pr3 .x20 (by decide)).trans hs3n_20)
                          have hs4d_fr : hsFrameSaved s s4d sp192 :=
                            hsFrameSaved_of_memEq (by omega) hs4env.fr (show MemEqOutside [] s4 s4d from fun a _ => hs4dm a) (by simp)
                          obtain ⟨t, hstE, htpc, ht10, htpr, htmE⟩ :=
                            hs_epilogue hc.hs sp hsp8 hspLo hspHi s s4d hsp hs4dpc
                              ((hs4dpr .x2 (by simp)).trans hs4_2) hs4d_fr (hs4pr_all.sgComp (hs4dpr.sgWeaken (by decide)))
                          refine (SimRun.of_steps_val (HtSignResult.ok ([r0, r1, r2, r3], [a0, a1, a2, a3], [s0n, s1n', s2n', s3n'],
                            c0 ++ c1 ++ c2 ++ c3, m0 ++ m1 ++ m2 ++ m3)) (hstD.trans hstE)).conseq le_rfl ?_
                          rintro t' _ _ ⟨ht'eq, rfl, rfl⟩ _; rw [ht'eq]
                          have htm4 : ∀ a, t.getMem a = s4.getMem a := fun a => (htmE a).trans (hs4dm a)
                          exact ⟨htpc, htpr, fun a ha => (htm4 a).trans (hs4m_ht a ha),
                            ⟨ht10.trans hs4d10, htSignOkMem_of_memEq (htSignOkMem_of_4 ho0_4 ho1_4 ho2_4 ho3_4) htm4⟩,
                            le_rfl, le_rfl⟩)
                    apply hbind3.conseq (by change 3 + 173000000 + 19 ≤ _; omega)
                    rintro t res c ⟨_, res3, c1, c2, ⟨c1', ⟨_, _, _, hst1, hcyc1⟩, _, rfl⟩, _, ⟨h1, h2, h3, h4, hst2, hcyc2⟩, _, rfl⟩ _
                    change _ ≤ 173000000 at hst1; change _ ≤ 658400000 at hcyc1
                    exact ⟨h1, h2, h3, h4,
                      by dsimp only [ExecCost.add] at *; omega,
                      by dsimp only [ExecCost.add] at *; omega⟩)
              apply hbind2.conseq (by change 3 + 61004000 + 173100000 ≤ _; omega)
              rintro t res c ⟨_, res2, c1, c2, ⟨c1', ⟨_, _, _, hst1, hcyc1⟩, _, rfl⟩, _, ⟨h1, h2, h3, h4, hst2, hcyc2⟩, _, rfl⟩ _
              change _ ≤ 61004000 at hst1; change _ ≤ 272004000 at hcyc1
              exact ⟨h1, h2, h3, h4,
                by dsimp only [ExecCost.add] at *; omega,
                by dsimp only [ExecCost.add] at *; omega⟩)
        apply hbind1.conseq (by change 3 + 93000000 + 234200000 ≤ _; omega)
        rintro t res c ⟨_, res1, c1, c2, ⟨c1', ⟨_, _, _, hst1, hcyc1⟩, _, rfl⟩, _, ⟨h1, h2, h3, h4, hst2, hcyc2⟩, _, rfl⟩ _
        change _ ≤ 93000000 at hst1; change _ ≤ 342400000 at hcyc1
        exact ⟨h1, h2, h3, h4,
          by dsimp only [ExecCost.add] at *; omega,
          by dsimp only [ExecCost.add] at *; omega⟩)
  apply hbind0.conseq (by change 21 + 93000000 + 327500000 ≤ _; omega)
  rintro t res c ⟨_, res0, c1, c2, ⟨c1', ⟨_, _, _, hst1, hcyc1⟩, _, rfl⟩, _, ⟨h1, h2, h3, h4, hst2, hcyc2⟩, _, rfl⟩ _
  change _ ≤ 93000000 at hst1; change _ ≤ 342400000 at hcyc1
  exact ⟨h1, h2, h3, h4,
    by dsimp only [ExecCost.add] at *; omega,
    by dsimp only [ExecCost.add] at *; omega⟩

end ShrincsGolfCandidate.M167_2832.Machine.HtSignProof
