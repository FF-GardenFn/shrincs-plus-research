import ShrincsGolfCandidate.M167_2832.Machine.SgHtSignAuth0
import ShrincsGolfCandidate.M167_2832.Machine.SgHtSignBody

/-!
# `M167_2832` Single HT Layer Signing Specification (`SgHtSignLayer.lean`)

Proves `hs_one_layer_spec` (`21..236` of `CODE_ht_sign`), matching
`Scheme.signHtLayerM skSeed l3Heap gd ly curL curR` for `ly ∈ 0..3`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgHtSignLayer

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
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignGrind
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignAuth0
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignBody

open ShrincsGolfCandidate.M167_2832.Machine.SVLowerSearch

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def hsBrL3 : List (BitVec 32) := (CODE_ht_sign.drop 132).take 2
shrincs_block hsBrL3Sym := symRun {} hsBrL3 0x1000#64 5
private theorem hsIndepBrL3 : allPcIndep hsBrL3 = true := rfl
private theorem hsPresBrL3  : regFilePreserved [.x5] hsBrL3Sym.res.st.regs = true := rfl
private theorem hsMemBrL3   : hsBrL3Sym.res.st.mem = [] := rfl

def hsLayerClob : List Reg :=
  .x8 :: .x9 :: .x18 :: .x19 :: .x21 :: .x22 :: .x23 :: .x24 :: .x25 :: .x26 :: .x27 :: callerClob

def hsLayerRange (ly : Nat) (sp192 : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1060),
   (0x1070 + 8 * ly, 0x1070 + 8 * ly + 8),
   (0x10a0 + 16 * ly, 0x10b0 + 16 * ly),
   (0x1260, 0x1318),
   (0x1360, 0x1378),
   (0x1600, 0x1780),
   (0x2000 + 32 * (1 + ly), 0x2000 + 32 * (1 + ly) + 24),
   (0x2000 + 32 * htChainNarrOff ly, 0x2000 + 32 * (htChainNarrOff ly + htL ly - 1)),
   (0x2000 + 32 * htMerkleNarrOff ly, 0x2000 + 32 * (htMerkleNarrOff ly + hsLayerMerkleLen ly)),
   (0x5c600, 0x5cac0),
   (sp192.toNat - 768, sp192.toNat),
   (sp192.toNat + 104, sp192.toNat + 168)]

def hsLayerStepBound (ly : Nat) : Nat :=
  match ly with | 0 | 1 => 93000000 | 2 => 61004000 | _ => 173000000

def hsLayerCycBound (ly : Nat) : Nat :=
  match ly with | 0 | 1 => 342400000 | 2 => 272004000 | _ => 658400000

private theorem hsl_m0  (ly : Nat) (sp192 : Word) : (0x1000, 0x1060) ∈ hsLayerRange ly sp192 := List.mem_cons_self ..
private theorem hsl_m1  (ly : Nat) (sp192 : Word) : (0x1070 + 8 * ly, 0x1070 + 8 * ly + 8) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_self ..)
private theorem hsl_m2  (ly : Nat) (sp192 : Word) : (0x10a0 + 16 * ly, 0x10b0 + 16 * ly) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
private theorem hsl_m3  (ly : Nat) (sp192 : Word) : (0x1260, 0x1318) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
private theorem hsl_m4  (ly : Nat) (sp192 : Word) : (0x1360, 0x1378) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
private theorem hsl_m5  (ly : Nat) (sp192 : Word) : (0x1600, 0x1780) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
private theorem hsl_m6  (ly : Nat) (sp192 : Word) : (0x2000 + 32 * (1 + ly), 0x2000 + 32 * (1 + ly) + 24) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
private theorem hsl_m7  (ly : Nat) (sp192 : Word) : (0x2000 + 32 * htChainNarrOff ly, 0x2000 + 32 * (htChainNarrOff ly + htL ly - 1)) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
private theorem hsl_m8  (ly : Nat) (sp192 : Word) : (0x2000 + 32 * htMerkleNarrOff ly, 0x2000 + 32 * (htMerkleNarrOff ly + hsLayerMerkleLen ly)) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))
private theorem hsl_m9  (ly : Nat) (sp192 : Word) : (0x5c600, 0x5cac0) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))
private theorem hsl_m10 (ly : Nat) (sp192 : Word) : (sp192.toNat - 768, sp192.toNat) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))
private theorem hsl_m11 (ly : Nat) (sp192 : Word) : (sp192.toNat + 104, sp192.toNat + 168) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))))

private theorem hw_body_layer (ly : Nat) (sp192 : Word) :
    ∀ r ∈ hsBodyRange ly sp192, ∃ r' ∈ hsLayerRange ly sp192, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
  intro r hr
  simp only [hsBodyRange, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, hsl_m0 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m5 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m6 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m7 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m8 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m9 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m10 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m11 ly sp192, le_rfl, by omega⟩

private theorem hw_prep_layer (ly : Nat) (sp192 : Word) :
    ∀ r ∈ hsAuth0PrepRange ly sp192, ∃ r' ∈ hsLayerRange ly sp192, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
  intro r hr; simp only [hsAuth0PrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, hsl_m0 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m2 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m4 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m5 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m10 ly sp192, by omega, le_rfl⟩
  · exact ⟨_, hsl_m11 ly sp192, by omega, le_rfl⟩

private theorem hw_grind_layer (ly : Nat) (sp192 : Word) :
    ∀ r ∈ hsGrindMemRange, ∃ r' ∈ hsLayerRange ly sp192, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
  intro r hr; simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact ⟨_, hsl_m0 ly sp192, by omega, by omega⟩

private theorem hw_hit_layer (ly : Nat) (sp192 : Word) :
    ∀ r ∈ [(sp192.toNat - 112, sp192.toNat), (0x1070 + 8 * ly, 0x1070 + 8 * ly + 8), (0x1260, 0x1318)],
      ∃ r' ∈ hsLayerRange ly sp192, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨_, hsl_m10 ly sp192, by omega, le_rfl⟩
  · exact ⟨_, hsl_m1 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m3 ly sp192, le_rfl, le_rfl⟩

def finishCounter (ctr rem : Nat) : PadResult BodyOut → PadResult (Option HtOut)
  | .exhausted => .exhausted
  | .found (s1,chs,auth,l,r) => .found (some (ctr,rem,s1,chs,auth,l,r))

/-- One monadic unfolding at the interface with the scheme. DEF's lower
builder collects a postorder list; lowerBodyM observes just the right walk. -/
def rowLayerM (seed : BitVec 128) (hp : L3Heap) (gd : GoodDigest)
    (ly : Nat) (curL curR : Node) : OracleComp HashSpec (PadResult (Option HtOut)) := do
  let tree := htTree ly gd.posNat
  let lf := gd.htLeafAt ly
  let auth0 ← if ly=3 then pure (hp.auth0 lf) else do
    let (raw,_) ← htLeafM seed ly tree (lf ^^^ 1) none
    pure (merkleNodeOf raw)
  let (rem,target) := auth0Strip ly auth0
  let found ← searchLoop (fun ctr => wireHWots ly tree lf ctr curL curR)
    (decodeHWotsTarget ly target) (htMaxCtr ly) 0
  match found with
  | none => pure (.found none)
  | some (ctr,ds) =>
    if ly<3 then finishCounter ctr rem <$> lowerBodyM seed ly tree lf ds auth0
    else do
      let chs ← htLeafSkipM seed 3 0 lf ds
      let (s1,rest) := splitStep1Chain 3 ds chs
      pure (.found (some (ctr,rem,s1,rest,hp.authMid lf,0,0)))

/-- Explicit ideal-side dependency; no register, memory or simulation premise. -/
structure LayerEquation : Prop where
  capture : HtTreeSignProof.CaptureEquation
  layer : ∀ seed hp gd ly l r, ly < 4 → signHtLayerM seed hp gd ly l r = rowLayerM seed hp gd ly l r

attribute [local irreducible] htLeafM searchLoop lowerBodyM htLeafSkipM signHtLayerM

/-- Factor the conditional sibling read out of the continuation, as required by
    `SimRun.bind`. Both the leaf computation and the continuation are variables. -/
private theorem bind_auth0_choice {α : Type} (top : Prop) [Decidable top] (cached : Node)
    (leaf : OracleComp HashSpec (BitVec 256 × List Node)) (k : Node → OracleComp HashSpec α) :
    (do
      let auth0 ← if top then pure cached else do
        let (raw, _) ← leaf
        pure (merkleNodeOf raw)
      k auth0) =
    ((if top then pure cached else do
        let (raw, _) ← leaf
        pure (merkleNodeOf raw)) >>= k) := by
  by_cases h : top
  · simp only [if_pos h, pure_bind]
  · simp only [if_neg h, bind_assoc, pure_bind] <;>
      apply congrArg (Bind.bind leaf) <;> funext ⟨raw, mids⟩ <;> simp only [pure_bind]

theorem hs_one_layer_spec {image : Image} (hc : HtSignCode image)
    (eqs : PadEquations) (layerEq : LayerEquation)
    (skSeed : BitVec 128) (l3Heap : L3Heap) (gd : GoodDigest) (carry : Word)
    (ly : Nat) (curL curR : Node) (sp192 : Word)
    (hly : ly < 4)
    (hL3Lt : ∀ j < 512, ((l3Heap.level 0).getD j 0).toNat < 2 ^ 128)
    (hsp8 : sp192.toNat % 8 = 0) (hspLo : 0x100000 + 768 ≤ sp192.toNat) (hspHi : sp192.toNat + 192 ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x54#64)
    (hro : RodataAt s) (hsk : SkSeedInMem s skSeed) (hl3 : L3HeapInMem s l3Heap)
    (hgd : DecodedHMsgAt s gd carry)
    (hdpA : Dp0TableAt s ADDR_DP0_A 11 43 418) (hdpB : Dp0TableAt s ADDR_DP0_B 11 53 471)
    (hcum : CumATableAt s)
    (hsp : s.getReg .x2 = sp192) (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (hcur : hsCurPair s sp192 curL curR) :
    SimRun image s (signHtLayerM skSeed l3Heap gd ly curL curR) (hsLayerStepBound ly)
      (fun t res c =>
        RegsPreserved hsLayerClob s t ∧
        MemEqOutside (hsLayerRange ly sp192) s t ∧
        (match res with
         | .exhausted => t.pc = 0x30c8#64 ∧ t.getReg .x10 = 0xfffffffffffffffe#64
         | .found none => t.pc = SG_PC_ht_sign + 0x3c4#64 ∧ t.getReg .x10 = BitVec.ofNat 64 ly
         | .found (some (ctr, a0Rem, s1Nd, restChs, midAuth, nextL, nextR)) =>
           t.pc = SG_PC_ht_sign + 0x3b4#64 ∧
           ctr < htMaxCtr ly ∧
           t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) = BitVec.ofNat 64 ctr ∧
           t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem % 2 ^ 64) ∧
           t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem / 2 ^ 64) ∧
           NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) s1Nd ∧
           NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 1) restChs ∧
           NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) midAuth ∧
           (ly < 3 → hsCurPair t sp192 nextL nextR)) ∧
        c.steps ≤ hsLayerStepBound ly ∧
        c.cycles ≤ hsLayerCycBound ly) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_ht_sign
  set tree := htTree ly gd.posNat
  set lf := gd.htLeafAt ly
  have hlfLt : lf < htN ly := gd_htLeafAt_lt gd hly
  have hN_le : htN ly ≤ 992 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hlf1024 : lf < 1024 := by omega
  have hmaxPos : 0 < htMaxCtr ly := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hlyBnd : 26500 + (2 + htMaxCtr ly * 52 + (50022 + hsBodyStepBound ly)) ≤ hsLayerStepBound ly ∧
      186000 + (2 + htMaxCtr ly * (68 + ORACLE_QUERY_RISCV_CYCLES) + (50022 + hsBodyCycBound ly)) ≤ hsLayerCycBound ly := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hw_prep := hw_prep_layer ly sp192
  have hw_grind := hw_grind_layer ly sp192
  have hw_hit := hw_hit_layer ly sp192
  have hprep := hs_auth0_prep_spec hc skSeed l3Heap gd carry ly curL curR sp192 hly hL3Lt
    hsp8 (by omega) hspHi s hpc hro hsk hl3 hgd hsp h20 hcur.1 hcur.2
  let afterAuth0 (auth0 : Node) : OracleComp HashSpec (PadResult (Option HtOut)) := do
    let (a0Rem, targetT) := auth0Strip ly auth0
    let found ← searchLoop (fun ctr => wireHWots ly tree lf ctr curL curR) (decodeHWotsTarget ly targetT) (htMaxCtr ly) 0
    match found with
    | none => pure (.found none)
    | some (ctr, wdigs) =>
      if ly < 3 then finishCounter ctr a0Rem <$> lowerBodyM skSeed ly tree lf wdigs auth0
      else do
        let layerChs ← htLeafSkipM skSeed 3 0 lf wdigs
        let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
        pure (PadResult.found (some (ctr, a0Rem, s1Nd, restChs, l3Heap.authMid lf, 0, 0)))
  have hbind1 := hprep.bind
    (ideal₂ := afterAuth0)
    (m₂ := 2 + htMaxCtr ly * 52 + (50022 + hsBodyStepBound ly))
    (P₂ := fun _ _ _ t res c2 =>
      RegsPreserved hsLayerClob s t ∧
      MemEqOutside (hsLayerRange ly sp192) s t ∧
      (match res with
       | .exhausted => t.pc = 0x30c8#64 ∧ t.getReg .x10 = 0xfffffffffffffffe#64
       | .found none => t.pc = base + 0x3c4#64 ∧ t.getReg .x10 = BitVec.ofNat 64 ly
       | .found (some (ctr, a0Rem, s1Nd, restChs, midAuth, nextL, nextR)) =>
         t.pc = base + 0x3b4#64 ∧ ctr < htMaxCtr ly ∧
         t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) = BitVec.ofNat 64 ctr ∧
         t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem % 2 ^ 64) ∧
         t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem / 2 ^ 64) ∧
         NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) s1Nd ∧
         NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 1) restChs ∧
         NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) midAuth ∧
         (ly < 3 → hsCurPair t sp192 nextL nextR)) ∧
      c2.steps ≤ 2 + htMaxCtr ly * 52 + (50022 + hsBodyStepBound ly) ∧
      c2.cycles ≤ 2 + htMaxCtr ly * (68 + ORACLE_QUERY_RISCV_CYCLES) + (50022 + hsBodyCycBound ly))
    (fun s1 auth0 _ hP1 _ => by
      dsimp only [afterAuth0]
      obtain ⟨hs1pc, _, hs1_8, hs1_9, hs1_18, hs1_19, hs1_21, hs1_22, hs1_23, hs1_24, hs1_25, hs1_26, hs1_27,
        hs1pr, hs1m, hs1Auth0, hs1Cr0, hs1Cr8, hs1Tail, hs1m152, hs1m160, _, _⟩ := hP1
      set a0Rem := (auth0Strip ly auth0).1
      set targetT := (auth0Strip ly auth0).2
      have htgtLt : targetT < htCarryT ly := auth0Strip_carry_lt ly auth0
      have hs1ro : RodataAt s1 := hro.of_memEqOutside hs1m (fun r hr => by
        simp only [hsAuth0PrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      have hs1_2 : s1.getReg .x2 = sp192 := (hs1pr .x2 (by decide)).trans hsp
      have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 ly := (hs1pr .x20 (by decide)).trans h20
      have hgr := hs_grind_loop_spec hc ly tree lf targetT curL curR sp192 hly hlf1024 htgtLt
        hsp8 (by omega) hspHi (htMaxCtr ly) 0 (by omega) s1 (by rw [if_neg (by omega)]; exact hs1pc)
        hs1ro hs1Tail hs1_2 hs1_8 hs1_9 hs1_18 hs1_19 hs1_20 hs1_27 hs1m152 hs1m160
      have hbind2 := hgr.bind
        (ideal₂ := fun found =>
          match found with
          | none => pure (.found none)
          | some (ctr, wdigs) =>
            if ly < 3 then finishCounter ctr a0Rem <$> lowerBodyM skSeed ly tree lf wdigs auth0
            else do
              let layerChs ← htLeafSkipM skSeed 3 0 lf wdigs
              let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
              pure (PadResult.found (some (ctr, a0Rem, s1Nd, restChs, l3Heap.authMid lf, 0, 0))))
        (m₂ := 50022 + hsBodyStepBound ly)
        (P₂ := fun _ _ _ t res c3 =>
          RegsPreserved hsLayerClob s t ∧
          MemEqOutside (hsLayerRange ly sp192) s t ∧
          (match res with
           | .exhausted => t.pc = 0x30c8#64 ∧ t.getReg .x10 = 0xfffffffffffffffe#64
           | .found none => t.pc = base + 0x3c4#64 ∧ t.getReg .x10 = BitVec.ofNat 64 ly
           | .found (some (ctr, a0Rem', s1Nd, restChs, midAuth, nextL, nextR)) =>
             t.pc = base + 0x3b4#64 ∧ ctr < htMaxCtr ly ∧
             t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) = BitVec.ofNat 64 ctr ∧
             t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem' % 2 ^ 64) ∧
             t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem' / 2 ^ 64) ∧
             NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) s1Nd ∧
             NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 1) restChs ∧
             NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) midAuth ∧
             (ly < 3 → hsCurPair t sp192 nextL nextR)) ∧
          c3.steps ≤ 50022 + hsBodyStepBound ly ∧
          c3.cycles ≤ 50022 + hsBodyCycBound ly)
        (fun s2 found _ hP2 _ => by
          obtain ⟨hs2pr1, hs2m1, hs2match, _, _⟩ := hP2
          have hs2pr_s : RegsPreserved hsLayerClob s s2 :=
            (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
          have hs2m_s : MemEqOutside (hsLayerRange ly sp192) s s2 :=
            (hs1m.sgWeaken hw_prep).trans (hs2m1.sgWeaken hw_grind)
          cases found with
          | none =>
            obtain ⟨hs2pc, hs2_10⟩ := hs2match
            refine (SimRun.of_steps_val (PadResult.found (none : Option HtOut)) (Steps.refl s2)).conseq (by omega) ?_
            rintro t' _ _ ⟨ht'eq, rfl, rfl⟩ _; rw [ht'eq]
            exact ⟨hs2pr_s, hs2m_s, ⟨hs2pc, hs2_10⟩, by dsimp only; omega, by dsimp only; omega⟩
          | some fw =>
            rcases fw with ⟨ctr, wdigs⟩
            obtain ⟨hs2pc, hctrLt, hs2_18, rk, hrk, hwdEq, hs2_11, hs2_12⟩ := hs2match
            have hs2m_all : MemEqOutside (hsAuth0PrepRange ly sp192) s s2 :=
              hs1m.trans (hs2m1.sgWeaken (fun r hr => by
                simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl <;> exact ⟨(0x1000, 0x1060), by simp [hsAuth0PrepRange], by omega, by omega⟩))
            have hs2ro : RodataAt s2 := hro.of_memEqOutside hs2m_all (fun r hr => by
              simp only [hsAuth0PrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
            have hs2dpA : Dp0TableAt s2 ADDR_DP0_A 11 43 418 := hdpA.of_memEqOutside hs2m_all (by decide) (by decide) (by simp [ADDR_DP0_A, MEMORY_BYTES]) (fun r hr => by
              simp only [hsAuth0PrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_DP0_A]; try omega))
            have hs2dpB : Dp0TableAt s2 ADDR_DP0_B 11 53 471 := hdpB.of_memEqOutside hs2m_all (by decide) (by decide) (by simp [ADDR_DP0_B, MEMORY_BYTES]) (fun r hr => by
              simp only [hsAuth0PrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_DP0_B]; try omega))
            have hs2cum : CumATableAt s2 := hcum.of_memEqOutside hs2m_all (fun r hr => by
              simp only [hsAuth0PrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
            obtain ⟨stH, cycH, s3, hstH, hstHLe, hcycHLe, hs3pc, hs3pr2, hs3m2, hs3Ctr, hs3Digs, hs3S1i⟩ :=
              hs_grind_hit_spec hc ly ctr rk sp192 hly hrk hsp8 (by omega) (by omega) s2 hs2pc
                hs2ro hs2dpA hs2dpB hs2cum ((hs2pr1 .x2 (by decide)).trans hs1_2) hs2_11 hs2_12 hs2_18
                ((hs2pr1 .x20 (by decide)).trans hs1_20)
            rw [hwdEq] at hs3Digs hs3S1i
            have hstBr := symRun_reloc hsBrL3Sym hsIndepBrL3 (CodeAt.sub hc.hs 132 2 (by decide)) s3 hs3pc (by trivial)
            set s4 := hsBrL3Sym.res.st.toState s3 (hsBrL3Sym.res.pc.eval s3 + ((base + 0x210#64) - 0x1000#64))
            have hs4pr3 : RegsPreserved [.x5] s3 s4 := regsPreserved_of_sym hsPresBrL3 s3 _
            have hs4m3 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil hsMemBrL3 s3 _
            have hs4_r2 : ∀ r, r ∉ callerClob → s4.getReg r = s2.getReg r := fun r hr => by
              have h5 : r ≠ .x5 := fun h => hr (h ▸ by decide)
              rw [hs4pr3 r (by simp [h5]), hs3pr2 r hr]
            have hs4_r1 : ∀ r, r ∉ hsGrindClob → s4.getReg r = s1.getReg r := fun r hr => by
              have hcc : r ∉ callerClob := by revert hr; cases r <;> decide
              rw [hs4_r2 r hcc, hs2pr1 r hr]
            have hs4pr_s : RegsPreserved hsLayerClob s s4 :=
              hs2pr_s.sgComp (fun r hr => hs4_r2 r (by revert hr; cases r <;> decide))
            have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 ly := (hs4_r1 .x20 (by decide)).trans hs1_20
            have hs4m_s2 : MemEqOutside [(sp192.toNat - 112, sp192.toNat), (0x1070 + 8 * ly, 0x1070 + 8 * ly + 8), (0x1260, 0x1318)] s2 s4 :=
              fun a ha => (hs4m3 a).trans (hs3m2 a ha)
            have hs4m_s : MemEqOutside (hsLayerRange ly sp192) s s4 := hs2m_s.trans (hs4m_s2.sgWeaken hw_hit)
            have hs4ro : RodataAt s4 := hs2ro.of_memEqOutside hs4m_s2 (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)
            have hs4sk : SkSeedInMem s4 skSeed :=
              (hsk.of_memEqOutside hs2m_all (fun r hr => by simp only [hsAuth0PrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
                (fun r hr => by simp only [hsAuth0PrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)).of_memEqOutside hs4m_s2
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)
            have hs4digs : WotsDigsInMem s4 wdigs (htL ly) := fun c hc' => (hs4m3 _).trans (hs3Digs c hc')
            have hs4s1i : s4.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly wdigs) := (hs4m3 _).trans hs3S1i
            have hs4ctr : s4.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) = BitVec.ofNat 64 ctr := (hs4m3 _).trans hs3Ctr
            have hctrN : (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)).toNat = 0x1070 + 8 * ly := by
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CTRS]; omega
            have hcr0N : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)).toNat = 0x10a0 + 16 * ly := by
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega
            have hcr8N : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64).toNat = 0x10a8 + 16 * ly := by
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega
            have hs4cr : s4.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem % 2 ^ 64) ∧
                s4.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem / 2 ^ 64) := by
              have hdisj : ∀ a : Nat, a = 0x10a0 + 16 * ly ∨ a = 0x10a8 + 16 * ly →
                  (∀ r ∈ hsGrindMemRange, a < r.1 ∨ r.2 ≤ a) ∧
                  (∀ r ∈ [(sp192.toNat - 112, sp192.toNat), (0x1070 + 8 * ly, 0x1070 + 8 * ly + 8), (0x1260, 0x1318)], a < r.1 ∨ r.2 ≤ a) := by
                intro a ha; constructor
                · intro r hr; simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
                · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega
              exact ⟨(hs4m_s2 _ (by rw [hcr0N]; exact (hdisj _ (Or.inl rfl)).2)).trans ((hs2m1 _ (by rw [hcr0N]; exact (hdisj _ (Or.inl rfl)).1)).trans hs1Cr0),
                     (hs4m_s2 _ (by rw [hcr8N]; exact (hdisj _ (Or.inr rfl)).2)).trans ((hs2m1 _ (by rw [hcr8N]; exact (hdisj _ (Or.inr rfl)).1)).trans hs1Cr8)⟩
            have hdigB : ∀ c < htL ly, wotsNat wdigs c ≤ htW ly - 1 := by
              intro c hc'
              have hv := unrankWots_validX hrk; rw [hwdEq] at hv
              have hc22 : c < 22 := lt_of_lt_of_le hc' (htL_le_22 ly)
              have hlt := hv.1.1 ⟨c, hc22⟩
              unfold wotsNat; simp only [hc22, ↓reduceDIte]; omega
            have hbodyDisj : ∀ a : Nat, 0x1060 ≤ a → a < 0x1600 →
                ∀ r ∈ hsBodyRange ly sp192, a < r.1 ∨ r.2 ≤ a := fun a ha1 ha2 r hr => by
              simp only [hsBodyRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            dsimp only
            by_cases hly3 : ly < 3
            · rw [if_pos hly3]
              have hne3 : BitVec.ofNat 64 ly ≠ 3#64 := by
                intro h; have := congrArg BitVec.toNat h
                rw [bv_ofNat_toNat_of_lt (by omega), show (3#64 : Word).toNat = 3 from rfl] at this; omega
              have hs4pc : s4.pc = base + 0x218#64 := by
                rw [SymState.toState_pc]; dsimp only [hsBrL3Sym.res]
                rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs3pr2 .x20 (by decide), hs2pr1 .x20 (by decide), hs1_20]; simp [hne3])]
                dsimp only [E.eval]; exact bv_reloc_off base 0x210#64 0x1008#64 0x218#64 (by decide)
              have hs4a0 : NodeAt s4 ADDR_AUTH0 auth0 :=
                (hs1Auth0.of_memEqOutside hs2m1
                  (fun r hr => by simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (right; simp [ADDR_AUTH0]; try omega))
                  (fun r hr => by simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (right; simp [ADDR_AUTH0]; try omega))
                  (fun r hr => by simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (right; simp [ADDR_AUTH0]; try omega))).of_memEqOutside hs4m_s2
                  (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (simp [ADDR_AUTH0]; try omega))
                  (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (simp [ADDR_AUTH0]; try omega))
                  (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (simp [ADDR_AUTH0]; try omega))
              have hbody := SimRun.steps_then (hstH.trans hstBr)
                (hs_body_l012_spec hc eqs layerEq.capture skSeed ly tree lf wdigs auth0 sp192 hly3 hlfLt hdigB
                  hsp8 hspLo hspHi s4 hs4pc hs4ro hs4sk hs4digs hs4s1i hs4a0
                  ((hs4_r1 .x2 (by decide)).trans hs1_2) hs4_20
                  ((hs4_r1 .x21 (by decide)).trans hs1_21) ((hs4_r1 .x22 (by decide)).trans hs1_22)
                  ((hs4_r1 .x23 (by decide)).trans hs1_23) ((hs4_r1 .x24 (by decide)).trans hs1_24)
                  ((hs4_r1 .x25 (by decide)).trans hs1_25) ((hs4_r1 .x26 (by decide)).trans hs1_26)
                  ((hs4_r1 .x27 (by decide)).trans hs1_27))
              apply (SimRun.map (finishCounter ctr a0Rem) hbody).conseq (by dsimp only [hsBrL3Sym.res]; omega)
              rintro t' _ c ⟨bodyOut, ⟨c', ⟨htpr4, htm4, bodyOK, hst1, hcyc1⟩, _, rfl⟩, rfl⟩ _
              have rp := hs4pr_s.sgComp (htpr4.sgWeaken (by decide) : RegsPreserved hsLayerClob s4 t')
              have mp := hs4m_s.trans (htm4.sgWeaken (hw_body_layer ly sp192))
              cases bodyOut with
              | exhausted =>
                exact ⟨rp,mp,bodyOK,by dsimp only [ExecCost.add,hsBrL3Sym.res]; omega,
                    by dsimp only [ExecCost.add,hsBrL3Sym.res]; omega⟩
              | found v =>
                rcases v with ⟨s1,rest,auth,l,r⟩
                obtain ⟨htpc, htS1, htChs, htMk, htCur⟩ := bodyOK
                exact ⟨hs4pr_s.sgComp (htpr4.sgWeaken (by decide)),
                  hs4m_s.trans (htm4.sgWeaken (hw_body_layer ly sp192)),
                  ⟨htpc, hctrLt,
                   (htm4 _ (by rw [hctrN]; exact hbodyDisj _ (by omega) (by omega))).trans hs4ctr,
                   (htm4 _ (by rw [hcr0N]; exact hbodyDisj _ (by omega) (by omega))).trans hs4cr.1,
                   (htm4 _ (by rw [hcr8N]; exact hbodyDisj _ (by omega) (by omega))).trans hs4cr.2,
                   htS1, htChs, htMk, fun _ => htCur⟩,
                  by dsimp only [ExecCost.add, ExecCost.zero, hsBrL3Sym.res] at *; omega,
                  by dsimp only [ExecCost.add, ExecCost.zero, hsBrL3Sym.res] at *; omega⟩
            · have hlyEq3 : ly = 3 := by omega
              subst hlyEq3
              rw [if_neg hly3]
              have hs4pc : s4.pc = base + 0x2dc#64 := by
                rw [SymState.toState_pc]; dsimp only [hsBrL3Sym.res]
                rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs3pr2 .x20 (by decide), hs2pr1 .x20 (by decide), hs1_20]; decide)]
                dsimp only [E.eval]; exact bv_reloc_off base 0x210#64 0x10cc#64 0x2dc#64 (by decide)
              have hs4l3 : L3HeapInMem s4 l3Heap := ⟨hl3.1, fun lv hlv => ⟨(hl3.2 lv hlv).1, fun idx hidx =>
                have h2p : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9)
                have hml3 : hsLayerMerkleLen 3 = 7 := rfl
                ((hl3.2 lv hlv).2 idx hidx).of_memEqOutside hs4m_s
                  (fun r hr => by simp only [hsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP, htChainNarrOff, htMerkleNarrOff, hml3, htL]; omega))
                  (fun r hr => by simp only [hsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP, htChainNarrOff, htMerkleNarrOff, hml3, htL]; omega))
                  (fun r hr => by simp only [hsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP, htChainNarrOff, htMerkleNarrOff, hml3, htL]; omega))⟩⟩
              have hlf512 : lf < 512 := lt_trans hlfLt (by decide)
              have hbody := SimRun.steps_then (hstH.trans hstBr)
                (hs_body_l3_spec hc skSeed l3Heap lf wdigs sp192 hlf512 hdigB hsp8 hspLo hspHi s4 hs4pc
                  hs4ro hs4sk hs4l3 hs4digs hs4s1i ((hs4_r1 .x2 (by decide)).trans hs1_2) hs4_20
                  ((hs4_r1 .x22 (by decide)).trans hs1_22) ((hs4_r1 .x25 (by decide)).trans hs1_25)
                  ((hs4_r1 .x27 (by decide)).trans hs1_27))
              have hrew : (do
                  let layerChs ← htLeafSkipM skSeed 3 0 lf wdigs
                  let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
                  pure (PadResult.found (some (ctr, a0Rem, s1Nd, restChs, l3Heap.authMid lf, (0 : Node), (0 : Node))))) =
                ((do
                  let layerChs ← htLeafSkipM skSeed 3 0 lf wdigs
                  let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
                  pure (s1Nd, restChs, l3Heap.authMid lf, (0 : Node), (0 : Node))) >>= fun p =>
                  pure (PadResult.found (some (ctr, a0Rem, p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2)))) := by
                simp only [bind_assoc, pure_bind]
              rw [hrew]
              have hmb := hbody.bind
                (ideal₂ := fun p => pure (PadResult.found (some (ctr, a0Rem, p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2))))
                (m₂ := 0)
                (P₂ := fun t _ _ t' res c' => t' = t ∧ res = _ ∧ c' = ExecCost.zero)
                (fun t p _ _ _ => (SimRun.of_steps_val _ (Steps.refl t)).conseq le_rfl
                  (fun _ _ _ ⟨ht', hres, hc'⟩ _ => ⟨ht', hres, hc'⟩))
              apply hmb.conseq (by dsimp only [hsBrL3Sym.res]; omega)
              rintro t' res c ⟨t, p, c1, c2, ⟨c1', ⟨htpc, htpr4, htm4, htS1, htChs, htMk, hst1, hcyc1⟩, _, rfl⟩, _,
                ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
              exact ⟨hs4pr_s.sgComp (htpr4.sgWeaken (by decide)),
                hs4m_s.trans (htm4.sgWeaken (hw_body_layer 3 sp192)),
                ⟨htpc, hctrLt,
                 (htm4 _ (by rw [hctrN]; exact hbodyDisj _ (by omega) (by omega))).trans hs4ctr,
                 (htm4 _ (by rw [hcr0N]; exact hbodyDisj _ (by omega) (by omega))).trans hs4cr.1,
                 (htm4 _ (by rw [hcr8N]; exact hbodyDisj _ (by omega) (by omega))).trans hs4cr.2,
                 htS1, htChs, htMk, fun h => by omega⟩,
                by dsimp only [ExecCost.add, ExecCost.zero, hsBrL3Sym.res] at *; omega,
                by dsimp only [ExecCost.add, ExecCost.zero, hsBrL3Sym.res] at *; omega⟩)
      apply hbind2.conseq (by omega)
      rintro t res c ⟨_, found, c1, c2, ⟨_, _, _, hst1, hcyc1⟩, _, ⟨htpr, htm, htmatch, hst2, hcyc2⟩, _, rfl⟩ _
      exact ⟨htpr, htm, htmatch,
        by dsimp only [ExecCost.add] at *; omega,
        by dsimp only [ExecCost.add] at *; omega⟩)
  have hrow : rowLayerM skSeed l3Heap gd ly curL curR = _ :=
    bind_auth0_choice (ly = 3) (l3Heap.auth0 lf) (htLeafM skSeed ly tree (lf ^^^ 1) none) afterAuth0
  rw [layerEq.layer _ _ _ _ _ _ hly, hrow]
  refine hbind1.conseq hlyBnd.1 ?_
  rintro t res c ⟨_, auth0, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hst1, hcyc1⟩, _,
    ⟨htpr, htm, htmatch, hst2, hcyc2⟩, _, rfl⟩ _
  exact ⟨htpr, htm, htmatch,
    (Nat.add_le_add hst1 hst2).trans hlyBnd.1,
    (Nat.add_le_add hcyc1 hcyc2).trans hlyBnd.2⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgHtSignLayer
