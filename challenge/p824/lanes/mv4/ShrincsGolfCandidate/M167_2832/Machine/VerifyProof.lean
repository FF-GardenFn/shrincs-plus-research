-- Adapted from the live verifier and the Apache-2.0 pilot verification proofs.
import ShrincsGolfCandidate.M167_2832.Machine.VfStartStages
import ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyProof
import ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyProof
import ShrincsGolfCandidate.M167_2832.Machine.SVExpand
import ShrincsGolfCandidate.M167_2832.SchemeCounts

/-! Compact verification: expand and check the Wide opening, hash the message, run BGS,
    then verify four layers with the saved message carry. The top comparison precedes the
    final root query. Exact calls and blocks follow from the composed lockstep simulation. -/

namespace ShrincsGolfCandidate.M167_2832.Machine.VerifyProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SVVerifyCode
open ShrincsGolfCandidate.M167_2832.Machine.SVRestore
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfCheckHMsgProof
open ShrincsGolfCandidate.M167_2832.Machine.VfDecodeHMsgProof
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigProof
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyProof
open ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyProof
open ShrincsGolfCandidate.M167_2832.Machine.VfStartStages


set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Ideal Decomposition Lemmas (Kernel-Light) -/

private def postHMsgIdeal (pk : PublicKey) (p : ParsedSig) (hAns : BitVec 256) :
    OracleComp HashSpec Bool :=
  match decodeHMsgCarry hAns with
  | none => pure false
  | some (gd, carryMsg) => do
    let bgs ← bgsVerifyFtsM gd p
    let r ← htVerifyIdealM gd p carryMsg bgs.1 bgs.2
    pure (match r with | none => false | some finalRaw => pkRootOf finalRaw == pk)

private theorem decodeHMsgCarry_none_iff {a : BitVec 256} (h : decodeHMsgCarry a = none) :
    ¬ hMsgCond a := by
  intro hc; unfold decodeHMsgCarry at h; rw [if_pos hc] at h; cases h

private theorem decodeHMsgCarry_some_parts {a : BitVec 256} {gd : GoodDigest} {carryMsg : Nat}
    (h : decodeHMsgCarry a = some (gd, carryMsg)) :
    hMsgCond a ∧ mkGoodDigestOfAns a = gd ∧ hMsgGateVal a % HMSG_T_MSG = carryMsg := by
  unfold decodeHMsgCarry at h
  by_cases hc : hMsgCond a
  · rw [if_pos hc] at h
    obtain ⟨hgd, hcm⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨hc, hgd, hcm⟩
  · rw [if_neg hc] at h; cases h

private theorem postHMsgIdeal_eq_none (pk : PublicKey) (p : ParsedSig) (hAns : BitVec 256)
    (h : decodeHMsgCarry hAns = none) :
    postHMsgIdeal pk p hAns = pure false := by
  unfold postHMsgIdeal; rw [h]

private theorem postHMsgIdeal_eq_some (pk : PublicKey) (p : ParsedSig) (hAns : BitVec 256)
    (gd : GoodDigest) (carryMsg : Nat)
    (hd : decodeHMsgCarry hAns = some (gd, carryMsg)) :
    postHMsgIdeal pk p hAns =
      (bgsVerifyFtsM gd p >>= fun bgs =>
        htVerifyIdealM gd p carryMsg bgs.1 bgs.2 >>= fun r =>
          pure (match r with | none => false | some finalRaw => pkRootOf finalRaw == pk)) := by
  unfold postHMsgIdeal; rw [hd]

private theorem bind_cont_congr {α β : Type} (q : OracleComp HashSpec α)
    {f g : α → OracleComp HashSpec β} (hk : ∀ a, f a = g a) :
    (q >>= f) = (q >>= g) :=
  congrArg (fun k : α → OracleComp HashSpec β => q >>= k) (funext hk)

/-- The verifier continuation depends only on the decoded option. -/
private def verifyDecoded (pk : PublicKey) (msg : Message) : Option ParsedSig → OracleComp HashSpec Bool
  | none => pure false
  | some p => hQuery (wireHMsg p.r msg) >>= postHMsgIdeal pk p

section
attribute [local irreducible] decodeCompactSig decodeHMsgCarry hQuery bgsVerifyFtsM
  verifyHtLayerM htVerifyIdealM postHMsgIdeal

/-- Abstract the decoder result before inspecting either branch. -/
private theorem verifyIdeal_decode (pk : PublicKey) (msg : Message) (raw : CompactSig) :
    verifyIdeal pk msg raw = verifyDecoded pk msg (decodeCompactSig raw) := by
  delta verifyIdeal
  generalize decodeCompactSig raw = decoded
  cases decoded with
  | none => rfl
  | some p =>
    dsimp only [verifyDecoded]
    refine bind_cont_congr (hQuery (wireHMsg p.r msg)) (g := postHMsgIdeal pk p) ?_
    intro hAns
    -- Expose the applied scheme continuation; use the equations for postHMsgIdeal.
    try dsimp only
    generalize ha : decodeHMsgCarry hAns = answer
    cases answer with
    | none => exact (postHMsgIdeal_eq_none pk p hAns ha).symm
    | some pair =>
      obtain ⟨gd, carryMsg⟩ := pair
      have hpost := postHMsgIdeal_eq_some pk p hAns gd carryMsg ha
      refine Eq.trans ?_ hpost.symm
      refine bind_cont_congr (bgsVerifyFtsM gd p) ?_
      rintro ⟨bgsL, bgsR⟩
      exact verifyIdeal_ht_eq gd p carryMsg bgsL bgsR pk

private theorem verifyIdeal_of_decoded (pk : PublicKey) (msg : Message) (raw : CompactSig)
    (decoded : Option ParsedSig) (hd : decodeCompactSig raw = decoded) :
    verifyIdeal pk msg raw = verifyDecoded pk msg decoded :=
  (verifyIdeal_decode pk msg raw).trans (congrArg (verifyDecoded pk msg) hd)

private theorem verifyIdeal_eq_none (pk : PublicKey) (msg : Message) (raw : CompactSig)
    (h : decodeCompactSig raw = none) : verifyIdeal pk msg raw = pure false :=
  verifyIdeal_of_decoded pk msg raw none h

private theorem verifyIdeal_eq_some (pk : PublicKey) (msg : Message) (raw : CompactSig) (p : ParsedSig)
    (h : decodeCompactSig raw = some p) :
    verifyIdeal pk msg raw = (hQuery (wireHMsg p.r msg) >>= postHMsgIdeal pk p) :=
  verifyIdeal_of_decoded pk msg raw (some p) h

end

/-- The BGS computation projects only step1/chains/merkle. Keep the recursive
    round count variable so this transport never evaluates a full verification. -/
private theorem bgs_stage (gd : GoodDigest) (p : ParsedSig) :
    bgsVerifyFtsM gd (stageNormalized p) = bgsVerifyFtsM gd p := by
  have rounds : ∀ n root, bgsVerifyRoundsM gd (stageNormalized p) n root =
      bgsVerifyRoundsM gd p n root := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro root
      have hround : bgsVerifyRoundM gd (stageNormalized p) n root = bgsVerifyRoundM gd p n root := rfl
      have hrest : bgsVerifyRoundsM gd (stageNormalized p) n = bgsVerifyRoundsM gd p n := funext ih
      simpa only [bgsVerifyRoundsM] using
        congrArg₂ (fun (q : OracleComp HashSpec Node) (k : Node → OracleComp HashSpec Node) => q >>= k)
          hround hrest
  have slice (off len : Nat) :
      sliceMerkle (stageNormalized p) off len = sliceMerkle p off len := rfl
  have sibling (j : Fin N_MERKLE_UNCARRY) : (stageNormalized p).merkle j = p.merkle j := rfl
  unfold bgsVerifyFtsM
  rw [rounds BGS_ROUNDS 0, slice 0 (BGS_U_LOG - 1), sibling]

/-! ### Stage A: Post-BGS (`[53..91]`): `DP0_A`, `DP0_B`, `CUM_A`, `ht_verify`, PK compare, halt -/

private theorem vf_postBgs_spec (wire : VerifyWireLaws) (pk : PublicKey) (gd : GoodDigest) (carryMsg : Nat)
    (p : ParsedSig) (bgsL bgsR : Node)
    (hnorm : NormalizedEncodable p) (hzeros : ExpandedLowerZeros p) (hcarry : carryMsg < HMSG_T_MSG)
    (s : MachineState) (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 53))
    (hx2 : s.getReg .x2 = DATA_BASE)
    (hro : RodataAt s) (hsig : StagedSigInMem s p) (hd : DigestInMem s gd carryMsg)
    (hpk0 : s.getMem 0x20#64 = pk.extractLsb' 0 64)
    (hpk8 : s.getMem 0x28#64 = pk.extractLsb' 64 64)
    (hzero : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s.getMem a = 0#64)
    (hx10 : s.getReg .x10 = nodeLo0 bgsL) (hx11 : s.getReg .x11 = nodeLo1 bgsL)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit bgsL))
    (hx13 : s.getReg .x13 = nodeLo0 bgsR) (hx14 : s.getReg .x14 = nodeLo1 bgsR)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (nodeHiBit bgsR)) :
    SimRun verifyImage s
      (htVerifyIdealM gd p carryMsg bgsL bgsR >>= fun r =>
        pure (match r with | none => false | some finalRaw => pkRootOf finalRaw == pk))
      148996
      (fun t ok c =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        t.getReg .x10 = (if ok then 0#64 else 1#64) ∧
        c.steps ≤ 148996 ∧ c.cycles ≤ 406296) := by
  obtain ⟨stDP, cycDP, s10, hstDP_le, hcycDP_le, hstDP, hs10_pc, hdpA10, hdpB10, hcum10,
    hs10_2', hs10_10, hs10_11, hs10_12, hs10_13, hs10_14, hs10_15, hmemDP⟩ :=
    vf_dpAndCumA_spec bgsL bgsR s hpc hzero hx10 hx11 hx12 hx13 hx14 hx15
  have hs10_2 : s10.getReg .x2 = DATA_BASE := hs10_2'.trans hx2
  have hro10 : RodataAt s10 := hro.of_memEqOutside hmemDP (by intro r hr; simp at hr; subst hr; decide)
  have hsig10 : StagedSigInMem s10 p := hsig.of_memEqOutside hmemDP
    (by intro r hr; simp at hr; subst hr; decide) (by intro r hr; simp at hr; subst hr; decide)
  have hd10 : DigestInMem s10 gd carryMsg := hd.of_memEqOutside hmemDP (by intro r hr; simp at hr; subst hr; decide)
  have hpk10 : s10.getMem 0x20#64 = pk.extractLsb' 0 64 ∧ s10.getMem 0x28#64 = pk.extractLsb' 64 64 :=
    ⟨(hmemDP 0x20#64 (by intro r hr; simp at hr; subst hr; left; decide)).trans hpk0,
     (hmemDP 0x28#64 (by intro r hr; simp at hr; subst hr; left; decide)).trans hpk8⟩
  -- `[76]` JAL `ht_verify` (`0x2474`)
  have hfjH : fetch verifyImage s10 = some (.base (.JAL .x1 4932#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_vf_start 76 0x344010ef#32 rfl s10 hs10_pc]; rfl
  have hstJH := Steps.of_jal_ra hfjH
  set s10a := (s10.setReg .x1 (s10.pc + 4#64)).setPC (s10.pc + signExtend21 4932#21) with hs10a
  have hs10a_2 : s10a.getReg .x2 = DATA_BASE := by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10_2]
  have hht := htVerify_spec wire codeAt_VF_ht_verify codeAt_VF_divmod_144_nhtx codeAt_VF_divmod_128_64
    codeAt_VF_unrank_wots_mitm codeAt_VF_run_chain codeAt_VF_hash_merge_m codeAt_VF_hout_nodem
    code_restore_lower_linked codeAt_VF_restore_top codeAt_VF_restore_add
    (by decide) gd carryMsg p bgsL bgsR hnorm hzeros hcarry s10a
    (rodataAt_of_memEq hro10 fun _ => rfl)
    (hsig10.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by intro _ h; cases h) (by intro _ h; cases h))
    (hd10.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by intro _ h; cases h))
    (hdpA10.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by decide) (by decide) (by decide) (by intro _ h; cases h))
    (hdpB10.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by decide) (by decide) (by decide) (by intro _ h; cases h))
    (hcum10.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by intro _ h; cases h))
    (by change s10.pc + _ = _; rw [hs10_pc]; decide)
    (by rw [hs10a_2, DATA_BASE_toNat]; unfold RODATA_LO; omega)
    (by rw [hs10a_2, DATA_BASE_toNat]; unfold RODATA_LO; omega)
    (by rw [hs10a_2, DATA_BASE_toNat])
    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10_10])
    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10_11])
    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10_12])
    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10_13])
    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10_14])
    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10_15])
  have hpreHt := SimRun.steps_then (hstDP.trans hstJH) hht
  refine SimRun.conseq (m₁ := (stDP + 1 + 87096) + 11) ?_ (by omega) (fun _ _ _ h _ => h)
  exact SimRun.bind_flat hpreHt (m₂ := 11) (fun s11 htRes c3 hP3 _ => by
    obtain ⟨c3', ⟨hs11_pc, _, hmemH, hstH_le, hcycH_le, hresH⟩, _, hc3_eq⟩ := hP3
    have hs11_pc' : s11.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 77) := by
      rw [hs11_pc, hs10a, jal_getReg_x1, hs10_pc]; decide
    have hpk11 : s11.getMem 0x20#64 = pk.extractLsb' 0 64 ∧ s11.getMem 0x28#64 = pk.extractLsb' 64 64 := by
      have hlt : ∀ a : Word, a.toNat < 80 → s11.getMem a = s10.getMem a := fun a ha => by
        rw [hmemH a (by
          intro r hr; simp only [hs10a_2, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; left; (try rw [DATA_BASE_toNat]); (try unfold RODATA_LO); omega)),
          hs10a, jal_getMem]
      exact ⟨(hlt 0x20#64 (by decide)).trans hpk10.1, (hlt 0x28#64 (by decide)).trans hpk10.2⟩
    obtain ⟨stT, cycT, t, hstT_le, hcycT_le, hstT, hft, ht5, ht10⟩ :=
      vf_tail_spec pk htRes s11 hs11_pc' hpk11.1 hpk11.2
        (by cases htRes with
            | none => exact hresH
            | some finalRaw => exact ⟨hresH.1, hresH.2.1, hresH.2.2.1⟩)
    exact (SimRun.of_steps_val _ hstT).conseq (by omega) (by
      rintro t' ok c4 ⟨rfl, rfl, rfl⟩ _
      exact ⟨hft, ht5, ht10,
        by rw [hc3_eq]; simp only [ExecCost.add]; omega,
        by rw [hc3_eq]; simp only [ExecCost.add]; omega⟩))

/-! ### Stage B: Post-`H_msg` (`[25..91]`): `check_hmsg`, `decode_hmsg_fields`, skip, `bgs_verify`, Post-BGS -/

private theorem vf_postHMsg_spec (wire : VerifyWireLaws) (pk : PublicKey) (p : ParsedSig) (hAns : BitVec 256)
    (hnorm : NormalizedEncodable p) (hzeros : ExpandedLowerZeros p)
    (s4 : MachineState) (hpc : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 25))
    (hx2 : s4.getReg .x2 = DATA_BASE)
    (hro4 : RodataAt s4) (hsig4 : StagedSigInMem s4 p)
    (hpk0 : s4.getMem 0x20#64 = pk.extractLsb' 0 64)
    (hpk8 : s4.getMem 0x28#64 = pk.extractLsb' 64 64)
    (hzero4 : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s4.getMem a = 0#64)
    (hw0 : s4.getMem ADDR_HOUT = hMsgW0 hAns)
    (hw1 : s4.getMem (ADDR_HOUT + 8#64) = hMsgW1 hAns)
    (hw2 : s4.getMem (ADDR_HOUT + 16#64) = hMsgW2 hAns)
    (hw3 : s4.getMem (ADDR_HOUT + 24#64) = hMsgW3 hAns) :
    SimRun verifyImage s4 (postHMsgIdeal pk p hAns) 169097
      (fun t ok c =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        t.getReg .x10 = (if ok then 0#64 else 1#64) ∧
        c.steps ≤ 169097 ∧ c.cycles ≤ 495797) := by
  -- `[25]` JAL `check_hmsg` (`0x1404`)
  have hfjC : fetch verifyImage s4 = some (.base (.JAL .x1 928#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_vf_start 25 0x3a0000ef#32 rfl s4 hpc]; rfl
  have hstJC := Steps.of_jal_ra hfjC
  set s4a := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 928#21) with hs4a
  obtain ⟨s5, stC, cycC, hstC_le, hcycC_le, hstC, hs5_pc, hs5_res, hregC, hmemC⟩ :=
    checkHMsg_spec codeAt_VF_check_hmsg s4a (rodataAt_of_memEq hro4 fun _ => rfl)
      (by change s4.pc + _ = _; rw [hpc]; decide) hAns hw0 hw1 hw2 hw3
  have hs5_pc' : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 26) := by
    rw [hs5_pc, hs4a, jal_getReg_x1, hpc]; decide
  -- `[26]` `beq a0, zero, vf_fail`
  have hstB2_0 := symRun_reloc vfSymBr2 vfIndepBr2 (vfSub 26 1 vfBlkBr2 rfl (by decide)) s5 hs5_pc'
    (by simp [Result.obligs, vfSymBr2.res, Oblig.all])
  set s6 := vfSymBr2.res.st.toState s5
    (vfSymBr2.res.pc.eval s5 + ((0x1000#64 + BitVec.ofNat 64 (4 * 26)) - 0x1000#64)) with hs6
  have hstB2 : Steps verifyImage s5 1 1 s6 := Steps.of_eq hstB2_0 rfl rfl
  have hregB2 : ∀ r, s6.getReg r = s5.getReg r := fun r => by rw [hs6, SymState.toState_getReg]; cases r <;> rfl
  have hmem46 : ∀ a, s6.getMem a = s4.getMem a := fun a =>
    (SymState.memEq_of_nil vfMemNilBr2 s5 _ a).trans (hmemC a)
  cases hdecH : decodeHMsgCarry hAns with
  | none =>
    rw [postHMsgIdeal_eq_none pk p hAns hdecH]
    rw [if_neg (decodeHMsgCarry_none_iff hdecH)] at hs5_res
    have hs6_pc : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 89) := by
      rw [hs6, SymState.toState_pc]; simp only [vfSymBr2.res, E.eval, CmpOp.eval, hs5_res]; decide
    obtain ⟨t, hstF, hft, ht5, ht10⟩ := vf_failHalt_spec s6 hs6_pc
    exact (SimRun.of_steps_val false (((hstJC.trans hstC).trans hstB2).trans hstF)).conseq
      (by omega) (by
      rintro t' ok c ⟨rfl, rfl, rfl⟩ _
      exact ⟨hft, ht5, ht10, by dsimp only; omega, by dsimp only; omega⟩)
  | some pr =>
    rcases pr with ⟨gd, carryMsg⟩
    obtain ⟨hcond, hgd_eq, hcm_eq⟩ := decodeHMsgCarry_some_parts hdecH
    rw [if_pos hcond] at hs5_res
    obtain ⟨hs5_10, hs5_11, _, _⟩ := hs5_res
    rw [hcm_eq] at hs5_11
    have hcarry_lt : carryMsg < HMSG_T_MSG := decodeHMsgCarry_carry_lt hdecH
    have hs6_pc : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 27) := by
      rw [hs6, SymState.toState_pc]; simp only [vfSymBr2.res, E.eval, CmpOp.eval, hs5_10]; decide
    have hs6_2 : s6.getReg .x2 = DATA_BASE := by
      rw [hregB2, hregC .x2 (by decide), hs4a, jal_getReg_ne _ _ _ (by decide), hx2]
    -- `[27..28]` `s0 := a1; a0 := a1`
    have hstPD_0 := symRun_reloc vfSymPreDec vfIndepPreDec (vfSub 27 2 vfBlkPreDec rfl (by decide)) s6 hs6_pc
      (by simp [Result.obligs, vfSymPreDec.res, Oblig.all])
    set s6b := vfSymPreDec.res.st.toState s6
      (vfSymPreDec.res.pc.eval s6 + ((0x1000#64 + BitVec.ofNat 64 (4 * 27)) - 0x1000#64)) with hs6b
    have hstPD : Steps verifyImage s6 2 2 s6b := Steps.of_eq hstPD_0 rfl rfl
    have hs6b_pc : s6b.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 29) := by
      rw [hs6b, SymState.toState_pc]; simp only [vfSymPreDec.res, E.eval]; decide
    have hregPD : RegsPreserved [.x8, .x10] s6 s6b := SymState.regsPreserved (by decide) s6 _
    have hmemPD : ∀ a, s6b.getMem a = s4.getMem a := fun a =>
      (SymState.memEq_of_nil vfMemNilPreDec s6 _ a).trans (hmem46 a)
    have hs6b_8 : s6b.getReg .x8 = BitVec.ofNat 64 carryMsg := by
      simp only [hs6b, SymState.toState_getReg, vfSymPreDec.res, RegFile.get, E.eval, BinOp.eval,
        hregB2, hs5_11, BitVec.add_zero]
    have hs6b_10 : s6b.getReg .x10 = BitVec.ofNat 64 carryMsg := by
      simp only [hs6b, SymState.toState_getReg, vfSymPreDec.res, RegFile.get, E.eval, BinOp.eval,
        hregB2, hs5_11, BitVec.add_zero]
    -- `[29]` JAL `decode_hmsg_fields` (`0x14a4`)
    have hfjD : fetch verifyImage s6b = some (.base (.JAL .x1 1072#21)) := by
      rw [CodeAt.fetch_at codeAt_VF_vf_start 29 0x430000ef#32 rfl s6b hs6b_pc]; rfl
    have hstJD := Steps.of_jal_ra hfjD
    set s6a := (s6b.setReg .x1 (s6b.pc + 4#64)).setPC (s6b.pc + signExtend21 1072#21) with hs6a
    obtain ⟨s7, hstD, hs7_pc, hd7', hregD, hmemD⟩ :=
      decodeHMsgFields_spec codeAt_VF_decode_hmsg_fields s6a (rodataAt_of_memEq hro4 hmemPD)
        (by change s6b.pc + _ = _; rw [hs6b_pc]; decide) hAns carryMsg
        (by unfold HMSG_T_MSG at hcarry_lt; omega)
        (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6b_10])
        (by rw [hs6a, jal_getMem, hmemPD]; exact hw0)
        (by rw [hs6a, jal_getMem, hmemPD]; exact hw1)
        (by rw [hs6a, jal_getMem, hmemPD]; exact hw2)
        (by rw [hs6a, jal_getMem, hmemPD]; exact hw3)
    have hd7 : DigestInMem s7 gd carryMsg := hgd_eq ▸ hd7'
    have hs7_pc' : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 30) := by
      rw [hs7_pc, hs6a, jal_getReg_x1, hs6b_pc]; decide
    have hs7_2 : s7.getReg .x2 = DATA_BASE := by
      rw [hregD .x2 (by decide), hs6a, jal_getReg_ne _ _ _ (by decide), hregPD .x2 (by decide), hs6_2]
    have hs7_8 : s7.getReg .x8 = BitVec.ofNat 64 carryMsg := by
      rw [hregD .x8 (by decide), hs6a, jal_getReg_ne _ _ _ (by decide), hs6b_8]
    have hmem47 : MemEqOutside [(0x10e0, 0x1240)] s4 s7 := fun a ha => by
      rw [hmemD a ha, hs6a, jal_getMem, hmemPD]
    have hro7 : RodataAt s7 := hro4.of_memEqOutside hmem47 (by intro r hr; simp at hr; subst hr; decide)
    have hsig7 : StagedSigInMem s7 p := hsig4.of_memEqOutside hmem47
      (by intro r hr; simp at hr; subst hr; decide) (by intro r hr; simp at hr; subst hr; decide)
    rw [postHMsgIdeal_eq_some pk p hAns gd carryMsg hdecH]
    -- `[30]` `jal zero, vf_bgs_call` (no early top reconstruction)
    obtain ⟨s8, hstAT, hs8_pc, hregSk, hmemSk⟩ := vf_skip_spec s7 hs7_pc'
    have hs8_2 : s8.getReg .x2 = DATA_BASE := (hregSk .x2).trans hs7_2
    have hro8 : RodataAt s8 := rodataAt_of_memEq hro7 hmemSk
    have hsig8 : StagedSigInMem s8 p := hsig7.of_memEqOutside (ranges := []) (fun a _ => hmemSk a)
      (by intro _ h; cases h) (by intro _ h; cases h)
    have hd8 : DigestInMem s8 gd carryMsg := hd7.of_memEqOutside (ranges := []) (fun a _ => hmemSk a)
      (by intro _ h; cases h)
    have hzero8 : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s8.getMem a = 0#64 := fun a h1 h2 =>
      (hmemSk a).trans ((hmem47 a (by intro r hr; simp at hr; subst hr; right; omega)).trans (hzero4 a h1 h2))
    have hpk8_s8 : s8.getMem 0x20#64 = pk.extractLsb' 0 64 ∧ s8.getMem 0x28#64 = pk.extractLsb' 64 64 := by
      have hlt : ∀ a : Word, a.toNat < 80 → s8.getMem a = s4.getMem a := fun a ha => by
        rw [hmemSk a, hmem47 a (by intro r hr; simp at hr; subst hr; left; omega)]
      exact ⟨(hlt 0x20#64 (by decide)).trans hpk0, (hlt 0x28#64 (by decide)).trans hpk8⟩
    -- `[52]` JAL `bgs_verify` (`0x2080`)
    have hfjB : fetch verifyImage s8 = some (.base (.JAL .x1 4016#21)) := by
      rw [CodeAt.fetch_at codeAt_VF_vf_start 52 0x7b1000ef#32 rfl s8 hs8_pc]; rfl
    have hstJB := Steps.of_jal_ra hfjB
    set s8a := (s8.setReg .x1 (s8.pc + 4#64)).setPC (s8.pc + signExtend21 4016#21) with hs8a
    have hs8a_2 : s8a.getReg .x2 = DATA_BASE := by rw [hs8a, jal_getReg_ne _ _ _ (by decide), hs8_2]
    have hbgs := bgsVerify_spec codeAt_VF_bgs_verify codeAt_VF_unrank_cw codeAt_VF_run_chain
      codeAt_VF_hash_merge_m codeAt_VF_hout_node_c1 codeAt_VF_hout_nodem (by decide)
      gd carryMsg (stageNormalized p) s8a (rodataAt_of_memEq hro8 fun _ => rfl)
      (hsig8.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by intro _ h; cases h) (by intro _ h; cases h))
      (hd8.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by intro _ h; cases h))
      (by change s8.pc + _ = _; rw [hs8_pc]; decide)
      (by rw [hs8a_2, DATA_BASE_toNat]; unfold RODATA_LO; omega)
      (by rw [hs8a_2, DATA_BASE_toNat]; unfold RODATA_LO; omega)
      (by rw [hs8a_2, DATA_BASE_toNat])
    rw [bgs_stage] at hbgs
    have hpreBgs := SimRun.steps_then
      (((((((hstJC.trans hstC).trans hstB2).trans hstPD).trans hstJD).trans hstD).trans hstAT).trans hstJB) hbgs
    refine SimRun.conseq (m₁ := (1 + stC + 1 + 2 + 1 + 269 + 1 + 1 + 19700) + 148996) ?_
      (by omega) (fun _ _ _ h _ => h)
    exact SimRun.bind_flat hpreBgs (m₂ := 148996) (fun s9 bgs c2 hP2 _ => by
      obtain ⟨c2', ⟨hs9_pc, hs9_10, hs9_11, hs9_12, hs9_13, hs9_14, hs9_15, hregB, hmemB, hstB_le, hcycB_le, _, _⟩, _, hc2_eq⟩ := hP2
      have hs9_pc' : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 53) := by
        rw [hs9_pc, hs8a, jal_getReg_x1, hs8_pc]; decide
      have hs9_2 : s9.getReg .x2 = DATA_BASE := by rw [hregB .x2 (by decide), hs8a_2]
      have hmem89 : MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (DATA_BASE.toNat - 144, DATA_BASE.toNat)] s8 s9 :=
        fun a ha => by rw [hmemB a (by simpa only [hs8a_2] using ha), hs8a, jal_getMem]
      have hro9 : RodataAt s9 := hro8.of_memEqOutside hmem89
        (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · dsimp only; unfold RODATA_LO; omega
            · dsimp only; unfold RODATA_LO; omega
            · dsimp only; rw [DATA_BASE_toNat])
      have hsig9 : StagedSigInMem s9 p := hsig8.of_memEqOutside hmem89
        (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · left; dsimp only; omega
            · right; dsimp only; omega
            · right; dsimp only; rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
        (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · left; dsimp only; omega
            · left; dsimp only; omega
            · right; dsimp only; rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
      have hd9 : DigestInMem s9 gd carryMsg := hd8.of_memEqOutside hmem89
        (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · left; dsimp only; omega
            · right; dsimp only; omega
            · right; dsimp only; rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
      have hpk9 : s9.getMem 0x20#64 = pk.extractLsb' 0 64 ∧ s9.getMem 0x28#64 = pk.extractLsb' 64 64 := by
        have hlt : ∀ a : Word, a.toNat < 80 → s9.getMem a = s8.getMem a := fun a ha =>
          hmem89 a (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                       rcases hr with rfl | rfl | rfl
                       · left; dsimp only; omega
                       · left; dsimp only; omega
                       · left; dsimp only; rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
        exact ⟨(hlt 0x20#64 (by decide)).trans hpk8_s8.1, (hlt 0x28#64 (by decide)).trans hpk8_s8.2⟩
      have hzero9 : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s9.getMem a = 0#64 := fun a h1 h2 =>
        (hmem89 a (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with rfl | rfl | rfl
                      · right; dsimp only; omega
                      · right; dsimp only; omega
                      · left; dsimp only; rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)).trans (hzero8 a h1 h2)
      refine (vf_postBgs_spec wire pk gd carryMsg p bgs.1 bgs.2 hnorm hzeros hcarry_lt s9 hs9_pc' hs9_2 hro9 hsig9 hd9
        hpk9.1 hpk9.2 hzero9 hs9_10 hs9_11 hs9_12 hs9_13 hs9_14 hs9_15).conseq le_rfl ?_
      rintro t ok c3 ⟨hft, ht5, ht10, hst3, hcyc3⟩ _
      exact ⟨hft, ht5, ht10,
        by rw [hc2_eq]; simp only [ExecCost.add]; omega,
        by rw [hc2_eq]; simp only [ExecCost.add]; omega⟩)

/-! ### Top-Level `verify_execSim` and Exported Verification Theorems -/

private theorem readBuffer_after_jal (s : MachineState) (link dest : Word) (base len : Nat) :
    readBuffer ((s.setReg .x1 link).setPC dest) base len = readBuffer s base len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbyte := jal_getByte s link dest (BitVec.ofNat 64 (base + i / 8))
  have hbit := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) hbyte
  exact (readBuffer_getLsbD ((s.setReg .x1 link).setPC dest) base len i hi).trans
    (hbit.trans (readBuffer_getLsbD s base len i hi).symm)

theorem verify_execSim (wire : VerifyWireLaws) (msg : Message) (pk : PublicKey) (raw : CompactSig) :
    ExecSim
      (fun exec ok blks _ =>
        exec.exit = (if ok then .success else .failure) ∧
        exec.compressions = blks ∧
        exec.cycles ≤ 547491)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify (msg, pk, raw)))
      (verifyIdeal pk msg raw) := by
  set s0 := initialState submission .verify (msg, pk, raw) with hs0
  obtain ⟨hs0_pc, hs0_2, hro0, hraw0, hpk0_0, hpk8_0, hm0_0, hm8_0, hm16_0, hm24_0, hzero0⟩ :=
    verify_init_mem msg pk raw
  -- `[0]` JAL `expand` (`0x28b0`)
  have hfjE : fetch verifyImage s0 = some (.base (.JAL .x1 6320#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_vf_start 0 0x0b1010ef#32 rfl s0 hs0_pc]; rfl
  have hstJE := Steps.of_jal_ra hfjE
  set s0a := (s0.setReg .x1 (s0.pc + 4#64)).setPC (s0.pc + signExtend21 6320#21) with hs0a
  have hs0a_pc : s0a.pc = 0x28b0#64 := by
    rw [hs0a]; change s0.pc + signExtend21 6320#21 = _; rw [hs0_pc]; decide
  have hraw0a : readBuffer s0a 80 S_BYTES = raw :=
    (readBuffer_after_jal s0 (s0.pc + 4#64) (s0.pc + signExtend21 6320#21) 80 S_BYTES).trans hraw0
  have hs0a_2 : s0a.getReg .x2 = DATA_BASE := by
    rw [hs0a,jal_getReg_ne _ _ _ (by decide),hs0_2]
  obtain ⟨s1, stU, cycU, hstU_le, hcycU_le, hstU, hs1_pc, hs1_res, hregU, hmemU⟩ :=
    unpackCompact_spec wire raw s0a hs0a_pc (rodataAt_of_memEq hro0 fun _ => rfl) hraw0a
      (by rw [hs0a_2, DATA_BASE_toNat]; unfold RODATA_LO; omega)
      (by rw [hs0a_2, DATA_BASE_toNat]; unfold RODATA_LO; omega)
      (by rw [hs0a_2, DATA_BASE_toNat])
  have hs1_pc' : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_pc, hs0a, jal_getReg_x1, hs0_pc]; decide
  -- `[1]` `beq a0, zero, vf_fail`
  have hstB1_0 := symRun_reloc vfSymBr1 vfIndepBr1 (vfSub 1 1 vfBlkBr1 rfl (by decide)) s1 hs1_pc'
    (by simp [Result.obligs, vfSymBr1.res, Oblig.all])
  set s2 := vfSymBr1.res.st.toState s1
    (vfSymBr1.res.pc.eval s1 + ((0x1000#64 + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hs2
  have hstB1 : Steps verifyImage s1 1 1 s2 := Steps.of_eq hstB1_0 rfl rfl
  have hregB1 : ∀ r, s2.getReg r = s1.getReg r := fun r => by rw [hs2, SymState.toState_getReg]; cases r <;> rfl
  have hmemB1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil vfMemNilBr1 s1 _
  have hsim : SimRun verifyImage s0 (verifyIdeal pk msg raw) 210000
      (fun t ok c =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        t.getReg .x10 = (if ok then 0#64 else 1#64) ∧
        c.steps ≤ 210000 ∧ c.cycles ≤ 547490) := by
    cases hdec : decodeCompactSig raw with
    | none =>
      rw [verifyIdeal_eq_none pk msg raw hdec]
      rw [hdec] at hs1_res
      have hs2_pc : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 89) := by
        rw [hs2, SymState.toState_pc]; simp only [vfSymBr1.res, E.eval, CmpOp.eval, hs1_res]; decide
      obtain ⟨t, hstF, hft, ht5, ht10⟩ := vf_failHalt_spec s2 hs2_pc
      exact (SimRun.of_steps_val false (((hstJE.trans hstU).trans hstB1).trans hstF)).conseq
        (by omega) (by
        rintro t' ok c ⟨rfl, rfl, rfl⟩ _
        exact ⟨hft, ht5, ht10, by dsimp only; omega, by dsimp only; omega⟩)
    | some p =>
      rw [verifyIdeal_eq_some pk msg raw p hdec]
      rw [hdec] at hs1_res
      obtain ⟨hs1_10,hsig1,hnorm,_,hz0,hz1⟩ := hs1_res
      have hsig2 : StagedSigInMem s2 p := hsig1.of_memEqOutside (ranges := []) (fun a _ => hmemB1 a)
        (fun _ h => by cases h) (fun _ h => by cases h)
      have hs2_pc : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := by
        rw [hs2, SymState.toState_pc]; simp only [vfSymBr1.res, E.eval, CmpOp.eval, hs1_10]; decide
      have hs2_2 : s2.getReg .x2 = DATA_BASE := by
        rw [hregB1, hregU .x2 (by decide), hs0a_2]
      have hmem02 : MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x3560), (DATA_BASE.toNat - 80, DATA_BASE.toNat),
          (0x8d8, 0xb60)] s0 s2 :=
        fun a ha => by
          rw [hmemB1,hmemU a (by simpa only [hs0a_2] using ha),hs0a,jal_getMem]
      have hmem02_lo : ∀ a : Word, a.toNat < 80 → s2.getMem a = s0.getMem a := fun a ha =>
        hmem02 a (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                     rcases hr with rfl | rfl | rfl | rfl <;>
                       (left; dsimp only; (try rw [DATA_BASE_toNat]); (try unfold RODATA_LO); omega))
      have hro2 : RodataAt s2 := hro0.of_memEqOutside hmem02 (by
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> (dsimp only; (try rw [DATA_BASE_toNat]); (try unfold RODATA_LO); all_goals omega))
      have hzero2 : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s2.getMem a = 0#64 := fun a h1 h2 =>
        (hmem02 a (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with rfl | rfl | rfl | rfl <;>
                        (dsimp only
                         first
                         | (right; omega)
                         | (left; rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)))).trans (hzero0 a h1 h2)
      -- `[2..23]` prepare `wireHMsg p.r msg`
      have hstHM_0 := symRun_reloc vfSymHMsg vfIndepHMsg (vfSub 2 22 vfBlkHMsg rfl (by decide)) s2 hs2_pc
        (by simp [Result.obligs, vfSymHMsg.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval])
      set s3 := vfSymHMsg.res.st.toState s2
        (vfSymHMsg.res.pc.eval s2 + ((0x1000#64 + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with hs3
      have hstHM : Steps verifyImage s2 22 22 s3 := Steps.of_eq hstHM_0 rfl rfl
      have hs3_pc : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 24) := by
        rw [hs3, SymState.toState_pc]; simp only [vfSymHMsg.res, E.eval]; decide
      have hregHM : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s2 s3 :=
        SymState.regsPreserved (by decide) s2 _
      have hmemHM : MemEqOutside [(0x1000, 0x1040)] s2 s3 := by
        rw [hs3]; apply SymState.memEqOutside s2 _
        intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
        simp only [vfSymHMsg.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
          intro heq; have h1 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval, BitVec.add_zero] at h1
          first | (change a.toNat = 0x1000 at h1; omega)
                | (change a.toNat = 0x1008 at h1; omega)
                | (change a.toNat = 0x1010 at h1; omega)
                | (change a.toNat = 0x1018 at h1; omega)
                | (change a.toNat = 0x1020 at h1; omega)
                | (change a.toNat = 0x1028 at h1; omega)
                | (change a.toNat = 0x1030 at h1; omega)
                | (change a.toNat = 0x1038 at h1; omega))
      -- `[24]` ECALL hash `wireHMsg p.r msg`
      have hf_ec : fetch verifyImage s3 = some (.base .ECALL) := by
        rw [CodeAt.fetch_at codeAt_VF_vf_start 24 0x00000073#32 rfl s3 hs3_pc, decode_ecall]
      have hs3_5 : s3.getReg .x5 = 0#64 := by simp [hs3, vfSymHMsg.res, RegFile.get, E.eval]
      have hs3_10 : s3.getReg .x10 = ADDR_HBUF := by simp [hs3, vfSymHMsg.res, RegFile.get, E.eval, ADDR_HBUF]
      have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [hs3, vfSymHMsg.res, RegFile.get, E.eval]
      have hs3_12 : s3.getReg .x12 = ADDR_HOUT := by simp [hs3, vfSymHMsg.res, RegFile.get, E.eval, ADDR_HOUT]
      have hv_ec : hashArgumentsValid s3 = true :=
        hashArgumentsValid_of s3 ADDR_HBUF ADDR_HOUT 1 hs3_10 hs3_11 hs3_12 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hq_ec : hashInput s3 = wireHMsg p.r msg := by
        unfold wireHMsg
        apply hashInput_eq_mkQuery s3 ADDR_HBUF 1 (by decide) _ hs3_10 hs3_11 (by decide) (by decide)
        intro j hj
        have h4192 : s2.getMem 4192#64 = p.r.extractLsb' 0 64 := hsig2.rLo
        have h4200 : s2.getMem 4200#64 = (p.r.extractLsb' 64 32).setWidth 64 := hsig2.rHi
        have h48 : s2.getMem 48#64 = msg.extractLsb' 0 64 := (hmem02_lo 0x30#64 (by decide)).trans hm0_0
        have h56 : s2.getMem 56#64 = msg.extractLsb' 64 64 := (hmem02_lo 0x38#64 (by decide)).trans hm8_0
        have h64 : s2.getMem 64#64 = msg.extractLsb' 128 64 := (hmem02_lo 0x40#64 (by decide)).trans hm16_0
        have h72 : s2.getMem 72#64 = msg.extractLsb' 192 64 := (hmem02_lo 0x48#64 (by decide)).trans hm24_0
        interval_cases j <;>
          simp only [hs3, SymState.toState_getMem, vfSymHMsg.res, memEval, Addr.eval, E.eval, BinOp.eval,
            ADDR_HBUF, h4192, h4200, h48, h56, h64, h72, TAG_H_MSG] <;> rfl
      have hpreHash := SimRun.steps_then (((hstJE.trans hstU).trans hstB1).trans hstHM)
        (SimRun.of_hash hf_ec hs3_5 hv_ec hq_ec)
      refine SimRun.conseq (m₁ := (1 + stU + 1 + 22 + 1) + 169097) ?_
        (by omega) (fun _ _ _ h _ => h)
      exact SimRun.bind_flat hpreHash (m₂ := 169097) (fun s4 hAns c1 hP1 _ => by
        obtain ⟨c1', ⟨rfl, rfl⟩, _, hc1_eq⟩ := hP1
        have hs4_pc : (writeHash s3 hAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 25) := by
          rw [writeHash_pc, hs3_pc]; decide
        have hs4_2 : (writeHash s3 hAns).getReg .x2 = DATA_BASE := by
          rw [writeHash_getReg, hregHM .x2 (by decide), hs2_2]
        have hmem24 : MemEqOutside [(0x1000, 0x1060)] s2 (writeHash s3 hAns) := fun a ha => by
          have h0 := ha _ List.mem_cons_self
          rw [writeHash_getMem_ne s3 hAns a, hmemHM a (by intro r hr; simp at hr; subst hr; omega)]
          all_goals (rw [hs3_12]; intro heq; have h1 := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at h1; omega)
        have hro4 : RodataAt (writeHash s3 hAns) := hro2.of_memEqOutside hmem24 (by intro r hr; simp at hr; subst hr; decide)
        have hsig4 : StagedSigInMem (writeHash s3 hAns) p := hsig2.of_memEqOutside hmem24
          (by intro r hr; simp at hr; subst hr; decide) (by intro r hr; simp at hr; subst hr; decide)
        have hpk4 : (writeHash s3 hAns).getMem 0x20#64 = pk.extractLsb' 0 64 ∧
            (writeHash s3 hAns).getMem 0x28#64 = pk.extractLsb' 64 64 :=
          ⟨(hmem24 0x20#64 (by intro r hr; simp at hr; subst hr; left; decide)).trans ((hmem02_lo 0x20#64 (by decide)).trans hpk0_0),
           (hmem24 0x28#64 (by intro r hr; simp at hr; subst hr; left; decide)).trans ((hmem02_lo 0x28#64 (by decide)).trans hpk8_0)⟩
        have hzero4 : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → (writeHash s3 hAns).getMem a = 0#64 := fun a h1 h2 =>
          (hmem24 a (by intro r hr; simp at hr; subst hr; right; omega)).trans (hzero2 a h1 h2)
        have hw4 := writeHash_getMem_words s3 hAns; rw [hs3_12] at hw4
        refine (vf_postHMsg_spec wire pk p hAns hnorm ⟨hz0,hz1⟩ (writeHash s3 hAns) hs4_pc hs4_2 hro4 hsig4 hpk4.1 hpk4.2 hzero4
          hw4.1 hw4.2.1 hw4.2.2.1 hw4.2.2.2).conseq le_rfl ?_
        rintro t ok c2 ⟨hft, ht5, ht10, hst2, hcyc2⟩ _
        exact ⟨hft, ht5, ht10,
          by rw [hc1_eq]; simp only [ExecCost.add]; omega,
          by rw [hc1_eq]; simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, blocks_wireHMsg]; omega⟩)
  exact hsim.halt (by unfold CYCLE_LIMIT; norm_num : 210000 + 1 ≤ CYCLE_LIMIT) (fun t ok c hP _ => by
    obtain ⟨hf, ht5, ht10, _, hcyc⟩ := hP
    refine ⟨hf, ht5, ?_, rfl, by dsimp only; omega⟩
    cases ok <;> simp [ht10])

theorem verify_output (wire : VerifyWireLaws) (h : Hash) (msg : Message) (pk : PublicKey) (raw : CompactSig) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).output =
      evalWithAnswerFn h ((fun ok => if ok then some () else none) <$> verifyIdeal pk msg raw) := by
  have h1 := eval_run_output submission .verify (msg, pk, raw) h
  have himg : submission.image .verify = verifyImage := rfl
  rw [himg] at h1
  obtain ⟨hexit, _, _⟩ := (verify_execSim wire msg pk raw).eval h
  rw [h1, evalWithAnswerFn_map]; dsimp only
  rw [hexit]
  cases evalWithAnswerFn h (verifyIdeal pk msg raw) <;> rfl

theorem verify_compressions_eq (wire : VerifyWireLaws) (h : Hash) (msg : Message) (pk : PublicKey) (raw : CompactSig) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).compressions =
      compBlocks h (verifyIdeal pk msg raw) := by
  have h1 := eval_run_compressions submission .verify (msg, pk, raw) h
  have himg : submission.image .verify = verifyImage := rfl
  rw [himg] at h1
  exact h1.trans ((verify_execSim wire msg pk raw).eval h).2.1

theorem verify_compressions (wire : VerifyWireLaws) (h : Hash) (msg : Message) (pk : PublicKey) (raw : CompactSig) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).compressions ≤ VERIFY_COMPS := by
  calc
    _ = compBlocks h (verifyIdeal pk msg raw) := verify_compressions_eq wire h msg pk raw
    _ ≤ VERIFY_COMPS := Scheme.compBlocks_verifyIdeal_le h pk msg raw

/-- The all-input instruction-cycle envelope, including the terminal ECALL. -/
theorem verify_cycles (wire : VerifyWireLaws) (h : Hash) (msg : Message) (pk : PublicKey) (raw : CompactSig) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).cycles ≤ 547491 := by
  have h1 := eval_run_cycles submission .verify (msg, pk, raw) h
  have himg : submission.image .verify = verifyImage := rfl
  rw [himg] at h1
  exact h1 ▸ ((verify_execSim wire msg pk raw).eval h).2.2

theorem verify_hashCalls (wire : VerifyWireLaws) (h : Hash) (msg : Message) (pk : PublicKey) (raw : CompactSig) :
    hashCalls h (submission.run .verify (msg, pk, raw)) =
      hashCalls h (verifyIdeal pk msg raw) := by
  have h1 := hashCalls_run submission .verify (msg, pk, raw) h
  have himg : submission.image .verify = verifyImage := rfl
  rw [himg] at h1
  exact h1.trans ((verify_execSim wire msg pk raw).hashCalls_eq h)

theorem verify_bounded (wire : VerifyWireLaws) (msg : Message) (pk : PublicKey) (raw : CompactSig) :
    AllQueriesBounded (submission.run .verify (msg, pk, raw)) := by
  apply allQueriesBounded_run submission .verify (msg, pk, raw)
  have himg : submission.image .verify = verifyImage := rfl
  rw [himg]
  exact (verify_execSim wire msg pk raw).allQueriesBounded (verifyIdeal_bounded pk msg raw)

end ShrincsGolfCandidate.M167_2832.Machine.VerifyProof
