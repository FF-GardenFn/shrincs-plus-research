import ShrincsGolfCandidate.F5_2871.Machine.HtSignProof
import ShrincsGolfCandidate.F5_2871.Machine.GcSignDefs

/-!
# gc-F5 sign: hypertree layer 3 from the precomputed top table (`GcL3Proof.lean`, VAST3 S slice)

`gc_l3` (sign words 1536..1653, `0x2800`) is entered by `jal ra, gc_l3` at ht_sign word 180 after layers
0..2. It re-runs the ht_sign layer header (`[15..34]`), reads the sibling leaf `T0[lf ^^^ 1]` from the top
table instead of calling `wots_leaf_sign`, grinds the WOTS digest counter exactly like ht_sign `[36..90]`,
recomputes the target leaf with taps (`wots_leaf_sign(3, lf, 0, 1)`), copies the auth path from the table
(clearing the carry bits of `auth[3][0]` and the low 16 gate bits of `auth[3][7]`) and tail-jumps to
`hs_exit` with `a0 = 0` (or `a0 = 1` when the grind fails).

Derived from submission ecf9306b's file of the same name (Apache 2.0). Changed for the dense layer labels: the
grind calls the dense decoder (`wotsEvalDigest_spec`, entered through `wotsEvalCode_SG`), which reads the tables, so
`l3_grind_spec`, `l3_main` and `htSignL3_spec` take `F5d.DenseAt s`; a trial is charged `60` steps and `200` cycles
(before: `230` and `830`; a rejected trial costs the decoder at most `denseRejectSteps` / `denseRejectCycles`) and the
winner the decoder's bound `denseEvalSteps l` / `denseEvalCycles l` once, which restates `L3_MAX_STEPS` and
`L3_MAX_CYCLES`; `l3_carry` cites `htP_le_16` where it cited `htP_le_14`. The code of `gc_l3` is unchanged.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.GcL3Proof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
open ShrincsGolfCandidate.F5_2871.Machine.BgsBuildOwnerProof
open ShrincsGolfCandidate.F5_2871.Machine.BgsSignProof
open ShrincsGolfCandidate.F5_2871.Machine.WotsLeafSignProof
open ShrincsGolfCandidate.F5_2871.Machine.HtSignProof
open ShrincsGolfCandidate.F5_2871.Machine.GcSignDefs

set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l3_bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

theorem l3_bind_pure {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (f : α → β) (h : SimRun image s ideal m P) :
    SimRun image s (ideal >>= fun a => pure (f a)) m (fun t b c => ∃ a, P t a c ∧ b = f a) := by
  simpa only [← map_eq_pure_bind] using h.map f

/-! ### Section 1: ideal, query bound, exact semantics -/

/-- Layer-specialised body of `htSignL3Ideal` (proofs run with `l` abstract and `l = 3` as a hypothesis). -/
def htSignL3IdealG (l : Fin 4) (skSeed : Node) (tbl : Nat → Nat → NodeM) (pos : Nat) (claim : BitVec 256) :
    OracleComp HashSpec (Nat × Nat × Option (HtLayerSig l)) :=
  let lf := htLeafIdx pos l
  let ta := htTreeAddr pos l
  let target := carryTarget l (tbl 0 (lf ^^^ 1))
  htGrindIdeal l lf ta claim target (htCtrCap l) 0 0 >>= fun gr =>
  match gr.2 with
  | none => pure (gr.1, gr.1, none)
  | some (ctr, ans) =>
    let w := merkleWords ans
    let dig : Fin (htL l) → Nat := fun c => extractDigitC l w.1 w.2 c
    wotsLeafSignIdeal skSeed l lf ta true dig >>= fun lr =>
    pure (L3_SIGN_COMPS + gr.1, gr.1,
      some { wots := lr.2,
             auth := fun k => if k.val = 0 then carryClear l (tbl 0 (lf ^^^ 1))
                              else if k.val = 7 then gcClear (tbl 7 ((lf / 2 ^ 7) ^^^ 1))
                              else tbl k.val ((lf / 2 ^ k.val) ^^^ 1),
             ctr := BitVec.ofNat (htCtrBits l) ctr })

def htSignL3Ideal (skSeed : Node) (tbl : Nat → Nat → NodeM) (pos : Nat) (claim : BitVec 256) :
    OracleComp HashSpec (Nat × Nat × Option (HtLayerSig (3 : Fin 4))) :=
  let l : Fin 4 := 3
  let lf := htLeafIdx pos l
  let ta := htTreeAddr pos l
  let target := carryTarget l (tbl 0 (lf ^^^ 1))
  htGrindIdeal l lf ta claim target (htCtrCap l) 0 0 >>= fun gr =>
  match gr.2 with
  | none => pure (gr.1, gr.1, none)
  | some (ctr, ans) =>
    let w := merkleWords ans
    let dig : Fin (htL l) → Nat := fun c => extractDigitC l w.1 w.2 c
    wotsLeafSignIdeal skSeed l lf ta true dig >>= fun lr =>
    pure (L3_SIGN_COMPS + gr.1, gr.1,
      some { wots := lr.2,
             auth := fun k => if k.val = 0 then carryClear l (tbl 0 (lf ^^^ 1))
                              else if k.val = 7 then gcClear (tbl 7 ((lf / 2 ^ 7) ^^^ 1))
                              else tbl k.val ((lf / 2 ^ k.val) ^^^ 1),
             ctr := BitVec.ofNat (htCtrBits l) ctr })

theorem htSignL3Ideal_eq (skSeed : Node) (tbl : Nat → Nat → NodeM) (pos : Nat) (claim : BitVec 256) :
    htSignL3Ideal skSeed tbl pos claim = htSignL3IdealG (3 : Fin 4) skSeed tbl pos claim := rfl

theorem htSignL3IdealG_bounded (l : Fin 4) (skSeed : Node) (tbl : Nat → Nat → NodeM) (pos : Nat)
    (claim : BitVec 256) : AllQueriesBounded (htSignL3IdealG l skSeed tbl pos claim) := by
  unfold htSignL3IdealG
  refine allQueriesBounded_bind (htGrindIdeal_bounded ..) fun gr => ?_
  cases gr.2 with
  | none => exact trivial
  | some p => exact allQueriesBounded_bind (wotsLeafSignIdeal_bounded ..) fun _ => trivial

theorem htSignL3Ideal_bounded (skSeed : Node) (tbl : Nat → Nat → NodeM) (pos : Nat) (claim : BitVec 256) :
    AllQueriesBounded (htSignL3Ideal skSeed tbl pos claim) := by
  rw [htSignL3Ideal_eq]; exact htSignL3IdealG_bounded _ skSeed tbl pos claim

/-- Table bound: `(lf / 2^k) ^^^ 1 < 2^(8-k)` for `lf < 2^8`, `k ≤ 7`. -/
theorem l3_sib_lt (lf k : Nat) (hlf : lf < 2 ^ 8) (hk : k ≤ 7) : (lf / 2 ^ k) ^^^ 1 < 2 ^ (8 - k) := by
  have h2 : 2 ≤ 2 ^ (8 - k) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (8 - k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdiv : lf / 2 ^ k < 2 ^ (8 - k) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 8 - k + k = 8 by omega]; exact hlf
  exact Nat.xor_lt_two_pow hdiv (by omega)

theorem l3_lf_lt (pos : Nat) : htLeafIdx pos (3 : Fin 4) < 2 ^ 8 := Nat.mod_lt _ (by positivity)

theorem evalWithAnswerFn_htSignL3Ideal (h : Hash) (skSeed : Node) (tbl : Nat → Nat → NodeM)
    (htbl : TblVals h skSeed tbl) (pos : Nat) (hpos : pos < BGS_POS) (claim : BitVec 256) :
    let lf := htLeafIdx pos (3 : Fin 4)
    let ta := htTreeAddr pos (3 : Fin 4)
    let target := htTargetF h skSeed pos (3 : Fin 4)
    let grSteps := findCtrSteps (fun c => wotsAcceptAns (3 : Fin 4) (h (reqWotsDigest (3 : Fin 4).val lf c ta claim)) target) (htGm (3 : Fin 4) + 1) 0
    let out := evalWithAnswerFn h (htSignL3Ideal skSeed tbl pos claim)
    out.2.1 = grSteps ∧
    out.2.2 = (signHtLayerF h skSeed pos (3 : Fin 4) claim).map (fun p => gcClearTop p.1) ∧
    out.1 = (if (signHtLayerF h skSeed pos (3 : Fin 4) claim).isSome then L3_SIGN_COMPS else 0) + grSteps := by
  dsimp only
  have hlf8 := l3_lf_lt pos
  have hta0 : htTreeAddr pos (3 : Fin 4) = 0#64 := htTreeAddr_top_zero pos hpos
  have htblk : ∀ k : Nat, k ≤ 7 → tbl k ((htLeafIdx pos (3 : Fin 4) / 2 ^ k) ^^^ 1) =
      xmssNodeMF h skSeed (3 : Fin 4) (htTreeAddr pos (3 : Fin 4)) k ((htLeafIdx pos (3 : Fin 4) / 2 ^ k) ^^^ 1) := by
    intro k hk; rw [hta0]; exact htbl k _ hk (l3_sib_lt _ k hlf8 hk)
  have htgt : carryTarget (3 : Fin 4) (tbl 0 (htLeafIdx pos (3 : Fin 4) ^^^ 1)) = htTargetF h skSeed pos (3 : Fin 4) := by
    have h0 := htblk 0 (by norm_num)
    simp only [pow_zero, Nat.div_one] at h0
    unfold htTargetF xmssAuthF authZero
    simp only [pow_zero, Nat.div_one]
    rw [h0]
  unfold htSignL3Ideal
  simp only [evalWithAnswerFn_bind]
  rw [htgt, htCtrCap_eq_gm_succ, evalWithAnswerFn_htGrindIdeal]
  simp only [Nat.zero_add]
  have hfc_def : findWotsCtrF h (3 : Fin 4) (htLeafIdx pos (3 : Fin 4)) (htTreeAddr pos (3 : Fin 4)) claim (htTargetF h skSeed pos (3 : Fin 4)) =
      findCtrAux (fun c => wotsAcceptAns (3 : Fin 4) (h (reqWotsDigest (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) c (htTreeAddr pos (3 : Fin 4)) claim))
        (htTargetF h skSeed pos (3 : Fin 4))) (htGm (3 : Fin 4) + 1) 0 := rfl
  cases hfc : findCtrAux (fun c => wotsAcceptAns (3 : Fin 4) (h (reqWotsDigest (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) c (htTreeAddr pos (3 : Fin 4)) claim))
      (htTargetF h skSeed pos (3 : Fin 4))) (htGm (3 : Fin 4) + 1) 0 with
  | none =>
    have hsnone : signHtLayerF h skSeed pos (3 : Fin 4) claim = none := by
      unfold signHtLayerF; dsimp only [Bind.bind, Option.bind, Pure.pure]; rw [hfc_def, hfc]
    rw [hsnone]
    simp only [Option.map_none, evalWithAnswerFn_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add]
    refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl
  | some ctr =>
    have hssome : signHtLayerF h skSeed pos (3 : Fin 4) claim = some ({
        wots := fun c =>
          let w := merkleWords (h (reqWotsDigest (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) ctr (htTreeAddr pos (3 : Fin 4)) claim))
          wotsChainF h (3 : Fin 4) (htLeafIdx pos (3 : Fin 4)) c.val (htTreeAddr pos (3 : Fin 4)) 0
            (loNodeC (h (reqPrfWots (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) c.val (htTreeAddr pos (3 : Fin 4)) skSeed)))
            (extractDigitC (3 : Fin 4) w.1 w.2 c)
        auth := fun k =>
          if k.val = 0 then carryClear (3 : Fin 4) (xmssAuthF h skSeed (3 : Fin 4) (htTreeAddr pos (3 : Fin 4)) (htLeafIdx pos (3 : Fin 4)) k)
          else xmssAuthF h skSeed (3 : Fin 4) (htTreeAddr pos (3 : Fin 4)) (htLeafIdx pos (3 : Fin 4)) k
        ctr := BitVec.ofNat (htCtrBits (3 : Fin 4)) ctr
      }, xmssRoot256F h skSeed (3 : Fin 4) (htTreeAddr pos (3 : Fin 4))) := by
      unfold signHtLayerF; dsimp only [Bind.bind, Option.bind, Pure.pure]; rw [hfc_def, hfc]
    rw [hssome]
    simp only [Option.map_some, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.isSome_some, ↓reduceIte]
    have hspec := findCtrAux_spec _ (htGm (3 : Fin 4) + 1) 0 ctr hfc
    have hacc : wotsAcceptAns (3 : Fin 4) (h (reqWotsDigest (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) ctr (htTreeAddr pos (3 : Fin 4)) claim))
        (htTargetF h skSeed pos (3 : Fin 4)) = true := hspec.2.2.1
    have hval : wotsValidC (3 : Fin 4) (merkleWords (h (reqWotsDigest (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) ctr (htTreeAddr pos (3 : Fin 4)) claim))).1
        (merkleWords (h (reqWotsDigest (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) ctr (htTreeAddr pos (3 : Fin 4)) claim))).2 = true := by
      unfold wotsAcceptAns wotsAcceptC at hacc
      exact (Bool.and_eq_true _ _ |>.mp hacc).1
    have hleaf := (evalWithAnswerFn_wotsLeafSignIdeal h skSeed (3 : Fin 4) (htLeafIdx pos (3 : Fin 4))
      (htTreeAddr pos (3 : Fin 4)) true
      (fun c => extractDigitC (3 : Fin 4) (merkleWords (h (reqWotsDigest (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) ctr (htTreeAddr pos (3 : Fin 4)) claim))).1
        (merkleWords (h (reqWotsDigest (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) ctr (htTreeAddr pos (3 : Fin 4)) claim))).2 c)
      (fun _ c => extractDigitC_le_max (3 : Fin 4) _ _ hval c)).2 rfl
    refine ⟨by first | trivial | rfl, ?_, by first | trivial | rfl⟩
    congr 1
    unfold gcClearTop
    dsimp only
    congr 1
    · funext c; exact hleaf c
    · funext k
      have hk8 : k.val < 8 := k.isLt
      by_cases hk0 : k.val = 0
      · have hk7 : ¬ k.val = 7 := by omega
        rw [if_pos hk0, if_neg hk7, if_pos hk0]
        unfold xmssAuthF
        have h0 := htblk 0 (by norm_num)
        simp only [pow_zero, Nat.div_one] at h0
        rw [hk0]; simp only [pow_zero, Nat.div_one]; rw [h0]
      · by_cases hk7 : k.val = 7
        · rw [if_neg hk0, if_pos hk7, if_pos hk7, if_neg hk0]
          unfold xmssAuthF
          rw [hk7, htblk 7 (by norm_num)]
        · rw [if_neg hk0, if_neg hk7, if_neg hk7, if_neg hk0]
          unfold xmssAuthF
          rw [htblk k.val (by omega)]

/-! ### Section 2: code slices of `gc_l3` -/

theorem l3Sub (k n : Nat) (blk : List (BitVec 32))
    (h : blk = (SG_CODE_gc_l3.drop k).take n) (hle : k + n ≤ 118) :
    CodeAt signImage (SG_PC_gc_l3 + BitVec.ofNat 64 (4 * k)) blk := by
  rw [h]; exact CodeAt.sub codeAt_SG_gc_l3 k n hle

theorem l3_eq_LHdr : hsBlkLHdr = (SG_CODE_gc_l3.drop 0).take 20 := by decide +kernel
theorem l3_eq_Auth0St : hsBlkAuth0St = (SG_CODE_gc_l3.drop 26).take 5 := by decide +kernel
theorem l3_eq_Tgt : hsBlkTgt = (SG_CODE_gc_l3.drop 31).take 9 := by decide +kernel
theorem l3_eq_DigCp0 : hsBlkDigCp0 = (SG_CODE_gc_l3.drop 40).take 2 := by decide +kernel
theorem l3_eq_DigCp1 : hsBlkDigCp1 = (SG_CODE_gc_l3.drop 42).take 2 := by decide +kernel
theorem l3_eq_DigCp2 : hsBlkDigCp2 = (SG_CODE_gc_l3.drop 44).take 2 := by decide +kernel
theorem l3_eq_DigCp3 : hsBlkDigCp3 = (SG_CODE_gc_l3.drop 46).take 9 := by decide +kernel
theorem l3_eq_GrInit : hsBlkGrInit = (SG_CODE_gc_l3.drop 55).take 1 := by decide +kernel
theorem l3_eq_GrPre : hsBlkGrPre = (SG_CODE_gc_l3.drop 56).take 9 := by decide +kernel
theorem l3_eq_GrWed : hsBlkGrWed = (SG_CODE_gc_l3.drop 66).take 3 := by decide +kernel
theorem l3_eq_GrBr : hsBlkGrBr = (SG_CODE_gc_l3.drop 70).take 1 := by decide +kernel
theorem l3_eq_GrInc : hsBlkGrInc = (SG_CODE_gc_l3.drop 71).take 2 := by decide +kernel
theorem l3_eq_CtrSt : hsBlkCtrSt = (SG_CODE_gc_l3.drop 75).take 6 := by decide +kernel

def l3BlkTa : List (BitVec 32) := (SG_CODE_gc_l3.drop 20).take 3
def l3BlkTb : List (BitVec 32) := (SG_CODE_gc_l3.drop 23).take 3
def l3BlkGrFail : List (BitVec 32) := (SG_CODE_gc_l3.drop 73).take 2
def l3BlkArgs : List (BitVec 32) := (SG_CODE_gc_l3.drop 81).take 4
def l3BlkAInit : List (BitVec 32) := (SG_CODE_gc_l3.drop 86).take 2
def l3BlkA1a : List (BitVec 32) := (SG_CODE_gc_l3.drop 88).take 6
def l3BlkA1b : List (BitVec 32) := (SG_CODE_gc_l3.drop 94).take 4
def l3BlkA2 : List (BitVec 32) := (SG_CODE_gc_l3.drop 98).take 3
def l3BlkA3 : List (BitVec 32) := (SG_CODE_gc_l3.drop 101).take 2
def l3BlkA4 : List (BitVec 32) := (SG_CODE_gc_l3.drop 103).take 2
def l3BlkA5a : List (BitVec 32) := (SG_CODE_gc_l3.drop 105).take 5
def l3BlkA5b : List (BitVec 32) := (SG_CODE_gc_l3.drop 110).take 6
def l3BlkExit : List (BitVec 32) := (SG_CODE_gc_l3.drop 116).take 2

shrincs_block l3SymTa := symRun {} l3BlkTa 0x1000#64 6
shrincs_block l3SymTb := symRun {} l3BlkTb 0x1000#64 6
shrincs_block l3SymGrFail := symRun {} l3BlkGrFail 0x1000#64 4
shrincs_block l3SymArgs := symRun {} l3BlkArgs 0x1000#64 6
shrincs_block l3SymAInit := symRun {} l3BlkAInit 0x1000#64 4
shrincs_block l3SymA1a := symRun {} l3BlkA1a 0x1000#64 8
shrincs_block l3SymA1b := symRun {} l3BlkA1b 0x1000#64 6
shrincs_block l3SymA2 := symRun {} l3BlkA2 0x1000#64 5
shrincs_block l3SymA3 := symRun {} l3BlkA3 0x1000#64 4
shrincs_block l3SymA4 := symRun {} l3BlkA4 0x1000#64 4
shrincs_block l3SymA5a := symRun {} l3BlkA5a 0x1000#64 7
shrincs_block l3SymA5b := symRun {} l3BlkA5b 0x1000#64 8
shrincs_block l3SymExit := symRun {} l3BlkExit 0x1000#64 4

theorem l3IndepTa : allPcIndep l3BlkTa = true := rfl
theorem l3IndepTb : allPcIndep l3BlkTb = true := rfl
theorem l3IndepGrFail : allPcIndep l3BlkGrFail = true := rfl
theorem l3IndepArgs : allPcIndep l3BlkArgs = true := rfl
theorem l3IndepAInit : allPcIndep l3BlkAInit = true := rfl
theorem l3IndepA1a : allPcIndep l3BlkA1a = true := rfl
theorem l3IndepA1b : allPcIndep l3BlkA1b = true := rfl
theorem l3IndepA2 : allPcIndep l3BlkA2 = true := rfl
theorem l3IndepA3 : allPcIndep l3BlkA3 = true := rfl
theorem l3IndepA4 : allPcIndep l3BlkA4 = true := rfl
theorem l3IndepA5a : allPcIndep l3BlkA5a = true := rfl
theorem l3IndepA5b : allPcIndep l3BlkA5b = true := rfl
theorem l3IndepExit : allPcIndep l3BlkExit = true := rfl

theorem l3MemNilTa : l3SymTa.res.st.mem = [] := rfl
theorem l3MemNilTb : l3SymTb.res.st.mem = [] := rfl
theorem l3MemNilGrFail : l3SymGrFail.res.st.mem = [] := rfl
theorem l3MemNilArgs : l3SymArgs.res.st.mem = [] := rfl
theorem l3MemNilAInit : l3SymAInit.res.st.mem = [] := rfl
theorem l3MemNilA1a : l3SymA1a.res.st.mem = [] := rfl
theorem l3MemNilA1b : l3SymA1b.res.st.mem = [] := rfl
theorem l3MemNilA2 : l3SymA2.res.st.mem = [] := rfl
theorem l3MemNilA3 : l3SymA3.res.st.mem = [] := rfl
theorem l3MemNilA4 : l3SymA4.res.st.mem = [] := rfl
theorem l3MemNilA5a : l3SymA5a.res.st.mem = [] := rfl
theorem l3MemNilExit : l3SymExit.res.st.mem = [] := rfl


/-! ### Section 3: bit helpers and the 8-step auth copy loop (`+88..+115`) -/

theorem l3_clear_rv64 (x : Word) (n : Nat) (hn : n ≤ 16) :
    (x >>> n) <<< n = x &&& ~~~(BitVec.ofNat 64 (2 ^ n - 1)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hpow : 2 ^ n - 1 < 2 ^ 64 := by
    have : 2 ^ n ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hn
    omega
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    Nat.testBit_two_pow_sub_one]
  by_cases hlt : i < n
  · simp [hlt]
  · simp [hlt, show n + (i - n) = i by omega]

theorem l3_carry (l : Fin 4) (v : NodeM) : (v.1 >>> htP l) <<< htP l = (carryClear l v).1 :=
  l3_clear_rv64 v.1 (htP l) (htP_le_16 l)

theorem l3_gc (v : NodeM) : (v.1 >>> 16) <<< 16 = (gcClear v).1 :=
  l3_clear_rv64 v.1 16 le_rfl

/-- The value stored to `NARR[htAuthBase 3 + j]` by iteration `j` of the auth loop. -/
def l3AuthVal (l : Fin 4) (tbl : Nat → Nat → NodeM) (lf j : Nat) : NodeM :=
  if j = 0 then carryClear l (tbl 0 (lf ^^^ 1))
  else if j = 7 then gcClear (tbl 7 ((lf / 2 ^ 7) ^^^ 1))
  else tbl j ((lf / 2 ^ j) ^^^ 1)

theorem l3AuthVal_snd (l : Fin 4) (tbl : Nat → Nat → NodeM) (lf k : Nat) :
    (l3AuthVal l tbl lf k).2 = (tbl k ((lf / 2 ^ k) ^^^ 1)).2 := by
  unfold l3AuthVal
  by_cases hk0 : k = 0
  · subst hk0; simp [carryClear]
  · by_cases hk7 : k = 7
    · subst hk7; simp [gcClear]
    · simp [hk0, hk7]

theorem l3_auth_iter (l : Fin 4) (hl : l = 3) (tbl : Nat → Nat → NodeM) (lf k : Nat)
    (hlf : lf < 2 ^ 8) (hk : k < 8) (s : MachineState)
    (hpc : s.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 88))
    (h9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 lf)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 (2 ^ (8 - k)))
    (h25 : s.getReg .x25 = BitVec.ofNat 64 k)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 (htH l))
    (htb : TblAt s tbl) (hro : RodataAt s) :
    ∃ st cyc t, st ≤ 30 ∧ cyc ≤ 30 ∧ Steps signImage s st cyc t ∧
      t.pc = (if k + 1 < 8 then SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 88) else SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 116)) ∧
      NarrNodeM t (htAuthBase l + k) (l3AuthVal l tbl lf k) ∧
      t.getReg .x24 = BitVec.ofNat 64 (2 ^ (8 - (k + 1))) ∧
      t.getReg .x25 = BitVec.ofNat 64 (k + 1) ∧
      RegsPreserved [.x5, .x6, .x7, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(ADDR_NARR.toNat + 32 * (htAuthBase l + k), ADDR_NARR.toNat + 32 * (htAuthBase l + k + 1))] s t := by
  have hH : htH l = 8 := by subst hl; rfl
  have hAB : htAuthBase l = 169 := by subst hl; rfl
  have hj : (lf / 2 ^ k) ^^^ 1 < 2 ^ (8 - k) := l3_sib_lt lf k hlf (by omega)
  have hpow_le : 2 ^ (8 - k) ≤ 256 := by
    calc 2 ^ (8 - k) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 256 := by norm_num
  have hpow1_le : 2 ^ (8 - (k + 1)) ≤ 256 := by
    calc 2 ^ (8 - (k + 1)) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 256 := by norm_num
  have hidx := tblIdx_bounds k ((lf / 2 ^ k) ^^^ 1) (by omega) hj
  have hTn := htb k ((lf / 2 ^ k) ^^^ 1) (by omega) hj
  have hk64 : k < 2 ^ 64 := by omega
  have hsh_k : (BitVec.ofNat 64 k).toNat % 64 = k := by
    rw [bv_ofNat_toNat_of_lt hk64, Nat.mod_eq_of_lt (by omega)]
  -- `+88..+93`: t0 = TBL_BASE + 32 * tblIdx k ((lf >> k) ^ 1)
  have hstA1a := symRun_reloc l3SymA1a l3IndepA1a (l3Sub 88 6 l3BlkA1a rfl (by decide)) s hpc
    (by simp [Result.obligs, l3SymA1a.res, Oblig.all])
  set s1 := l3SymA1a.res.st.toState s (l3SymA1a.res.pc.eval s + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 88)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 94) := by
    rw [hs1, SymState.toState_pc]; simp only [l3SymA1a.res, E.eval]; decide
  have hreg1 : RegsPreserved [.x5, .x6] s s1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil l3MemNilA1a s _
  have hs1_5 : s1.getReg .x5 = TBL_BASE + BitVec.ofNat 64 (32 * tblIdx k ((lf / 2 ^ k) ^^^ 1)) := by
    rw [hs1, SymState.toState_getReg]
    simp only [l3SymA1a.res, RegFile.get, E.eval, BinOp.eval, h18, h24, h25, hsh_k,
      show (5#64 : Word).toNat % 64 = 5 from rfl]
    apply BitVec.eq_of_toNat_eq
    have hshr : (BitVec.ofNat 64 lf >>> k).toNat = lf / 2 ^ k := bv_shr_ofNat_toNat lf k (by omega)
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_xor, hshr, BitVec.toNat_ofNat, TBL_BASE,
      tblIdx, Nat.shiftLeft_eq, show (1 : Nat) % 2 ^ 64 = 1 from by norm_num]
    omega
  -- `+94..+97`: load the table node, branch on `k = 0`
  have ha8 : TBL_BASE + BitVec.ofNat 64 (32 * tblIdx k ((lf / 2 ^ k) ^^^ 1)) + 8#64 =
      TBL_BASE + BitVec.ofNat 64 (32 * tblIdx k ((lf / 2 ^ k) ^^^ 1) + 8) := by rw [BitVec.add_assoc, bv_ofNat_add]
  have ha16 : TBL_BASE + BitVec.ofNat 64 (32 * tblIdx k ((lf / 2 ^ k) ^^^ 1)) + 16#64 =
      TBL_BASE + BitVec.ofNat 64 (32 * tblIdx k ((lf / 2 ^ k) ^^^ 1) + 16) := by rw [BitVec.add_assoc, bv_ofNat_add]
  have hstA1b := symRun_reloc l3SymA1b l3IndepA1b (l3Sub 94 4 l3BlkA1b rfl (by decide)) s1 hs1_pc
    (by simp only [Result.obligs, l3SymA1b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_5, BitVec.add_zero]
        refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;>
          (simp only [TBL_BASE, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
  set s2 := l3SymA1b.res.st.toState s1 (l3SymA1b.res.pc.eval s1 + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 94)) - 0x1000#64)) with hs2
  have hreg2 : RegsPreserved [.x28, .x29, .x30] s1 s2 := SymState.regsPreserved (by decide) s1 _
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil l3MemNilA1b s1 _
  have hs2_28 : s2.getReg .x28 = (tbl k ((lf / 2 ^ k) ^^^ 1)).1 := by
    rw [hs2, SymState.toState_getReg]
    simp only [l3SymA1b.res, RegFile.get, E.eval, hs1_5, hmem1]
    exact hTn.1
  have hs2_29 : s2.getReg .x29 = (tbl k ((lf / 2 ^ k) ^^^ 1)).2.1.zeroExtend 64 := by
    rw [hs2, SymState.toState_getReg]
    simp only [l3SymA1b.res, RegFile.get, E.eval, BinOp.eval, hs1_5, hmem1, ha8]
    exact hTn.2.1
  have hs2_30 : s2.getReg .x30 = quint64 (tbl k ((lf / 2 ^ k) ^^^ 1)).2.2 := by
    rw [hs2, SymState.toState_getReg]
    simp only [l3SymA1b.res, RegFile.get, E.eval, BinOp.eval, hs1_5, hmem1, ha16]
    exact hTn.2.2
  have hs1_25 : s1.getReg .x25 = BitVec.ofNat 64 k := (hreg1 .x25 (by decide)).trans h25
  have hs2_pc : s2.pc = if k = 0 then SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 98) else SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 101) := by
    rw [hs2, SymState.toState_pc]
    by_cases hk0 : k = 0
    · simp only [l3SymA1b.res, E.eval, CmpOp.eval, hs1_25, hk0]; decide
    · have hne0 : (BitVec.ofNat 64 k != 0#64) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      rw [if_neg hk0]
      simp only [l3SymA1b.res, E.eval, CmpOp.eval, hs1_25, hne0, ↓reduceIte]; decide
  -- `+98..+100` (k = 0 only): clear the carry bits
  have hoff88 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 88#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 11) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hP_mem : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 11)) = BitVec.ofNat 64 (htP l) := by
    simpa [htParamField] using hro.htParam l ⟨11, by decide⟩
  have hs2_9 : s2.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) :=
    (hreg2 .x9 (by decide)).trans ((hreg1 .x9 (by decide)).trans h9)
  have hclr1 : ∃ stC cycC s3, stC ≤ 3 ∧ cycC ≤ 3 ∧ Steps signImage s2 stC cycC s3 ∧
      s3.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 101) ∧
      s3.getReg .x28 = (if k = 0 then carryClear l (tbl k ((lf / 2 ^ k) ^^^ 1)) else tbl k ((lf / 2 ^ k) ^^^ 1)).1 ∧
      RegsPreserved [.x28, .x31] s2 s3 ∧ (∀ a, s3.getMem a = s2.getMem a) := by
    by_cases hk0 : k = 0
    · have hs2_pc' : s2.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 98) := by rw [hs2_pc, if_pos hk0]
      have hstClr := symRun_reloc l3SymA2 l3IndepA2 (l3Sub 98 3 l3BlkA2 rfl (by decide)) s2 hs2_pc'
        (by simp only [Result.obligs, l3SymA2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_9, hoff88]
            fin_cases l <;> decide)
      set s3 := l3SymA2.res.st.toState s2 (l3SymA2.res.pc.eval s2 + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 98)) - 0x1000#64)) with hs3
      have hsh_P : (BitVec.ofNat 64 (htP l)).toNat % 64 = htP l := by fin_cases l <;> decide
      refine ⟨3, 3, s3, le_rfl, le_rfl, Steps.of_eq hstClr rfl rfl,
        by rw [hs3, SymState.toState_pc]; simp only [l3SymA2.res, E.eval]; decide,
        ?_, SymState.regsPreserved (by decide) s2 _, SymState.memEq_of_nil l3MemNilA2 s2 _⟩
      rw [hs3, SymState.toState_getReg]
      simp only [l3SymA2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs2_9, hs2_28, hoff88, hmem2, hmem1,
        hP_mem, hsh_P, if_pos hk0]
      exact l3_carry l _
    · have hs2_pc' : s2.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 101) := by rw [hs2_pc, if_neg hk0]
      exact ⟨0, 0, s2, by omega, by omega, Steps.refl s2, hs2_pc', by rw [if_neg hk0]; exact hs2_28,
        RegsPreserved.refl _ _, fun _ => rfl⟩
  obtain ⟨stC, cycC, s3, hstC_le, hcycC_le, hstC, hs3_pc, hs3_28, hregC, hmemC⟩ := hclr1
  -- `+101..+102`: branch on `k = 7`
  have hstA3 := symRun_reloc l3SymA3 l3IndepA3 (l3Sub 101 2 l3BlkA3 rfl (by decide)) s3 hs3_pc
    (by simp [Result.obligs, l3SymA3.res, Oblig.all])
  set s4 := l3SymA3.res.st.toState s3 (l3SymA3.res.pc.eval s3 + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 101)) - 0x1000#64)) with hs4
  have hreg4 : RegsPreserved [.x31] s3 s4 := SymState.regsPreserved (by decide) s3 _
  have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil l3MemNilA3 s3 _
  have hs3_25 : s3.getReg .x25 = BitVec.ofNat 64 k :=
    (hregC .x25 (by decide)).trans ((hreg2 .x25 (by decide)).trans hs1_25)
  have hs4_pc : s4.pc = if k = 7 then SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 103) else SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 105) := by
    rw [hs4, SymState.toState_pc]
    by_cases hk7 : k = 7
    · simp only [l3SymA3.res, E.eval, CmpOp.eval, hs3_25, hk7]; decide
    · have hne7 : (BitVec.ofNat 64 k != 7#64) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      rw [if_neg hk7]
      simp only [l3SymA3.res, E.eval, CmpOp.eval, hs3_25, hne7, ↓reduceIte]; decide
  -- `+103..+104` (k = 7 only): clear the 16 gate bits
  have hs4_28 : s4.getReg .x28 = (if k = 0 then carryClear l (tbl k ((lf / 2 ^ k) ^^^ 1)) else tbl k ((lf / 2 ^ k) ^^^ 1)).1 :=
    (hreg4 .x28 (by decide)).trans hs3_28
  have hclr2 : ∃ stD cycD s5, stD ≤ 2 ∧ cycD ≤ 2 ∧ Steps signImage s4 stD cycD s5 ∧
      s5.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 105) ∧
      s5.getReg .x28 = (l3AuthVal l tbl lf k).1 ∧
      RegsPreserved [.x28] s4 s5 ∧ (∀ a, s5.getMem a = s4.getMem a) := by
    by_cases hk7 : k = 7
    · have hs4_pc' : s4.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 103) := by rw [hs4_pc, if_pos hk7]
      have hstG := symRun_reloc l3SymA4 l3IndepA4 (l3Sub 103 2 l3BlkA4 rfl (by decide)) s4 hs4_pc'
        (by simp [Result.obligs, l3SymA4.res, Oblig.all])
      set s5 := l3SymA4.res.st.toState s4 (l3SymA4.res.pc.eval s4 + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 103)) - 0x1000#64)) with hs5
      refine ⟨2, 2, s5, le_rfl, le_rfl, Steps.of_eq hstG rfl rfl,
        by rw [hs5, SymState.toState_pc]; simp only [l3SymA4.res, E.eval]; decide,
        ?_, SymState.regsPreserved (by decide) s4 _, SymState.memEq_of_nil l3MemNilA4 s4 _⟩
      have hk0 : ¬ k = 0 := by omega
      rw [hs5, SymState.toState_getReg]
      simp only [l3SymA4.res, RegFile.get, E.eval, BinOp.eval, hs4_28, if_neg hk0,
        show (16#64 : Word).toNat % 64 = 16 from rfl]
      unfold l3AuthVal; rw [if_neg hk0, if_pos hk7, hk7]
      exact l3_gc _
    · have hs4_pc' : s4.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 105) := by rw [hs4_pc, if_neg hk7]
      refine ⟨0, 0, s4, by omega, by omega, Steps.refl s4, hs4_pc', ?_, RegsPreserved.refl _ _, fun _ => rfl⟩
      rw [hs4_28]; unfold l3AuthVal
      by_cases hk0 : k = 0
      · rw [if_pos hk0, if_pos hk0, hk0]; simp only [pow_zero, Nat.div_one]
      · rw [if_neg hk0, if_neg hk0, if_neg hk7]
  obtain ⟨stD, cycD, s5, hstD_le, hcycD_le, hstD, hs5_pc, hs5_28, hregD, hmemD⟩ := hclr2
  -- `+105..+109`: t1 = NARR + 32 * (authBase + k)
  have hs5_9 : s5.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) :=
    (hregD .x9 (by decide)).trans ((hreg4 .x9 (by decide)).trans ((hregC .x9 (by decide)).trans hs2_9))
  have hs5_25 : s5.getReg .x25 = BitVec.ofNat 64 k :=
    (hregD .x25 (by decide)).trans ((hreg4 .x25 (by decide)).trans hs3_25)
  have hoff120 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 120#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 15) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hAB_mem : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 15)) = BitVec.ofNat 64 (htAuthBase l) := by
    simpa [htParamField] using hro.htParam l ⟨15, by decide⟩
  have hmem5s : ∀ a, s5.getMem a = s.getMem a := fun a => by rw [hmemD, hmem4, hmemC, hmem2, hmem1]
  have hstA5a := symRun_reloc l3SymA5a l3IndepA5a (l3Sub 105 5 l3BlkA5a rfl (by decide)) s5 hs5_pc
    (by simp only [Result.obligs, l3SymA5a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs5_9, hoff120]
        fin_cases l <;> decide)
  set s6 := l3SymA5a.res.st.toState s5 (l3SymA5a.res.pc.eval s5 + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 105)) - 0x1000#64)) with hs6
  have hs6_pc : s6.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 110) := by
    rw [hs6, SymState.toState_pc]; simp only [l3SymA5a.res, E.eval]; decide
  have hreg6 : RegsPreserved [.x6, .x7] s5 s6 := SymState.regsPreserved (by decide) s5 _
  have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil l3MemNilA5a s5 _
  have hAB_lt : htAuthBase l + k < 178 := by omega
  have hs6_6 : s6.getReg .x6 = ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k)) := by
    rw [hs6, SymState.toState_getReg]
    simp only [l3SymA5a.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs5_9, hs5_25, hoff120, hmem5s, hAB_mem,
      show (5#64 : Word).toNat % 64 = 5 from rfl]
    rw [bv_ofNat_add]; apply BitVec.eq_of_toNat_eq
    simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  -- `+110..+115`: store, s8 >>= 1, s9 += 1, loop branch
  have hs6_28 : s6.getReg .x28 = (l3AuthVal l tbl lf k).1 := (hreg6 .x28 (by decide)).trans hs5_28
  have hs6_29 : s6.getReg .x29 = (l3AuthVal l tbl lf k).2.1.zeroExtend 64 := by
    rw [hreg6 .x29 (by decide), hregD .x29 (by decide), hreg4 .x29 (by decide), hregC .x29 (by decide), hs2_29,
      l3AuthVal_snd]
  have hs6_30 : s6.getReg .x30 = quint64 (l3AuthVal l tbl lf k).2.2 := by
    rw [hreg6 .x30 (by decide), hregD .x30 (by decide), hreg4 .x30 (by decide), hregC .x30 (by decide), hs2_30,
      l3AuthVal_snd]
  have hs6_24 : s6.getReg .x24 = BitVec.ofNat 64 (2 ^ (8 - k)) := by
    rw [hreg6 .x24 (by decide), hregD .x24 (by decide), hreg4 .x24 (by decide), hregC .x24 (by decide),
      hreg2 .x24 (by decide), hreg1 .x24 (by decide), h24]
  have hs6_25 : s6.getReg .x25 = BitVec.ofNat 64 k := (hreg6 .x25 (by decide)).trans hs5_25
  have hs6_27 : s6.getReg .x27 = 8#64 := by
    rw [hreg6 .x27 (by decide), hregD .x27 (by decide), hreg4 .x27 (by decide), hregC .x27 (by decide),
      hreg2 .x27 (by decide), hreg1 .x27 (by decide), h27, hH]
  have hb8 : ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k)) + 8#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k) + 8) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hb16 : ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k)) + 16#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k) + 16) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hstA5b := symRun_reloc l3SymA5b l3IndepA5b (l3Sub 110 6 l3BlkA5b rfl (by decide)) s6 hs6_pc
    (by simp only [Result.obligs, l3SymA5b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs6_6, hb8, hb16, BitVec.add_zero]
        refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;>
          (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
  set t := l3SymA5b.res.st.toState s6 (l3SymA5b.res.pc.eval s6 + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 110)) - 0x1000#64)) with ht
  have hregSt : RegsPreserved [.x24, .x25] s6 t := SymState.regsPreserved (by decide) s6 _
  have hmemSt : MemEqOutside [(ADDR_NARR.toNat + 32 * (htAuthBase l + k), ADDR_NARR.toNat + 32 * (htAuthBase l + k + 1))] s6 t := by
    rw [ht]; apply SymState.memEqOutside s6 _
    intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * (htAuthBase l + k), ADDR_NARR.toNat + 32 * (htAuthBase l + k + 1)) (by simp)
    simp only [l3SymA5b.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, hs6_6, hb8, hb16, BitVec.add_zero] at heq
       have hto := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 hto; omega)
  have hne08 : ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k) + 8) := by
    intro h; have hto := congrArg BitVec.toNat h; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
  have hne016 : ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k) + 16) := by
    intro h; have hto := congrArg BitVec.toNat h; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
  have hne816 : ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k) + 8) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k) + 16) := by
    intro h; have hto := congrArg BitVec.toNat h; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
  have hadd1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := bv_ofNat_add k 1
  have hult_eq : (BitVec.ofNat 64 (k + 1)).ult 8#64 = decide (k + 1 < 8) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (8#64 : Word).toNat = 8 from rfl]
  have ht_pc : t.pc = (if k + 1 < 8 then SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 88) else SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 116)) := by
    rw [ht, SymState.toState_pc]
    by_cases hk1 : k + 1 < 8
    · have hc : decide (k + 1 < 8) = true := decide_eq_true hk1
      rw [if_pos hk1]
      simp only [l3SymA5b.res, E.eval, BinOp.eval, CmpOp.eval, hs6_25, hs6_27, hadd1, hult_eq, hc, ↓reduceIte]; decide
    · have hc : decide (k + 1 < 8) = false := decide_eq_false hk1
      rw [if_neg hk1]
      simp only [l3SymA5b.res, E.eval, BinOp.eval, CmpOp.eval, hs6_25, hs6_27, hadd1, hult_eq, hc,
        Bool.false_eq_true, ↓reduceIte]; decide
  have ht_24 : t.getReg .x24 = BitVec.ofNat 64 (2 ^ (8 - (k + 1))) := by
    rw [ht, SymState.toState_getReg]
    simp only [l3SymA5b.res, RegFile.get, E.eval, BinOp.eval, hs6_24, show (1#64 : Word).toNat % 64 = 1 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [bv_shr_ofNat_toNat _ 1 (by omega), bv_ofNat_toNat_of_lt (by omega)]
    have h8k : 8 - k = (8 - (k + 1)) + 1 := by omega
    rw [h8k, pow_succ, pow_one]; omega
  have ht_25 : t.getReg .x25 = BitVec.ofNat 64 (k + 1) := by
    rw [ht, SymState.toState_getReg]
    simp only [l3SymA5b.res, RegFile.get, E.eval, BinOp.eval, hs6_25, hadd1]
  refine ⟨_, _, t, ?_, ?_,
    ((((((hstA1a.trans hstA1b).trans hstC).trans hstA3).trans hstD).trans hstA5a).trans hstA5b),
    ht_pc, ⟨?_, ?_, ?_⟩, ht_24, ht_25, ?_, ?_⟩
  · simp only [l3SymA1a.res, l3SymA1b.res, l3SymA3.res, l3SymA5a.res, l3SymA5b.res]; omega
  · simp only [l3SymA1a.res, l3SymA1b.res, l3SymA3.res, l3SymA5a.res, l3SymA5b.res]; omega
  · rw [ht, SymState.toState_getMem]
    simp only [l3SymA5b.res, memEval, Addr.eval, E.eval, hs6_6, hb8, hb16, BitVec.add_zero, if_neg hne016, if_neg hne08,
      ↓reduceIte, hs6_28]
  · rw [ht, SymState.toState_getMem]
    simp only [l3SymA5b.res, memEval, Addr.eval, E.eval, hs6_6, hb8, hb16, BitVec.add_zero, if_neg hne816, ↓reduceIte, hs6_29]
  · rw [ht, SymState.toState_getMem]
    simp only [l3SymA5b.res, memEval, Addr.eval, E.eval, hs6_6, hb8, hb16, BitVec.add_zero, ↓reduceIte, hs6_30]
  · intro r hr
    rw [hregSt r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg6 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregD r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg4 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregC r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    rw [hmemSt a ha, hmem6, hmem5s]

theorem l3_auth_loop (l : Fin 4) (hl : l = 3) (tbl : Nat → Nat → NodeM) (lf : Nat) (hlf : lf < 2 ^ 8) :
    ∀ (rem k : Nat), k + rem = 8 → 0 < rem → ∀ (s : MachineState),
      s.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 88) →
      s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) →
      s.getReg .x18 = BitVec.ofNat 64 lf →
      s.getReg .x24 = BitVec.ofNat 64 (2 ^ (8 - k)) →
      s.getReg .x25 = BitVec.ofNat 64 k →
      s.getReg .x27 = BitVec.ofNat 64 (htH l) →
      TblAt s tbl → RodataAt s →
      ∃ st cyc t, st ≤ 30 * rem ∧ cyc ≤ 30 * rem ∧ Steps signImage s st cyc t ∧
        t.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 116) ∧
        (∀ j, k ≤ j → j < 8 → NarrNodeM t (htAuthBase l + j) (l3AuthVal l tbl lf j)) ∧
        RegsPreserved [.x5, .x6, .x7, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * (htAuthBase l + k), ADDR_NARR.toNat + 32 * (htAuthBase l + 8))] s t := by
  have hAB : htAuthBase l = 169 := by subst hl; rfl
  intro rem; induction rem with
  | zero => intro k _ h0; omega
  | succ m ih =>
    intro k hkm _ s hpc h9 h18 h24 h25 h27 htb hro
    have hk : k < 8 := by omega
    obtain ⟨st1, cyc1, s1, hst1_le, hcyc1_le, hst1, hs1_pc, hnarr1, hs1_24, hs1_25, hreg1, hmem1⟩ :=
      l3_auth_iter l hl tbl lf k hlf hk s hpc h9 h18 h24 h25 h27 htb hro
    by_cases hk1 : k + 1 < 8
    · rw [if_pos hk1] at hs1_pc
      have htb1 : TblAt s1 tbl := htb.of_memEqOutside hmem1 (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; left
        simp only [ADDR_NARR, BitVec.toNat_ofNat, TBL_LO]; omega)
      have hro1 : RodataAt s1 := hro.of_memEqOutside hmem1 (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng
        simp only [ADDR_NARR, BitVec.toNat_ofNat, RODATA_LO]; omega)
      obtain ⟨st2, cyc2, t, hst2_le, hcyc2_le, hst2, ht_pc, hnarr2, hreg2, hmem2⟩ :=
        ih (k + 1) (by omega) (by omega) s1 hs1_pc
          ((hreg1 .x9 (by decide)).trans h9) ((hreg1 .x18 (by decide)).trans h18) hs1_24 hs1_25
          ((hreg1 .x27 (by decide)).trans h27) htb1 hro1
      refine ⟨st1 + st2, cyc1 + cyc2, t, by rw [Nat.mul_succ]; omega, by rw [Nat.mul_succ]; omega,
        hst1.trans hst2, ht_pc, ?_, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hjk : j = k
        · subst hjk
          exact hs_narrM_pres hnarr1 hmem2 (by omega) (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; right; dsimp only; omega)
        · exact hnarr2 j (by omega) hj2
      · exact fun r hr => (hreg2 r hr).trans (hreg1 r hr)
      · intro a ha
        have hA := ha _ (List.mem_singleton_self _)
        dsimp only at hA
        rw [hmem2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; dsimp only; omega),
          hmem1 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; dsimp only; omega)]
    · rw [if_neg hk1] at hs1_pc
      have hk7 : k = 7 := by omega
      refine ⟨st1, cyc1, s1, by omega, by omega, hst1, hs1_pc, ?_, hreg1, ?_⟩
      · intro j hj1 hj2
        have hjk : j = k := by omega
        subst hjk; exact hnarr1
      · intro a ha
        have hA := ha _ (List.mem_singleton_self _)
        dsimp only at hA
        exact hmem1 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; dsimp only; omega)

/-! ### Section 4: the WOTS digest grind of `gc_l3` (`+56..+74`, = ht_sign `[66..84]` re-based) -/

theorem l3_grind_spec (l : Fin 4) (lf : Nat) (hlf : lf < 1024)
    (ta : Word) (claim : BitVec 256) (target : Nat) (htgt : target < 2 ^ 64) :
    ∀ (rem ctr acc : Nat) (_hcr : ctr + rem = htCtrCap l) (_hpos : 0 < rem) (s : MachineState),
      s.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 56) →
      s.getReg .x8 = BitVec.ofNat 64 l.val →
      s.getReg .x20 = BitVec.ofNat 64 ctr →
      s.getReg .x21 = BitVec.ofNat 64 (htCtrCap l) →
      s.getReg .x22 = BitVec.ofNat 64 target →
      s.getReg .x23 = ((BitVec.ofNat 64 l.val <<< 8) ||| 36#64) ||| (BitVec.ofNat 64 lf <<< 12) →
      HBufWotsDigReady s ta claim →
      RodataAt s →
      F5d.DenseAt s →
      SimRun signImage s
        (htGrindIdeal l lf ta claim target rem ctr acc)
        (60 * rem + denseEvalSteps l)
        (fun t res c =>
          acc < res.1 ∧ res.1 - acc ≤ rem ∧
          c.blocks = res.1 - acc ∧
          c.calls = res.1 - acc ∧
          c.steps ≤ 60 * (res.1 - acc) + denseEvalSteps l ∧
          c.cycles ≤ 200 * (res.1 - acc) + denseEvalCycles l ∧
          RegsPreserved hsGrindClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x1500, 0x1600)] s t ∧
          match res.2 with
          | none => t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 181) ∧ t.getReg .x10 = 1#64
          | some (cFound, ans) =>
              t.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 75) ∧
              t.getReg .x20 = BitVec.ofNat 64 cFound ∧
              cFound < htCtrCap l ∧
              wotsAcceptAns l ans target = true ∧
              WotsDigInMem t l (merkleWords ans).1 (merkleWords ans).2) := by
  have hcap24 : htCtrCap l ≤ 2 ^ 24 := htCtrCap_le_pow24 l
  intro rem; induction rem with
  | zero => intro _ _ _ h0; omega
  | succ m ih =>
    intro ctr acc hcr _ s hpc h8 h20 h21 h22 h23 hhbuf hro hdense
    have hctr_lt : ctr < htCtrCap l := by omega
    have hctr24 : ctr < 2 ^ 24 := lt_of_lt_of_le hctr_lt hcap24
    -- `[66..74]` write `HBUF[0] = w0WotsDigest l lf ctr` + hash args
    have hstPre := symRun_reloc hsSymGrPre hsIndepGrPre (l3Sub 56 9 hsBlkGrPre l3_eq_GrPre (by decide)) s hpc
      (by simp [Result.obligs, hsSymGrPre.res, Oblig.all])
    set s1 := hsSymGrPre.res.st.toState s (hsSymGrPre.res.pc.eval s + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 56)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 65) := by rw [hs1, SymState.toState_pc]; simp only [hsSymGrPre.res, E.eval]; decide
    have hregPre : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s1 := SymState.regsPreserved (by decide) s _
    have hmemPre : MemEqOutside [(0x1000, 0x1008)] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha; have h0 := ha (0x1000, 0x1008) (by simp)
      simp only [hsSymGrPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq; subst heq; simp at h0
    have hhbuf1 : HBufWotsDigReady s1 ta claim :=
      hhbuf.of_memEqOutside hmemPre (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; omega)
    have hs1_w0 : s1.getMem ADDR_HBUF = w0WotsDigest l.val lf ctr := by
      rw [hs1, SymState.toState_getMem]
      simp only [hsSymGrPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, BitVec.add_zero, ↓reduceIte,
        h20, h23, show (24#64 : Word).toNat % 64 = 24 from rfl]
      exact w0WotsDigest_rv64 l.val lf ctr l.isLt hlf hctr24
    have hfe : fetch signImage s1 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at codeAt_SG_gc_l3 65 0x00000073#32 rfl s1 hs1_pc, decode_ecall]
    have ht0 : s1.getReg .x5 = 0#64 := by rw [hs1, SymState.toState_getReg]; simp [hsSymGrPre.res, RegFile.get, E.eval]
    have ha0 : s1.getReg .x10 = ADDR_HBUF := by rw [hs1, SymState.toState_getReg]; simp [hsSymGrPre.res, RegFile.get, E.eval, ADDR_HBUF]
    have ha1 : s1.getReg .x11 = 64#64 := by rw [hs1, SymState.toState_getReg]; simp [hsSymGrPre.res, RegFile.get, E.eval]
    have ha2 : s1.getReg .x12 = ADDR_HOUT := by rw [hs1, SymState.toState_getReg]; simp [hsSymGrPre.res, RegFile.get, E.eval, ADDR_HOUT]
    have hv : hashArgumentsValid s1 = true :=
      hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 ha0 ha1 ha2 le_rfl (by decide) (by decide) (by decide) (by decide)
    have hq : hashInput s1 = reqWotsDigest l.val lf ctr ta claim :=
      hashInput_eq_qBlock1 s1 ADDR_HBUF ha0 ha1 (by decide) (by decide) _ _ _ _ _ _ _ _
        hs1_w0 hhbuf1.1 hhbuf1.2.1 hhbuf1.2.2.1 hhbuf1.2.2.2.1 hhbuf1.2.2.2.2.1 hhbuf1.2.2.2.2.2.1 hhbuf1.2.2.2.2.2.2
    have hsimQ := SimRun.steps_then hstPre (SimRun.of_hash hfe ht0 hv hq)
    unfold htGrindIdeal
    have hstep : SimRun signImage s
        (qQuery (reqWotsDigest l.val lf ctr ta claim) >>= fun ans =>
          if wotsAcceptAns l ans target then pure (acc + 1, some (ctr, ans))
          else htGrindIdeal l lf ta claim target m (ctr + 1) (acc + 1))
        ((hsSymGrPre.res.steps + 1) + (50 + 60 * m + denseEvalSteps l))
        (fun t res c =>
          acc < res.1 ∧ res.1 - acc ≤ m + 1 ∧
          c.blocks = res.1 - acc ∧
          c.calls = res.1 - acc ∧
          c.steps ≤ 60 * (res.1 - acc) + denseEvalSteps l ∧
          c.cycles ≤ 200 * (res.1 - acc) + denseEvalCycles l ∧
          RegsPreserved hsGrindClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x1500, 0x1600)] s t ∧
          match res.2 with
          | none => t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 181) ∧ t.getReg .x10 = 1#64
          | some (cFound, ans) =>
              t.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 75) ∧
              t.getReg .x20 = BitVec.ofNat 64 cFound ∧
              cFound < htCtrCap l ∧
              wotsAcceptAns l ans target = true ∧
              WotsDigInMem t l (merkleWords ans).1 (merkleWords ans).2) :=
      l3_bind_flat hsimQ (m₂ := 50 + 60 * m + denseEvalSteps l) (fun s2 ans c1 hP1 _ => by
        obtain ⟨c1', ⟨hs2_eq, hc1'_eq⟩, _, hc1_eq⟩ := hP1
        subst hs2_eq hc1'_eq
        have hs2_pc : (writeHash s1 ans).pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 66) := by
          rw [writeHash_pc, hs1_pc]; decide
        have hmemWH : MemEqOutside [(0x1040, 0x1060)] s1 (writeHash s1 ans) := by
          intro a ha; have h0 := ha (0x1040, 0x1060) (by simp)
          exact writeHash_getMem_ne s1 ans a
            (by rw [ha2]; intro h; have := congrArg BitVec.toNat h; simp [ADDR_HOUT] at this; omega)
            (by rw [ha2]; intro h; have := congrArg BitVec.toNat h; simp [ADDR_HOUT] at this; omega)
            (by rw [ha2]; intro h; have := congrArg BitVec.toNat h; simp [ADDR_HOUT] at this; omega)
            (by rw [ha2]; intro h; have := congrArg BitVec.toNat h; simp [ADDR_HOUT] at this; omega)
        have hmem02 : MemEqOutside [(0x1000, 0x1060)] s (writeHash s1 ans) := fun a ha => by
          have h0 := ha (0x1000, 0x1060) (by simp)
          rw [hmemWH a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
            hmemPre a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega)]
        -- `[76..78]` setup `wots_eval_digest(l, 1, target)` + `[79]` JAL
        have hstWed := symRun_reloc hsSymGrWed hsIndepGrWed (l3Sub 66 3 hsBlkGrWed l3_eq_GrWed (by decide)) (writeHash s1 ans) hs2_pc
          (by simp [Result.obligs, hsSymGrWed.res, Oblig.all])
        set s3 := hsSymGrWed.res.st.toState (writeHash s1 ans)
          (hsSymGrWed.res.pc.eval (writeHash s1 ans) + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 66)) - 0x1000#64)) with hs3
        have hs3_pc : s3.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 69) := by rw [hs3, SymState.toState_pc]; simp only [hsSymGrWed.res, E.eval]; decide
        have hregWed : RegsPreserved [.x10, .x11, .x12] (writeHash s1 ans) s3 := SymState.regsPreserved (by decide) _ _
        have hmemWed : ∀ a, s3.getMem a = (writeHash s1 ans).getMem a := SymState.memEq_of_nil hsMemNilGrWed _ _
        have hfjW : fetch signImage s3 = some (.base (.JAL .x1 (-5088#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_gc_l3 69 0xc21fe0ef#32 rfl s3 hs3_pc]; rfl
        have hstJW := Steps.of_jal_ra hfjW
        set s3a := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 (-5088#21)) with hs3a
        have hro3a : RodataAt s3a :=
          hro.of_memEqOutside (ranges := [(0x1000, 0x1060)]) (fun a ha => by rw [hs3a, jal_getMem, hmemWed, hmem02 a ha])
            (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
        have hdense3a : F5d.DenseAt s3a :=
          hdense.of_memEq (ranges := [(0x1000, 0x1060)]) (fun a ha => by rw [hs3a, jal_getMem, hmemWed, hmem02 a ha])
            (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide)
        obtain ⟨hw0, hw8, hw16, hw24⟩ := writeHash_getMem_words s1 ans
        rw [ha2] at hw0 hw8 hw16 hw24
        obtain ⟨stW, cycW, s4, hstW_le, hcycW_le, hstW, hs4_pc, hs4_10, _, hs4_dig, hregW, hmemW, hrejW⟩ :=
          wotsEvalDigest_spec wotsEvalCode_SG s3a hro3a hdense3a (by change s3.pc + _ = _; rw [hs3_pc]; decide)
            l true target htgt ans
            (by rw [hs3a, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg]
                simp [hsSymGrWed.res, RegFile.get, E.eval, writeHash_getReg, hregPre .x8 (by decide), h8])
            (by rw [hs3a, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg]; simp [hsSymGrWed.res, RegFile.get, E.eval])
            (by rw [hs3a, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg]
                simp [hsSymGrWed.res, RegFile.get, E.eval, writeHash_getReg, hregPre .x22 (by decide), h22])
            (by rw [hs3a, jal_getMem, hmemWed]; exact hw0)
            (by rw [hs3a, jal_getMem, hmemWed]; exact hw8)
            (by rw [hs3a, jal_getMem, hmemWed]; exact hw16)
            (by rw [hs3a, jal_getMem, hmemWed]; exact hw24)
        have hs4_pc' : s4.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 70) := by rw [hs4_pc, hs3a, jal_getReg_x1, hs3_pc]; decide
        have hstBr := symRun_reloc hsSymGrBr hsIndepGrBr (l3Sub 70 1 hsBlkGrBr l3_eq_GrBr (by decide)) s4 hs4_pc'
          (by simp [Result.obligs, hsSymGrBr.res, Oblig.all])
        set s5 := hsSymGrBr.res.st.toState s4 (hsSymGrBr.res.pc.eval s4 + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 70)) - 0x1000#64)) with hs5
        have hregBr : ∀ r, s5.getReg r = s4.getReg r := fun r => by rw [hs5, SymState.toState_getReg]; cases r <;> rfl
        have hmemBr : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil hsMemNilGrBr s4 _
        have hreg05 : RegsPreserved hsGrindClob s s5 := fun r hr => by
          rw [hregBr, hregW r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hs3a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
            hregWed r (fun hm => hr (reg_mem_of_subset rfl hm)),
            writeHash_getReg, hregPre r (fun hm => hr (reg_mem_of_subset rfl hm))]
        have hmem05 : MemEqOutside [(0x1000, 0x1060), (0x1500, 0x1600)] s s5 := fun a ha => by
          have h0 := ha (0x1000, 0x1060) (by simp)
          have h1 := ha (0x1500, 0x1600) (by simp)
          rw [hmemBr, hmemW a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
            hs3a, jal_getMem, hmemWed, hmem02 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0)]
        have hs5_20 : s5.getReg .x20 = BitVec.ofNat 64 ctr := by
          rw [hregBr, hregW .x20 (by decide), hs3a, jal_getReg_ne _ _ _ (by decide),
            hregWed .x20 (by decide), writeHash_getReg, hregPre .x20 (by decide), h20]
        cases hacc : wotsAcceptAns l ans target with
        | true =>
          simp only [↓reduceIte]
          have hacc' : wotsAcceptC l (merkleWords ans).1 (merkleWords ans).2 target = true := hacc
          have hs4_10' : s4.getReg .x10 = 1#64 := by simpa only [hacc', ↓reduceIte] using hs4_10
          have hs5_pc : s5.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 75) := by
            rw [hs5, SymState.toState_pc]; simp only [hsSymGrBr.res, E.eval, CmpOp.eval, hs4_10']; decide
          have hdig5 : WotsDigInMem s5 l (merkleWords ans).1 (merkleWords ans).2 := fun ch => by
            rw [hmemBr]; exact hs4_dig hacc' ch
          refine (SimRun.of_steps_val (acc + 1, some (ctr, ans)) (((hstWed.trans hstJW).trans hstW).trans hstBr)).conseq
            (by simp only [hsSymGrWed.res, hsSymGrBr.res]; omega) ?_
          rintro t' res' c2 ⟨rfl, rfl, rfl⟩ _
          rw [hc1_eq]; simp only [ExecCost.add, reqWotsDigest, qBlock1, Query.blocks,
            hsSymGrPre.res, hsSymGrWed.res, hsSymGrBr.res, ORACLE_QUERY_RISCV_CYCLES]
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hreg05, hmem05,
            hs5_pc, hs5_20, hctr_lt, hacc, hdig5⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hacc' : wotsAcceptC l (merkleWords ans).1 (merkleWords ans).2 target = false := hacc
          obtain ⟨hstR_le, hcycR_le⟩ := hrejW (by simp only [hacc', ↓reduceIte])
          simp only [denseRejectSteps, denseRejectCycles] at hstR_le hcycR_le
          have hs4_10' : s4.getReg .x10 = 0#64 := by simpa only [hacc', Bool.false_eq_true, ↓reduceIte] using hs4_10
          have hs5_pc : s5.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 71) := by
            rw [hs5, SymState.toState_pc]; simp only [hsSymGrBr.res, E.eval, CmpOp.eval, hs4_10']; decide
          have hstInc := symRun_reloc hsSymGrInc hsIndepGrInc (l3Sub 71 2 hsBlkGrInc l3_eq_GrInc (by decide)) s5 hs5_pc
            (by simp [Result.obligs, hsSymGrInc.res, Oblig.all])
          set s6 := hsSymGrInc.res.st.toState s5 (hsSymGrInc.res.pc.eval s5 + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 71)) - 0x1000#64)) with hs6
          have hregInc : RegsPreserved [.x20] s5 s6 := SymState.regsPreserved (by decide) s5 _
          have hmemInc : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil hsMemNilGrInc s5 _
          have hadd1 : BitVec.ofNat 64 ctr + 1#64 = BitVec.ofNat 64 (ctr + 1) := bv_ofNat_add ctr 1
          have hs5_21 : s5.getReg .x21 = BitVec.ofNat 64 (htCtrCap l) := (hreg05 .x21 (by decide)).trans h21
          have hult_eq : (BitVec.ofNat 64 (ctr + 1)).ult (BitVec.ofNat 64 (htCtrCap l)) = decide (ctr + 1 < htCtrCap l) := by
            rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
          cases m with
          | zero =>
            have hcmpF : decide (ctr + 1 < htCtrCap l) = false := decide_eq_false (by omega)
            have hs6_pc : s6.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 73) := by
              rw [hs6, SymState.toState_pc]
              simp only [hsSymGrInc.res, E.eval, BinOp.eval, CmpOp.eval, hs5_20, hs5_21, hadd1, hult_eq, hcmpF, Bool.false_eq_true, ↓reduceIte]; decide
            have hstFail := symRun_reloc l3SymGrFail l3IndepGrFail (l3Sub 73 2 l3BlkGrFail rfl (by decide)) s6 hs6_pc
              (by simp [Result.obligs, l3SymGrFail.res, Oblig.all])
            set s7 := l3SymGrFail.res.st.toState s6 (l3SymGrFail.res.pc.eval s6 + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 73)) - 0x1000#64)) with hs7
            have hs7_pc : s7.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 181) := by rw [hs7, SymState.toState_pc]; simp only [l3SymGrFail.res, E.eval]; decide
            have hs7_10 : s7.getReg .x10 = 1#64 := by rw [hs7, SymState.toState_getReg]; simp [l3SymGrFail.res, RegFile.get, E.eval]
            have hregFail : RegsPreserved [.x10] s6 s7 := SymState.regsPreserved (by decide) s6 _
            have hmemFail : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil l3MemNilGrFail s6 _
            unfold htGrindIdeal
            refine (SimRun.of_steps_val (acc + 1, none) (((((hstWed.trans hstJW).trans hstW).trans hstBr).trans hstInc).trans hstFail)).conseq
              (by simp only [hsSymGrWed.res, hsSymGrBr.res, hsSymGrInc.res, l3SymGrFail.res]; omega) ?_
            rintro t' res' c2 ⟨rfl, rfl, rfl⟩ _
            rw [hc1_eq]; simp only [ExecCost.add, reqWotsDigest, qBlock1, Query.blocks,
              hsSymGrPre.res, hsSymGrWed.res, hsSymGrBr.res, hsSymGrInc.res, l3SymGrFail.res, ORACLE_QUERY_RISCV_CYCLES]
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
              fun r hr => by
                rw [hregFail r (fun hm => hr (reg_mem_of_subset rfl hm)),
                  hregInc r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg05 r hr],
              fun a ha => by rw [hmemFail, hmemInc, hmem05 a ha],
              hs7_pc, hs7_10⟩
          | succ m' =>
            have hcmpT : decide (ctr + 1 < htCtrCap l) = true := decide_eq_true (by omega)
            have hs6_pc : s6.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 56) := by
              rw [hs6, SymState.toState_pc]
              simp only [hsSymGrInc.res, E.eval, BinOp.eval, CmpOp.eval, hs5_20, hs5_21, hadd1, hult_eq, hcmpT, ↓reduceIte]; decide
            have hs6_20 : s6.getReg .x20 = BitVec.ofNat 64 (ctr + 1) := by
              rw [hs6, SymState.toState_getReg]; simp only [hsSymGrInc.res, RegFile.get, E.eval, BinOp.eval, hs5_20, hadd1]
            have hreg06 : RegsPreserved hsGrindClob s s6 := fun r hr =>
              (hregInc r (fun hm => hr (reg_mem_of_subset rfl hm))).trans (hreg05 r hr)
            have hmem06 : MemEqOutside [(0x1000, 0x1060), (0x1500, 0x1600)] s s6 := fun a ha =>
              (hmemInc a).trans (hmem05 a ha)
            have hhbuf6 : HBufWotsDigReady s6 ta claim := by
              have hhbuf2 : HBufWotsDigReady (writeHash s1 ans) ta claim :=
                hhbuf1.of_memEqOutside hmemWH (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; omega)
              exact hhbuf2.of_memEqOutside (ranges := [(0x1500, 0x1600)])
                (fun a ha => by rw [hmemInc, hmemBr, hmemW a ha, hs3a, jal_getMem, hmemWed])
                (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; omega)
            have hro6 : RodataAt s6 := hro.of_memEqOutside hmem06 (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
            have hdense6 : F5d.DenseAt s6 := hdense.of_memEq hmem06 (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> (left; decide))
            have hrec := ih (ctr + 1) (acc + 1) (by omega) (by omega) s6 hs6_pc
              ((hreg06 .x8 (by decide)).trans h8) hs6_20 ((hreg06 .x21 (by decide)).trans h21)
              ((hreg06 .x22 (by decide)).trans h22) ((hreg06 .x23 (by decide)).trans h23) hhbuf6 hro6 hdense6
            refine (SimRun.steps_then ((((hstWed.trans hstJW).trans hstW).trans hstBr).trans hstInc) hrec).conseq
              (by simp only [hsSymGrWed.res, hsSymGrBr.res, hsSymGrInc.res]; omega) ?_
            rintro t' res' c2 ⟨c2', ⟨hacc_lt, hrem_le, hblk2, hcal2, hst2, hcyc2, hreg6t, hmem6t, hmatch⟩, _, hc2_eq⟩ _
            rw [hc1_eq, hc2_eq]
            simp only [ExecCost.add, reqWotsDigest, qBlock1, Query.blocks,
              hsSymGrPre.res, hsSymGrWed.res, hsSymGrBr.res, hsSymGrInc.res, ORACLE_QUERY_RISCV_CYCLES] at hst2 hcyc2 ⊢
            refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
              fun r hr => (hreg6t r hr).trans (hreg06 r hr),
              fun a ha => (hmem6t a ha).trans (hmem06 a ha), hmatch⟩)
    exact hstep.conseq (by simp only [hsSymGrPre.res]; omega) (fun _ _ _ h _ => h)

/-! ### Section 5: `htSignL3_spec` -/

/-- Restated (before: `964731000`, from `wotsLeafSteps 3 + 230 * htCtrCap 3 + 500`): `wotsLeafSteps 3 = 39910`,
`60 * htCtrCap 3 = 251658240`, `8000` for the decoder's winning call (`denseEvalSteps 3 ≤ 8000`, `l3_dense_le`), `500`. -/
abbrev L3_MAX_STEPS : Nat := 251706650
/-- Restated (before: `3481507000`, from `wotsLeafCycles 3 + 830 * htCtrCap 3 + 800`): `232960 + 200 * 4194304 + 8000
+ 800`. -/
abbrev L3_MAX_CYCLES : Nat := 839102560

theorem l3_dense_le : denseEvalSteps (3 : Fin 4) ≤ 8000 ∧ denseEvalCycles (3 : Fin 4) ≤ 8000 := by decide

theorem l3_max_steps_ge :
    wotsLeafSteps (3 : Fin 4) + 60 * htCtrCap (3 : Fin 4) + denseEvalSteps (3 : Fin 4) + 500 ≤ L3_MAX_STEPS := by decide
theorem l3_max_cycles_ge :
    wotsLeafCycles (3 : Fin 4) + 200 * htCtrCap (3 : Fin 4) + denseEvalCycles (3 : Fin 4) + 800 ≤ L3_MAX_CYCLES := by decide

theorem l3_main (l : Fin 4) (hl : l = 3) (skSeed : Node) (tbl : Nat → Nat → NodeM) (pos : Nat)
    (hpos : pos < BGS_POS) (claim : BitVec 256) (s : MachineState)
    (hpc : s.pc = SG_PC_gc_l3) (hsp : s.getReg .x2 = HS_SP_FRAME) (h8 : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (hpos_mem : s.getMem ADDR_POS = BitVec.ofNat 64 pos) (hclaim : ClaimInMem s claim)
    (hsk : SkSeedInMem s skSeed) (hro : RodataAt s) (hdense : F5d.DenseAt s) (htbl : TblAt s tbl) :
    SimRun signImage s (htSignL3IdealG l skSeed tbl pos claim) L3_MAX_STEPS
      (fun t out c =>
        t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 181) ∧
        t.getReg .x2 = HS_SP_FRAME ∧ t.getReg .x8 = BitVec.ofNat 64 l.val ∧
        t.getReg .x10 = (if out.2.2.isSome then 0#64 else 1#64) ∧
        c.blocks = out.1 ∧ out.2.1 ≤ c.calls ∧
        c.steps ≤ L3_MAX_STEPS ∧ c.cycles ≤ L3_MAX_CYCLES ∧
        RegsPreserved hsLayerClob s t ∧
        MemEqOutside (hsLayerMemRanges l) s t ∧
        (∀ ls, out.2.2 = some ls →
          (∀ ch : Fin (htL l), NarrNodeC t (htWotsBase l + ch.val) (ls.wots ch)) ∧
          (∀ j : Fin (htH l), NarrNodeM t (htAuthBase l + j.val) (ls.auth j)) ∧
          t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 ls.ctr.toNat ∧
          ls.ctr.toNat < htCtrCap l)) := by
  set lf := htLeafIdx pos l with hlf_def
  set ta := htTreeAddr pos l with hta_def
  have hH8 : htH l = 8 := by subst hl; rfl
  have hWLS : wotsLeafSteps l = 39910 := by subst hl; decide
  have hWLC : wotsLeafCycles l = 232960 := by subst hl; decide
  have hWLB : wotsLeafBlocks l = L3_SIGN_COMPS := by subst hl; decide
  have hCap : htCtrCap l = 4194304 := by subst hl; decide
  have hDES : denseEvalSteps l ≤ 8000 := by subst hl; exact l3_dense_le.1
  have hDEC : denseEvalCycles l ≤ 8000 := by subst hl; exact l3_dense_le.2
  have hlf_pow : lf < 2 ^ htH l := Nat.mod_lt _ (by positivity)
  have hlf8 : lf < 2 ^ 8 := by rw [hH8] at hlf_pow; exact hlf_pow
  have hlf1024 : lf < 1024 := lt_of_lt_of_le hlf8 (by decide)
  have hlf_xor : lf ^^^ 1 < 2 ^ 8 := Nat.xor_lt_two_pow hlf8 (by decide)
  have hlf_xor' : lf ^^^ 1 < 256 := hlf_xor
  have hta_lt : ta.toNat < 2 ^ 40 := htTreeAddr_toNat_lt pos hpos l
  have hhtBase : (BitVec.ofNat 64 l.val <<< 7) + 0xfffb50#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
    fin_cases l <;> decide
  have hhtBase' : 0xfffb50#64 + (BitVec.ofNat 64 l.val <<< 7) = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
    rw [BitVec.add_comm]; exact hhtBase
  have hht96 : (BitVec.ofNat 64 l.val <<< 7) + 0xfffbb0#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 12) := by
    fin_cases l <;> decide
  have hht88 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 88#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 11) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hht104 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 104#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 13) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hmem_h : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val)) = BitVec.ofNat 64 (htH l) := by
    simpa [htParamField] using hro.htParam l ⟨0, by decide⟩
  have hmem_sh : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 12)) = BitVec.ofNat 64 (htShift l) := by
    simpa [htParamField] using hro.htParam l ⟨12, by decide⟩
  -- 1. `+0..+19` = ht_sign `[15..34]` layer header
  have hpc0 : s.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; decide
  have hstHdr := symRun_reloc hsSymLHdr hsIndepLHdr (l3Sub 0 20 hsBlkLHdr l3_eq_LHdr (by decide)) s hpc0
    (by simp only [Result.obligs, hsSymLHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          h8, show (7#64 : Word).toNat % 64 = 7 from rfl, hhtBase, hhtBase', hht96, BitVec.add_zero]
        fin_cases l <;> decide)
  set s1 := hsSymLHdr.res.st.toState s (hsSymLHdr.res.pc.eval s + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 20) := by
    rw [hs1, SymState.toState_pc]; simp only [hsSymLHdr.res, E.eval]; decide
  have hregHdr : RegsPreserved [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x18, .x19, .x27, .x28, .x29] s s1 :=
    SymState.regsPreserved (by decide) s _
  have hmemHdr : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsMemNilLHdr s _
  have hsh_s : (BitVec.ofNat 64 (htShift l)).toNat % 64 = htShift l := by fin_cases l <;> decide
  have hsh_h : (BitVec.ofNat 64 (htH l)).toNat % 64 = htH l := by fin_cases l <;> decide
  have hsh_sh : (BitVec.ofNat 64 (htShift l) + BitVec.ofNat 64 (htH l)).toNat % 64 = htShift l + htH l := by
    fin_cases l <;> decide
  have hs1_9 : s1.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
    rw [hs1, SymState.toState_getReg]
    simp only [hsSymLHdr.res, RegFile.get, E.eval, BinOp.eval, h8, show (7#64 : Word).toNat % 64 = 7 from rfl, hhtBase, hhtBase']
  have hs1_27 : s1.getReg .x27 = BitVec.ofNat 64 (htH l) := by
    rw [hs1, SymState.toState_getReg]
    simp only [hsSymLHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8, show (7#64 : Word).toNat % 64 = 7 from rfl,
      hhtBase, hhtBase', BitVec.add_zero, hmem_h]
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 lf := by
    rw [hs1, SymState.toState_getReg]
    simp only [hsSymLHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8, show (7#64 : Word).toNat % 64 = 7 from rfl,
      hhtBase, hhtBase', hht96, BitVec.add_zero, hmem_h, hmem_sh, show (0x1100#64 : Word) = ADDR_POS from rfl, hpos_mem,
      hsh_s, hsh_h]
    exact htLeafIdx_rv64 pos hpos l
  have hs1_19 : s1.getReg .x19 = ta := by
    rw [hs1, SymState.toState_getReg]
    simp only [hsSymLHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8, show (7#64 : Word).toNat % 64 = 7 from rfl,
      hhtBase, hhtBase', hht96, BitVec.add_zero, hmem_h, hmem_sh, show (0x1100#64 : Word) = ADDR_POS from rfl, hpos_mem,
      hsh_sh]
    exact htTreeAddr_rv64 pos hpos l
  have hxor1 : BitVec.ofNat 64 lf ^^^ 1#64 = BitVec.ofNat 64 (lf ^^^ 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl, bv_ofNat_toNat_of_lt (by omega)]
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (lf ^^^ 1) := by
    rw [hs1, SymState.toState_getReg]
    simp only [hsSymLHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8, show (7#64 : Word).toNat % 64 = 7 from rfl,
      hhtBase, hhtBase', hht96, BitVec.add_zero, hmem_h, hmem_sh, show (0x1100#64 : Word) = ADDR_POS from rfl, hpos_mem,
      hsh_s, hsh_h, htLeafIdx_rv64 pos hpos l]
    rw [← hlf_def, hxor1]
  -- 2. `+20..+25`: sibling leaf `T0[lf ^^^ 1]` from the table (replaces `jal wots_leaf_sign`)
  have hstTa := symRun_reloc l3SymTa l3IndepTa (l3Sub 20 3 l3BlkTa rfl (by decide)) s1 hs1_pc
    (by simp [Result.obligs, l3SymTa.res, Oblig.all])
  set s2a := l3SymTa.res.st.toState s1 (l3SymTa.res.pc.eval s1 + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 20)) - 0x1000#64)) with hs2a
  have hs2a_pc : s2a.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 23) := by
    rw [hs2a, SymState.toState_pc]; simp only [l3SymTa.res, E.eval]; decide
  have hregTa : RegsPreserved [.x5, .x6] s1 s2a := SymState.regsPreserved (by decide) s1 _
  have hmemTa : ∀ a, s2a.getMem a = s1.getMem a := SymState.memEq_of_nil l3MemNilTa s1 _
  have hs2a_5 : s2a.getReg .x5 = TBL_BASE + BitVec.ofNat 64 (32 * tblIdx 0 (lf ^^^ 1)) := by
    rw [hs2a, SymState.toState_getReg]
    simp only [l3SymTa.res, RegFile.get, E.eval, BinOp.eval, hs1_11, show (5#64 : Word).toNat % 64 = 5 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, TBL_BASE, tblIdx, Nat.shiftLeft_eq]
    omega
  have hlf_xor0 : lf ^^^ 1 < 2 ^ (8 - 0) := hlf_xor
  have hTn0 := htbl 0 (lf ^^^ 1) (by decide) hlf_xor0
  have hidx0 := tblIdx_bounds 0 (lf ^^^ 1) (by decide) hlf_xor0
  have hta8 : TBL_BASE + BitVec.ofNat 64 (32 * tblIdx 0 (lf ^^^ 1)) + 8#64 = TBL_BASE + BitVec.ofNat 64 (32 * tblIdx 0 (lf ^^^ 1) + 8) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hta16 : TBL_BASE + BitVec.ofNat 64 (32 * tblIdx 0 (lf ^^^ 1)) + 16#64 = TBL_BASE + BitVec.ofNat 64 (32 * tblIdx 0 (lf ^^^ 1) + 16) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hstTb := symRun_reloc l3SymTb l3IndepTb (l3Sub 23 3 l3BlkTb rfl (by decide)) s2a hs2a_pc
    (by simp only [Result.obligs, l3SymTb.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2a_5, BitVec.add_zero]
        refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;>
          (simp only [TBL_BASE, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
  set s2 := l3SymTb.res.st.toState s2a (l3SymTb.res.pc.eval s2a + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with hs2
  have hs2_pc' : s2.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 26) := by
    rw [hs2, SymState.toState_pc]; simp only [l3SymTb.res, E.eval]; decide
  have hregTb : RegsPreserved [.x10, .x11, .x12] s2a s2 := SymState.regsPreserved (by decide) s2a _
  have hmemTb : ∀ a, s2.getMem a = s2a.getMem a := SymState.memEq_of_nil l3MemNilTb s2a _
  have hmem02 : ∀ a, s2.getMem a = s.getMem a := fun a => by rw [hmemTb, hmemTa, hmemHdr]
  set auth0 := tbl 0 (lf ^^^ 1) with hauth0_def
  have hs2_10 : s2.getReg .x10 = auth0.1 := by
    rw [hs2, SymState.toState_getReg]
    simp only [l3SymTb.res, RegFile.get, E.eval, hs2a_5, hmemTa, hmemHdr]
    exact hTn0.1
  have hs2_11 : s2.getReg .x11 = auth0.2.1.zeroExtend 64 := by
    rw [hs2, SymState.toState_getReg]
    simp only [l3SymTb.res, RegFile.get, E.eval, BinOp.eval, hs2a_5, hmemTa, hmemHdr, hta8]
    exact hTn0.2.1
  have hs2_12 : s2.getReg .x12 = quint64 auth0.2.2 := by
    rw [hs2, SymState.toState_getReg]
    simp only [l3SymTb.res, RegFile.get, E.eval, BinOp.eval, hs2a_5, hmemTa, hmemHdr, hta16]
    exact hTn0.2.2
  have hs2_sp : s2.getReg .x2 = HS_SP_FRAME := by
    rw [hregTb .x2 (by decide), hregTa .x2 (by decide), hregHdr .x2 (by decide), hsp]
  have hro2 : RodataAt s2 := hro.of_getMem_eq fun a _ => hmem02 a
  have hclaim2 : ClaimInMem s2 claim :=
    ⟨(hmem02 _).trans hclaim.1, (hmem02 _).trans hclaim.2.1, (hmem02 _).trans hclaim.2.2.1, (hmem02 _).trans hclaim.2.2.2⟩
  -- 2. `[36..40]` store `auth0` into `ADDR_AUTH0`
  have hstA0 := symRun_reloc hsSymAuth0St hsIndepAuth0St (l3Sub 26 5 hsBlkAuth0St l3_eq_Auth0St (by decide)) s2 hs2_pc'
    (by simp [Result.obligs, hsSymAuth0St.res, Oblig.all])
  set s3a := hsSymAuth0St.res.st.toState s2 (hsSymAuth0St.res.pc.eval s2 + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 26)) - 0x1000#64)) with hs3a
  have hs3a_pc : s3a.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 31) := by rw [hs3a, SymState.toState_pc]; simp only [hsSymAuth0St.res, E.eval]; decide
  have hregA0 : RegsPreserved [.x5] s2 s3a := SymState.regsPreserved (by decide) s2 _
  have hmemA0 : MemEqOutside [(ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32)] s2 s3a := by
    rw [hs3a]; apply SymState.memEqOutside s2 _
    intro kv hkv a ha; have h0 := ha (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32) (by simp)
    simp only [hsSymAuth0St.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq; subst heq; simp [ADDR_AUTH0] at h0)
  have hauth0_3a : Auth0InMem s3a auth0 := ⟨
    by rw [hs3a, SymState.toState_getMem]; simp [hsSymAuth0St.res, memEval, Addr.eval, E.eval, ADDR_AUTH0, hs2_10],
    by rw [hs3a, SymState.toState_getMem]; simp [hsSymAuth0St.res, memEval, Addr.eval, E.eval, ADDR_AUTH0, hs2_11],
    by rw [hs3a, SymState.toState_getMem]; simp [hsSymAuth0St.res, memEval, Addr.eval, E.eval, ADDR_AUTH0, hs2_12]⟩
  -- 3. `[41..65]` compute `target` + copy `ta, claim, 0, 0` into `HBUF[1..7]` + init grind regs
  have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 l.val := by rw [hregTb .x8 (by decide), hregTa .x8 (by decide), hregHdr .x8 (by decide), h8]
  have hs2_9 : s2.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by rw [hregTb .x9 (by decide), hregTa .x9 (by decide), hs1_9]
  have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 lf := by rw [hregTb .x18 (by decide), hregTa .x18 (by decide), hs1_18]
  have hs2_19 : s2.getReg .x19 = ta := by rw [hregTb .x19 (by decide), hregTa .x19 (by decide), hs1_19]
  have hs2_27 : s2.getReg .x27 = BitVec.ofNat 64 (htH l) := by rw [hregTb .x27 (by decide), hregTa .x27 (by decide), hs1_27]
  have hs3a_9 : s3a.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := (hregA0 .x9 (by decide)).trans hs2_9
  have hstTgt := symRun_reloc hsSymTgt hsIndepTgt (l3Sub 31 9 hsBlkTgt l3_eq_Tgt (by decide)) s3a hs3a_pc
    (by simp only [Result.obligs, hsSymTgt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3a_9, hht88]
        fin_cases l <;> decide)
  set s3b := hsSymTgt.res.st.toState s3a (hsSymTgt.res.pc.eval s3a + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 31)) - 0x1000#64)) with hs3b
  have hs3b_pc : s3b.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 40) := by rw [hs3b, SymState.toState_pc]; simp only [hsSymTgt.res, E.eval]; decide
  have hregTgt : RegsPreserved [.x5, .x6, .x7, .x22] s3a s3b := SymState.regsPreserved (by decide) s3a _
  have hmemTgt : MemEqOutside [(0x1008, 0x1010)] s3a s3b := by
    rw [hs3b]; apply SymState.memEqOutside s3a _
    intro kv hkv a ha; have h0 := ha (0x1008, 0x1010) (by simp)
    simp only [hsSymTgt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    intro heq; simp only [Addr.eval, E.eval] at heq; subst heq; simp at h0
  have hs3b_5 : s3b.getReg .x5 = ADDR_HBUF := by rw [hs3b, SymState.toState_getReg]; simp [hsSymTgt.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs3b_6 : s3b.getReg .x6 = ADDR_CLAIM := by rw [hs3b, SymState.toState_getReg]; simp [hsSymTgt.res, RegFile.get, E.eval, ADDR_CLAIM]
  have hs3b_22 : s3b.getReg .x22 = BitVec.ofNat 64 (carryTarget l auth0) := by
    rw [hs3b, SymState.toState_getReg]
    have hP_3a : s3a.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 11)) = BitVec.ofNat 64 (htP l) := by
      rw [hmemA0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; fin_cases l <;> decide)]
      simpa [htParamField] using hro2.htParam l ⟨11, by decide⟩
    have hsh_P : (BitVec.ofNat 64 (htP l)).toNat % 64 = htP l := by fin_cases l <;> decide
    simp only [hsSymTgt.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3a_9, hht88, hP_3a, hsh_P,
      (hregA0 .x10 (by decide)).trans hs2_10]
    simpa [carryTarget] using carryTarget_rv64 l auth0.1
  have hstCp0 := symRun_reloc hsSymDigCp0 hsIndepDigCp0 (l3Sub 40 2 hsBlkDigCp0 l3_eq_DigCp0 (by decide)) s3b hs3b_pc
    (by simp [Result.obligs, hsSymDigCp0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3b_5, hs3b_6]; decide)
  set s3c := hsSymDigCp0.res.st.toState s3b (hsSymDigCp0.res.pc.eval s3b + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 40)) - 0x1000#64)) with hs3c
  have hs3c_pc : s3c.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 42) := by rw [hs3c, SymState.toState_pc]; simp only [hsSymDigCp0.res, E.eval]; decide
  have hregCp0 : RegsPreserved [.x7] s3b s3c := SymState.regsPreserved (by decide) s3b _
  have hmemCp0 : MemEqOutside [(0x1010, 0x1018)] s3b s3c := by
    rw [hs3c]; apply SymState.memEqOutside s3b _
    intro kv hkv a ha; have h0 := ha (0x1010, 0x1018) (by simp)
    simp only [hsSymDigCp0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    intro heq; simp only [Addr.eval, E.eval, hs3b_5] at heq; subst heq; simp [ADDR_HBUF] at h0
  have hs3c_5 : s3c.getReg .x5 = ADDR_HBUF := (hregCp0 .x5 (by decide)).trans hs3b_5
  have hs3c_6 : s3c.getReg .x6 = ADDR_CLAIM := (hregCp0 .x6 (by decide)).trans hs3b_6
  have hstCp1 := symRun_reloc hsSymDigCp1 hsIndepDigCp1 (l3Sub 42 2 hsBlkDigCp1 l3_eq_DigCp1 (by decide)) s3c hs3c_pc
    (by simp [Result.obligs, hsSymDigCp1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3c_5, hs3c_6]; decide)
  set s3d := hsSymDigCp1.res.st.toState s3c (hsSymDigCp1.res.pc.eval s3c + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 42)) - 0x1000#64)) with hs3d
  have hs3d_pc : s3d.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 44) := by rw [hs3d, SymState.toState_pc]; simp only [hsSymDigCp1.res, E.eval]; decide
  have hregCp1 : RegsPreserved [.x7] s3c s3d := SymState.regsPreserved (by decide) s3c _
  have hmemCp1 : MemEqOutside [(0x1018, 0x1020)] s3c s3d := by
    rw [hs3d]; apply SymState.memEqOutside s3c _
    intro kv hkv a ha; have h0 := ha (0x1018, 0x1020) (by simp)
    simp only [hsSymDigCp1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    intro heq; simp only [Addr.eval, E.eval, hs3c_5] at heq; subst heq; simp [ADDR_HBUF] at h0
  have hs3d_5 : s3d.getReg .x5 = ADDR_HBUF := (hregCp1 .x5 (by decide)).trans hs3c_5
  have hs3d_6 : s3d.getReg .x6 = ADDR_CLAIM := (hregCp1 .x6 (by decide)).trans hs3c_6
  have hstCp2 := symRun_reloc hsSymDigCp2 hsIndepDigCp2 (l3Sub 44 2 hsBlkDigCp2 l3_eq_DigCp2 (by decide)) s3d hs3d_pc
    (by simp [Result.obligs, hsSymDigCp2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3d_5, hs3d_6]; decide)
  set s3e := hsSymDigCp2.res.st.toState s3d (hsSymDigCp2.res.pc.eval s3d + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 44)) - 0x1000#64)) with hs3e
  have hs3e_pc : s3e.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 46) := by rw [hs3e, SymState.toState_pc]; simp only [hsSymDigCp2.res, E.eval]; decide
  have hregCp2 : RegsPreserved [.x7] s3d s3e := SymState.regsPreserved (by decide) s3d _
  have hmemCp2 : MemEqOutside [(0x1020, 0x1028)] s3d s3e := by
    rw [hs3e]; apply SymState.memEqOutside s3d _
    intro kv hkv a ha; have h0 := ha (0x1020, 0x1028) (by simp)
    simp only [hsSymDigCp2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    intro heq; simp only [Addr.eval, E.eval, hs3d_5] at heq; subst heq; simp [ADDR_HBUF] at h0
  have hs3e_5 : s3e.getReg .x5 = ADDR_HBUF := (hregCp2 .x5 (by decide)).trans hs3d_5
  have hs3e_6 : s3e.getReg .x6 = ADDR_CLAIM := (hregCp2 .x6 (by decide)).trans hs3d_6
  have hstCp3 := symRun_reloc hsSymDigCp3 hsIndepDigCp3 (l3Sub 46 9 hsBlkDigCp3 l3_eq_DigCp3 (by decide)) s3e hs3e_pc
    (by simp [Result.obligs, hsSymDigCp3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3e_5, hs3e_6]; decide)
  set s3f := hsSymDigCp3.res.st.toState s3e (hsSymDigCp3.res.pc.eval s3e + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 46)) - 0x1000#64)) with hs3f
  have hs3f_pc : s3f.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 55) := by rw [hs3f, SymState.toState_pc]; simp only [hsSymDigCp3.res, E.eval]; decide
  have hregCp3 : RegsPreserved [.x5, .x7, .x20, .x23] s3e s3f := SymState.regsPreserved (by decide) s3e _
  have hmemCp3 : MemEqOutside [(0x1028, 0x1040)] s3e s3f := by
    rw [hs3f]; apply SymState.memEqOutside s3e _
    intro kv hkv a ha; have h0 := ha (0x1028, 0x1040) (by simp)
    simp only [hsSymDigCp3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, hs3e_5] at heq; subst heq; simp [ADDR_HBUF] at h0)
  have hreg23f : RegsPreserved [.x5, .x6, .x7, .x20, .x22, .x23] s2 s3f := fun r hr => by
    rw [hregCp3 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregCp2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregCp1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregCp0 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTgt r (fun hm => hr (reg_mem_of_subset rfl hm)), hregA0 r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hmem23f : MemEqOutside [(0x1000, 0x1060), (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32)] s2 s3f := fun a ha => by
    have hH := ha (0x1000, 0x1060) (by simp)
    have hA := ha (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32) (by simp)
    rw [hmemCp3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemCp2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemCp1 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemCp0 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemTgt a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemA0 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hA)]
  have hs3f_9 : s3f.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := (hreg23f .x9 (by decide)).trans hs2_9
  have hstGrI := symRun_reloc hsSymGrInit hsIndepGrInit (l3Sub 55 1 hsBlkGrInit l3_eq_GrInit (by decide)) s3f hs3f_pc
    (by simp only [Result.obligs, hsSymGrInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3f_9, hht104]
        fin_cases l <;> decide)
  set s3 := hsSymGrInit.res.st.toState s3f (hsSymGrInit.res.pc.eval s3f + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 55)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 56) := by rw [hs3, SymState.toState_pc]; simp only [hsSymGrInit.res, E.eval]; decide
  have hregGrI : RegsPreserved [.x21] s3f s3 := SymState.regsPreserved (by decide) s3f _
  have hmemGrI : ∀ a, s3.getMem a = s3f.getMem a := SymState.memEq_of_nil hsMemNilGrInit s3f _
  have hro3f : RodataAt s3f := hro2.of_memEqOutside hmem23f (fun rng hrng => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
  have hro3 : RodataAt s3 := hro3f.of_getMem_eq fun a _ => hmemGrI a
  have hdense3 : F5d.DenseAt s3 :=
    ((hdense.of_getMem_eq fun a _ _ => hmem02 a).of_memEq hmem23f (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)).of_getMem_eq
      fun a _ _ => hmemGrI a
  have hhbuf3 : HBufWotsDigReady s3 ta claim := by
    have hw1 : s3b.getMem (ADDR_HBUF + 8#64) = ta := by
      rw [hs3b, SymState.toState_getMem]
      simp [hsSymTgt.res, memEval, Addr.eval, E.eval, ADDR_HBUF, (hregA0 .x19 (by decide)).trans hs2_19]
    have hw2 : s3c.getMem (ADDR_HBUF + 16#64) = claim.extractLsb' 0 64 := by
      rw [hs3c, SymState.toState_getMem]
      simp only [hsSymDigCp0.res, memEval, Addr.eval, E.eval, hs3b_5, hs3b_6, BitVec.add_zero, ↓reduceIte]
      rw [hmemTgt _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
        hmemA0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide)]; exact hclaim2.1
    have hw3 : s3d.getMem (ADDR_HBUF + 24#64) = claim.extractLsb' 64 64 := by
      rw [hs3d, SymState.toState_getMem]
      simp only [hsSymDigCp1.res, memEval, Addr.eval, E.eval, hs3c_5, hs3c_6, ↓reduceIte]
      rw [hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
        hmemTgt _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
        hmemA0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide)]; exact hclaim2.2.1
    have hw4 : s3e.getMem (ADDR_HBUF + 32#64) = claim.extractLsb' 128 64 := by
      rw [hs3e, SymState.toState_getMem]
      simp only [hsSymDigCp2.res, memEval, Addr.eval, E.eval, hs3d_5, hs3d_6, ↓reduceIte]
      rw [hmemCp1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
        hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
        hmemTgt _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
        hmemA0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide)]; exact hclaim2.2.2.1
    have hw567 : s3f.getMem (ADDR_HBUF + 40#64) = claim.extractLsb' 192 64 ∧
        s3f.getMem (ADDR_HBUF + 48#64) = 0#64 ∧ s3f.getMem (ADDR_HBUF + 56#64) = 0#64 := by
      have hcl3e : s3e.getMem (ADDR_CLAIM + 24#64) = claim.extractLsb' 192 64 := by
        rw [hmemCp2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
          hmemCp1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
          hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
          hmemTgt _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
          hmemA0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide)]; exact hclaim2.2.2.2
      refine ⟨?_, ?_, ?_⟩
      · rw [hs3f, SymState.toState_getMem]; simp [hsSymDigCp3.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3e_5, hs3e_6, ADDR_HBUF, hcl3e]
      · rw [hs3f, SymState.toState_getMem]; simp [hsSymDigCp3.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3e_5, ADDR_HBUF]
      · rw [hs3f, SymState.toState_getMem]; simp [hsSymDigCp3.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3e_5, ADDR_HBUF]
    refine ⟨?_, ?_, ?_, ?_, (hmemGrI _).trans hw567.1, (hmemGrI _).trans hw567.2.1, (hmemGrI _).trans hw567.2.2⟩
    · rw [hmemGrI, hmemCp3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
        hmemCp2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
        hmemCp1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
        hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hw1]
    · rw [hmemGrI, hmemCp3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
        hmemCp2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
        hmemCp1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hw2]
    · rw [hmemGrI, hmemCp3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
        hmemCp2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hw3]
    · rw [hmemGrI, hmemCp3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hw4]
  have hstPrep23 := (((((hstA0.trans hstTgt).trans hstCp0).trans hstCp1).trans hstCp2).trans hstCp3).trans hstGrI
  have hreg23 : RegsPreserved [.x5, .x6, .x7, .x20, .x21, .x22, .x23] s2 s3 := fun r hr =>
    (hregGrI r (fun hm => hr (reg_mem_of_subset rfl hm))).trans (hreg23f r (fun hm => hr (reg_mem_of_subset rfl hm)))
  have hmem23 : MemEqOutside [(0x1000, 0x1060), (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32)] s2 s3 := fun a ha =>
    (hmemGrI a).trans (hmem23f a ha)
  -- 4. WOTS digest grind (`[66..84]`)
  have hcap_pos : 0 < htCtrCap l := by fin_cases l <;> decide
  have htgt_lt64 : carryTarget l auth0 < 2 ^ 64 := lt_trans (carryTarget_lt l auth0) (by fin_cases l <;> decide)
  have hgr := l3_grind_spec l lf hlf1024 ta claim (carryTarget l auth0) htgt_lt64 (htCtrCap l) 0 0 (by omega) hcap_pos s3 hs3_pc
    ((hreg23 .x8 (by decide)).trans hs2_8)
    (by rw [hregGrI .x20 (by decide), hs3f, SymState.toState_getReg]; simp [hsSymDigCp3.res, RegFile.get, E.eval])
    (by rw [hs3, SymState.toState_getReg]; simp only [hsSymGrInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3f_9, hht104]
        simpa [htParamField] using hro3f.htParam l ⟨13, by decide⟩)
    (by rw [hregGrI .x22 (by decide), hregCp3 .x22 (by decide), hregCp2 .x22 (by decide), hregCp1 .x22 (by decide),
          hregCp0 .x22 (by decide), hs3b_22])
    (by rw [hregGrI .x23 (by decide), hs3f, SymState.toState_getReg]
        have h3e8 : s3e.getReg .x8 = BitVec.ofNat 64 l.val := by
          rw [hregCp2 .x8 (by decide), hregCp1 .x8 (by decide), hregCp0 .x8 (by decide),
            hregTgt .x8 (by decide), hregA0 .x8 (by decide), hs2_8]
        have h3e18 : s3e.getReg .x18 = BitVec.ofNat 64 lf := by
          rw [hregCp2 .x18 (by decide), hregCp1 .x18 (by decide), hregCp0 .x18 (by decide),
            hregTgt .x18 (by decide), hregA0 .x18 (by decide), hs2_18]
        simp only [hsSymDigCp3.res, RegFile.get, E.eval, BinOp.eval, h3e8, h3e18,
          show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl])
    hhbuf3 hro3 hdense3
  -- 5. composition: prefix steps, grind, then (fail → hs_exit) or (ctr, own leaf, auth copy, exit)
  have hWB : htWotsBase l = 115 := by subst hl; rfl
  have hL20 : htL l = 20 := by subst hl; rfl
  have hAB : htAuthBase l = 169 := by subst hl; rfl
  have hstPre := ((hstHdr.trans hstTa).trans hstTb).trans hstPrep23
  unfold htSignL3IdealG
  refine SimRun.conseq (l3_bind_flat (SimRun.steps_then hstPre hgr) (m₂ := 11 + wotsLeafSteps l + 250)
    (fun s4 gr c2 hP2 _ => ?_))
    (by simp only [hsSymLHdr.res, l3SymTa.res, l3SymTb.res, hsSymAuth0St.res, hsSymTgt.res, hsSymDigCp0.res,
          hsSymDigCp1.res, hsSymDigCp2.res, hsSymDigCp3.res, hsSymGrInit.res, L3_MAX_STEPS]; omega)
    (fun _ _ _ h _ => h)
  obtain ⟨c2', ⟨hgr_pos, hgr_le, hblk2, hcal2, hst2, hcyc2, hreg34, hmem34, hgr_match⟩, _, hc2_eq⟩ := hP2
  have hreg04 : RegsPreserved hsLayerClob s s4 := fun r hr => by
    rw [hreg34 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hreg23 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTb r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTa r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregHdr r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hmem04 : MemEqOutside [(0x1000, 0x1060), (0x1500, 0x1600), (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32)] s s4 :=
    fun a ha => by
      have hH := ha (0x1000, 0x1060) (by simp)
      have hW := ha (0x1500, 0x1600) (by simp)
      have hA := ha (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32) (by simp)
      rw [hmem34 a (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> [exact hH; exact hW]),
        hmem23 a (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> [exact hH; exact hA]),
        hmem02 a]
  have hs4_2 : s4.getReg .x2 = HS_SP_FRAME := (hreg04 .x2 (by decide)).trans hsp
  have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 l.val := (hreg04 .x8 (by decide)).trans h8
  cases hgr2 : gr.2 with
  | none =>
    rw [hgr2] at hgr_match
    obtain ⟨ht_pc, ht_10⟩ := hgr_match
    refine (SimRun.of_steps_val (gr.1, gr.1, (none : Option (HtLayerSig l))) (Steps.refl s4)).conseq (Nat.zero_le _) ?_
    rintro t' out' c3 ⟨rfl, rfl, rfl⟩ _
    rw [hc2_eq]
    simp only [ExecCost.add, hsSymLHdr.res, l3SymTa.res, l3SymTb.res, hsSymAuth0St.res, hsSymTgt.res, hsSymDigCp0.res,
      hsSymDigCp1.res, hsSymDigCp2.res, hsSymDigCp3.res, hsSymGrInit.res, L3_MAX_STEPS, L3_MAX_CYCLES] at hst2 hcyc2 ⊢
    refine ⟨ht_pc, hs4_2, hs4_8, ?_, by omega, by omega, by omega, by omega, hreg04, ?_, fun ls hls => by cases hls⟩
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; exact ht_10
    · exact hmem04.mono (fun a ha rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl
        · exact ha _ (by unfold hsLayerMemRanges; simp)
        · have hW := ha (0x1500, 0x1780) (by unfold hsLayerMemRanges; simp)
          dsimp only at hW ⊢; omega
        · exact ha _ (by unfold hsLayerMemRanges; simp))
  | some pair =>
    rcases pair with ⟨ctr, ans⟩
    rw [hgr2] at hgr_match
    obtain ⟨hs4_pc, hs4_20, hctr_lt, hacc, hdig4⟩ := hgr_match
    -- `+75..+80`: store ctr into `ADDR_CTRS[l]`
    have hctr_addr : (BitVec.ofNat 64 l.val <<< 3) + 0x10c0#64 = ADDR_CTRS + BitVec.ofNat 64 (8 * l.val) := by
      fin_cases l <;> decide
    have hstCtr := symRun_reloc hsSymCtrSt hsIndepCtrSt (l3Sub 75 6 hsBlkCtrSt l3_eq_CtrSt (by decide)) s4 hs4_pc
      (by simp only [Result.obligs, hsSymCtrSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hs4_8, show (3#64 : Word).toNat % 64 = 3 from rfl, hctr_addr, BitVec.add_zero]
          fin_cases l <;> decide)
    set s5a := hsSymCtrSt.res.st.toState s4 (hsSymCtrSt.res.pc.eval s4 + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 75)) - 0x1000#64)) with hs5a
    have hs5a_pc : s5a.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 81) := by
      rw [hs5a, SymState.toState_pc]; simp only [hsSymCtrSt.res, E.eval]; decide
    have hregCtr : RegsPreserved [.x5, .x6, .x20] s4 s5a := SymState.regsPreserved (by decide) s4 _
    have hmemCtr : MemEqOutside [(ADDR_CTRS.toNat + 8 * l.val, ADDR_CTRS.toNat + 8 * (l.val + 1))] s4 s5a := by
      rw [hs5a]; apply SymState.memEqOutside s4 _
      intro kv hkv a ha; have h0 := ha (ADDR_CTRS.toNat + 8 * l.val, ADDR_CTRS.toNat + 8 * (l.val + 1)) (by simp)
      simp only [hsSymCtrSt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs4_8, show (3#64 : Word).toNat % 64 = 3 from rfl, hctr_addr, BitVec.add_zero] at heq
      have hto := congrArg BitVec.toNat heq; simp only [ADDR_CTRS, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 hto; omega
    have hctr_mem5a : s5a.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 ctr := by
      rw [hs5a, SymState.toState_getMem]
      simp only [hsSymCtrSt.res, memEval, Addr.eval, E.eval, BinOp.eval, hs4_8, hs4_20,
        show (3#64 : Word).toNat % 64 = 3 from rfl, hctr_addr, BitVec.add_zero, ↓reduceIte]
    have hs5a_8 : s5a.getReg .x8 = BitVec.ofNat 64 l.val := (hregCtr .x8 (by decide)).trans hs4_8
    have hs5a_18 : s5a.getReg .x18 = BitVec.ofNat 64 lf :=
      (hregCtr .x18 (by decide)).trans ((hreg34 .x18 (by decide)).trans ((hreg23 .x18 (by decide)).trans hs2_18))
    have hs5a_19 : s5a.getReg .x19 = ta :=
      (hregCtr .x19 (by decide)).trans ((hreg34 .x19 (by decide)).trans ((hreg23 .x19 (by decide)).trans hs2_19))
    -- `+81..+84`: `a0..a3 = l, lf, ta, 1`, then `+85` `jal ra, wots_leaf_sign`
    have hstArgs := symRun_reloc l3SymArgs l3IndepArgs (l3Sub 81 4 l3BlkArgs rfl (by decide)) s5a hs5a_pc
      (by simp [Result.obligs, l3SymArgs.res, Oblig.all])
    set s5 := l3SymArgs.res.st.toState s5a (l3SymArgs.res.pc.eval s5a + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 81)) - 0x1000#64)) with hs5
    have hs5_pc : s5.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 85) := by
      rw [hs5, SymState.toState_pc]; simp only [l3SymArgs.res, E.eval]; decide
    have hregArgs : RegsPreserved [.x10, .x11, .x12, .x13] s5a s5 := SymState.regsPreserved (by decide) s5a _
    have hmemArgs : ∀ a, s5.getMem a = s5a.getMem a := SymState.memEq_of_nil l3MemNilArgs s5a _
    have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 l.val := by
      rw [hs5, SymState.toState_getReg]; simp only [l3SymArgs.res, RegFile.get, E.eval, hs5a_8]
    have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 lf := by
      rw [hs5, SymState.toState_getReg]; simp only [l3SymArgs.res, RegFile.get, E.eval, hs5a_18]
    have hs5_12 : s5.getReg .x12 = ta := by
      rw [hs5, SymState.toState_getReg]; simp only [l3SymArgs.res, RegFile.get, E.eval, hs5a_19]
    have hs5_13 : s5.getReg .x13 = 1#64 := by
      rw [hs5, SymState.toState_getReg]; simp [l3SymArgs.res, RegFile.get, E.eval]
    have hs5_2 : s5.getReg .x2 = HS_SP_FRAME := by rw [hregArgs .x2 (by decide), hregCtr .x2 (by decide), hs4_2]
    have hfjWL : fetch signImage s5 = some (.base (.JAL .x1 (-1956#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_gc_l3 85 0x85dff0ef#32 rfl s5 hs5_pc]; rfl
    have hstJWL := Steps.of_jal_ra hfjWL
    set s6 := (s5.setReg .x1 (s5.pc + 4#64)).setPC (s5.pc + signExtend21 (-1956#21)) with hs6
    have hro4 : RodataAt s4 := hro.of_memEqOutside hmem04 (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> decide)
    have hro5a : RodataAt s5a := hro4.of_memEqOutside hmemCtr (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; fin_cases l <;> decide)
    have hro6 : RodataAt s6 := hro5a.of_getMem_eq fun a _ => by rw [hs6, jal_getMem, hmemArgs]
    have hsk6 : SkSeedInMem s6 skSeed :=
      ((hsk.of_memEqOutside hmem04 (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> decide)).of_memEqOutside
        hmemCtr (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; fin_cases l <;> decide)).of_memEqOutside
        (ranges := []) (fun a _ => by rw [hs6, jal_getMem, hmemArgs]) (fun _ h => by cases h)
    have htb6 : TblAt s6 tbl :=
      ((htbl.of_memEqOutside hmem04 (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> decide)).of_memEqOutside
        hmemCtr (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; fin_cases l <;> decide)).of_getMem_eq
        (fun a => by rw [hs6, jal_getMem, hmemArgs])
    have hdig6 : ∀ ch : Fin (htL l), s6.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * ch.val)) =
        BitVec.ofNat 64 (extractDigitC l (merkleWords ans).1 (merkleWords ans).2 ch) := fun ch => by
      have hL23 := htL_le_23 l; have := ch.isLt
      rw [hs6, jal_getMem, hmemArgs, hmemCtr _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; right
        simp only [ADDR_WOTS_DIG, ADDR_CTRS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      exact hdig4 ch
    have hval : wotsValidC l (merkleWords ans).1 (merkleWords ans).2 = true := by
      unfold wotsAcceptAns wotsAcceptC at hacc; exact (Bool.and_eq_true _ _ |>.mp hacc).1
    have hwl := wotsLeafSign_spec skSeed l lf hlf1024 ta hta_lt true
      (fun ch => extractDigitC l (merkleWords ans).1 (merkleWords ans).2 ch)
      (fun _ ch => extractDigitC_le_max l _ _ hval ch) s6
      (by change s5.pc + _ = _; rw [hs5_pc]; decide)
      (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5_2])
      (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5_10])
      (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5_11])
      (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5_12])
      (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5_13]; try rfl)
      hsk6 hro6 (fun _ ch => hdig6 ch)
    refine (l3_bind_pure _ (SimRun.then_steps_var (M := 250)
      (Q := fun u lr c =>
        u.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 181) ∧ u.getReg .x10 = 0#64 ∧
        RegsPreserved hsLayerClob s4 u ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * htWotsBase l, ADDR_NARR.toNat + 32 * (htWotsBase l + htL l)),
          (ADDR_NARR.toNat + 32 * (htAuthBase l + 0), ADDR_NARR.toNat + 32 * (htAuthBase l + 8)),
          (ADDR_CTRS.toNat + 8 * l.val, ADDR_CTRS.toNat + 8 * (l.val + 1)),
          (0x1000, 0x1060), (0x1600, 0x1780), (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)] s4 u ∧
        (∀ ch : Fin (htL l), NarrNodeC u (htWotsBase l + ch.val) (lr.2 ch)) ∧
        (∀ j, 0 ≤ j → j < 8 → NarrNodeM u (htAuthBase l + j) (l3AuthVal l tbl lf j)) ∧
        u.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 ctr ∧
        c.blocks = wotsLeafBlocks l ∧ c.calls = wotsLeafCalls l ∧
        c.steps ≤ 11 + wotsLeafSteps l + 250 ∧ c.cycles ≤ 11 + wotsLeafCycles l + 250)
      (SimRun.steps_then ((hstCtr.trans hstArgs).trans hstJWL) hwl) ?hs)).conseq ?hm ?himp
    case hm => simp only [hsSymCtrSt.res, l3SymArgs.res]; omega
    case hs =>
      intro t lr c hP _
      obtain ⟨c', ⟨ht_pc, ht_sp, _, _, _, ht_narr, hregWL, hmemWL, hcwl_st, hcwl_cyc, hcwl_blk, hcwl_cal⟩, _, hc_eq⟩ := hP
      have ht_pc' : t.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 86) := by
        rw [ht_pc, hs6, jal_getReg_x1, hs5_pc]; decide
      have hstAI := symRun_reloc l3SymAInit l3IndepAInit (l3Sub 86 2 l3BlkAInit rfl (by decide)) t ht_pc'
        (by simp [Result.obligs, l3SymAInit.res, Oblig.all])
      set t1 := l3SymAInit.res.st.toState t (l3SymAInit.res.pc.eval t + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 86)) - 0x1000#64)) with ht1
      have ht1_pc : t1.pc = SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 88) := by
        rw [ht1, SymState.toState_pc]; simp only [l3SymAInit.res, E.eval]; decide
      have hregAI : RegsPreserved [.x24, .x25] t t1 := SymState.regsPreserved (by decide) t _
      have hmemAI : ∀ a, t1.getMem a = t.getMem a := SymState.memEq_of_nil l3MemNilAInit t _
      have ht1_24 : t1.getReg .x24 = BitVec.ofNat 64 (2 ^ (8 - 0)) := by
        rw [ht1, SymState.toState_getReg]; simp only [l3SymAInit.res, RegFile.get, E.eval] <;> decide
      have ht1_25 : t1.getReg .x25 = BitVec.ofNat 64 0 := by
        rw [ht1, SymState.toState_getReg]; simp only [l3SymAInit.res, RegFile.get, E.eval] <;> decide
      have ht1_9 : t1.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
        rw [hregAI .x9 (by decide), hregWL .x9 (by decide), hs6, jal_getReg_ne _ _ _ (by decide), hregArgs .x9 (by decide),
          hregCtr .x9 (by decide), hreg34 .x9 (by decide), hreg23 .x9 (by decide), hs2_9]
      have ht1_18 : t1.getReg .x18 = BitVec.ofNat 64 lf := by
        rw [hregAI .x18 (by decide), hregWL .x18 (by decide), hs6, jal_getReg_ne _ _ _ (by decide),
          hregArgs .x18 (by decide), hs5a_18]
      have ht1_27 : t1.getReg .x27 = BitVec.ofNat 64 (htH l) := by
        rw [hregAI .x27 (by decide), hregWL .x27 (by decide), hs6, jal_getReg_ne _ _ _ (by decide), hregArgs .x27 (by decide),
          hregCtr .x27 (by decide), hreg34 .x27 (by decide), hreg23 .x27 (by decide), hs2_27]
      have hwlR : ∀ rng ∈ wotsLeafSignMemRanges l true, rng.2 ≤ TBL_LO ∨ TBL_HI ≤ rng.1 := by
        intro rng hrng; unfold wotsLeafSignMemRanges at hrng
        simp only [↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl | rfl
        · left; simp only [ADDR_NARR, BitVec.toNat_ofNat, TBL_LO]; omega
        · left; decide
        · left; decide
        · right; decide
      have htb_t1 : TblAt t1 tbl := (htb6.of_memEqOutside hmemWL hwlR).of_getMem_eq (fun a => hmemAI a)
      have hro_t1 : RodataAt t1 := (hro6.of_memEqOutside hmemWL (fun rng hrng => by
          unfold wotsLeafSignMemRanges at hrng
          simp only [↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl
          · simp only [ADDR_NARR, BitVec.toNat_ofNat, RODATA_LO]; omega
          all_goals decide)).of_getMem_eq (fun a _ => hmemAI a)
      obtain ⟨stL, cycL, t2, hstL_le, hcycL_le, hstL, ht2_pc, hnarrL, hregL, hmemL⟩ :=
        l3_auth_loop l hl tbl lf hlf8 8 0 (by omega) (by omega) t1 ht1_pc ht1_9 ht1_18 ht1_24 ht1_25 ht1_27 htb_t1 hro_t1
      have hstEx := symRun_reloc l3SymExit l3IndepExit (l3Sub 116 2 l3BlkExit rfl (by decide)) t2 ht2_pc
        (by simp [Result.obligs, l3SymExit.res, Oblig.all])
      set u := l3SymExit.res.st.toState t2 (l3SymExit.res.pc.eval t2 + ((SG_PC_gc_l3 + BitVec.ofNat 64 (4 * 116)) - 0x1000#64)) with hu
      have hu_pc : u.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 181) := by
        rw [hu, SymState.toState_pc]; simp only [l3SymExit.res, E.eval]; decide
      have hu_10 : u.getReg .x10 = 0#64 := by
        rw [hu, SymState.toState_getReg]; simp [l3SymExit.res, RegFile.get, E.eval]
      have hregEx : RegsPreserved [.x10] t2 u := SymState.regsPreserved (by decide) t2 _
      have hmemEx : ∀ a, u.getMem a = t2.getMem a := SymState.memEq_of_nil l3MemNilExit t2 _
      have hmemtu : MemEqOutside [(ADDR_NARR.toNat + 32 * (htAuthBase l + 0), ADDR_NARR.toNat + 32 * (htAuthBase l + 8))] t u :=
        fun a ha => by rw [hmemEx, hmemL a ha, hmemAI]
      refine ⟨_, _, u, ?_, (hstAI.trans hstL).trans hstEx, hu_pc, hu_10, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [l3SymAInit.res, l3SymExit.res]; omega
      · intro r hr
        rw [hregEx r (fun hm => hr (reg_mem_of_subset rfl hm)), hregL r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hregAI r (fun hm => hr (reg_mem_of_subset rfl hm)), hregWL r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hs6, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
          hregArgs r (fun hm => hr (reg_mem_of_subset rfl hm)), hregCtr r (fun hm => hr (reg_mem_of_subset rfl hm))]
      · intro a ha
        have hNW := ha (ADDR_NARR.toNat + 32 * htWotsBase l, ADDR_NARR.toNat + 32 * (htWotsBase l + htL l)) (by simp)
        have hNA := ha (ADDR_NARR.toNat + 32 * (htAuthBase l + 0), ADDR_NARR.toNat + 32 * (htAuthBase l + 8)) (by simp)
        have hCT := ha (ADDR_CTRS.toNat + 8 * l.val, ADDR_CTRS.toNat + 8 * (l.val + 1)) (by simp)
        have hH := ha (0x1000, 0x1060) (by simp)
        have hW := ha (0x1600, 0x1780) (by simp)
        have hS := ha (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat) (by simp)
        rw [hmemtu a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hNA),
          hmemWL a (fun rng hrng => by
            unfold wotsLeafSignMemRanges at hrng
            simp only [↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl | rfl
            · exact hNW
            · exact hH
            · exact hW
            · exact hS),
          hs6, jal_getMem, hmemArgs, hmemCtr a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hCT)]
      · intro ch
        have hch := ch.isLt
        exact hs_narrC_pres (ht_narr rfl ch) hmemtu (by omega) (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; right; dsimp only; omega)
      · intro j _ hj
        exact hs_narrM_pres (hnarrL j (Nat.zero_le _) hj) (ranges := []) (fun a _ => hmemEx a) (by omega)
          (fun _ h => by cases h)
      · rw [hmemtu _ (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; left
              simp only [ADDR_CTRS, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
          hmemWL _ (fun rng hrng => by
            unfold wotsLeafSignMemRanges at hrng
            simp only [↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl | rfl <;>
              (simp only [ADDR_CTRS, ADDR_NARR, WL_SP_FRAME, HS_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
          hs6, jal_getMem, hmemArgs, hctr_mem5a]
      · rw [hc_eq]; simp only [ExecCost.add]; omega
      · rw [hc_eq]; simp only [ExecCost.add]; omega
      · rw [hc_eq]; simp only [ExecCost.add, hsSymCtrSt.res, l3SymArgs.res, l3SymAInit.res, l3SymExit.res]; omega
      · rw [hc_eq]; simp only [ExecCost.add, hsSymCtrSt.res, l3SymArgs.res, l3SymAInit.res, l3SymExit.res]; omega
    case himp =>
      rintro t' out' c3 ⟨lr, ⟨hu_pc, hu_10, hregU, hmemU, hwots, hauth, hctr, hblk3, hcal3, hst3, hcyc3⟩, rfl⟩ _
      have hctr_bv : (BitVec.ofNat (htCtrBits l) ctr).toNat = ctr := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hctr_lt (htCtrCap_le_powBits l))]
      rw [hc2_eq]
      simp only [ExecCost.add, hsSymLHdr.res, l3SymTa.res, l3SymTb.res, hsSymAuth0St.res, hsSymTgt.res, hsSymDigCp0.res,
        hsSymDigCp1.res, hsSymDigCp2.res, hsSymDigCp3.res, hsSymGrInit.res, L3_MAX_STEPS, L3_MAX_CYCLES] at hst2 hcyc2 ⊢
      refine ⟨hu_pc, (hregU .x2 (by decide)).trans hs4_2, (hregU .x8 (by decide)).trans hs4_8, ?_, ?_, ?_, ?_, ?_,
        fun r hr => (hregU r hr).trans (hreg04 r hr), ?_, ?_⟩
      · simp only [Option.isSome_some, ↓reduceIte]; exact hu_10
      · rw [hWLB] at hblk3; omega
      · omega
      · omega
      · omega
      · intro a ha
        have hNW := ha (ADDR_NARR.toNat + 32 * htWotsBase l, ADDR_NARR.toNat + 32 * (htWotsBase l + htL l)) (by unfold hsLayerMemRanges; simp)
        have hNA := ha (ADDR_NARR.toNat + 32 * htAuthBase l, ADDR_NARR.toNat + 32 * (htAuthBase l + htH l)) (by unfold hsLayerMemRanges; simp)
        have hCT := ha (ADDR_CTRS.toNat + 8 * l.val, ADDR_CTRS.toNat + 8 * (l.val + 1)) (by unfold hsLayerMemRanges; simp)
        have hH := ha (0x1000, 0x1060) (by unfold hsLayerMemRanges; simp)
        have hW := ha (0x1500, 0x1780) (by unfold hsLayerMemRanges; simp)
        have hA := ha (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32) (by unfold hsLayerMemRanges; simp)
        have hS := ha (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat) (by unfold hsLayerMemRanges; simp)
        rw [hmemU a (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl
              · exact hNW
              · rw [hH8] at hNA; dsimp only at hNA ⊢; omega
              · exact hCT
              · exact hH
              · dsimp only at hW ⊢; omega
              · exact hS),
          hmem04 a (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl
              · exact hH
              · dsimp only at hW ⊢; omega
              · exact hA)]
      · intro ls hls
        cases hls
        refine ⟨fun ch => hwots ch, fun j => ?_, by rw [hctr_bv]; exact hctr, by rw [hctr_bv]; exact hctr_lt⟩
        exact hauth j.val (Nat.zero_le _) (by have := j.isLt; omega)

theorem htSignL3_spec (skSeed : Node) (tbl : Nat → Nat → NodeM) (pos : Nat) (hpos : pos < BGS_POS)
    (claim : BitVec 256) (s : MachineState)
    (hpc : s.pc = SG_PC_gc_l3) (hsp : s.getReg .x2 = HS_SP_FRAME) (h8 : s.getReg .x8 = 3#64)
    (hpos_mem : s.getMem ADDR_POS = BitVec.ofNat 64 pos) (hclaim : ClaimInMem s claim)
    (hsk : SkSeedInMem s skSeed) (hro : RodataAt s) (hdense : F5d.DenseAt s) (htbl : TblAt s tbl) :
    SimRun signImage s (htSignL3Ideal skSeed tbl pos claim) L3_MAX_STEPS
      (fun t out c =>
        t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 181) ∧
        t.getReg .x2 = HS_SP_FRAME ∧ t.getReg .x8 = 3#64 ∧
        t.getReg .x10 = (if out.2.2.isSome then 0#64 else 1#64) ∧
        c.blocks = out.1 ∧ out.2.1 ≤ c.calls ∧
        c.steps ≤ L3_MAX_STEPS ∧ c.cycles ≤ L3_MAX_CYCLES ∧
        RegsPreserved hsLayerClob s t ∧
        MemEqOutside (hsLayerMemRanges (3 : Fin 4)) s t ∧
        (∀ ls, out.2.2 = some ls →
          (∀ ch : Fin (htL (3 : Fin 4)), NarrNodeC t (htWotsBase (3 : Fin 4) + ch.val) (ls.wots ch)) ∧
          (∀ j : Fin (htH (3 : Fin 4)), NarrNodeM t (htAuthBase (3 : Fin 4) + j.val) (ls.auth j)) ∧
          t.getMem (ADDR_CTRS + BitVec.ofNat 64 24) = BitVec.ofNat 64 ls.ctr.toNat ∧
          ls.ctr.toNat < htCtrCap (3 : Fin 4))) :=
  l3_main 3 rfl skSeed tbl pos hpos claim s hpc hsp h8 hpos_mem hclaim hsk hro hdense htbl

end ShrincsGolfCandidate.F5_2871.Machine.GcL3Proof
