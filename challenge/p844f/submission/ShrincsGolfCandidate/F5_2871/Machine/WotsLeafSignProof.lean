import ShrincsGolfCandidate.F5_2871.Machine.Base
import ShrincsGolfCandidate.F5_2871.Machine.WotsEvalProof
import ShrincsGolfCandidate.F5_2871.Machine.BgsBuildOwnerProof

/-!
# F5_2871 RV64IM `wots_leaf_sign` Refinement Proof (`WotsLeafSignProof.lean`)

Proves exact query-for-query lockstep bisimulation between `SG_CODE_wots_leaf_sign`
(`0x21b0#64`, 145 insns) and `wotsLeafSignIdeal`, establishing:
- `evalWithAnswerFn_wotsLeafSignIdeal`: computes `wotsLeafF h skSeed l ta lf` and,
  when `tap = true`, yields the tapped WOTS+C signature chains for each `c : Fin (htL l)`.
- `wotsLeafSignIdeal_bounded`: `AllQueriesBounded (wotsLeafSignIdeal skSeed l lf ta tap dig)`.
- `wotsLeafSign_spec`: `SimRun signImage` refinement with exact compression blocks
  `htL l * htW l + 6`, exact hash calls `htL l * htW l + 1`, exact `ADDR_NARR[htWotsBase l ..]`
  tapped writes when `tap = true`, and tight step/cycle bounds.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.WotsLeafSignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
open ShrincsGolfCandidate.F5_2871.Machine.BgsBuildOwnerProof

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

abbrev SG_WL_BASE : Word := 0x21dc#64
abbrev HS_SP_FRAME : Word := 0xfffad0#64
abbrev WL_SP_FRAME : Word := 0xfffa60#64

def wotsLeafSignClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

def wotsLeafSignMemRanges (l : Fin 4) (tap : Bool) : List (Nat × Nat) :=
  (if tap then [(ADDR_NARR.toNat + 32 * htWotsBase l, ADDR_NARR.toNat + 32 * (htWotsBase l + htL l))] else []) ++
  [(0x1000, 0x1060), (0x1600, 0x1780), (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)]

def wotsLeafBlocks (l : Fin 4) : Nat := htL l * htW l + 6
def wotsLeafCalls (l : Fin 4) : Nat := htL l * htW l + 1
def wotsLeafSteps (l : Fin 4) : Nat := 250 + htL l * (120 + 27 * htW l)
def wotsLeafCycles (l : Fin 4) : Nat :=
  300 + 6 * ORACLE_QUERY_RISCV_CYCLES + htL l * (140 + (36 + ORACLE_QUERY_RISCV_CYCLES) * htW l)

private theorem SimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

private theorem SimRun.bind_pure {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (f : α → β) (h : SimRun image s ideal m P) :
    SimRun image s (ideal >>= fun a => pure (f a)) m (fun t b c => ∃ a, P t a c ∧ b = f a) := by
  simpa only [← map_eq_pure_bind] using h.map f

/-! ### Section 1: Monadic Ideal `wotsLeafSignIdeal` & Exact Semantics -/

def wotsChainStepIdeal (skSeed : Node) (l : Fin 4) (lf c : Nat) (ta : Word)
    (tap : Bool) (d : Nat) : OracleComp HashSpec (NodeC × NodeC) :=
  qQuery (reqPrfWots l.val lf c ta skSeed) >>= fun prfAns =>
    if tap then
      chainIdealC (w0WotsStep l.val lf c 0) ta 32 0 (loNodeC prfAns) d >>= fun mid =>
      chainIdealC (w0WotsStep l.val lf c 0) ta 32 d mid (htW l - 1 - d) >>= fun fin =>
      pure (fin, mid)
    else
      chainIdealC (w0WotsStep l.val lf c 0) ta 32 0 (loNodeC prfAns) (htW l - 1) >>= fun fin =>
      pure (fin, zeroNodeC)

def wotsLeafWotsLoopIdeal (skSeed : Node) (l : Fin 4) (lf : Nat) (ta : Word)
    (tap : Bool) (dig : Fin (htL l) → Nat) :
    Nat → Nat → (Fin (htL l) → NodeC) → (Fin (htL l) → NodeC) →
    OracleComp HashSpec ((Fin (htL l) → NodeC) × (Fin (htL l) → NodeC))
  | 0, _, endsAcc, midAcc => pure (endsAcc, midAcc)
  | rem + 1, c, endsAcc, midAcc =>
    if hc : c < htL l then
      wotsChainStepIdeal skSeed l lf c ta tap (dig ⟨c, hc⟩) >>= fun pair =>
      wotsLeafWotsLoopIdeal skSeed l lf ta tap dig rem (c + 1)
        (fun j => if j.val = c then pair.1 else endsAcc j)
        (fun j => if j.val = c then pair.2 else midAcc j)
    else pure (endsAcc, midAcc)

def wotsLeafSignIdeal (skSeed : Node) (l : Fin 4) (lf : Nat) (ta : Word)
    (tap : Bool) (dig : Fin (htL l) → Nat) :
    OracleComp HashSpec (NodeM × (Fin (htL l) → NodeC)) := do
  let res ← wotsLeafWotsLoopIdeal skSeed l lf ta tap dig (htL l) 0 (fun _ => zeroNodeC) (fun _ => zeroNodeC)
  let leafAns ← qQuery (reqWotsCompress (htL l) (htL_le_23 l) l.val lf ta res.1)
  pure (loNodeM leafAns, res.2)

attribute [irreducible] wotsLeafSignIdeal

theorem wotsLeafSignIdeal_eq (skSeed : Node) (l : Fin 4) (lf : Nat) (ta : Word)
    (tap : Bool) (dig : Fin (htL l) → Nat) :
    wotsLeafSignIdeal skSeed l lf ta tap dig =
      (do
        let res ← wotsLeafWotsLoopIdeal skSeed l lf ta tap dig (htL l) 0 (fun _ => zeroNodeC) (fun _ => zeroNodeC)
        let leafAns ← qQuery (reqWotsCompress (htL l) (htL_le_23 l) l.val lf ta res.1)
        pure (loNodeM leafAns, res.2)) := by
  unfold wotsLeafSignIdeal; rfl

private theorem evalWithAnswerFn_wotsLeafWotsLoop (h : Hash) (skSeed : Node) (l : Fin 4)
    (lf : Nat) (ta : Word) (tap : Bool) (dig : Fin (htL l) → Nat)
    (hdig : tap = true → ∀ c, dig c ≤ htW l - 1) :
    ∀ (rem c : Nat) (_hcr : c + rem = htL l) (endsAcc midAcc : Fin (htL l) → NodeC),
      let out := evalWithAnswerFn h (wotsLeafWotsLoopIdeal skSeed l lf ta tap dig rem c endsAcc midAcc)
      (∀ j : Fin (htL l),
        out.1 j =
          if c ≤ j.val then
            wotsChainF h l lf j.val ta 0 (loNodeC (h (reqPrfWots l.val lf j.val ta skSeed))) (htW l - 1)
          else endsAcc j) ∧
      (tap = true → ∀ j : Fin (htL l),
        out.2 j =
          if c ≤ j.val then
            wotsChainF h l lf j.val ta 0 (loNodeC (h (reqPrfWots l.val lf j.val ta skSeed))) (dig j)
          else midAcc j) := by
  intro rem; induction rem with
  | zero =>
    intro c hcr endsAcc midAcc
    unfold wotsLeafWotsLoopIdeal; simp only [evalWithAnswerFn_pure]
    refine ⟨fun j => by have := j.isLt; simp [show ¬ c ≤ j.val by omega],
      fun _ j => by have := j.isLt; simp [show ¬ c ≤ j.val by omega]⟩
  | succ r ih =>
    intro c hcr endsAcc midAcc
    have hc : c < htL l := by omega
    have hw_le : htW l - 1 ≤ 256 := by fin_cases l <;> decide
    unfold wotsLeafWotsLoopIdeal; rw [dif_pos hc, evalWithAnswerFn_bind]
    have hpair1 : (evalWithAnswerFn h (wotsChainStepIdeal skSeed l lf c ta tap (dig ⟨c, hc⟩))).1 =
        wotsChainF h l lf c ta 0 (loNodeC (h (reqPrfWots l.val lf c ta skSeed))) (htW l - 1) := by
      unfold wotsChainStepIdeal; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
      cases htp : tap with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        exact evalWithAnswerFn_chainIdealC_wots h l lf c ta 0 (htW l - 1) (by omega) _
      | true =>
        have hdle := hdig htp ⟨c, hc⟩
        simp only [↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        rw [evalWithAnswerFn_chainIdealC_wots h l lf c ta 0 (dig ⟨c, hc⟩) (by omega) _,
          evalWithAnswerFn_chainIdealC_wots h l lf c ta (dig ⟨c, hc⟩) (htW l - 1 - dig ⟨c, hc⟩) (by omega) _]
        have ha := wotsChainF_add h l lf c ta 0 (loNodeC (h (reqPrfWots l.val lf c ta skSeed))) (dig ⟨c, hc⟩) (htW l - 1 - dig ⟨c, hc⟩)
        rw [Nat.zero_add, Nat.add_sub_cancel' hdle] at ha; exact ha
    have hpair2 : tap = true → (evalWithAnswerFn h (wotsChainStepIdeal skSeed l lf c ta tap (dig ⟨c, hc⟩))).2 =
        wotsChainF h l lf c ta 0 (loNodeC (h (reqPrfWots l.val lf c ta skSeed))) (dig ⟨c, hc⟩) := fun htp => by
      have hdle := hdig htp ⟨c, hc⟩
      unfold wotsChainStepIdeal; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, htp, ↓reduceIte, evalWithAnswerFn_pure]
      exact evalWithAnswerFn_chainIdealC_wots h l lf c ta 0 (dig ⟨c, hc⟩) (by omega) _
    obtain ⟨ih1, ih2⟩ := ih (c + 1) (by omega)
      (fun j => if j.val = c then (evalWithAnswerFn h (wotsChainStepIdeal skSeed l lf c ta tap (dig ⟨c, hc⟩))).1 else endsAcc j)
      (fun j => if j.val = c then (evalWithAnswerFn h (wotsChainStepIdeal skSeed l lf c ta tap (dig ⟨c, hc⟩))).2 else midAcc j)
    refine ⟨fun j => ?_, fun htp j => ?_⟩
    · rw [ih1 j]
      by_cases hjc : j.val = c
      · have hlt : ¬ (c + 1 ≤ j.val) := by omega
        rw [if_neg hlt, if_pos hjc, if_pos (by omega : c ≤ j.val), hpair1, hjc]
      · by_cases hge : c + 1 ≤ j.val
        · rw [if_pos hge, if_pos (by omega : c ≤ j.val)]
        · rw [if_neg hge, if_neg hjc, if_neg (by omega : ¬ c ≤ j.val)]
    · rw [ih2 htp j]
      by_cases hjc : j.val = c
      · have hlt : ¬ (c + 1 ≤ j.val) := by omega
        have hjEq : j = ⟨c, hc⟩ := Fin.ext hjc
        rw [if_neg hlt, if_pos hjc, if_pos (by omega : c ≤ j.val), hpair2 htp, ← hjEq, hjc]
      · by_cases hge : c + 1 ≤ j.val
        · rw [if_pos hge, if_pos (by omega : c ≤ j.val)]
        · rw [if_neg hge, if_neg hjc, if_neg (by omega : ¬ c ≤ j.val)]

theorem evalWithAnswerFn_wotsLeafSignIdeal (h : Hash) (skSeed : Node) (l : Fin 4)
    (lf : Nat) (ta : Word) (tap : Bool) (dig : Fin (htL l) → Nat)
    (hdig : tap = true → ∀ c, dig c ≤ htW l - 1) :
    let res := evalWithAnswerFn h (wotsLeafSignIdeal skSeed l lf ta tap dig)
    res.1 = wotsLeafF h skSeed l ta lf ∧
    (tap = true → ∀ c : Fin (htL l),
      res.2 c = wotsChainF h l lf c.val ta 0 (loNodeC (h (reqPrfWots l.val lf c.val ta skSeed))) (dig c)) := by
  intro res; dsimp only [res]; rw [wotsLeafSignIdeal_eq]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, evalWithAnswerFn_pure]
  obtain ⟨h1, h2⟩ := evalWithAnswerFn_wotsLeafWotsLoop h skSeed l lf ta tap dig hdig
    (htL l) 0 (Nat.zero_add _) (fun _ => zeroNodeC) (fun _ => zeroNodeC)
  refine ⟨?_, fun htp c => by simpa only [Nat.zero_le, ↓reduceIte] using h2 htp c⟩
  have hends : (evalWithAnswerFn h (wotsLeafWotsLoopIdeal skSeed l lf ta tap dig (htL l) 0
      (fun _ => zeroNodeC) (fun _ => zeroNodeC))).1 =
      fun c : Fin (htL l) =>
        wotsChainF h l lf c.val ta 0 (loNodeC (h (reqPrfWots l.val lf c.val ta skSeed))) (htW l - 1) := by
    funext c; simpa only [Nat.zero_le, ↓reduceIte] using h1 c
  rw [hends]; rfl

theorem wotsLeafWotsLoopIdeal_bounded (skSeed : Node) (l : Fin 4) (lf : Nat) (ta : Word)
    (tap : Bool) (dig : Fin (htL l) → Nat) :
    ∀ rem c endsAcc midAcc, AllQueriesBounded (wotsLeafWotsLoopIdeal skSeed l lf ta tap dig rem c endsAcc midAcc) := by
  intro rem; induction rem with
  | zero => intro _ _ _; exact trivial
  | succ r ih =>
    intro c endsAcc midAcc; unfold wotsLeafWotsLoopIdeal
    split
    · refine allQueriesBounded_bind ?_ fun _ => ih (c + 1) _ _
      unfold wotsChainStepIdeal
      refine allQueriesBounded_bind ⟨by simp [reqPrfWots, qBlock1], fun _ => trivial⟩ fun _ => ?_
      cases tap <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact allQueriesBounded_bind (chainIdealC_bounded ..) fun _ => trivial
      · exact allQueriesBounded_bind (chainIdealC_bounded ..) fun _ =>
          allQueriesBounded_bind (chainIdealC_bounded ..) fun _ => trivial
    · exact trivial

theorem wotsLeafSignIdeal_bounded (skSeed : Node) (l : Fin 4) (lf : Nat) (ta : Word)
    (tap : Bool) (dig : Fin (htL l) → Nat) :
    AllQueriesBounded (wotsLeafSignIdeal skSeed l lf ta tap dig) := by
  rw [wotsLeafSignIdeal_eq]
  exact allQueriesBounded_bind (wotsLeafWotsLoopIdeal_bounded ..) fun _ =>
    allQueriesBounded_bind ⟨by simp [reqWotsCompress, qBlock6], fun _ => trivial⟩ fun _ => trivial

/-! ### Section 2: Symbolic Basic Blocks of `SG_CODE_wots_leaf_sign` (`0x21b0#64`, 145 insns) -/

private theorem wlSub (k n : Nat) (blk : List (BitVec 32))
    (h : blk = (SG_CODE_wots_leaf_sign.drop k).take n) (hle : k + n ≤ 145) :
    CodeAt signImage (SG_WL_BASE + BitVec.ofNat 64 (4 * k)) blk := by
  rw [h]; exact CodeAt.sub codeAt_SG_wots_leaf_sign k n hle

private def wlBlkProl1 : List (BitVec 32) := SG_CODE_wots_leaf_sign.take 12
private def wlBlkProl2 : List (BitVec 32) := (SG_CODE_wots_leaf_sign.drop 12).take 16
private def wlBlkZero : List (BitVec 32) := (SG_CODE_wots_leaf_sign.drop 28).take 3
private def wlBlkHdr : List (BitVec 32) := (SG_CODE_wots_leaf_sign.drop 31).take 11
private def wlBlkPrf1 : List (BitVec 32) := (SG_CODE_wots_leaf_sign.drop 42).take 9
private def wlBlkPrf2 : List (BitVec 32) := (SG_CODE_wots_leaf_sign.drop 51).take 13
private def wlBlkStepHdr : List (BitVec 32) := (SG_CODE_wots_leaf_sign.drop 66).take 7
private def wlBlkTap1 : List (BitVec 32) := (SG_CODE_wots_leaf_sign.drop 73).take 9
private def wlBlkTapSt : List (BitVec 32) := (SG_CODE_wots_leaf_sign.drop 83).take 7
private def wlBlkTap2 : List (BitVec 32) := (SG_CODE_wots_leaf_sign.drop 90).take 9
private def wlBlkTapJmp : List (BitVec 32) := (SG_CODE_wots_leaf_sign.drop 100).take 1
private def wlBlkFull : List (BitVec 32) := (SG_CODE_wots_leaf_sign.drop 101).take 5
private def wlBlkPack : List (BitVec 32) := (SG_CODE_wots_leaf_sign.drop 107).take 14
private def wlBlkComp : List (BitVec 32) := (SG_CODE_wots_leaf_sign.drop 121).take 9
private def wlBlkEp : List (BitVec 32) := (SG_CODE_wots_leaf_sign.drop 132).take 12

shrincs_block wlSymProl1 := symRun {} wlBlkProl1 0x1000#64 14
shrincs_block wlSymProl2 := symRun {} wlBlkProl2 0x1000#64 18
shrincs_block wlSymZero := symRun {} wlBlkZero 0x1000#64 6
shrincs_block wlSymHdr := symRun {} wlBlkHdr 0x1000#64 14
shrincs_block wlSymPrf1 := symRun {} wlBlkPrf1 0x1000#64 12
shrincs_block wlSymPrf2 := symRun {} wlBlkPrf2 0x1000#64 16
shrincs_block wlSymStepHdr := symRun {} wlBlkStepHdr 0x1000#64 10
shrincs_block wlSymTap1 := symRun {} wlBlkTap1 0x1000#64 12
shrincs_block wlSymTapSt := symRun {} wlBlkTapSt 0x1000#64 10
shrincs_block wlSymTap2 := symRun {} wlBlkTap2 0x1000#64 12
shrincs_block wlSymTapJmp := symRun {} wlBlkTapJmp 0x1000#64 4
shrincs_block wlSymFull := symRun {} wlBlkFull 0x1000#64 8
shrincs_block wlSymPack := symRun {} wlBlkPack 0x1000#64 16
shrincs_block wlSymComp := symRun {} wlBlkComp 0x1000#64 12
shrincs_block wlSymEp := symRun {} wlBlkEp 0x1000#64 14

private theorem wlIndepProl1 : allPcIndep wlBlkProl1 = true := rfl
private theorem wlIndepProl2 : allPcIndep wlBlkProl2 = true := rfl
private theorem wlIndepZero : allPcIndep wlBlkZero = true := rfl
private theorem wlIndepHdr : allPcIndep wlBlkHdr = true := rfl
private theorem wlIndepPrf1 : allPcIndep wlBlkPrf1 = true := rfl
private theorem wlIndepPrf2 : allPcIndep wlBlkPrf2 = true := rfl
private theorem wlIndepStepHdr : allPcIndep wlBlkStepHdr = true := rfl
private theorem wlIndepTap1 : allPcIndep wlBlkTap1 = true := rfl
private theorem wlIndepTapSt : allPcIndep wlBlkTapSt = true := rfl
private theorem wlIndepTap2 : allPcIndep wlBlkTap2 = true := rfl
private theorem wlIndepTapJmp : allPcIndep wlBlkTapJmp = true := rfl
private theorem wlIndepFull : allPcIndep wlBlkFull = true := rfl
private theorem wlIndepPack : allPcIndep wlBlkPack = true := rfl
private theorem wlIndepComp : allPcIndep wlBlkComp = true := rfl
private theorem wlIndepEp : allPcIndep wlBlkEp = true := rfl

private theorem wlMemNilProl2 : wlSymProl2.res.st.mem = [] := rfl
private theorem wlMemNilStepHdr : wlSymStepHdr.res.st.mem = [] := rfl
private theorem wlMemNilTap1 : wlSymTap1.res.st.mem = [] := rfl
private theorem wlMemNilTap2 : wlSymTap2.res.st.mem = [] := rfl
private theorem wlMemNilTapJmp : wlSymTapJmp.res.st.mem = [] := rfl
private theorem wlMemNilFull : wlSymFull.res.st.mem = [] := rfl
private theorem wlMemNilEp : wlSymEp.res.st.mem = [] := rfl

/-! ### Section 3: BitVec, Addressing, and `WbufInvL` Helpers -/

private def WbufInvL (s : MachineState) (l : Fin 4) (lf : Nat) (ta : Word)
    (c : Nat) (hc : c ≤ htL l) (acc : Fin (htL l) → NodeC) : Prop :=
  s.getMem ADDR_WBUF = w0WotsCompress l.val lf ta ∧
  ∀ (j : Fin 48) (_hj : 0 < j.val),
    s.getMem (ADDR_WBUF + BitVec.ofNat 64 (8 * j.val)) =
      if h : j.val < 1 + 2 * c then
        let idx : Fin (htL l) := ⟨(j.val - 1) / 2, lt_of_lt_of_le (by omega) hc⟩
        if (j.val - 1) % 2 = 0 then (wotsSlotWords (acc idx)).1
        else (wotsSlotWords (acc idx)).2
      else 0#64

private theorem wbuf_slot_addr (c : Nat) (_hc : c < 23) :
    (BitVec.ofNat 64 c <<< 4) + 0x1608#64 = ADDR_WBUF + BitVec.ofNat 64 (8 * (1 + 2 * c)) ∧
    (BitVec.ofNat 64 c <<< 4) + 0x1610#64 = ADDR_WBUF + BitVec.ofNat 64 (8 * (1 + 2 * c + 1)) := by
  constructor <;> (apply BitVec.eq_of_toNat_eq; simp only [ADDR_WBUF, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega)

private theorem wl_wdig_addr (c : Nat) (_hc : c < 23) :
    (BitVec.ofNat 64 c <<< 3) + 0x1500#64 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

private theorem wl_narr_addr_fold (l : Fin 4) (c : Nat) (hc : c < htL l) (off : Nat) (_hoff : off < 32) :
    ((BitVec.ofNat 64 (htWotsBase l) + BitVec.ofNat 64 c) <<< 5) + BitVec.ofNat 64 (0x2000 + off) =
      ADDR_NARR + BitVec.ofNat 64 (32 * (htWotsBase l + c) + off) := by
  have hlt : htWotsBase l + c < 135 := by fin_cases l <;> (simp [htWotsBase, htL, htLLo, htLHi] at hc ⊢; omega)
  rw [bv_ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

private theorem wl_htparam_addr (l : Fin 4) (f : Fin 16) :
    (BitVec.ofNat 64 l.val <<< 7) + BitVec.ofNat 64 (0xfffb50 + 8 * f.val) =
      DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * f.val) := by
  have hl := l.isLt; have hf := f.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [DATA_BASE, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

private theorem quint_and31 (q : Fin 35) : (quint64 q &&& 31#64) = BitVec.ofNat 64 (q.val % 32) := by
  fin_cases q <;> decide

private theorem quint_shr5 (q : Fin 35) : (quint64 q >>> 5) = BitVec.ofNat 64 (q.val / 32) := by
  fin_cases q <;> decide

private theorem bv_ofNat_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega)]
  have : 2 ^ 64 - b + a = 2 ^ 64 + (a - b) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem w0PrfWots_rv64 (l lf c : Nat) (hl : l < 4) (hlf : lf < 1024) (hc : c < 23) :
    ((BitVec.ofNat 64 l <<< 8) ||| 5#64) ||| (BitVec.ofNat 64 lf <<< 12) ||| (BitVec.ofNat 64 c <<< 24) =
      w0PrfWots l lf c := by
  have h1 : (BitVec.ofNat 64 l <<< 8) ||| 5#64 = BitVec.ofNat 64 (5 + 2 ^ 8 * l) := by
    rw [BitVec.or_comm, bv_or_shift_eq_add (by decide : 5 < 2 ^ 8) (by decide) (by omega)]; congr 1; omega
  have h2 : BitVec.ofNat 64 (5 + 2 ^ 8 * l) ||| (BitVec.ofNat 64 lf <<< 12) =
      BitVec.ofNat 64 (5 + 2 ^ 8 * l + 2 ^ 12 * lf) := by
    rw [bv_or_shift_eq_add (by omega : 5 + 2 ^ 8 * l < 2 ^ 12) (by decide) (by omega)]; congr 1; omega
  have h3 : BitVec.ofNat 64 (5 + 2 ^ 8 * l + 2 ^ 12 * lf) ||| (BitVec.ofNat 64 c <<< 24) =
      BitVec.ofNat 64 (5 + 2 ^ 8 * l + 2 ^ 12 * lf + 2 ^ 24 * c) := by
    rw [bv_or_shift_eq_add (by omega : 5 + 2 ^ 8 * l + 2 ^ 12 * lf < 2 ^ 24) (by decide) (by omega)]; congr 1; omega
  rw [h1, h2, h3]; unfold w0PrfWots
  rw [Nat.mod_eq_of_lt (by omega : l < 16), Nat.mod_eq_of_lt (by omega : lf < 4096), Nat.mod_eq_of_lt (by omega : c < 256)]

private theorem w0WotsStep_rv64 (l lf c : Nat) (hl : l < 4) (hlf : lf < 1024) (hc : c < 23) :
    ((BitVec.ofNat 64 l <<< 8) ||| 24#64) ||| (BitVec.ofNat 64 lf <<< 12) ||| (BitVec.ofNat 64 c <<< 24) =
      w0WotsStep l lf c 0 := by
  have h1 : (BitVec.ofNat 64 l <<< 8) ||| 24#64 = BitVec.ofNat 64 (24 + 2 ^ 8 * l) := by
    rw [BitVec.or_comm, bv_or_shift_eq_add (by decide : 24 < 2 ^ 8) (by decide) (by omega)]; congr 1; omega
  have h2 : BitVec.ofNat 64 (24 + 2 ^ 8 * l) ||| (BitVec.ofNat 64 lf <<< 12) =
      BitVec.ofNat 64 (24 + 2 ^ 8 * l + 2 ^ 12 * lf) := by
    rw [bv_or_shift_eq_add (by omega : 24 + 2 ^ 8 * l < 2 ^ 12) (by decide) (by omega)]; congr 1; omega
  have h3 : BitVec.ofNat 64 (24 + 2 ^ 8 * l + 2 ^ 12 * lf) ||| (BitVec.ofNat 64 c <<< 24) =
      BitVec.ofNat 64 (24 + 2 ^ 8 * l + 2 ^ 12 * lf + 2 ^ 24 * c) := by
    rw [bv_or_shift_eq_add (by omega : 24 + 2 ^ 8 * l + 2 ^ 12 * lf < 2 ^ 24) (by decide) (by omega)]; congr 1; omega
  rw [h1, h2, h3]; unfold w0WotsStep
  simp only [Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  rw [Nat.mod_eq_of_lt (by omega : l < 16), Nat.mod_eq_of_lt (by omega : lf < 4096), Nat.mod_eq_of_lt (by omega : c < 256)]

private theorem w0WotsCompress_rv64 (l lf : Nat) (ta : Word) (hl : l < 4) (hlf : lf < 1024) (hta : ta.toNat < 2 ^ 40) :
    ((BitVec.ofNat 64 l <<< 8) ||| 28#64) ||| (BitVec.ofNat 64 lf <<< 12) ||| (ta <<< 24) =
      w0WotsCompress l lf ta := by
  have h1 : (BitVec.ofNat 64 l <<< 8) ||| 28#64 = BitVec.ofNat 64 (28 + 2 ^ 8 * l) := by
    rw [BitVec.or_comm, bv_or_shift_eq_add (by decide : 28 < 2 ^ 8) (by decide) (by omega)]; congr 1; omega
  have h2 : BitVec.ofNat 64 (28 + 2 ^ 8 * l) ||| (BitVec.ofNat 64 lf <<< 12) =
      BitVec.ofNat 64 (28 + 2 ^ 8 * l + 2 ^ 12 * lf) := by
    rw [bv_or_shift_eq_add (by omega : 28 + 2 ^ 8 * l < 2 ^ 12) (by decide) (by omega)]; congr 1; omega
  have hta_eq : ta = BitVec.ofNat 64 ta.toNat := BitVec.eq_of_toNat_eq (by simp)
  have h3 : BitVec.ofNat 64 (28 + 2 ^ 8 * l + 2 ^ 12 * lf) ||| (ta <<< 24) =
      BitVec.ofNat 64 (28 + 2 ^ 8 * l + 2 ^ 12 * lf + 2 ^ 24 * ta.toNat) := by
    conv_lhs => rw [hta_eq]
    rw [bv_or_shift_eq_add (by omega : 28 + 2 ^ 8 * l + 2 ^ 12 * lf < 2 ^ 24) (by decide) (by omega)]; congr 1; omega
  rw [h1, h2, h3]; unfold w0WotsCompress
  rw [Nat.mod_eq_of_lt (by omega : l < 16), Nat.mod_eq_of_lt (by omega : lf < 4096), Nat.mod_eq_of_lt hta]

private theorem ovf_update (l : Fin 4) (c : Nat) (hc : c < htL l) (acc : Fin (htL l) → NodeC)
    (hz : ∀ j : Fin (htL l), c ≤ j.val → (acc j).2.2.val = 0) (endC : NodeC) :
    wotsOverflowMask acc ||| (BitVec.ofNat 64 (endC.2.2.val / 32) <<< c) =
      wotsOverflowMask (fun j : Fin (htL l) => if j.val = c then endC else acc j) := by
  have hL23 := htL_le_23 l
  have hsum_lt : (∑ j : Fin (htL l), ((acc j).2.2.val / 32) * 2 ^ j.val) < 2 ^ c := by
    have hsplit : (∑ j : Fin (htL l), ((acc j).2.2.val / 32) * 2 ^ j.val) =
        ∑ j : Fin c, ((acc ⟨j.val, by omega⟩).2.2.val / 32) * 2 ^ j.val := by
      have hfilt : (∑ j : Fin (htL l), ((acc j).2.2.val / 32) * 2 ^ j.val) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (htL l) => j.val < c), ((acc j).2.2.val / 32) * 2 ^ j.val := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        simp [hz j hnot]
      rw [hfilt]
      refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hsplit]
    have aux : ∀ (k : Nat) (f : Fin k → Nat), (∀ i, f i < 2) → (∑ i : Fin k, f i * 2 ^ i.val) < 2 ^ k := by
      intro k; induction k with
      | zero => intros; simp
      | succ k ih =>
        intro f hf; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
        have h2 : f (Fin.last k) ≤ 1 := Nat.lt_succ_iff.mp (hf (Fin.last k))
        have h3 : f (Fin.last k) * 2 ^ k ≤ 2 ^ k := by simpa using Nat.mul_le_mul_right (2 ^ k) h2
        rw [pow_succ]; omega
    exact aux c _ (fun j => by have := (acc ⟨j.val, by omega⟩).2.2.isLt; omega)
  have hbit_lt : endC.2.2.val / 32 < 2 := by have := endC.2.2.isLt; omega
  have hpow_le : 2 ^ c ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by omega)
  have hprod : (endC.2.2.val / 32) * 2 ^ c ≤ 2 ^ 23 := by
    have hle1 : endC.2.2.val / 32 ≤ 1 := by omega
    exact le_trans (Nat.mul_le_mul_right (2 ^ c) hle1) (by simpa using hpow_le)
  have hor := bv_or_shift_eq_add hsum_lt (by omega : c ≤ 64)
    (show (endC.2.2.val / 32) * 2 ^ c < 2 ^ 64 by omega)
  unfold wotsOverflowMask
  rw [hor]; congr 1
  have hadd : (∑ j : Fin (htL l), ((if j.val = c then endC else acc j).2.2.val / 32) * 2 ^ j.val) =
      (∑ j : Fin (htL l), ((acc j).2.2.val / 32) * 2 ^ j.val) + (endC.2.2.val / 32) * 2 ^ c := by
    have h1 := Finset.add_sum_erase Finset.univ
      (fun j : Fin (htL l) => ((if j.val = c then endC else acc j).2.2.val / 32) * 2 ^ j.val)
      (Finset.mem_univ (⟨c, hc⟩ : Fin (htL l)))
    have h2 := Finset.add_sum_erase Finset.univ
      (fun j : Fin (htL l) => ((acc j).2.2.val / 32) * 2 ^ j.val)
      (Finset.mem_univ (⟨c, hc⟩ : Fin (htL l)))
    have hcongr : (∑ x ∈ Finset.univ.erase (⟨c, hc⟩ : Fin (htL l)),
        ((if x.val = c then endC else acc x).2.2.val / 32) * 2 ^ x.val) =
        ∑ x ∈ Finset.univ.erase (⟨c, hc⟩ : Fin (htL l)), ((acc x).2.2.val / 32) * 2 ^ x.val := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : x.val ≠ c := fun heq => (Finset.mem_erase.mp hx).1 (Fin.ext heq)
      simp [hne]
    have hz_c : ((acc ⟨c, hc⟩).2.2.val / 32) * 2 ^ c = 0 := by simp [hz ⟨c, hc⟩ le_rfl]
    simp only [↓reduceIte] at h1; dsimp only at h1 h2; omega
  rw [hadd]

private theorem narrNodeC_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {idx : Nat} {v : NodeC} (h : NarrNodeC s idx v) (hm : MemEqOutside ranges s t)
    (hidx : idx < 256)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ ADDR_NARR.toNat + 32 * idx ∨ ADDR_NARR.toNat + 32 * (idx + 1) ≤ rng.1) :
    NarrNodeC t idx v := by
  have hget : ∀ off : Nat, off < 24 →
      t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + off)) =
        s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + off)) := fun off hoff =>
    hm _ (fun rng hrng => by
      have hto : (ADDR_NARR + BitVec.ofNat 64 (32 * idx + off)).toNat = ADDR_NARR.toNat + 32 * idx + off := by
        simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hto]; rcases hr rng hrng with h1 | h2 <;> omega)
  exact ⟨(hget 0 (by decide)).trans h.1, (hget 8 (by decide)).trans h.2.1, (hget 16 (by decide)).trans h.2.2⟩

/-! ### Section 4: `ADDR_WBUF` Zero Loop (`[28..30]`) -/

private theorem wl_zero_loop :
    ∀ (rem k : Nat) (_hk : k + rem = 48) (_hpos : 0 < rem) (s : MachineState),
      s.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 28) →
      s.getReg .x5 = ADDR_WBUF + BitVec.ofNat 64 (8 * k) →
      s.getReg .x6 = ADDR_WBUF + 384#64 →
      (∀ j : Nat, j < k → s.getMem (ADDR_WBUF + BitVec.ofNat 64 (8 * j)) = 0#64) →
      ∃ t : MachineState,
        Steps signImage s (3 * rem) (3 * rem) t ∧
        t.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 31) ∧
        (∀ j : Fin 48, t.getMem (ADDR_WBUF + BitVec.ofNat 64 (8 * j.val)) = 0#64) ∧
        RegsPreserved [.x5] s t ∧
        MemEqOutside [(0x1600, 0x1780)] s t := by
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ r ih =>
    intro k hk _ s hpc h5 h6 hzero
    have hobl : wlSymZero.res.obligs s := by
      simp only [Result.obligs, wlSymZero.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero, and_true, true_and]
      apply accessValid_of_nat <;> (simp only [ADDR_WBUF, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc wlSymZero wlIndepZero (wlSub 28 3 wlBlkZero rfl (by decide)) s hpc hobl
    set u := wlSymZero.res.st.toState s (wlSymZero.res.pc.eval s + ((SG_WL_BASE + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hu
    have hadd : ADDR_WBUF + BitVec.ofNat 64 (8 * k) + 8#64 = ADDR_WBUF + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [BitVec.add_assoc, bv_ofNat_add]; rfl
    have hu5 : u.getReg .x5 = ADDR_WBUF + BitVec.ofNat 64 (8 * (k + 1)) := by
      simp only [hu, SymState.toState_getReg, wlSymZero.res, RegFile.get, E.eval, BinOp.eval, h5, hadd]
    have hreg : RegsPreserved [.x5] s u := SymState.regsPreserved (by decide) s _
    have hmem : MemEqOutside [(0x1600, 0x1780)] s u := by
      rw [hu]; apply SymState.memEqOutside s _
      intro kv hkv a ha; have h0 := ha (0x1600, 0x1780) (by simp)
      simp only [wlSymZero.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      intro heq; simp only [Addr.eval, E.eval, h5, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_WBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hzero' : ∀ j : Nat, j < k + 1 → u.getMem (ADDR_WBUF + BitVec.ofNat 64 (8 * j)) = 0#64 := fun j hj => by
      simp only [hu, SymState.toState_getMem, wlSymZero.res, memEval, Addr.eval, E.eval, h5, BitVec.add_zero]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : ADDR_WBUF + BitVec.ofNat 64 (8 * j) ≠ ADDR_WBUF + BitVec.ofNat 64 (8 * k) := by
          intro h; have := congrArg BitVec.toNat h; simp [ADDR_WBUF, BitVec.toNat_add] at this; omega
        rw [if_neg hne]; exact hzero j (by omega)
    have hlt_cmp : (ADDR_WBUF + BitVec.ofNat 64 (8 * (k + 1))).ult (ADDR_WBUF + 384#64) = decide (k + 1 < 48) := by
      rw [bv_ult_eq]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_WBUF]
      by_cases h : k + 1 < 48 <;> simp [h] <;> omega
    cases r with
    | zero =>
      have hupc : u.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 31) := by
        simp only [hu, SymState.toState_pc, wlSymZero.res, E.eval, BinOp.eval, CmpOp.eval, h5, h6, hadd, hlt_cmp,
          show decide (k + 1 < 48) = false by simp; omega, Bool.false_eq_true, ↓reduceIte]; decide
      exact ⟨u, Steps.of_eq hst rfl rfl, hupc, fun j => hzero' j.val (by omega), hreg, hmem⟩
    | succ r' =>
      have hupc : u.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 28) := by
        simp only [hu, SymState.toState_pc, wlSymZero.res, E.eval, BinOp.eval, CmpOp.eval, h5, h6, hadd, hlt_cmp,
          show decide (k + 1 < 48) = true by simp; omega, ↓reduceIte]; decide
      obtain ⟨t, hst2, htpc, htzero, htreg, htmem⟩ := ih (k + 1) (by omega) (by omega) u hupc hu5 ((hreg .x6 (by decide)).trans h6) hzero'
      exact ⟨t, Steps.of_eq (hst.trans hst2) (by simp [wlSymZero.res]; omega) (by simp [wlSymZero.res]; omega),
        htpc, htzero, hreg.trans htreg (fun _ h => h) (fun _ h => h), hmem.trans htmem⟩

/-! ### Section 5: WOTS Chain Loop (`[42..120]` -> `[121]`) -/

private def wlLoopClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x24, .x25, .x28, .x29, .x30, .x31]

private def wlLoopMemRanges (l : Fin 4) (tap : Bool) (c : Nat) : List (Nat × Nat) :=
  (if tap then [(ADDR_NARR.toNat + 32 * (htWotsBase l + c), ADDR_NARR.toNat + 32 * (htWotsBase l + htL l))] else []) ++
  [(0x1000, 0x1060), (0x1600, 0x1780)]

private theorem wl_wots_loop_spec (skSeed : Node) (l : Fin 4) (lf : Nat) (hlf : lf < 1024)
    (ta : Word) (tap : Bool) (dig : Fin (htL l) → Nat)
    (hdig_le : tap = true → ∀ c, dig c ≤ htW l - 1) :
    ∀ (rem c : Nat) (_hcr : c + rem = htL l) (_hpos : 0 < rem)
      (endsAcc midAcc : Fin (htL l) → NodeC)
      (_hz : ∀ j : Fin (htL l), c ≤ j.val → (endsAcc j).2.2.val = 0)
      (s : MachineState),
      s.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 42) →
      s.getReg .x8 = BitVec.ofNat 64 l.val →
      s.getReg .x9 = BitVec.ofNat 64 lf →
      s.getReg .x18 = ta →
      s.getReg .x19 = (if tap then 1#64 else 0#64) →
      s.getReg .x20 = BitVec.ofNat 64 (htL l) →
      s.getReg .x21 = BitVec.ofNat 64 (htW l - 1) →
      s.getReg .x22 = BitVec.ofNat 64 (htWotsBase l) →
      s.getReg .x23 = BitVec.ofNat 64 c →
      s.getReg .x24 = wotsOverflowMask endsAcc →
      SkSeedInMem s skSeed →
      WbufInvL s l lf ta c (by omega) endsAcc →
      (tap = true → ∀ ch : Fin (htL l),
        s.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * ch.val)) = BitVec.ofNat 64 (dig ch)) →
      (tap = true → ∀ j : Fin (htL l), j.val < c → NarrNodeC s (htWotsBase l + j.val) (midAcc j)) →
      SimRun signImage s
        (wotsLeafWotsLoopIdeal skSeed l lf ta tap dig rem c endsAcc midAcc)
        (rem * (120 + 27 * htW l))
        (fun t res cost =>
          t.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 121) ∧
          t.getReg .x24 = wotsOverflowMask res.1 ∧
          WbufInvL t l lf ta (htL l) le_rfl res.1 ∧
          (tap = true → ∀ j : Fin (htL l), NarrNodeC t (htWotsBase l + j.val) (res.2 j)) ∧
          RegsPreserved wlLoopClob s t ∧
          MemEqOutside (wlLoopMemRanges l tap c) s t ∧
          cost.steps ≤ rem * (120 + 27 * htW l) ∧
          cost.cycles ≤ rem * (140 + (36 + ORACLE_QUERY_RISCV_CYCLES) * htW l) ∧
          cost.blocks = rem * htW l ∧
          cost.calls = rem * htW l) := by
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ m ih =>
    intro c hcr _ endsAcc midAcc hz s hpc h8 h9 h18 h19 h20 h21 h22 h23 h24 hsk hwbuf hwdig hnarr
    have hc : c < htL l := by omega
    have hL23 : htL l ≤ 23 := htL_le_23 l
    have hw_pos : 1 ≤ htW l := htW_pos l
    have hw_le69 : htW l ≤ 69 := by fin_cases l <;> decide
    have hwb_lt : htWotsBase l + htL l ≤ 135 := by fin_cases l <;> decide
    -- 1. `[42..64]` PRF_WOTS hash + `[65]` JAL `hout_nodec` + `[66..72]` `s9 = w0WotsStep`, `beq s3, 0`
    have hstP1 := symRun_reloc wlSymPrf1 wlIndepPrf1 (wlSub 42 9 wlBlkPrf1 rfl (by decide)) s hpc
      (by simp [Result.obligs, wlSymPrf1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
    set s1a := wlSymPrf1.res.st.toState s (wlSymPrf1.res.pc.eval s + ((SG_WL_BASE + BitVec.ofNat 64 (4 * 42)) - 0x1000#64)) with hs1a
    have hs1a_pc : s1a.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 51) := by rw [hs1a, SymState.toState_pc]; simp only [wlSymPrf1.res, E.eval]; decide
    have hregP1 : RegsPreserved [.x5, .x6, .x7] s s1a := SymState.regsPreserved (by decide) s _
    have hmemP1 : MemEqOutside hashBufRange s s1a := by
      rw [hs1a]; apply SymState.memEqOutside s _
      intro kv hkv a ha; have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [wlSymPrf1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> (intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq; subst heq; simp at h0)
    have hs1a_5 : s1a.getReg .x5 = ADDR_HBUF := by rw [hs1a, SymState.toState_getReg]; simp [wlSymPrf1.res, RegFile.get, E.eval, ADDR_HBUF]
    have hstP2 := symRun_reloc wlSymPrf2 wlIndepPrf2 (wlSub 51 13 wlBlkPrf2 rfl (by decide)) s1a hs1a_pc
      (by simp [Result.obligs, wlSymPrf2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1a_5, ADDR_HBUF]; decide)
    set s1 := wlSymPrf2.res.st.toState s1a (wlSymPrf2.res.pc.eval s1a + ((SG_WL_BASE + BitVec.ofNat 64 (4 * 51)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 64) := by rw [hs1, SymState.toState_pc]; simp only [wlSymPrf2.res, E.eval]; decide
    have hregP2 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s1a s1 := SymState.regsPreserved (by decide) s1a _
    have hmemP2 : MemEqOutside hashBufRange s1a s1 := by
      rw [hs1]; apply SymState.memEqOutside s1a _
      intro kv hkv a ha; have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [wlSymPrf2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro heq; simp only [Addr.eval, E.eval, hs1a_5, ADDR_HBUF] at heq; subst heq; simp at h0)
    have hmem01 : MemEqOutside hashBufRange s s1 := hmemP1.trans hmemP2
    have hreg01 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s s1 := fun r hr => by
      rw [hregP2 r hr, hregP1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hf_ec : fetch signImage s1 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at codeAt_SG_wots_leaf_sign 64 0x00000073#32 rfl s1 hs1_pc, decode_ecall]
    have hs1_5 : s1.getReg .x5 = 0#64 := by rw [hs1, SymState.toState_getReg]; simp [wlSymPrf2.res, RegFile.get, E.eval]
    have hs1_10 : s1.getReg .x10 = ADDR_HBUF := by rw [hs1, SymState.toState_getReg]; simp [wlSymPrf2.res, RegFile.get, E.eval, ADDR_HBUF]
    have hs1_11 : s1.getReg .x11 = 64#64 := by rw [hs1, SymState.toState_getReg]; simp [wlSymPrf2.res, RegFile.get, E.eval]
    have hs1_12 : s1.getReg .x12 = ADDR_HOUT := by rw [hs1, SymState.toState_getReg]; simp [wlSymPrf2.res, RegFile.get, E.eval, ADDR_HOUT]
    have hv1 : hashArgumentsValid s1 = true :=
      hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 hs1_10 hs1_11 hs1_12 le_rfl (by decide) (by decide) (by decide) (by decide)
    have hsk1a : SkSeedInMem s1a skSeed := hsk.of_memEqOutside hmemP1 (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; decide)
    have hq1 : hashInput s1 = reqPrfWots l.val lf c ta skSeed := by
      unfold reqPrfWots
      apply hashInput_eq_qBlock1 s1 ADDR_HBUF hs1_10 hs1_11 (by decide) (by decide)
      · rw [hs1, SymState.toState_getMem]; simp only [wlSymPrf2.res, memEval, Addr.eval, E.eval, hs1a_5, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
        rw [hs1a, SymState.toState_getMem]; simp only [wlSymPrf1.res, memEval, Addr.eval, E.eval, BinOp.eval, h8, h9, h23,
          show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
          show (24#64 : Word).toNat % 64 = 24 from rfl, BitVec.add_zero]
        rw [if_neg (by decide)]; simp only [↓reduceIte]
        exact w0PrfWots_rv64 l.val lf c l.isLt hlf (by omega)
      · rw [hs1, SymState.toState_getMem]; simp only [wlSymPrf2.res, memEval, Addr.eval, E.eval, hs1a_5, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
        rw [hs1a, SymState.toState_getMem]; simp [wlSymPrf1.res, memEval, Addr.eval, E.eval, h18]
      · rw [hs1, SymState.toState_getMem]; simp [wlSymPrf2.res, memEval, Addr.eval, E.eval, hs1a_5, ADDR_HBUF, hsk1a.1]
      · rw [hs1, SymState.toState_getMem]; simp [wlSymPrf2.res, memEval, Addr.eval, E.eval, hs1a_5, ADDR_HBUF, hsk1a.2]
      · rw [hs1, SymState.toState_getMem]; simp [wlSymPrf2.res, memEval, Addr.eval, E.eval, hs1a_5, ADDR_HBUF]
      · rw [hs1, SymState.toState_getMem]; simp [wlSymPrf2.res, memEval, Addr.eval, E.eval, hs1a_5, ADDR_HBUF]
      · rw [hs1, SymState.toState_getMem]; simp [wlSymPrf2.res, memEval, Addr.eval, E.eval, hs1a_5, ADDR_HBUF]
      · rw [hs1, SymState.toState_getMem]; simp [wlSymPrf2.res, memEval, Addr.eval, E.eval, hs1a_5, ADDR_HBUF]
    have hprf : SimRun signImage s (qQuery (reqPrfWots l.val lf c ta skSeed)) 46
        (fun s3 prfAns c1 =>
          s3.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * (if tap then 73 else 101)) ∧
          s3.getReg .x10 = (loNodeC prfAns).1 ∧
          s3.getReg .x11 = (loNodeC prfAns).2.1.zeroExtend 64 ∧
          s3.getReg .x12 = quint64 (loNodeC prfAns).2.2 ∧
          s3.getReg .x25 = w0WotsStep l.val lf c 0 ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x25] s s3 ∧
          MemEqOutside hashBufRange s s3 ∧
          c1.steps ≤ 46 ∧ c1.cycles ≤ 55 + ORACLE_QUERY_RISCV_CYCLES ∧ c1.blocks = 1 ∧ c1.calls = 1) := by
      refine ((SimRun.steps_then (hstP1.trans hstP2) (SimRun.of_hash hf_ec hs1_5 hv1 hq1)).then_steps_var (M := 23) ?_).conseq
        (by simp [wlSymPrf1.res, wlSymPrf2.res]) (fun _ _ _ h _ => h)
      rintro s2 prfAns c0 ⟨c0', ⟨rfl, rfl⟩, _, hc0_eq⟩ _
      have hs2_pc : (writeHash s1 prfAns).pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 65) := by
        rw [writeHash_pc, hs1_pc]; decide
      have hw2 := writeHash_getMem_words s1 prfAns; rw [hs1_12] at hw2
      have hfjH : fetch signImage (writeHash s1 prfAns) = some (.base (.JAL .x1 (-4564#21))) := by
        rw [CodeAt.fetch_at codeAt_SG_wots_leaf_sign 65 0xe2dfe0ef#32 rfl _ hs2_pc]; rfl
      have hstJH := Steps.of_jal_ra hfjH
      set s2a := ((writeHash s1 prfAns).setReg .x1 ((writeHash s1 prfAns).pc + 4#64)).setPC
        ((writeHash s1 prfAns).pc + signExtend21 (-4564#21)) with hs2a
      obtain ⟨s2b, hstH, hs2b_pc, hs2b_10, hs2b_11, hs2b_12, hregH, hmemH⟩ :=
        houtNodeC_spec codeAt_SG_hout_nodec s2a (by change (writeHash s1 prfAns).pc + _ = _; rw [hs2_pc]; decide) prfAns
          (by rw [hs2a, jal_getMem]; exact hw2.1) (by rw [hs2a, jal_getMem]; exact hw2.2.1)
          (by rw [hs2a, jal_getMem]; exact hw2.2.2.1) (by rw [hs2a, jal_getMem]; exact hw2.2.2.2)
      have hs2b_pc' : s2b.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 66) := by
        rw [hs2b_pc, hs2a, jal_getReg_x1, hs2_pc]; decide
      have hstSH := symRun_reloc wlSymStepHdr wlIndepStepHdr (wlSub 66 7 wlBlkStepHdr rfl (by decide)) s2b hs2b_pc'
        (by simp [Result.obligs, wlSymStepHdr.res, Oblig.all])
      set s3 := wlSymStepHdr.res.st.toState s2b (wlSymStepHdr.res.pc.eval s2b + ((SG_WL_BASE + BitVec.ofNat 64 (4 * 66)) - 0x1000#64)) with hs3
      have hregSH : RegsPreserved [.x5, .x25] s2b s3 := SymState.regsPreserved (by decide) s2b _
      have hmemSH : ∀ a, s3.getMem a = s2b.getMem a := SymState.memEq_of_nil wlMemNilStepHdr s2b _
      have hreg02b : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12] s s2b := fun r hr => by
        rw [hregH r (fun hm => hr (reg_mem_of_subset rfl hm)), hs2a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
          writeHash_getReg, hreg01 r (fun hm => hr (reg_mem_of_subset rfl hm))]
      have hmem03 : MemEqOutside hashBufRange s s3 := fun a ha => by
        have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
        rw [hmemSH a, hmemH a, hs2a, jal_getMem, writeHash_getMem_ne s1 prfAns a, hmem01 a ha]
        all_goals (rw [hs1_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
      refine ⟨23, 32, s3, le_rfl, Steps.of_eq ((hstJH.trans hstH).trans hstSH) (by simp [wlSymStepHdr.res]) (by simp [wlSymStepHdr.res]),
        ?_, (hregSH .x10 (by decide)).trans hs2b_10, (hregSH .x11 (by decide)).trans hs2b_11, (hregSH .x12 (by decide)).trans hs2b_12,
        ?_,
        fun r hr => by rw [hregSH r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg02b r (fun hm => hr (reg_mem_of_subset rfl hm))],
        hmem03,
        by rw [hc0_eq]; simp [ExecCost.add, wlSymPrf1.res, wlSymPrf2.res],
        by rw [hc0_eq]; simp [ExecCost.add, wlSymPrf1.res, wlSymPrf2.res, reqPrfWots, qBlock1, Query.blocks]; omega,
        by rw [hc0_eq]; simp [ExecCost.add, reqPrfWots, qBlock1, Query.blocks],
        by rw [hc0_eq]; simp [ExecCost.add]⟩
      · rw [hs3, SymState.toState_pc]
        simp only [wlSymStepHdr.res, E.eval, CmpOp.eval, (hreg02b .x19 (by decide)).trans h19]
        cases tap <;> decide
      · rw [hs3, SymState.toState_getReg]
        simp only [wlSymStepHdr.res, RegFile.get, E.eval, BinOp.eval,
          (hreg02b .x8 (by decide)).trans h8, (hreg02b .x9 (by decide)).trans h9, (hreg02b .x23 (by decide)).trans h23,
          show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
          show (24#64 : Word).toNat % 64 = 24 from rfl]
        exact w0WotsStep_rv64 l.val lf c l.isLt hlf (by omega)
    -- 2. Bind PRF -> chain (tapped or untapped) -> pack into `ADDR_WBUF` -> loop tail
    have hiter :
        SimRun signImage s (wotsChainStepIdeal skSeed l lf c ta tap (dig ⟨c, hc⟩))
          (120 + 27 * htW l)
          (fun s5 pair cIter =>
            s5.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * (if c + 1 < htL l then 42 else 121)) ∧
            s5.getReg .x23 = BitVec.ofNat 64 (c + 1) ∧
            s5.getReg .x24 = wotsOverflowMask (fun j : Fin (htL l) => if j.val = c then pair.1 else endsAcc j) ∧
            WbufInvL s5 l lf ta (c + 1) (by omega) (fun j : Fin (htL l) => if j.val = c then pair.1 else endsAcc j) ∧
            (tap = true → NarrNodeC s5 (htWotsBase l + c) pair.2) ∧
            RegsPreserved wlLoopClob s s5 ∧
            MemEqOutside ((if tap then [(ADDR_NARR.toNat + 32 * (htWotsBase l + c), ADDR_NARR.toNat + 32 * (htWotsBase l + c + 1))] else []) ++
              [(0x1000, 0x1060), (0x1600, 0x1780)]) s s5 ∧
            cIter.steps ≤ 120 + 27 * htW l ∧
            cIter.cycles ≤ 140 + (36 + ORACLE_QUERY_RISCV_CYCLES) * htW l ∧
            cIter.blocks = htW l ∧
            cIter.calls = htW l) := by
      unfold wotsChainStepIdeal
      refine (SimRun.bind_flat hprf (m₂ := 74 + 27 * htW l) (fun s3 prfAns c1 hP1 _ => by
        obtain ⟨hs3_pc, hs3_10, hs3_11, hs3_12, hs3_25, hreg03, hmem03, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩ := hP1
        -- Helper: after chain lands at `[107]` with `(a0, a1, a2) = endC`, run `wlBlkPack` (`[107..120]`).
        have hpack : ∀ (s4 : MachineState) (endC midC : NodeC),
            s4.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 107) →
            s4.getReg .x10 = endC.1 → s4.getReg .x11 = endC.2.1.zeroExtend 64 → s4.getReg .x12 = quint64 endC.2.2 →
            s4.getReg .x20 = BitVec.ofNat 64 (htL l) →
            s4.getReg .x23 = BitVec.ofNat 64 c →
            s4.getReg .x24 = wotsOverflowMask endsAcc →
            WbufInvL s4 l lf ta c (by omega) endsAcc →
            ∃ s5,
              Steps signImage s4 14 14 s5 ∧
              s5.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * (if c + 1 < htL l then 42 else 121)) ∧
              s5.getReg .x23 = BitVec.ofNat 64 (c + 1) ∧
              s5.getReg .x24 = wotsOverflowMask (fun j : Fin (htL l) => if j.val = c then endC else endsAcc j) ∧
              WbufInvL s5 l lf ta (c + 1) (by omega) (fun j : Fin (htL l) => if j.val = c then endC else endsAcc j) ∧
              RegsPreserved [.x5, .x6, .x7, .x23, .x24] s4 s5 ∧
              MemEqOutside [(0x1608, 0x1780)] s4 s5 := fun s4 endC _ hs4_pc hs4_10 hs4_11 hs4_12 hs4_20 hs4_23 hs4_24 hwbuf4 => by
          have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
          obtain ⟨hslot0, hslot1⟩ := wbuf_slot_addr c (by omega)
          have hstPk := symRun_reloc wlSymPack wlIndepPack (wlSub 107 14 wlBlkPack rfl (by decide)) s4 hs4_pc
            (by simp only [Result.obligs, wlSymPack.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  hs4_23, hsh4, hslot0, hslot1, BitVec.add_zero, and_true, true_and]
                constructor <;> (apply accessValid_of_nat <;> (simp only [ADDR_WBUF, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
          set s5 := wlSymPack.res.st.toState s4 (wlSymPack.res.pc.eval s4 + ((SG_WL_BASE + BitVec.ofNat 64 (4 * 107)) - 0x1000#64)) with hs5
          have hregPk : RegsPreserved [.x5, .x6, .x7, .x23, .x24] s4 s5 := SymState.regsPreserved (by decide) s4 _
          have hmemPk : MemEqOutside [(0x1608, 0x1780)] s4 s5 := by
            rw [hs5]; apply SymState.memEqOutside s4 _
            intro kv hkv a ha; have h0 := ha (0x1608, 0x1780) (by simp)
            simp only [wlSymPack.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl <;>
              (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs4_23, hsh4, hslot0, hslot1, BitVec.add_zero] at heq
               have := congrArg BitVec.toNat heq; simp only [ADDR_WBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
          have hadd1 : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := bv_ofNat_add c 1
          have hult : (BitVec.ofNat 64 (c + 1)).ult (BitVec.ofNat 64 (htL l)) = decide (c + 1 < htL l) := by
            rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
          have hs5_pc : s5.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * (if c + 1 < htL l then 42 else 121)) := by
            rw [hs5, SymState.toState_pc]
            simp only [wlSymPack.res, E.eval, BinOp.eval, CmpOp.eval, hs4_23, hs4_20, hadd1, hult]
            by_cases hlt : c + 1 < htL l <;> simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> decide
          have hs5_23 : s5.getReg .x23 = BitVec.ofNat 64 (c + 1) := by
            rw [hs5, SymState.toState_getReg]; simp only [wlSymPack.res, RegFile.get, E.eval, BinOp.eval, hs4_23, hadd1]
          have hs5_24 : s5.getReg .x24 = wotsOverflowMask (fun j : Fin (htL l) => if j.val = c then endC else endsAcc j) := by
            rw [hs5, SymState.toState_getReg]
            simp only [wlSymPack.res, RegFile.get, E.eval, BinOp.eval, hs4_24, hs4_12, hs4_23,
              show (5#64 : Word).toNat % 64 = 5 from rfl,
              show (BitVec.ofNat 64 c).toNat % 64 = c by rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)],
              quint_shr5]
            exact ovf_update l c hc endsAcc hz endC
          have hwbuf5 : WbufInvL s5 l lf ta (c + 1) (by omega) (fun j : Fin (htL l) => if j.val = c then endC else endsAcc j) := by
            refine ⟨by rw [hmemPk ADDR_WBUF (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide)]; exact hwbuf4.1,
              fun j hj => ?_⟩
            have hjlt := j.isLt
            rw [hs5, SymState.toState_getMem]
            simp only [wlSymPack.res, memEval, Addr.eval, E.eval, BinOp.eval, hs4_23, hs4_10, hs4_11, hs4_12,
              hsh4, hslot0, hslot1, BitVec.add_zero, show (59#64 : Word).toNat % 64 = 59 from rfl]
            by_cases hj1 : j.val = 1 + 2 * c + 1
            · have heq1 : ADDR_WBUF + BitVec.ofNat 64 (8 * j.val) = ADDR_WBUF + BitVec.ofNat 64 (8 * (1 + 2 * c + 1)) := by rw [hj1]
              rw [if_pos heq1, quint_and31, dif_pos (by omega : j.val < 1 + 2 * (c + 1)),
                if_neg (by omega : ¬ (j.val - 1) % 2 = 0)]
              have hidx : (⟨(j.val - 1) / 2, by omega⟩ : Fin (htL l)).val = c := by dsimp; omega
              rw [if_pos hidx]; rfl
            · have hne1 : ADDR_WBUF + BitVec.ofNat 64 (8 * j.val) ≠ ADDR_WBUF + BitVec.ofNat 64 (8 * (1 + 2 * c + 1)) := by
                intro h; have := congrArg BitVec.toNat h; simp [ADDR_WBUF, BitVec.toNat_add] at this; omega
              rw [if_neg hne1]
              by_cases hj0 : j.val = 1 + 2 * c
              · have heq0 : ADDR_WBUF + BitVec.ofNat 64 (8 * j.val) = ADDR_WBUF + BitVec.ofNat 64 (8 * (1 + 2 * c)) := by rw [hj0]
                rw [if_pos heq0, dif_pos (by omega : j.val < 1 + 2 * (c + 1)),
                  if_pos (by omega : (j.val - 1) % 2 = 0)]
                have hidx : (⟨(j.val - 1) / 2, by omega⟩ : Fin (htL l)).val = c := by dsimp; omega
                rw [if_pos hidx]; rfl
              · have hne0 : ADDR_WBUF + BitVec.ofNat 64 (8 * j.val) ≠ ADDR_WBUF + BitVec.ofNat 64 (8 * (1 + 2 * c)) := by
                  intro h; have := congrArg BitVec.toNat h; simp [ADDR_WBUF, BitVec.toNat_add] at this; omega
                rw [if_neg hne0, hwbuf4.2 j hj]
                by_cases hlt : j.val < 1 + 2 * c
                · rw [dif_pos hlt, dif_pos (by omega : j.val < 1 + 2 * (c + 1))]
                  have hne_idx : (⟨(j.val - 1) / 2, by omega⟩ : Fin (htL l)).val ≠ c := by dsimp; omega
                  rw [if_neg hne_idx]
                · rw [dif_neg hlt, dif_neg (by omega : ¬ j.val < 1 + 2 * (c + 1))]
          exact ⟨s5, Steps.of_eq hstPk rfl rfl, hs5_pc, hs5_23, hs5_24, hwbuf5, hregPk, hmemPk⟩
        -- Split on `tap : Bool`
        cases htp : tap with
        | false =>
          simp only [htp, Bool.false_eq_true, ↓reduceIte] at hs3_pc ⊢
          have hstF := symRun_reloc wlSymFull wlIndepFull (wlSub 101 5 wlBlkFull rfl (by decide)) s3 hs3_pc
            (by simp [Result.obligs, wlSymFull.res, Oblig.all])
          set s3a := wlSymFull.res.st.toState s3 (wlSymFull.res.pc.eval s3 + ((SG_WL_BASE + BitVec.ofNat 64 (4 * 101)) - 0x1000#64)) with hs3a
          have hs3a_pc : s3a.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 106) := by rw [hs3a, SymState.toState_pc]; simp only [wlSymFull.res, E.eval]; decide
          have hregF : RegsPreserved [.x13, .x14, .x15, .x16, .x17] s3 s3a := SymState.regsPreserved (by decide) s3 _
          have hmemF : ∀ a, s3a.getMem a = s3.getMem a := SymState.memEq_of_nil wlMemNilFull s3 _
          have hfjRC : fetch signImage s3a = some (.base (.JAL .x1 (-4464#21))) := by
            rw [CodeAt.fetch_at codeAt_SG_wots_leaf_sign 106 0xe91fe0ef#32 rfl s3a hs3a_pc]; rfl
          have hstJRC := Steps.of_jal_ra hfjRC
          set s3b := (s3a.setReg .x1 (s3a.pc + 4#64)).setPC (s3a.pc + signExtend21 (-4464#21)) with hs3b
          have hrc := runChainC_spec codeAt_SG_run_chain_c s3b (by change s3a.pc + _ = _; rw [hs3a_pc]; decide)
            (w0WotsStep l.val lf c 0) ta 32 0 (htW l - 1) (by decide) (by omega) (loNodeC prfAns)
            (by rw [hs3b, jal_getReg_ne _ _ _ (by decide), hregF .x10 (by decide), hs3_10])
            (by rw [hs3b, jal_getReg_ne _ _ _ (by decide), hregF .x11 (by decide), hs3_11])
            (by rw [hs3b, jal_getReg_ne _ _ _ (by decide), hregF .x12 (by decide), hs3_12])
            (by rw [hs3b, jal_getReg_ne _ _ _ (by decide), hs3a, SymState.toState_getReg]; simp [wlSymFull.res, RegFile.get, E.eval, hs3_25])
            (by rw [hs3b, jal_getReg_ne _ _ _ (by decide), hs3a, SymState.toState_getReg]; simp [wlSymFull.res, RegFile.get, E.eval, (hreg03 .x18 (by decide)).trans h18])
            (by rw [hs3b, jal_getReg_ne _ _ _ (by decide), hs3a, SymState.toState_getReg]; simp [wlSymFull.res, RegFile.get, E.eval])
            (by rw [hs3b, jal_getReg_ne _ _ _ (by decide), hs3a, SymState.toState_getReg]; simp [wlSymFull.res, RegFile.get, E.eval])
            (by rw [hs3b, jal_getReg_ne _ _ _ (by decide), hs3a, SymState.toState_getReg]; simp [wlSymFull.res, RegFile.get, E.eval, (hreg03 .x21 (by decide)).trans h21])
          refine ((SimRun.bind_pure (fun fin => (fin, zeroNodeC)) (SimRun.steps_then (hstF.trans hstJRC) hrc)).then_steps_var (M := 14) ?_).conseq
            (by simp only [wlSymFull.res]; omega) (fun _ _ _ h _ => h)
          rintro s4 pair c2 ⟨fin, ⟨c2', ⟨hs4_pc, hs4_10, hs4_11, hs4_12, hregRC, hmemRC, hc2_st, hc2_cyc, hc2_blk, hc2_cal⟩, _, hc2_eq⟩, rfl⟩ _
          have hs4_pc' : s4.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 107) := by rw [hs4_pc, hs3b, jal_getReg_x1, hs3a_pc]; decide
          have hreg04 : RegsPreserved wlLoopClob s s4 := fun r hr => by
            rw [hregRC r (fun hm => hr (reg_mem_of_subset rfl hm)), hs3b, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
              hregF r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg03 r (fun hm => hr (reg_mem_of_subset rfl hm))]
          have hmem04 : MemEqOutside hashBufRange s s4 := fun a ha => by
            rw [hmemRC a ha, hs3b, jal_getMem, hmemF a, hmem03 a ha]
          have hwbuf4 : WbufInvL s4 l lf ta c (by omega) endsAcc :=
            ⟨by rw [hmem04 ADDR_WBUF (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; right; decide)]; exact hwbuf.1,
             fun j hj => by
               rw [hmem04 _ (fun rng hrng => by
                 simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; right
                 have := j.isLt; simp only [ADDR_WBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
               exact hwbuf.2 j hj⟩
          obtain ⟨s5, hstPk, hs5_pc, hs5_23, hs5_24, hwbuf5, hregPk, hmemPk⟩ :=
            hpack s4 fin zeroNodeC hs4_pc' hs4_10 hs4_11 hs4_12
              ((hreg04 .x20 (by decide)).trans h20)
              (by rw [hregRC .x23 (by decide), hs3b, jal_getReg_ne _ _ _ (by decide), hregF .x23 (by decide), hreg03 .x23 (by decide), h23])
              (by rw [hregRC .x24 (by decide), hs3b, jal_getReg_ne _ _ _ (by decide), hregF .x24 (by decide), hreg03 .x24 (by decide), h24])
              hwbuf4
          refine ⟨14, 14, s5, le_rfl, hstPk, hs5_pc, hs5_23, hs5_24, hwbuf5,
            fun h => False.elim h,
            fun r hr => (hregPk r (fun hm => hr (reg_mem_of_subset rfl hm))).trans (hreg04 r hr),
            fun a ha => by
              have hH := ha (0x1000, 0x1060) (by simp)
              have hW := ha (0x1600, 0x1780) (by simp)
              rw [hmemPk a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
                hmem04 a (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; exact hH)],
            by rw [hc2_eq]; simp only [ExecCost.add, wlSymFull.res] at hc2_st ⊢; omega,
            by rw [hc2_eq]; simp only [ExecCost.add, wlSymFull.res] at hc2_cyc ⊢
               have hmul_le : (35 + ORACLE_QUERY_RISCV_CYCLES) * (htW l - 1) + ORACLE_QUERY_RISCV_CYCLES ≤
                   (36 + ORACLE_QUERY_RISCV_CYCLES) * htW l := by
                 have : htW l = (htW l - 1) + 1 := by omega
                 conv_rhs => rw [this]; rw [Nat.mul_add, Nat.mul_one]
                 have := Nat.mul_le_mul_right (htW l - 1) (show 35 + ORACLE_QUERY_RISCV_CYCLES ≤ 36 + ORACLE_QUERY_RISCV_CYCLES by omega)
                 omega
               omega,
            by rw [hc2_eq]; simp only [ExecCost.add, hc1_blk, hc2_blk]; omega,
            by rw [hc2_eq]; simp only [ExecCost.add, hc1_cal, hc2_cal]; omega⟩
        | true =>
          simp only [htp, ↓reduceIte] at hs3_pc ⊢
          set d := dig ⟨c, hc⟩
          have hd_le : d ≤ htW l - 1 := hdig_le htp ⟨c, hc⟩
          have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
          have hwa := wl_wdig_addr c (by omega)
          have hwd3 : s3.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * c)) = BitVec.ofNat 64 d := by
            rw [hmem03 _ (fun rng hrng => by
              simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; right
              simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
            exact hwdig htp ⟨c, hc⟩
          have hs3_23 : s3.getReg .x23 = BitVec.ofNat 64 c := (hreg03 .x23 (by decide)).trans h23
          -- `[73..81]` load `d` + `[82]` JAL `run_chain_c(0, d)`
          have hstT1 := symRun_reloc wlSymTap1 wlIndepTap1 (wlSub 73 9 wlBlkTap1 rfl (by decide)) s3 hs3_pc
            (by simp only [Result.obligs, wlSymTap1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  hs3_23, hsh3, hwa, BitVec.add_zero]
                apply accessValid_of_nat <;> (simp only [ADDR_WOTS_DIG, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
          set s3a := wlSymTap1.res.st.toState s3 (wlSymTap1.res.pc.eval s3 + ((SG_WL_BASE + BitVec.ofNat 64 (4 * 73)) - 0x1000#64)) with hs3a
          have hs3a_pc : s3a.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 82) := by rw [hs3a, SymState.toState_pc]; simp only [wlSymTap1.res, E.eval]; decide
          have hregT1 : RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17] s3 s3a := SymState.regsPreserved (by decide) s3 _
          have hmemT1 : ∀ a, s3a.getMem a = s3.getMem a := SymState.memEq_of_nil wlMemNilTap1 s3 _
          have hfj1 : fetch signImage s3a = some (.base (.JAL .x1 (-4368#21))) := by
            rw [CodeAt.fetch_at codeAt_SG_wots_leaf_sign 82 0xef1fe0ef#32 rfl s3a hs3a_pc]; rfl
          have hstJ1 := Steps.of_jal_ra hfj1
          set s3b := (s3a.setReg .x1 (s3a.pc + 4#64)).setPC (s3a.pc + signExtend21 (-4368#21)) with hs3b
          have hrc1 := runChainC_spec codeAt_SG_run_chain_c s3b (by change s3a.pc + _ = _; rw [hs3a_pc]; decide)
            (w0WotsStep l.val lf c 0) ta 32 0 d (by decide) (by omega) (loNodeC prfAns)
            (by rw [hs3b, jal_getReg_ne _ _ _ (by decide), hregT1 .x10 (by decide), hs3_10])
            (by rw [hs3b, jal_getReg_ne _ _ _ (by decide), hregT1 .x11 (by decide), hs3_11])
            (by rw [hs3b, jal_getReg_ne _ _ _ (by decide), hregT1 .x12 (by decide), hs3_12])
            (by rw [hs3b, jal_getReg_ne _ _ _ (by decide), hs3a, SymState.toState_getReg]; simp [wlSymTap1.res, RegFile.get, E.eval, hs3_25])
            (by rw [hs3b, jal_getReg_ne _ _ _ (by decide), hs3a, SymState.toState_getReg]; simp [wlSymTap1.res, RegFile.get, E.eval, (hreg03 .x18 (by decide)).trans h18])
            (by rw [hs3b, jal_getReg_ne _ _ _ (by decide), hs3a, SymState.toState_getReg]; simp [wlSymTap1.res, RegFile.get, E.eval])
            (by rw [hs3b, jal_getReg_ne _ _ _ (by decide), hs3a, SymState.toState_getReg]; simp [wlSymTap1.res, RegFile.get, E.eval])
            (by rw [hs3b, jal_getReg_ne _ _ _ (by decide), hs3a, SymState.toState_getReg]
                simp only [wlSymTap1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3_23, hsh3, hwa, BitVec.add_zero, hwd3])
          refine (SimRun.bind_flat (SimRun.steps_then (hstT1.trans hstJ1) hrc1) (m₂ := 50 + 27 * (htW l - 1 - d))
            (fun s4a mid c2 hP2 _ => by
              obtain ⟨c2', ⟨hs4a_pc, hs4a_10, hs4a_11, hs4a_12, hregRC1, hmemRC1, hc2_st, hc2_cyc, hc2_blk, hc2_cal⟩, _, hc2_eq⟩ := hP2
              have hs4a_pc' : s4a.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 83) := by rw [hs4a_pc, hs3b, jal_getReg_x1, hs3a_pc]; decide
              have hreg04a : RegsPreserved wlLoopClob s s4a := fun r hr => by
                rw [hregRC1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs3b, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
                  hregT1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg03 r (fun hm => hr (reg_mem_of_subset rfl hm))]
              have hmem04a : MemEqOutside hashBufRange s s4a := fun a ha => by
                rw [hmemRC1 a ha, hs3b, jal_getMem, hmemT1 a, hmem03 a ha]
              have hs4a_22 : s4a.getReg .x22 = BitVec.ofNat 64 (htWotsBase l) := (hreg04a .x22 (by decide)).trans h22
              have hs4a_23 : s4a.getReg .x23 = BitVec.ofNat 64 c := by
                rw [hregRC1 .x23 (by decide), hs3b, jal_getReg_ne _ _ _ (by decide), hregT1 .x23 (by decide), hs3_23]
              have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
              have hna0 := wl_narr_addr_fold l c hc 0 (by decide); simp only [Nat.add_zero] at hna0
              have hna8 := wl_narr_addr_fold l c hc 8 (by decide)
              have hna16 := wl_narr_addr_fold l c hc 16 (by decide)
              -- `[83..89]` store tapped mid node into `NARR[htWotsBase l + c]`
              have hstTS := symRun_reloc wlSymTapSt wlIndepTapSt (wlSub 83 7 wlBlkTapSt rfl (by decide)) s4a hs4a_pc'
                (by simp only [Result.obligs, wlSymTapSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                      hs4a_22, hs4a_23, hsh5, hna0, hna8, hna16, BitVec.add_zero, and_true, true_and]
                    refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
              set s4b := wlSymTapSt.res.st.toState s4a (wlSymTapSt.res.pc.eval s4a + ((SG_WL_BASE + BitVec.ofNat 64 (4 * 83)) - 0x1000#64)) with hs4b
              have hs4b_pc : s4b.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 90) := by rw [hs4b, SymState.toState_pc]; simp only [wlSymTapSt.res, E.eval]; decide
              have hregTS : RegsPreserved [.x5, .x6] s4a s4b := SymState.regsPreserved (by decide) s4a _
              have hmemTS : MemEqOutside [(ADDR_NARR.toNat + 32 * (htWotsBase l + c), ADDR_NARR.toNat + 32 * (htWotsBase l + c + 1))] s4a s4b := by
                rw [hs4b]; apply SymState.memEqOutside s4a _
                intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * (htWotsBase l + c), ADDR_NARR.toNat + 32 * (htWotsBase l + c + 1)) (by simp)
                simp only [wlSymTapSt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
                rcases hkv with rfl | rfl | rfl <;>
                  (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs4a_22, hs4a_23, hsh5, hna0, hna8, hna16, BitVec.add_zero] at heq
                   have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
              have hnarrMid : NarrNodeC s4b (htWotsBase l + c) mid := by
                have hne08 : ADDR_NARR + BitVec.ofNat 64 (32 * (htWotsBase l + c)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (htWotsBase l + c) + 8) := by
                  intro h; have := congrArg BitVec.toNat h; simp [ADDR_NARR, BitVec.toNat_add] at this; omega
                have hne016 : ADDR_NARR + BitVec.ofNat 64 (32 * (htWotsBase l + c)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (htWotsBase l + c) + 16) := by
                  intro h; have := congrArg BitVec.toNat h; simp [ADDR_NARR, BitVec.toNat_add] at this; omega
                have hne816 : ADDR_NARR + BitVec.ofNat 64 (32 * (htWotsBase l + c) + 8) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (htWotsBase l + c) + 16) := by
                  intro h; have := congrArg BitVec.toNat h; simp [ADDR_NARR, BitVec.toNat_add] at this; omega
                refine ⟨?_, ?_, ?_⟩
                · rw [hs4b, SymState.toState_getMem]; simp only [wlSymTapSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
                    hs4a_22, hs4a_23, hsh5, hna0, hna8, hna16, BitVec.add_zero, if_neg hne016, if_neg hne08, ↓reduceIte, hs4a_10]
                · rw [hs4b, SymState.toState_getMem]; simp only [wlSymTapSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
                    hs4a_22, hs4a_23, hsh5, hna0, hna8, hna16, BitVec.add_zero, if_neg hne816, ↓reduceIte, hs4a_11]
                · rw [hs4b, SymState.toState_getMem]; simp only [wlSymTapSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
                    hs4a_22, hs4a_23, hsh5, hna0, hna8, hna16, BitVec.add_zero, ↓reduceIte, hs4a_12]
              -- `[90..98]` load `d`, compute `htW l - 1 - d` + `[99]` JAL `run_chain_c(d, htW l - 1 - d)`
              have hs4b_23 : s4b.getReg .x23 = BitVec.ofNat 64 c := (hregTS .x23 (by decide)).trans hs4a_23
              have hwd4b : s4b.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * c)) = BitVec.ofNat 64 d := by
                rw [hmemTS _ (fun rng hrng => by
                  simp only [List.mem_singleton] at hrng; subst hrng; left
                  simp only [ADDR_WOTS_DIG, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
                  hmem04a _ (fun rng hrng => by
                    simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; right
                    simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
                exact hwdig htp ⟨c, hc⟩
              have hstT2 := symRun_reloc wlSymTap2 wlIndepTap2 (wlSub 90 9 wlBlkTap2 rfl (by decide)) s4b hs4b_pc
                (by simp only [Result.obligs, wlSymTap2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                      hs4b_23, hsh3, hwa, BitVec.add_zero]
                    apply accessValid_of_nat <;> (simp only [ADDR_WOTS_DIG, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
              set s4c := wlSymTap2.res.st.toState s4b (wlSymTap2.res.pc.eval s4b + ((SG_WL_BASE + BitVec.ofNat 64 (4 * 90)) - 0x1000#64)) with hs4c
              have hs4c_pc : s4c.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 99) := by rw [hs4c, SymState.toState_pc]; simp only [wlSymTap2.res, E.eval]; decide
              have hregT2 : RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17] s4b s4c := SymState.regsPreserved (by decide) s4b _
              have hmemT2 : ∀ a, s4c.getMem a = s4b.getMem a := SymState.memEq_of_nil wlMemNilTap2 s4b _
              have hfj2 : fetch signImage s4c = some (.base (.JAL .x1 (-4436#21))) := by
                rw [CodeAt.fetch_at codeAt_SG_wots_leaf_sign 99 0xeadfe0ef#32 rfl s4c hs4c_pc]; rfl
              have hstJ2 := Steps.of_jal_ra hfj2
              set s4d := (s4c.setReg .x1 (s4c.pc + 4#64)).setPC (s4c.pc + signExtend21 (-4436#21)) with hs4d
              have hs4b_25 : s4b.getReg .x25 = w0WotsStep l.val lf c 0 := by
                rw [hregTS .x25 (by decide), hregRC1 .x25 (by decide), hs3b, jal_getReg_ne _ _ _ (by decide), hregT1 .x25 (by decide), hs3_25]
              have hrc2 := runChainC_spec codeAt_SG_run_chain_c s4d (by change s4c.pc + _ = _; rw [hs4c_pc]; decide)
                (w0WotsStep l.val lf c 0) ta 32 d (htW l - 1 - d) (by decide) (by omega) mid
                (by rw [hs4d, jal_getReg_ne _ _ _ (by decide), hregT2 .x10 (by decide), hregTS .x10 (by decide), hs4a_10])
                (by rw [hs4d, jal_getReg_ne _ _ _ (by decide), hregT2 .x11 (by decide), hregTS .x11 (by decide), hs4a_11])
                (by rw [hs4d, jal_getReg_ne _ _ _ (by decide), hregT2 .x12 (by decide), hregTS .x12 (by decide), hs4a_12])
                (by rw [hs4d, jal_getReg_ne _ _ _ (by decide), hs4c, SymState.toState_getReg]; simp [wlSymTap2.res, RegFile.get, E.eval, hs4b_25])
                (by rw [hs4d, jal_getReg_ne _ _ _ (by decide), hs4c, SymState.toState_getReg]; simp [wlSymTap2.res, RegFile.get, E.eval, (hregTS .x18 (by decide)).trans ((hreg04a .x18 (by decide)).trans h18)])
                (by rw [hs4d, jal_getReg_ne _ _ _ (by decide), hs4c, SymState.toState_getReg]; simp [wlSymTap2.res, RegFile.get, E.eval])
                (by rw [hs4d, jal_getReg_ne _ _ _ (by decide), hs4c, SymState.toState_getReg]
                    simp only [wlSymTap2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs4b_23, hsh3, hwa, BitVec.add_zero, hwd4b])
                (by rw [hs4d, jal_getReg_ne _ _ _ (by decide), hs4c, SymState.toState_getReg]
                    simp only [wlSymTap2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
                      (hregTS .x21 (by decide)).trans ((hreg04a .x21 (by decide)).trans h21), hs4b_23, hsh3, hwa, BitVec.add_zero, hwd4b]
                    exact bv_ofNat_sub hd_le (by omega))
              refine ((SimRun.bind_pure (fun fin => (fin, mid)) (SimRun.steps_then ((hstTS.trans hstT2).trans hstJ2) hrc2)).then_steps_var (M := 15) ?_).conseq
                (by simp only [wlSymTapSt.res, wlSymTap2.res]; omega) (fun _ _ _ h _ => h)
              rintro s4e pair c3 ⟨fin, ⟨c3', ⟨hs4e_pc, hs4e_10, hs4e_11, hs4e_12, hregRC2, hmemRC2, hc3_st, hc3_cyc, hc3_blk, hc3_cal⟩, _, hc3_eq⟩, rfl⟩ _
              have hs4e_pc' : s4e.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 100) := by rw [hs4e_pc, hs4d, jal_getReg_x1, hs4c_pc]; decide
              have hstJmp := symRun_reloc wlSymTapJmp wlIndepTapJmp (wlSub 100 1 wlBlkTapJmp rfl (by decide)) s4e hs4e_pc'
                (by simp [Result.obligs, wlSymTapJmp.res, Oblig.all])
              set s4 := wlSymTapJmp.res.st.toState s4e (wlSymTapJmp.res.pc.eval s4e + ((SG_WL_BASE + BitVec.ofNat 64 (4 * 100)) - 0x1000#64)) with hs4
              have hs4_pc : s4.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 107) := by rw [hs4, SymState.toState_pc]; simp only [wlSymTapJmp.res, E.eval]; decide
              have hregJmp : ∀ r, s4.getReg r = s4e.getReg r := fun r => by rw [hs4, SymState.toState_getReg]; cases r <;> rfl
              have hmemJmp : ∀ a, s4.getMem a = s4e.getMem a := SymState.memEq_of_nil wlMemNilTapJmp s4e _
              have hreg04 : RegsPreserved wlLoopClob s s4 := fun r hr => by
                rw [hregJmp, hregRC2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs4d, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
                  hregT2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregTS r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg04a r hr]
              have hmem04 : MemEqOutside [(ADDR_NARR.toNat + 32 * (htWotsBase l + c), ADDR_NARR.toNat + 32 * (htWotsBase l + c + 1)), (0x1000, 0x1060)] s s4 := fun a ha => by
                have hN := ha (ADDR_NARR.toNat + 32 * (htWotsBase l + c), ADDR_NARR.toNat + 32 * (htWotsBase l + c + 1)) (by simp)
                have hH := ha (0x1000, 0x1060) (by simp)
                rw [hmemJmp a, hmemRC2 a (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; exact hH),
                  hs4d, jal_getMem, hmemT2 a,
                  hmemTS a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hN),
                  hmem04a a (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; exact hH)]
              have hwbuf4 : WbufInvL s4 l lf ta c (by omega) endsAcc :=
                ⟨by rw [hmem04 ADDR_WBUF (fun rng hrng => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl <;> (simp only [ADDR_NARR, ADDR_WBUF, BitVec.toNat_ofNat]; omega))]; exact hwbuf.1,
                 fun j hj => by
                   rw [hmem04 _ (fun rng hrng => by
                     have := j.isLt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                     rcases hrng with rfl | rfl <;> (simp only [ADDR_NARR, ADDR_WBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
                   exact hwbuf.2 j hj⟩
              obtain ⟨s5, hstPk, hs5_pc, hs5_23, hs5_24, hwbuf5, hregPk, hmemPk⟩ :=
                hpack s4 fin mid hs4_pc ((hregJmp .x10).trans hs4e_10) ((hregJmp .x11).trans hs4e_11) ((hregJmp .x12).trans hs4e_12)
                  ((hreg04 .x20 (by decide)).trans h20)
                  (by rw [hregJmp, hregRC2 .x23 (by decide), hs4d, jal_getReg_ne _ _ _ (by decide), hregT2 .x23 (by decide), hs4b_23])
                  (by rw [hregJmp, hregRC2 .x24 (by decide), hs4d, jal_getReg_ne _ _ _ (by decide), hregT2 .x24 (by decide),
                        hregTS .x24 (by decide), hregRC1 .x24 (by decide), hs3b, jal_getReg_ne _ _ _ (by decide), hregT1 .x24 (by decide), hreg03 .x24 (by decide), h24])
                  hwbuf4
              have hnarr5 : NarrNodeC s5 (htWotsBase l + c) mid :=
                narrNodeC_of_memEqOutside (ranges := [(0x1000, 0x1060), (0x1608, 0x1780)]) hnarrMid (fun a ha => by
                  have hH := ha (0x1000, 0x1060) (by simp)
                  have hW := ha (0x1608, 0x1780) (by simp)
                  rw [hmemPk a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hW),
                    hmemJmp a, hmemRC2 a (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; exact hH),
                    hs4d, jal_getMem, hmemT2 a]) (by omega) (fun rng hrng => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl <;> (left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega))
              refine ⟨15, 15, s5, le_rfl, Steps.of_eq (hstJmp.trans hstPk) (by simp [wlSymTapJmp.res]) (by simp [wlSymTapJmp.res]),
                hs5_pc, hs5_23, hs5_24, hwbuf5, fun _ => hnarr5,
                fun r hr => (hregPk r (fun hm => hr (reg_mem_of_subset rfl hm))).trans (hreg04 r hr),
                fun a ha => by
                  have hN := ha (ADDR_NARR.toNat + 32 * (htWotsBase l + c), ADDR_NARR.toNat + 32 * (htWotsBase l + c + 1)) (by simp)
                  have hH := ha (0x1000, 0x1060) (by simp)
                  have hW := ha (0x1600, 0x1780) (by simp)
                  rw [hmemPk a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
                    hmem04 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> [exact hN; exact hH])],
                by rw [hc2_eq, hc3_eq]; simp only [ExecCost.add, wlSymTap1.res, wlSymTapSt.res, wlSymTap2.res] at hc2_st hc3_st ⊢; omega,
                by rw [hc2_eq, hc3_eq]; simp only [ExecCost.add, wlSymTap1.res, wlSymTapSt.res, wlSymTap2.res] at hc2_cyc hc3_cyc ⊢
                   have hlin : (35 + ORACLE_QUERY_RISCV_CYCLES) * d + (35 + ORACLE_QUERY_RISCV_CYCLES) * (htW l - 1 - d) =
                       (35 + ORACLE_QUERY_RISCV_CYCLES) * (htW l - 1) := by rw [← Nat.mul_add, Nat.add_sub_cancel' hd_le]
                   have hmul_le : (35 + ORACLE_QUERY_RISCV_CYCLES) * (htW l - 1) + ORACLE_QUERY_RISCV_CYCLES ≤
                       (36 + ORACLE_QUERY_RISCV_CYCLES) * htW l := by
                     have : htW l = (htW l - 1) + 1 := by omega
                     conv_rhs => rw [this]; rw [Nat.mul_add, Nat.mul_one]
                     have := Nat.mul_le_mul_right (htW l - 1) (show 35 + ORACLE_QUERY_RISCV_CYCLES ≤ 36 + ORACLE_QUERY_RISCV_CYCLES by omega)
                     omega
                   omega,
                by rw [hc2_eq, hc3_eq]; simp only [ExecCost.add, hc1_blk, hc2_blk, hc3_blk]; omega,
                by rw [hc2_eq, hc3_eq]; simp only [ExecCost.add, hc1_cal, hc2_cal, hc3_cal]; omega⟩)).conseq
            (by simp only [wlSymTap1.res]; omega) (fun _ _ _ h _ => h))).conseq
        (by omega) (fun _ _ _ h _ => h)
    -- 3. Combine single iteration with inductive tail
    cases m with
    | zero =>
      have hnot : ¬ (c + 1 < htL l) := by omega
      have hc1 : c + 1 = htL l := by omega
      rw [wotsLeafWotsLoopIdeal, dif_pos hc]
      have h0eq : (fun pair : NodeC × NodeC => wotsLeafWotsLoopIdeal skSeed l lf ta tap dig 0 (c + 1)
          (fun j => if j.val = c then pair.1 else endsAcc j)
          (fun j => if j.val = c then pair.2 else midAcc j)) =
          (fun pair : NodeC × NodeC => pure (
            (fun j : Fin (htL l) => if j.val = c then pair.1 else endsAcc j),
            (fun j : Fin (htL l) => if j.val = c then pair.2 else midAcc j))) := rfl
      rw [h0eq]
      refine (SimRun.bind_pure (fun pair : NodeC × NodeC =>
        ((fun j : Fin (htL l) => if j.val = c then pair.1 else endsAcc j),
         (fun j : Fin (htL l) => if j.val = c then pair.2 else midAcc j))) hiter).conseq
        (by rw [Nat.one_mul]) ?_
      rintro t res cost ⟨pair, ⟨ht_pc, _, ht_24, hwbufT, hnarrMid, hregT, hmemT, hst, hcyc, hblk, hcal⟩, rfl⟩ _
      rw [if_neg hnot] at ht_pc
      refine ⟨ht_pc, ht_24, ⟨hwbufT.1, fun j hj => by simpa only [hc1] using hwbufT.2 j hj⟩,
        fun htp j => ?_, hregT,
        fun a ha => hmemT a (fun rng hrng => by
          unfold wlLoopMemRanges at ha; cases htp : tap with
          | false =>
            simp only [htp, Bool.false_eq_true, ↓reduceIte, List.nil_append] at ha hrng
            exact ha rng hrng
          | true =>
            simp only [htp, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha hrng
            rcases hrng with rfl | rfl | rfl
            · have hN := ha _ (Or.inl rfl); omega
            · exact ha _ (Or.inr (Or.inl rfl))
            · exact ha _ (Or.inr (Or.inr rfl))),
        by simpa using hst, by simpa using hcyc, by simpa using hblk, by simpa using hcal⟩
      · dsimp only; by_cases hjc : j.val = c
        · rw [if_pos hjc, hjc]; exact hnarrMid htp
        · rw [if_neg hjc]
          have hlt : j.val < c := by have := j.isLt; omega
          exact narrNodeC_of_memEqOutside (hnarr htp j hlt) hmemT (by omega) (fun rng hrng => by
            simp only [htp, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl <;> (simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega))
    | succ m' =>
      rw [wotsLeafWotsLoopIdeal, dif_pos hc]
      have hstep : SimRun signImage s
          (wotsChainStepIdeal skSeed l lf c ta tap (dig ⟨c, hc⟩) >>= fun pair =>
            wotsLeafWotsLoopIdeal skSeed l lf ta tap dig (m' + 1) (c + 1)
              (fun j => if j.val = c then pair.1 else endsAcc j)
              (fun j => if j.val = c then pair.2 else midAcc j))
          ((120 + 27 * htW l) + (m' + 1) * (120 + 27 * htW l))
          (fun t res cost =>
            t.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 121) ∧
            t.getReg .x24 = wotsOverflowMask res.1 ∧
            WbufInvL t l lf ta (htL l) le_rfl res.1 ∧
            (tap = true → ∀ j : Fin (htL l), NarrNodeC t (htWotsBase l + j.val) (res.2 j)) ∧
            RegsPreserved wlLoopClob s t ∧
            MemEqOutside (wlLoopMemRanges l tap c) s t ∧
            cost.steps ≤ (m' + 1 + 1) * (120 + 27 * htW l) ∧
            cost.cycles ≤ (m' + 1 + 1) * (140 + (36 + ORACLE_QUERY_RISCV_CYCLES) * htW l) ∧
            cost.blocks = (m' + 1 + 1) * htW l ∧
            cost.calls = (m' + 1 + 1) * htW l) :=
        SimRun.bind_flat hiter (m₂ := (m' + 1) * (120 + 27 * htW l))
          (ideal₂ := fun pair => wotsLeafWotsLoopIdeal skSeed l lf ta tap dig (m' + 1) (c + 1)
            (fun j => if j.val = c then pair.1 else endsAcc j)
            (fun j => if j.val = c then pair.2 else midAcc j))
          (fun s5 pair c1 hP1 _ => by
          obtain ⟨hs5_pc, hs5_23, hs5_24, hwbuf5, hnarrMid, hreg5, hmem5, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩ := hP1
          rw [if_pos (by omega : c + 1 < htL l)] at hs5_pc
          have hdisj5 : ∀ rng ∈ ((if tap then [(ADDR_NARR.toNat + 32 * (htWotsBase l + c), ADDR_NARR.toNat + 32 * (htWotsBase l + c + 1))] else []) ++
              [(0x1000, 0x1060), (0x1600, 0x1780)]),
              16 ≤ rng.1 ∧ (rng.2 ≤ 0x1500 ∨ 0x1600 ≤ rng.1) := by
            intro rng hrng; cases tap with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> omega
            | true =>
              simp only [↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl <;> (simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
          have htail := ih (c + 1) (by omega) (by omega)
            (fun j => if j.val = c then pair.1 else endsAcc j)
            (fun j => if j.val = c then pair.2 else midAcc j)
            (fun j hj => by rw [if_neg (by omega : j.val ≠ c)]; exact hz j (by omega))
            s5 hs5_pc
            ((hreg5 .x8 (by decide)).trans h8) ((hreg5 .x9 (by decide)).trans h9)
            ((hreg5 .x18 (by decide)).trans h18) ((hreg5 .x19 (by decide)).trans h19)
            ((hreg5 .x20 (by decide)).trans h20) ((hreg5 .x21 (by decide)).trans h21)
            ((hreg5 .x22 (by decide)).trans h22) hs5_23 hs5_24
            (hsk.of_memEqOutside hmem5 (fun rng hrng => (hdisj5 rng hrng).1))
            hwbuf5
            (fun htp ch => by
              rw [hmem5 _ (fun rng hrng => by
                have hch := ch.isLt
                have h2 := (hdisj5 rng hrng).2
                simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
              exact hwdig htp ch)
            (fun htp j hj => by
              by_cases hjc : j.val = c
              · rw [if_pos hjc, hjc]; exact hnarrMid htp
              · rw [if_neg hjc]
                exact narrNodeC_of_memEqOutside (hnarr htp j (by omega)) hmem5 (by omega) (fun rng hrng => by
                  simp only [htp, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl <;> (simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)))
          refine htail.conseq le_rfl ?_
          rintro t res c2 ⟨ht_pc, ht_24, hwbufT, hnarrT, hregT, hmemT, hc2_st, hc2_cyc, hc2_blk, hc2_cal⟩ _
          refine ⟨ht_pc, ht_24, hwbufT, hnarrT,
            fun r hr => (hregT r hr).trans (hreg5 r hr),
            fun a ha => by
              rw [hmemT a (fun rng hrng => by
                    unfold wlLoopMemRanges at ha hrng; cases htp : tap with
                    | false => simp only [htp, Bool.false_eq_true, ↓reduceIte, List.nil_append] at ha hrng; exact ha rng hrng
                    | true =>
                      simp only [htp, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha hrng
                      rcases hrng with rfl | rfl | rfl
                      · have hN := ha _ (Or.inl rfl); omega
                      · exact ha _ (Or.inr (Or.inl rfl))
                      · exact ha _ (Or.inr (Or.inr rfl))),
                  hmem5 a (fun rng hrng => by
                    unfold wlLoopMemRanges at ha; cases htp : tap with
                    | false => simp only [htp, Bool.false_eq_true, ↓reduceIte, List.nil_append] at ha hrng; exact ha rng hrng
                    | true =>
                      simp only [htp, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha hrng
                      rcases hrng with rfl | rfl | rfl
                      · have hN := ha _ (Or.inl rfl); omega
                      · exact ha _ (Or.inr (Or.inl rfl))
                      · exact ha _ (Or.inr (Or.inr rfl)))],
            by simp only [ExecCost.add]; have : (m' + 1 + 1) * (120 + 27 * htW l) = (120 + 27 * htW l) + (m' + 1) * (120 + 27 * htW l) := by ring
               omega,
            by simp only [ExecCost.add]
               have : (m' + 1 + 1) * (140 + (36 + ORACLE_QUERY_RISCV_CYCLES) * htW l) =
                   (140 + (36 + ORACLE_QUERY_RISCV_CYCLES) * htW l) + (m' + 1) * (140 + (36 + ORACLE_QUERY_RISCV_CYCLES) * htW l) := by ring
               omega,
            by simp only [ExecCost.add, hc1_blk, hc2_blk]; ring,
            by simp only [ExecCost.add, hc1_cal, hc2_cal]; ring⟩)
      exact hstep.conseq (Nat.le_of_eq (by ring)) (fun _ _ _ h _ => h)

/-! ### Section 6: Top-Level `wotsLeafSign_spec` -/

theorem wotsLeafSign_spec (skSeed : Node) (l : Fin 4) (lf : Nat) (hlf : lf < 1024)
    (ta : Word) (hta : ta.toNat < 2 ^ 40) (tap : Bool) (dig : Fin (htL l) → Nat)
    (hdig_le : tap = true → ∀ c, dig c ≤ htW l - 1)
    (s : MachineState) (hpc : s.pc = SG_WL_BASE) (hsp : s.getReg .x2 = HS_SP_FRAME)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l.val)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 lf)
    (ha2 : s.getReg .x12 = ta)
    (ha3 : s.getReg .x13 = (if tap then 1#64 else 0#64))
    (hsk : SkSeedInMem s skSeed) (hro : RodataAt s)
    (hwdig : tap = true → ∀ ch : Fin (htL l),
      s.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * ch.val)) = BitVec.ofNat 64 (dig ch)) :
    SimRun signImage s (wotsLeafSignIdeal skSeed l lf ta tap dig) (wotsLeafSteps l)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x2 = HS_SP_FRAME ∧
        t.getReg .x10 = res.1.1 ∧
        t.getReg .x11 = res.1.2.1.zeroExtend 64 ∧
        t.getReg .x12 = quint64 res.1.2.2 ∧
        (tap = true → ∀ j : Fin (htL l), NarrNodeC t (htWotsBase l + j.val) (res.2 j)) ∧
        RegsPreserved wotsLeafSignClob s t ∧
        MemEqOutside (wotsLeafSignMemRanges l tap) s t ∧
        c.steps ≤ wotsLeafSteps l ∧
        c.cycles ≤ wotsLeafCycles l ∧
        c.blocks = wotsLeafBlocks l ∧
        c.calls = wotsLeafCalls l) := by
  rw [wotsLeafSignIdeal_eq]
  have hL_pos : 0 < htL l := by fin_cases l <;> decide
  have hL23 : htL l ≤ 23 := htL_le_23 l
  have hwb_lt : htWotsBase l + htL l ≤ 135 := by fin_cases l <;> decide
  -- 1. `[0..11]` Prologue part 1 (save `ra, s0..s9` to stack)
  have hstP1 := symRun_reloc wlSymProl1 wlIndepProl1 (wlSub 0 12 wlBlkProl1 rfl (by decide)) s hpc
    (by simp only [Result.obligs, wlSymProl1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero]; decide)
  set s1a := wlSymProl1.res.st.toState s (wlSymProl1.res.pc.eval s + (SG_WL_BASE - 0x1000#64)) with hs1a
  have hs1a_pc : s1a.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 12) := by rw [hs1a, SymState.toState_pc]; simp only [wlSymProl1.res, E.eval]; decide
  have hregP1 : RegsPreserved [.x2] s s1a := SymState.regsPreserved (by decide) s _
  have hmemP1 : MemEqOutside [(WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)] s s1a := by
    rw [hs1a]; apply SymState.memEqOutside s _
    intro kv hkv a ha; have h0 := ha (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat) (by simp)
    simp only [wlSymProl1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, hsp] at heq; subst heq; revert h0; decide)
  have hs1a_sp : s1a.getReg .x2 = WL_SP_FRAME := by
    rw [hs1a, SymState.toState_getReg]; simp [wlSymProl1.res, RegFile.get, E.eval, BinOp.eval, hsp, WL_SP_FRAME, HS_SP_FRAME]
  have hs1a_saved : ∀ off : Nat, ∀ reg : Reg,
      ((off = 0 ∧ reg = .x1) ∨ (off = 8 ∧ reg = .x8) ∨ (off = 16 ∧ reg = .x9) ∨
       (off = 24 ∧ reg = .x18) ∨ (off = 32 ∧ reg = .x19) ∨ (off = 40 ∧ reg = .x20) ∨
       (off = 48 ∧ reg = .x21) ∨ (off = 56 ∧ reg = .x22) ∨ (off = 64 ∧ reg = .x23) ∨
       (off = 72 ∧ reg = .x24) ∨ (off = 80 ∧ reg = .x25)) →
      s1a.getMem (WL_SP_FRAME + BitVec.ofNat 64 off) = s.getReg reg := by
    intro off reg hcase
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (rw [hs1a, SymState.toState_getMem]; simp [wlSymProl1.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, WL_SP_FRAME, HS_SP_FRAME])
  -- 2. `[12..27]` Prologue part 2 (move args -> s0..s3, load HT_PARAMS[l])
  have hsh7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have hro1a : RodataAt s1a := hro.of_memEqOutside hmemP1 (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hf2 : (BitVec.ofNat 64 l.val <<< 7) + 0xfffb60#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 2) := by fin_cases l <;> decide
  have hf3 : (BitVec.ofNat 64 l.val <<< 7) + 0xfffb68#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 3) := by fin_cases l <;> decide
  have hf14 : (BitVec.ofNat 64 l.val <<< 7) + 0xfffbc0#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 14) := by fin_cases l <;> decide
  have hstP2 := symRun_reloc wlSymProl2 wlIndepProl2 (wlSub 12 16 wlBlkProl2 rfl (by decide)) s1a hs1a_pc
    (by simp only [Result.obligs, wlSymProl2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          (hregP1 .x10 (by decide)).trans ha0, hsh7, hf2, hf3, hf14, BitVec.add_zero]
        refine ⟨?_, ?_, ?_⟩ <;> (fin_cases l <;> decide))
  set s1 := wlSymProl2.res.st.toState s1a (wlSymProl2.res.pc.eval s1a + ((SG_WL_BASE + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 28) := by rw [hs1, SymState.toState_pc]; simp only [wlSymProl2.res, E.eval]; decide
  have hregP2 : RegsPreserved [.x5, .x6, .x8, .x9, .x18, .x19, .x20, .x21, .x22] s1a s1 := SymState.regsPreserved (by decide) s1a _
  have hmemP2 : ∀ a, s1.getMem a = s1a.getMem a := SymState.memEq_of_nil wlMemNilProl2 s1a _
  -- 3. `[28..30]` Zero `ADDR_WBUF` + `[31..41]` Header `w0WotsCompress`
  obtain ⟨s2, hstZ, hs2_pc, hs2_zero, hregZ, hmemZ⟩ := wl_zero_loop 48 0 rfl (by decide) s1 hs1_pc
    (by rw [hs1, SymState.toState_getReg]; simp [wlSymProl2.res, RegFile.get, E.eval, ADDR_WBUF])
    (by rw [hs1, SymState.toState_getReg]; simp [wlSymProl2.res, RegFile.get, E.eval, ADDR_WBUF])
    (fun _ h => by omega)
  have hstHdr := symRun_reloc wlSymHdr wlIndepHdr (wlSub 31 11 wlBlkHdr rfl (by decide)) s2 hs2_pc
    (by simp [Result.obligs, wlSymHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  set s3 := wlSymHdr.res.st.toState s2 (wlSymHdr.res.pc.eval s2 + ((SG_WL_BASE + BitVec.ofNat 64 (4 * 31)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 42) := by rw [hs3, SymState.toState_pc]; simp only [wlSymHdr.res, E.eval]; decide
  have hregHdr : RegsPreserved [.x5, .x6, .x23, .x24] s2 s3 := SymState.regsPreserved (by decide) s2 _
  have hmemHdr : MemEqOutside [(0x1600, 0x1780)] s2 s3 := by
    rw [hs3]; apply SymState.memEqOutside s2 _
    intro kv hkv a ha; have h0 := ha (0x1600, 0x1780) (by simp)
    simp only [wlSymHdr.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq; subst heq; simp at h0
  have hreg1a3 : RegsPreserved [.x5, .x6, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24] s1a s3 := fun r hr => by
    rw [hregHdr r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregZ r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregP2 r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hmem1a3 : MemEqOutside [(0x1600, 0x1780)] s1a s3 := fun a ha => by
    rw [hmemHdr a ha, hmemZ a ha, hmemP2 a]
  have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 l.val := by
    rw [hregZ .x8 (by decide), hs1, SymState.toState_getReg]; simp [wlSymProl2.res, RegFile.get, E.eval, (hregP1 .x10 (by decide)).trans ha0]
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 lf := by
    rw [hregZ .x9 (by decide), hs1, SymState.toState_getReg]; simp [wlSymProl2.res, RegFile.get, E.eval, (hregP1 .x11 (by decide)).trans ha1]
  have hs2_18 : s2.getReg .x18 = ta := by
    rw [hregZ .x18 (by decide), hs1, SymState.toState_getReg]; simp [wlSymProl2.res, RegFile.get, E.eval, (hregP1 .x12 (by decide)).trans ha2]
  have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 (htL l) := by
    rw [hregHdr .x20 (by decide), hregZ .x20 (by decide), hs1, SymState.toState_getReg]
    simp only [wlSymProl2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, (hregP1 .x10 (by decide)).trans ha0, hsh7, hf2]
    exact hro1a.htParam l ⟨2, by decide⟩
  have hs3_21 : s3.getReg .x21 = BitVec.ofNat 64 (htW l - 1) := by
    rw [hregHdr .x21 (by decide), hregZ .x21 (by decide), hs1, SymState.toState_getReg]
    simp only [wlSymProl2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, (hregP1 .x10 (by decide)).trans ha0, hsh7, hf3]
    have hmemW : s1a.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 3)) = BitVec.ofNat 64 (htW l) := by
      simpa [htParamField] using hro1a.htParam l ⟨3, by decide⟩
    rw [hmemW]
    have hw_pos := htW_pos l; have hw_lt : htW l < 2 ^ 64 := by fin_cases l <;> decide
    have hsub : BitVec.ofNat 64 (htW l) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (htW l - 1) := by
      have : htW l = (htW l - 1) + 1 := by omega
      conv_lhs => rw [this]
      exact bv_add_neg_one (by omega)
    exact hsub
  have hs3_22 : s3.getReg .x22 = BitVec.ofNat 64 (htWotsBase l) := by
    rw [hregHdr .x22 (by decide), hregZ .x22 (by decide), hs1, SymState.toState_getReg]
    simp only [wlSymProl2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, (hregP1 .x10 (by decide)).trans ha0, hsh7, hf14]
    exact hro1a.htParam l ⟨14, by decide⟩
  have hwbuf3 : WbufInvL s3 l lf ta 0 (Nat.zero_le _) (fun _ => zeroNodeC) := by
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hs3, SymState.toState_getMem]
      simp only [wlSymHdr.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2_8, hs2_9, hs2_18,
        show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
        show (24#64 : Word).toNat % 64 = 24 from rfl, ADDR_WBUF, BitVec.add_zero, ↓reduceIte]
      exact w0WotsCompress_rv64 l.val lf ta l.isLt hlf hta
    · rw [hs3, SymState.toState_getMem]
      have hne : ADDR_WBUF + BitVec.ofNat 64 (8 * j.val) ≠ 0x1600#64 := by
        intro h; have hto := congrArg BitVec.toNat h; have hjlt := j.isLt
        simp only [ADDR_WBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
      simp only [wlSymHdr.res, memEval]
      rw [if_neg (by intro h; simp only [Addr.eval, E.eval, BitVec.add_zero] at h; exact hne h),
        hs2_zero j, dif_neg (by omega)]
  have hloop := wl_wots_loop_spec skSeed l lf hlf ta tap dig hdig_le (htL l) 0 (Nat.zero_add _) hL_pos
    (fun _ => zeroNodeC) (fun _ => zeroNodeC) (fun _ _ => rfl) s3 hs3_pc
    ((hregHdr .x8 (by decide)).trans hs2_8) ((hregHdr .x9 (by decide)).trans hs2_9)
    ((hregHdr .x18 (by decide)).trans hs2_18)
    (by rw [hregHdr .x19 (by decide), hregZ .x19 (by decide), hs1, SymState.toState_getReg]
        simp [wlSymProl2.res, RegFile.get, E.eval, (hregP1 .x13 (by decide)).trans ha3])
    hs3_20 hs3_21 hs3_22
    (by rw [hs3, SymState.toState_getReg]; simp [wlSymHdr.res, RegFile.get, E.eval])
    (by rw [hs3, SymState.toState_getReg]; simp [wlSymHdr.res, RegFile.get, E.eval, wotsOverflowMask, zeroNodeC])
    ((hsk.of_memEqOutside hmemP1 (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)).of_memEqOutside
      hmem1a3 (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide))
    hwbuf3
    (fun htp ch => by
      have hch := ch.isLt
      rw [hmem1a3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_WOTS_DIG, BitVec.toNat_add]; omega),
        hmemP1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_WOTS_DIG, WL_SP_FRAME, BitVec.toNat_add]; omega)]
      exact hwdig htp ch)
    (fun _ _ hj => by omega)
  have hstPre := ((hstP1.trans hstP2).trans hstZ).trans hstHdr
  -- 4. Bind WOTS loop -> WOTS_COMPRESS (`[121..130]`) -> `hout_nodem` (`[131]`) + Epilogue (`[132..144]`)
  refine (SimRun.bind_flat (SimRun.steps_then hstPre hloop) (m₂ := 39)
    (fun s4 res c1 hP1 _ => by
      obtain ⟨c1', ⟨hs4_pc, hs4_24, hwbuf4, hnarr4, hreg4, hmem4, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩, _, hc1_eq⟩ := hP1
      have hstC := symRun_reloc wlSymComp wlIndepComp (wlSub 121 9 wlBlkComp rfl (by decide)) s4 hs4_pc
        (by simp [Result.obligs, wlSymComp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
      set s5 := wlSymComp.res.st.toState s4 (wlSymComp.res.pc.eval s4 + ((SG_WL_BASE + BitVec.ofNat 64 (4 * 121)) - 0x1000#64)) with hs5
      have hs5_pc : s5.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 130) := by rw [hs5, SymState.toState_pc]; simp only [wlSymComp.res, E.eval]; decide
      have hregC : RegsPreserved [.x5, .x10, .x11, .x12] s4 s5 := SymState.regsPreserved (by decide) s4 _
      have hmemC : MemEqOutside [(0x1600, 0x1780)] s4 s5 := by
        rw [hs5]; apply SymState.memEqOutside s4 _
        intro kv hkv a ha; have h0 := ha (0x1600, 0x1780) (by simp)
        simp only [wlSymComp.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
        intro heq; simp only [Addr.eval, E.eval] at heq; subst heq; simp at h0
      have hf_ec2 : fetch signImage s5 = some (.base .ECALL) := by
        rw [CodeAt.fetch_at codeAt_SG_wots_leaf_sign 130 0x00000073#32 rfl s5 hs5_pc, decode_ecall]
      have hs5_5 : s5.getReg .x5 = 0#64 := by rw [hs5, SymState.toState_getReg]; simp [wlSymComp.res, RegFile.get, E.eval]
      have hs5_10 : s5.getReg .x10 = ADDR_WBUF := by rw [hs5, SymState.toState_getReg]; simp [wlSymComp.res, RegFile.get, E.eval, ADDR_WBUF]
      have hs5_11 : s5.getReg .x11 = 384#64 := by rw [hs5, SymState.toState_getReg]; simp [wlSymComp.res, RegFile.get, E.eval]
      have hs5_12 : s5.getReg .x12 = ADDR_HOUT := by rw [hs5, SymState.toState_getReg]; simp [wlSymComp.res, RegFile.get, E.eval, ADDR_HOUT]
      have hv2 : hashArgumentsValid s5 = true :=
        hashArgumentsValid_of s5 ADDR_WBUF ADDR_HOUT 6 hs5_10 hs5_11 hs5_12 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hq2 : hashInput s5 = reqWotsCompress (htL l) (htL_le_23 l) l.val lf ta res.1 := by
        apply hashInput_eq_qBlock6 s5 ADDR_WBUF (htL l) (htL_le_23 l) _ res.1 hs5_10 hs5_11 (by decide) (by decide)
        intro j; have hjlt := j.isLt
        rw [hs5, SymState.toState_getMem]
        simp only [wlSymComp.res, memEval, Addr.eval, E.eval, hs4_24]
        by_cases hj47 : j.val = 47
        · have heq : ADDR_WBUF + BitVec.ofNat 64 (8 * j.val) = 0x1778#64 := by rw [hj47]; decide
          rw [if_pos heq, dif_neg (by omega : j.val ≠ 0), dif_neg (by omega : ¬ j.val < 1 + 2 * htL l), if_pos hj47]
        · have hne : ADDR_WBUF + BitVec.ofNat 64 (8 * j.val) ≠ 0x1778#64 := by
            intro h; have := congrArg BitVec.toNat h; simp only [ADDR_WBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
          rw [if_neg hne]
          by_cases hj0 : j.val = 0
          · rw [dif_pos hj0, hj0]; simp only [Nat.mul_zero, BitVec.add_zero]; exact hwbuf4.1
          · rw [dif_neg hj0, hwbuf4.2 j (by omega)]
            by_cases hlt : j.val < 1 + 2 * htL l
            · rw [dif_pos hlt, dif_pos hlt]
            · rw [dif_neg hlt, dif_neg hlt, if_neg hj47]
      refine ((SimRun.bind_pure (fun leafAns => (loNodeM leafAns, res.2))
          (SimRun.steps_then hstC (SimRun.of_hash hf_ec2 hs5_5 hv2 hq2))).then_steps_var (M := 29) ?_).conseq
        (by simp [wlSymComp.res]) (fun _ _ _ h _ => h)
      rintro s6 out c2 ⟨leafAns, ⟨c2', ⟨rfl, rfl⟩, _, hc2_eq⟩, rfl⟩ _
      have hs6_pc : (writeHash s5 leafAns).pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 131) := by
        rw [writeHash_pc, hs5_pc]; decide
      have hw6 := writeHash_getMem_words s5 leafAns; rw [hs5_12] at hw6
      have hfjM : fetch signImage (writeHash s5 leafAns) = some (.base (.JAL .x1 (-4768#21))) := by
        rw [CodeAt.fetch_at codeAt_SG_wots_leaf_sign 131 0xd61fe0ef#32 rfl _ hs6_pc]; rfl
      have hstJM := Steps.of_jal_ra hfjM
      set s6a := ((writeHash s5 leafAns).setReg .x1 ((writeHash s5 leafAns).pc + 4#64)).setPC
        ((writeHash s5 leafAns).pc + signExtend21 (-4768#21)) with hs6a
      obtain ⟨s7, hstHM, hs7_pc, hs7_10, hs7_11, hs7_12, hregHM, hmemHM⟩ :=
        houtNodeM_spec codeAt_SG_hout_nodem s6a (by change (writeHash s5 leafAns).pc + _ = _; rw [hs6_pc]; decide) leafAns
          (by rw [hs6a, jal_getMem]; exact hw6.1) (by rw [hs6a, jal_getMem]; exact hw6.2.1)
          (by rw [hs6a, jal_getMem]; exact hw6.2.2.1) (by rw [hs6a, jal_getMem]; exact hw6.2.2.2)
      have hs7_pc' : s7.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 132) := by
        rw [hs7_pc, hs6a, jal_getReg_x1, hs6_pc]; decide
      have hs7_sp : s7.getReg .x2 = WL_SP_FRAME := by
        rw [hregHM .x2 (by decide), hs6a, jal_getReg_ne _ _ _ (by decide), writeHash_getReg,
          hregC .x2 (by decide), hreg4 .x2 (by decide), hreg1a3 .x2 (by decide), hs1a_sp]
      have hstEp := symRun_reloc wlSymEp wlIndepEp (wlSub 132 12 wlBlkEp rfl (by decide)) s7 hs7_pc'
        (by simp only [Result.obligs, wlSymEp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs7_sp, BitVec.add_zero]; decide)
      set s8 := wlSymEp.res.st.toState s7 (wlSymEp.res.pc.eval s7 + ((SG_WL_BASE + BitVec.ofNat 64 (4 * 132)) - 0x1000#64)) with hs8
      have hs8_pc : s8.pc = SG_WL_BASE + BitVec.ofNat 64 (4 * 144) := by rw [hs8, SymState.toState_pc]; simp only [wlSymEp.res, E.eval]; decide
      have hregEp : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25] s7 s8 :=
        SymState.regsPreserved (by decide) s7 _
      have hmemEp : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil wlMemNilEp s7 _
      have hret := Steps.of_ret codeAt_SG_wots_leaf_sign 144 rfl s8 hs8_pc
      set t := s8.setPC (s8.getReg .x1 &&& ~~~1#64) with ht
      have hmem4t : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780)] s4 t := fun a ha => by
        have hH := ha (0x1000, 0x1060) (by simp)
        have hW := ha (0x1600, 0x1780) (by simp)
        rw [ht, MachineState.getMem_setPC, hmemEp a, hmemHM a, hs6a, jal_getMem,
          writeHash_getMem_ne s5 leafAns a,
          hmemC a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hW)]
        all_goals (rw [hs5_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
      have hmem1at : MemEqOutside (wlLoopMemRanges l tap 0) s1a t := fun a ha => by
        have hH : a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat := ha (0x1000, 0x1060) (by unfold wlLoopMemRanges; cases tap <;> simp)
        have hW : a.toNat < 0x1600 ∨ 0x1780 ≤ a.toNat := ha (0x1600, 0x1780) (by unfold wlLoopMemRanges; cases tap <;> simp)
        rw [hmem4t a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> [exact hH; exact hW]),
          hmem4 a ha, hmem1a3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hW)]
      have hsaved7 : ∀ off : Nat, off ≤ 80 →
          s7.getMem (WL_SP_FRAME + BitVec.ofNat 64 off) = s1a.getMem (WL_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff => by
        have hto : (WL_SP_FRAME + BitVec.ofNat 64 off).toNat = WL_SP_FRAME.toNat + off := by
          simp only [WL_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hEq := hmem1at (WL_SP_FRAME + BitVec.ofNat 64 off) (fun rng hrng => by
          rw [hto]; unfold wlLoopMemRanges at hrng; cases tap with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;> (right; simp only [WL_SP_FRAME, BitVec.toNat_ofNat]; omega)
          | true =>
            simp only [↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl <;> (right; simp only [ADDR_NARR, WL_SP_FRAME, BitVec.toNat_ofNat]; omega))
        rw [ht, MachineState.getMem_setPC, hmemEp] at hEq; exact hEq
      have hs8_1 : s8.getReg .x1 = s.getReg .x1 := by
        rw [hs8, SymState.toState_getReg]; simp only [wlSymEp.res, RegFile.get, E.eval, Addr.eval, hs7_sp, BitVec.add_zero]
        have h0 := hsaved7 0 (by decide); simp only [BitVec.add_zero] at h0; rw [h0]; exact hs1a_saved 0 .x1 (by simp)
      refine ⟨29, 38, t, le_rfl, Steps.of_eq (((hstJM.trans hstHM).trans hstEp).trans hret) (by simp [wlSymEp.res]) (by simp [wlSymEp.res]),
        by change s8.getReg .x1 &&& ~~~1#64 = _; rw [hs8_1],
        by rw [ht, MachineState.getReg_setPC, hs8, SymState.toState_getReg]; simp [wlSymEp.res, RegFile.get, E.eval, BinOp.eval, hs7_sp, WL_SP_FRAME, HS_SP_FRAME],
        by rw [ht, MachineState.getReg_setPC, hregEp .x10 (by decide), hs7_10],
        by rw [ht, MachineState.getReg_setPC, hregEp .x11 (by decide), hs7_11],
        by rw [ht, MachineState.getReg_setPC, hregEp .x12 (by decide), hs7_12],
        fun htp j => narrNodeC_of_memEqOutside (hnarr4 htp j) hmem4t (by have := j.isLt; omega) (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> (left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)),
        ?_, ?_,
        by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, wlSymProl1.res, wlSymProl2.res, wlSymHdr.res, wlSymComp.res, wotsLeafSteps] at hc1_st ⊢; omega,
        by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, wlSymProl1.res, wlSymProl2.res, wlSymHdr.res, wlSymComp.res, reqWotsCompress, qBlock6, Query.blocks, wotsLeafCycles] at hc1_cyc ⊢; omega,
        by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, hc1_blk, reqWotsCompress, qBlock6, Query.blocks, wotsLeafBlocks]; omega,
        by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, hc1_cal, wotsLeafCalls]; omega⟩
      · -- `RegsPreserved wotsLeafSignClob s t`
        intro reg hreg; rw [ht, MachineState.getReg_setPC]
        by_cases h1 : reg = .x1; · subst h1; exact hs8_1
        by_cases h2 : reg = .x2; · subst h2; rw [hs8, SymState.toState_getReg]; simp [wlSymEp.res, RegFile.get, E.eval, BinOp.eval, hs7_sp, WL_SP_FRAME, HS_SP_FRAME, hsp]
        by_cases h8 : reg = .x8; · subst h8; rw [hs8, SymState.toState_getReg]; simp only [wlSymEp.res, RegFile.get, E.eval, Addr.eval, hs7_sp]; exact (hsaved7 8 (by decide)).trans (hs1a_saved 8 .x8 (by simp))
        by_cases h9 : reg = .x9; · subst h9; rw [hs8, SymState.toState_getReg]; simp only [wlSymEp.res, RegFile.get, E.eval, Addr.eval, hs7_sp]; exact (hsaved7 16 (by decide)).trans (hs1a_saved 16 .x9 (by simp))
        by_cases h18 : reg = .x18; · subst h18; rw [hs8, SymState.toState_getReg]; simp only [wlSymEp.res, RegFile.get, E.eval, Addr.eval, hs7_sp]; exact (hsaved7 24 (by decide)).trans (hs1a_saved 24 .x18 (by simp))
        by_cases h19 : reg = .x19; · subst h19; rw [hs8, SymState.toState_getReg]; simp only [wlSymEp.res, RegFile.get, E.eval, Addr.eval, hs7_sp]; exact (hsaved7 32 (by decide)).trans (hs1a_saved 32 .x19 (by simp))
        by_cases h20 : reg = .x20; · subst h20; rw [hs8, SymState.toState_getReg]; simp only [wlSymEp.res, RegFile.get, E.eval, Addr.eval, hs7_sp]; exact (hsaved7 40 (by decide)).trans (hs1a_saved 40 .x20 (by simp))
        by_cases h21 : reg = .x21; · subst h21; rw [hs8, SymState.toState_getReg]; simp only [wlSymEp.res, RegFile.get, E.eval, Addr.eval, hs7_sp]; exact (hsaved7 48 (by decide)).trans (hs1a_saved 48 .x21 (by simp))
        by_cases h22 : reg = .x22; · subst h22; rw [hs8, SymState.toState_getReg]; simp only [wlSymEp.res, RegFile.get, E.eval, Addr.eval, hs7_sp]; exact (hsaved7 56 (by decide)).trans (hs1a_saved 56 .x22 (by simp))
        by_cases h23 : reg = .x23; · subst h23; rw [hs8, SymState.toState_getReg]; simp only [wlSymEp.res, RegFile.get, E.eval, Addr.eval, hs7_sp]; exact (hsaved7 64 (by decide)).trans (hs1a_saved 64 .x23 (by simp))
        by_cases h24 : reg = .x24; · subst h24; rw [hs8, SymState.toState_getReg]; simp only [wlSymEp.res, RegFile.get, E.eval, Addr.eval, hs7_sp]; exact (hsaved7 72 (by decide)).trans (hs1a_saved 72 .x24 (by simp))
        by_cases h25 : reg = .x25; · subst h25; rw [hs8, SymState.toState_getReg]; simp only [wlSymEp.res, RegFile.get, E.eval, Addr.eval, hs7_sp]; exact (hsaved7 80 (by decide)).trans (hs1a_saved 80 .x25 (by simp))
        have hreg' : reg ∉ [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
            .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x28, .x29, .x30, .x31] := by
          intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact h1 rfl | exact h2 rfl | exact h8 rfl | exact h9 rfl | exact h18 rfl | exact h19 rfl |
              exact h20 rfl | exact h21 rfl | exact h22 rfl | exact h23 rfl | exact h24 rfl | exact h25 rfl | exact hreg (by decide)
        rw [hregEp reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
          hregHM reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
          hs6a, jal_getReg_ne _ _ _ (fun h => hreg' (by subst h; decide)), writeHash_getReg,
          hregC reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
          hreg4 reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
          hreg1a3 reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
          hregP1 reg (fun hm => hreg' (reg_mem_of_subset rfl hm))]
      · -- `MemEqOutside (wotsLeafSignMemRanges l tap) s t`
        intro a ha
        rw [hmem1at a (fun rng hrng => by
              unfold wlLoopMemRanges at hrng; unfold wotsLeafSignMemRanges at ha
              cases htp : tap with
              | false =>
                simp only [htp, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha hrng
                rcases hrng with rfl | rfl <;> [exact ha _ (Or.inl rfl); exact ha _ (Or.inr (Or.inl rfl))]
              | true =>
                simp only [htp, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha hrng
                rcases hrng with rfl | rfl | rfl
                · simpa only [Nat.add_zero] using ha _ (Or.inl rfl)
                · exact ha _ (Or.inr (Or.inl rfl))
                · exact ha _ (Or.inr (Or.inr (Or.inl rfl)))),
          hmemP1 a (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng
            exact ha _ (by unfold wotsLeafSignMemRanges; cases tap <;> simp))])).conseq
    (by simp only [wlSymProl1.res, wlSymProl2.res, wlSymHdr.res, wotsLeafSteps]; omega)
    (fun _ _ _ h _ => h)

end ShrincsGolfCandidate.F5_2871.Machine.WotsLeafSignProof
