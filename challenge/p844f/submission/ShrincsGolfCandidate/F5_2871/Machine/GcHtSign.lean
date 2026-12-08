import ShrincsGolfCandidate.F5_2871.Machine.GcL3Proof

/-!
# gc-F5 sign: `ht_sign` composition with the table-driven top layer (`GcHtSign.lean`)

`ht_sign` now runs layers 0..2 through notnout's unchanged layer loop (its bound became 3 at word 178) and then
calls `gc_l3` (word 180: `jal ra, gc_l3`), which signs layer 3 from the pre-walk top table
(`GcL3Proof.htSignL3_spec`) and exits through the unchanged epilogue. Exports:
- `htSignIdealG` / `htSignIdealG_bounded` / `evalWithAnswerFn_htSignIdealG` (spec layer 3 is `gcClearTop ls3`);
- `htSignG_spec`: `SimRun signImage` refinement (same frame and bounds as the old 4-layer `htSign_spec`).

Derived from submission ecf9306b's file of the same name (Apache 2.0), with FF-GardenFn's dense-label change
(submissions 8e750bc8 and c25fe452). Changed for the dense layer labels: every
layer's grind calls the dense decoder, which reads the tables, so `htSignG_spec` takes `F5d.DenseAt s` (after
`RodataAt s`) and hands it to `ht_layer_spec` (layers 0..2) and `htSignL3_spec` (layer 3), kept between them by
`F5d.DenseAt.of_memEq` (`hsLayerMemRanges_dense`). Statement and bounds otherwise unchanged.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.GcHtSign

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
open ShrincsGolfCandidate.F5_2871.Machine.GcL3Proof

set_option maxHeartbeats 1600000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

private theorem SimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

def htSignIdealG (skSeed : Node) (tbl : Nat → Nat → NodeM) (pos : Nat) (rBgs : BitVec 256) :
    OracleComp HashSpec (Nat × Nat × Option ((l : Fin 4) → HtLayerSig l)) :=
  htSignLayerIdeal skSeed pos (0 : Fin 4) rBgs >>= fun o0 =>
  match o0.2.2 with
  | none => pure (o0.1, o0.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
  | some (ls0, r0) =>
    htSignLayerIdeal skSeed pos (1 : Fin 4) r0 >>= fun o1 =>
    match o1.2.2 with
    | none => pure (o0.1 + o1.1, o0.2.1 + o1.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
    | some (ls1, r1) =>
      htSignLayerIdeal skSeed pos (2 : Fin 4) r1 >>= fun o2 =>
      match o2.2.2 with
      | none => pure (o0.1 + o1.1 + o2.1, o0.2.1 + o1.2.1 + o2.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
      | some (ls2, r2) =>
        htSignL3Ideal skSeed tbl pos r2 >>= fun o3 =>
        match o3.2.2 with
        | none => pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
        | some ls3 =>
          pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, some (mkHtFn ls0 ls1 ls2 ls3))


attribute [irreducible] htSignIdealG

theorem htSignIdealG_eq (skSeed : Node) (tbl : Nat → Nat → NodeM) (pos : Nat) (rBgs : BitVec 256) :
    htSignIdealG skSeed tbl pos rBgs =
      (htSignLayerIdeal skSeed pos (0 : Fin 4) rBgs >>= fun o0 =>
      match o0.2.2 with
      | none => pure (o0.1, o0.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
      | some (ls0, r0) =>
        htSignLayerIdeal skSeed pos (1 : Fin 4) r0 >>= fun o1 =>
        match o1.2.2 with
        | none => pure (o0.1 + o1.1, o0.2.1 + o1.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
        | some (ls1, r1) =>
          htSignLayerIdeal skSeed pos (2 : Fin 4) r1 >>= fun o2 =>
          match o2.2.2 with
          | none => pure (o0.1 + o1.1 + o2.1, o0.2.1 + o1.2.1 + o2.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
          | some (ls2, r2) =>
            htSignL3Ideal skSeed tbl pos r2 >>= fun o3 =>
            match o3.2.2 with
            | none => pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
            | some ls3 =>
              pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, some (mkHtFn ls0 ls1 ls2 ls3))) := by
  unfold htSignIdealG; rfl

theorem htSignIdealG_bounded (skSeed : Node) (tbl : Nat → Nat → NodeM) (pos : Nat) (rBgs : BitVec 256) :
    AllQueriesBounded (htSignIdealG skSeed tbl pos rBgs) := by
  rw [htSignIdealG_eq]
  refine allQueriesBounded_bind (htSignLayerIdeal_bounded ..) fun o0 => ?_
  cases o0.2.2 with
  | none => exact trivial
  | some p0 =>
    refine allQueriesBounded_bind (htSignLayerIdeal_bounded ..) fun o1 => ?_
    cases o1.2.2 with
    | none => exact trivial
    | some p1 =>
      refine allQueriesBounded_bind (htSignLayerIdeal_bounded ..) fun o2 => ?_
      cases o2.2.2 with
      | none => exact trivial
      | some p2 =>
        refine allQueriesBounded_bind (htSignL3Ideal_bounded ..) fun o3 => ?_
        cases o3.2.2 <;> exact trivial


abbrev HT_G_DET_BLOCKS : Nat :=
  htLayerDetBlocks (0 : Fin 4) + htLayerDetBlocks (1 : Fin 4) + htLayerDetBlocks (2 : Fin 4) + L3_SIGN_COMPS

theorem htGDetBlocks_sum :
    htLayerDetBlocks (0 : Fin 4) + htLayerDetBlocks (1 : Fin 4) +
    htLayerDetBlocks (2 : Fin 4) + L3_SIGN_COMPS = HT_G_DET_BLOCKS := rfl

theorem htSignMemRanges_tbl : ∀ rng ∈ htSignMemRanges, rng.2 ≤ TBL_LO ∨ TBL_HI ≤ rng.1 := by
  decide

theorem evalWithAnswerFn_htSignIdealG (h : Hash) (skSeed : Node) (tbl : Nat → Nat → NodeM)
    (htbl : TblVals h skSeed tbl) (pos : Nat) (hpos : pos < BGS_POS) (rBgs : BitVec 256) :
    let out := evalWithAnswerFn h (htSignIdealG skSeed tbl pos rBgs)
    let r0 := xmssRoot256F h skSeed ⟨0, by decide⟩ (htTreeAddr pos ⟨0, by decide⟩)
    let r1 := xmssRoot256F h skSeed ⟨1, by decide⟩ (htTreeAddr pos ⟨1, by decide⟩)
    let r2 := xmssRoot256F h skSeed ⟨2, by decide⟩ (htTreeAddr pos ⟨2, by decide⟩)
    let w0 := findCtrSteps (fun c => wotsAcceptAns ⟨0, by decide⟩
      (h (reqWotsDigest 0 (htLeafIdx pos ⟨0, by decide⟩) c (htTreeAddr pos ⟨0, by decide⟩) rBgs))
      (htTargetF h skSeed pos ⟨0, by decide⟩)) (htGm ⟨0, by decide⟩ + 1) 0
    let w1 := findCtrSteps (fun c => wotsAcceptAns ⟨1, by decide⟩
      (h (reqWotsDigest 1 (htLeafIdx pos ⟨1, by decide⟩) c (htTreeAddr pos ⟨1, by decide⟩) r0))
      (htTargetF h skSeed pos ⟨1, by decide⟩)) (htGm ⟨1, by decide⟩ + 1) 0
    let w2 := findCtrSteps (fun c => wotsAcceptAns ⟨2, by decide⟩
      (h (reqWotsDigest 2 (htLeafIdx pos ⟨2, by decide⟩) c (htTreeAddr pos ⟨2, by decide⟩) r1))
      (htTargetF h skSeed pos ⟨2, by decide⟩)) (htGm ⟨2, by decide⟩ + 1) 0
    let w3 := findCtrSteps (fun c => wotsAcceptAns ⟨3, by decide⟩
      (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) c (htTreeAddr pos ⟨3, by decide⟩) r2))
      (htTargetF h skSeed pos ⟨3, by decide⟩)) (htGm ⟨3, by decide⟩ + 1) 0
    out.2.2 =
      (do
        let (ls0, r0') ← signHtLayerF h skSeed pos ⟨0, by decide⟩ rBgs
        let (ls1, r1') ← signHtLayerF h skSeed pos ⟨1, by decide⟩ r0'
        let (ls2, r2') ← signHtLayerF h skSeed pos ⟨2, by decide⟩ r1'
        let (ls3, _r3') ← signHtLayerF h skSeed pos ⟨3, by decide⟩ r2'
        pure (mkHtFn ls0 ls1 ls2 (gcClearTop ls3))) ∧
    out.1 ≤ HT_G_DET_BLOCKS + w0 + w1 + w2 + w3 ∧
    out.2.1 =
      (match findWotsCtrF h ⟨0, by decide⟩ (htLeafIdx pos ⟨0, by decide⟩) (htTreeAddr pos ⟨0, by decide⟩) rBgs (htTargetF h skSeed pos ⟨0, by decide⟩) with
       | none => w0
       | some _ =>
         match findWotsCtrF h ⟨1, by decide⟩ (htLeafIdx pos ⟨1, by decide⟩) (htTreeAddr pos ⟨1, by decide⟩) r0 (htTargetF h skSeed pos ⟨1, by decide⟩) with
         | none => w0 + w1
         | some _ =>
           match findWotsCtrF h ⟨2, by decide⟩ (htLeafIdx pos ⟨2, by decide⟩) (htTreeAddr pos ⟨2, by decide⟩) r1 (htTargetF h skSeed pos ⟨2, by decide⟩) with
           | none => w0 + w1 + w2
           | some _ => w0 + w1 + w2 + w3) := by
  have hsum := htGDetBlocks_sum
  have hle_wb : ∀ l : Fin 4, wotsLeafBlocks l ≤ htLayerDetBlocks l := fun l => Nat.le_add_right _ _
  have hsign_root : ∀ (l : Fin 4) (cl : BitVec 256) (ls : HtLayerSig l) (rt : BitVec 256),
      signHtLayerF h skSeed pos l cl = some (ls, rt) → rt = xmssRoot256F h skSeed l (htTreeAddr pos l) := by
    intro l cl ls rt hs; unfold signHtLayerF at hs; dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
    cases hf : findWotsCtrF h l (htLeafIdx pos l) (htTreeAddr pos l) cl (htTargetF h skSeed pos l) with
    | none => rw [hf] at hs; cases hs
    | some c => rw [hf] at hs; cases hs; rfl
  have hsign_isNone : ∀ (l : Fin 4) (cl : BitVec 256),
      signHtLayerF h skSeed pos l cl = none ↔
        findWotsCtrF h l (htLeafIdx pos l) (htTreeAddr pos l) cl (htTargetF h skSeed pos l) = none := by
    intro l cl; unfold signHtLayerF; dsimp only [Bind.bind, Option.bind, Pure.pure]
    cases findWotsCtrF h l (htLeafIdx pos l) (htTreeAddr pos l) cl (htTargetF h skSeed pos l) <;> simp
  dsimp only
  change (evalWithAnswerFn h (htSignIdealG skSeed tbl pos rBgs)).2.2 =
      (do
        let (ls0, r0') ← signHtLayerF h skSeed pos (0 : Fin 4) rBgs
        let (ls1, r1') ← signHtLayerF h skSeed pos (1 : Fin 4) r0'
        let (ls2, r2') ← signHtLayerF h skSeed pos (2 : Fin 4) r1'
        let (ls3, _r3') ← signHtLayerF h skSeed pos (3 : Fin 4) r2'
        pure (mkHtFn ls0 ls1 ls2 (gcClearTop ls3))) ∧
    (evalWithAnswerFn h (htSignIdealG skSeed tbl pos rBgs)).1 ≤ HT_G_DET_BLOCKS +
      findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4)
        (h (reqWotsDigest (0 : Fin 4).val (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs))
        (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0 +
      findCtrSteps (fun c => wotsAcceptAns (1 : Fin 4)
        (h (reqWotsDigest (1 : Fin 4).val (htLeafIdx pos (1 : Fin 4)) c (htTreeAddr pos (1 : Fin 4))
          (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4)))))
        (htTargetF h skSeed pos (1 : Fin 4))) (htGm (1 : Fin 4) + 1) 0 +
      findCtrSteps (fun c => wotsAcceptAns (2 : Fin 4)
        (h (reqWotsDigest (2 : Fin 4).val (htLeafIdx pos (2 : Fin 4)) c (htTreeAddr pos (2 : Fin 4))
          (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4)))))
        (htTargetF h skSeed pos (2 : Fin 4))) (htGm (2 : Fin 4) + 1) 0 +
      findCtrSteps (fun c => wotsAcceptAns (3 : Fin 4)
        (h (reqWotsDigest (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) c (htTreeAddr pos (3 : Fin 4))
          (xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4)))))
        (htTargetF h skSeed pos (3 : Fin 4))) (htGm (3 : Fin 4) + 1) 0 ∧
    (evalWithAnswerFn h (htSignIdealG skSeed tbl pos rBgs)).2.1 =
      (match findWotsCtrF h (0 : Fin 4) (htLeafIdx pos (0 : Fin 4)) (htTreeAddr pos (0 : Fin 4)) rBgs (htTargetF h skSeed pos (0 : Fin 4)) with
       | none => findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4)
           (h (reqWotsDigest (0 : Fin 4).val (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs))
           (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0
       | some _ =>
         match findWotsCtrF h (1 : Fin 4) (htLeafIdx pos (1 : Fin 4)) (htTreeAddr pos (1 : Fin 4))
             (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4))) (htTargetF h skSeed pos (1 : Fin 4)) with
         | none => findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4)
             (h (reqWotsDigest (0 : Fin 4).val (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs))
             (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0 +
           findCtrSteps (fun c => wotsAcceptAns (1 : Fin 4)
             (h (reqWotsDigest (1 : Fin 4).val (htLeafIdx pos (1 : Fin 4)) c (htTreeAddr pos (1 : Fin 4))
               (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4)))))
             (htTargetF h skSeed pos (1 : Fin 4))) (htGm (1 : Fin 4) + 1) 0
         | some _ =>
           match findWotsCtrF h (2 : Fin 4) (htLeafIdx pos (2 : Fin 4)) (htTreeAddr pos (2 : Fin 4))
               (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4))) (htTargetF h skSeed pos (2 : Fin 4)) with
           | none => findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4)
               (h (reqWotsDigest (0 : Fin 4).val (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs))
               (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0 +
             findCtrSteps (fun c => wotsAcceptAns (1 : Fin 4)
               (h (reqWotsDigest (1 : Fin 4).val (htLeafIdx pos (1 : Fin 4)) c (htTreeAddr pos (1 : Fin 4))
                 (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4)))))
               (htTargetF h skSeed pos (1 : Fin 4))) (htGm (1 : Fin 4) + 1) 0 +
             findCtrSteps (fun c => wotsAcceptAns (2 : Fin 4)
               (h (reqWotsDigest (2 : Fin 4).val (htLeafIdx pos (2 : Fin 4)) c (htTreeAddr pos (2 : Fin 4))
                 (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4)))))
               (htTargetF h skSeed pos (2 : Fin 4))) (htGm (2 : Fin 4) + 1) 0
           | some _ => findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4)
               (h (reqWotsDigest (0 : Fin 4).val (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs))
               (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0 +
             findCtrSteps (fun c => wotsAcceptAns (1 : Fin 4)
               (h (reqWotsDigest (1 : Fin 4).val (htLeafIdx pos (1 : Fin 4)) c (htTreeAddr pos (1 : Fin 4))
                 (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4)))))
               (htTargetF h skSeed pos (1 : Fin 4))) (htGm (1 : Fin 4) + 1) 0 +
             findCtrSteps (fun c => wotsAcceptAns (2 : Fin 4)
               (h (reqWotsDigest (2 : Fin 4).val (htLeafIdx pos (2 : Fin 4)) c (htTreeAddr pos (2 : Fin 4))
                 (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4)))))
               (htTargetF h skSeed pos (2 : Fin 4))) (htGm (2 : Fin 4) + 1) 0 +
             findCtrSteps (fun c => wotsAcceptAns (3 : Fin 4)
               (h (reqWotsDigest (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) c (htTreeAddr pos (3 : Fin 4))
                 (xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4)))))
               (htTargetF h skSeed pos (3 : Fin 4))) (htGm (3 : Fin 4) + 1) 0)
  have hdo : ∀ (m0 : Option (HtLayerSig (0 : Fin 4) × BitVec 256))
      (f1 : BitVec 256 → Option (HtLayerSig (1 : Fin 4) × BitVec 256))
      (f2 : BitVec 256 → Option (HtLayerSig (2 : Fin 4) × BitVec 256))
      (f3 : BitVec 256 → Option (HtLayerSig (3 : Fin 4) × BitVec 256)),
      (do let (ls0, r0') ← m0; let (ls1, r1') ← f1 r0'; let (ls2, r2') ← f2 r1'; let (ls3, _) ← f3 r2';
          pure (mkHtFn ls0 ls1 ls2 (gcClearTop ls3))) =
      (match m0 with
       | none => none
       | some (ls0, r0') =>
         match f1 r0' with
         | none => none
         | some (ls1, r1') =>
           match f2 r1' with
           | none => none
           | some (ls2, r2') =>
             match f3 r2' with
             | none => none
             | some (ls3, _) => some (mkHtFn ls0 ls1 ls2 (gcClearTop ls3))) := by
    intro m0 f1 f2 f3
    cases m0 with
    | none => rfl
    | some p0 =>
      rcases p0 with ⟨ls0, r0⟩; dsimp only [Bind.bind, Option.bind]
      cases f1 r0 with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨ls1, r1⟩; dsimp only [Bind.bind, Option.bind]
        cases f2 r1 with
        | none => rfl
        | some p2 =>
          rcases p2 with ⟨ls2, r2⟩; dsimp only [Bind.bind, Option.bind]
          cases f3 r2 with
          | none => rfl
          | some p3 => rcases p3 with ⟨ls3, r3⟩; rfl
  rw [hdo, htSignIdealG_eq, evalWithAnswerFn_bind]
  obtain ⟨h0_gr, h0_res, h0_blk⟩ := evalWithAnswerFn_htSignLayerIdeal h skSeed pos (0 : Fin 4) rBgs
  rw [h0_res]
  cases hs0 : signHtLayerF h skSeed pos (0 : Fin 4) rBgs with
  | none =>
    rw [hs0] at h0_blk
    have hfn0 := (hsign_isNone (0 : Fin 4) rBgs).mp hs0
    refine ⟨?_, ?_, ?_⟩
    · simp only [evalWithAnswerFn_pure]
    · simp only [evalWithAnswerFn_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h0_blk ⊢
      have := hle_wb (0 : Fin 4); omega
    · simp only [evalWithAnswerFn_pure, hfn0, h0_gr]
  | some p0 =>
    rcases p0 with ⟨ls0, r0'⟩
    have hr0_eq : r0' = xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4)) :=
      hsign_root (0 : Fin 4) rBgs ls0 r0' hs0
    have hfn0 : findWotsCtrF h (0 : Fin 4) (htLeafIdx pos (0 : Fin 4)) (htTreeAddr pos (0 : Fin 4)) rBgs
        (htTargetF h skSeed pos (0 : Fin 4)) ≠ none := fun hn => by
      have := (hsign_isNone (0 : Fin 4) rBgs).mpr hn; rw [hs0] at this; cases this
    cases hfc0 : findWotsCtrF h (0 : Fin 4) (htLeafIdx pos (0 : Fin 4)) (htTreeAddr pos (0 : Fin 4)) rBgs
        (htTargetF h skSeed pos (0 : Fin 4)) with
    | none => exact absurd hfc0 hfn0
    | some c0 =>
      subst hr0_eq
      rw [hs0] at h0_blk
      simp only [Option.isSome_some, ↓reduceIte] at h0_blk
      dsimp only; rw [evalWithAnswerFn_bind]
      obtain ⟨h1_gr, h1_res, h1_blk⟩ := evalWithAnswerFn_htSignLayerIdeal h skSeed pos (1 : Fin 4) _
      rw [h1_res]
      cases hs1 : signHtLayerF h skSeed pos (1 : Fin 4) _ with
      | none =>
        rw [hs1] at h1_blk
        have hfn1 := (hsign_isNone (1 : Fin 4) _).mp hs1
        refine ⟨?_, ?_, ?_⟩
        · simp only [evalWithAnswerFn_pure]
        · simp only [evalWithAnswerFn_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1_blk ⊢
          have := hle_wb (1 : Fin 4); omega
        · simp only [evalWithAnswerFn_pure, hfn1, h0_gr, h1_gr]
      | some p1 =>
        rcases p1 with ⟨ls1, r1'⟩
        have hr1_eq : r1' = xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4)) :=
          hsign_root (1 : Fin 4) _ ls1 r1' hs1
        have hfn1 : findWotsCtrF h (1 : Fin 4) (htLeafIdx pos (1 : Fin 4)) (htTreeAddr pos (1 : Fin 4)) _
            (htTargetF h skSeed pos (1 : Fin 4)) ≠ none := fun hn => by
          have := (hsign_isNone (1 : Fin 4) _).mpr hn; rw [hs1] at this; cases this
        cases hfc1 : findWotsCtrF h (1 : Fin 4) (htLeafIdx pos (1 : Fin 4)) (htTreeAddr pos (1 : Fin 4)) _
            (htTargetF h skSeed pos (1 : Fin 4)) with
        | none => exact absurd hfc1 hfn1
        | some c1 =>
          subst hr1_eq
          rw [hs1] at h1_blk
          simp only [Option.isSome_some, ↓reduceIte] at h1_blk
          dsimp only; rw [evalWithAnswerFn_bind]
          obtain ⟨h2_gr, h2_res, h2_blk⟩ := evalWithAnswerFn_htSignLayerIdeal h skSeed pos (2 : Fin 4) _
          rw [h2_res]
          cases hs2 : signHtLayerF h skSeed pos (2 : Fin 4) _ with
          | none =>
            rw [hs2] at h2_blk
            have hfn2 := (hsign_isNone (2 : Fin 4) _).mp hs2
            refine ⟨?_, ?_, ?_⟩
            · simp only [evalWithAnswerFn_pure]
            · simp only [evalWithAnswerFn_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h2_blk ⊢
              have := hle_wb (2 : Fin 4); omega
            · simp only [evalWithAnswerFn_pure, hfn2, h0_gr, h1_gr, h2_gr]
          | some p2 =>
            rcases p2 with ⟨ls2, r2'⟩
            have hr2_eq : r2' = xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4)) :=
              hsign_root (2 : Fin 4) _ ls2 r2' hs2
            have hfn2 : findWotsCtrF h (2 : Fin 4) (htLeafIdx pos (2 : Fin 4)) (htTreeAddr pos (2 : Fin 4)) _
                (htTargetF h skSeed pos (2 : Fin 4)) ≠ none := fun hn => by
              have := (hsign_isNone (2 : Fin 4) _).mpr hn; rw [hs2] at this; cases this
            cases hfc2 : findWotsCtrF h (2 : Fin 4) (htLeafIdx pos (2 : Fin 4)) (htTreeAddr pos (2 : Fin 4)) _
                (htTargetF h skSeed pos (2 : Fin 4)) with
            | none => exact absurd hfc2 hfn2
            | some c2 =>
              subst hr2_eq
              rw [hs2] at h2_blk
              simp only [Option.isSome_some, ↓reduceIte] at h2_blk
              dsimp only; rw [evalWithAnswerFn_bind]
              obtain ⟨h3_gr, h3_res, h3_blk⟩ := evalWithAnswerFn_htSignL3Ideal h skSeed tbl htbl pos hpos _
              rw [h3_res]
              cases hs3 : signHtLayerF h skSeed pos (3 : Fin 4) _ with
              | none =>
                rw [hs3] at h3_blk
                refine ⟨?_, ?_, ?_⟩
                · simp only [evalWithAnswerFn_pure, Option.map_none]
                · simp only [evalWithAnswerFn_pure, Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h3_blk ⊢
                  omega
                · simp only [evalWithAnswerFn_pure, Option.map_none, h0_gr, h1_gr, h2_gr, h3_gr]
              | some p3 =>
                rcases p3 with ⟨ls3, r3'⟩
                rw [hs3] at h3_blk
                refine ⟨?_, ?_, ?_⟩
                · simp only [evalWithAnswerFn_pure, Option.map_some]
                · simp only [evalWithAnswerFn_pure, Option.map_some, Option.isSome_some, ↓reduceIte] at h3_blk ⊢
                  omega
                · simp only [evalWithAnswerFn_pure, Option.map_some, h0_gr, h1_gr, h2_gr, h3_gr]

theorem htSignG_spec (skSeed : Node) (tbl : Nat → Nat → NodeM) (pos : Nat) (hpos : pos < BGS_POS) (rBgs : BitVec 256)
    (s : MachineState)
    (hpc : s.pc = SG_HS_BASE)
    (hsp : s.getReg .x2 = DATA_BASE)
    (hpos_mem : s.getMem ADDR_POS = BitVec.ofNat 64 pos)
    (hclaim : ClaimInMem s rBgs)
    (hsk : SkSeedInMem s skSeed)
    (hro : RodataAt s) (hdense : F5d.DenseAt s) (htbl : TblAt s tbl) :
    SimRun signImage s
      (htSignIdealG skSeed tbl pos rBgs)
      HT_SIGN_MAX_STEPS
      (fun t out c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x2 = DATA_BASE ∧
        t.getReg .x10 = (if out.2.2.isSome then 0#64 else 1#64) ∧
        c.blocks = out.1 ∧
        out.2.1 ≤ c.calls ∧
        c.steps ≤ HT_SIGN_MAX_STEPS ∧
        c.cycles ≤ HT_SIGN_MAX_CYCLES ∧
        RegsPreserved htSignClob s t ∧
        MemEqOutside htSignMemRanges s t ∧
        (∀ htFn, out.2.2 = some htFn →
          (∀ l ch, NarrNodeC t (htWotsBase l + ch.val) ((htFn l).wots ch)) ∧
          (∀ l j, NarrNodeM t (htAuthBase l + j.val) ((htFn l).auth j)) ∧
          (∀ l, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (htFn l).ctr.toNat) ∧
          (∀ l, (htFn l).ctr.toNat < htCtrCap l))) := by
  -- 1. Prologue `[0..14]` (`sp = DATA_BASE -> HS_SP_FRAME`, save `ra, s0..s11`, `s0 = 0`)
  have hstProl := symRun_reloc hsSymProl hsIndepProl (hsSub 0 15 hsBlkProl rfl (by decide)) s hpc
    (by simp only [Result.obligs, hsSymProl.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero]; decide)
  set s0 := hsSymProl.res.st.toState s (hsSymProl.res.pc.eval s + (SG_HS_BASE - 0x1000#64)) with hs0
  have hs0_pc : s0.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 15) := by rw [hs0, SymState.toState_pc]; simp only [hsSymProl.res, E.eval]; decide
  have hs0_sp : s0.getReg .x2 = HS_SP_FRAME := by rw [hs0, SymState.toState_getReg]; simp [hsSymProl.res, RegFile.get, E.eval, BinOp.eval, hsp, DATA_BASE, HS_SP_FRAME]
  have hs0_8 : s0.getReg .x8 = 0#64 := by rw [hs0, SymState.toState_getReg]; simp [hsSymProl.res, RegFile.get, E.eval]
  have hregProl : RegsPreserved [.x2, .x8] s s0 := SymState.regsPreserved (by decide) s _
  have hmemProl : MemEqOutside [(HS_SP_FRAME.toNat, DATA_BASE.toNat)] s s0 := by
    rw [hs0]; apply SymState.memEqOutside s _
    intro kv hkv a ha; have h0 := ha (HS_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    simp only [hsSymProl.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero] at heq; subst heq; simp [HS_SP_FRAME, DATA_BASE] at h0)
  have hsaved0 : ∀ (off : Nat) (reg : Reg),
      (off = 0 ∧ reg = .x1) ∨ (off = 8 ∧ reg = .x8) ∨ (off = 16 ∧ reg = .x9) ∨ (off = 24 ∧ reg = .x18) ∨
      (off = 32 ∧ reg = .x19) ∨ (off = 40 ∧ reg = .x20) ∨ (off = 48 ∧ reg = .x21) ∨ (off = 56 ∧ reg = .x22) ∨
      (off = 64 ∧ reg = .x23) ∨ (off = 72 ∧ reg = .x24) ∨ (off = 80 ∧ reg = .x25) ∨ (off = 88 ∧ reg = .x26) ∨
      (off = 96 ∧ reg = .x27) →
      s0.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = s.getReg reg := by
    intro off reg h; rw [hs0, SymState.toState_getMem]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [hsSymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE, HS_SP_FRAME]
  -- Epilogue helper from `[181]` (`s_ep.getReg .x2 = HS_SP_FRAME`, `s_ep.getMem (HS_SP_FRAME + off) = s0.getMem ...`)
  have hepFrom : ∀ (u : MachineState),
      u.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 181) →
      u.getReg .x2 = HS_SP_FRAME →
      (∀ off : Nat, off ≤ 96 → u.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = s0.getMem (HS_SP_FRAME + BitVec.ofNat 64 off)) →
      RegsPreserved (.x8 :: hsLayerClob) s0 u →
      ∃ t, Steps signImage u 15 15 t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x2 = DATA_BASE ∧
        t.getReg .x10 = u.getReg .x10 ∧
        RegsPreserved htSignClob s t ∧
        (∀ a, t.getMem a = u.getMem a) := fun u hupc husp husav hureg => by
    have hstEp := symRun_reloc hsSymEp hsIndepEp (hsSub 181 14 hsBlkEp rfl (by decide)) u hupc
      (by simp only [Result.obligs, hsSymEp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, husp, BitVec.add_zero]; decide)
    set u1 := hsSymEp.res.st.toState u (hsSymEp.res.pc.eval u + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 181)) - 0x1000#64)) with hu1
    have hu1_pc : u1.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 195) := by rw [hu1, SymState.toState_pc]; simp only [hsSymEp.res, E.eval]; decide
    have hregEp : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] u u1 :=
      SymState.regsPreserved (by decide) u _
    have hmemEp : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil hsMemNilEp u _
    have hstR := Steps.of_ret codeAt_SG_ht_sign 195 rfl u1 hu1_pc
    set t := u1.setPC (u1.getReg .x1 &&& ~~~1#64) with ht
    have hgetSav : ∀ (off : Nat) (reg : Reg), off ≤ 96 →
        ((off = 0 ∧ reg = .x1) ∨ (off = 8 ∧ reg = .x8) ∨ (off = 16 ∧ reg = .x9) ∨ (off = 24 ∧ reg = .x18) ∨
         (off = 32 ∧ reg = .x19) ∨ (off = 40 ∧ reg = .x20) ∨ (off = 48 ∧ reg = .x21) ∨ (off = 56 ∧ reg = .x22) ∨
         (off = 64 ∧ reg = .x23) ∨ (off = 72 ∧ reg = .x24) ∨ (off = 80 ∧ reg = .x25) ∨ (off = 88 ∧ reg = .x26) ∨
         (off = 96 ∧ reg = .x27)) →
        u.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = s.getReg reg := fun off reg hoff hc =>
      (husav off hoff).trans (hsaved0 off reg hc)
    have hu1_1 : u1.getReg .x1 = s.getReg .x1 := by
      rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp, BitVec.add_zero]
      have h0 := hgetSav 0 .x1 (by decide) (Or.inl ⟨rfl, rfl⟩); simpa using h0
    refine ⟨t, Steps.of_eq (hstEp.trans hstR) (by simp [hsSymEp.res]) (by simp [hsSymEp.res]),
      by change u1.getReg .x1 &&& ~~~1#64 = _; rw [hu1_1],
      by rw [ht, MachineState.getReg_setPC, hu1, SymState.toState_getReg]; simp [hsSymEp.res, RegFile.get, E.eval, BinOp.eval, husp, HS_SP_FRAME, DATA_BASE],
      by rw [ht, MachineState.getReg_setPC, hregEp .x10 (by decide)],
      ?_, fun a => by rw [ht, MachineState.getMem_setPC, hmemEp]⟩
    intro reg hreg; rw [ht, MachineState.getReg_setPC]
    by_cases h1 : reg = .x1; · subst h1; exact hu1_1
    by_cases h2 : reg = .x2; · subst h2; rw [hu1, SymState.toState_getReg]; simp [hsSymEp.res, RegFile.get, E.eval, BinOp.eval, husp, HS_SP_FRAME, DATA_BASE, hsp]
    by_cases h8 : reg = .x8; · subst h8; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 8 .x8 (by decide) (by simp)
    by_cases h9 : reg = .x9; · subst h9; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 16 .x9 (by decide) (by simp)
    by_cases h18 : reg = .x18; · subst h18; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 24 .x18 (by decide) (by simp)
    by_cases h19 : reg = .x19; · subst h19; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 32 .x19 (by decide) (by simp)
    by_cases h20 : reg = .x20; · subst h20; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 40 .x20 (by decide) (by simp)
    by_cases h21 : reg = .x21; · subst h21; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 48 .x21 (by decide) (by simp)
    by_cases h22 : reg = .x22; · subst h22; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 56 .x22 (by decide) (by simp)
    by_cases h23 : reg = .x23; · subst h23; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 64 .x23 (by decide) (by simp)
    by_cases h24 : reg = .x24; · subst h24; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 72 .x24 (by decide) (by simp)
    by_cases h25 : reg = .x25; · subst h25; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 80 .x25 (by decide) (by simp)
    by_cases h26 : reg = .x26; · subst h26; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 88 .x26 (by decide) (by simp)
    by_cases h27 : reg = .x27; · subst h27; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 96 .x27 (by decide) (by simp)
    have hnot : reg ∉ (.x1 :: .x2 :: .x8 :: hsLayerClob) := by
      intro hm; simp only [hsLayerClob, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact h1 rfl | exact h2 rfl | exact h8 rfl | exact h9 rfl | exact h18 rfl | exact h19 rfl | exact h20 rfl | exact h21 rfl | exact h22 rfl | exact h23 rfl | exact h24 rfl | exact h25 rfl | exact h26 rfl | exact h27 rfl | exact hreg (by decide)
    rw [hregEp reg (fun hm => hnot (reg_mem_of_subset rfl hm)),
      hureg reg (fun hm => hnot (reg_mem_of_subset rfl hm)),
      hregProl reg (fun hm => hnot (reg_mem_of_subset rfl hm))]
  -- Helper: `[177..179]` layer increment for `l < 2` -> `[15]` with `s0 = l + 1` (loop bound is 3 since gc-F5)
  have hnextLayer : ∀ (u : MachineState) (l : Fin 4), l.val < 2 →
      u.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 177) → u.getReg .x8 = BitVec.ofNat 64 l.val →
      ∃ v, Steps signImage u 3 3 v ∧ v.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 15) ∧
        v.getReg .x8 = BitVec.ofNat 64 (l.val + 1) ∧ RegsPreserved [.x5, .x8] u v ∧ (∀ a, v.getMem a = u.getMem a) :=
    fun u l hlt hupc hu8 => by
      have hst := symRun_reloc hsSymLNext hsIndepLNext (hsSub 177 3 hsBlkLNext rfl (by decide)) u hupc
        (by simp [Result.obligs, hsSymLNext.res, Oblig.all])
      set v := hsSymLNext.res.st.toState u (hsSymLNext.res.pc.eval u + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 177)) - 0x1000#64)) with hv
      refine ⟨v, Steps.of_eq hst (by simp [hsSymLNext.res]) (by simp [hsSymLNext.res]),
        by rw [hv, SymState.toState_pc]; simp only [hsSymLNext.res, E.eval, BinOp.eval, CmpOp.eval, hu8]; fin_cases l <;> (simp at hlt; try omega) <;> decide,
        by rw [hv, SymState.toState_getReg]; simp only [hsSymLNext.res, RegFile.get, E.eval, BinOp.eval, hu8]; rw [bv_ofNat_add],
        SymState.regsPreserved (by decide) u _, SymState.memEq_of_nil hsMemNilLNext u _⟩
  -- Helper: `[177..179]` loop exit after layer 2 (`s0 = 2 -> 3`, `bltu 3 3` false) -> `[180]`
  have hexitLoop : ∀ (u : MachineState),
      u.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 177) → u.getReg .x8 = BitVec.ofNat 64 2 →
      ∃ v, Steps signImage u 3 3 v ∧ v.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 180) ∧
        v.getReg .x8 = 3#64 ∧ RegsPreserved [.x5, .x8] u v ∧ (∀ a, v.getMem a = u.getMem a) :=
    fun u hupc hu8 => by
      have hst := symRun_reloc hsSymLNext hsIndepLNext (hsSub 177 3 hsBlkLNext rfl (by decide)) u hupc
        (by simp [Result.obligs, hsSymLNext.res, Oblig.all])
      set v := hsSymLNext.res.st.toState u (hsSymLNext.res.pc.eval u + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 177)) - 0x1000#64)) with hv
      refine ⟨v, Steps.of_eq hst (by simp [hsSymLNext.res]) (by simp [hsSymLNext.res]),
        by rw [hv, SymState.toState_pc]; simp only [hsSymLNext.res, E.eval, BinOp.eval, CmpOp.eval, hu8]; decide,
        by rw [hv, SymState.toState_getReg]; simp only [hsSymLNext.res, RegFile.get, E.eval, BinOp.eval, hu8]; decide,
        SymState.regsPreserved (by decide) u _, SymState.memEq_of_nil hsMemNilLNext u _⟩
  -- Saved-frame preservation helper across `hsLayerMemRanges l`
  have hsavPres : ∀ (u v : MachineState) (l : Fin 4), MemEqOutside (hsLayerMemRanges l) u v →
      ∀ off : Nat, off ≤ 96 → v.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = u.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) :=
    fun u v l hm off hoff => hm _ (fun rng hrng => by
      have h2 := (hsLayerMemRanges_disj_base l rng hrng).2.1
      right; simp only [HS_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat] at h2 ⊢; omega)
  have hpos0 : s0.getMem ADDR_POS = BitVec.ofNat 64 pos := by
    rw [hmemProl _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hpos_mem]
  have hclaim0 : ClaimInMem s0 rBgs :=
    have hc : ∀ off : Nat, off < 32 → s0.getMem (ADDR_CLAIM + BitVec.ofNat 64 off) = s.getMem (ADDR_CLAIM + BitVec.ofNat 64 off) := fun off hoff =>
      hmemProl _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; left
        simp only [ADDR_CLAIM, HS_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    ⟨(hc 0 (by decide)).trans hclaim.1, (hc 8 (by decide)).trans hclaim.2.1,
     (hc 16 (by decide)).trans hclaim.2.2.1, (hc 24 (by decide)).trans hclaim.2.2.2⟩
  have hsk0 : SkSeedInMem s0 skSeed := hsk.of_memEqOutside hmemProl (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hro0 : RodataAt s0 := hro.of_memEqOutside hmemProl (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hdense0 : F5d.DenseAt s0 := hdense.of_memEq hmemProl (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hL0 := ht_layer_spec skSeed pos hpos (0 : Fin 4) rBgs s0 hs0_pc hs0_sp hs0_8 hpos0 hclaim0 hsk0 hro0 hdense0
  have hsteps_lim := ht_layers_steps_le
  have hcycles_lim := ht_layers_cycles_le
  have hL3le : L3_MAX_STEPS ≤ hsLayerMaxSteps (3 : Fin 4) := by decide
  have hL3cle : L3_MAX_CYCLES ≤ hsLayerMaxCycles (3 : Fin 4) := by decide
  rw [htSignIdealG_eq]
  have hstep : SimRun signImage s
      (htSignLayerIdeal skSeed pos (0 : Fin 4) rBgs >>= fun o0 =>
      match o0.2.2 with
      | none => pure (o0.1, o0.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
      | some (ls0, r0) =>
        htSignLayerIdeal skSeed pos (1 : Fin 4) r0 >>= fun o1 =>
        match o1.2.2 with
        | none => pure (o0.1 + o1.1, o0.2.1 + o1.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
        | some (ls1, r1) =>
          htSignLayerIdeal skSeed pos (2 : Fin 4) r1 >>= fun o2 =>
          match o2.2.2 with
          | none => pure (o0.1 + o1.1 + o2.1, o0.2.1 + o1.2.1 + o2.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
          | some (ls2, r2) =>
            htSignL3Ideal skSeed tbl pos r2 >>= fun o3 =>
            match o3.2.2 with
            | none => pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
            | some ls3 =>
              pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, some (mkHtFn ls0 ls1 ls2 ls3)))
      ((hsSymProl.res.steps + hsLayerMaxSteps (0 : Fin 4)) +
        (3 + hsLayerMaxSteps (1 : Fin 4) + (3 + hsLayerMaxSteps (2 : Fin 4) + (4 + hsLayerMaxSteps (3 : Fin 4) + 25))))
      (fun t out c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x2 = DATA_BASE ∧
        t.getReg .x10 = (if out.2.2.isSome then 0#64 else 1#64) ∧
        c.blocks = out.1 ∧
        out.2.1 ≤ c.calls ∧
        c.steps ≤ HT_SIGN_MAX_STEPS ∧
        c.cycles ≤ HT_SIGN_MAX_CYCLES ∧
        RegsPreserved htSignClob s t ∧
        MemEqOutside htSignMemRanges s t ∧
        (∀ htFn, out.2.2 = some htFn →
          (∀ l ch, NarrNodeC t (htWotsBase l + ch.val) ((htFn l).wots ch)) ∧
          (∀ l j, NarrNodeM t (htAuthBase l + j.val) ((htFn l).auth j)) ∧
          (∀ l, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (htFn l).ctr.toNat) ∧
          (∀ l, (htFn l).ctr.toNat < htCtrCap l))) :=
    SimRun.bind_flat (SimRun.steps_then hstProl hL0)
      (m₂ := 3 + hsLayerMaxSteps (1 : Fin 4) + (3 + hsLayerMaxSteps (2 : Fin 4) + (4 + hsLayerMaxSteps (3 : Fin 4) + 25)))
      (fun s1 o0 c0 hP0 _ => by
        obtain ⟨c0', ⟨hs1_sp, hs1_8, hc0_blk, hc0_cal, hc0_st, hc0_cyc, hreg01, hmem01, h0m⟩, _, hc0_eq⟩ := hP0
        have hreg01' : RegsPreserved (.x8 :: hsLayerClob) s0 s1 := fun r hr => hreg01 r (fun hm => hr (List.mem_cons_of_mem _ hm))
        have hsav1 : ∀ off ≤ 96, s1.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = s0.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) :=
          hsavPres s0 s1 (0 : Fin 4) hmem01
        cases ho0 : o0.2.2 with
        | none =>
          rw [ho0] at h0m
          obtain ⟨t, hstE, ht_pc, ht_sp, ht_10, hregE, hmemE⟩ := hepFrom s1 h0m.1 hs1_sp hsav1 hreg01'
          refine (SimRun.of_steps_val (o0.1, o0.2.1, (none : Option ((l : Fin 4) → HtLayerSig l))) hstE).conseq (by omega) ?_
          rintro t' out' cE ⟨rfl, rfl, rfl⟩ _
          rw [hc0_eq]; simp only [ExecCost.add, hsSymProl.res, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hc0_st hc0_cyc ⊢
          exact ⟨ht_pc, ht_sp, ht_10.trans h0m.2, by omega, by omega, by omega, by omega, hregE,
            fun a ha => (hmemE a).trans ((hmem01 a (hsLayerMemRanges_sub (0 : Fin 4) a ha)).trans
              (hmemProl a (fun rng hrng => by
                simp only [List.mem_singleton] at hrng; subst hrng
                have hS := ha (WL_SP_FRAME.toNat, DATA_BASE.toNat) (by unfold htSignMemRanges; simp)
                simp only [WL_SP_FRAME, HS_SP_FRAME, DATA_BASE, BitVec.toNat_ofNat] at hS ⊢; omega))),
            fun _ h => by cases h⟩
        | some p0 =>
          rcases p0 with ⟨ls0, r0⟩; rw [ho0] at h0m
          obtain ⟨hs1_pc, hs1_w0, hs1_a0, hs1_c0, hc0_lt, hs1_cl⟩ := h0m
          obtain ⟨s1n, hstN0, hs1n_pc, hs1n_8, hregN0, hmemN0⟩ := hnextLayer s1 (0 : Fin 4) (by decide) hs1_pc hs1_8
          have hpos1 : s1n.getMem ADDR_POS = BitVec.ofNat 64 pos := by
            rw [hmemN0, hmem01 _ (fun rng hrng => (hsLayerMemRanges_disj_base (0 : Fin 4) rng hrng).2.2), hpos0]
          have hsk1 : SkSeedInMem s1n skSeed :=
            (hsk0.of_memEqOutside hmem01 (fun rng hrng => (hsLayerMemRanges_disj_base (0 : Fin 4) rng hrng).1)).of_memEqOutside
              (ranges := []) (fun a _ => hmemN0 a) (fun _ h => by cases h)
          have hro1 : RodataAt s1n :=
            (hro0.of_memEqOutside hmem01 (fun rng hrng => le_trans (hsLayerMemRanges_disj_base (0 : Fin 4) rng hrng).2.1 (by decide))).of_getMem_eq fun a _ => hmemN0 a
          have hdense1 : F5d.DenseAt s1n :=
            (hdense0.of_memEq hmem01 (hsLayerMemRanges_dense (0 : Fin 4))).of_getMem_eq fun a _ _ => hmemN0 a
          have hL1 := ht_layer_spec skSeed pos hpos (1 : Fin 4) r0 s1n hs1n_pc ((hregN0 .x2 (by decide)).trans hs1_sp) hs1n_8
            hpos1 ⟨(hmemN0 _).trans hs1_cl.1, (hmemN0 _).trans hs1_cl.2.1, (hmemN0 _).trans hs1_cl.2.2.1, (hmemN0 _).trans hs1_cl.2.2.2⟩ hsk1 hro1 hdense1
          exact SimRun.bind_flat (SimRun.steps_then hstN0 hL1)
            (m₂ := 3 + hsLayerMaxSteps (2 : Fin 4) + (4 + hsLayerMaxSteps (3 : Fin 4) + 25))
            (fun s2 o1 c1 hP1 _ => by
              obtain ⟨c1', ⟨hs2_sp, hs2_8, hc1_blk, hc1_cal, hc1_st, hc1_cyc, hreg12, hmem12, h1m⟩, _, hc1_eq⟩ := hP1
              have hreg02 : RegsPreserved (.x8 :: hsLayerClob) s0 s2 := fun r hr => by
                rw [hreg12 r (fun hm => hr (List.mem_cons_of_mem _ hm)),
                  hregN0 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg01' r hr]
              have hsav2 : ∀ off ≤ 96, s2.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = s0.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff =>
                (hsavPres s1n s2 (1 : Fin 4) hmem12 off hoff).trans ((hmemN0 _).trans (hsav1 off hoff))
              have hmem02 : MemEqOutside htSignMemRanges s s2 := fun a ha =>
                (hmem12 a (hsLayerMemRanges_sub (1 : Fin 4) a ha)).trans ((hmemN0 a).trans
                  ((hmem01 a (hsLayerMemRanges_sub (0 : Fin 4) a ha)).trans
                    (hmemProl a (fun rng hrng => by
                      simp only [List.mem_singleton] at hrng; subst hrng
                      have hS := ha (WL_SP_FRAME.toNat, DATA_BASE.toNat) (by unfold htSignMemRanges; simp)
                      simp only [WL_SP_FRAME, HS_SP_FRAME, DATA_BASE, BitVec.toNat_ofNat] at hS ⊢; omega))))
              cases ho1 : o1.2.2 with
              | none =>
                rw [ho1] at h1m
                obtain ⟨t, hstE, ht_pc, ht_sp, ht_10, hregE, hmemE⟩ := hepFrom s2 h1m.1 hs2_sp hsav2 hreg02
                refine (SimRun.of_steps_val (o0.1 + o1.1, o0.2.1 + o1.2.1, (none : Option ((l : Fin 4) → HtLayerSig l))) hstE).conseq (by omega) ?_
                rintro t' out' cE ⟨rfl, rfl, rfl⟩ _
                rw [hc0_eq, hc1_eq]; simp only [ExecCost.add, hsSymProl.res, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hc0_st hc0_cyc hc1_st hc1_cyc ⊢
                exact ⟨ht_pc, ht_sp, ht_10.trans h1m.2, by omega, by omega, by omega, by omega, hregE,
                  fun a ha => (hmemE a).trans (hmem02 a ha), fun _ h => by cases h⟩
              | some p1 =>
                rcases p1 with ⟨ls1, r1⟩; rw [ho1] at h1m
                obtain ⟨hs2_pc, hs2_w1, hs2_a1, hs2_c1, hc1_lt, hs2_cl⟩ := h1m
                obtain ⟨s2n, hstN1, hs2n_pc, hs2n_8, hregN1, hmemN1⟩ := hnextLayer s2 (1 : Fin 4) (by decide) hs2_pc hs2_8
                have hpos2 : s2n.getMem ADDR_POS = BitVec.ofNat 64 pos := by
                  rw [hmemN1, hmem12 _ (fun rng hrng => (hsLayerMemRanges_disj_base (1 : Fin 4) rng hrng).2.2), hpos1]
                have hsk2 : SkSeedInMem s2n skSeed :=
                  (hsk1.of_memEqOutside hmem12 (fun rng hrng => (hsLayerMemRanges_disj_base (1 : Fin 4) rng hrng).1)).of_memEqOutside
                    (ranges := []) (fun a _ => hmemN1 a) (fun _ h => by cases h)
                have hro2 : RodataAt s2n :=
                  (hro1.of_memEqOutside hmem12 (fun rng hrng => le_trans (hsLayerMemRanges_disj_base (1 : Fin 4) rng hrng).2.1 (by decide))).of_getMem_eq fun a _ => hmemN1 a
                have hdense2 : F5d.DenseAt s2n :=
                  (hdense1.of_memEq hmem12 (hsLayerMemRanges_dense (1 : Fin 4))).of_getMem_eq fun a _ _ => hmemN1 a
                have hL2 := ht_layer_spec skSeed pos hpos (2 : Fin 4) r1 s2n hs2n_pc ((hregN1 .x2 (by decide)).trans hs2_sp) hs2n_8
                  hpos2 ⟨(hmemN1 _).trans hs2_cl.1, (hmemN1 _).trans hs2_cl.2.1, (hmemN1 _).trans hs2_cl.2.2.1, (hmemN1 _).trans hs2_cl.2.2.2⟩ hsk2 hro2 hdense2
                exact SimRun.bind_flat (SimRun.steps_then hstN1 hL2)
                  (m₂ := 4 + hsLayerMaxSteps (3 : Fin 4) + 25)
                  (fun s3 o2 c2 hP2 _ => by
                    obtain ⟨c2', ⟨hs3_sp, hs3_8, hc2_blk, hc2_cal, hc2_st, hc2_cyc, hreg23, hmem23, h2m⟩, _, hc2_eq⟩ := hP2
                    have hreg03 : RegsPreserved (.x8 :: hsLayerClob) s0 s3 := fun r hr => by
                      rw [hreg23 r (fun hm => hr (List.mem_cons_of_mem _ hm)),
                        hregN1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg02 r hr]
                    have hsav3 : ∀ off ≤ 96, s3.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = s0.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff =>
                      (hsavPres s2n s3 (2 : Fin 4) hmem23 off hoff).trans ((hmemN1 _).trans (hsav2 off hoff))
                    have hmem03 : MemEqOutside htSignMemRanges s s3 := fun a ha =>
                      (hmem23 a (hsLayerMemRanges_sub (2 : Fin 4) a ha)).trans ((hmemN1 a).trans (hmem02 a ha))
                    cases ho2 : o2.2.2 with
                    | none =>
                      rw [ho2] at h2m
                      obtain ⟨t, hstE, ht_pc, ht_sp, ht_10, hregE, hmemE⟩ := hepFrom s3 h2m.1 hs3_sp hsav3 hreg03
                      refine (SimRun.of_steps_val (o0.1 + o1.1 + o2.1, o0.2.1 + o1.2.1 + o2.2.1, (none : Option ((l : Fin 4) → HtLayerSig l))) hstE).conseq (by omega) ?_
                      rintro t' out' cE ⟨rfl, rfl, rfl⟩ _
                      rw [hc0_eq, hc1_eq, hc2_eq]; simp only [ExecCost.add, hsSymProl.res, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hc0_st hc0_cyc hc1_st hc1_cyc hc2_st hc2_cyc ⊢
                      exact ⟨ht_pc, ht_sp, ht_10.trans h2m.2, by omega, by omega, by omega, by omega, hregE,
                        fun a ha => (hmemE a).trans (hmem03 a ha), fun _ h => by cases h⟩
                    | some p2 =>
                      rcases p2 with ⟨ls2, r2⟩; rw [ho2] at h2m
                      obtain ⟨hs3_pc, hs3_w2, hs3_a2, hs3_c2, hc2_lt, hs3_cl⟩ := h2m
                      -- `[177..179]` loop exit (bound 3) + `[180]` `jal ra, gc_l3`
                      obtain ⟨s3n, hstX, hs3n_pc, hs3n_8, hregX, hmemX⟩ := hexitLoop s3 hs3_pc hs3_8
                      have hfj : fetch signImage s3n = some (.base (.JAL .x1 316#21)) := by
                        rw [CodeAt.fetch_at codeAt_SG_ht_sign 180 0x13c000ef#32 rfl _ hs3n_pc]; rfl
                      have hstJ := Steps.of_jal_ra hfj
                      set s3j := (s3n.setReg .x1 (s3n.pc + 4#64)).setPC (s3n.pc + signExtend21 316#21) with hs3j
                      have hs3j_pc : s3j.pc = SG_PC_gc_l3 := by
                        change s3n.pc + signExtend21 316#21 = _; rw [hs3n_pc]; decide
                      have hmemJ : ∀ a, s3j.getMem a = s3n.getMem a := fun a => jal_getMem _ _ _ a
                      have hmem3j : ∀ a, s3j.getMem a = s3.getMem a := fun a => (hmemJ a).trans (hmemX a)
                      have hpos3 : s3j.getMem ADDR_POS = BitVec.ofNat 64 pos := by
                        rw [hmem3j, hmem23 _ (fun rng hrng => (hsLayerMemRanges_disj_base (2 : Fin 4) rng hrng).2.2), hpos2]
                      have hsk3 : SkSeedInMem s3j skSeed :=
                        (hsk2.of_memEqOutside hmem23 (fun rng hrng => (hsLayerMemRanges_disj_base (2 : Fin 4) rng hrng).1)).of_memEqOutside
                          (ranges := []) (fun a _ => hmem3j a) (fun _ h => by cases h)
                      have hro3 : RodataAt s3j :=
                        (hro2.of_memEqOutside hmem23 (fun rng hrng => le_trans (hsLayerMemRanges_disj_base (2 : Fin 4) rng hrng).2.1 (by decide))).of_getMem_eq fun a _ => hmem3j a
                      have htbl3 : TblAt s3j tbl :=
                        (htbl.of_memEqOutside hmem03 htSignMemRanges_tbl).of_getMem_eq hmem3j
                      have hsp3j : s3j.getReg .x2 = HS_SP_FRAME := by
                        rw [hs3j, jal_getReg_ne _ _ _ (by decide), hregX .x2 (by decide), hs3_sp]
                      have h83j : s3j.getReg .x8 = 3#64 := by
                        rw [hs3j, jal_getReg_ne _ _ _ (by decide), hs3n_8]
                      have hdense3 : F5d.DenseAt s3j :=
                        (hdense2.of_memEq hmem23 (hsLayerMemRanges_dense (2 : Fin 4))).of_getMem_eq fun a _ _ => hmem3j a
                      have hL3 := htSignL3_spec skSeed tbl pos hpos r2 s3j hs3j_pc hsp3j h83j hpos3
                        ⟨(hmem3j _).trans hs3_cl.1, (hmem3j _).trans hs3_cl.2.1, (hmem3j _).trans hs3_cl.2.2.1, (hmem3j _).trans hs3_cl.2.2.2⟩
                        hsk3 hro3 hdense3 htbl3
                      exact SimRun.bind_flat (SimRun.steps_then (hstX.trans hstJ) (hL3.conseq hL3le (fun _ _ _ h _ => h))) (m₂ := 25)
                        (fun s4 o3 c3 hP3 _ => by
                          obtain ⟨c3', ⟨hs4_pc, hs4_sp, hs4_8, hs4_10, hc3_blk, hc3_cal, hc3_st, hc3_cyc, hreg34, hmem34, h3m⟩, _, hc3_eq⟩ := hP3
                          replace hc3_st := le_trans hc3_st hL3le
                          replace hc3_cyc := le_trans hc3_cyc hL3cle
                          have hreg04 : RegsPreserved (.x8 :: hsLayerClob) s0 s4 := fun r hr => by
                            have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
                            rw [hreg34 r (fun hm => hr (List.mem_cons_of_mem _ hm)), hs3j, jal_getReg_ne _ _ _ hr1,
                              hregX r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg03 r hr]
                          have hsav4 : ∀ off ≤ 96, s4.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = s0.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff =>
                            (hsavPres s3j s4 (3 : Fin 4) hmem34 off hoff).trans ((hmem3j _).trans (hsav3 off hoff))
                          have hmem04 : MemEqOutside htSignMemRanges s s4 := fun a ha =>
                            (hmem34 a (hsLayerMemRanges_sub (3 : Fin 4) a ha)).trans ((hmem3j a).trans (hmem03 a ha))
                          obtain ⟨t, hstE, ht_pc, ht_sp, ht_10, hregE, hmemE⟩ := hepFrom s4 hs4_pc hs4_sp hsav4 hreg04
                          cases ho3 : o3.2.2 with
                          | none =>
                            rw [ho3] at hs4_10
                            refine (SimRun.of_steps_val (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, (none : Option ((l : Fin 4) → HtLayerSig l))) hstE).conseq (by omega) ?_
                            rintro t' out' cE ⟨rfl, rfl, rfl⟩ _
                            rw [hc0_eq, hc1_eq, hc2_eq, hc3_eq]; simp only [ExecCost.add, hsSymProl.res, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hc0_st hc0_cyc hc1_st hc1_cyc hc2_st hc2_cyc hc3_st hc3_cyc hs4_10 ⊢
                            exact ⟨ht_pc, ht_sp, ht_10.trans hs4_10, by omega, by omega, by omega, by omega, hregE,
                              fun a ha => (hmemE a).trans (hmem04 a ha), fun _ h => by cases h⟩
                          | some ls3 =>
                            rw [ho3] at hs4_10
                            obtain ⟨hs4_w3, hs4_a3, hs4_c3, hc3_lt⟩ := h3m ls3 ho3
                            have hmem4t : ∀ a, t.getMem a = s4.getMem a := hmemE
                            have hmem3t : MemEqOutside (hsLayerMemRanges ⟨3, by decide⟩) s3 t := fun a ha =>
                              (hmem4t a).trans ((hmem34 a ha).trans (hmem3j a))
                            have hmem2t : MemEqOutside (hsLayerMemRanges ⟨3, by decide⟩ ++ hsLayerMemRanges ⟨2, by decide⟩) s2 t := fun a ha =>
                              (hmem3t a (fun rng hrng => ha rng (List.mem_append_left _ hrng))).trans
                                ((hmem23 a (fun rng hrng => ha rng (List.mem_append_right _ hrng))).trans (hmemN1 a))
                            have hmem1t : MemEqOutside (hsLayerMemRanges ⟨3, by decide⟩ ++ hsLayerMemRanges ⟨2, by decide⟩ ++ hsLayerMemRanges ⟨1, by decide⟩) s1 t := fun a ha =>
                              (hmem2t a (fun rng hrng => ha rng (List.mem_append_left _ hrng))).trans
                                ((hmem12 a (fun rng hrng => ha rng (List.mem_append_right _ hrng))).trans (hmemN0 a))
                            refine (SimRun.of_steps_val (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, some (mkHtFn ls0 ls1 ls2 ls3))
                              hstE).conseq (by omega) ?_
                            rintro t' out' cE ⟨rfl, rfl, rfl⟩ _
                            rw [hc0_eq, hc1_eq, hc2_eq, hc3_eq]
                            simp only [ExecCost.add, hsSymProl.res, Option.isSome_some, ↓reduceIte] at hc0_st hc0_cyc hc1_st hc1_cyc hc2_st hc2_cyc hc3_st hc3_cyc hs4_10 ⊢
                            refine ⟨ht_pc, ht_sp, ht_10.trans hs4_10, by omega, by omega, by omega, by omega, hregE,
                              fun a ha => (hmem4t a).trans (hmem04 a ha), fun htFn' hEq => ?_⟩
                            injection hEq with hEq; subst hEq
                            refine ⟨fun l ch => ?_, fun l j => ?_, fun l => ?_, fun l => ?_⟩
                            · fin_cases l
                              · exact hs_narrC_pres (hs1_w0 ch) hmem1t (by have := ch.isLt; simp [htWotsBase, htL, htLLo, htLHi] at *; omega) (fun rng hrng => by
                                  rcases List.mem_append.mp hrng with h32 | h1
                                  · rcases List.mem_append.mp h32 with h3 | h2
                                    · exact (hsLayerMemRanges_disj_prev ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)).1 ch rng h3
                                    · exact (hsLayerMemRanges_disj_prev ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)).1 ch rng h2
                                  · exact (hsLayerMemRanges_disj_prev ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)).1 ch rng h1)
                              · exact hs_narrC_pres (hs2_w1 ch) hmem2t (by have := ch.isLt; simp [htWotsBase, htL, htLLo, htLHi] at *; omega) (fun rng hrng => by
                                  rcases List.mem_append.mp hrng with h3 | h2
                                  · exact (hsLayerMemRanges_disj_prev ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)).1 ch rng h3
                                  · exact (hsLayerMemRanges_disj_prev ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)).1 ch rng h2)
                              · exact hs_narrC_pres (hs3_w2 ch) hmem3t (by have := ch.isLt; simp [htWotsBase, htL, htLLo, htLHi] at *; omega)
                                  ((hsLayerMemRanges_disj_prev ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide)).1 ch)
                              · exact ⟨(hmem4t _).trans (hs4_w3 ch).1, (hmem4t _).trans (hs4_w3 ch).2.1, (hmem4t _).trans (hs4_w3 ch).2.2⟩
                            · fin_cases l
                              · exact hs_narrM_pres (hs1_a0 j) hmem1t (by have := j.isLt; simp [htAuthBase, htH] at *; omega) (fun rng hrng => by
                                  rcases List.mem_append.mp hrng with h32 | h1
                                  · rcases List.mem_append.mp h32 with h3 | h2
                                    · exact (hsLayerMemRanges_disj_prev ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)).2.1 j rng h3
                                    · exact (hsLayerMemRanges_disj_prev ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)).2.1 j rng h2
                                  · exact (hsLayerMemRanges_disj_prev ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)).2.1 j rng h1)
                              · exact hs_narrM_pres (hs2_a1 j) hmem2t (by have := j.isLt; simp [htAuthBase, htH] at *; omega) (fun rng hrng => by
                                  rcases List.mem_append.mp hrng with h3 | h2
                                  · exact (hsLayerMemRanges_disj_prev ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)).2.1 j rng h3
                                  · exact (hsLayerMemRanges_disj_prev ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)).2.1 j rng h2)
                              · exact hs_narrM_pres (hs3_a2 j) hmem3t (by have := j.isLt; simp [htAuthBase, htH] at *; omega)
                                  ((hsLayerMemRanges_disj_prev ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide)).2.1 j)
                              · exact ⟨(hmem4t _).trans (hs4_a3 j).1, (hmem4t _).trans (hs4_a3 j).2.1, (hmem4t _).trans (hs4_a3 j).2.2⟩
                            · fin_cases l
                              · rw [hmem1t _ (fun rng hrng => by
                                  rcases List.mem_append.mp hrng with h32 | h1
                                  · rcases List.mem_append.mp h32 with h3 | h2
                                    · exact (hsLayerMemRanges_disj_prev ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)).2.2 rng h3
                                    · exact (hsLayerMemRanges_disj_prev ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)).2.2 rng h2
                                  · exact (hsLayerMemRanges_disj_prev ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)).2.2 rng h1)]; exact hs1_c0
                              · rw [hmem2t _ (fun rng hrng => by
                                  rcases List.mem_append.mp hrng with h3 | h2
                                  · exact (hsLayerMemRanges_disj_prev ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)).2.2 rng h3
                                  · exact (hsLayerMemRanges_disj_prev ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)).2.2 rng h2)]; exact hs2_c1
                              · rw [hmem3t _ ((hsLayerMemRanges_disj_prev ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide)).2.2)]; exact hs3_c2
                              · rw [hmem4t]; exact hs4_c3
                            · fin_cases l
                              · exact hc0_lt
                              · exact hc1_lt
                              · exact hc2_lt
                              · exact hc3_lt))))
  exact hstep.conseq (by simp only [hsSymProl.res]; omega) (fun _ _ _ h _ => h)

end ShrincsGolfCandidate.F5_2871.Machine.GcHtSign
