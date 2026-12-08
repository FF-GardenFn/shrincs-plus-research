import ShrincsGolfCandidate.F5_2871.Machine.BgsSignProof
import ShrincsGolfCandidate.F5_2871.Machine.HtSignProof
import ShrincsGolfCandidate.F5_2871.Machine.PackSigProof
import ShrincsGolfCandidate.F5d.DenseAt

/-!
# F5_2871 Top-Level `sign` RV64IM Refinement Proof (`SignProof.lean`)

Derived from the accepted leader's `F5_2871/Machine/SignProof.lean` (organizer master `de9b7034946b`; Apache 2.0)
for the dense images (`f5/asm/LAYOUT.md`). What changed: word 0 is now `jal zero, sg_entry_shim`; the shim
(`0x1554`: `lui sp, 0x1000; addi sp, sp, -848; lui t0, 0x1; jal zero, 0x1004`) sets `sp = DATA_BASE` (the loader's
sp is now `IMAGE_DATA_BASE`), replays the displaced word 0 and returns to word 1, so the leader's first block
`[0..20]` becomes the jump and the shim (five steps, f-mbase's `F5d.sign_entry_shim`) and the block `[1..20]` (run
from a symbolic state with `t0 = 0x1000`); the
private `sign_init_mem` loses its `sp` conjunct and gains `DenseAt`; `DenseAt` (the decoder's tables) is carried
beside `RodataAt` to `htSign_spec`. Every exported statement is the leader's.

Composes `PRF_MSG`, the 129-bit folded salt-walk loop (`fts_walk_spec` + `checkHMsg_spec`),
`decodeHMsg_spec`, `bgsSign_spec`, `htSign_spec`, and `packSig_spec` on `SG_CODE_start`
(`0x1000#64`, 67 insns), exporting:
- `sign_output`: `(evalWithAnswerFn h (submission.run .sign (sk, msg))).output = (signStructF h sk msg).map WireCodec.encodeSig`
- `sign_compressions`: `(evalWithAnswerFn h (submission.run .sign (sk, msg))).compressions ≤ signCompBoundF h sk msg`
- `sign_calls`: `signCallsF h sk msg ≤ Spec.hashCalls h (submission.run .sign (sk, msg))`
- `sign_bounded`: `AllQueriesBounded (submission.run .sign (sk, msg))`
- `sign_termination`: `(evalWithAnswerFn h (submission.run .sign (sk, msg))).cycles < CYCLE_LIMIT`
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.SignProof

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
open ShrincsGolfCandidate.F5_2871.Machine.SigCodec
open ShrincsGolfCandidate.F5_2871.Machine.BgsVerifyProof
open ShrincsGolfCandidate.F5_2871.Machine.BgsBuildOwnerProof
open ShrincsGolfCandidate.F5_2871.Machine.BgsSignProof
open ShrincsGolfCandidate.F5_2871.Machine.WotsLeafSignProof
open ShrincsGolfCandidate.F5_2871.Machine.HtSignProof

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ### Section 1: Ideal `ftsWalkIdeal` / `signIdeal` & Exact Semantic / Cost / Boundedness Proofs -/

def sigFromBgsHt (salt : Salt) (bgs : BgsSignRes) (htFn : (l : Fin 4) → HtLayerSig l) : Sig :=
  { salt := salt
    uPath0 := bgs.uPath0
    uPath := bgs.uPath
    bgs0 := fun j => (bgs.roundRes ⟨0, by decide⟩).edges j
    bgsHi := fun r j => (bgs.roundRes ⟨r.val + 1, by omega⟩).edges j
    bgs5 := { guard := (bgs.roundRes ⟨5, by decide⟩).guard, edges := (bgs.roundRes ⟨5, by decide⟩).edges }
    bgsLo := fun r j => (bgs.roundRes ⟨r.val + 6, by omega⟩).edges j
    bgsL := { guard := (bgs.roundRes ⟨11, by decide⟩).guard,
              edges := fun j => (bgs.roundRes ⟨11, by decide⟩).edges ⟨j.val, by omega⟩ }
    ht := htFn
    validTail := true }

def ftsWalkIdeal (baseSalt : Salt) (msg : Message) :
    Nat → Nat → Nat → OracleComp HashSpec (Nat × Option (Nat × BitVec 256))
  | 0, _, acc => pure (acc, none)
  | rem + 1, i, acc =>
    qQuery (reqHMsgFolded (foldSalt baseSalt i) msg) >>= fun hmsg =>
    if hmsgAccept hmsg then pure (acc + 1, some (i, hmsg))
    else ftsWalkIdeal baseSalt msg rem (i + 1) (acc + 1)

def signIdeal (sk : SecretKey) (msg : Message) :
    OracleComp HashSpec (Nat × Nat × Option Sig) :=
  let skSeed := skSeedOf sk
  let skPrf := skPrfOf sk
  qQuery (reqPrfMsg skPrf msg) >>= fun prfAns =>
  let baseSalt := saltOf prfAns
  ftsWalkIdeal baseSalt msg (FTS_MAX_CTR + 1) 0 0 >>= fun fts =>
  match fts.2 with
  | none => pure (1 + fts.1, 1 + fts.1, (none : Option Sig))
  | some (walkIdx, hmsg) =>
    let salt := foldSalt baseSalt walkIdx
    let dec := decodeHMsg hmsg
    bgsSignIdeal skSeed dec >>= fun bgs =>
    htSignIdeal skSeed dec.pos.val bgs.root >>= fun ht =>
    match ht.2.2 with
    | none => pure (1 + fts.1 + BGS_SIGN_BLOCKS + ht.1, 1 + fts.1 + ht.2.1, (none : Option Sig))
    | some htFn =>
      pure (1 + fts.1 + BGS_SIGN_BLOCKS + ht.1, 1 + fts.1 + ht.2.1, some (sigFromBgsHt salt bgs htFn))

attribute [irreducible] signIdeal

theorem signIdeal_eq (sk : SecretKey) (msg : Message) :
    signIdeal sk msg =
      (qQuery (reqPrfMsg (skPrfOf sk) msg) >>= fun prfAns =>
      let baseSalt := saltOf prfAns
      ftsWalkIdeal baseSalt msg (FTS_MAX_CTR + 1) 0 0 >>= fun fts =>
      match fts.2 with
      | none => pure (1 + fts.1, 1 + fts.1, (none : Option Sig))
      | some (walkIdx, hmsg) =>
        let salt := foldSalt baseSalt walkIdx
        let dec := decodeHMsg hmsg
        bgsSignIdeal (skSeedOf sk) dec >>= fun bgs =>
        htSignIdeal (skSeedOf sk) dec.pos.val bgs.root >>= fun ht =>
        match ht.2.2 with
        | none => pure (1 + fts.1 + BGS_SIGN_BLOCKS + ht.1, 1 + fts.1 + ht.2.1, (none : Option Sig))
        | some htFn =>
          pure (1 + fts.1 + BGS_SIGN_BLOCKS + ht.1, 1 + fts.1 + ht.2.1, some (sigFromBgsHt salt bgs htFn))) := by
  unfold signIdeal; rfl

private theorem evalWithAnswerFn_ftsWalkIdeal (h : Hash) (baseSalt : Salt) (msg : Message) :
    ∀ (rem i acc : Nat),
      let pred := fun k => hmsgAccept (h (reqHMsgFolded (foldSalt baseSalt k) msg))
      evalWithAnswerFn h (ftsWalkIdeal baseSalt msg rem i acc) =
        (acc + findCtrSteps pred rem i,
         (findCtrAux pred rem i).map (fun k => (k, h (reqHMsgFolded (foldSalt baseSalt k) msg)))) := by
  intro rem; induction rem with
  | zero => intro i acc; simp [ftsWalkIdeal, findCtrSteps, findCtrAux]
  | succ rem ih =>
    intro i acc
    unfold ftsWalkIdeal findCtrSteps findCtrAux
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
    by_cases hacc : hmsgAccept (h (reqHMsgFolded (foldSalt baseSalt i) msg)) = true
    · rw [if_pos hacc, if_pos hacc, if_pos hacc, evalWithAnswerFn_pure, Option.map_some]
    · rw [if_neg hacc, if_neg hacc, if_neg hacc]
      have hrec := ih (i + 1) (acc + 1)
      dsimp only at hrec
      rw [hrec]
      exact Prod.ext (by omega) rfl

private theorem ftsWalkIdeal_bounded (baseSalt : Salt) (msg : Message) :
    ∀ rem i acc, AllQueriesBounded (ftsWalkIdeal baseSalt msg rem i acc) := by
  intro rem; induction rem with
  | zero => intro _ _; exact trivial
  | succ rem ih =>
    intro i acc; unfold ftsWalkIdeal
    refine allQueriesBounded_bind ⟨show (0 : Nat) < 6 by decide, fun _ => trivial⟩ fun _ => ?_
    split
    · exact trivial
    · exact ih (i + 1) (acc + 1)

theorem signIdeal_bounded (sk : SecretKey) (msg : Message) :
    AllQueriesBounded (signIdeal sk msg) := by
  rw [signIdeal_eq]
  refine allQueriesBounded_bind ⟨show (0 : Nat) < 6 by decide, fun _ => trivial⟩ fun prfAns => ?_
  refine allQueriesBounded_bind (ftsWalkIdeal_bounded ..) fun fts => ?_
  cases fts.2 with
  | none => exact trivial
  | some p =>
    refine allQueriesBounded_bind (bgsSignIdeal_bounded ..) fun bgs => ?_
    refine allQueriesBounded_bind (htSignIdeal_bounded ..) fun ht => ?_
    cases ht.2.2 <;> exact trivial

theorem evalWithAnswerFn_signIdeal (h : Hash) (sk : SecretKey) (msg : Message) :
    let out := evalWithAnswerFn h (signIdeal sk msg)
    out.2.2 = signStructF h sk msg ∧
    out.1 ≤ signCompBoundF h sk msg ∧
    signCallsF h sk msg ≤ out.2.1 := by
  dsimp only
  rw [signIdeal_eq, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, evalWithAnswerFn_bind,
    evalWithAnswerFn_ftsWalkIdeal]
  simp only [Nat.zero_add]
  set baseSalt := saltOf (h (reqPrfMsg (skPrfOf sk) msg))
  set ftsSteps := findCtrSteps (fun k => hmsgAccept (h (reqHMsgFolded (foldSalt baseSalt k) msg))) (FTS_MAX_CTR + 1) 0
  have hfc_def : findFtsCtrF h baseSalt msg =
      findCtrAux (fun k => hmsgAccept (h (reqHMsgFolded (foldSalt baseSalt k) msg))) (FTS_MAX_CTR + 1) 0 := rfl
  cases hfc : findCtrAux (fun k => hmsgAccept (h (reqHMsgFolded (foldSalt baseSalt k) msg))) (FTS_MAX_CTR + 1) 0 with
  | none =>
    simp only [Option.map_none, evalWithAnswerFn_pure]
    unfold signStructF signCompBoundF signCallsF
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    rw [hfc_def, hfc]
    exact ⟨rfl, le_rfl, le_rfl⟩
  | some walkIdx =>
    simp only [Option.map_some, evalWithAnswerFn_bind]
    set salt := foldSalt baseSalt walkIdx
    set dec := decodeHMsg (h (reqHMsgFolded salt msg))
    obtain ⟨hb_root, hb_u0, hb_up, hb_0, hb_hi, hb_5, hb_lo, hb_L⟩ :=
      evalWithAnswerFn_bgsSignIdeal h (skSeedOf sk) dec
    rw [hb_root]
    obtain ⟨hh_res, hh_blk, hh_cal⟩ :=
      evalWithAnswerFn_htSignIdeal h (skSeedOf sk) dec.pos.val (bgsRoot256F h (skSeedOf sk) (BitVec.ofNat 64 dec.pos.val))
    have hdet : 1 + BGS_SIGN_BLOCKS + HT_DET_BLOCKS = SIGN_DET_COMPS := by decide
    have hcalls_eq : signCallsF h sk msg = 1 + ftsSteps +
        (evalWithAnswerFn h (htSignIdeal (skSeedOf sk) dec.pos.val (bgsRoot256F h (skSeedOf sk) (BitVec.ofNat 64 dec.pos.val)))).2.1 := by
      unfold signCallsF; dsimp only; rw [hfc_def, hfc, hh_cal]
      dsimp only [baseSalt, ftsSteps, salt, dec]
      cases h0 : findWotsCtrF h ⟨0, by decide⟩ (htLeafIdx (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val ⟨0, by decide⟩)
          (htTreeAddr (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val ⟨0, by decide⟩)
          (bgsRoot256F h (skSeedOf sk) (BitVec.ofNat 64 (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val))
          (htTargetF h (skSeedOf sk) (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val ⟨0, by decide⟩) with
      | none => simp only [h0]
      | some _ =>
        simp only [h0]
        cases h1 : findWotsCtrF h ⟨1, by decide⟩ (htLeafIdx (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val ⟨1, by decide⟩)
            (htTreeAddr (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val ⟨1, by decide⟩)
            (xmssRoot256F h (skSeedOf sk) ⟨0, by decide⟩ (htTreeAddr (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val ⟨0, by decide⟩))
            (htTargetF h (skSeedOf sk) (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val ⟨1, by decide⟩) with
        | none => simp only [h1]; omega
        | some _ =>
          simp only [h1]
          cases h2 : findWotsCtrF h ⟨2, by decide⟩ (htLeafIdx (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val ⟨2, by decide⟩)
              (htTreeAddr (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val ⟨2, by decide⟩)
              (xmssRoot256F h (skSeedOf sk) ⟨1, by decide⟩ (htTreeAddr (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val ⟨1, by decide⟩))
              (htTargetF h (skSeedOf sk) (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val ⟨2, by decide⟩) with
          | none => simp only [h2]; omega
          | some _ => simp only [h2]; omega
    have hcomp_eq : signCompBoundF h sk msg = SIGN_DET_COMPS + ftsSteps +
        findCtrSteps (fun c => wotsAcceptAns ⟨0, by decide⟩
          (h (reqWotsDigest 0 (htLeafIdx dec.pos.val ⟨0, by decide⟩) c (htTreeAddr dec.pos.val ⟨0, by decide⟩)
            (bgsRoot256F h (skSeedOf sk) (BitVec.ofNat 64 dec.pos.val))))
          (htTargetF h (skSeedOf sk) dec.pos.val ⟨0, by decide⟩)) (htGm ⟨0, by decide⟩ + 1) 0 +
        findCtrSteps (fun c => wotsAcceptAns ⟨1, by decide⟩
          (h (reqWotsDigest 1 (htLeafIdx dec.pos.val ⟨1, by decide⟩) c (htTreeAddr dec.pos.val ⟨1, by decide⟩)
            (xmssRoot256F h (skSeedOf sk) ⟨0, by decide⟩ (htTreeAddr dec.pos.val ⟨0, by decide⟩))))
          (htTargetF h (skSeedOf sk) dec.pos.val ⟨1, by decide⟩)) (htGm ⟨1, by decide⟩ + 1) 0 +
        findCtrSteps (fun c => wotsAcceptAns ⟨2, by decide⟩
          (h (reqWotsDigest 2 (htLeafIdx dec.pos.val ⟨2, by decide⟩) c (htTreeAddr dec.pos.val ⟨2, by decide⟩)
            (xmssRoot256F h (skSeedOf sk) ⟨1, by decide⟩ (htTreeAddr dec.pos.val ⟨1, by decide⟩))))
          (htTargetF h (skSeedOf sk) dec.pos.val ⟨2, by decide⟩)) (htGm ⟨2, by decide⟩ + 1) 0 +
        findCtrSteps (fun c => wotsAcceptAns ⟨3, by decide⟩
          (h (reqWotsDigest 3 (htLeafIdx dec.pos.val ⟨3, by decide⟩) c (htTreeAddr dec.pos.val ⟨3, by decide⟩)
            (xmssRoot256F h (skSeedOf sk) ⟨2, by decide⟩ (htTreeAddr dec.pos.val ⟨2, by decide⟩))))
          (htTargetF h (skSeedOf sk) dec.pos.val ⟨3, by decide⟩)) (htGm ⟨3, by decide⟩ + 1) 0 := by
      unfold signCompBoundF; dsimp only; rw [hfc_def, hfc]
    cases hht : (evalWithAnswerFn h (htSignIdeal (skSeedOf sk) dec.pos.val
        (bgsRoot256F h (skSeedOf sk) (BitVec.ofNat 64 dec.pos.val)))).2.2 with
    | none =>
      simp only [evalWithAnswerFn_pure]
      rw [hht] at hh_res
      have hss_none : signStructF h sk msg = none := by
        unfold signStructF; dsimp only [Bind.bind, Option.bind, Pure.pure] at hh_res ⊢
        rw [hfc_def, hfc]
        dsimp only [baseSalt, salt, dec] at hh_res ⊢
        cases hs0 : signHtLayerF h (skSeedOf sk) (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val ⟨0, by decide⟩ _ with
        | none => rfl
        | some p0 =>
          rcases p0 with ⟨ls0, r0⟩; rw [hs0] at hh_res; dsimp only at hh_res ⊢
          cases hs1 : signHtLayerF h (skSeedOf sk) (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val ⟨1, by decide⟩ r0 with
          | none => rfl
          | some p1 =>
            rcases p1 with ⟨ls1, r1⟩; rw [hs1] at hh_res; dsimp only at hh_res ⊢
            cases hs2 : signHtLayerF h (skSeedOf sk) (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val ⟨2, by decide⟩ r1 with
            | none => rfl
            | some p2 =>
              rcases p2 with ⟨ls2, r2⟩; rw [hs2] at hh_res; dsimp only at hh_res ⊢
              cases hs3 : signHtLayerF h (skSeedOf sk) (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val ⟨3, by decide⟩ r2 with
              | none => rfl
              | some p3 => rw [hs3] at hh_res; cases hh_res
      exact ⟨hss_none.symm, by rw [hcomp_eq]; omega, by rw [hcalls_eq]⟩
    | some htFn =>
      simp only [evalWithAnswerFn_pure]
      rw [hht] at hh_res
      have hss_some : signStructF h sk msg = some (sigFromBgsHt salt (evalWithAnswerFn h (bgsSignIdeal (skSeedOf sk) dec)) htFn) := by
        unfold signStructF; dsimp only [Bind.bind, Option.bind, Pure.pure] at hh_res ⊢
        rw [hfc_def, hfc]
        dsimp only [baseSalt, salt, dec] at hh_res ⊢
        cases hs0 : signHtLayerF h (skSeedOf sk) (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val ⟨0, by decide⟩ _ with
        | none => rw [hs0] at hh_res; cases hh_res
        | some p0 =>
          rcases p0 with ⟨ls0, r0⟩; rw [hs0] at hh_res; dsimp only at hh_res ⊢
          cases hs1 : signHtLayerF h (skSeedOf sk) (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val ⟨1, by decide⟩ r0 with
          | none => rw [hs1] at hh_res; cases hh_res
          | some p1 =>
            rcases p1 with ⟨ls1, r1⟩; rw [hs1] at hh_res; dsimp only at hh_res ⊢
            cases hs2 : signHtLayerF h (skSeedOf sk) (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val ⟨2, by decide⟩ r1 with
            | none => rw [hs2] at hh_res; cases hh_res
            | some p2 =>
              rcases p2 with ⟨ls2, r2⟩; rw [hs2] at hh_res; dsimp only at hh_res ⊢
              cases hs3 : signHtLayerF h (skSeedOf sk) (decodeHMsg (h (reqHMsgFolded (foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx) msg))).pos.val ⟨3, by decide⟩ r2 with
              | none => rw [hs3] at hh_res; cases hh_res
              | some p3 =>
                rcases p3 with ⟨ls3, r3⟩; rw [hs3] at hh_res; dsimp only at hh_res ⊢
                injection hh_res with hfn; subst hfn
                congr 1
                unfold sigFromBgsHt
                rw [hb_u0, hb_up, hb_0, hb_hi, hb_5, hb_lo, hb_L]
                congr 1
      exact ⟨hss_some.symm, by rw [hcomp_eq]; omega, by rw [hcalls_eq]⟩

/-! ### Section 2: `SG_CODE_start` Symbolic Basic Blocks & Helper Lemmas -/

private theorem sgSub (off len : Nat) (blk : List (BitVec 32))
    (hblk : blk = (SG_CODE_start.drop off).take len) (hlen : off + len ≤ SG_CODE_start.length) :
    CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * off)) blk := by
  rw [hblk]; exact CodeAt.sub codeAt_SG_start off len hlen

private def sgBlkPrf : List (BitVec 32) := (SG_CODE_start.drop 1).take 20
private def sgBlkSaltInit : List (BitVec 32) := (SG_CODE_start.drop 22).take 14
private def sgBlkFtsPre : List (BitVec 32) := (SG_CODE_start.drop 36).take 8
private def sgBlkFtsBr : List (BitVec 32) := (SG_CODE_start.drop 46).take 1
private def sgBlkFtsNext : List (BitVec 32) := (SG_CODE_start.drop 47).take 2
private def sgBlkFtsFail : List (BitVec 32) := (SG_CODE_start.drop 49).take 1
private def sgBlkSaltStore : List (BitVec 32) := (SG_CODE_start.drop 50).take 6
private def sgBlkHtBr : List (BitVec 32) := (SG_CODE_start.drop 59).take 1
private def sgBlkOk : List (BitVec 32) := (SG_CODE_start.drop 61).take 2
private def sgBlkFail : List (BitVec 32) := (SG_CODE_start.drop 64).take 2

/-- The symbolic state at word 1 after the shim: `t0 = 0x1000` (the leader's word 0, replayed by the shim). -/
private def sgPrfInit : SymState := ⟨RegFile.init.set .x5 (.c 0x1000#64), [], []⟩
-- `[1..20]` at their own address, from `sgPrfInit` (the leader's `[0..20]` block without its first word)
shrincs_block sgSymPrf := symRunAux {} sgBlkPrf (0x1000#64 + BitVec.ofNat 64 (4 * 1)) 26 sgPrfInit
shrincs_block sgSymSaltInit := symRun {} sgBlkSaltInit 0x1000#64 20
shrincs_block sgSymFtsPre := symRun {} sgBlkFtsPre 0x1000#64 12
shrincs_block sgSymFtsBr := symRun {} sgBlkFtsBr 0x1000#64 4
shrincs_block sgSymFtsNext := symRun {} sgBlkFtsNext 0x1000#64 4
shrincs_block sgSymFtsFail := symRun {} sgBlkFtsFail 0x1000#64 4
shrincs_block sgSymSaltStore := symRun {} sgBlkSaltStore 0x1000#64 10
shrincs_block sgSymHtBr := symRun {} sgBlkHtBr 0x1000#64 4
shrincs_block sgSymOk := symRun {} sgBlkOk 0x1000#64 4
shrincs_block sgSymFail := symRun {} sgBlkFail 0x1000#64 4

private theorem sgIndepSaltInit : allPcIndep sgBlkSaltInit = true := rfl
private theorem sgIndepFtsPre : allPcIndep sgBlkFtsPre = true := rfl
private theorem sgIndepFtsBr : allPcIndep sgBlkFtsBr = true := rfl
private theorem sgIndepFtsNext : allPcIndep sgBlkFtsNext = true := rfl
private theorem sgIndepFtsFail : allPcIndep sgBlkFtsFail = true := rfl
private theorem sgIndepSaltStore : allPcIndep sgBlkSaltStore = true := rfl
private theorem sgIndepHtBr : allPcIndep sgBlkHtBr = true := rfl
private theorem sgIndepOk : allPcIndep sgBlkOk = true := rfl
private theorem sgIndepFail : allPcIndep sgBlkFail = true := rfl

private theorem sgMemNilFtsBr : sgSymFtsBr.res.st.mem = [] := rfl
private theorem sgMemNilFtsNext : sgSymFtsNext.res.st.mem = [] := rfl
private theorem sgMemNilFtsFail : sgSymFtsFail.res.st.mem = [] := rfl
private theorem sgMemNilHtBr : sgSymHtBr.res.st.mem = [] := rfl
private theorem sgMemNilOk : sgSymOk.res.st.mem = [] := rfl
private theorem sgMemNilFail : sgSymFail.res.st.mem = [] := rfl

private theorem SimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

/-- A machine state with `t0 = 0x1000` at `pc` is `sgPrfInit` read at that state. -/
private theorem sgPrfInit_toState (s : MachineState) (pc : Word) (h5 : s.getReg .x5 = 0x1000#64)
    (hpc : s.pc = pc) : sgPrfInit.toState s pc = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | rfl | exact h5.symm
  · exact hpc.symm

private theorem bv_ofNat_toNat_eq_zeroExtend {n : Nat} (hn : n ≤ 64) (x : BitVec n) :
    BitVec.ofNat 64 x.toNat = x.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ n := x.isLt
  have hle : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hn
  simp only [BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (lt_of_lt_of_le hx hle)]

private theorem saltOf_parts (x : BitVec 256) :
    saltLo (saltOf x) = x.extractLsb' 0 64 ∧
    saltHi (saltOf x) = x.extractLsb' 64 64 ∧
    BitVec.ofNat 64 (saltTop1 (saltOf x)) = x.extractLsb' 128 64 &&& 1#64 := by
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [saltLo, saltOf, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      show i < 129 by omega, Nat.zero_add]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [saltHi, saltOf, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      show 64 + i < 129 by omega, Nat.zero_add]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero =>
      simp only [saltTop1, saltOf, BitVec.getLsbD_ofNat, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb',
        show (0 : Nat) < 64 by decide, decide_true, Bool.true_and, Nat.add_zero]
      have h0 : Nat.testBit 1 0 = true := rfl
      rw [h0, Bool.and_true]
      have hbit : (((x.extractLsb' 0 129).extractLsb' 128 1).toNat).testBit 0 =
          ((x.extractLsb' 0 129).extractLsb' 128 1).getLsbD 0 := rfl
      rw [hbit]
      simp only [BitVec.getLsbD_extractLsb', show (0 : Nat) < 1 by decide, show (128 : Nat) < 129 by decide,
        decide_true, Bool.true_and, Nat.zero_add]
    | succ k =>
      have hlt2 : ((x.extractLsb' 0 129).extractLsb' 128 1).toNat < 2 := BitVec.isLt _
      have hpow : 2 ≤ 2 ^ (k + 1) := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_pos k)
      have h1 : Nat.testBit 1 (k + 1) = false := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (show 1 < 2 ^ (k + 1) by omega)]
      have hdiv : ((x.extractLsb' 0 129).extractLsb' 128 1).toNat / 2 ^ (k + 1) = 0 :=
        Nat.div_eq_of_lt (by omega)
      have hdiv1 : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (show 1 < 2 ^ (k + 1) by omega)
      simp only [saltTop1, saltOf, BitVec.getLsbD_ofNat, BitVec.getLsbD_and, Nat.testBit,
        Nat.shiftRight_eq_div_pow, hdiv, hdiv1, Bool.and_false, decide_eq_true hi, Bool.true_and]
      simp

private theorem w0HMsgFolded_rv64 (salt : Salt) :
    (BitVec.ofNat 64 (saltTop1 salt) <<< 8) ||| 3#64 = w0HMsgFolded (saltTop1 salt) := by
  have htop : saltTop1 salt < 2 := saltTop1_lt salt
  have h1 : (BitVec.ofNat 64 (saltTop1 salt) <<< 8) ||| 3#64 =
      BitVec.ofNat 64 (3 + 2 ^ 8 * saltTop1 salt) := by
    rw [BitVec.or_comm, bv_or_shift_eq_add (by decide : 3 < 2 ^ 8) (by decide) (by omega)]; congr 1; omega
  rw [h1]; unfold w0HMsgFolded; rw [Nat.mod_eq_of_lt htop]

/-- The initial state (restated for the dense data: the leader's `sp = DATA_BASE` conjunct is gone, the loader's sp
is `IMAGE_DATA_BASE` and the entry shim sets `DATA_BASE`; `DenseAt` is new). -/
private theorem sign_init_mem (sk : SecretKey) (msg : Message) :
    let s0 := initialState submission .sign (sk, msg)
    s0.pc = 0x1000#64 ∧
    RodataAt s0 ∧
    F5d.DenseAt s0 ∧
    SkSeedInMem s0 (skSeedOf sk) ∧
    s0.getMem 0x10#64 = (skPrfOf sk).1 ∧
    s0.getMem 0x18#64 = (skPrfOf sk).2 ∧
    s0.getMem 0x30#64 = msg.extractLsb' 0 64 ∧
    s0.getMem 0x38#64 = msg.extractLsb' 64 64 ∧
    s0.getMem 0x40#64 = msg.extractLsb' 128 64 ∧
    s0.getMem 0x48#64 = msg.extractLsb' 192 64 := by
  set s0 := initialState submission .sign (sk, msg) with hs0
  have hfold : s0 = (((Riscv.initialMachine.writeBytesAsWords IMAGE_DATA_BASE denseData).writeBytesAsWords
      0#64 (bytes sk)).writeBytesAsWords 48#64 (bytes msg)).setReg .x2 IMAGE_DATA_BASE :=
    initialState_sign_eq sk msg
  -- The pc by rewriting (no `simp only` unfolding the `set` names: that made the kernel evaluate the data)
  have hpc0 : s0.pc = 0x1000#64 := by
    rw [hfold, MachineState.pc_setReg, pc_writeBytesAsWords, pc_writeBytesAsWords, pc_writeBytesAsWords]
    try rfl
  set sA := Riscv.initialMachine.writeBytesAsWords IMAGE_DATA_BASE denseData
  set sB := sA.writeBytesAsWords 0#64 (bytes sk)
  set sC := sB.writeBytesAsWords 48#64 (bytes msg)
  have hs0_eq : s0 = sC.setReg .x2 IMAGE_DATA_BASE := hfold
  have hmemBC : ∀ a : Word, a.toNat < 48 → s0.getMem a = sB.getMem a := fun a ha => by
    rw [hs0_eq, MachineState.getMem_setReg]
    exact getMem_writeBytesAsWords_ne sB 48#64 (bytes msg) a fun k hk heq => by
      have := congrArg BitVec.toNat heq; simp [bytes] at hk
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
  have hsk_b : ∀ i < 32, sB.getByte (0#64 + BitVec.ofNat 64 i) = sk.extractLsb' (8 * i) 8 :=
    fun i hi => getByte_writeBytesAsWords_bytes sA 0#64 sk (by decide) (by decide) i hi
  have hmsg_b : ∀ i < 32, sC.getByte (48#64 + BitVec.ofNat 64 i) = msg.extractLsb' (8 * i) 8 :=
    fun i hi => getByte_writeBytesAsWords_bytes sB 48#64 msg (by decide) (by decide) i hi
  refine ⟨hpc0, rodataAt_initial_sign sk msg, F5d.denseAt_initial_sign sk msg,
    ⟨by rw [hmemBC 0x0#64 (by decide)]; simpa [skSeedOf] using getMem_of_getByte sB 0#64 sk (by decide) (by decide) hsk_b 0 (by decide),
     by rw [hmemBC 0x8#64 (by decide)]; simpa [skSeedOf] using getMem_of_getByte sB 0#64 sk (by decide) (by decide) hsk_b 1 (by decide)⟩,
    by rw [hmemBC 0x10#64 (by decide)]; simpa [skPrfOf] using getMem_of_getByte sB 0#64 sk (by decide) (by decide) hsk_b 2 (by decide),
    by rw [hmemBC 0x18#64 (by decide)]; simpa [skPrfOf] using getMem_of_getByte sB 0#64 sk (by decide) (by decide) hsk_b 3 (by decide),
    by rw [hs0_eq, MachineState.getMem_setReg]; simpa using getMem_of_getByte sC 48#64 msg (by decide) (by decide) hmsg_b 0 (by decide),
    by rw [hs0_eq, MachineState.getMem_setReg]; simpa using getMem_of_getByte sC 48#64 msg (by decide) (by decide) hmsg_b 1 (by decide),
    by rw [hs0_eq, MachineState.getMem_setReg]; simpa using getMem_of_getByte sC 48#64 msg (by decide) (by decide) hmsg_b 2 (by decide),
    by rw [hs0_eq, MachineState.getMem_setReg]; simpa using getMem_of_getByte sC 48#64 msg (by decide) (by decide) hmsg_b 3 (by decide)⟩

/-! ### Section 3: Folded 129-Bit Salt-Walk Loop (`fts_walk_spec`, `[36..49]`) -/

private theorem fts_walk_spec (baseSalt : Salt) (msg : Message) :
    ∀ (rem i acc : Nat), 0 < rem → i + rem = FTS_MAX_CTR + 1 →
      ∀ (s : MachineState),
        s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 36) →
        s.getReg .x2 = DATA_BASE →
        s.getReg .x8 = saltLo baseSalt →
        s.getReg .x9 = saltHi baseSalt →
        s.getReg .x18 = BitVec.ofNat 64 (saltTop1 baseSalt) →
        s.getReg .x19 = BitVec.ofNat 64 i →
        s.getReg .x20 = BitVec.ofNat 64 (FTS_MAX_CTR + 1) →
        s.getMem ADDR_HBUF = w0HMsgFolded (saltTop1 baseSalt) →
        s.getMem (ADDR_HBUF + 8#64) = 0#64 →
        s.getMem (ADDR_HBUF + 24#64) = saltHi baseSalt →
        s.getMem (ADDR_HBUF + 32#64) = msg.extractLsb' 0 64 →
        s.getMem (ADDR_HBUF + 40#64) = msg.extractLsb' 64 64 →
        s.getMem (ADDR_HBUF + 48#64) = msg.extractLsb' 128 64 →
        s.getMem (ADDR_HBUF + 56#64) = msg.extractLsb' 192 64 →
        RodataAt s →
        SimRun signImage s (ftsWalkIdeal baseSalt msg rem i acc) (35 * rem + 4)
          (fun t res c =>
            acc ≤ res.1 ∧
            res.1 ≤ acc + rem ∧
            c.blocks = res.1 - acc ∧
            c.calls = res.1 - acc ∧
            c.steps ≤ 35 * (res.1 - acc) + 4 ∧
            c.cycles ≤ 170 * (res.1 - acc) + 4 ∧
            t.getReg .x2 = DATA_BASE ∧
            t.getReg .x8 = saltLo baseSalt ∧
            t.getReg .x9 = saltHi baseSalt ∧
            t.getReg .x18 = BitVec.ofNat 64 (saltTop1 baseSalt) ∧
            MemEqOutside [(0x1000, 0x1080)] s t ∧
            match res.2 with
            | none => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 64)
            | some (walkIdx, hmsg) =>
              t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 50) ∧
              t.getReg .x19 = BitVec.ofNat 64 walkIdx ∧
              t.getMem ADDR_DIG = hmsg.extractLsb' 0 64 ∧
              t.getMem (ADDR_DIG + 8#64) = hmsg.extractLsb' 64 64 ∧
              t.getMem (ADDR_DIG + 16#64) = hmsg.extractLsb' 128 64 ∧
              t.getMem (ADDR_DIG + 24#64) = hmsg.extractLsb' 192 64) := by
  intro rem; induction rem with
  | zero =>
    intro i acc hpos
    omega
  | succ rem ih =>
    intro i acc _ hsum s hpc h2 h8 h9 h18 h19 h20 hh0 hh8 hh24 hm0 hm8 hm16 hm24 hro
    have hi_lt : i < FTS_MAX_CTR + 1 := by omega
    have hstPre := symRun_reloc sgSymFtsPre sgIndepFtsPre (sgSub 36 8 sgBlkFtsPre rfl (by decide)) s hpc
      (by simp [Result.obligs, sgSymFtsPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
    set s1 := sgSymFtsPre.res.st.toState s (sgSymFtsPre.res.pc.eval s + ((0x1000#64 + BitVec.ofNat 64 (4 * 36)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 44) := by rw [hs1, SymState.toState_pc]; simp only [sgSymFtsPre.res, E.eval]; decide
    have hregPre : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s1 := SymState.regsPreserved (by decide) s _
    have hmemPre : MemEqOutside [(0x1010, 0x1018)] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha; have h0 := ha (0x1010, 0x1018) (by simp)
      simp only [sgSymFtsPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      intro heq; simp only [Addr.eval, E.eval] at heq; have := congrArg BitVec.toNat heq; simp at h0 this; omega
    have hf_ec : fetch signImage s1 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at codeAt_SG_start 44 0x00000073#32 rfl s1 hs1_pc, decode_ecall]
    have hs1_5 : s1.getReg .x5 = 0#64 := by rw [hs1, SymState.toState_getReg]; simp [sgSymFtsPre.res, RegFile.get, E.eval]
    have hs1_10 : s1.getReg .x10 = ADDR_HBUF := by rw [hs1, SymState.toState_getReg]; simp [sgSymFtsPre.res, RegFile.get, E.eval, ADDR_HBUF]
    have hs1_11 : s1.getReg .x11 = 64#64 := by rw [hs1, SymState.toState_getReg]; simp [sgSymFtsPre.res, RegFile.get, E.eval]
    have hs1_12 : s1.getReg .x12 = ADDR_DIG := by rw [hs1, SymState.toState_getReg]; simp [sgSymFtsPre.res, RegFile.get, E.eval, ADDR_DIG]
    have hv_ec : hashArgumentsValid s1 = true :=
      hashArgumentsValid_of s1 ADDR_HBUF ADDR_DIG 1 hs1_10 hs1_11 hs1_12 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hq_ec : hashInput s1 = reqHMsgFolded (foldSalt baseSalt i) msg := by
      unfold reqHMsgFolded
      have hst1 : saltTop1 (foldSalt baseSalt i) = saltTop1 baseSalt := by
        unfold saltTop1 foldSalt; rw [saltTop1_mkSalt]
      have hsl : saltLo (foldSalt baseSalt i) = saltLo baseSalt ^^^ BitVec.ofNat 64 i := saltLo_mkSalt ..
      have hsh : saltHi (foldSalt baseSalt i) = saltHi baseSalt := saltHi_mkSalt ..
      rw [hst1, hsl, hsh]
      apply hashInput_eq_qBlock1 s1 ADDR_HBUF hs1_10 hs1_11 (by decide) (by decide)
      · rw [hmemPre _ (fun rng hrng => by simp at hrng; subst hrng; left; decide)]; exact hh0
      · rw [hmemPre _ (fun rng hrng => by simp at hrng; subst hrng; left; decide)]; exact hh8
      · rw [hs1, SymState.toState_getMem]; simp [sgSymFtsPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, h8, h19]
      · rw [hmemPre _ (fun rng hrng => by simp at hrng; subst hrng; right; decide)]; exact hh24
      · rw [hmemPre _ (fun rng hrng => by simp at hrng; subst hrng; right; decide)]; exact hm0
      · rw [hmemPre _ (fun rng hrng => by simp at hrng; subst hrng; right; decide)]; exact hm8
      · rw [hmemPre _ (fun rng hrng => by simp at hrng; subst hrng; right; decide)]; exact hm16
      · rw [hmemPre _ (fun rng hrng => by simp at hrng; subst hrng; right; decide)]; exact hm24
    unfold ftsWalkIdeal
    refine (SimRun.bind_flat (SimRun.steps_then hstPre (SimRun.of_hash hf_ec hs1_5 hv_ec hq_ec))
      (m₂ := 35 * rem + 26) (fun s2 hmsg c1 hP1 _ => by
        obtain ⟨c1', ⟨rfl, rfl⟩, _, hc1_eq⟩ := hP1
        have hs2_pc : (writeHash s1 hmsg).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 45) := by rw [writeHash_pc, hs1_pc]; decide
        have hmem02 : MemEqOutside [(0x1010, 0x1018), (ADDR_DIG.toNat, ADDR_DIG.toNat + 32)] s (writeHash s1 hmsg) := fun a ha => by
          have hA := ha (0x1010, 0x1018) (by simp)
          have hB := ha (ADDR_DIG.toNat, ADDR_DIG.toNat + 32) (by simp)
          rw [writeHash_getMem_ne s1 hmsg a, hmemPre a (fun rng hrng => by simp at hrng; subst hrng; exact hA)]
          all_goals (rw [hs1_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_DIG] at hB this; omega)
        have hro2 : RodataAt (writeHash s1 hmsg) := hro.of_memEqOutside hmem02
          (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
        have hw2 := writeHash_getMem_words s1 hmsg; rw [hs1_12] at hw2
        -- `[45]` JAL `check_hmsg`
        have hfjC : fetch signImage (writeHash s1 hmsg) = some (.base (.JAL .x1 632#21)) := by
          rw [CodeAt.fetch_at codeAt_SG_start 45 0x278000ef#32 rfl _ hs2_pc]; rfl
        have hstJC := Steps.of_jal_ra hfjC
        set s2a := ((writeHash s1 hmsg).setReg .x1 ((writeHash s1 hmsg).pc + 4#64)).setPC ((writeHash s1 hmsg).pc + signExtend21 632#21) with hs2a
        obtain ⟨stC, s3, hstC_le, hstC, hs3_pc, hs3_10, hregC, hmemC⟩ :=
          checkHMsg_spec codeAt_SG_check_hmsg s2a (rodataAt_of_memEq hro2 fun _ => rfl)
            (by change (writeHash s1 hmsg).pc + _ = _; rw [hs2_pc]; decide) hmsg hw2.1 hw2.2.2.1 hw2.2.2.2
        have hs3_pc' : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 46) := by rw [hs3_pc, hs2a, jal_getReg_x1, hs2_pc]; decide
        -- `[46]` `bne a0, zero, +16` -> `[50]` or `[47]`
        have hstBr := symRun_reloc sgSymFtsBr sgIndepFtsBr (sgSub 46 1 sgBlkFtsBr rfl (by decide)) s3 hs3_pc'
          (by simp [Result.obligs, sgSymFtsBr.res, Oblig.all])
        set s4 := sgSymFtsBr.res.st.toState s3 (sgSymFtsBr.res.pc.eval s3 + ((0x1000#64 + BitVec.ofNat 64 (4 * 46)) - 0x1000#64)) with hs4
        have hregBr : ∀ r, s4.getReg r = s3.getReg r := fun r => by rw [hs4, SymState.toState_getReg]; cases r <;> rfl
        have hmemBr : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil sgMemNilFtsBr s3 _
        have hmem24 : ∀ a, s4.getMem a = (writeHash s1 hmsg).getMem a := fun a => (hmemBr a).trans (hmemC a)
        have hreg04 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28] s s4 := fun r hr => by
          rw [hregBr, hregC r (fun hm => hr (reg_mem_of_subset rfl hm)), hs2a,
            jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)), writeHash_getReg,
            hregPre r (fun hm => hr (reg_mem_of_subset rfl hm))]
        have hmem04 : MemEqOutside [(0x1000, 0x1080)] s s4 := fun a ha => by
          have h0 := ha (0x1000, 0x1080) (by simp)
          rw [hmem24, hmem02 a (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;> (simp only [ADDR_DIG, BitVec.toNat_ofNat]; omega))]
        cases hacc : hmsgAccept hmsg with
        | true =>
          simp only [↓reduceIte]
          have hs4_pc : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 50) := by
            rw [hs4, SymState.toState_pc]; simp only [sgSymFtsBr.res, E.eval, CmpOp.eval, bne, hs3_10, hacc, ↓reduceIte]; decide
          refine (SimRun.of_steps_val (acc + 1, some (i, hmsg)) ((hstJC.trans hstC).trans hstBr)).conseq
            (by simp only [sgSymFtsBr.res]; omega) ?_
          rintro t' out' c2 ⟨rfl, rfl, rfl⟩ _
          rw [hc1_eq]; simp only [ExecCost.add, sgSymFtsPre.res, sgSymFtsBr.res, ORACLE_QUERY_RISCV_CYCLES, reqHMsgFolded, qBlock1, Query.blocks]
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
            (hreg04 .x2 (by decide)).trans h2, (hreg04 .x8 (by decide)).trans h8,
            (hreg04 .x9 (by decide)).trans h9, (hreg04 .x18 (by decide)).trans h18,
            hmem04, hs4_pc, (hreg04 .x19 (by decide)).trans h19,
            (hmem24 _).trans hw2.1, (hmem24 _).trans hw2.2.1,
            (hmem24 _).trans hw2.2.2.1, (hmem24 _).trans hw2.2.2.2⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hs4_pc : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 47) := by
            rw [hs4, SymState.toState_pc]; simp only [sgSymFtsBr.res, E.eval, CmpOp.eval, bne, hs3_10, hacc, Bool.false_eq_true, ↓reduceIte]; decide
          -- `[47..48]` `addi s3, s3, 1; bltu s3, s4, -48`
          have hstN := symRun_reloc sgSymFtsNext sgIndepFtsNext (sgSub 47 2 sgBlkFtsNext rfl (by decide)) s4 hs4_pc
            (by simp [Result.obligs, sgSymFtsNext.res, Oblig.all])
          set s5 := sgSymFtsNext.res.st.toState s4 (sgSymFtsNext.res.pc.eval s4 + ((0x1000#64 + BitVec.ofNat 64 (4 * 47)) - 0x1000#64)) with hs5
          have hregN : RegsPreserved [.x19] s4 s5 := SymState.regsPreserved (by decide) s4 _
          have hmemN : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil sgMemNilFtsNext s4 _
          have hs4_19 : s4.getReg .x19 = BitVec.ofNat 64 i := (hreg04 .x19 (by decide)).trans h19
          have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 (FTS_MAX_CTR + 1) := (hreg04 .x20 (by decide)).trans h20
          have hadd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := bv_ofNat_add i 1
          have hlt64 : FTS_MAX_CTR + 1 < 2 ^ 64 := by decide
          cases rem with
          | zero =>
            have hultF : (BitVec.ofNat 64 (i + 1)).ult (BitVec.ofNat 64 (FTS_MAX_CTR + 1)) = false := by
              rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by unfold FTS_MAX_CTR at hsum; omega), bv_ofNat_toNat_of_lt hlt64,
                decide_eq_false (by omega)]
            have hs5_pc : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 49) := by
              rw [hs5, SymState.toState_pc]
              simp only [sgSymFtsNext.res, E.eval, BinOp.eval, CmpOp.eval, hs4_19, hs4_20, hadd1, hultF, Bool.false_eq_true, ↓reduceIte]; decide
            have hstF := symRun_reloc sgSymFtsFail sgIndepFtsFail (sgSub 49 1 sgBlkFtsFail rfl (by decide)) s5 hs5_pc
              (by simp [Result.obligs, sgSymFtsFail.res, Oblig.all])
            set s6 := sgSymFtsFail.res.st.toState s5 (sgSymFtsFail.res.pc.eval s5 + ((0x1000#64 + BitVec.ofNat 64 (4 * 49)) - 0x1000#64)) with hs6
            have hs6_pc : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 64) := by rw [hs6, SymState.toState_pc]; simp only [sgSymFtsFail.res, E.eval]; decide
            have hregF : ∀ r, s6.getReg r = s5.getReg r := fun r => by rw [hs6, SymState.toState_getReg]; cases r <;> rfl
            have hmemF : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil sgMemNilFtsFail s5 _
            unfold ftsWalkIdeal
            refine (SimRun.of_steps_val (acc + 1, none) ((((hstJC.trans hstC).trans hstBr).trans hstN).trans hstF)).conseq
              (by simp only [sgSymFtsBr.res, sgSymFtsNext.res, sgSymFtsFail.res]; omega) ?_
            rintro t' out' c2 ⟨rfl, rfl, rfl⟩ _
            rw [hc1_eq]; simp only [ExecCost.add, sgSymFtsPre.res, sgSymFtsBr.res, sgSymFtsNext.res, sgSymFtsFail.res,
              ORACLE_QUERY_RISCV_CYCLES, reqHMsgFolded, qBlock1, Query.blocks]
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
              (hregF .x2).trans ((hregN .x2 (by decide)).trans ((hreg04 .x2 (by decide)).trans h2)),
              (hregF .x8).trans ((hregN .x8 (by decide)).trans ((hreg04 .x8 (by decide)).trans h8)),
              (hregF .x9).trans ((hregN .x9 (by decide)).trans ((hreg04 .x9 (by decide)).trans h9)),
              (hregF .x18).trans ((hregN .x18 (by decide)).trans ((hreg04 .x18 (by decide)).trans h18)),
              fun a ha => (hmemF a).trans ((hmemN a).trans (hmem04 a ha)), hs6_pc⟩
          | succ rem' =>
            have hultT : (BitVec.ofNat 64 (i + 1)).ult (BitVec.ofNat 64 (FTS_MAX_CTR + 1)) = true := by
              rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by unfold FTS_MAX_CTR at hsum; omega), bv_ofNat_toNat_of_lt hlt64,
                decide_eq_true (by omega)]
            have hs5_pc : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 36) := by
              rw [hs5, SymState.toState_pc]
              simp only [sgSymFtsNext.res, E.eval, BinOp.eval, CmpOp.eval, hs4_19, hs4_20, hadd1, hultT, ↓reduceIte]; decide
            have hmem05_h : ∀ a : Word, (a.toNat < 0x1010 ∨ 0x1018 ≤ a.toNat) → a.toNat < ADDR_DIG.toNat → s5.getMem a = s.getMem a := fun a h1 h2 => by
              rw [hmemN, hmem24, hmem02 a (fun rng hrng => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl <;> (simp only [ADDR_DIG, BitVec.toNat_ofNat] at h2 ⊢; omega))]
            have hrec := ih (i + 1) (acc + 1) (Nat.succ_pos rem') (by omega) s5 hs5_pc
              ((hregN .x2 (by decide)).trans ((hreg04 .x2 (by decide)).trans h2))
              ((hregN .x8 (by decide)).trans ((hreg04 .x8 (by decide)).trans h8))
              ((hregN .x9 (by decide)).trans ((hreg04 .x9 (by decide)).trans h9))
              ((hregN .x18 (by decide)).trans ((hreg04 .x18 (by decide)).trans h18))
              (by rw [hs5, SymState.toState_getReg]; simp [sgSymFtsNext.res, RegFile.get, E.eval, BinOp.eval, hs4_19, hadd1])
              ((hregN .x20 (by decide)).trans hs4_20)
              ((hmem05_h ADDR_HBUF (by decide) (by decide)).trans hh0)
              ((hmem05_h (ADDR_HBUF + 8#64) (by decide) (by decide)).trans hh8)
              ((hmem05_h (ADDR_HBUF + 24#64) (by decide) (by decide)).trans hh24)
              ((hmem05_h (ADDR_HBUF + 32#64) (by decide) (by decide)).trans hm0)
              ((hmem05_h (ADDR_HBUF + 40#64) (by decide) (by decide)).trans hm8)
              ((hmem05_h (ADDR_HBUF + 48#64) (by decide) (by decide)).trans hm16)
              ((hmem05_h (ADDR_HBUF + 56#64) (by decide) (by decide)).trans hm24)
              (hro2.of_getMem_eq fun a _ => (hmemN a).trans (hmem24 a))
            refine (SimRun.steps_then (((hstJC.trans hstC).trans hstBr).trans hstN) hrec).conseq
              (by simp only [sgSymFtsBr.res, sgSymFtsNext.res]; omega) ?_
            rintro t out c2 ⟨c2', hP2, _, hc2_eq⟩ _
            obtain ⟨h1, h2', h3, h4, h5, h6, h7, h8', h9', h10, hmem5t, hm2⟩ := hP2
            rw [hc1_eq, hc2_eq]
            simp only [ExecCost.add, sgSymFtsPre.res, sgSymFtsBr.res, sgSymFtsNext.res,
              ORACLE_QUERY_RISCV_CYCLES, reqHMsgFolded, qBlock1, Query.blocks] at h3 h4 h5 h6 ⊢
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
              h7, h8', h9', h10, fun a ha => (hmem5t a ha).trans ((hmemN a).trans (hmem04 a ha)), hm2⟩)).conseq
      (by simp only [sgSymFtsPre.res]; omega) (fun _ _ _ h _ => h)

/-! ### Section 4: `SigInMem` Assembly from `bgs_sign` + `ht_sign` -/

private theorem sigInMem_of_bgs_ht (t : MachineState) (salt : Salt) (bgs : BgsSignRes)
    (htFn : (l : Fin 4) → HtLayerSig l)
    (hs0 : t.getMem ADDR_SALT = saltLo salt)
    (hs8 : t.getMem (ADDR_SALT + 8#64) = saltHi salt)
    (hs16 : t.getMem (ADDR_SALT + 16#64) = BitVec.ofNat 64 (saltTop1 salt))
    (hu0 : NarrNodeC t 135 bgs.uPath0)
    (hup : ∀ j : Fin 5, NarrNodeM t (136 + j.val) (bgs.uPath j))
    (hbgs : ∀ ri : Fin 12, BgsRoundNarr t ri (bgs.roundRes ri))
    (hhtW : ∀ l ch, NarrNodeC t (htWotsBase l + ch.val) ((htFn l).wots ch))
    (hhtA : ∀ l j, NarrNodeM t (htAuthBase l + j.val) ((htFn l).auth j))
    (hhtC : ∀ l, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (htFn l).ctr.toNat) :
    SigInMem t (sigFromBgsHt salt bgs htFn) := by
  refine ⟨fun i => ?_, fun j => ?_, hs0, hs8, hs16, fun l => ?_⟩
  · -- `NarrNodeC t i.val (sigChainNode (sigFromBgsHt ...) i)`
    have hi := i.isLt; unfold N_CHAIN at hi
    unfold sigChainNode sigFromBgsHt; dsimp only
    by_cases h0 : i.val < 4
    · rw [dif_pos h0]
      have h := (hbgs ⟨0, by decide⟩).2 ⟨i.val, h0⟩ (by unfold rowDepth; simp; omega)
      simpa [bgsEdgeBase] using h
    · rw [dif_neg h0]
      by_cases h1 : i.val < 20
      · rw [dif_pos h1]
        set r := (i.val - 4) / 4
        set d := (i.val - 4) % 4
        have hr : r < 4 := by omega
        have hd : d < 4 := Nat.mod_lt _ (by decide)
        have h := (hbgs ⟨r + 1, by omega⟩).2 ⟨d, hd⟩ (by unfold rowDepth; simp [show r + 1 ≠ 11 by omega]; omega)
        have hbase : bgsEdgeBase ⟨r + 1, by omega⟩ + d = i.val := by
          have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
          rcases this with h' | h' | h' | h' <;> simp [h', bgsEdgeBase] <;> omega
        simpa only [hbase] using h
      · rw [dif_neg h1]
        by_cases h2 : i.val = 20
        · rw [dif_pos h2]
          have h := (hbgs ⟨5, by decide⟩).1 (by decide)
          simpa [h2, bgsEdgeBase] using h
        · rw [dif_neg h2]
          by_cases h3 : i.val < 25
          · rw [dif_pos h3]
            have h := (hbgs ⟨5, by decide⟩).2 ⟨i.val - 21, by omega⟩ (by unfold rowDepth; simp; omega)
            have hbase : bgsEdgeBase ⟨5, by decide⟩ + (i.val - 21) = i.val := by simp [bgsEdgeBase]; omega
            simpa only [hbase] using h
          · rw [dif_neg h3]
            by_cases h4 : i.val < 45
            · rw [dif_pos h4]
              set r := (i.val - 25) / 4
              set d := (i.val - 25) % 4
              have hr : r < 5 := by omega
              have hd : d < 4 := Nat.mod_lt _ (by decide)
              have h := (hbgs ⟨r + 6, by omega⟩).2 ⟨d, hd⟩ (by unfold rowDepth; simp [show r + 6 ≠ 11 by omega]; omega)
              have hbase : bgsEdgeBase ⟨r + 6, by omega⟩ + d = i.val := by
                have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
                rcases this with h' | h' | h' | h' | h' <;> simp [h', bgsEdgeBase] <;> omega
              simpa only [hbase] using h
            · rw [dif_neg h4]
              by_cases h5 : i.val = 45
              · rw [dif_pos h5]
                have h := (hbgs ⟨11, by decide⟩).1 (by decide)
                simpa [h5, bgsEdgeBase] using h
              · rw [dif_neg h5]
                by_cases h6 : i.val < 49
                · rw [dif_pos h6]
                  have h := (hbgs ⟨11, by decide⟩).2 ⟨i.val - 46, by omega⟩ (by unfold rowDepth; simp; omega)
                  have hbase : bgsEdgeBase ⟨11, by decide⟩ + (i.val - 46) = i.val := by simp [bgsEdgeBase]; omega
                  simpa only [hbase] using h
                · rw [dif_neg h6]
                  by_cases h7 : i.val < 72
                  · rw [dif_pos h7]
                    have h := hhtW ⟨0, by decide⟩ ⟨i.val - 49, by change i.val - 49 < 23; omega⟩
                    have hbase : htWotsBase ⟨0, by decide⟩ + (i.val - 49) = i.val := by simp [htWotsBase]; omega
                    simpa only [hbase] using h
                  · rw [dif_neg h7]
                    by_cases h8 : i.val < 94
                    · rw [dif_pos h8]
                      have h := hhtW ⟨1, by decide⟩ ⟨i.val - 72, by change i.val - 72 < 22; omega⟩
                      have hbase : htWotsBase ⟨1, by decide⟩ + (i.val - 72) = i.val := by simp [htWotsBase]; omega
                      simpa only [hbase] using h
                    · rw [dif_neg h8]
                      by_cases h9 : i.val < 115
                      · rw [dif_pos h9]
                        have h := hhtW ⟨2, by decide⟩ ⟨i.val - 94, by change i.val - 94 < 21; omega⟩
                        have hbase : htWotsBase ⟨2, by decide⟩ + (i.val - 94) = i.val := by simp [htWotsBase]; omega
                        simpa only [hbase] using h
                      · rw [dif_neg h9]
                        by_cases h10 : i.val < 135
                        · rw [dif_pos h10]
                          have h := hhtW ⟨3, by decide⟩ ⟨i.val - 115, by change i.val - 115 < 20; omega⟩
                          have hbase : htWotsBase ⟨3, by decide⟩ + (i.val - 115) = i.val := by simp [htWotsBase]; omega
                          simpa only [hbase] using h
                        · rw [dif_neg h10]
                          have h135 : i.val = 135 := by omega
                          simpa only [h135] using hu0
  · -- `NarrNodeM t (N_CHAIN + j.val) (sigMerkleNode (sigFromBgsHt ...) j)`
    have hj := j.isLt; unfold N_MERKLE at hj
    unfold sigMerkleNode sigFromBgsHt; dsimp only
    by_cases h0 : j.val < 5
    · rw [dif_pos h0]; exact hup ⟨j.val, h0⟩
    · rw [dif_neg h0]
      by_cases h1 : j.val < 15
      · rw [dif_pos h1]
        have h := hhtA ⟨0, by decide⟩ ⟨j.val - 5, by change j.val - 5 < 10; omega⟩
        have hbase : htAuthBase ⟨0, by decide⟩ + (j.val - 5) = N_CHAIN + j.val := by simp [htAuthBase, N_CHAIN]; omega
        simpa only [hbase] using h
      · rw [dif_neg h1]
        by_cases h2 : j.val < 25
        · rw [dif_pos h2]
          have h := hhtA ⟨1, by decide⟩ ⟨j.val - 15, by change j.val - 15 < 10; omega⟩
          have hbase : htAuthBase ⟨1, by decide⟩ + (j.val - 15) = N_CHAIN + j.val := by simp [htAuthBase, N_CHAIN]; omega
          simpa only [hbase] using h
        · rw [dif_neg h2]
          by_cases h3 : j.val < 34
          · rw [dif_pos h3]
            have h := hhtA ⟨2, by decide⟩ ⟨j.val - 25, by change j.val - 25 < 9; omega⟩
            have hbase : htAuthBase ⟨2, by decide⟩ + (j.val - 25) = N_CHAIN + j.val := by simp [htAuthBase, N_CHAIN]; omega
            simpa only [hbase] using h
          · rw [dif_neg h3]
            have h := hhtA ⟨3, by decide⟩ ⟨j.val - 34, by change j.val - 34 < 8; omega⟩
            have hbase : htAuthBase ⟨3, by decide⟩ + (j.val - 34) = N_CHAIN + j.val := by simp [htAuthBase, N_CHAIN]; omega
            simpa only [hbase] using h
  · -- `ADDR_CTRS + 8 * l`
    rw [hhtC l]; exact bv_ofNat_toNat_eq_zeroExtend (by fin_cases l <;> decide) (htFn l).ctr

/-! ### Section 5: Full `sign_execSim` & Exported Signing Refinement Theorems -/

set_option maxHeartbeats 800000 in
theorem sign_execSim (sk : SecretKey) (msg : Message) :
    ExecSim
      (fun exec out blks calls =>
        exec.exit = (if out.2.2.isSome then .success else .failure) ∧
        (∀ sig, out.2.2 = some sig → readOutput submission.sizes submission.layout .sign exec.state = encodeSig sig) ∧
        exec.compressions = out.1 ∧
        exec.cycles < CYCLE_LIMIT ∧
        blks = out.1 ∧
        out.2.1 ≤ calls)
      (Riscv.execute signImage CYCLE_LIMIT (initialState submission .sign (sk, msg)))
      (signIdeal sk msg) := by
  set s0 := initialState submission .sign (sk, msg) with hs0
  obtain ⟨hs0_pc, hro0, hden0, hsk0, hprf0, hprf8, hm0, hm8, hm16, hm24⟩ := sign_init_mem sk msg
  -- Helper: `[64..66]` fail-halt (`t0 = 1, a0 = 1, ecall`)
  have hfailHalt : ∀ (u : MachineState), u.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 64) →
      ∃ v, Steps signImage u 2 2 v ∧
        fetch signImage v = some (.base .ECALL) ∧ v.getReg .x5 = 1#64 ∧ v.getReg .x10 = 1#64 := fun u hupc => by
    have hst := symRun_reloc sgSymFail sgIndepFail (sgSub 64 2 sgBlkFail rfl (by decide)) u hupc
      (by simp [Result.obligs, sgSymFail.res, Oblig.all])
    set v := sgSymFail.res.st.toState u (sgSymFail.res.pc.eval u + ((0x1000#64 + BitVec.ofNat 64 (4 * 64)) - 0x1000#64)) with hv
    have hv_pc : v.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 66) := by rw [hv, SymState.toState_pc]; simp only [sgSymFail.res, E.eval]; decide
    refine ⟨v, Steps.of_eq hst (by simp [sgSymFail.res]) (by simp [sgSymFail.res]),
      by rw [CodeAt.fetch_at codeAt_SG_start 66 0x00000073#32 rfl v hv_pc, decode_ecall],
      by rw [hv, SymState.toState_getReg]; simp [sgSymFail.res, RegFile.get, E.eval],
      by rw [hv, SymState.toState_getReg]; simp [sgSymFail.res, RegFile.get, E.eval]⟩
  -- 1a. `[0]` `jal zero, sg_entry_shim`, the shim `[341..344]` (`sp = DATA_BASE`, `t0 = 0x1000`: the leader's
  -- word 0, replayed) and `jal zero, 0x1004`
  obtain ⟨s0s, hstEnt, hs0s_pc', hs0s_2, hs0s_5, -, hmem0s⟩ := F5d.sign_entry_shim s0 hs0_pc
  have hs0s_pc : s0s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by rw [hs0s_pc']; decide
  -- 1c. `[1..20]` Prepare `PRF_MSG` (from `t0 = 0x1000`) + `[21]` ECALL
  set s1 := sgSymPrf.res.st.toState s0s (sgSymPrf.res.pc.eval s0s) with hs1
  have hstPrfC : Steps signImage s0s sgSymPrf.res.steps sgSymPrf.res.cycles s1 := by
    have h := (symRunAux_sound {} signImage s0s sgBlkPrf (0x1000#64 + BitVec.ofNat 64 (4 * 1)) 26 sgPrfInit
      sgSymPrf.res sgSymPrf (sgSub 1 20 sgBlkPrf rfl (by decide))
      ((Oblig.all_iff s0s _).mp
        (show sgSymPrf.res.obligs s0s by simp [Result.obligs, sgSymPrf.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]))).1
    rw [sgPrfInit_toState s0s _ hs0s_5 hs0s_pc] at h
    exact h
  have hstPrf := hstEnt.trans hstPrfC
  have hs1_pc : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 21) := by rw [hs1, SymState.toState_pc]; simp only [sgSymPrf.res, E.eval]; decide
  have hregPrf : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s0s s1 := SymState.regsPreserved (by decide) s0s _
  have hmemPrfC : MemEqOutside hashBufRange s0s s1 := by
    rw [hs1]; apply SymState.memEqOutside s0s _
    intro kv hkv a ha; have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [sgSymPrf.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq; have := congrArg BitVec.toNat heq; simp at h0 this; omega)
  have hmemPrf : MemEqOutside hashBufRange s0 s1 := fun a ha => (hmemPrfC a ha).trans (hmem0s a)
  have hprf0s : s0s.getMem 0x10#64 = (skPrfOf sk).1 := (hmem0s _).trans hprf0
  have hprf8s : s0s.getMem 0x18#64 = (skPrfOf sk).2 := (hmem0s _).trans hprf8
  have hm0s : s0s.getMem 0x30#64 = msg.extractLsb' 0 64 := (hmem0s _).trans hm0
  have hm8s : s0s.getMem 0x38#64 = msg.extractLsb' 64 64 := (hmem0s _).trans hm8
  have hm16s : s0s.getMem 0x40#64 = msg.extractLsb' 128 64 := (hmem0s _).trans hm16
  have hm24s : s0s.getMem 0x48#64 = msg.extractLsb' 192 64 := (hmem0s _).trans hm24
  have hf_prf : fetch signImage s1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_SG_start 21 0x00000073#32 rfl s1 hs1_pc, decode_ecall]
  have hs1_5 : s1.getReg .x5 = 0#64 := by rw [hs1, SymState.toState_getReg]; simp [sgSymPrf.res, RegFile.get, E.eval]
  have hs1_10 : s1.getReg .x10 = ADDR_HBUF := by rw [hs1, SymState.toState_getReg]; simp [sgSymPrf.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs1_11 : s1.getReg .x11 = 64#64 := by rw [hs1, SymState.toState_getReg]; simp [sgSymPrf.res, RegFile.get, E.eval]
  have hs1_12 : s1.getReg .x12 = ADDR_HOUT := by rw [hs1, SymState.toState_getReg]; simp [sgSymPrf.res, RegFile.get, E.eval, ADDR_HOUT]
  have hv_prf : hashArgumentsValid s1 = true :=
    hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 hs1_10 hs1_11 hs1_12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq_prf : hashInput s1 = reqPrfMsg (skPrfOf sk) msg := by
    unfold reqPrfMsg
    apply hashInput_eq_qBlock1 s1 ADDR_HBUF hs1_10 hs1_11 (by decide) (by decide)
    · rw [hs1, SymState.toState_getMem]; simp [sgSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    · rw [hs1, SymState.toState_getMem]; simp [sgSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    · rw [hs1, SymState.toState_getMem]; simp [sgSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hprf0s]
    · rw [hs1, SymState.toState_getMem]; simp [sgSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hprf8s]
    · rw [hs1, SymState.toState_getMem]; simp [sgSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hm0s]
    · rw [hs1, SymState.toState_getMem]; simp [sgSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hm8s]
    · rw [hs1, SymState.toState_getMem]; simp [sgSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hm16s]
    · rw [hs1, SymState.toState_getMem]; simp [sgSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hm24s]
  have hs1_msg : s1.getMem (ADDR_HBUF + 32#64) = msg.extractLsb' 0 64 ∧
      s1.getMem (ADDR_HBUF + 40#64) = msg.extractLsb' 64 64 ∧
      s1.getMem (ADDR_HBUF + 48#64) = msg.extractLsb' 128 64 ∧
      s1.getMem (ADDR_HBUF + 56#64) = msg.extractLsb' 192 64 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [hs1, SymState.toState_getMem]; simp [sgSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hm0s, hm8s, hm16s, hm24s])
  rw [signIdeal_eq]
  have hsim : SimRun signImage s0
      (qQuery (reqPrfMsg (skPrfOf sk) msg) >>= fun prfAns =>
      let baseSalt := saltOf prfAns
      ftsWalkIdeal baseSalt msg (FTS_MAX_CTR + 1) 0 0 >>= fun fts =>
      match fts.2 with
      | none => pure (1 + fts.1, 1 + fts.1, (none : Option Sig))
      | some (walkIdx, hmsg) =>
        let salt := foldSalt baseSalt walkIdx
        let dec := decodeHMsg hmsg
        bgsSignIdeal (skSeedOf sk) dec >>= fun bgs =>
        htSignIdeal (skSeedOf sk) dec.pos.val bgs.root >>= fun ht =>
        match ht.2.2 with
        | none => pure (1 + fts.1 + BGS_SIGN_BLOCKS + ht.1, 1 + fts.1 + ht.2.1, (none : Option Sig))
        | some htFn =>
          pure (1 + fts.1 + BGS_SIGN_BLOCKS + ht.1, 1 + fts.1 + ht.2.1, some (sigFromBgsHt salt bgs htFn)))
      10000000000
      (fun t out c =>
        fetch signImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        t.getReg .x10 = (if out.2.2.isSome then 0#64 else 1#64) ∧
        (∀ sig, out.2.2 = some sig → readBuffer t 80 SIG_BYTES = encodeSig sig) ∧
        c.blocks = out.1 ∧
        out.2.1 ≤ c.calls ∧
        c.steps ≤ 10000000000 ∧
        c.cycles ≤ 35000000000) := by
    refine (SimRun.bind_flat (SimRun.steps_then hstPrf (SimRun.of_hash hf_prf hs1_5 hv_prf hq_prf))
      (m₂ := 9900000000) (fun s2 prfAns c1 hP1 _ => by
        obtain ⟨c1', ⟨rfl, rfl⟩, _, hc1_eq⟩ := hP1
        set baseSalt := saltOf prfAns
        have hs2_pc : (writeHash s1 prfAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 22) := by rw [writeHash_pc, hs1_pc]; decide
        have hmem02 : MemEqOutside hashBufRange s0 (writeHash s1 prfAns) := fun a ha => by
          have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
          rw [writeHash_getMem_ne s1 prfAns a, hmemPrf a ha]
          all_goals (rw [hs1_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at h0 this; omega)
        have hw2 := writeHash_getMem_words s1 prfAns; rw [hs1_12] at hw2
        obtain ⟨hspLo, hspHi, hspTop⟩ := saltOf_parts prfAns
        -- 2. `[22..35]` Salt init
        have hstSI := symRun_reloc sgSymSaltInit sgIndepSaltInit (sgSub 22 14 sgBlkSaltInit rfl (by decide))
          (writeHash s1 prfAns) hs2_pc (by simp [Result.obligs, sgSymSaltInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
        set s3 := sgSymSaltInit.res.st.toState (writeHash s1 prfAns)
          (sgSymSaltInit.res.pc.eval (writeHash s1 prfAns) + ((0x1000#64 + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hs3
        have hs3_pc : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 36) := by rw [hs3, SymState.toState_pc]; simp only [sgSymSaltInit.res, E.eval]; decide
        have hregSI : RegsPreserved [.x5, .x6, .x8, .x9, .x18, .x19, .x20] (writeHash s1 prfAns) s3 := SymState.regsPreserved (by decide) _ _
        have hmemSI : MemEqOutside [(0x1000, 0x1020)] (writeHash s1 prfAns) s3 := by
          rw [hs3]; apply SymState.memEqOutside _ _
          intro kv hkv a ha; have h0 := ha (0x1000, 0x1020) (by simp)
          simp only [sgSymSaltInit.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl <;>
            (intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq; have := congrArg BitVec.toNat heq; simp at h0 this; omega)
        have hmem03 : MemEqOutside hashBufRange s0 s3 := fun a ha => by
          have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
          rw [hmemSI a (fun rng hrng => by simp at hrng; subst hrng; omega), hmem02 a ha]
        have hmem13_msg : ∀ a : Word, 0x1020 ≤ a.toNat → a.toNat < 0x1040 → s3.getMem a = s1.getMem a := fun a h1 h2 => by
          rw [hmemSI a (fun rng hrng => by simp at hrng; subst hrng; right; omega), writeHash_getMem_ne s1 prfAns a]
          all_goals (rw [hs1_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
        have hsk3 : SkSeedInMem s3 (skSeedOf sk) := hsk0.of_memEqOutside hmem03 (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; decide)
        have hro3 : RodataAt s3 := hro0.of_memEqOutside hmem03 (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; decide)
        have hden3 : F5d.DenseAt s3 := hden0.of_memEq hmem03 (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; decide)
        -- 3. `[36..49]` FTS folded salt-walk loop
        have hfts := fts_walk_spec baseSalt msg (FTS_MAX_CTR + 1) 0 0 (by decide) (by omega) s3 hs3_pc
          ((hregSI .x2 (by decide)).trans (by rw [writeHash_getReg, hregPrf .x2 (by decide), hs0s_2]))
          (by rw [hs3, SymState.toState_getReg]; simp [sgSymSaltInit.res, RegFile.get, E.eval, Addr.eval, show (4160#64 : Word) = ADDR_HOUT from rfl, hw2.1, baseSalt, hspLo])
          (by rw [hs3, SymState.toState_getReg]; simp [sgSymSaltInit.res, RegFile.get, E.eval, Addr.eval, show (4168#64 : Word) = ADDR_HOUT + 8#64 from rfl, hw2.2.1, baseSalt, hspHi])
          (by rw [hs3, SymState.toState_getReg]; simp [sgSymSaltInit.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, show (4176#64 : Word) = ADDR_HOUT + 16#64 from rfl, hw2.2.2.1, baseSalt, hspTop])
          (by rw [hs3, SymState.toState_getReg]; simp [sgSymSaltInit.res, RegFile.get, E.eval])
          (by rw [hs3, SymState.toState_getReg]; simp [sgSymSaltInit.res, RegFile.get, E.eval, FTS_MAX_CTR])
          (by rw [hs3, SymState.toState_getMem]
              simp only [sgSymSaltInit.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, BitVec.add_zero,
                show (4176#64 : Word) = ADDR_HOUT + 16#64 from rfl, hw2.2.2.1, ← hspTop,
                show (8#64 : Word).toNat % 64 = 8 from rfl, ↓reduceIte]
              exact w0HMsgFolded_rv64 baseSalt)
          (by rw [hs3, SymState.toState_getMem]; simp [sgSymSaltInit.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
          (by rw [hs3, SymState.toState_getMem]; simp [sgSymSaltInit.res, memEval, Addr.eval, E.eval, ADDR_HBUF, show (4168#64 : Word) = ADDR_HOUT + 8#64 from rfl, hw2.2.1, baseSalt, hspHi])
          ((hmem13_msg (ADDR_HBUF + 32#64) (by decide) (by decide)).trans hs1_msg.1)
          ((hmem13_msg (ADDR_HBUF + 40#64) (by decide) (by decide)).trans hs1_msg.2.1)
          ((hmem13_msg (ADDR_HBUF + 48#64) (by decide) (by decide)).trans hs1_msg.2.2.1)
          ((hmem13_msg (ADDR_HBUF + 56#64) (by decide) (by decide)).trans hs1_msg.2.2.2)
          hro3
        refine (SimRun.bind_flat (SimRun.steps_then hstSI hfts) (m₂ := 8600000000) (fun s4 fts c2 hP2 _ => by
          obtain ⟨c2', ⟨_, hfts_le, hc2_blk, hc2_cal, hc2_st, hc2_cyc, hs4_2, hs4_8, hs4_9, hs4_18, hmem34, hfts_m⟩, _, hc2_eq⟩ := hP2
          cases hfm : fts.2 with
          | none =>
            rw [hfm] at hfts_m
            obtain ⟨t, hstF, hft, ht5, ht10⟩ := hfailHalt s4 hfts_m
            refine (SimRun.of_steps_val (1 + fts.1, 1 + fts.1, (none : Option Sig)) hstF).conseq (by omega) ?_
            rintro t' out' c3 ⟨rfl, rfl, rfl⟩ _
            rw [hc1_eq, hc2_eq]
            simp only [ExecCost.add, sgSymPrf.res, sgSymSaltInit.res, ORACLE_QUERY_RISCV_CYCLES, reqPrfMsg, qBlock1, Query.blocks,
              Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, FTS_MAX_CTR] at hc2_blk hc2_cal hc2_st hc2_cyc hfts_le ⊢
            exact ⟨hft, ht5, ht10, (fun _ h => by cases h), by omega, by omega, by omega, by omega⟩
          | some p =>
            rcases p with ⟨walkIdx, hmsg⟩; rw [hfm] at hfts_m
            obtain ⟨hs4_pc, hs4_19, hdig0, hdig8, hdig16, hdig24⟩ := hfts_m
            set salt := foldSalt baseSalt walkIdx
            set dec := decodeHMsg hmsg
            have hsk4 : SkSeedInMem s4 (skSeedOf sk) := hsk3.of_memEqOutside hmem34 (fun rng hrng => by simp at hrng; subst hrng; decide)
            have hro4 : RodataAt s4 := hro3.of_memEqOutside hmem34 (fun rng hrng => by simp at hrng; subst hrng; decide)
            have hden4 : F5d.DenseAt s4 := hden3.of_memEq hmem34 (fun rng hrng => by simp at hrng; subst hrng; decide)
            -- 4. `[50..55]` Store `salt` to `ADDR_SALT`
            have hstSS := symRun_reloc sgSymSaltStore sgIndepSaltStore (sgSub 50 6 sgBlkSaltStore rfl (by decide)) s4 hs4_pc
              (by simp [Result.obligs, sgSymSaltStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
            set s5 := sgSymSaltStore.res.st.toState s4 (sgSymSaltStore.res.pc.eval s4 + ((0x1000#64 + BitVec.ofNat 64 (4 * 50)) - 0x1000#64)) with hs5
            have hs5_pc : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 56) := by rw [hs5, SymState.toState_pc]; simp only [sgSymSaltStore.res, E.eval]; decide
            have hregSS : RegsPreserved [.x5, .x6] s4 s5 := SymState.regsPreserved (by decide) s4 _
            have hmemSS : MemEqOutside [(ADDR_SALT.toNat, ADDR_SALT.toNat + 24)] s4 s5 := by
              rw [hs5]; apply SymState.memEqOutside s4 _
              intro kv hkv a ha; have h0 := ha (ADDR_SALT.toNat, ADDR_SALT.toNat + 24) (by simp)
              simp only [sgSymSaltStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
              rcases hkv with rfl | rfl | rfl <;>
                (intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq; have := congrArg BitVec.toNat heq; simp [ADDR_SALT] at h0 this; omega)
            have hsalt5 : s5.getMem ADDR_SALT = saltLo salt ∧ s5.getMem (ADDR_SALT + 8#64) = saltHi salt ∧
                s5.getMem (ADDR_SALT + 16#64) = BitVec.ofNat 64 (saltTop1 salt) := by
              have hsl : saltLo salt = saltLo baseSalt ^^^ BitVec.ofNat 64 walkIdx := saltLo_mkSalt ..
              have hsh : saltHi salt = saltHi baseSalt := saltHi_mkSalt ..
              have hst : saltTop1 salt = saltTop1 baseSalt := by unfold saltTop1 salt foldSalt; rw [saltTop1_mkSalt]
              refine ⟨?_, ?_, ?_⟩
              · rw [hs5, SymState.toState_getMem]; simp [sgSymSaltStore.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_SALT, hs4_8, hs4_19, hsl]
              · rw [hs5, SymState.toState_getMem]; simp [sgSymSaltStore.res, memEval, Addr.eval, E.eval, ADDR_SALT, hs4_9, hsh]
              · rw [hs5, SymState.toState_getMem]; simp [sgSymSaltStore.res, memEval, Addr.eval, E.eval, ADDR_SALT, hs4_18, hst]
            have hsk5 : SkSeedInMem s5 (skSeedOf sk) := hsk4.of_memEqOutside hmemSS (fun rng hrng => by simp at hrng; subst hrng; decide)
            have hro5 : RodataAt s5 := hro4.of_memEqOutside hmemSS (fun rng hrng => by simp at hrng; subst hrng; decide)
            have hden5 : F5d.DenseAt s5 := hden4.of_memEq hmemSS (fun rng hrng => by simp at hrng; subst hrng; decide)
            have hs5_2 : s5.getReg .x2 = DATA_BASE := (hregSS .x2 (by decide)).trans hs4_2
            -- 5. `[56]` JAL `decode_hmsg`
            have hfjD : fetch signImage s5 = some (.base (.JAL .x1 660#21)) := by
              rw [CodeAt.fetch_at codeAt_SG_start 56 0x294000ef#32 rfl s5 hs5_pc]; rfl
            have hstJD := Steps.of_jal_ra hfjD
            set s5a := (s5.setReg .x1 (s5.pc + 4#64)).setPC (s5.pc + signExtend21 660#21) with hs5a
            have hdig5 : ∀ off : Nat, off < 32 → s5a.getMem (ADDR_DIG + BitVec.ofNat 64 off) = s4.getMem (ADDR_DIG + BitVec.ofNat 64 off) := fun off hoff => by
              rw [hs5a, jal_getMem, hmemSS _ (fun rng hrng => by simp at hrng; subst hrng; left; simp [ADDR_DIG, ADDR_SALT, BitVec.toNat_add]; omega)]
            obtain ⟨stD, cycD, s6, hstD_le, hcycD_le, hstD, hs6_pc, hdec6, hregD, hmemD⟩ :=
              decodeHMsg_spec codeAt_SG_unrank_shape codeAt_SG_decode_hmsg s5a
                (rodataAt_of_memEq hro5 fun _ => rfl) (by change s5.pc + _ = _; rw [hs5_pc]; decide)
                DATA_BASE (by rw [hs5a, jal_getReg_ne _ _ _ (by decide), hs5_2]) (by decide) (by decide) (by decide)
                hmsg ((hdig5 0 (by decide)).trans (by simpa using hdig0)) ((hdig5 8 (by decide)).trans hdig8)
                ((hdig5 16 (by decide)).trans hdig16) ((hdig5 24 (by decide)).trans hdig24)
            have hs6_pc' : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 57) := by rw [hs6_pc, hs5a, jal_getReg_x1, hs5_pc]; decide
            have hs6_2 : s6.getReg .x2 = DATA_BASE := by rw [hregD .x2 (by decide), hs5a, jal_getReg_ne _ _ _ (by decide), hs5_2]
            have hmem56 : MemEqOutside [(0x1100, 0x1500), (DATA_BASE.toNat - 64, DATA_BASE.toNat)] s5 s6 := fun a ha => by
              rw [hmemD a ha, hs5a, jal_getMem]
            have hsk6 : SkSeedInMem s6 (skSeedOf sk) := hsk5.of_memEqOutside hmem56 (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
            have hro6 : RodataAt s6 := hro5.of_memEqOutside hmem56 (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
            have hden6 : F5d.DenseAt s6 := hden5.of_memEq hmem56 (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
            have hsalt6 : s6.getMem ADDR_SALT = saltLo salt ∧ s6.getMem (ADDR_SALT + 8#64) = saltHi salt ∧
                s6.getMem (ADDR_SALT + 16#64) = BitVec.ofNat 64 (saltTop1 salt) := by
              have hdisj : ∀ off : Nat, off < 24 → s6.getMem (ADDR_SALT + BitVec.ofNat 64 off) = s5.getMem (ADDR_SALT + BitVec.ofNat 64 off) := fun off hoff =>
                hmem56 _ (fun rng hrng => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl <;> (left; simp only [ADDR_SALT, DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
              exact ⟨(show s6.getMem ADDR_SALT = s5.getMem ADDR_SALT by simpa using hdisj 0 (by decide)).trans hsalt5.1, (hdisj 8 (by decide)).trans hsalt5.2.1, (hdisj 16 (by decide)).trans hsalt5.2.2⟩
            -- 6. `[57]` JAL `bgs_sign`
            have hfjB : fetch signImage s6 = some (.base (.JAL .x1 3696#21)) := by
              rw [CodeAt.fetch_at codeAt_SG_start 57 0x671000ef#32 rfl s6 hs6_pc']; rfl
            have hstJB := Steps.of_jal_ra hfjB
            set s6a := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 3696#21) with hs6a
            have hbgs := bgsSign_spec (skSeedOf sk) dec s6a
              (by change s6.pc + _ = _; rw [hs6_pc']; decide)
              (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6_2])
              (hsk6.of_memEqOutside (ranges := []) (fun _ _ => rfl) (fun _ h => by cases h))
              (rodataAt_of_memEq hro6 fun _ => rfl)
              (hdec6.of_memEqOutside (ranges := []) (fun _ _ => rfl) (fun _ h => by cases h))
            refine (SimRun.bind_flat (SimRun.steps_then ((((hstSS.trans hstJD).trans hstD).trans hstJB)) hbgs)
              (m₂ := 8510000000) (fun s7 bgs c3 hP3 _ => by
                obtain ⟨c3', ⟨hs7_pc, hs7_2, hcl7, hu0_7, hup_7, hbgs_7, hregB, hmemB, hc3_st, hc3_cyc, hc3_blk⟩, _, hc3_eq⟩ := hP3
                have hs7_pc' : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 58) := by rw [hs7_pc, hs6a, jal_getReg_x1, hs6_pc']; decide
                have hmem67 : MemEqOutside bgsSignMemRanges s6 s7 := fun a ha => by rw [hmemB a ha, hs6a, jal_getMem]
                have hpos7 : s7.getMem ADDR_POS = BitVec.ofNat 64 dec.pos.val := by
                  rw [hmem67 ADDR_POS (fun rng hrng => by
                    unfold bgsSignMemRanges at hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
                  exact hdec6.1
                have hsk7 : SkSeedInMem s7 (skSeedOf sk) := hsk6.of_memEqOutside hmem67 (fun rng hrng => by
                  unfold bgsSignMemRanges at hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
                have hro7 : RodataAt s7 := hro6.of_memEqOutside hmem67 (fun rng hrng => by
                  unfold bgsSignMemRanges at hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
                have hden7 : F5d.DenseAt s7 := hden6.of_memEq hmem67 (fun rng hrng => by
                  unfold bgsSignMemRanges at hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
                have hsalt7 : s7.getMem ADDR_SALT = saltLo salt ∧ s7.getMem (ADDR_SALT + 8#64) = saltHi salt ∧
                    s7.getMem (ADDR_SALT + 16#64) = BitVec.ofNat 64 (saltTop1 salt) := by
                  have hdisj : ∀ off : Nat, off < 24 → s7.getMem (ADDR_SALT + BitVec.ofNat 64 off) = s6.getMem (ADDR_SALT + BitVec.ofNat 64 off) := fun off hoff =>
                    hmem67 _ (fun rng hrng => by
                      unfold bgsSignMemRanges at hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                        (simp only [ADDR_SALT, ADDR_CLAIM, ADDR_OSTACK, ADDR_NARR, ADDR_ROW_A, ADDR_TOP, BO_SP_FRAME, DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
                  exact ⟨(show s7.getMem ADDR_SALT = s6.getMem ADDR_SALT by simpa using hdisj 0 (by decide)).trans hsalt6.1, (hdisj 8 (by decide)).trans hsalt6.2.1, (hdisj 16 (by decide)).trans hsalt6.2.2⟩
                -- 7. `[58]` JAL `ht_sign`
                have hfjH : fetch signImage s7 = some (.base (.JAL .x1 4876#21)) := by
                  rw [CodeAt.fetch_at codeAt_SG_start 58 0x30c010ef#32 rfl s7 hs7_pc']; rfl
                have hstJH := Steps.of_jal_ra hfjH
                set s7a := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 4876#21) with hs7a
                have hht := htSign_spec (skSeedOf sk) dec.pos.val dec.pos.isLt bgs.root s7a
                  (by change s7.pc + _ = _; rw [hs7_pc']; decide)
                  (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7_2])
                  (by rw [hs7a, jal_getMem]; exact hpos7)
                  ⟨by rw [hs7a, jal_getMem]; exact hcl7.1, by rw [hs7a, jal_getMem]; exact hcl7.2.1,
                   by rw [hs7a, jal_getMem]; exact hcl7.2.2.1, by rw [hs7a, jal_getMem]; exact hcl7.2.2.2⟩
                  (hsk7.of_memEqOutside (ranges := []) (fun _ _ => rfl) (fun _ h => by cases h))
                  (rodataAt_of_memEq hro7 fun _ => rfl) (hden7.of_getMem_eq fun _ _ _ => rfl)
                refine (SimRun.bind_flat (SimRun.steps_then hstJH hht) (m₂ := 30010) (fun s8 ht c4 hP4 _ => by
                  obtain ⟨c4', ⟨hs8_pc, hs8_2, hs8_10, hc4_blk, hc4_cal, hc4_st, hc4_cyc, _, hmemH, hht_m⟩, _, hc4_eq⟩ := hP4
                  have hs8_pc' : s8.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 59) := by rw [hs8_pc, hs7a, jal_getReg_x1, hs7_pc']; decide
                  -- `[59]` `bne a0, zero, +20`
                  have hstHBr := symRun_reloc sgSymHtBr sgIndepHtBr (sgSub 59 1 sgBlkHtBr rfl (by decide)) s8 hs8_pc'
                    (by simp [Result.obligs, sgSymHtBr.res, Oblig.all])
                  set s9 := sgSymHtBr.res.st.toState s8 (sgSymHtBr.res.pc.eval s8 + ((0x1000#64 + BitVec.ofNat 64 (4 * 59)) - 0x1000#64)) with hs9
                  have hregHBr : ∀ r, s9.getReg r = s8.getReg r := fun r => by rw [hs9, SymState.toState_getReg]; cases r <;> rfl
                  have hmemHBr : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil sgMemNilHtBr s8 _
                  cases hhtm : ht.2.2 with
                  | none =>
                    have hs9_pc : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 64) := by
                      rw [hs9, SymState.toState_pc]; simp only [sgSymHtBr.res, E.eval, CmpOp.eval, bne, hs8_10, hhtm, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; decide
                    obtain ⟨t, hstF, hft, ht5, ht10⟩ := hfailHalt s9 hs9_pc
                    refine (SimRun.of_steps_val (1 + fts.1 + BGS_SIGN_BLOCKS + ht.1, 1 + fts.1 + ht.2.1, (none : Option Sig))
                      (hstHBr.trans hstF)).conseq (by simp only [sgSymHtBr.res]; omega) ?_
                    rintro t' out' c5 ⟨rfl, rfl, rfl⟩ _
                    rw [hc1_eq, hc2_eq, hc3_eq, hc4_eq]
                    simp only [ExecCost.add, sgSymPrf.res, sgSymSaltInit.res, sgSymSaltStore.res, sgSymHtBr.res,
                      ORACLE_QUERY_RISCV_CYCLES, reqPrfMsg, qBlock1, Query.blocks,
                      Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, FTS_MAX_CTR,
                      HT_SIGN_MAX_STEPS, HT_SIGN_MAX_CYCLES] at hc2_blk hc2_cal hc2_st hc2_cyc hc3_st hc3_cyc hc3_blk hc4_blk hc4_cal hc4_st hc4_cyc hfts_le ⊢
                    exact ⟨hft, ht5, ht10, (fun _ h => by cases h), by omega, by omega, by omega, by omega⟩
                  | some htFn =>
                    obtain ⟨hhtW, hhtA, hhtC, hhtLt⟩ := hht_m htFn hhtm
                    have hs9_pc : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 60) := by
                      rw [hs9, SymState.toState_pc]; simp only [sgSymHtBr.res, E.eval, CmpOp.eval, bne, hs8_10, hhtm, Option.isSome_some, ↓reduceIte]; decide
                    have hmem79 : MemEqOutside htSignMemRanges s7 s9 := fun a ha => by
                      rw [hmemHBr a, hmemH a ha, hs7a, jal_getMem]
                    have hsalt9 : s9.getMem ADDR_SALT = saltLo salt ∧ s9.getMem (ADDR_SALT + 8#64) = saltHi salt ∧
                        s9.getMem (ADDR_SALT + 16#64) = BitVec.ofNat 64 (saltTop1 salt) := by
                      have hdisj : ∀ off : Nat, off < 24 → s9.getMem (ADDR_SALT + BitVec.ofNat 64 off) = s7.getMem (ADDR_SALT + BitVec.ofNat 64 off) := fun off hoff =>
                        hmem79 _ (fun rng hrng => by
                          unfold htSignMemRanges at hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                          rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                            (simp only [ADDR_SALT, ADDR_NARR, ADDR_CTRS, ADDR_CLAIM, ADDR_AUTH0, ADDR_MSTACK, WL_SP_FRAME, DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
                      exact ⟨(show s9.getMem ADDR_SALT = s7.getMem ADDR_SALT by simpa using hdisj 0 (by decide)).trans hsalt7.1, (hdisj 8 (by decide)).trans hsalt7.2.1, (hdisj 16 (by decide)).trans hsalt7.2.2⟩
                    have hsig9 : SigInMem s9 (sigFromBgsHt salt bgs htFn) :=
                      sigInMem_of_bgs_ht s9 salt bgs htFn hsalt9.1 hsalt9.2.1 hsalt9.2.2
                        (narrNodeC_of_memEqOutside hu0_7 hmem79 (by decide) (fun rng hrng => by
                          unfold htSignMemRanges at hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                          rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                            (simp only [ADDR_NARR, ADDR_CTRS, ADDR_CLAIM, ADDR_AUTH0, ADDR_MSTACK, WL_SP_FRAME, DATA_BASE, BitVec.toNat_ofNat]; omega)))
                        (fun j => narrNodeM_of_memEqOutside (hup_7 j) hmem79 (by have := j.isLt; omega) (fun rng hrng => by
                          have hj := j.isLt
                          unfold htSignMemRanges at hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                          rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                            (simp only [ADDR_NARR, ADDR_CTRS, ADDR_CLAIM, ADDR_AUTH0, ADDR_MSTACK, WL_SP_FRAME, DATA_BASE, BitVec.toNat_ofNat]; omega)))
                        (fun ri => (hbgs_7 ri).of_memEqOutside hmem79 (fun rng hrng => by
                          have h49 := (bgsRoundNarr_bounds ri).2
                          unfold htSignMemRanges at hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                          rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                            (simp only [ADDR_NARR, ADDR_CTRS, ADDR_CLAIM, ADDR_AUTH0, ADDR_MSTACK, WL_SP_FRAME, DATA_BASE, BitVec.toNat_ofNat]; omega)))
                        (fun l ch => ⟨(hmemHBr _).trans (hhtW l ch).1, (hmemHBr _).trans (hhtW l ch).2.1, (hmemHBr _).trans (hhtW l ch).2.2⟩)
                        (fun l j => ⟨(hmemHBr _).trans (hhtA l j).1, (hmemHBr _).trans (hhtA l j).2.1, (hmemHBr _).trans (hhtA l j).2.2⟩)
                        (fun l => (hmemHBr _).trans (hhtC l))
                    have hctr9 : SigCodec.CtrInBounds (sigFromBgsHt salt bgs htFn) := by
                      unfold SigCodec.CtrInBounds sigFromBgsHt; dsimp only
                      have h2 := hhtLt ⟨2, by decide⟩; simp only [htCtrCap] at h2; omega
                    -- 8. `[60]` JAL `pack_sig`
                    have hfjP : fetch signImage s9 = some (.base (.JAL .x1 1560#21)) := by
                      rw [CodeAt.fetch_at codeAt_SG_start 60 0x618000ef#32 rfl s9 hs9_pc]; rfl
                    have hstJP := Steps.of_jal_ra hfjP
                    set s9a := (s9.setReg .x1 (s9.pc + 4#64)).setPC (s9.pc + signExtend21 1560#21) with hs9a
                    obtain ⟨stP, cycP, s10, hstP_le, hcycP_le, hstP, hs10_pc, hbuf10, _, _⟩ :=
                      packSig_spec (sigFromBgsHt salt bgs htFn) s9a
                        (by change s9.pc + _ = _; rw [hs9_pc]; decide)
                        (by rw [hs9a, jal_getReg_ne _ _ _ (by decide), hregHBr, hs8_2])
                        (SigInMem.of_memEqOutside (ranges := []) hsig9 (fun _ _ => rfl) (fun _ h => by cases h))
                        hctr9
                    have hs10_pc' : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 61) := by rw [hs10_pc, hs9a, jal_getReg_x1, hs9_pc]; decide
                    -- 9. `[61..62]` `t0 = 1, a0 = 0` -> `[63]` ECALL
                    have hstOk := symRun_reloc sgSymOk sgIndepOk (sgSub 61 2 sgBlkOk rfl (by decide)) s10 hs10_pc'
                      (by simp [Result.obligs, sgSymOk.res, Oblig.all])
                    set t := sgSymOk.res.st.toState s10 (sgSymOk.res.pc.eval s10 + ((0x1000#64 + BitVec.ofNat 64 (4 * 61)) - 0x1000#64)) with ht_def
                    have ht_pc : t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 63) := by rw [ht_def, SymState.toState_pc]; simp only [sgSymOk.res, E.eval]; decide
                    have hmemOk : ∀ a, t.getMem a = s10.getMem a := SymState.memEq_of_nil sgMemNilOk s10 _
                    have hbuf_t : readBuffer t 80 SIG_BYTES = encodeSig (sigFromBgsHt salt bgs htFn) := by
                      have hEq : readBuffer t 80 SIG_BYTES = readBuffer s10 80 SIG_BYTES := by
                        apply BitVec.eq_of_getLsbD_eq; intro bit hbit
                        rw [readBuffer_getLsbD t 80 SIG_BYTES bit hbit, readBuffer_getLsbD s10 80 SIG_BYTES bit hbit]
                        unfold MachineState.getByte; rw [hmemOk]
                      exact hEq.trans hbuf10
                    refine (SimRun.of_steps_val (1 + fts.1 + BGS_SIGN_BLOCKS + ht.1, 1 + fts.1 + ht.2.1, some (sigFromBgsHt salt bgs htFn))
                      (((hstHBr.trans hstJP).trans hstP).trans hstOk)).conseq
                      (by simp only [sgSymHtBr.res, sgSymOk.res]; omega) ?_
                    rintro t' out' c5 ⟨rfl, rfl, rfl⟩ _
                    rw [hc1_eq, hc2_eq, hc3_eq, hc4_eq]
                    simp only [ExecCost.add, sgSymPrf.res, sgSymSaltInit.res, sgSymSaltStore.res, sgSymHtBr.res, sgSymOk.res,
                      ORACLE_QUERY_RISCV_CYCLES, reqPrfMsg, qBlock1, Query.blocks,
                      Option.isSome_some, ↓reduceIte, Nat.sub_zero, FTS_MAX_CTR,
                      HT_SIGN_MAX_STEPS, HT_SIGN_MAX_CYCLES] at hc2_blk hc2_cal hc2_st hc2_cyc hc3_st hc3_cyc hc3_blk hc4_blk hc4_cal hc4_st hc4_cyc hfts_le ⊢
                    refine ⟨by rw [CodeAt.fetch_at codeAt_SG_start 63 0x00000073#32 rfl t ht_pc, decode_ecall],
                      by rw [ht_def, SymState.toState_getReg]; simp [sgSymOk.res, RegFile.get, E.eval],
                      by rw [ht_def, SymState.toState_getReg]; simp [sgSymOk.res, RegFile.get, E.eval],
                      (fun sig' hEq => by cases hEq; exact hbuf_t),
                      by omega, by omega, by omega, by omega⟩)).conseq
                  (by unfold HT_SIGN_MAX_STEPS; omega) (fun _ _ _ h _ => h))).conseq
              (by simp only [sgSymSaltStore.res]; omega) (fun _ _ _ h _ => h))).conseq
          (by simp only [sgSymSaltInit.res, FTS_MAX_CTR]; omega) (fun _ _ _ h _ => h))).conseq
      (by simp only [sgSymPrf.res]; omega) (fun _ _ _ h _ => h)
  exact hsim.halt (by decide : 10000000000 + 1 ≤ CYCLE_LIMIT) (fun t out c hP _ => by
    obtain ⟨hf, ht5, ht10, hbuf, hblk, hcal, _, hcyc⟩ := hP
    refine ⟨hf, ht5, ?_, ?_, hblk, by dsimp only; unfold CYCLE_LIMIT; omega, hblk, hcal⟩
    · cases h : out.2.2 <;> simp [ht10, h]
    · intro sig hEq; exact hbuf sig hEq)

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

private theorem hashCalls_run (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    Spec.hashCalls h (sub.run prog inp) =
      Spec.hashCalls h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp)) := by
  unfold Submission.run; rw [hashCalls_bind]; simp only [hashCalls_pure, Nat.add_zero]

private theorem allQueriesBounded_run (sub : Submission) (prog : Program) (inp : Input sub.sizes prog)
    (hb : AllQueriesBounded (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))) :
    AllQueriesBounded (sub.run prog inp) := by
  unfold Submission.run; exact allQueriesBounded_bind hb fun _ => trivial

theorem sign_output (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).output =
      (signStructF h sk msg).map WireCodec.encodeSig := by
  have h1 := eval_run_output submission .sign (sk, msg) h
  have himg : submission.image .sign = signImage := rfl
  rw [himg] at h1
  obtain ⟨hexit, hbuf, _, _, _, _⟩ := (sign_execSim sk msg).eval h
  obtain ⟨hsem, _, _⟩ := evalWithAnswerFn_signIdeal h sk msg
  rw [h1]; dsimp only
  rw [hexit, ← hsem]
  cases hopt : (evalWithAnswerFn h (signIdeal sk msg)).2.2 with
  | none => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.map_none]; rfl
  | some sig =>
    simp only [Option.isSome_some, ↓reduceIte, Option.map_some]
    exact congrArg some (hbuf sig hopt)

theorem sign_compressions (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).compressions ≤
      signCompBoundF h sk msg := by
  have h1 := eval_run_compressions submission .sign (sk, msg) h
  have himg : submission.image .sign = signImage := rfl
  rw [himg] at h1
  have h2 := ((sign_execSim sk msg).eval h).2.2.1
  have h3 := (evalWithAnswerFn_signIdeal h sk msg).2.1
  omega

theorem sign_calls (h : Hash) (sk : SecretKey) (msg : Message) :
    signCallsF h sk msg ≤ Spec.hashCalls h (submission.run .sign (sk, msg)) := by
  have h1 := hashCalls_run submission .sign (sk, msg) h
  have himg : submission.image .sign = signImage := rfl
  rw [himg] at h1
  have h2 := (sign_execSim sk msg).hashCalls_eq h
  have h3 := ((sign_execSim sk msg).eval h).2.2.2.2.2
  have h4 := (evalWithAnswerFn_signIdeal h sk msg).2.2
  omega

theorem sign_cycles (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).cycles < CYCLE_LIMIT := by
  have h1 := eval_run_cycles submission .sign (sk, msg) h
  have himg : submission.image .sign = signImage := rfl
  rw [himg] at h1
  exact h1 ▸ ((sign_execSim sk msg).eval h).2.2.2.1

theorem sign_bounded (sk : SecretKey) (msg : Message) :
    AllQueriesBounded (submission.run .sign (sk, msg)) := by
  apply allQueriesBounded_run submission .sign (sk, msg)
  have himg : submission.image .sign = signImage := rfl
  rw [himg]
  exact (sign_execSim sk msg).allQueriesBounded (signIdeal_bounded sk msg)

end ShrincsGolfCandidate.F5_2871.Machine.SignProof
