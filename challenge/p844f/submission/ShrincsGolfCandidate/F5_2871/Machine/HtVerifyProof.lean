import ShrincsGolfCandidate.F5_2871.Machine.Base
import ShrincsGolfCandidate.F5_2871.Machine.CommonHelpers
import ShrincsGolfCandidate.F5_2871.Machine.DecodeHMsgProof
import ShrincsGolfCandidate.F5_2871.Machine.WotsEvalProof
import ShrincsGolfCandidate.F5_2871.Machine.SigCodecHelpers
import ShrincsGolfCandidate.F5_2871.CarryFacts
import ShrincsGolfCandidate.F5d.DenseAt

/-!
Derived from submission ecf9306b's file of the same name (Apache 2.0), with FF-GardenFn's dense-label change
(submissions 8e750bc8 and c25fe452). Changed for the dense layer labels: the code of `ht_verify` is unchanged, word
for word; the decoder it calls at word 65 (`jal` to the old `wots_eval_digest`, now a jump to `dense_eval`) has the
new specification `wotsEvalDigest_spec` of `WotsEvalProof` (code `wotsEvalCode_VF`, the tables `F5d.DenseAt`, cost
`denseEvalSteps l` / `denseEvalCycles l` in place of 210 / 680). So `hv_layer_spec`, `hv_layers_spec` and
`htVerify_spec` take `F5d.DenseAt s`; a layer's fixed cost is `2290 + denseEvalSteps l` steps (was 2500) and
`5120 + denseEvalCycles l` cycles (was 5800); `htVerify_spec`'s step fuel is 94958 (94930 for the layers and 28 for entry and return) and its cycle bound
365000 is unchanged. `htVerify_denseAt` carries `F5d.DenseAt` across the routine. The splice at height zero ORs
labels of `htP l` = 15 bits (`carrySplice`); its proof is unchanged. Every other statement is unchanged.

# F5_2871 RV64IM `ht_verify` Refinement Proof (`HtVerifyProof.lean`)

Proves exact query-for-query bisimulation between `VF_CODE_ht_verify` (`0x1f3c#64`, 225 insns)
and `htVerifyIdeal pos pk claim sig`, establishing:
- `evalWithAnswerFn_htVerifyIdeal`: under `CarryCleared sig`, matches the 4-layer
  `verifyHtLayer256F` × 3 + `verifyHtLayerTopF` + public-key equality check in `verifyStructF`
- `hashCalls_htVerifyIdeal`: under `CarryCleared sig`, equals the `c0` term of `verifyCallsF`
- `htVerifyIdeal_bounded`: `AllQueriesBounded (htVerifyIdeal pos pk claim sig)`
- `htVerify_spec`: `SimRun verifyImage s (htVerifyIdeal pos pk claim sig) 94958 ...` with
  `cycles ≤ 365000`, `blocks ≤ 1803`, `a0 = if ok then 0#64 else 1#64`, preserving callee-saved
  registers and memory outside `htVerifyMemRanges`.

Changed from submission ecd2db1d: budget 94,958 steps and compute 346,166 layer-loop cycles against the 360,000-cycle allowance.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.HtVerifyProof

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

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

abbrev VF_HV_BASE : Word := 0x1f3c#64
abbrev HV_SP_FRAME : Word := 0xfffae0#64

def htVerifyClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

def htVerifyMemRanges : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1080, 0x10a0), (0x1500, 0x1780), (HV_SP_FRAME.toNat, DATA_BASE.toNat)]

private def hvWorkRange : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1080, 0x10a0), (0x1500, 0x1780)]

/-- The dense tables survive `ht_verify`: each range of `htVerifyMemRanges` lies below the tables
`[0xfec200, 0xfffa50)` or above them (the stack frame `[0xfffae0, 0xfffb50)`). -/
theorem htVerify_denseAt {s t : MachineState} (h : F5d.DenseAt s) (hm : MemEqOutside htVerifyMemRanges s t) :
    F5d.DenseAt t :=
  h.of_memEq hm (fun rng hrng => by
    simp only [htVerifyMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl <;> decide)

private theorem hvWork_denseAt {s t : MachineState} (h : F5d.DenseAt s) (hm : MemEqOutside hvWorkRange s t) :
    F5d.DenseAt t :=
  h.of_memEq hm (fun rng hrng => by
    simp only [hvWorkRange, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl <;> decide)

/-! ### Section 1: Monadic Ideal `htVerifyIdeal` & Exact Semantic / Call-Count Proofs -/

def htVerifyWotsLoopIdeal (l : Fin 4) (lf : Nat) (ta : Word) (w1 w2 : Word)
    (wots : Fin (htL l) → NodeC) :
    Nat → Nat → (Fin (htL l) → NodeC) → OracleComp HashSpec (Fin (htL l) → NodeC)
  | 0, _, acc => pure acc
  | rem + 1, c, acc =>
    if hc : c < htL l then
      chainIdealC (w0WotsStep l.val lf c 0) ta 32
        (extractDigitC l w1 w2 ⟨c, hc⟩) (wots ⟨c, hc⟩) (htW l - 1 - extractDigitC l w1 w2 ⟨c, hc⟩) >>= fun endC =>
      htVerifyWotsLoopIdeal l lf ta w1 w2 wots rem (c + 1)
        (fun j => if j.val = c then endC else acc j)
    else pure acc

def htVerifyXmssLoopIdeal (l : Fin 4) (lf : Nat) (ta : Word) (auth : Fin (htH l) → NodeM) :
    Nat → Nat → NodeM → OracleComp HashSpec (BitVec 256)
  | 0, _, _ => pure 0#256
  | 1, k, cur =>
    if hk : k < htH l then
      qQuery (reqXmssNode l.val (k + 1) ((lf / 2 ^ k) / 2) ta
        (if (lf / 2 ^ k) % 2 = 0 then (cur, auth ⟨k, hk⟩) else (auth ⟨k, hk⟩, cur)).1
        (if (lf / 2 ^ k) % 2 = 0 then (cur, auth ⟨k, hk⟩) else (auth ⟨k, hk⟩, cur)).2)
    else pure 0#256
  | rem + 2, k, cur =>
    if hk : k < htH l then
      qQuery (reqXmssNode l.val (k + 1) ((lf / 2 ^ k) / 2) ta
        (if (lf / 2 ^ k) % 2 = 0 then (cur, auth ⟨k, hk⟩) else (auth ⟨k, hk⟩, cur)).1
        (if (lf / 2 ^ k) % 2 = 0 then (cur, auth ⟨k, hk⟩) else (auth ⟨k, hk⟩, cur)).2) >>= fun ans =>
      htVerifyXmssLoopIdeal l lf ta auth (rem + 1) (k + 1) (loNodeM ans)
    else pure 0#256

def htVerifyLayerIdeal (pos : Nat) (l : Fin 4) (claim : BitVec 256) (ls : HtLayerSig l) :
    OracleComp HashSpec (Option (BitVec 256)) :=
  qQuery (reqWotsDigest l.val (htLeafIdx pos l) ls.ctr.toNat (htTreeAddr pos l) claim) >>= fun digAns =>
  if wotsValidC l (merkleWords digAns).1 (merkleWords digAns).2 then
    htVerifyWotsLoopIdeal l (htLeafIdx pos l) (htTreeAddr pos l)
      (merkleWords digAns).1 (merkleWords digAns).2 ls.wots (htL l) 0 (fun _ => zeroNodeC) >>= fun ends =>
    qQuery (reqWotsCompress (htL l) (htL_le_23 l) l.val (htLeafIdx pos l) (htTreeAddr pos l) ends) >>= fun leafAns =>
    htVerifyXmssLoopIdeal l (htLeafIdx pos l) (htTreeAddr pos l)
      (splicedAuth l ls (payloadC l (merkleWords digAns).1 (merkleWords digAns).2))
      (htH l) 0 (loNodeM leafAns) >>= fun root256 =>
    pure (some root256)
  else
    pure none

def htVerifyLayersIdeal (pos : Nat) (pk : PublicKey) (sig : Sig) :
    Nat → Nat → BitVec 256 → OracleComp HashSpec Bool
  | 0, _, _ => pure false
  | 1, _, claim =>
    htVerifyLayerIdeal pos ⟨3, by decide⟩ claim (sig.ht ⟨3, by decide⟩) >>= fun r =>
    match r with
    | none => pure false
    | some root256 => pure (decide (packNode16 (packNodeM (loNodeM root256)) = pk))
  | rem + 2, l, claim =>
    if hl : l < 4 then
      htVerifyLayerIdeal pos ⟨l, hl⟩ claim (sig.ht ⟨l, hl⟩) >>= fun r =>
      match r with
      | none => pure false
      | some nextClaim => htVerifyLayersIdeal pos pk sig (rem + 1) (l + 1) nextClaim
    else pure false

def htVerifyIdeal (pos : Nat) (pk : PublicKey) (claim : BitVec 256) (sig : Sig) :
    OracleComp HashSpec Bool :=
  htVerifyLayersIdeal pos pk sig 4 0 claim

private theorem evalWithAnswerFn_htVerifyWotsLoop (h : Hash) (l : Fin 4) (lf : Nat) (ta w1 w2 : Word)
    (hvalid : wotsValidC l w1 w2 = true) (wots : Fin (htL l) → NodeC) :
    ∀ (rem c : Nat) (_hcr : c + rem = htL l) (acc : Fin (htL l) → NodeC) (j : Fin (htL l)),
      evalWithAnswerFn h (htVerifyWotsLoopIdeal l lf ta w1 w2 wots rem c acc) j =
        if c ≤ j.val ∧ j.val < c + rem then
          wotsChainF h l lf j.val ta (extractDigitC l w1 w2 j) (wots j) (htW l - 1 - extractDigitC l w1 w2 j)
        else acc j := by
  intro rem
  induction rem with
  | zero => intro c _ acc j; simp [htVerifyWotsLoopIdeal]
  | succ r ih =>
    intro c hcr acc j
    have hc : c < htL l := by omega
    rw [htVerifyWotsLoopIdeal, dif_pos hc, evalWithAnswerFn_bind, ih (c + 1) (by omega) _ j]
    have hdig_le := extractDigitC_le_max l w1 w2 hvalid ⟨c, hc⟩
    have hw_lt : htW l ≤ 69 := by fin_cases l <;> decide
    have hch := evalWithAnswerFn_chainIdealC_wots h l lf c ta
      (extractDigitC l w1 w2 ⟨c, hc⟩) (htW l - 1 - extractDigitC l w1 w2 ⟨c, hc⟩)
      (by omega) (wots ⟨c, hc⟩)
    rw [hch]
    by_cases hcj : j.val = c
    · have h1 : ¬ (c + 1 ≤ j.val ∧ j.val < c + 1 + r) := by omega
      have h2 : c ≤ j.val ∧ j.val < c + (r + 1) := by omega
      have hjc : (⟨c, hc⟩ : Fin (htL l)) = j := Fin.ext hcj.symm
      rw [if_neg h1, if_pos h2, if_pos hcj, hjc, hcj]
    · by_cases h1 : c + 1 ≤ j.val ∧ j.val < c + 1 + r
      · have h2 : c ≤ j.val ∧ j.val < c + (r + 1) := by omega
        rw [if_pos h1, if_pos h2]
      · have h2 : ¬ (c ≤ j.val ∧ j.val < c + (r + 1)) := by omega
        rw [if_neg h1, if_neg h2, if_neg hcj]

private theorem evalWithAnswerFn_htVerifyXmssLoop (h : Hash) (l : Fin 4) (lf : Nat) (ta : Word)
    (auth : Fin (htH l) → NodeM) (leaf : NodeM) :
    ∀ (rem k : Nat) (_hkr : k + rem = htH l) (_hpos : 0 < rem) (_hlf : lf < 2 ^ htH l),
      evalWithAnswerFn h (htVerifyXmssLoopIdeal l lf ta auth rem k (xmssClimbMF h l lf ta auth leaf k (by omega))) =
        let h1 := htH l - 1
        let cur := xmssClimbMF h l lf ta auth leaf h1 (Nat.sub_le ..)
        let idx := lf / 2 ^ h1
        let sib := auth ⟨h1, by have := htH_pos l; omega⟩
        let p := if idx % 2 = 0 then (cur, sib) else (sib, cur)
        h (reqXmssNode l.val (htH l) 0 ta p.1 p.2) := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro k hkr _ hlf
    have hk : k < htH l := by omega
    cases m with
    | zero =>
      have hk1 : k = htH l - 1 := by omega
      have hksucc : k + 1 = htH l := by omega
      have hpow : 2 ^ htH l = 2 ^ k * 2 := by rw [← pow_succ, hksucc]
      have hdiv0 : lf / 2 ^ k / 2 = 0 := Nat.div_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hlf))
      rw [htVerifyXmssLoopIdeal, dif_pos hk, evalWithAnswerFn_qQuery, hdiv0]
      simp only [hksucc]
      have heq_cur : xmssClimbMF h l lf ta auth leaf k (by omega) =
          xmssClimbMF h l lf ta auth leaf (htH l - 1) (Nat.sub_le ..) := by
        congr 1
      have heq_sib : auth ⟨k, hk⟩ = auth ⟨htH l - 1, by have := htH_pos l; omega⟩ := by
        congr 1; exact Fin.ext hk1
      have hidx_eq : lf / 2 ^ k = lf / 2 ^ (htH l - 1) := congrArg (fun x => lf / 2 ^ x) hk1
      rw [heq_cur, heq_sib, hidx_eq, hksucc]
    | succ m' =>
      rw [htVerifyXmssLoopIdeal, dif_pos hk, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
      have hnext : loNodeM (h (reqXmssNode l.val (k + 1) (lf / 2 ^ k / 2) ta
          (if lf / 2 ^ k % 2 = 0 then (xmssClimbMF h l lf ta auth leaf k (by omega), auth ⟨k, hk⟩)
           else (auth ⟨k, hk⟩, xmssClimbMF h l lf ta auth leaf k (by omega))).1
          (if lf / 2 ^ k % 2 = 0 then (xmssClimbMF h l lf ta auth leaf k (by omega), auth ⟨k, hk⟩)
           else (auth ⟨k, hk⟩, xmssClimbMF h l lf ta auth leaf k (by omega))).2)) =
          xmssClimbMF h l lf ta auth leaf (k + 1) (by omega) := by
        conv_rhs => rw [xmssClimbMF]
      rw [hnext]
      exact ih (k + 1) (by omega) (by omega) hlf

private theorem evalWithAnswerFn_htVerifyLayer (h : Hash) (pos : Nat) (l : Fin 4)
    (claim : BitVec 256) (ls : HtLayerSig l) (hcl : carryTarget l (ls.auth (authZero l)) = 0) :
    evalWithAnswerFn h (htVerifyLayerIdeal pos l claim ls) =
      verifyHtLayer256F h pos l claim ls := by
  unfold htVerifyLayerIdeal verifyHtLayer256F
  simp only [hcl, ne_eq, not_true_eq_false, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
  set w := merkleWords (h (reqWotsDigest l.val (htLeafIdx pos l) ls.ctr.toNat (htTreeAddr pos l) claim))
  by_cases hv : wotsValidC l w.1 w.2 = true
  · simp only [hv, ↓reduceIte, Bool.not_true, Bool.false_eq_true, evalWithAnswerFn_bind,
      evalWithAnswerFn_qQuery, evalWithAnswerFn_pure]
    have hends : evalWithAnswerFn h (htVerifyWotsLoopIdeal l (htLeafIdx pos l) (htTreeAddr pos l)
        w.1 w.2 ls.wots (htL l) 0 (fun _ => zeroNodeC)) =
        fun c : Fin (htL l) =>
          wotsChainF h l (htLeafIdx pos l) c.val (htTreeAddr pos l)
            (extractDigitC l w.1 w.2 c) (ls.wots c) (htW l - 1 - extractDigitC l w.1 w.2 c) := by
      funext c
      simpa [c.isLt] using evalWithAnswerFn_htVerifyWotsLoop h l (htLeafIdx pos l) (htTreeAddr pos l)
        w.1 w.2 hv ls.wots (htL l) 0 (Nat.zero_add _) (fun _ => zeroNodeC) c
    rw [hends]
    have hlf : htLeafIdx pos l < 2 ^ htH l := Nat.mod_lt _ (by positivity)
    have hx := evalWithAnswerFn_htVerifyXmssLoop h l (htLeafIdx pos l) (htTreeAddr pos l)
      (splicedAuth l ls (payloadC l w.1 w.2))
      (loNodeM (h (reqWotsCompress (htL l) (htL_le_23 l) l.val (htLeafIdx pos l) (htTreeAddr pos l)
        (fun c : Fin (htL l) =>
          wotsChainF h l (htLeafIdx pos l) c.val (htTreeAddr pos l)
            (extractDigitC l w.1 w.2 c) (ls.wots c) (htW l - 1 - extractDigitC l w.1 w.2 c)))))
      (htH l) 0 (Nat.zero_add _) (htH_pos l) hlf
    exact congrArg some hx
  · simp only [hv, ↓reduceIte, Bool.eq_false_iff.mpr hv, Bool.false_eq_true, Bool.not_false, evalWithAnswerFn_pure]

private theorem loNodeM_verifyHtLayer256F_top (h : Hash) (pos : Nat) (claim : BitVec 256)
    (ls : HtLayerSig ⟨3, by decide⟩) :
    (verifyHtLayer256F h pos ⟨3, by decide⟩ claim ls).map loNodeM =
      verifyHtLayerTopF h pos claim ls := by
  have hlf : htLeafIdx pos ⟨3, by decide⟩ < 2 ^ 8 := Nat.mod_lt _ (by decide)
  have hdiv0 : htLeafIdx pos ⟨3, by decide⟩ / 2 ^ 7 / 2 = 0 := by omega
  have hxstep : ∀ (auth : Fin (htH ⟨3, by decide⟩) → NodeM) (leaf : NodeM),
      loNodeM (h (reqXmssNode 3 8 0 (htTreeAddr pos ⟨3, by decide⟩)
        (if htLeafIdx pos ⟨3, by decide⟩ / 2 ^ 7 % 2 = 0 then
          (xmssClimbMF h ⟨3, by decide⟩ (htLeafIdx pos ⟨3, by decide⟩) (htTreeAddr pos ⟨3, by decide⟩) auth leaf 7 (by decide), auth ⟨7, by decide⟩)
         else (auth ⟨7, by decide⟩, xmssClimbMF h ⟨3, by decide⟩ (htLeafIdx pos ⟨3, by decide⟩) (htTreeAddr pos ⟨3, by decide⟩) auth leaf 7 (by decide))).1
        (if htLeafIdx pos ⟨3, by decide⟩ / 2 ^ 7 % 2 = 0 then
          (xmssClimbMF h ⟨3, by decide⟩ (htLeafIdx pos ⟨3, by decide⟩) (htTreeAddr pos ⟨3, by decide⟩) auth leaf 7 (by decide), auth ⟨7, by decide⟩)
         else (auth ⟨7, by decide⟩, xmssClimbMF h ⟨3, by decide⟩ (htLeafIdx pos ⟨3, by decide⟩) (htTreeAddr pos ⟨3, by decide⟩) auth leaf 7 (by decide))).2)) =
      xmssClimbMF h ⟨3, by decide⟩ (htLeafIdx pos ⟨3, by decide⟩) (htTreeAddr pos ⟨3, by decide⟩) auth leaf 8 (by decide) := by
    intro auth leaf
    conv_rhs => rw [xmssClimbMF]
    dsimp only
    rw [hdiv0]
  unfold verifyHtLayer256F verifyHtLayerTopF
  dsimp only
  split
  · rfl
  · split
    · rfl
    · simp only [Option.map_some, Option.some.injEq]
      exact hxstep _ _

theorem evalWithAnswerFn_htVerifyIdeal (h : Hash) (pos : Nat) (pk : PublicKey)
    (claim : BitVec 256) (sig : Sig) (hcl : Spec.CarryCleared sig) :
    evalWithAnswerFn h (htVerifyIdeal pos pk claim sig) =
      match verifyHtLayer256F h pos ⟨0, by decide⟩ claim (sig.ht ⟨0, by decide⟩) with
      | none => false
      | some r0 =>
        match verifyHtLayer256F h pos ⟨1, by decide⟩ r0 (sig.ht ⟨1, by decide⟩) with
        | none => false
        | some r1 =>
          match verifyHtLayer256F h pos ⟨2, by decide⟩ r1 (sig.ht ⟨2, by decide⟩) with
          | none => false
          | some r2 =>
            match verifyHtLayerTopF h pos r2 (sig.ht ⟨3, by decide⟩) with
            | none => false
            | some pkNode => decide (packNode16 (packNodeM pkNode) = pk) := by
  unfold htVerifyIdeal
  rw [htVerifyLayersIdeal]
  simp only [show (0 : Nat) < 4 by decide, ↓reduceDIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    evalWithAnswerFn_htVerifyLayer h pos ⟨0, by decide⟩ _ _ (hcl ⟨0, by decide⟩)]
  cases h0 : verifyHtLayer256F h pos ⟨0, by decide⟩ claim (sig.ht ⟨0, by decide⟩) with
  | none => rfl
  | some r0 =>
    change evalWithAnswerFn h (htVerifyLayersIdeal pos pk sig 3 1 r0) = _
    rw [htVerifyLayersIdeal]
    simp only [show (1 : Nat) < 4 by decide, ↓reduceDIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      evalWithAnswerFn_htVerifyLayer h pos ⟨1, by decide⟩ _ _ (hcl ⟨1, by decide⟩)]
    cases h1 : verifyHtLayer256F h pos ⟨1, by decide⟩ r0 (sig.ht ⟨1, by decide⟩) with
    | none => rfl
    | some r1 =>
      change evalWithAnswerFn h (htVerifyLayersIdeal pos pk sig 2 2 r1) = _
      rw [htVerifyLayersIdeal]
      simp only [show (2 : Nat) < 4 by decide, ↓reduceDIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
        evalWithAnswerFn_htVerifyLayer h pos ⟨2, by decide⟩ _ _ (hcl ⟨2, by decide⟩)]
      cases h2 : verifyHtLayer256F h pos ⟨2, by decide⟩ r1 (sig.ht ⟨2, by decide⟩) with
      | none => rfl
      | some r2 =>
        change evalWithAnswerFn h (htVerifyLayersIdeal pos pk sig 1 3 r2) = _
        rw [htVerifyLayersIdeal]
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure,
          evalWithAnswerFn_htVerifyLayer h pos ⟨3, by decide⟩ _ _ (hcl ⟨3, by decide⟩)]
        have htop := loNodeM_verifyHtLayer256F_top h pos r2 (sig.ht ⟨3, by decide⟩)
        cases h3 : verifyHtLayer256F h pos ⟨3, by decide⟩ r2 (sig.ht ⟨3, by decide⟩) with
        | none => rw [h3] at htop; simp only [Option.map_none] at htop; rw [← htop]; rfl
        | some root256 => rw [h3] at htop; simp only [Option.map_some] at htop; rw [← htop]; rfl

private theorem hashCalls_chainIdealC (h : Hash) (w0Base tree : Word) (sh start steps : Nat) (node : NodeC) :
    Spec.hashCalls h (chainIdealC w0Base tree sh start node steps) = steps := by
  induction steps generalizing start node with
  | zero => rfl
  | succ k ih =>
    unfold chainIdealC
    rw [hashCalls_bind, hashCalls_qQuery, ih]; omega

private theorem hashCalls_htVerifyWotsLoop (h : Hash) (l : Fin 4) (lf : Nat) (ta w1 w2 : Word)
    (wots : Fin (htL l) → NodeC) :
    ∀ (rem c : Nat) (_hcr : c + rem = htL l) (acc : Fin (htL l) → NodeC),
      Spec.hashCalls h (htVerifyWotsLoopIdeal l lf ta w1 w2 wots rem c acc) =
        ∑ j : Fin rem, (htW l - 1 - extractDigitC l w1 w2 ⟨c + j.val, by omega⟩) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [htVerifyWotsLoopIdeal]
  | succ r ih =>
    intro c hcr acc
    have hc : c < htL l := by omega
    rw [htVerifyWotsLoopIdeal, dif_pos hc, hashCalls_bind, hashCalls_chainIdealC, ih (c + 1) (by omega), Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    congr 1; apply Finset.sum_congr rfl; intro j _
    congr 2; apply Fin.ext; dsimp; omega

private theorem hashCalls_htVerifyXmssLoop (h : Hash) (l : Fin 4) (lf : Nat) (ta : Word)
    (auth : Fin (htH l) → NodeM) :
    ∀ (rem k : Nat) (_hkr : k + rem = htH l) (_hpos : 0 < rem) (cur : NodeM),
      Spec.hashCalls h (htVerifyXmssLoopIdeal l lf ta auth rem k cur) = rem := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro k hkr _ cur
    have hk : k < htH l := by omega
    cases m with
    | zero => rw [htVerifyXmssLoopIdeal, dif_pos hk, hashCalls_qQuery]
    | succ m' =>
      rw [htVerifyXmssLoopIdeal, dif_pos hk, hashCalls_bind, hashCalls_qQuery, ih (k + 1) (by omega) (by omega)]; omega

private theorem hashCalls_htVerifyLayer (h : Hash) (pos : Nat) (l : Fin 4)
    (claim : BitVec 256) (ls : HtLayerSig l) (hcl : carryTarget l (ls.auth (authZero l)) = 0) :
    Spec.hashCalls h (htVerifyLayerIdeal pos l claim ls) =
      match verifyHtLayer256F h pos l claim ls with
      | none => 1
      | some _ => 1 + htVerifyChains l + 1 + htH l := by
  unfold htVerifyLayerIdeal verifyHtLayer256F
  simp only [hcl, ne_eq, not_true_eq_false, ↓reduceIte]
  rw [hashCalls_bind, hashCalls_qQuery, evalWithAnswerFn_qQuery]
  set w := merkleWords (h (reqWotsDigest l.val (htLeafIdx pos l) ls.ctr.toNat (htTreeAddr pos l) claim))
  by_cases hv : wotsValidC l w.1 w.2 = true
  · simp only [hv, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    rw [hashCalls_bind, hashCalls_htVerifyWotsLoop h l _ _ w.1 w.2 ls.wots (htL l) 0 (Nat.zero_add _),
      hashCalls_bind, hashCalls_qQuery, hashCalls_bind,
      hashCalls_htVerifyXmssLoop h l _ _ _ (htH l) 0 (Nat.zero_add _) (htH_pos l), hashCalls_pure]
    have hsum : (∑ j : Fin (htL l), (htW l - 1 - extractDigitC l w.1 w.2 ⟨0 + j.val, by omega⟩)) = htVerifyChains l := by
      simpa only [Nat.zero_add] using verify_steps_sumC l w.1 w.2 hv
    rw [hsum]; ring
  · simp only [hv, ↓reduceIte, Bool.eq_false_iff.mpr hv, Bool.false_eq_true, Bool.not_false, hashCalls_pure]

theorem hashCalls_htVerifyIdeal (h : Hash) (pos : Nat) (pk : PublicKey)
    (claim : BitVec 256) (sig : Sig) (hcl : Spec.CarryCleared sig) :
    Spec.hashCalls h (htVerifyIdeal pos pk claim sig) =
      match verifyHtLayer256F h pos ⟨0, by decide⟩ claim (sig.ht ⟨0, by decide⟩) with
      | none => if carryTarget ⟨0, by decide⟩ ((sig.ht ⟨0, by decide⟩).auth (authZero ⟨0, by decide⟩)) ≠ 0 then 0 else 1
      | some r0 =>
        373 + match verifyHtLayer256F h pos ⟨1, by decide⟩ r0 (sig.ht ⟨1, by decide⟩) with
        | none => if carryTarget ⟨1, by decide⟩ ((sig.ht ⟨1, by decide⟩).auth (authZero ⟨1, by decide⟩)) ≠ 0 then 0 else 1
        | some r1 =>
          419 + match verifyHtLayer256F h pos ⟨2, by decide⟩ r1 (sig.ht ⟨2, by decide⟩) with
          | none => if carryTarget ⟨2, by decide⟩ ((sig.ht ⟨2, by decide⟩).auth (authZero ⟨2, by decide⟩)) ≠ 0 then 0 else 1
          | some r2 =>
            472 + match verifyHtLayerTopF h pos r2 (sig.ht ⟨3, by decide⟩) with
            | none => if carryTarget ⟨3, by decide⟩ ((sig.ht ⟨3, by decide⟩).auth (authZero ⟨3, by decide⟩)) ≠ 0 then 0 else 1
            | some _ => 519 := by
  have hc0 := hcl ⟨0, by decide⟩; have hc1 := hcl ⟨1, by decide⟩
  have hc2 := hcl ⟨2, by decide⟩; have hc3 := hcl ⟨3, by decide⟩
  simp only [hc0, hc1, hc2, hc3, ne_eq, not_true_eq_false, ↓reduceIte]
  unfold htVerifyIdeal
  rw [htVerifyLayersIdeal]
  simp only [show (0 : Nat) < 4 by decide, ↓reduceDIte]
  rw [hashCalls_bind, hashCalls_htVerifyLayer h pos ⟨0, by decide⟩ _ _ hc0,
    evalWithAnswerFn_htVerifyLayer h pos ⟨0, by decide⟩ _ _ hc0]
  cases h0 : verifyHtLayer256F h pos ⟨0, by decide⟩ claim (sig.ht ⟨0, by decide⟩) with
  | none => simp only [hashCalls_pure, Nat.add_zero]
  | some r0 =>
    change 1 + htVerifyChains ⟨0, by decide⟩ + 1 + htH ⟨0, by decide⟩ +
      Spec.hashCalls h (htVerifyLayersIdeal pos pk sig 3 1 r0) = _
    rw [htVerifyLayersIdeal]
    simp only [show (1 : Nat) < 4 by decide, ↓reduceDIte]
    rw [hashCalls_bind, hashCalls_htVerifyLayer h pos ⟨1, by decide⟩ _ _ hc1,
      evalWithAnswerFn_htVerifyLayer h pos ⟨1, by decide⟩ _ _ hc1]
    cases h1 : verifyHtLayer256F h pos ⟨1, by decide⟩ r0 (sig.ht ⟨1, by decide⟩) with
    | none => simp only [hashCalls_pure, Nat.add_zero]; rfl
    | some r1 =>
      change 1 + htVerifyChains ⟨0, by decide⟩ + 1 + htH ⟨0, by decide⟩ +
        (1 + htVerifyChains ⟨1, by decide⟩ + 1 + htH ⟨1, by decide⟩ +
          Spec.hashCalls h (htVerifyLayersIdeal pos pk sig 2 2 r1)) = _
      rw [htVerifyLayersIdeal]
      simp only [show (2 : Nat) < 4 by decide, ↓reduceDIte]
      rw [hashCalls_bind, hashCalls_htVerifyLayer h pos ⟨2, by decide⟩ _ _ hc2,
        evalWithAnswerFn_htVerifyLayer h pos ⟨2, by decide⟩ _ _ hc2]
      cases h2 : verifyHtLayer256F h pos ⟨2, by decide⟩ r1 (sig.ht ⟨2, by decide⟩) with
      | none => simp only [hashCalls_pure, Nat.add_zero]; rfl
      | some r2 =>
        change 1 + htVerifyChains ⟨0, by decide⟩ + 1 + htH ⟨0, by decide⟩ +
          (1 + htVerifyChains ⟨1, by decide⟩ + 1 + htH ⟨1, by decide⟩ +
            (1 + htVerifyChains ⟨2, by decide⟩ + 1 + htH ⟨2, by decide⟩ +
              Spec.hashCalls h (htVerifyLayersIdeal pos pk sig 1 3 r2))) = _
        rw [htVerifyLayersIdeal]
        rw [hashCalls_bind, hashCalls_htVerifyLayer h pos ⟨3, by decide⟩ _ _ hc3,
          evalWithAnswerFn_htVerifyLayer h pos ⟨3, by decide⟩ _ _ hc3]
        have htop := loNodeM_verifyHtLayer256F_top h pos r2 (sig.ht ⟨3, by decide⟩)
        cases h3 : verifyHtLayer256F h pos ⟨3, by decide⟩ r2 (sig.ht ⟨3, by decide⟩) with
        | none => dsimp only; rw [h3] at htop; simp only [Option.map_none] at htop; rw [← htop]; simp only [hashCalls_pure, Nat.add_zero]; rfl
        | some root256 => dsimp only; rw [h3] at htop; simp only [Option.map_some] at htop; rw [← htop]; simp only [hashCalls_pure, Nat.add_zero]; rfl

private theorem allQueriesBounded_qQuery {q : Query} (hq : q.1 < 6) :
    AllQueriesBounded (qQuery q) := ⟨hq, fun _ => trivial⟩

private theorem htVerifyWotsLoopIdeal_bounded (l : Fin 4) (lf : Nat) (ta w1 w2 : Word)
    (wots : Fin (htL l) → NodeC) :
    ∀ rem c acc, AllQueriesBounded (htVerifyWotsLoopIdeal l lf ta w1 w2 wots rem c acc) := by
  intro rem
  induction rem with
  | zero => intro _ _; exact trivial
  | succ r ih =>
    intro c acc; rw [htVerifyWotsLoopIdeal]
    split
    · exact allQueriesBounded_bind (chainIdealC_bounded _ _ _ _ _ _) fun _ => ih (c + 1) _
    · exact trivial

private theorem htVerifyXmssLoopIdeal_bounded (l : Fin 4) (lf : Nat) (ta : Word)
    (auth : Fin (htH l) → NodeM) :
    ∀ rem k cur, AllQueriesBounded (htVerifyXmssLoopIdeal l lf ta auth rem k cur) := by
  intro rem
  induction rem with
  | zero => intro _ _; exact trivial
  | succ r ih =>
    cases r with
    | zero =>
      intro k cur; rw [htVerifyXmssLoopIdeal]; split
      · exact allQueriesBounded_qQuery (by simp [reqXmssNode, qBlock1])
      · exact trivial
    | succ r' =>
      intro k cur; rw [htVerifyXmssLoopIdeal]; split
      · exact allQueriesBounded_bind (allQueriesBounded_qQuery (by simp [reqXmssNode, qBlock1])) fun _ => ih (k + 1) _
      · exact trivial

private theorem htVerifyLayerIdeal_bounded (pos : Nat) (l : Fin 4) (claim : BitVec 256) (ls : HtLayerSig l) :
    AllQueriesBounded (htVerifyLayerIdeal pos l claim ls) := by
  unfold htVerifyLayerIdeal
  refine allQueriesBounded_bind (allQueriesBounded_qQuery (by simp [reqWotsDigest, qBlock1])) fun digAns => ?_
  split
  · exact allQueriesBounded_bind (htVerifyWotsLoopIdeal_bounded l _ _ _ _ ls.wots (htL l) 0 _) fun _ =>
      allQueriesBounded_bind (allQueriesBounded_qQuery (by simp [reqWotsCompress, qBlock6])) fun _ =>
        allQueriesBounded_bind (htVerifyXmssLoopIdeal_bounded l _ _ _ (htH l) 0 _) fun _ => trivial
  · exact trivial

theorem htVerifyIdeal_bounded (pos : Nat) (pk : PublicKey) (claim : BitVec 256) (sig : Sig) :
    AllQueriesBounded (htVerifyIdeal pos pk claim sig) := by
  have aux : ∀ rem l cl, AllQueriesBounded (htVerifyLayersIdeal pos pk sig rem l cl) := by
    intro rem
    induction rem with
    | zero => intro _ _; exact trivial
    | succ r ih =>
      cases r with
      | zero =>
        intro l cl; rw [htVerifyLayersIdeal]
        exact allQueriesBounded_bind (htVerifyLayerIdeal_bounded pos ⟨3, by decide⟩ cl _) fun res => by cases res <;> exact trivial
      | succ r' =>
        intro l cl; rw [htVerifyLayersIdeal]; split
        · exact allQueriesBounded_bind (htVerifyLayerIdeal_bounded pos _ cl _) fun res => by cases res with | none => exact trivial | some nxt => exact ih (l + 1) nxt
        · exact trivial
  exact aux 4 0 claim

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

/-! ### Section 2: Bitwise Word-0, Addressing, `WbufInv`, and `SigInMem` Bridges -/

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

private theorem quint_and31 (q : Fin 35) : (quint64 q &&& 31#64) = BitVec.ofNat 64 (q.val % 32) := by
  rcases q with ⟨v, hv⟩; unfold quint64; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : v < 2 ^ 64), show (31 : Nat) % 2 ^ 64 = 2 ^ 5 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : v % 32 < 2 ^ 64)]

private theorem quint_shr5 (q : Fin 35) : (quint64 q >>> 5) = BitVec.ofNat 64 (q.val / 32) := by
  have := q.isLt; unfold quint64; apply BitVec.eq_of_toNat_eq
  rw [bv_shr_ofNat_toNat _ 5 (by omega), bv_ofNat_toNat_of_lt (by omega)]; rfl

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
    simp only [↓reduceIte] at h1
    dsimp only at h1 h2
    omega
  rw [hadd]

private theorem ht_lf_rv64 (pos : Nat) (hpos : pos < BGS_POS) (l : Fin 4) :
    (BitVec.ofNat 64 pos >>> htShift l) &&& ((1#64 <<< htH l) + 0xffffffffffffffff#64) =
      BitVec.ofNat 64 (htLeafIdx pos l) := by
  have hsh : htShift l < 64 := by fin_cases l <;> decide
  have hh : htH l < 64 := by fin_cases l <;> decide
  have hmask : (1#64 <<< htH l) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2 ^ htH l - 1) := by
    fin_cases l <;> decide
  rw [hmask]
  apply BitVec.eq_of_toNat_eq
  rw [bv_and_mask_toNat _ (htH l) hh, bv_shr_ofNat_toNat pos (htShift l) (lt_trans hpos (by decide))]
  have hlt : htLeafIdx pos l < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by positivity)) (by fin_cases l <;> decide)
  rw [bv_ofNat_toNat_of_lt hlt]; rfl

private theorem ht_ta_rv64 (pos : Nat) (hpos : pos < BGS_POS) (l : Fin 4) :
    BitVec.ofNat 64 pos >>> (htShift l + htH l) = htTreeAddr pos l := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_shr_ofNat_toNat pos (htShift l + htH l) (lt_trans hpos (by decide))]
  unfold htTreeAddr
  rw [bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hpos (by decide)))]

private theorem w0WotsDigest_rv64 (l lf ctr : Nat) (hl : l < 4) (hlf : lf < 1024) (hctr : ctr < 2 ^ 24) :
    ((BitVec.ofNat 64 l <<< 8) ||| 36#64) ||| (BitVec.ofNat 64 lf <<< 12) ||| (BitVec.ofNat 64 ctr <<< 24) =
      w0WotsDigest l lf ctr := by
  have h1 : (BitVec.ofNat 64 l <<< 8) ||| 36#64 = BitVec.ofNat 64 (36 + 2 ^ 8 * l) := by
    rw [BitVec.or_comm, bv_or_shift_eq_add (by decide : 36 < 2 ^ 8) (by decide) (by omega)]; congr 1; omega
  have h2 : BitVec.ofNat 64 (36 + 2 ^ 8 * l) ||| (BitVec.ofNat 64 lf <<< 12) =
      BitVec.ofNat 64 (36 + 2 ^ 8 * l + 2 ^ 12 * lf) := by
    rw [bv_or_shift_eq_add (by omega : 36 + 2 ^ 8 * l < 2 ^ 12) (by decide) (by omega)]; congr 1; omega
  have h3 : BitVec.ofNat 64 (36 + 2 ^ 8 * l + 2 ^ 12 * lf) ||| (BitVec.ofNat 64 ctr <<< 24) =
      BitVec.ofNat 64 (36 + 2 ^ 8 * l + 2 ^ 12 * lf + 2 ^ 24 * ctr) := by
    rw [bv_or_shift_eq_add (by omega : 36 + 2 ^ 8 * l + 2 ^ 12 * lf < 2 ^ 24) (by decide) (by omega)]; congr 1; omega
  rw [h1, h2, h3]; unfold w0WotsDigest
  rw [Nat.mod_eq_of_lt (by omega : l < 16), Nat.mod_eq_of_lt (by omega : lf < 4096), Nat.mod_eq_of_lt hctr]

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

private theorem w0XmssNode_rv64 (l ht p : Nat) (hl : l < 4) (hht : ht < 16) (hp : p < 1024) :
    ((BitVec.ofNat 64 l <<< 8) ||| 32#64) ||| (BitVec.ofNat 64 ht <<< 12) ||| (BitVec.ofNat 64 p <<< 16) =
      w0XmssNode l ht p := by
  have h1 : (BitVec.ofNat 64 l <<< 8) ||| 32#64 = BitVec.ofNat 64 (32 + 2 ^ 8 * l) := by
    rw [BitVec.or_comm, bv_or_shift_eq_add (by decide : 32 < 2 ^ 8) (by decide) (by omega)]; congr 1; omega
  have h2 : BitVec.ofNat 64 (32 + 2 ^ 8 * l) ||| (BitVec.ofNat 64 ht <<< 12) =
      BitVec.ofNat 64 (32 + 2 ^ 8 * l + 2 ^ 12 * ht) := by
    rw [bv_or_shift_eq_add (by omega : 32 + 2 ^ 8 * l < 2 ^ 12) (by decide) (by omega)]; congr 1; omega
  have h3 : BitVec.ofNat 64 (32 + 2 ^ 8 * l + 2 ^ 12 * ht) ||| (BitVec.ofNat 64 p <<< 16) =
      BitVec.ofNat 64 (32 + 2 ^ 8 * l + 2 ^ 12 * ht + 2 ^ 16 * p) := by
    rw [bv_or_shift_eq_add (by omega : 32 + 2 ^ 8 * l + 2 ^ 12 * ht < 2 ^ 16) (by decide) (by omega)]; congr 1; omega
  rw [h1, h2, h3]; unfold w0XmssNode
  rw [Nat.mod_eq_of_lt (by omega : l < 16), Nat.mod_eq_of_lt hht, Nat.mod_eq_of_lt (by omega : p < 4096)]

private theorem bv_ofNat_and1_eq0 (n : Nat) (hn : n < 2 ^ 64) :
    ((BitVec.ofNat 64 n &&& 1#64) == 0#64) = decide (n % 2 = 0) := by
  have h1 : (BitVec.ofNat 64 n &&& 1#64).toNat = n % 2 := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl,
      bv_and_mask_toNat (BitVec.ofNat 64 n) 1 (by decide), bv_ofNat_toNat_of_lt hn]; rfl
  by_cases h : n % 2 = 0
  · simp only [h, decide_true, beq_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [h1, h]; rfl
  · simp only [h, decide_false, beq_eq_false_iff_ne]; intro heq
    have := congrArg BitVec.toNat heq; rw [h1] at this; exact h this

private theorem bv_ofNat_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega)]
  have : 2 ^ 64 - b + a = 2 ^ 64 + (a - b) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem sigWots_narr (s : MachineState) (sig : Sig) (hsig : SigInMem s sig)
    (l : Fin 4) (c : Fin (htL l)) :
    NarrNodeC s (htWotsBase l + c.val) ((sig.ht l).wots c) := by
  have hc := c.isLt
  have hlt : htWotsBase l + c.val < N_CHAIN := by
    fin_cases l <;> (simp [htWotsBase, htL, htLLo, htLHi, N_CHAIN] at hc ⊢; omega)
  have h := hsig.1 ⟨htWotsBase l + c.val, hlt⟩
  have heq : sigChainNode sig ⟨htWotsBase l + c.val, hlt⟩ = (sig.ht l).wots c := by
    fin_cases l
    · simp only [htWotsBase, htL, htLLo, htLHi] at hc ⊢
      unfold sigChainNode; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      exact congrArg (sig.ht _).wots (Fin.ext (by dsimp; omega))
    · simp only [htWotsBase, htL, htLLo, htLHi] at hc ⊢
      unfold sigChainNode; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      exact congrArg (sig.ht _).wots (Fin.ext (by dsimp; omega))
    · simp only [htWotsBase, htL, htLLo, htLHi] at hc ⊢
      unfold sigChainNode; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega), dif_pos (by omega)]
      exact congrArg (sig.ht _).wots (Fin.ext (by dsimp; omega))
    · simp only [htWotsBase, htL, htLLo, htLHi] at hc ⊢
      unfold sigChainNode; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      exact congrArg (sig.ht _).wots (Fin.ext (by dsimp; omega))
  rwa [heq] at h

private theorem sigAuth_narr (s : MachineState) (sig : Sig) (hsig : SigInMem s sig)
    (l : Fin 4) (k : Fin (htH l)) :
    NarrNodeM s (htAuthBase l + k.val) ((sig.ht l).auth k) := by
  have hk := k.isLt
  have hge : N_CHAIN ≤ htAuthBase l + k.val := by fin_cases l <;> (simp [htAuthBase, N_CHAIN]; omega)
  have hlt : htAuthBase l + k.val - N_CHAIN < N_MERKLE := by
    fin_cases l <;> (simp [htAuthBase, htH, N_CHAIN, N_MERKLE] at hk ⊢; omega)
  have h := hsig.2.1 ⟨htAuthBase l + k.val - N_CHAIN, hlt⟩
  have hadd : N_CHAIN + (htAuthBase l + k.val - N_CHAIN) = htAuthBase l + k.val := by omega
  rw [hadd] at h
  have heq : sigMerkleNode sig ⟨htAuthBase l + k.val - N_CHAIN, hlt⟩ = (sig.ht l).auth k := by
    fin_cases l
    · simp only [htAuthBase, htH, N_CHAIN] at hk ⊢
      unfold sigMerkleNode; dsimp only
      rw [dif_neg (by omega), dif_pos (by omega)]
      exact congrArg (sig.ht _).auth (Fin.ext (by dsimp; omega))
    · simp only [htAuthBase, htH, N_CHAIN] at hk ⊢
      unfold sigMerkleNode; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      exact congrArg (sig.ht _).auth (Fin.ext (by dsimp; omega))
    · simp only [htAuthBase, htH, N_CHAIN] at hk ⊢
      unfold sigMerkleNode; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      exact congrArg (sig.ht _).auth (Fin.ext (by dsimp; omega))
    · simp only [htAuthBase, htH, N_CHAIN] at hk ⊢
      unfold sigMerkleNode; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      exact congrArg (sig.ht _).auth (Fin.ext (by dsimp; omega))
  rwa [heq] at h

private theorem ht_mem_preserves (s t : MachineState) (hm : MemEqOutside hvWorkRange s t)
    (pos : Nat) (pk : PublicKey) (sig : Sig)
    (hro : RodataAt s) (hpos : s.getMem ADDR_POS = BitVec.ofNat 64 pos) (hsig : SigInMem s sig)
    (hpk0 : s.getMem 0x20#64 = (unpackNode16 pk).1) (hpk8 : s.getMem 0x28#64 = (unpackNode16 pk).2) :
    RodataAt t ∧ t.getMem ADDR_POS = BitVec.ofNat 64 pos ∧ SigInMem t sig ∧
    t.getMem 0x20#64 = (unpackNode16 pk).1 ∧ t.getMem 0x28#64 = (unpackNode16 pk).2 := by
  refine ⟨hro.of_memEqOutside hm (fun rng hrng => by
      simp only [hvWorkRange, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl <;> decide),
    by rw [hm ADDR_POS (fun rng hrng => by
      simp only [hvWorkRange, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl
      · right; decide
      · right; decide
      · left; decide), hpos],
    SigInMem.of_memEqOutside hsig hm (fun rng hrng => by
      simp only [hvWorkRange, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl <;> decide),
    by rw [hm 0x20#64 (fun rng hrng => by
      simp only [hvWorkRange, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl <;> (left; decide)), hpk0],
    by rw [hm 0x28#64 (fun rng hrng => by
      simp only [hvWorkRange, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl <;> (left; decide)), hpk8]⟩

/-! ### Section 3: Symbolic Basic Blocks of `VF_CODE_ht_verify` (`0x1f3c#64`, 225 insns) -/

private theorem hvSub (off len : Nat) (blk : List (BitVec 32))
    (hblk : blk = (VF_CODE_ht_verify.drop off).take len) (hlen : off + len ≤ VF_CODE_ht_verify.length) :
    CodeAt verifyImage (VF_HV_BASE + BitVec.ofNat 64 (4 * off)) blk := by
  rw [hblk]; exact CodeAt.sub codeAt_VF_ht_verify off len hlen

private def hvBlkProl : List (BitVec 32) := (VF_CODE_ht_verify.drop 0).take 14
private def hvBlkLHdr : List (BitVec 32) := (VF_CODE_ht_verify.drop 14).take 16
private def hvBlkDig1 : List (BitVec 32) := (VF_CODE_ht_verify.drop 30).take 11
private def hvBlkDig2 : List (BitVec 32) := (VF_CODE_ht_verify.drop 41).take 20
private def hvBlkWedPre : List (BitVec 32) := (VF_CODE_ht_verify.drop 62).take 3
private def hvBlkWedBr : List (BitVec 32) := (VF_CODE_ht_verify.drop 66).take 1
private def hvBlkWbufInit : List (BitVec 32) := (VF_CODE_ht_verify.drop 67).take 5
private def hvBlkWbufZero : List (BitVec 32) := (VF_CODE_ht_verify.drop 72).take 3
private def hvBlkWotsInit1 : List (BitVec 32) := (VF_CODE_ht_verify.drop 75).take 9
private def hvBlkWotsInit2 : List (BitVec 32) := (VF_CODE_ht_verify.drop 84).take 6
private def hvBlkWotsPre : List (BitVec 32) := (VF_CODE_ht_verify.drop 90).take 22
private def hvBlkWotsPost : List (BitVec 32) := (VF_CODE_ht_verify.drop 113).take 14
private def hvBlkCompPre : List (BitVec 32) := (VF_CODE_ht_verify.drop 127).take 9
private def hvBlkCompPost : List (BitVec 32) := (VF_CODE_ht_verify.drop 138).take 5
private def hvBlkXPre : List (BitVec 32) := (VF_CODE_ht_verify.drop 143).take 8
private def hvBlkXSplice : List (BitVec 32) := (VF_CODE_ht_verify.drop 151).take 1
private def hvBlkXOrd : List (BitVec 32) := (VF_CODE_ht_verify.drop 152).take 3
private def hvBlkXEven : List (BitVec 32) := (VF_CODE_ht_verify.drop 155).take 7
private def hvBlkXOdd : List (BitVec 32) := (VF_CODE_ht_verify.drop 162).take 6
private def hvBlkXHash : List (BitVec 32) := (VF_CODE_ht_verify.drop 168).take 9
private def hvBlkXStep : List (BitVec 32) := (VF_CODE_ht_verify.drop 178).take 2
private def hvBlkXNext : List (BitVec 32) := (VF_CODE_ht_verify.drop 181).take 4
private def hvBlkLBr : List (BitVec 32) := (VF_CODE_ht_verify.drop 185).take 2
private def hvBlkLCopy : List (BitVec 32) := (VF_CODE_ht_verify.drop 187).take 14
private def hvBlkPk1 : List (BitVec 32) := (VF_CODE_ht_verify.drop 202).take 5
private def hvBlkPk2 : List (BitVec 32) := (VF_CODE_ht_verify.drop 207).take 1
private def hvBlkPkOk : List (BitVec 32) := (VF_CODE_ht_verify.drop 208).take 2
private def hvBlkFail : List (BitVec 32) := (VF_CODE_ht_verify.drop 210).take 1
private def hvBlkEpil : List (BitVec 32) := (VF_CODE_ht_verify.drop 211).take 13

shrincs_block hvSymProl := symRun {} hvBlkProl 0x1000#64 18
shrincs_block hvSymLHdr := symRun {} hvBlkLHdr 0x1000#64 20
shrincs_block hvSymDig1 := symRun {} hvBlkDig1 0x1000#64 14
shrincs_block hvSymDig2 := symRun {} hvBlkDig2 0x1000#64 24
shrincs_block hvSymWedPre := symRun {} hvBlkWedPre 0x1000#64 6
shrincs_block hvSymWedBr := symRun {} hvBlkWedBr 0x1000#64 4
shrincs_block hvSymWbufInit := symRun {} hvBlkWbufInit 0x1000#64 8
shrincs_block hvSymWbufZero := symRun {} hvBlkWbufZero 0x1000#64 6
shrincs_block hvSymWotsInit1 := symRun {} hvBlkWotsInit1 0x1000#64 12
shrincs_block hvSymWotsInit2 := symRun {} hvBlkWotsInit2 0x1000#64 8
shrincs_block hvSymWotsPre := symRun {} hvBlkWotsPre 0x1000#64 26
shrincs_block hvSymWotsPost := symRun {} hvBlkWotsPost 0x1000#64 18
shrincs_block hvSymCompPre := symRun {} hvBlkCompPre 0x1000#64 12
shrincs_block hvSymCompPost := symRun {} hvBlkCompPost 0x1000#64 8
shrincs_block hvSymXPre := symRun {} hvBlkXPre 0x1000#64 12
shrincs_block hvSymXSplice := symRun {} hvBlkXSplice 0x1000#64 4
shrincs_block hvSymXOrd := symRun {} hvBlkXOrd 0x1000#64 6
shrincs_block hvSymXEven := symRun {} hvBlkXEven 0x1000#64 10
shrincs_block hvSymXOdd := symRun {} hvBlkXOdd 0x1000#64 8
shrincs_block hvSymXHash := symRun {} hvBlkXHash 0x1000#64 12
shrincs_block hvSymXStep := symRun {} hvBlkXStep 0x1000#64 4
shrincs_block hvSymXNext := symRun {} hvBlkXNext 0x1000#64 6
shrincs_block hvSymLBr := symRun {} hvBlkLBr 0x1000#64 4
shrincs_block hvSymLCopy := symRun {} hvBlkLCopy 0x1000#64 18
shrincs_block hvSymPk1 := symRun {} hvBlkPk1 0x1000#64 8
shrincs_block hvSymPk2 := symRun {} hvBlkPk2 0x1000#64 4
shrincs_block hvSymPkOk := symRun {} hvBlkPkOk 0x1000#64 4
shrincs_block hvSymFail := symRun {} hvBlkFail 0x1000#64 4
shrincs_block hvSymEpil := symRun {} hvBlkEpil 0x1000#64 16

private theorem hvIndepProl : allPcIndep hvBlkProl = true := rfl
private theorem hvIndepLHdr : allPcIndep hvBlkLHdr = true := rfl
private theorem hvIndepDig1 : allPcIndep hvBlkDig1 = true := rfl
private theorem hvIndepDig2 : allPcIndep hvBlkDig2 = true := rfl
private theorem hvIndepWedPre : allPcIndep hvBlkWedPre = true := rfl
private theorem hvIndepWedBr : allPcIndep hvBlkWedBr = true := rfl
private theorem hvIndepWbufInit : allPcIndep hvBlkWbufInit = true := rfl
private theorem hvIndepWbufZero : allPcIndep hvBlkWbufZero = true := rfl
private theorem hvIndepWotsInit1 : allPcIndep hvBlkWotsInit1 = true := rfl
private theorem hvIndepWotsInit2 : allPcIndep hvBlkWotsInit2 = true := rfl
private theorem hvMemNilWotsInit2 : hvSymWotsInit2.res.st.mem = [] := rfl
private theorem hvIndepWotsPre : allPcIndep hvBlkWotsPre = true := rfl
private theorem hvIndepWotsPost : allPcIndep hvBlkWotsPost = true := rfl
private theorem hvIndepCompPre : allPcIndep hvBlkCompPre = true := rfl
private theorem hvIndepCompPost : allPcIndep hvBlkCompPost = true := rfl
private theorem hvIndepXPre : allPcIndep hvBlkXPre = true := rfl
private theorem hvIndepXSplice : allPcIndep hvBlkXSplice = true := rfl
private theorem hvIndepXOrd : allPcIndep hvBlkXOrd = true := rfl
private theorem hvIndepXEven : allPcIndep hvBlkXEven = true := rfl
private theorem hvIndepXOdd : allPcIndep hvBlkXOdd = true := rfl
private theorem hvIndepXHash : allPcIndep hvBlkXHash = true := rfl
private theorem hvIndepXStep : allPcIndep hvBlkXStep = true := rfl
private theorem hvIndepXNext : allPcIndep hvBlkXNext = true := rfl
private theorem hvIndepLBr : allPcIndep hvBlkLBr = true := rfl
private theorem hvIndepLCopy : allPcIndep hvBlkLCopy = true := rfl
private theorem hvIndepPk1 : allPcIndep hvBlkPk1 = true := rfl
private theorem hvIndepPk2 : allPcIndep hvBlkPk2 = true := rfl
private theorem hvIndepPkOk : allPcIndep hvBlkPkOk = true := rfl
private theorem hvIndepFail : allPcIndep hvBlkFail = true := rfl
private theorem hvIndepEpil : allPcIndep hvBlkEpil = true := rfl

private theorem hvMemNilLHdr : hvSymLHdr.res.st.mem = [] := rfl
private theorem hvMemNilDig1 : hvSymDig1.res.st.mem = [] := rfl
private theorem hvMemNilWedPre : hvSymWedPre.res.st.mem = [] := rfl
private theorem hvMemNilWedBr : hvSymWedBr.res.st.mem = [] := rfl
private theorem hvMemNilWbufInit : hvSymWbufInit.res.st.mem = [] := rfl
private theorem hvMemNilWotsPre : hvSymWotsPre.res.st.mem = [] := rfl
private theorem hvMemNilCompPost : hvSymCompPost.res.st.mem = [] := rfl
private theorem hvMemNilXPre : hvSymXPre.res.st.mem = [] := rfl
private theorem hvMemNilXSplice : hvSymXSplice.res.st.mem = [] := rfl
private theorem hvMemNilXOrd : hvSymXOrd.res.st.mem = [] := rfl
private theorem hvMemNilXEven : hvSymXEven.res.st.mem = [] := rfl
private theorem hvMemNilXOdd : hvSymXOdd.res.st.mem = [] := rfl
private theorem hvMemNilXHash : hvSymXHash.res.st.mem = [] := rfl
private theorem hvMemNilXStep : hvSymXStep.res.st.mem = [] := rfl
private theorem hvMemNilXNext : hvSymXNext.res.st.mem = [] := rfl
private theorem hvMemNilLBr : hvSymLBr.res.st.mem = [] := rfl
private theorem hvMemNilPk1 : hvSymPk1.res.st.mem = [] := rfl
private theorem hvMemNilPk2 : hvSymPk2.res.st.mem = [] := rfl
private theorem hvMemNilPkOk : hvSymPkOk.res.st.mem = [] := rfl
private theorem hvMemNilFail : hvSymFail.res.st.mem = [] := rfl
private theorem hvMemNilEpil : hvSymEpil.res.st.mem = [] := rfl

/-! ### Section 4: `WBUF` Zero Loop, WOTS Loop, XMSS Loop, Single Layer, and `htVerify_spec` -/

private theorem hv_wbuf_zero_loop :
    ∀ (rem i : Nat) (_hi : i + rem = 48) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 72) →
      s.getReg .x5 = ADDR_WBUF + BitVec.ofNat 64 (8 * i) →
      s.getReg .x6 = ADDR_WBUF + 384#64 →
      (∀ j : Fin 48, j.val < i → s.getMem (ADDR_WBUF + BitVec.ofNat 64 (8 * j.val)) = 0#64) →
      ∃ t,
        Steps verifyImage s (3 * rem) (3 * rem) t ∧
        t.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 75) ∧
        (∀ j : Fin 48, t.getMem (ADDR_WBUF + BitVec.ofNat 64 (8 * j.val)) = 0#64) ∧
        RegsPreserved [.x5] s t ∧
        MemEqOutside [(0x1600, 0x1780)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc h5 h6 hzero
    have hobl : hvSymWbufZero.res.obligs s := by
      simp only [Result.obligs, hvSymWbufZero.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_WBUF, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc hvSymWbufZero hvIndepWbufZero (hvSub 72 3 hvBlkWbufZero rfl (by decide)) s hpc hobl
    set s1 := hvSymWbufZero.res.st.toState s (hvSymWbufZero.res.pc.eval s + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 72)) - 0x1000#64)) with hs1
    have hreg : RegsPreserved [.x5] s s1 := SymState.regsPreserved (by decide) s _
    have hmem : MemEqOutside [(0x1600, 0x1780)] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (0x1600, 0x1780) (by simp)
      simp only [hvSymWbufZero.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; simp only [Addr.eval, E.eval, h5, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_WBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have haddr_next : ADDR_WBUF + BitVec.ofNat 64 (8 * i) + 8#64 = ADDR_WBUF + BitVec.ofNat 64 (8 * (i + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp only [ADDR_WBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs1_5 : s1.getReg .x5 = ADDR_WBUF + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [hs1, SymState.toState_getReg]; simp only [hvSymWbufZero.res, RegFile.get, E.eval, BinOp.eval, h5, haddr_next]
    have hcmp : (ADDR_WBUF + BitVec.ofNat 64 (8 * i) + 8#64).ult (ADDR_WBUF + 384#64) = decide (i + 1 < 48) := by
      rw [haddr_next, bv_ult_eq]; simp only [ADDR_WBUF, BitVec.toNat_add, BitVec.toNat_ofNat]
      by_cases h : i + 1 < 48 <;> simp [h] <;> omega
    have hzero1 : ∀ j : Fin 48, j.val < i + 1 → s1.getMem (ADDR_WBUF + BitVec.ofNat 64 (8 * j.val)) = 0#64 := by
      intro j hj
      rw [hs1, SymState.toState_getMem]; simp only [hvSymWbufZero.res, memEval, Addr.eval, E.eval, h5, BitVec.add_zero]
      by_cases hji : j.val = i
      · rw [hji, if_pos rfl]
      · have hne : ADDR_WBUF + BitVec.ofNat 64 (8 * j.val) ≠ ADDR_WBUF + BitVec.ofNat 64 (8 * i) := by
          intro heq; have := congrArg BitVec.toNat heq; simp only [ADDR_WBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at this; have := j.isLt; omega
        rw [if_neg hne]; exact hzero j (by omega)
    cases m with
    | zero =>
      have hs1_pc : s1.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 75) := by
        rw [hs1, SymState.toState_pc]
        simp only [hvSymWbufZero.res, E.eval, BinOp.eval, CmpOp.eval, h5, h6, hcmp, show ¬ (i + 1 < 48) by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      refine ⟨s1, Steps.of_eq hst rfl rfl, hs1_pc, fun j => hzero1 j (by have := j.isLt; omega), hreg, hmem⟩
    | succ m' =>
      have hs1_pc : s1.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 72) := by
        rw [hs1, SymState.toState_pc]
        simp only [hvSymWbufZero.res, E.eval, BinOp.eval, CmpOp.eval, h5, h6, hcmp, show i + 1 < 48 by omega,
          decide_true, ↓reduceIte]; decide
      obtain ⟨t, hstT, htpc, htzero, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s1 hs1_pc hs1_5 ((hreg .x6 (by decide)).trans h6) hzero1
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [hvSymWbufZero.res]; omega) (by simp [hvSymWbufZero.res]; omega),
        htpc, htzero, hreg.trans hregT (fun _ h => h) (fun _ h => h), hmem.trans hmemT⟩

private def hvWotsClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21, .x24, .x28, .x29, .x30, .x31]

private theorem hv_wots_loop_spec (l : Fin 4) (lf : Nat) (hlf : lf < 1024) (ta : Word)
    (w1 w2 : Word) (hvalid : wotsValidC l w1 w2 = true) (sig : Sig) :
    ∀ (rem c : Nat) (_hcr : c + rem = htL l) (_hpos : 0 < rem) (acc : Fin (htL l) → NodeC)
      (_hz : ∀ j : Fin (htL l), c ≤ j.val → (acc j).2.2.val = 0) (s : MachineState),
      s.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 90) →
      SigInMem s sig → WotsDigInMem s l w1 w2 →
      WbufInvL s l lf ta c (by omega) acc →
      s.getReg .x8 = BitVec.ofNat 64 l.val →
      s.getReg .x18 = BitVec.ofNat 64 lf →
      s.getReg .x19 = ta →
      s.getReg .x21 = BitVec.ofNat 64 c →
      s.getReg .x22 = BitVec.ofNat 64 (htL l) →
      s.getReg .x23 = BitVec.ofNat 64 (htW l) →
      s.getReg .x24 = wotsOverflowMask acc →
      s.getReg .x25 = BitVec.ofNat 64 (htWotsBase l) →
      let sumV : Nat := ∑ j : Fin rem, (htW l - 1 - extractDigitC l w1 w2 ⟨c + j.val, by omega⟩)
      SimRun verifyImage s (htVerifyWotsLoopIdeal l lf ta w1 w2 (sig.ht l).wots rem c acc)
        (50 * rem + 27 * sumV)
        (fun t ends cost =>
          t.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 127) ∧
          t.getReg .x24 = wotsOverflowMask ends ∧
          WbufInvL t l lf ta (htL l) le_rfl ends ∧
          RegsPreserved hvWotsClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780)] s t ∧
          cost.steps ≤ 50 * rem + 27 * sumV ∧
          cost.cycles ≤ 63 * rem + (35 + ORACLE_QUERY_RISCV_CYCLES) * sumV ∧
          cost.blocks = sumV ∧ cost.calls = sumV) := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro c hcr _ acc hz s hpc hsig hdig hwbuf h8 h18 h19 h21 h22 h23 h24 h25
    dsimp only
    have hc : c < htL l := by omega
    have hL23 := htL_le_23 l
    have hw_lt : htW l ≤ 69 := by fin_cases l <;> decide
    have hw_pos := htW_pos l
    set d := extractDigitC l w1 w2 ⟨c, hc⟩
    have hd_le : d ≤ htW l - 1 := extractDigitC_le_max l w1 w2 hvalid ⟨c, hc⟩
    have hwb_lt : htWotsBase l + c < N_CHAIN := by
      fin_cases l <;> (simp [htWotsBase, htL, htLLo, htLHi, N_CHAIN] at hc ⊢; omega)
    have hnarr_addr : ((BitVec.ofNat 64 (htWotsBase l) + BitVec.ofNat 64 c) <<< 5) + 0x2000#64 =
        ADDR_NARR + BitVec.ofNat 64 (32 * (htWotsBase l + c)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      unfold N_CHAIN at hwb_lt; omega
    have hnarr_addr8 : ((BitVec.ofNat 64 (htWotsBase l) + BitVec.ofNat 64 c) <<< 5) + 0x2008#64 =
        ADDR_NARR + BitVec.ofNat 64 (32 * (htWotsBase l + c) + 8) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      unfold N_CHAIN at hwb_lt; omega
    have hnarr_addr16 : ((BitVec.ofNat 64 (htWotsBase l) + BitVec.ofNat 64 c) <<< 5) + 0x2010#64 =
        ADDR_NARR + BitVec.ofNat 64 (32 * (htWotsBase l + c) + 16) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      unfold N_CHAIN at hwb_lt; omega
    have hdig_addr : (BitVec.ofNat 64 c <<< 3) + 0x1500#64 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * c) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hoblP : hvSymWotsPre.res.obligs s := by
      simp only [Result.obligs, hvSymWotsPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        h21, h25, show (5#64 : Word).toNat % 64 = 5 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
        hnarr_addr, hnarr_addr8, hnarr_addr16, hdig_addr, BitVec.add_zero]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (apply accessValid_of_nat <;> (simp only [ADDR_NARR, ADDR_WOTS_DIG, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold N_CHAIN at hwb_lt; omega))
    have hstP := symRun_reloc hvSymWotsPre hvIndepWotsPre (hvSub 90 22 hvBlkWotsPre rfl (by decide)) s hpc hoblP
    set s1 := hvSymWotsPre.res.st.toState s (hvSymWotsPre.res.pc.eval s + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 90)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 112) := by
      rw [hs1, SymState.toState_pc]; simp only [hvSymWotsPre.res, E.eval]; decide
    have hregP : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s s1 :=
      SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hvMemNilWotsPre s _
    have hwn := sigWots_narr s sig hsig l ⟨c, hc⟩
    have hfj : fetch verifyImage s1 = some (.base (.JAL .x1 (-3924#21))) := by
      rw [CodeAt.fetch_at codeAt_VF_ht_verify 112 0x8acff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJ := Steps.of_jal_ra hfj
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (-3924#21)) with hs2
    have hsteps_bv : (BitVec.ofNat 64 (htW l) + 0xffffffffffffffff#64) - BitVec.ofNat 64 d =
        BitVec.ofNat 64 (htW l - 1 - d) := by
      have h1 : BitVec.ofNat 64 (htW l) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (htW l - 1) := by
        conv_lhs => rw [show htW l = (htW l - 1) + 1 by omega]
        rw [show BitVec.ofNat 64 ((htW l - 1) + 1) = BitVec.ofNat 64 (htW l - 1) + 1#64 from (bv_ofNat_add _ 1).symm,
          BitVec.add_assoc, show (1#64 : Word) + 0xffffffffffffffff#64 = 0#64 from rfl, BitVec.add_zero]
      rw [h1]; exact bv_ofNat_sub hd_le (by omega)
    have hrun := runChainC_spec codeAt_VF_run_chain_c s2 (by change s1.pc + _ = _; rw [hs1_pc]; decide)
      (w0WotsStep l.val lf c 0) ta 32 d (htW l - 1 - d) (by decide) (by omega) ((sig.ht l).wots ⟨c, hc⟩)
      (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [hvSymWotsPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h21, h25,
            show (5#64 : Word).toNat % 64 = 5 from rfl, hnarr_addr, BitVec.add_zero]; exact hwn.1)
      (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [hvSymWotsPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h21, h25,
            show (5#64 : Word).toNat % 64 = 5 from rfl, hnarr_addr8]; exact hwn.2.1)
      (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [hvSymWotsPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h21, h25,
            show (5#64 : Word).toNat % 64 = 5 from rfl, hnarr_addr16]; exact hwn.2.2)
      (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [hvSymWotsPre.res, RegFile.get, E.eval, BinOp.eval, h8, h18, h21,
            show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
            show (24#64 : Word).toNat % 64 = 24 from rfl]
          exact w0WotsStep_rv64 l.val lf c l.isLt hlf (by omega))
      (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [hvSymWotsPre.res, RegFile.get, E.eval, h19])
      (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [hvSymWotsPre.res, RegFile.get, E.eval])
      (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [hvSymWotsPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h21,
            show (3#64 : Word).toNat % 64 = 3 from rfl, hdig_addr, BitVec.add_zero]; exact hdig ⟨c, hc⟩)
      (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [hvSymWotsPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h21, h23,
            show (3#64 : Word).toNat % 64 = 3 from rfl, hdig_addr, BitVec.add_zero, hdig ⟨c, hc⟩]
          exact hsteps_bv)
    -- Compose `[90..112]` + `run_chain_c` + post `[113..126]`
    have hiter := (SimRun.steps_then (hstP.trans hstJ) hrun).then_steps_var (M := 14)
      (Q := fun t endC cost =>
        let acc' := fun j : Fin (htL l) => if j.val = c then endC else acc j
        t.pc = (if c + 1 < htL l then VF_HV_BASE + BitVec.ofNat 64 (4 * 90)
                else VF_HV_BASE + BitVec.ofNat 64 (4 * 127)) ∧
        t.getReg .x21 = BitVec.ofNat 64 (c + 1) ∧
        t.getReg .x24 = wotsOverflowMask acc' ∧
        WbufInvL t l lf ta (c + 1) (by omega) acc' ∧
        RegsPreserved hvWotsClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780)] s t ∧
        cost.steps ≤ 50 + 27 * (htW l - 1 - d) ∧
        cost.cycles ≤ 63 + (35 + ORACLE_QUERY_RISCV_CYCLES) * (htW l - 1 - d) ∧
        cost.blocks = htW l - 1 - d ∧ cost.calls = htW l - 1 - d)
      (fun s3 endC c1 hP1 _ => by
        obtain ⟨c1', ⟨hs3_pc, hs3_10, hs3_11, hs3_12, hregC, hmemC, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩, _, rfl⟩ := hP1
        have hs3_pc' : s3.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 113) := by
          rw [hs3_pc, hs2, jal_getReg_x1, hs1_pc]; decide
        have hreg03 : RegsPreserved hvWotsClob s s3 := fun r hr => by
          have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
          rw [hregC r (fun hm => hr (reg_mem_of_subset rfl hm)), hs2, jal_getReg_ne _ _ _ hr1,
            hregP r (fun hm => hr (reg_mem_of_subset rfl hm))]
        have hmem03 : MemEqOutside hashBufRange s s3 := fun a ha => by
          rw [hmemC a ha, hs2, jal_getMem, hmemP]
        have hs3_21 : s3.getReg .x21 = BitVec.ofNat 64 c := by
          rw [hregC .x21 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregP .x21 (by decide), h21]
        have hs3_22 : s3.getReg .x22 = BitVec.ofNat 64 (htL l) := (hreg03 .x22 (by decide)).trans h22
        have hs3_24 : s3.getReg .x24 = wotsOverflowMask acc := by
          rw [hregC .x24 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregP .x24 (by decide), h24]
        obtain ⟨hsa0, hsa8⟩ := wbuf_slot_addr c (by omega)
        have hoblPost : hvSymWotsPost.res.obligs s3 := by
          simp only [Result.obligs, hvSymWotsPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hs3_21, show (4#64 : Word).toNat % 64 = 4 from rfl, hsa0, hsa8, BitVec.add_zero]
          refine ⟨?_, ?_⟩ <;>
            (apply accessValid_of_nat <;> (simp only [ADDR_WBUF, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
        have hstPost := symRun_reloc hvSymWotsPost hvIndepWotsPost (hvSub 113 14 hvBlkWotsPost rfl (by decide)) s3 hs3_pc' hoblPost
        set s4 := hvSymWotsPost.res.st.toState s3 (hvSymWotsPost.res.pc.eval s3 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 113)) - 0x1000#64)) with hs4
        have hregPost : RegsPreserved [.x5, .x6, .x7, .x21, .x24] s3 s4 := SymState.regsPreserved (by decide) s3 _
        have hmemPost : MemEqOutside [(0x1600, 0x1780)] s3 s4 := by
          rw [hs4]; apply SymState.memEqOutside s3 _
          intro kv hkv a ha
          have h0 := ha (0x1600, 0x1780) (by simp)
          simp only [hvSymWotsPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl <;>
            (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs3_21,
              show (4#64 : Word).toNat % 64 = 4 from rfl, hsa0, hsa8, BitVec.add_zero] at heq;
             have := congrArg BitVec.toNat heq; simp only [ADDR_WBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
        have hcmp : (BitVec.ofNat 64 c + 1#64).ult (BitVec.ofNat 64 (htL l)) = decide (c + 1 < htL l) := by
          rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
        refine ⟨14, 14, s4, le_rfl, Steps.of_eq hstPost (by simp [hvSymWotsPost.res]) (by simp [hvSymWotsPost.res]),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hs4, SymState.toState_pc]
          simp only [hvSymWotsPost.res, E.eval, BinOp.eval, CmpOp.eval, hs3_21, hs3_22, hcmp]
          by_cases hlt : c + 1 < htL l <;> (simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; decide)
        · rw [hs4, SymState.toState_getReg]; simp only [hvSymWotsPost.res, RegFile.get, E.eval, BinOp.eval, hs3_21, bv_ofNat_add]
        · rw [hs4, SymState.toState_getReg]
          simp only [hvSymWotsPost.res, RegFile.get, E.eval, BinOp.eval, hs3_12, hs3_21, hs3_24,
            show (5#64 : Word).toNat % 64 = 5 from rfl,
            show (BitVec.ofNat 64 c).toNat % 64 = c by rw [bv_ofNat_toNat_of_lt (by omega)]; omega,
            quint_shr5]
          exact ovf_update l c hc acc hz endC
        · constructor
          · rw [hs4, SymState.toState_getMem]
            simp only [hvSymWotsPost.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3_21,
              show (4#64 : Word).toNat % 64 = 4 from rfl, hsa0, hsa8, BitVec.add_zero]
            have hne1 : ADDR_WBUF ≠ ADDR_WBUF + BitVec.ofNat 64 (8 * (1 + 2 * c + 1)) := by
              intro h; have := congrArg BitVec.toNat h; simp only [ADDR_WBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
            have hne0 : ADDR_WBUF ≠ ADDR_WBUF + BitVec.ofNat 64 (8 * (1 + 2 * c)) := by
              intro h; have := congrArg BitVec.toNat h; simp only [ADDR_WBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
            rw [if_neg hne1, if_neg hne0,
              hmem03 ADDR_WBUF (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; right; decide)]
            exact hwbuf.1
          · intro j hj
            have hjlt := j.isLt
            rw [hs4, SymState.toState_getMem]
            simp only [hvSymWotsPost.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3_21, hs3_10, hs3_11, hs3_12,
              show (4#64 : Word).toNat % 64 = 4 from rfl, show (59#64 : Word).toNat % 64 = 59 from rfl,
              hsa0, hsa8, BitVec.add_zero, quint_and31]
            by_cases hj1 : j.val = 1 + 2 * c + 1
            · have heq1 : ADDR_WBUF + BitVec.ofNat 64 (8 * j.val) = ADDR_WBUF + BitVec.ofNat 64 (8 * (1 + 2 * c + 1)) := by rw [hj1]
              rw [if_pos heq1, dif_pos (by omega : j.val < 1 + 2 * (c + 1)),
                if_neg (by omega : ¬ ((j.val - 1) % 2 = 0))]
              have hidx : (⟨(j.val - 1) / 2, by omega⟩ : Fin (htL l)).val = c := by dsimp; omega
              rw [if_pos hidx]; rfl
            · have hne1 : ADDR_WBUF + BitVec.ofNat 64 (8 * j.val) ≠ ADDR_WBUF + BitVec.ofNat 64 (8 * (1 + 2 * c + 1)) := by
                intro h; have := congrArg BitVec.toNat h; simp only [ADDR_WBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
              rw [if_neg hne1]
              by_cases hj0 : j.val = 1 + 2 * c
              · have heq0 : ADDR_WBUF + BitVec.ofNat 64 (8 * j.val) = ADDR_WBUF + BitVec.ofNat 64 (8 * (1 + 2 * c)) := by rw [hj0]
                rw [if_pos heq0, dif_pos (by omega : j.val < 1 + 2 * (c + 1)),
                  if_pos (by omega : (j.val - 1) % 2 = 0)]
                have hidx : (⟨(j.val - 1) / 2, by omega⟩ : Fin (htL l)).val = c := by dsimp; omega
                rw [if_pos hidx]; rfl
              · have hne0 : ADDR_WBUF + BitVec.ofNat 64 (8 * j.val) ≠ ADDR_WBUF + BitVec.ofNat 64 (8 * (1 + 2 * c)) := by
                  intro h; have := congrArg BitVec.toNat h; simp only [ADDR_WBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
                rw [if_neg hne0,
                  hmem03 _ (fun rng hrng => by
                    simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng
                    right; simp only [ADDR_WBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
                  hwbuf.2 j hj]
                by_cases hlt : j.val < 1 + 2 * c
                · rw [dif_pos hlt, dif_pos (by omega : j.val < 1 + 2 * (c + 1))]
                  have hne_idx : (⟨(j.val - 1) / 2, by omega⟩ : Fin (htL l)).val ≠ c := by dsimp; omega
                  rw [if_neg hne_idx]
                · rw [dif_neg hlt, dif_neg (by omega : ¬ (j.val < 1 + 2 * (c + 1)))]
        · exact hreg03.trans hregPost (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm)
        · intro a ha
          have h0 := ha (0x1000, 0x1060) (by simp)
          have h1 := ha (0x1600, 0x1780) (by simp)
          rw [hmemPost a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
            hmem03 a (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; exact h0)]
        · simp only [ExecCost.add, hvSymWotsPre.res] at hc1_st ⊢; omega
        · simp only [ExecCost.add, hvSymWotsPre.res] at hc1_cyc ⊢; omega
        · simp [ExecCost.add, hc1_blk]
        · simp [ExecCost.add, hc1_cal])
    have hpre_st : hvSymWotsPre.res.steps = 22 := rfl
    cases m with
    | zero =>
      have hsum1 : (∑ j : Fin (0 + 1), (htW l - 1 - extractDigitC l w1 w2 ⟨c + j.val, by omega⟩)) = htW l - 1 - d := by
        rw [Fin.sum_univ_one]; simp [d]
      rw [htVerifyWotsLoopIdeal, dif_pos hc]
      have h0eq : (fun endC => htVerifyWotsLoopIdeal l lf ta w1 w2 (sig.ht l).wots 0 (c + 1)
          (fun j => if j.val = c then endC else acc j)) =
          (fun endC => pure (fun j => if j.val = c then endC else acc j)) := rfl
      rw [h0eq]
      refine (SimRun.bind_pure (fun endC => fun j : Fin (htL l) => if j.val = c then endC else acc j) hiter).conseq
        (by rw [hsum1, hpre_st]; omega) ?_
      rintro t ends cost ⟨endC, ⟨htpc, _, ht24, hwbuf', hreg, hmem, hst, hcyc, hblk, hcal⟩, rfl⟩ _
      have hnot : ¬ (c + 1 < htL l) := by omega
      rw [if_neg hnot] at htpc
      have hc1 : c + 1 = htL l := by omega
      have hwbuf_end : WbufInvL t l lf ta (htL l) le_rfl (fun j => if j.val = c then endC else acc j) :=
        ⟨hwbuf'.1, fun j hj => by simpa only [hc1] using hwbuf'.2 j hj⟩
      refine ⟨htpc, ht24, hwbuf_end, hreg, hmem,
        by rw [hsum1]; omega,
        by rw [hsum1]; omega,
        by rw [hsum1]; exact hblk,
        by rw [hsum1]; exact hcal⟩
    | succ m' =>
      set sumTail : Nat := ∑ j : Fin (m' + 1), (htW l - 1 - extractDigitC l w1 w2 ⟨c + 1 + j.val, by omega⟩)
      have hsum_eq : (∑ j : Fin (m' + 2), (htW l - 1 - extractDigitC l w1 w2 ⟨c + j.val, by omega⟩)) =
          (htW l - 1 - d) + sumTail := by
        rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, d, sumTail]
        congr 1; apply Finset.sum_congr rfl; intro j _; congr 2; apply Fin.ext; dsimp; omega
      rw [htVerifyWotsLoopIdeal, dif_pos hc]
      refine (SimRun.bind_flat hiter (m₂ := 50 * (m' + 1) + 27 * sumTail)
        (ideal₂ := fun endC => htVerifyWotsLoopIdeal l lf ta w1 w2 (sig.ht l).wots (m' + 1) (c + 1)
          (fun j => if j.val = c then endC else acc j))
        (fun s1 endC c1 hP1 _ => by
          obtain ⟨hs1_pc, hs1_21, hs1_24, hwbuf1, hreg1, hmem1, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩ := hP1
          rw [if_pos (by omega : c + 1 < htL l)] at hs1_pc
          have hsig1 : SigInMem s1 sig := SigInMem.of_memEqOutside hsig hmem1 (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
          have hdig1 : WotsDigInMem s1 l w1 w2 := fun ch => by
            rw [hmem1 _ (fun rng hrng => by
              have hch := ch.isLt
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl
              · right; simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              · left; simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
            exact hdig ch
          have hz1 : ∀ j : Fin (htL l), c + 1 ≤ j.val → ((if j.val = c then endC else acc j) : NodeC).2.2.val = 0 := by
            intro j hj; rw [if_neg (by omega : j.val ≠ c)]; exact hz j (by omega)
          have htail := ih (c + 1) (by omega) (by omega) _ hz1 s1 hs1_pc hsig1 hdig1 hwbuf1
            ((hreg1 .x8 (by decide)).trans h8) ((hreg1 .x18 (by decide)).trans h18)
            ((hreg1 .x19 (by decide)).trans h19) hs1_21 ((hreg1 .x22 (by decide)).trans h22)
            ((hreg1 .x23 (by decide)).trans h23) hs1_24 ((hreg1 .x25 (by decide)).trans h25)
          refine htail.conseq le_rfl ?_
          rintro t ends c2 ⟨htpc, ht24, hwbuf2, hreg2, hmem2, hc2_st, hc2_cyc, hc2_blk, hc2_cal⟩ _
          refine ⟨htpc, ht24, hwbuf2, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), hmem1.trans hmem2,
            ?_, ?_, ?_, ?_⟩
          · rw [hsum_eq]; simp only [ExecCost.add, sumTail] at hc1_st hc2_st ⊢; omega
          · rw [hsum_eq]; simp only [ExecCost.add, sumTail, ORACLE_QUERY_RISCV_CYCLES] at hc1_cyc hc2_cyc ⊢; omega
          · rw [hsum_eq]; simp only [ExecCost.add, hc1_blk, hc2_blk, sumTail]
          · rw [hsum_eq]; simp only [ExecCost.add, hc1_cal, hc2_cal, sumTail])).conseq
        (by rw [hsum_eq, hpre_st]; omega) (fun _ _ _ h _ => h)

private def hvXmssClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21, .x23, .x24, .x25, .x28, .x29, .x30, .x31]

private theorem hv_xmss_loop_spec (l : Fin 4) (lf : Nat) (hlf : lf < 2 ^ htH l) (ta : Word)
    (sig : Sig) (payload : Nat) (hpay : payload < 2 ^ htP l) :
    ∀ (rem k : Nat) (_hkr : k + rem = htH l) (_hpos : 0 < rem) (cur : NodeM) (s : MachineState),
      s.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 143) →
      SigInMem s sig →
      s.getReg .x8 = BitVec.ofNat 64 l.val →
      s.getReg .x18 = BitVec.ofNat 64 lf →
      s.getReg .x19 = ta →
      s.getReg .x20 = BitVec.ofNat 64 payload →
      s.getReg .x21 = BitVec.ofNat 64 k →
      s.getReg .x22 = BitVec.ofNat 64 (htH l) →
      s.getReg .x23 = cur.1 →
      s.getReg .x24 = cur.2.1.zeroExtend 64 →
      s.getReg .x25 = quint64 cur.2.2 →
      s.getReg .x26 = BitVec.ofNat 64 (htAuthBase l) →
      SimRun verifyImage s (htVerifyXmssLoopIdeal l lf ta (splicedAuth l (sig.ht l) payload) rem k cur) (76 * rem)
        (fun t ans cost =>
          t.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 185) ∧
          t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
          t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
          t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
          t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
          RegsPreserved hvXmssClob s t ∧
          MemEqOutside hashBufRange s t ∧
          cost.steps ≤ 76 * rem ∧
          cost.cycles ≤ (86 + ORACLE_QUERY_RISCV_CYCLES) * rem ∧
          cost.blocks = rem ∧ cost.calls = rem) := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro k hkr _ cur s hpc hsig h8 h18 h19 h20 h21 h22 h23 h24 h25 h26
    have hk : k < htH l := by omega
    have hH10 : htH l ≤ 10 := by fin_cases l <;> decide
    have hlf1024 : lf < 1024 := lt_of_lt_of_le hlf (Nat.pow_le_pow_right (by decide) hH10)
    have hab_lt : htAuthBase l + k < N_NODES := by
      fin_cases l <;> (simp [htAuthBase, htH, N_NODES] at hk ⊢; omega)
    have hnarr_addr : ((BitVec.ofNat 64 (htAuthBase l) + BitVec.ofNat 64 k) <<< 5) + 0x2000#64 =
        ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      unfold N_NODES at hab_lt; omega
    have hnarr_addr8 : ((BitVec.ofNat 64 (htAuthBase l) + BitVec.ofNat 64 k) <<< 5) + 0x2008#64 =
        ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k) + 8) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      unfold N_NODES at hab_lt; omega
    have hnarr_addr16 : ((BitVec.ofNat 64 (htAuthBase l) + BitVec.ofNat 64 k) <<< 5) + 0x2010#64 =
        ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k) + 16) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      unfold N_NODES at hab_lt; omega
    have hoblP : hvSymXPre.res.obligs s := by
      simp only [Result.obligs, hvSymXPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        h21, h26, show (5#64 : Word).toNat % 64 = 5 from rfl, hnarr_addr, hnarr_addr8, hnarr_addr16, BitVec.add_zero]
      refine ⟨?_, ?_, ?_⟩ <;>
        (apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold N_NODES at hab_lt; omega))
    have hstP := symRun_reloc hvSymXPre hvIndepXPre (hvSub 143 8 hvBlkXPre rfl (by decide)) s hpc hoblP
    set s1 := hvSymXPre.res.st.toState s (hvSymXPre.res.pc.eval s + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 143)) - 0x1000#64)) with hs1
    have hregP : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s s1 := SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hvMemNilXPre s _
    have han := sigAuth_narr s sig hsig l ⟨k, hk⟩
    have hs1_7 : s1.getReg .x7 = ((sig.ht l).auth ⟨k, hk⟩).1 := by
      rw [hs1, SymState.toState_getReg]
      simp only [hvSymXPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h21, h26,
        show (5#64 : Word).toNat % 64 = 5 from rfl, hnarr_addr, BitVec.add_zero]; exact han.1
    have hs1_28 : s1.getReg .x28 = ((sig.ht l).auth ⟨k, hk⟩).2.1.zeroExtend 64 := by
      rw [hs1, SymState.toState_getReg]
      simp only [hvSymXPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h21, h26,
        show (5#64 : Word).toNat % 64 = 5 from rfl, hnarr_addr8]; exact han.2.1
    have hs1_29 : s1.getReg .x29 = quint64 ((sig.ht l).auth ⟨k, hk⟩).2.2 := by
      rw [hs1, SymState.toState_getReg]
      simp only [hvSymXPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h21, h26,
        show (5#64 : Word).toNat % 64 = 5 from rfl, hnarr_addr16]; exact han.2.2
    -- Splice stage `[150..151]` -> `s2` at `[152]` with `(t2, t3, t4) = splicedAuth l (sig.ht l) payload ⟨k, hk⟩`
    set sib := splicedAuth l (sig.ht l) payload ⟨k, hk⟩
    have hsp : ∃ stS s2, stS ≤ 9 ∧ Steps verifyImage s stS stS s2 ∧
        s2.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 152) ∧
        s2.getReg .x7 = sib.1 ∧ s2.getReg .x28 = sib.2.1.zeroExtend 64 ∧ s2.getReg .x29 = quint64 sib.2.2 ∧
        RegsPreserved [.x5, .x6, .x7, .x28, .x29] s s2 ∧ (∀ a, s2.getMem a = s.getMem a) := by
      by_cases hk0 : k = 0
      · have hs1_pc : s1.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 151) := by
          rw [hs1, SymState.toState_pc]; simp only [hvSymXPre.res, E.eval, CmpOp.eval, h21, hk0]; decide
        have hstSp := symRun_reloc hvSymXSplice hvIndepXSplice (hvSub 151 1 hvBlkXSplice rfl (by decide)) s1 hs1_pc
          (by simp [Result.obligs, hvSymXSplice.res, Oblig.all])
        set s2 := hvSymXSplice.res.st.toState s1 (hvSymXSplice.res.pc.eval s1 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 151)) - 0x1000#64)) with hs2
        have hregSp : RegsPreserved [.x7] s1 s2 := SymState.regsPreserved (by decide) s1 _
        refine ⟨_, s2, by simp [hvSymXPre.res, hvSymXSplice.res], hstP.trans hstSp,
          by rw [hs2, SymState.toState_pc]; simp only [hvSymXSplice.res, E.eval]; decide,
          ?_, by rw [hregSp .x28 (by decide), hs1_28]; simp [sib, splicedAuth, hk0, carrySplice],
          by rw [hregSp .x29 (by decide), hs1_29]; simp [sib, splicedAuth, hk0, carrySplice],
          hregP.trans hregSp (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm),
          fun a => (SymState.memEq_of_nil hvMemNilXSplice s1 _ a).trans (hmemP a)⟩
        rw [hs2, SymState.toState_getReg]
        simp only [hvSymXSplice.res, RegFile.get, E.eval, BinOp.eval, hs1_7, hregP .x20 (by decide), h20,
          sib, splicedAuth, hk0, ↓reduceIte, carrySplice, Nat.mod_eq_of_lt hpay]
      · have hne0 : (BitVec.ofNat 64 k == 0#64) = false := by
          simp only [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact hk0 this
        refine ⟨_, s1, by simp [hvSymXPre.res], hstP,
          by rw [hs1, SymState.toState_pc]; simp only [hvSymXPre.res, E.eval, CmpOp.eval, bne, h21, hne0, Bool.not_false, ↓reduceIte]; decide,
          by rw [hs1_7]; simp [sib, splicedAuth, hk0],
          by rw [hs1_28]; simp [sib, splicedAuth, hk0],
          by rw [hs1_29]; simp [sib, splicedAuth, hk0],
          hregP, hmemP⟩
    obtain ⟨stS, s2, hstS_le, hstSp, hs2_pc, hs2_7, hs2_28, hs2_29, hreg2, hmem2⟩ := hsp
    -- Order `(cur, sib)` vs `(sib, cur)` `[152..167]` -> `s4` at `[168]`
    set idx := lf / 2 ^ k
    have hidx_lt : idx < 1024 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlf1024
    have hidx_eq : BitVec.ofNat 64 lf >>> k = BitVec.ofNat 64 idx := by
      apply BitVec.eq_of_toNat_eq; rw [bv_shr_ofNat_toNat _ _ (by omega), bv_ofNat_toNat_of_lt (by omega)]
    have hstO := symRun_reloc hvSymXOrd hvIndepXOrd (hvSub 152 3 hvBlkXOrd rfl (by decide)) s2 hs2_pc
      (by simp [Result.obligs, hvSymXOrd.res, Oblig.all])
    set s3 := hvSymXOrd.res.st.toState s2 (hvSymXOrd.res.pc.eval s2 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 152)) - 0x1000#64)) with hs3
    have hregO : RegsPreserved [.x30, .x31] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmemO : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil hvMemNilXOrd s2 _
    have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 lf := (hreg2 .x18 (by decide)).trans h18
    have hs2_21 : s2.getReg .x21 = BitVec.ofNat 64 k := (hreg2 .x21 (by decide)).trans h21
    have hs3_30 : s3.getReg .x30 = BitVec.ofNat 64 idx := by
      rw [hs3, SymState.toState_getReg]
      simp only [hvSymXOrd.res, RegFile.get, E.eval, BinOp.eval, hs2_18, hs2_21,
        show (BitVec.ofNat 64 k).toNat % 64 = k by rw [bv_ofNat_toNat_of_lt (by omega)]; omega, hidx_eq]
    set p := if idx % 2 = 0 then (cur, sib) else (sib, cur)
    have hord : ∃ stO s4, stO ≤ 10 ∧ Steps verifyImage s2 stO stO s4 ∧
        s4.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 168) ∧
        s4.getReg .x30 = BitVec.ofNat 64 idx ∧
        s4.getReg .x12 = p.1.1 ∧ s4.getReg .x13 = p.1.2.1.zeroExtend 64 ∧ s4.getReg .x14 = quint64 p.1.2.2 ∧
        s4.getReg .x15 = p.2.1 ∧ s4.getReg .x16 = p.2.2.1.zeroExtend 64 ∧ s4.getReg .x17 = quint64 p.2.2.2 ∧
        RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17, .x30, .x31] s2 s4 ∧ (∀ a, s4.getMem a = s2.getMem a) := by
      have hbr := bv_ofNat_and1_eq0 idx (by omega)
      by_cases hev : idx % 2 = 0
      · have hs3_pc : s3.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 155) := by
          rw [hs3, SymState.toState_pc]
          simp only [hvSymXOrd.res, E.eval, BinOp.eval, CmpOp.eval, bne, hs2_18, hs2_21,
            show (BitVec.ofNat 64 k).toNat % 64 = k by rw [bv_ofNat_toNat_of_lt (by omega)]; omega,
            hidx_eq, hbr, hev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
        have hstE := symRun_reloc hvSymXEven hvIndepXEven (hvSub 155 7 hvBlkXEven rfl (by decide)) s3 hs3_pc
          (by simp [Result.obligs, hvSymXEven.res, Oblig.all])
        set s4 := hvSymXEven.res.st.toState s3 (hvSymXEven.res.pc.eval s3 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 155)) - 0x1000#64)) with hs4
        have hregE : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] s3 s4 := SymState.regsPreserved (by decide) s3 _
        refine ⟨_, s4, by simp [hvSymXOrd.res, hvSymXEven.res], hstO.trans hstE,
          by rw [hs4, SymState.toState_pc]; simp only [hvSymXEven.res, E.eval]; decide,
          (hregE .x30 (by decide)).trans hs3_30,
          by rw [hs4, SymState.toState_getReg]; simp [hvSymXEven.res, RegFile.get, E.eval, hregO .x23 (by decide), hreg2 .x23 (by decide), h23, p, hev],
          by rw [hs4, SymState.toState_getReg]; simp [hvSymXEven.res, RegFile.get, E.eval, hregO .x24 (by decide), hreg2 .x24 (by decide), h24, p, hev],
          by rw [hs4, SymState.toState_getReg]; simp [hvSymXEven.res, RegFile.get, E.eval, hregO .x25 (by decide), hreg2 .x25 (by decide), h25, p, hev],
          by rw [hs4, SymState.toState_getReg]; simp [hvSymXEven.res, RegFile.get, E.eval, hregO .x7 (by decide), hs2_7, p, hev],
          by rw [hs4, SymState.toState_getReg]; simp [hvSymXEven.res, RegFile.get, E.eval, hregO .x28 (by decide), hs2_28, p, hev],
          by rw [hs4, SymState.toState_getReg]; simp [hvSymXEven.res, RegFile.get, E.eval, hregO .x29 (by decide), hs2_29, p, hev],
          hregO.trans hregE (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm),
          fun a => (SymState.memEq_of_nil hvMemNilXEven s3 _ a).trans (hmemO a)⟩
      · have hs3_pc : s3.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 162) := by
          rw [hs3, SymState.toState_pc]
          simp only [hvSymXOrd.res, E.eval, BinOp.eval, CmpOp.eval, bne, hs2_18, hs2_21,
            show (BitVec.ofNat 64 k).toNat % 64 = k by rw [bv_ofNat_toNat_of_lt (by omega)]; omega,
            hidx_eq, hbr, hev, decide_false, Bool.not_false, ↓reduceIte]; decide
        have hstD := symRun_reloc hvSymXOdd hvIndepXOdd (hvSub 162 6 hvBlkXOdd rfl (by decide)) s3 hs3_pc
          (by simp [Result.obligs, hvSymXOdd.res, Oblig.all])
        set s4 := hvSymXOdd.res.st.toState s3 (hvSymXOdd.res.pc.eval s3 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 162)) - 0x1000#64)) with hs4
        have hregD : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] s3 s4 := SymState.regsPreserved (by decide) s3 _
        refine ⟨_, s4, by simp [hvSymXOrd.res, hvSymXOdd.res], hstO.trans hstD,
          by rw [hs4, SymState.toState_pc]; simp only [hvSymXOdd.res, E.eval]; decide,
          (hregD .x30 (by decide)).trans hs3_30,
          by rw [hs4, SymState.toState_getReg]; simp [hvSymXOdd.res, RegFile.get, E.eval, hregO .x7 (by decide), hs2_7, p, hev],
          by rw [hs4, SymState.toState_getReg]; simp [hvSymXOdd.res, RegFile.get, E.eval, hregO .x28 (by decide), hs2_28, p, hev],
          by rw [hs4, SymState.toState_getReg]; simp [hvSymXOdd.res, RegFile.get, E.eval, hregO .x29 (by decide), hs2_29, p, hev],
          by rw [hs4, SymState.toState_getReg]; simp [hvSymXOdd.res, RegFile.get, E.eval, hregO .x23 (by decide), hreg2 .x23 (by decide), h23, p, hev],
          by rw [hs4, SymState.toState_getReg]; simp [hvSymXOdd.res, RegFile.get, E.eval, hregO .x24 (by decide), hreg2 .x24 (by decide), h24, p, hev],
          by rw [hs4, SymState.toState_getReg]; simp [hvSymXOdd.res, RegFile.get, E.eval, hregO .x25 (by decide), hreg2 .x25 (by decide), h25, p, hev],
          hregO.trans hregD (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm),
          fun a => (SymState.memEq_of_nil hvMemNilXOdd s3 _ a).trans (hmemO a)⟩
    obtain ⟨stO, s4, hstO_le, hstOrd, hs4_pc, hs4_30, hs4_12, hs4_13, hs4_14, hs4_15, hs4_16, hs4_17, hreg4, hmem4⟩ := hord
    -- Hash prep `[168..176]` + JAL `hash_merge_m` `[177]`
    have hstH := symRun_reloc hvSymXHash hvIndepXHash (hvSub 168 9 hvBlkXHash rfl (by decide)) s4 hs4_pc
      (by simp [Result.obligs, hvSymXHash.res, Oblig.all])
    set s5 := hvSymXHash.res.st.toState s4 (hvSymXHash.res.pc.eval s4 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 168)) - 0x1000#64)) with hs5
    have hs5_pc : s5.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 177) := by
      rw [hs5, SymState.toState_pc]; simp only [hvSymXHash.res, E.eval]; decide
    have hregH : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s4 s5 := SymState.regsPreserved (by decide) s4 _
    have hmemH : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil hvMemNilXHash s4 _
    have hfjM : fetch verifyImage s5 = some (.base (.JAL .x1 (-4264#21))) := by
      rw [CodeAt.fetch_at codeAt_VF_ht_verify 177 0xf59fe0ef#32 rfl s5 hs5_pc]; rfl
    have hstJM := Steps.of_jal_ra hfjM
    set s6 := (s5.setReg .x1 (s5.pc + 4#64)).setPC (s5.pc + signExtend21 (-4264#21)) with hs6
    have hidx_shr : BitVec.ofNat 64 idx >>> 1 = BitVec.ofNat 64 (idx / 2) := by
      apply BitVec.eq_of_toNat_eq; rw [bv_shr_ofNat_toNat _ 1 (by omega), bv_ofNat_toNat_of_lt (by omega)]; rfl
    have hhm := hashMergeM_spec codeAt_VF_hash_merge_m s6 (by change s5.pc + _ = _; rw [hs5_pc]; decide)
      (w0XmssNode l.val (k + 1) (idx / 2)) ta p.1 p.2
      (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5, SymState.toState_getReg]
          simp only [hvSymXHash.res, RegFile.get, E.eval, BinOp.eval,
            hreg4 .x8 (by decide), hreg2 .x8 (by decide), h8,
            hreg4 .x21 (by decide), hs2_21, hs4_30, bv_ofNat_add,
            show (1#64 : Word).toNat % 64 = 1 from rfl, hidx_shr,
            show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
            show (16#64 : Word).toNat % 64 = 16 from rfl]
          exact w0XmssNode_rv64 l.val (k + 1) (idx / 2) l.isLt (by omega) (by omega))
      (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5, SymState.toState_getReg]; simp [hvSymXHash.res, RegFile.get, E.eval, hreg4 .x19 (by decide), hreg2 .x19 (by decide), h19])
      (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5, SymState.toState_getReg]; simp [hvSymXHash.res, RegFile.get, E.eval, hs4_12])
      (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5, SymState.toState_getReg]; simp [hvSymXHash.res, RegFile.get, E.eval, hs4_13])
      (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5, SymState.toState_getReg]; simp [hvSymXHash.res, RegFile.get, E.eval, hs4_14])
      (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5, SymState.toState_getReg]; simp [hvSymXHash.res, RegFile.get, E.eval, hs4_15])
      (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5, SymState.toState_getReg]; simp [hvSymXHash.res, RegFile.get, E.eval, hs4_16])
      (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5, SymState.toState_getReg]; simp [hvSymXHash.res, RegFile.get, E.eval, hs4_17])
    have hpre := SimRun.steps_then (((hstSp.trans hstOrd).trans hstH).trans hstJM) hhm
    cases m with
    | zero =>
      have hk_last : k + 1 = htH l := by omega
      have hfin := hpre.then_steps_var (M := 2)
        (Q := fun t ans cost =>
          t.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 185) ∧
          t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
          t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
          t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
          t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
          RegsPreserved hvXmssClob s t ∧
          MemEqOutside hashBufRange s t ∧
          cost.steps ≤ 76 * 1 ∧ cost.cycles ≤ (86 + ORACLE_QUERY_RISCV_CYCLES) * 1 ∧
          cost.blocks = 1 ∧ cost.calls = 1)
        (fun s7 ans cM hPM _ => by
          obtain ⟨cM', ⟨hs7_pc, hm0, hm8, hm16, hm24, hregHM, hmemHM, rfl⟩, _, rfl⟩ := hPM
          have hs7_pc' : s7.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 178) := by
            rw [hs7_pc, hs6, jal_getReg_x1, hs5_pc]; decide
          have hstS := symRun_reloc hvSymXStep hvIndepXStep (hvSub 178 2 hvBlkXStep rfl (by decide)) s7 hs7_pc'
            (by simp [Result.obligs, hvSymXStep.res, Oblig.all])
          set s8 := hvSymXStep.res.st.toState s7 (hvSymXStep.res.pc.eval s7 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 178)) - 0x1000#64)) with hs8
          have hregS : RegsPreserved [.x21] s7 s8 := SymState.regsPreserved (by decide) s7 _
          have hmemS : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil hvMemNilXStep s7 _
          have hs7_21 : s7.getReg .x21 = BitVec.ofNat 64 k := by
            rw [hregHM .x21 (by decide), hs6, jal_getReg_ne _ _ _ (by decide), hregH .x21 (by decide), hreg4 .x21 (by decide), hs2_21]
          have hs7_22 : s7.getReg .x22 = BitVec.ofNat 64 (htH l) := by
            rw [hregHM .x22 (by decide), hs6, jal_getReg_ne _ _ _ (by decide), hregH .x22 (by decide), hreg4 .x22 (by decide), hreg2 .x22 (by decide), h22]
          have heq_bv : (BitVec.ofNat 64 k + 1#64 == BitVec.ofNat 64 (htH l)) = true := by
            rw [bv_ofNat_add, hk_last]; simp
          refine ⟨2, 2, s8, le_rfl, Steps.of_eq hstS (by simp [hvSymXStep.res]) (by simp [hvSymXStep.res]),
            by rw [hs8, SymState.toState_pc]; simp only [hvSymXStep.res, E.eval, BinOp.eval, CmpOp.eval, hs7_21, hs7_22, heq_bv, ↓reduceIte]; decide,
            by rw [hmemS]; exact hm0, by rw [hmemS]; exact hm8, by rw [hmemS]; exact hm16, by rw [hmemS]; exact hm24,
            fun r hr => by
              have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
              rw [hregS r (fun hm => hr (reg_mem_of_subset rfl hm)), hregHM r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hs6, jal_getReg_ne _ _ _ hr1, hregH r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hreg4 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm))],
            fun a ha => by rw [hmemS, hmemHM a ha, hs6, jal_getMem, hmemH, hmem4, hmem2],
            by simp only [ExecCost.add, hvSymXHash.res]; omega,
            by simp only [ExecCost.add, hvSymXHash.res]; omega,
            by simp [ExecCost.add], by simp [ExecCost.add]⟩)
      rw [htVerifyXmssLoopIdeal, dif_pos hk]
      exact hfin.conseq (by simp [hvSymXHash.res]; omega) (fun _ _ _ h _ => h)
    | succ m' =>
      have hkne : k + 1 ≠ htH l := by omega
      have hne_bv : (BitVec.ofNat 64 k + 1#64 == BitVec.ofNat 64 (htH l)) = false := by
        rw [bv_ofNat_add]; simp only [beq_eq_false_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hkne this
      rw [htVerifyXmssLoopIdeal, dif_pos hk]
      refine (SimRun.bind_flat hpre (m₂ := 22 + 76 * (m' + 1))
        (ideal₂ := fun ans => htVerifyXmssLoopIdeal l lf ta (splicedAuth l (sig.ht l) payload) (m' + 1) (k + 1) (loNodeM ans))
        (fun s7 ans cM hPM _ => by
          obtain ⟨cM', ⟨hs7_pc, hm0, hm8, hm16, hm24, hregHM, hmemHM, rfl⟩, _, rfl⟩ := hPM
          have hs7_pc' : s7.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 178) := by
            rw [hs7_pc, hs6, jal_getReg_x1, hs5_pc]; decide
          have hstS := symRun_reloc hvSymXStep hvIndepXStep (hvSub 178 2 hvBlkXStep rfl (by decide)) s7 hs7_pc'
            (by simp [Result.obligs, hvSymXStep.res, Oblig.all])
          set s8 := hvSymXStep.res.st.toState s7 (hvSymXStep.res.pc.eval s7 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 178)) - 0x1000#64)) with hs8
          have hregS : RegsPreserved [.x21] s7 s8 := SymState.regsPreserved (by decide) s7 _
          have hmemS : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil hvMemNilXStep s7 _
          have hs7_21 : s7.getReg .x21 = BitVec.ofNat 64 k := by
            rw [hregHM .x21 (by decide), hs6, jal_getReg_ne _ _ _ (by decide), hregH .x21 (by decide), hreg4 .x21 (by decide), hs2_21]
          have hs7_22 : s7.getReg .x22 = BitVec.ofNat 64 (htH l) := by
            rw [hregHM .x22 (by decide), hs6, jal_getReg_ne _ _ _ (by decide), hregH .x22 (by decide), hreg4 .x22 (by decide), hreg2 .x22 (by decide), h22]
          have hs8_pc : s8.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 180) := by
            rw [hs8, SymState.toState_pc]; simp only [hvSymXStep.res, E.eval, BinOp.eval, CmpOp.eval, hs7_21, hs7_22, hne_bv, Bool.false_eq_true, ↓reduceIte]; decide
          have hs8_21 : s8.getReg .x21 = BitVec.ofNat 64 (k + 1) := by
            rw [hs8, SymState.toState_getReg]; simp only [hvSymXStep.res, RegFile.get, E.eval, BinOp.eval, hs7_21, bv_ofNat_add]
          have hfjH : fetch verifyImage s8 = some (.base (.JAL .x1 (-4400#21))) := by
            rw [CodeAt.fetch_at codeAt_VF_ht_verify 180 0xed1fe0ef#32 rfl s8 hs8_pc]; rfl
          have hstJH := Steps.of_jal_ra hfjH
          set s9 := (s8.setReg .x1 (s8.pc + 4#64)).setPC (s8.pc + signExtend21 (-4400#21)) with hs9
          obtain ⟨s10, hstHNM, hs10_pc, hs10_10, hs10_11, hs10_12, hregHNM, hmemHNM⟩ :=
            houtNodeM_spec codeAt_VF_hout_nodem s9 (by change s8.pc + _ = _; rw [hs8_pc]; decide) ans
              (by rw [hs9, jal_getMem, hmemS]; exact hm0) (by rw [hs9, jal_getMem, hmemS]; exact hm8)
              (by rw [hs9, jal_getMem, hmemS]; exact hm16) (by rw [hs9, jal_getMem, hmemS]; exact hm24)
          have hs10_pc' : s10.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 181) := by
            rw [hs10_pc, hs9, jal_getReg_x1, hs8_pc]; decide
          have hstN := symRun_reloc hvSymXNext hvIndepXNext (hvSub 181 4 hvBlkXNext rfl (by decide)) s10 hs10_pc'
            (by simp [Result.obligs, hvSymXNext.res, Oblig.all])
          set s11 := hvSymXNext.res.st.toState s10 (hvSymXNext.res.pc.eval s10 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 181)) - 0x1000#64)) with hs11
          have hs11_pc : s11.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 143) := by
            rw [hs11, SymState.toState_pc]; simp only [hvSymXNext.res, E.eval]; decide
          have hregN : RegsPreserved [.x23, .x24, .x25] s10 s11 := SymState.regsPreserved (by decide) s10 _
          have hmemN : ∀ a, s11.getMem a = s10.getMem a := SymState.memEq_of_nil hvMemNilXNext s10 _
          have hreg0_11 : RegsPreserved hvXmssClob s s11 := fun r hr => by
            have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
            rw [hregN r (fun hm => hr (reg_mem_of_subset rfl hm)), hregHNM r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hs9, jal_getReg_ne _ _ _ hr1, hregS r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregHM r (fun hm => hr (reg_mem_of_subset rfl hm)), hs6, jal_getReg_ne _ _ _ hr1,
              hregH r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg4 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm))]
          have hmem0_11 : MemEqOutside hashBufRange s s11 := fun a ha => by
            rw [hmemN, hmemHNM, hs9, jal_getMem, hmemS, hmemHM a ha, hs6, jal_getMem, hmemH, hmem4, hmem2]
          have hsig11 : SigInMem s11 sig := SigInMem.of_memEqOutside hsig hmem0_11
            (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; decide)
          have htail := ih (k + 1) (by omega) (by omega) (loNodeM ans) s11 hs11_pc hsig11
            ((hreg0_11 .x8 (by decide)).trans h8) ((hreg0_11 .x18 (by decide)).trans h18)
            ((hreg0_11 .x19 (by decide)).trans h19) ((hreg0_11 .x20 (by decide)).trans h20)
            (by rw [hregN .x21 (by decide), hregHNM .x21 (by decide), hs9, jal_getReg_ne _ _ _ (by decide), hs8_21])
            ((hreg0_11 .x22 (by decide)).trans h22)
            (by rw [hs11, SymState.toState_getReg]; simp [hvSymXNext.res, RegFile.get, E.eval, hs10_10])
            (by rw [hs11, SymState.toState_getReg]; simp [hvSymXNext.res, RegFile.get, E.eval, hs10_11])
            (by rw [hs11, SymState.toState_getReg]; simp [hvSymXNext.res, RegFile.get, E.eval, hs10_12])
            ((hreg0_11 .x26 (by decide)).trans h26)
          refine (SimRun.steps_then (((hstS.trans hstJH).trans hstHNM).trans hstN) htail).conseq (by simp only [hvSymXStep.res, hvSymXNext.res]; omega) ?_
          rintro t ans' cT ⟨cT', ⟨htpc, htm0, htm8, htm16, htm24, hregT, hmemT, hcT_st, hcT_cyc, hcT_blk, hcT_cal⟩, _, rfl⟩ _
          refine ⟨htpc, htm0, htm8, htm16, htm24, hreg0_11.trans hregT (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm),
            hmem0_11.trans hmemT, ?_, ?_, ?_, ?_⟩
          · simp only [ExecCost.add, hvSymXHash.res, hvSymXStep.res, hvSymXNext.res] at hcT_st ⊢; omega
          · simp only [ExecCost.add, hvSymXHash.res, hvSymXStep.res, hvSymXNext.res, ORACLE_QUERY_RISCV_CYCLES] at hcT_cyc ⊢; omega
          · simp only [ExecCost.add, hcT_blk]; omega
          · simp only [ExecCost.add, hcT_cal]; omega)).conseq (by simp only [hvSymXHash.res]; omega) (fun _ _ _ h _ => h)

private def hvLayerClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31]

private theorem hv_layer_spec (pos : Nat) (hpos_lt : pos < BGS_POS) (l : Fin 4)
    (claim : BitVec 256) (sig : Sig) (s : MachineState)
    (hpc : s.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 14))
    (hro : RodataAt s) (hdense : F5d.DenseAt s)
    (hpos : s.getMem ADDR_POS = BitVec.ofNat 64 pos) (hsig : SigInMem s sig)
    (hcl0 : s.getMem ADDR_CLAIM = claim.extractLsb' 0 64)
    (hcl8 : s.getMem (ADDR_CLAIM + 8#64) = claim.extractLsb' 64 64)
    (hcl16 : s.getMem (ADDR_CLAIM + 16#64) = claim.extractLsb' 128 64)
    (hcl24 : s.getMem (ADDR_CLAIM + 24#64) = claim.extractLsb' 192 64)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 l.val) :
    SimRun verifyImage s (htVerifyLayerIdeal pos l claim (sig.ht l))
      (2290 + denseEvalSteps l + 27 * htVerifyChains l)
      (fun t res cost =>
        (match res with
         | none => t.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 210) ∧ cost.blocks ≤ 1
         | some root256 =>
           t.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 185) ∧
           t.getMem ADDR_HOUT = root256.extractLsb' 0 64 ∧
           t.getMem (ADDR_HOUT + 8#64) = root256.extractLsb' 64 64 ∧
           t.getMem (ADDR_HOUT + 16#64) = root256.extractLsb' 128 64 ∧
           t.getMem (ADDR_HOUT + 24#64) = root256.extractLsb' 192 64 ∧
           cost.blocks = 7 + htVerifyChains l + htH l) ∧
        RegsPreserved hvLayerClob s t ∧
        MemEqOutside hvWorkRange s t ∧
        cost.steps ≤ 2290 + denseEvalSteps l + 27 * htVerifyChains l ∧
        cost.cycles ≤ 5120 + denseEvalCycles l + (35 + ORACLE_QUERY_RISCV_CYCLES) * htVerifyChains l ∧
        cost.blocks ≤ 7 + htVerifyChains l + htH l) := by
  have hl4 := l.isLt
  have hht_addr : (BitVec.ofNat 64 l.val <<< 7) + 0xfffb50#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
    fin_cases l <;> decide
  have hht_addr96 : (BitVec.ofNat 64 l.val <<< 7) + 0xfffbb0#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 96) := by
    fin_cases l <;> decide
  have hht_off : ∀ f : Fin 16,
      DATA_BASE + BitVec.ofNat 64 (128 * l.val) + BitVec.ofNat 64 (8 * f.val) =
        DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * f.val) := fun f => by
    have := f.isLt; apply BitVec.eq_of_toNat_eq; simp only [DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- 1. Layer header `[14..29]` + Dig1 `[30..40]` + Dig2 `[41..60]` + ecall `[61]`
  have hoblLH : hvSymLHdr.res.obligs s := by
    simp only [Result.obligs, hvSymLHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h8,
      show (7#64 : Word).toNat % 64 = 7 from rfl,
      show (0x1000000#64 + 0xfffffffffffffb50#64 : Word) = 0xfffb50#64 from rfl,
      show (0xfffb50#64 + 96#64 : Word) = 0xfffbb0#64 from rfl,
      hht_addr, hht_addr96, BitVec.add_zero]
    fin_cases l <;> decide
  have hstLH := symRun_reloc hvSymLHdr hvIndepLHdr (hvSub 14 16 hvBlkLHdr rfl (by decide)) s hpc hoblLH
  set s1 := hvSymLHdr.res.st.toState s (hvSymLHdr.res.pc.eval s + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 30) := by
    rw [hs1, SymState.toState_pc]; simp only [hvSymLHdr.res, E.eval]; decide
  have hregLH : RegsPreserved [.x5, .x6, .x7, .x9, .x18, .x19, .x28, .x29, .x30] s s1 := SymState.regsPreserved (by decide) s _
  have hmemLH : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hvMemNilLHdr s _
  have hs1_9 : s1.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
    rw [hs1, SymState.toState_getReg]
    simp only [hvSymLHdr.res, RegFile.get, E.eval, BinOp.eval, h8,
      show (7#64 : Word).toNat % 64 = 7 from rfl,
      show (0x1000000#64 + 0xfffffffffffffb50#64 : Word) = 0xfffb50#64 from rfl, hht_addr]
  have hsh_mem : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 96)) = BitVec.ofNat 64 (htShift l) := by
    exact hro.htParam l ⟨12, by decide⟩
  have hh_mem : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val)) = BitVec.ofNat 64 (htH l) := by
    simpa only [htParamField, Nat.mul_zero, Nat.add_zero] using hro.htParam l ⟨0, by decide⟩
  have hsh_lt64 : htShift l < 64 := by fin_cases l <;> decide
  have hh_lt64 : htH l < 64 := by fin_cases l <;> decide
  have hsh_add_lt64 : htShift l + htH l < 64 := by fin_cases l <;> decide
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 (htLeafIdx pos l) := by
    rw [hs1, SymState.toState_getReg]
    simp only [hvSymLHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8,
      show (7#64 : Word).toNat % 64 = 7 from rfl,
      show (0x1000000#64 + 0xfffffffffffffb50#64 : Word) = 0xfffb50#64 from rfl,
      hht_addr, hht_addr96, BitVec.add_zero, show (4352#64 : Word) = ADDR_POS from rfl, hpos, hsh_mem, hh_mem,
      show (BitVec.ofNat 64 (htShift l)).toNat % 64 = htShift l by rw [bv_ofNat_toNat_of_lt (by omega)]; omega,
      show (BitVec.ofNat 64 (htH l)).toNat % 64 = htH l by rw [bv_ofNat_toNat_of_lt (by omega)]; omega]
    exact ht_lf_rv64 pos hpos_lt l
  have hs1_19 : s1.getReg .x19 = htTreeAddr pos l := by
    rw [hs1, SymState.toState_getReg]
    simp only [hvSymLHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8,
      show (7#64 : Word).toNat % 64 = 7 from rfl,
      show (0x1000000#64 + 0xfffffffffffffb50#64 : Word) = 0xfffb50#64 from rfl,
      hht_addr, hht_addr96, BitVec.add_zero, show (4352#64 : Word) = ADDR_POS from rfl, hpos, hsh_mem, hh_mem]
    rw [bv_ofNat_add, show (BitVec.ofNat 64 (htShift l + htH l)).toNat % 64 = htShift l + htH l by rw [bv_ofNat_toNat_of_lt (by omega)]; omega]
    exact ht_ta_rv64 pos hpos_lt l
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 l.val := (hregLH .x8 (by decide)).trans h8
  have hctr_addr : (BitVec.ofNat 64 l.val <<< 3) + 0x10c0#64 = ADDR_CTRS + BitVec.ofNat 64 (8 * l.val) := by
    apply BitVec.eq_of_toNat_eq; simp only [ADDR_CTRS, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hoblD1 : hvSymDig1.res.obligs s1 := by
    simp only [Result.obligs, hvSymDig1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1_8,
      show (3#64 : Word).toNat % 64 = 3 from rfl, hctr_addr, BitVec.add_zero]
    apply accessValid_of_nat <;> (simp only [ADDR_CTRS, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hstD1 := symRun_reloc hvSymDig1 hvIndepDig1 (hvSub 30 11 hvBlkDig1 rfl (by decide)) s1 hs1_pc hoblD1
  set s2 := hvSymDig1.res.st.toState s1 (hvSymDig1.res.pc.eval s1 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 30)) - 0x1000#64)) with hs2
  have hs2_pc : s2.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 41) := by
    rw [hs2, SymState.toState_pc]; simp only [hvSymDig1.res, E.eval]; decide
  have hregD1 : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s1 s2 := SymState.regsPreserved (by decide) s1 _
  have hmemD1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil hvMemNilDig1 s1 _
  have hctr_lt : (sig.ht l).ctr.toNat < 2 ^ 24 := by
    have := (sig.ht l).ctr.isLt; have hle : htCtrBits l ≤ 24 := by fin_cases l <;> decide
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) hle)
  have hctr_zext : (sig.ht l).ctr.zeroExtend 64 = BitVec.ofNat 64 (sig.ht l).ctr.toNat := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans hctr_lt (by decide : 2 ^ 24 < 2 ^ 64))]
  have hlf_lt : htLeafIdx pos l < 2 ^ htH l := Nat.mod_lt _ (by positivity)
  have hlf1024 : htLeafIdx pos l < 1024 := lt_of_lt_of_le hlf_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by fin_cases l <;> decide : htH l ≤ 10))
  have hs2_28 : s2.getReg .x28 = w0WotsDigest l.val (htLeafIdx pos l) (sig.ht l).ctr.toNat := by
    rw [hs2, SymState.toState_getReg]
    simp only [hvSymDig1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs1_8, hs1_18,
      show (3#64 : Word).toNat % 64 = 3 from rfl, hctr_addr, BitVec.add_zero, hmemLH, hsig.2.2.2.2.2 l, hctr_zext,
      show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
      show (24#64 : Word).toNat % 64 = 24 from rfl]
    exact w0WotsDigest_rv64 l.val (htLeafIdx pos l) (sig.ht l).ctr.toNat hl4 hlf1024 hctr_lt
  have hstD2 := symRun_reloc hvSymDig2 hvIndepDig2 (hvSub 41 20 hvBlkDig2 rfl (by decide)) s2 hs2_pc
    (by simp [Result.obligs, hvSymDig2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  set s3 := hvSymDig2.res.st.toState s2 (hvSymDig2.res.pc.eval s2 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 41)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 61) := by
    rw [hs3, SymState.toState_pc]; simp only [hvSymDig2.res, E.eval]; decide
  have hregD2 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s2 s3 := SymState.regsPreserved (by decide) s2 _
  have hmemD2 : MemEqOutside hashBufRange s2 s3 := by
    rw [hs3]; apply SymState.memEqOutside s2 _
    intro kv hkv a ha; have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [hvSymDig2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq; have := congrArg BitVec.toNat heq; simp at h0 this; omega)
  have hf_ec1 : fetch verifyImage s3 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_VF_ht_verify 61 0x00000073#32 rfl s3 hs3_pc, decode_ecall]
  have hs3_5 : s3.getReg .x5 = 0#64 := by simp [hs3, hvSymDig2.res, RegFile.get, E.eval]
  have hs3_10 : s3.getReg .x10 = ADDR_HBUF := by simp [hs3, hvSymDig2.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs3_11 : s3.getReg .x11 = 64#64 := by simp [hs3, hvSymDig2.res, RegFile.get, E.eval]
  have hs3_12 : s3.getReg .x12 = ADDR_HOUT := by simp [hs3, hvSymDig2.res, RegFile.get, E.eval, ADDR_HOUT]
  have hv1 : hashArgumentsValid s3 = true :=
    hashArgumentsValid_of s3 ADDR_HBUF ADDR_HOUT 1 hs3_10 hs3_11 hs3_12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq1 : hashInput s3 = reqWotsDigest l.val (htLeafIdx pos l) (sig.ht l).ctr.toNat (htTreeAddr pos l) claim := by
    apply hashInput_eq_qBlock1 s3 ADDR_HBUF hs3_10 hs3_11 (by decide) (by decide) <;>
      simp [hs3, SymState.toState_getMem, hvSymDig2.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
        hs2_28, hregD1 .x19 (by decide), hs1_19, hmemD1, hmemLH,
        show (4224#64 : Word) = ADDR_CLAIM from rfl, show (4232#64 : Word) = ADDR_CLAIM + 8#64 from rfl,
        show (4240#64 : Word) = ADDR_CLAIM + 16#64 from rfl, show (4248#64 : Word) = ADDR_CLAIM + 24#64 from rfl,
        hcl0, hcl8, hcl16, hcl24]
  have hdigStep := SimRun.steps_then ((hstLH.trans hstD1).trans hstD2) (SimRun.of_hash hf_ec1 hs3_5 hv1 hq1)
  -- 2. Bind `digAns` -> `wots_eval_digest` -> branch valid/invalid
  refine (SimRun.bind_flat hdigStep (m₂ := 2240 + denseEvalSteps l + 27 * htVerifyChains l) (fun s4 digAns c1 hP1 _ => by
    obtain ⟨c1', ⟨rfl, rfl⟩, _, rfl⟩ := hP1
    have hs4_pc : (writeHash s3 digAns).pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 62) := by
      rw [writeHash_pc, hs3_pc]; decide
    have hreg04 : RegsPreserved hvLayerClob s (writeHash s3 digAns) := fun r hr => by
      rw [writeHash_getReg, hregD2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregD1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregLH r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hmem04 : MemEqOutside hashBufRange s (writeHash s3 digAns) := fun a ha => by
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      rw [writeHash_getMem_ne s3 digAns a, hmemD2 a ha, hmemD1, hmemLH]
      all_goals (rw [hs3_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
    have hw4 := writeHash_getMem_words s3 digAns; rw [hs3_12] at hw4
    have hstWP := symRun_reloc hvSymWedPre hvIndepWedPre (hvSub 62 3 hvBlkWedPre rfl (by decide)) (writeHash s3 digAns) hs4_pc
      (by simp [Result.obligs, hvSymWedPre.res, Oblig.all])
    set s5 := hvSymWedPre.res.st.toState (writeHash s3 digAns) (hvSymWedPre.res.pc.eval (writeHash s3 digAns) + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 62)) - 0x1000#64)) with hs5
    have hs5_pc : s5.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 65) := by
      rw [hs5, SymState.toState_pc]; simp only [hvSymWedPre.res, E.eval]; decide
    have hregWP : RegsPreserved [.x10, .x11, .x12] (writeHash s3 digAns) s5 := SymState.regsPreserved (by decide) _ _
    have hmemWP : ∀ a, s5.getMem a = (writeHash s3 digAns).getMem a := SymState.memEq_of_nil hvMemNilWedPre _ _
    have hfjW : fetch verifyImage s5 = some (.base (.JAL .x1 (-2892#21))) := by
      rw [CodeAt.fetch_at codeAt_VF_ht_verify 65 0xcb4ff0ef#32 rfl s5 hs5_pc]; rfl
    have hstJW := Steps.of_jal_ra hfjW
    set s6 := (s5.setReg .x1 (s5.pc + 4#64)).setPC (s5.pc + signExtend21 (-2892#21)) with hs6
    have hro6 : RodataAt s6 := hro.of_memEqOutside (fun a ha => by rw [hs6, jal_getMem, hmemWP, hmem04 a ha])
      (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; decide)
    have hdense6 : F5d.DenseAt s6 := hdense.of_memEq (ranges := hashBufRange)
      (fun a ha => by rw [hs6, jal_getMem, hmemWP, hmem04 a ha])
      (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; decide)
    obtain ⟨stW, cycW, s7, hstW_le, hcycW_le, hstW, hs7_pc, hs7_10, hs7_11, hs7_dig, hregW, hmemW, _⟩ :=
      wotsEvalDigest_spec wotsEvalCode_VF s6 hro6 hdense6 (by change s5.pc + _ = _; rw [hs5_pc]; decide)
        l false 0 (by decide) digAns
        (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5, SymState.toState_getReg]
            simp [hvSymWedPre.res, RegFile.get, E.eval, hreg04 .x8 (by decide), h8])
        (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5, SymState.toState_getReg]; simp [hvSymWedPre.res, RegFile.get, E.eval])
        (by rw [hs6, jal_getReg_ne _ _ _ (by decide), hs5, SymState.toState_getReg]; simp [hvSymWedPre.res, RegFile.get, E.eval])
        (by rw [hs6, jal_getMem, hmemWP]; exact hw4.1) (by rw [hs6, jal_getMem, hmemWP]; exact hw4.2.1)
        (by rw [hs6, jal_getMem, hmemWP]; exact hw4.2.2.1) (by rw [hs6, jal_getMem, hmemWP]; exact hw4.2.2.2)
    have hs7_pc' : s7.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 66) := by
      rw [hs7_pc, hs6, jal_getReg_x1, hs5_pc]; decide
    have hstWB := symRun_reloc hvSymWedBr hvIndepWedBr (hvSub 66 1 hvBlkWedBr rfl (by decide)) s7 hs7_pc'
      (by simp [Result.obligs, hvSymWedBr.res, Oblig.all])
    set s8 := hvSymWedBr.res.st.toState s7 (hvSymWedBr.res.pc.eval s7 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 66)) - 0x1000#64)) with hs8
    have hregWB : ∀ r, s8.getReg r = s7.getReg r := fun r => by rw [hs8, SymState.toState_getReg]; cases r <;> rfl
    have hmemWB : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil hvMemNilWedBr s7 _
    have hreg08 : RegsPreserved hvLayerClob s s8 := fun r hr => by
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hregWB, hregW r (fun hm => hr (reg_mem_of_subset rfl hm)), hs6, jal_getReg_ne _ _ _ hr1,
        hregWP r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg04 r hr]
    have hmem08 : MemEqOutside hvWorkRange s s8 := fun a ha => by
      have h0 := ha (0x1000, 0x1060) (by simp [hvWorkRange])
      have h2 := ha (0x1500, 0x1780) (by simp [hvWorkRange])
      rw [hmemWB, hmemW a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
        hs6, jal_getMem, hmemWP, hmem04 a (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; exact h0)]
    set w := merkleWords digAns
    by_cases hval : wotsValidC l w.1 w.2 = true
    · -- Valid WOTS+C digest!
      simp only [hval, ↓reduceIte]
      have hs8_pc : s8.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 67) := by
        rw [hs8, SymState.toState_pc]; simp only [hvSymWedBr.res, E.eval, CmpOp.eval, hs7_10, hval, Bool.false_eq_true, ↓reduceIte]; decide
      have hstWI := symRun_reloc hvSymWbufInit hvIndepWbufInit (hvSub 67 5 hvBlkWbufInit rfl (by decide)) s8 hs8_pc
        (by simp [Result.obligs, hvSymWbufInit.res, Oblig.all])
      set s9 := hvSymWbufInit.res.st.toState s8 (hvSymWbufInit.res.pc.eval s8 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 67)) - 0x1000#64)) with hs9
      have hs9_pc : s9.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 72) := by
        rw [hs9, SymState.toState_pc]; simp only [hvSymWbufInit.res, E.eval]; decide
      have hregWI : RegsPreserved [.x5, .x6, .x20] s8 s9 := SymState.regsPreserved (by decide) s8 _
      have hmemWI : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil hvMemNilWbufInit s8 _
      obtain ⟨s10, hstZero, hs10_pc, hs10_zero, hregZero, hmemZero⟩ :=
        hv_wbuf_zero_loop 48 0 rfl (by decide) s9 hs9_pc
          (by rw [hs9, SymState.toState_getReg]; simp [hvSymWbufInit.res, RegFile.get, E.eval, ADDR_WBUF])
          (by rw [hs9, SymState.toState_getReg]; simp [hvSymWbufInit.res, RegFile.get, E.eval, ADDR_WBUF])
          (fun _ h => by omega)
      have hs9_9 : s9.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
        rw [hregWI .x9 (by decide), hregWB, hregW .x9 (by decide), hs6, jal_getReg_ne _ _ _ (by decide),
          hregWP .x9 (by decide), writeHash_getReg, hregD2 .x9 (by decide), hregD1 .x9 (by decide), hs1_9]
      have hs10_9 : s10.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := (hregZero .x9 (by decide)).trans hs9_9
      have hstWOI1 := symRun_reloc hvSymWotsInit1 hvIndepWotsInit1 (hvSub 75 9 hvBlkWotsInit1 rfl (by decide)) s10 hs10_pc
        (by simp [Result.obligs, hvSymWotsInit1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
      set s10a := hvSymWotsInit1.res.st.toState s10 (hvSymWotsInit1.res.pc.eval s10 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 75)) - 0x1000#64)) with hs10a
      have hs10a_pc : s10a.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 84) := by
        rw [hs10a, SymState.toState_pc]; simp only [hvSymWotsInit1.res, E.eval]; decide
      have hregWOI1 : RegsPreserved [.x5, .x6] s10 s10a := SymState.regsPreserved (by decide) s10 _
      have hmemWOI1 : MemEqOutside [(0x1600, 0x1780)] s10 s10a := by
        rw [hs10a]; apply SymState.memEqOutside s10 _
        intro kv hkv a ha; have h0 := ha (0x1600, 0x1780) (by simp)
        simp only [hvSymWotsInit1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq
        have := congrArg BitVec.toNat heq; simp at h0 this; omega
      have hs10a_9 : s10a.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := (hregWOI1 .x9 (by decide)).trans hs10_9
      have hoblWOI2 : hvSymWotsInit2.res.obligs s10a := by
        simp only [Result.obligs, hvSymWotsInit2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs10a_9]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (apply accessValid_of_nat <;> (simp only [DATA_BASE, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
      have hstWOI2 := symRun_reloc hvSymWotsInit2 hvIndepWotsInit2 (hvSub 84 6 hvBlkWotsInit2 rfl (by decide)) s10a hs10a_pc hoblWOI2
      set s11 := hvSymWotsInit2.res.st.toState s10a (hvSymWotsInit2.res.pc.eval s10a + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 84)) - 0x1000#64)) with hs11
      have hs11_pc : s11.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 90) := by
        rw [hs11, SymState.toState_pc]; simp only [hvSymWotsInit2.res, E.eval]; decide
      have hregWOI2 : RegsPreserved [.x21, .x22, .x23, .x24, .x25, .x26] s10a s11 := SymState.regsPreserved (by decide) s10a _
      have hmemWOI2 : ∀ a, s11.getMem a = s10a.getMem a := SymState.memEq_of_nil hvMemNilWotsInit2 s10a _
      have hregWOI : RegsPreserved [.x5, .x6, .x21, .x22, .x23, .x24, .x25, .x26] s10 s11 :=
        hregWOI1.trans hregWOI2 (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)
      have hmemWOI : MemEqOutside [(0x1600, 0x1780)] s10 s11 := fun a ha => (hmemWOI2 a).trans (hmemWOI1 a ha)
      have hstWOI := hstWOI1.trans hstWOI2
      have hmem0_11 : MemEqOutside hvWorkRange s s11 := fun a ha => by
        have h2 := ha (0x1500, 0x1780) (by simp [hvWorkRange])
        rw [hmemWOI a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
          hmemZero a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
          hmemWI, hmem08 a ha]
      have hmem0_10a : MemEqOutside hvWorkRange s s10a := fun a ha => by
        have h2 := ha (0x1500, 0x1780) (by simp [hvWorkRange])
        rw [hmemWOI1 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
          hmemZero a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega), hmemWI, hmem08 a ha]
      have hro10a : RodataAt s10a := hro.of_memEqOutside hmem0_10a
        (fun rng hrng => by simp only [hvWorkRange, List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> decide)
      have hsig11 : SigInMem s11 sig := SigInMem.of_memEqOutside hsig hmem0_11 (fun rng hrng => by
        simp only [hvWorkRange, List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> decide)
      have hdig11 : WotsDigInMem s11 l w.1 w.2 := fun ch => by
        have hch := ch.isLt; have hL23 := htL_le_23 l
        rw [hmemWOI _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_WOTS_DIG, BitVec.toNat_add]; omega),
          hmemZero _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_WOTS_DIG, BitVec.toNat_add]; omega),
          hmemWI, hmemWB]
        exact hs7_dig hval ch
      have hs10_8 : s10.getReg .x8 = BitVec.ofNat 64 l.val := (hregZero .x8 (by decide)).trans ((hregWI .x8 (by decide)).trans ((hreg08 .x8 (by decide)).trans h8))
      have hs10_18 : s10.getReg .x18 = BitVec.ofNat 64 (htLeafIdx pos l) := by
        rw [hregZero .x18 (by decide), hregWI .x18 (by decide), hregWB, hregW .x18 (by decide), hs6, jal_getReg_ne _ _ _ (by decide),
          hregWP .x18 (by decide), writeHash_getReg, hregD2 .x18 (by decide), hregD1 .x18 (by decide), hs1_18]
      have hs10_19 : s10.getReg .x19 = htTreeAddr pos l := by
        rw [hregZero .x19 (by decide), hregWI .x19 (by decide), hregWB, hregW .x19 (by decide), hs6, jal_getReg_ne _ _ _ (by decide),
          hregWP .x19 (by decide), writeHash_getReg, hregD2 .x19 (by decide), hregD1 .x19 (by decide), hs1_19]
      have hs11_20 : s11.getReg .x20 = BitVec.ofNat 64 (payloadC l w.1 w.2) := by
        rw [hregWOI .x20 (by decide), hregZero .x20 (by decide), hs9, SymState.toState_getReg]
        simp [hvSymWbufInit.res, RegFile.get, E.eval, hregWB, hs7_11, hval]
      have hwbuf11 : WbufInvL s11 l (htLeafIdx pos l) (htTreeAddr pos l) 0 (by omega) (fun _ => zeroNodeC) := by
        constructor
        · rw [hmemWOI2, hs10a, SymState.toState_getMem]
          simp only [hvSymWotsInit1.res, memEval, Addr.eval, E.eval, BinOp.eval, hs10_8, hs10_18, hs10_19,
            ADDR_WBUF, show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
            show (24#64 : Word).toNat % 64 = 24 from rfl, ↓reduceIte]
          exact w0WotsCompress_rv64 l.val (htLeafIdx pos l) (htTreeAddr pos l) hl4 hlf1024 (htTreeAddr_toNat_lt pos hpos_lt l)
        · intro j hj
          have hne : ADDR_WBUF + BitVec.ofNat 64 (8 * j.val) ≠ ADDR_WBUF := by
            intro h; have := congrArg BitVec.toNat h; simp [ADDR_WBUF, BitVec.toNat_add] at this; have := j.isLt; omega
          rw [hmemWOI2, hs10a, SymState.toState_getMem]
          simp only [hvSymWotsInit1.res, memEval, Addr.eval, E.eval, BitVec.add_zero,
            show (5632#64 : Word) = ADDR_WBUF from rfl,
            show ¬ (j.val < 1 + 2 * 0) by omega, ↓reduceDIte, hne, ↓reduceIte]
          exact hs10_zero j
      have hstPreWots := ((((hstWP.trans hstJW).trans hstW).trans hstWB).trans hstWI).trans (hstZero.trans hstWOI)
      have hL_pos : 0 < htL l := by fin_cases l <;> decide
      have hwotsLoop := hv_wots_loop_spec l (htLeafIdx pos l) hlf1024 (htTreeAddr pos l) w.1 w.2 hval sig
        (htL l) 0 (Nat.zero_add _) hL_pos (fun _ => zeroNodeC) (fun _ _ => rfl) s11 hs11_pc hsig11 hdig11 hwbuf11
        ((hregWOI .x8 (by decide)).trans hs10_8) ((hregWOI .x18 (by decide)).trans hs10_18)
        ((hregWOI .x19 (by decide)).trans hs10_19)
        (by rw [hs11, SymState.toState_getReg]; simp [hvSymWotsInit2.res, RegFile.get, E.eval])
        (by rw [hs11, SymState.toState_getReg]; simp only [hvSymWotsInit2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs10a_9]
            rw [show (16#64 : Word) = BitVec.ofNat 64 (8 * (⟨2, by decide⟩ : Fin 16).val) from rfl, hht_off ⟨2, by decide⟩]
            exact hro10a.htParam l ⟨2, by decide⟩)
        (by rw [hs11, SymState.toState_getReg]; simp only [hvSymWotsInit2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs10a_9]
            rw [show (24#64 : Word) = BitVec.ofNat 64 (8 * (⟨3, by decide⟩ : Fin 16).val) from rfl, hht_off ⟨3, by decide⟩]
            exact hro10a.htParam l ⟨3, by decide⟩)
        (by rw [hs11, SymState.toState_getReg]; simp [hvSymWotsInit2.res, RegFile.get, E.eval, wotsOverflowMask, zeroNodeC])
        (by rw [hs11, SymState.toState_getReg]; simp only [hvSymWotsInit2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs10a_9]
            rw [show (112#64 : Word) = BitVec.ofNat 64 (8 * (⟨14, by decide⟩ : Fin 16).val) from rfl, hht_off ⟨14, by decide⟩]
            exact hro10a.htParam l ⟨14, by decide⟩)
      have hsumV : (∑ j : Fin (htL l), (htW l - 1 - extractDigitC l w.1 w.2 ⟨0 + j.val, by omega⟩)) = htVerifyChains l := by
        simpa only [Nat.zero_add] using verify_steps_sumC l w.1 w.2 hval
      rw [hsumV] at hwotsLoop
      have hs11_26 : s11.getReg .x26 = BitVec.ofNat 64 (htAuthBase l) := by
        rw [hs11, SymState.toState_getReg]; simp only [hvSymWotsInit2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs10a_9]
        rw [show (120#64 : Word) = BitVec.ofNat 64 (8 * (⟨15, by decide⟩ : Fin 16).val) from rfl, hht_off ⟨15, by decide⟩]
        exact hro10a.htParam l ⟨15, by decide⟩
      have hs11_9 : s11.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := (hregWOI .x9 (by decide)).trans hs10_9
      -- Bind WOTS loop -> WOTS_COMPRESS (`[127..137]`) + post (`[138..142]`) -> XMSS loop (`[143..184]`)
      have hstepW := SimRun.steps_then hstPreWots hwotsLoop
      refine (SimRun.bind_flat hstepW (m₂ := 35 + 76 * htH l)
        (fun s12 ends cW hPW _ => by
          obtain ⟨cW', ⟨hs12_pc, hs12_24, hwbuf12, hregWL, hmemWL, hcW_st, hcW_cyc, hcW_blk, hcW_cal⟩, _, rfl⟩ := hPW
          have hstCP := symRun_reloc hvSymCompPre hvIndepCompPre (hvSub 127 9 hvBlkCompPre rfl (by decide)) s12 hs12_pc
            (by simp [Result.obligs, hvSymCompPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
          set s13 := hvSymCompPre.res.st.toState s12 (hvSymCompPre.res.pc.eval s12 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 127)) - 0x1000#64)) with hs13
          have hs13_pc : s13.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 136) := by
            rw [hs13, SymState.toState_pc]; simp only [hvSymCompPre.res, E.eval]; decide
          have hregCP : RegsPreserved [.x5, .x10, .x11, .x12] s12 s13 := SymState.regsPreserved (by decide) s12 _
          have hmemCP : MemEqOutside [(0x1600, 0x1780)] s12 s13 := by
            rw [hs13]; apply SymState.memEqOutside s12 _
            intro kv hkv a ha; have h0 := ha (0x1600, 0x1780) (by simp)
            simp only [hvSymCompPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            subst hkv; intro heq; simp only [Addr.eval, E.eval] at heq; have := congrArg BitVec.toNat heq; simp at h0 this; omega
          have hf_ec2 : fetch verifyImage s13 = some (.base .ECALL) := by
            rw [CodeAt.fetch_at codeAt_VF_ht_verify 136 0x00000073#32 rfl s13 hs13_pc, decode_ecall]
          have hs13_5 : s13.getReg .x5 = 0#64 := by simp [hs13, hvSymCompPre.res, RegFile.get, E.eval]
          have hs13_10 : s13.getReg .x10 = ADDR_WBUF := by simp [hs13, hvSymCompPre.res, RegFile.get, E.eval, ADDR_WBUF]
          have hs13_11 : s13.getReg .x11 = 384#64 := by simp [hs13, hvSymCompPre.res, RegFile.get, E.eval]
          have hs13_12 : s13.getReg .x12 = ADDR_HOUT := by simp [hs13, hvSymCompPre.res, RegFile.get, E.eval, ADDR_HOUT]
          have hv2 : hashArgumentsValid s13 = true :=
            hashArgumentsValid_of s13 ADDR_WBUF ADDR_HOUT 6 hs13_10 hs13_11 hs13_12 (by decide) (by decide) (by decide) (by decide) (by decide)
          have hq2 : hashInput s13 = reqWotsCompress (htL l) (htL_le_23 l) l.val (htLeafIdx pos l) (htTreeAddr pos l) ends := by
            apply hashInput_eq_qBlock6 s13 ADDR_WBUF (htL l) (htL_le_23 l) _ ends hs13_10 hs13_11 (by decide) (by decide)
            intro j
            have hjlt := j.isLt
            rw [hs13, SymState.toState_getMem]
            simp only [hvSymCompPre.res, memEval, Addr.eval, E.eval, hs12_24]
            by_cases hj47 : j.val = 47
            · have heq47 : ADDR_WBUF + BitVec.ofNat 64 (8 * j.val) = 6008#64 := by
                apply BitVec.eq_of_toNat_eq; simp [ADDR_WBUF, BitVec.toNat_add, hj47]
              have hL23 := htL_le_23 l
              rw [if_pos heq47, dif_neg (by omega), dif_neg (by omega), if_pos hj47]
            · have hne47 : ADDR_WBUF + BitVec.ofNat 64 (8 * j.val) ≠ 6008#64 := by
                intro h; have := congrArg BitVec.toNat h; simp [ADDR_WBUF, BitVec.toNat_add] at this; omega
              rw [if_neg hne47]
              by_cases hj0 : j.val = 0
              · simp only [hj0, Nat.mul_zero, show ADDR_WBUF + BitVec.ofNat 64 0 = ADDR_WBUF from by simp, ↓reduceDIte]
                exact hwbuf12.1
              · rw [dif_neg hj0, hwbuf12.2 j (by omega)]
                by_cases hlt : j.val < 1 + 2 * htL l
                · rw [dif_pos hlt, dif_pos hlt]
                · rw [dif_neg hlt, dif_neg hlt, if_neg hj47]
          have hcompStep := SimRun.steps_then hstCP (SimRun.of_hash hf_ec2 hs13_5 hv2 hq2)
          refine (SimRun.bind_flat hcompStep (m₂ := 22 + 76 * htH l) (fun s14 leafAns cComp hPC _ => by
            obtain ⟨cComp', ⟨rfl, rfl⟩, _, rfl⟩ := hPC
            have hs14_pc : (writeHash s13 leafAns).pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 137) := by
              rw [writeHash_pc, hs13_pc]; decide
            have hfjH : fetch verifyImage (writeHash s13 leafAns) = some (.base (.JAL .x1 (-4228#21))) := by
              rw [CodeAt.fetch_at codeAt_VF_ht_verify 137 0xf7dfe0ef#32 rfl _ hs14_pc]; rfl
            have hstJH := Steps.of_jal_ra hfjH
            set s15 := ((writeHash s13 leafAns).setReg .x1 ((writeHash s13 leafAns).pc + 4#64)).setPC ((writeHash s13 leafAns).pc + signExtend21 (-4228#21)) with hs15
            have hw14 := writeHash_getMem_words s13 leafAns; rw [hs13_12] at hw14
            obtain ⟨s16, hstHNM, hs16_pc, hs16_10, hs16_11, hs16_12, hregHNM, hmemHNM⟩ :=
              houtNodeM_spec codeAt_VF_hout_nodem s15 (by change (writeHash s13 leafAns).pc + _ = _; rw [hs14_pc]; decide) leafAns
                (by rw [hs15, jal_getMem]; exact hw14.1) (by rw [hs15, jal_getMem]; exact hw14.2.1)
                (by rw [hs15, jal_getMem]; exact hw14.2.2.1) (by rw [hs15, jal_getMem]; exact hw14.2.2.2)
            have hs16_pc' : s16.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 138) := by
              rw [hs16_pc, hs15, jal_getReg_x1, hs14_pc]; decide
            have hmem11_16 : MemEqOutside hvWorkRange s11 s16 := fun a ha => by
              have h0 := ha (0x1000, 0x1060) (by simp [hvWorkRange])
              have h2 := ha (0x1500, 0x1780) (by simp [hvWorkRange])
              rw [hmemHNM, hs15, jal_getMem, writeHash_getMem_ne s13 leafAns a,
                hmemCP a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
                hmemWL a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl; exact h0; omega)]
              all_goals (rw [hs13_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
            have hmem0_16 : MemEqOutside hvWorkRange s s16 := hmem0_11.trans hmem11_16
            have hro16 : RodataAt s16 := hro.of_memEqOutside hmem0_16 (fun rng hrng => by
              simp only [hvWorkRange, List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> decide)
            have hs16_9 : s16.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
              rw [hregHNM .x9 (by decide), hs15, jal_getReg_ne _ _ _ (by decide), writeHash_getReg,
                hregCP .x9 (by decide), hregWL .x9 (by decide), hs11_9]
            have hoblCPO : hvSymCompPost.res.obligs s16 := by
              simp only [Result.obligs, hvSymCompPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs16_9, BitVec.add_zero]
              apply accessValid_of_nat <;> (simp only [DATA_BASE, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
            have hstCPO := symRun_reloc hvSymCompPost hvIndepCompPost (hvSub 138 5 hvBlkCompPost rfl (by decide)) s16 hs16_pc' hoblCPO
            set s17 := hvSymCompPost.res.st.toState s16 (hvSymCompPost.res.pc.eval s16 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 138)) - 0x1000#64)) with hs17
            have hs17_pc : s17.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 143) := by
              rw [hs17, SymState.toState_pc]; simp only [hvSymCompPost.res, E.eval]; decide
            have hregCPO : RegsPreserved [.x21, .x22, .x23, .x24, .x25] s16 s17 := SymState.regsPreserved (by decide) s16 _
            have hmemCPO : ∀ a, s17.getMem a = s16.getMem a := SymState.memEq_of_nil hvMemNilCompPost s16 _
            have hmem0_17 : MemEqOutside hvWorkRange s s17 := fun a ha => (hmemCPO a).trans (hmem0_16 a ha)
            have hsig17 : SigInMem s17 sig := SigInMem.of_memEqOutside hsig hmem0_17 (fun rng hrng => by
              simp only [hvWorkRange, List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> decide)
            have hreg0_17 : RegsPreserved hvLayerClob s s17 := fun r hr => by
              have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
              rw [hregCPO r (fun hm => hr (reg_mem_of_subset rfl hm)), hregHNM r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hs15, jal_getReg_ne _ _ _ hr1, writeHash_getReg, hregCP r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hregWL r (fun hm => hr (reg_mem_of_subset rfl hm)), hregWOI r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hregZero r (fun hm => hr (reg_mem_of_subset rfl hm)), hregWI r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hreg08 r hr]
            have hreg11_17 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21, .x22, .x23, .x24, .x25, .x28, .x29, .x30, .x31] s11 s17 := fun r hr => by
              have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
              rw [hregCPO r (fun hm => hr (reg_mem_of_subset rfl hm)), hregHNM r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hs15, jal_getReg_ne _ _ _ hr1, writeHash_getReg, hregCP r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hregWL r (fun hm => hr (reg_mem_of_subset rfl hm))]
            have hxmss := hv_xmss_loop_spec l (htLeafIdx pos l) hlf_lt (htTreeAddr pos l) sig
              (payloadC l w.1 w.2) (validC_payload_lt l w.1 w.2 hval)
              (htH l) 0 (Nat.zero_add _) (htH_pos l) (loNodeM leafAns) s17 hs17_pc hsig17
              ((hreg0_17 .x8 (by decide)).trans h8)
              ((hreg11_17 .x18 (by decide)).trans ((hregWOI .x18 (by decide)).trans hs10_18))
              ((hreg11_17 .x19 (by decide)).trans ((hregWOI .x19 (by decide)).trans hs10_19))
              ((hreg11_17 .x20 (by decide)).trans hs11_20)
              (by rw [hs17, SymState.toState_getReg]; simp [hvSymCompPost.res, RegFile.get, E.eval])
              (by rw [hs17, SymState.toState_getReg]; simp only [hvSymCompPost.res, RegFile.get, E.eval, Addr.eval, hs16_9, BitVec.add_zero]
                  simpa only [htParamField, Nat.mul_zero, Nat.add_zero] using hro16.htParam l ⟨0, by decide⟩)
              (by rw [hs17, SymState.toState_getReg]; simp [hvSymCompPost.res, RegFile.get, E.eval, hs16_10])
              (by rw [hs17, SymState.toState_getReg]; simp [hvSymCompPost.res, RegFile.get, E.eval, hs16_11])
              (by rw [hs17, SymState.toState_getReg]; simp [hvSymCompPost.res, RegFile.get, E.eval, hs16_12])
              ((hreg11_17 .x26 (by decide)).trans hs11_26)
            have hpostX := SimRun.bind_pure some (SimRun.steps_then ((hstJH.trans hstHNM).trans hstCPO) hxmss)
            refine hpostX.conseq (by simp only [hvSymCompPost.res]; omega) ?_
            rintro t res cX ⟨root256, ⟨cX', ⟨htpc, htm0, htm8, htm16, htm24, hregX, hmemX, hcX_st, hcX_cyc, hcX_blk, hcX_cal⟩, _, rfl⟩, rfl⟩ _
            have hH10 : htH l ≤ 10 := by fin_cases l <;> decide
            have hL23 := htL_le_23 l
            refine ⟨⟨htpc, htm0, htm8, htm16, htm24, ?_⟩,
              hreg0_17.trans hregX (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm),
              hmem0_17.trans (hmemX.mono (fun a ha rng hrng => by
                simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; exact ha (0x1000, 0x1060) (by simp [hvWorkRange]))),
              ?_, ?_, ?_⟩
            · simp only [ExecCost.add, reqWotsDigest, reqWotsCompress, qBlock1, qBlock6, Query.blocks, hcW_blk, hcX_blk]; omega
            · simp only [ExecCost.add, hvSymLHdr.res, hvSymDig1.res, hvSymDig2.res, hvSymWedPre.res, hvSymWedBr.res,
                hvSymWbufInit.res, hvSymWotsInit1.res, hvSymWotsInit2.res, hvSymCompPre.res, hvSymCompPost.res] at hcW_st hcX_st ⊢; omega
            · simp only [ExecCost.add, hvSymLHdr.res, hvSymDig1.res, hvSymDig2.res, hvSymWedPre.res, hvSymWedBr.res,
                hvSymWbufInit.res, hvSymWotsInit1.res, hvSymWotsInit2.res, hvSymCompPre.res, hvSymCompPost.res,
                reqWotsDigest, reqWotsCompress, qBlock1, qBlock6, Query.blocks, ORACLE_QUERY_RISCV_CYCLES] at hcW_cyc hcX_cyc ⊢
              omega
            · simp only [ExecCost.add, reqWotsDigest, reqWotsCompress, qBlock1, qBlock6, Query.blocks, hcW_blk, hcX_blk]; omega)).conseq
            (by simp [hvSymCompPre.res]; omega) (fun _ _ _ h _ => h))).conseq
        (by have hL23 := htL_le_23 l; have hH10 : htH l ≤ 10 := by fin_cases l <;> decide
            simp only [hvSymWedPre.res, hvSymWedBr.res, hvSymWbufInit.res, hvSymWotsInit1.res, hvSymWotsInit2.res]; omega)
        (fun _ _ _ h _ => h)
    · -- Invalid WOTS+C digest -> jump to `[210]` (`hv_fail`)
      simp only [hval, ↓reduceIte]
      have hs8_pc : s8.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 210) := by
        rw [hs8, SymState.toState_pc]; simp only [hvSymWedBr.res, E.eval, CmpOp.eval, hs7_10, hval, Bool.false_eq_true, ↓reduceIte]; decide
      refine (SimRun.of_steps_val (none : Option (BitVec 256)) (((hstWP.trans hstJW).trans hstW).trans hstWB)).conseq
        (by simp only [hvSymWedPre.res, hvSymWedBr.res]; omega) ?_
      rintro t res c2 ⟨rfl, rfl, rfl⟩ _
      refine ⟨⟨hs8_pc, by simp [ExecCost.add, reqWotsDigest, qBlock1, Query.blocks]⟩,
        hreg08, hmem08,
        by simp only [ExecCost.add, hvSymLHdr.res, hvSymDig1.res, hvSymDig2.res, hvSymWedPre.res, hvSymWedBr.res]; omega,
        by simp only [ExecCost.add, hvSymLHdr.res, hvSymDig1.res, hvSymDig2.res, hvSymWedPre.res, hvSymWedBr.res,
            reqWotsDigest, qBlock1, Query.blocks, ORACLE_QUERY_RISCV_CYCLES]; omega,
        by simp only [ExecCost.add, reqWotsDigest, qBlock1, Query.blocks]; omega⟩)).conseq
    (by simp only [hvSymLHdr.res, hvSymDig1.res, hvSymDig2.res]; omega) (fun _ _ _ h _ => h)

private def hvLayersSteps : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, l =>
    if hl : l < 4 then (2340 + denseEvalSteps ⟨l, hl⟩ + 27 * htVerifyChains ⟨l, hl⟩) + hvLayersSteps rem (l + 1)
    else 0

private def hvLayersCycles : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, l =>
    if hl : l < 4 then
      (5170 + denseEvalCycles ⟨l, hl⟩ + (35 + ORACLE_QUERY_RISCV_CYCLES) * htVerifyChains ⟨l, hl⟩) +
        hvLayersCycles rem (l + 1)
    else 0

private def hvLayersBlocks : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, l =>
    if hl : l < 4 then (7 + htVerifyChains ⟨l, hl⟩ + htH ⟨l, hl⟩) + hvLayersBlocks rem (l + 1) else 0

private theorem hvLayersBlocks_4 : hvLayersBlocks 4 0 = 1803 := by decide
private theorem hvLayersSteps_4 : hvLayersSteps 4 0 = 94930 := by decide
private theorem hvLayersCycles_4 : hvLayersCycles 4 0 = 346166 := by decide

private def hvLayersClob : List Reg := .x8 :: hvLayerClob

private theorem hv_layers_spec (pos : Nat) (hpos_lt : pos < BGS_POS) (pk : PublicKey) (sig : Sig) :
    ∀ (rem l : Nat) (_hlr : l + rem = 4) (_hpos : 0 < rem) (claim : BitVec 256) (s : MachineState),
      s.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 14) →
      RodataAt s → F5d.DenseAt s → s.getMem ADDR_POS = BitVec.ofNat 64 pos → SigInMem s sig →
      s.getMem 0x20#64 = (unpackNode16 pk).1 → s.getMem 0x28#64 = (unpackNode16 pk).2 →
      s.getMem ADDR_CLAIM = claim.extractLsb' 0 64 →
      s.getMem (ADDR_CLAIM + 8#64) = claim.extractLsb' 64 64 →
      s.getMem (ADDR_CLAIM + 16#64) = claim.extractLsb' 128 64 →
      s.getMem (ADDR_CLAIM + 24#64) = claim.extractLsb' 192 64 →
      s.getReg .x8 = BitVec.ofNat 64 l →
      SimRun verifyImage s (htVerifyLayersIdeal pos pk sig rem l claim) (hvLayersSteps rem l)
        (fun t ok cost =>
          t.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 211) ∧
          t.getReg .x10 = (if ok then 0#64 else 1#64) ∧
          RegsPreserved hvLayersClob s t ∧
          MemEqOutside hvWorkRange s t ∧
          cost.steps ≤ hvLayersSteps rem l ∧
          cost.cycles ≤ hvLayersCycles rem l ∧
          cost.blocks ≤ hvLayersBlocks rem l) := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro l hlr _ claim s hpc hro hdense hpos hsig hpk0 hpk8 hcl0 hcl8 hcl16 hcl24 h8
    have hl4 : l < 4 := by omega
    have hlayer := hv_layer_spec pos hpos_lt ⟨l, hl4⟩ claim sig s hpc hro hdense hpos hsig hcl0 hcl8 hcl16 hcl24 h8
    cases m with
    | zero =>
      have hl3 : l = 3 := by omega
      subst hl3
      rw [htVerifyLayersIdeal]
      refine (SimRun.bind_flat hlayer (m₂ := 30)
        (Q := fun t ok cost =>
          t.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 211) ∧
          t.getReg .x10 = (if ok then 0#64 else 1#64) ∧
          RegsPreserved hvLayersClob s t ∧
          MemEqOutside hvWorkRange s t ∧
          cost.steps ≤ hvLayersSteps 1 3 ∧
          cost.cycles ≤ hvLayersCycles 1 3 ∧
          cost.blocks ≤ hvLayersBlocks 1 3)
        (ideal₂ := fun res => match res with
          | none => pure false
          | some root256 => pure (decide (packNode16 (packNodeM (loNodeM root256)) = pk)))
        (fun s1 res c1 hP1 _ => by
          obtain ⟨hres, hreg1, hmem1, hc1_st, hc1_cyc, hc1_blk⟩ := hP1
          cases res with
          | none =>
            obtain ⟨hs1_pc, _⟩ := hres
            have hstF := symRun_reloc hvSymFail hvIndepFail (hvSub 210 1 hvBlkFail rfl (by decide)) s1 hs1_pc
              (by simp [Result.obligs, hvSymFail.res, Oblig.all])
            set s2 := hvSymFail.res.st.toState s1 (hvSymFail.res.pc.eval s1 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 210)) - 0x1000#64)) with hs2
            refine (SimRun.of_steps_val false hstF).conseq (by simp [hvSymFail.res]) ?_
            rintro t ok c2 ⟨rfl, rfl, rfl⟩ _
            refine ⟨by rw [hs2, SymState.toState_pc]; simp only [hvSymFail.res, E.eval]; decide,
              by rw [hs2, SymState.toState_getReg]; simp [hvSymFail.res, RegFile.get, E.eval],
              hreg1.trans (SymState.regsPreserved (clob := [.x10]) (by decide) s1 _) (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm),
              fun a ha => (SymState.memEq_of_nil hvMemNilFail s1 _ a).trans (hmem1 a ha),
              by simp only [ExecCost.add, hvSymFail.res, hvLayersSteps, show (3 : Nat) < 4 by decide, ↓reduceDIte]; omega,
              by simp only [ExecCost.add, hvSymFail.res, hvLayersCycles, show (3 : Nat) < 4 by decide, ↓reduceDIte]; omega,
              by simp only [ExecCost.add, hvLayersBlocks, show (3 : Nat) < 4 by decide, ↓reduceDIte]; omega⟩
          | some root256 =>
            obtain ⟨hs1_pc, hm0, hm8, hm16, hm24, _⟩ := hres
            obtain ⟨_, _, _, hpk0_1, hpk8_1⟩ := ht_mem_preserves s s1 hmem1 pos pk sig hro hpos hsig hpk0 hpk8
            have hstB := symRun_reloc hvSymLBr hvIndepLBr (hvSub 185 2 hvBlkLBr rfl (by decide)) s1 hs1_pc
              (by simp [Result.obligs, hvSymLBr.res, Oblig.all])
            set s2 := hvSymLBr.res.st.toState s1 (hvSymLBr.res.pc.eval s1 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 185)) - 0x1000#64)) with hs2
            have hs1_8 : s1.getReg .x8 = 3#64 := (hreg1 .x8 (by decide)).trans h8
            have hs2_pc : s2.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 201) := by
              rw [hs2, SymState.toState_pc]; simp only [hvSymLBr.res, E.eval, CmpOp.eval, hs1_8]; decide
            have hregB : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved (by decide) s1 _
            have hmemB : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil hvMemNilLBr s1 _
            have hfjH : fetch verifyImage s2 = some (.base (.JAL .x1 (-4484#21))) := by
              rw [CodeAt.fetch_at codeAt_VF_ht_verify 201 0xe7dfe0ef#32 rfl s2 hs2_pc]; rfl
            have hstJH := Steps.of_jal_ra hfjH
            set s3 := (s2.setReg .x1 (s2.pc + 4#64)).setPC (s2.pc + signExtend21 (-4484#21)) with hs3
            obtain ⟨s4, hstHNM, hs4_pc, hs4_10, hs4_11, hs4_12, hregHNM, hmemHNM⟩ :=
              houtNodeM_spec codeAt_VF_hout_nodem s3 (by change s2.pc + _ = _; rw [hs2_pc]; decide) root256
                (by rw [hs3, jal_getMem, hmemB]; exact hm0) (by rw [hs3, jal_getMem, hmemB]; exact hm8)
                (by rw [hs3, jal_getMem, hmemB]; exact hm16) (by rw [hs3, jal_getMem, hmemB]; exact hm24)
            have hs4_pc' : s4.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 202) := by
              rw [hs4_pc, hs3, jal_getReg_x1, hs2_pc]; decide
            have hstP1 := symRun_reloc hvSymPk1 hvIndepPk1 (hvSub 202 5 hvBlkPk1 rfl (by decide)) s4 hs4_pc'
              (by simp [Result.obligs, hvSymPk1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
            set s5 := hvSymPk1.res.st.toState s4 (hvSymPk1.res.pc.eval s4 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 202)) - 0x1000#64)) with hs5
            have hregP1 : RegsPreserved [.x5, .x6, .x7, .x11] s4 s5 := SymState.regsPreserved (by decide) s4 _
            have hmemP1 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil hvMemNilPk1 s4 _
            have hmem15 : ∀ a, s5.getMem a = s1.getMem a := fun a => by rw [hmemP1, hmemHNM, hs3, jal_getMem, hmemB]
            have hreg15 : RegsPreserved hvLayersClob s1 s5 := fun r hr => by
              have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
              rw [hregP1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregHNM r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hs3, jal_getReg_ne _ _ _ hr1, hregB r (fun hm => hr (reg_mem_of_subset rfl hm))]
            set pkN := packNodeM (loNodeM root256)
            have hs4_pk0 : s4.getMem 0x20#64 = (unpackNode16 pk).1 := by rw [hmemHNM, hs3, jal_getMem, hmemB]; exact hpk0_1
            have hs4_pk8 : s4.getMem 0x28#64 = (unpackNode16 pk).2 := by rw [hmemHNM, hs3, jal_getMem, hmemB]; exact hpk8_1
            have hs5_11 : s5.getReg .x11 = pkN.2 := by
              rw [hs5, SymState.toState_getReg]
              simp only [hvSymPk1.res, RegFile.get, E.eval, BinOp.eval, hs4_11, hs4_12, pkN, packNodeM, quint64,
                show (58#64 : Word).toNat % 64 = 58 from rfl]
            have hs5_7 : s5.getReg .x7 = (unpackNode16 pk).2 := by
              rw [hs5, SymState.toState_getReg]; simp [hvSymPk1.res, RegFile.get, E.eval, Addr.eval, hs4_pk8]
            have hpk_iff : packNode16 pkN = pk ↔ pkN.1 = (unpackNode16 pk).1 ∧ pkN.2 = (unpackNode16 pk).2 := by
              constructor
              · intro h; rw [← h, unpackNode16_packNode16]; exact ⟨rfl, rfl⟩
              · rintro ⟨h1, h2⟩
                have hpair : pkN = unpackNode16 pk := Prod.ext h1 h2
                rw [hpair]; apply BitVec.eq_of_getLsbD_eq; intro i hi
                simp only [packNode16, unpackNode16, BitVec.getLsbD_append]
                by_cases h64 : i < 64
                · simp [h64, BitVec.getLsbD_extractLsb']
                · simp [h64, BitVec.getLsbD_extractLsb', show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
            -- Branch on `pkN.1 = (unpackNode16 pk).1` and `pkN.2 = (unpackNode16 pk).2`
            have hchk : ∃ stC cycC t, stC ≤ 3 ∧ cycC ≤ 3 ∧ Steps verifyImage s5 stC cycC t ∧
                t.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 211) ∧
                t.getReg .x10 = (if decide (packNode16 pkN = pk) then 0#64 else 1#64) ∧
                RegsPreserved [.x10] s5 t ∧ (∀ a, t.getMem a = s5.getMem a) := by
              by_cases h1 : pkN.1 = (unpackNode16 pk).1
              · have hs5_pc : s5.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 207) := by
                  rw [hs5, SymState.toState_pc]
                  simp only [hvSymPk1.res, E.eval, CmpOp.eval, Addr.eval, hs4_10, hs4_pk0, pkN, packNodeM] at h1 ⊢
                  simp [h1]; decide
                have hstP2 := symRun_reloc hvSymPk2 hvIndepPk2 (hvSub 207 1 hvBlkPk2 rfl (by decide)) s5 hs5_pc
                  (by simp [Result.obligs, hvSymPk2.res, Oblig.all])
                set s6 := hvSymPk2.res.st.toState s5 (hvSymPk2.res.pc.eval s5 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 207)) - 0x1000#64)) with hs6
                have hregP2 : ∀ r, s6.getReg r = s5.getReg r := fun r => by rw [hs6, SymState.toState_getReg]; cases r <;> rfl
                have hmemP2 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil hvMemNilPk2 s5 _
                by_cases h2 : pkN.2 = (unpackNode16 pk).2
                · have hok : decide (packNode16 pkN = pk) = true := decide_eq_true (hpk_iff.mpr ⟨h1, h2⟩)
                  have hs6_pc : s6.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 208) := by
                    rw [hs6, SymState.toState_pc]; simp [hvSymPk2.res, E.eval, CmpOp.eval, hs5_11, hs5_7, h2]; decide
                  have hstOk := symRun_reloc hvSymPkOk hvIndepPkOk (hvSub 208 2 hvBlkPkOk rfl (by decide)) s6 hs6_pc
                    (by simp [Result.obligs, hvSymPkOk.res, Oblig.all])
                  set t := hvSymPkOk.res.st.toState s6 (hvSymPkOk.res.pc.eval s6 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 208)) - 0x1000#64)) with ht
                  refine ⟨3, 3, t, le_rfl, le_rfl, Steps.of_eq (hstP2.trans hstOk) (by simp [hvSymPk2.res, hvSymPkOk.res]) (by simp [hvSymPk2.res, hvSymPkOk.res]),
                    by rw [ht, SymState.toState_pc]; simp only [hvSymPkOk.res, E.eval]; decide,
                    by rw [hok, if_pos rfl, ht, SymState.toState_getReg]; simp [hvSymPkOk.res, RegFile.get, E.eval],
                    fun r hr => (SymState.regsPreserved (by decide) s6 _ r hr).trans (hregP2 r),
                    fun a => (SymState.memEq_of_nil hvMemNilPkOk s6 _ a).trans (hmemP2 a)⟩
                · have hok : decide (packNode16 pkN = pk) = false := decide_eq_false (fun h => h2 (hpk_iff.mp h).2)
                  have hne2 : (pkN.2 == (unpackNode16 pk).2) = false := beq_eq_false_iff_ne.mpr h2
                  have hs6_pc : s6.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 210) := by
                    rw [hs6, SymState.toState_pc]; simp only [hvSymPk2.res, E.eval, CmpOp.eval, bne, hs5_11, hs5_7, hne2, Bool.not_false, ↓reduceIte]; decide
                  have hstF := symRun_reloc hvSymFail hvIndepFail (hvSub 210 1 hvBlkFail rfl (by decide)) s6 hs6_pc
                    (by simp [Result.obligs, hvSymFail.res, Oblig.all])
                  set t := hvSymFail.res.st.toState s6 (hvSymFail.res.pc.eval s6 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 210)) - 0x1000#64)) with ht
                  refine ⟨2, 2, t, by decide, by decide, Steps.of_eq (hstP2.trans hstF) (by simp [hvSymPk2.res, hvSymFail.res]) (by simp [hvSymPk2.res, hvSymFail.res]),
                    by rw [ht, SymState.toState_pc]; simp only [hvSymFail.res, E.eval]; decide,
                    by rw [hok, if_neg Bool.false_ne_true, ht, SymState.toState_getReg]; simp [hvSymFail.res, RegFile.get, E.eval],
                    fun r hr => (SymState.regsPreserved (by decide) s6 _ r hr).trans (hregP2 r),
                    fun a => (SymState.memEq_of_nil hvMemNilFail s6 _ a).trans (hmemP2 a)⟩
              · have hok : decide (packNode16 pkN = pk) = false := decide_eq_false (fun h => h1 (hpk_iff.mp h).1)
                have hne1 : (pkN.1 == (unpackNode16 pk).1) = false := beq_eq_false_iff_ne.mpr h1
                have hs5_pc : s5.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 210) := by
                  rw [hs5, SymState.toState_pc]
                  simp only [hvSymPk1.res, E.eval, CmpOp.eval, bne, Addr.eval, hs4_10, hs4_pk0]
                  change (if !(pkN.1 == (unpackNode16 pk).1) then _ else _) + _ = _
                  rw [hne1, Bool.not_false, if_pos rfl]; decide
                have hstF := symRun_reloc hvSymFail hvIndepFail (hvSub 210 1 hvBlkFail rfl (by decide)) s5 hs5_pc
                  (by simp [Result.obligs, hvSymFail.res, Oblig.all])
                set t := hvSymFail.res.st.toState s5 (hvSymFail.res.pc.eval s5 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 210)) - 0x1000#64)) with ht
                refine ⟨1, 1, t, by decide, by decide, Steps.of_eq hstF (by simp [hvSymFail.res]) (by simp [hvSymFail.res]),
                  by rw [ht, SymState.toState_pc]; simp only [hvSymFail.res, E.eval]; decide,
                  by rw [hok, if_neg Bool.false_ne_true, ht, SymState.toState_getReg]; simp [hvSymFail.res, RegFile.get, E.eval],
                  SymState.regsPreserved (by decide) s5 _, SymState.memEq_of_nil hvMemNilFail s5 _⟩
            obtain ⟨stC, cycC, t, hstC_le, hcycC_le, hstC, ht_pc, ht_10, hregC, hmemC⟩ := hchk
            refine (SimRun.of_steps_val (decide (packNode16 pkN = pk)) ((((hstB.trans hstJH).trans hstHNM).trans hstP1).trans hstC)).conseq
              (by simp [hvSymLBr.res, hvSymPk1.res]; omega) ?_
            rintro u ok c2 ⟨rfl, rfl, rfl⟩ _
            refine ⟨ht_pc, ht_10,
              (hreg1.trans hreg15 (fun _ hm => reg_mem_of_subset rfl hm) (fun _ h => h)).trans hregC (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm),
              fun a ha => by rw [hmemC, hmem15, hmem1 a ha],
              by simp only [ExecCost.add, hvSymLBr.res, hvSymPk1.res, hvLayersSteps, show (3 : Nat) < 4 by decide, ↓reduceDIte]; omega,
              by simp only [ExecCost.add, hvSymLBr.res, hvSymPk1.res, hvLayersCycles, show (3 : Nat) < 4 by decide, ↓reduceDIte]; omega,
              by simp only [ExecCost.add, hvLayersBlocks, show (3 : Nat) < 4 by decide, ↓reduceDIte]; omega⟩)).conseq (m₂ := hvLayersSteps 1 3) (by simp only [hvLayersSteps, show (3 : Nat) < 4 by decide, ↓reduceDIte]; omega) (fun _ _ _ h _ => h)
    | succ m' =>
      have hlne3 : l ≠ 3 := by omega
      have hne3 : (BitVec.ofNat 64 l == 3#64) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact hlne3 this
      rw [htVerifyLayersIdeal, dif_pos hl4]
      refine (SimRun.bind_flat hlayer (m₂ := 16 + hvLayersSteps (m' + 1) (l + 1))
        (Q := fun t ok cost =>
          t.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 211) ∧
          t.getReg .x10 = (if ok then 0#64 else 1#64) ∧
          RegsPreserved hvLayersClob s t ∧
          MemEqOutside hvWorkRange s t ∧
          cost.steps ≤ hvLayersSteps (m' + 2) l ∧
          cost.cycles ≤ hvLayersCycles (m' + 2) l ∧
          cost.blocks ≤ hvLayersBlocks (m' + 2) l)
        (ideal₂ := fun res => match res with
          | none => pure false
          | some nextClaim => htVerifyLayersIdeal pos pk sig (m' + 1) (l + 1) nextClaim)
        (fun s1 res c1 hP1 _ => by
          obtain ⟨hres, hreg1, hmem1, hc1_st, hc1_cyc, hc1_blk⟩ := hP1
          cases res with
          | none =>
            obtain ⟨hs1_pc, _⟩ := hres
            have hstF := symRun_reloc hvSymFail hvIndepFail (hvSub 210 1 hvBlkFail rfl (by decide)) s1 hs1_pc
              (by simp [Result.obligs, hvSymFail.res, Oblig.all])
            set s2 := hvSymFail.res.st.toState s1 (hvSymFail.res.pc.eval s1 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 210)) - 0x1000#64)) with hs2
            refine (SimRun.of_steps_val false hstF).conseq (by simp [hvSymFail.res]; omega) ?_
            rintro t ok c2 ⟨rfl, rfl, rfl⟩ _
            refine ⟨by rw [hs2, SymState.toState_pc]; simp only [hvSymFail.res, E.eval]; decide,
              by rw [hs2, SymState.toState_getReg]; simp [hvSymFail.res, RegFile.get, E.eval],
              hreg1.trans (SymState.regsPreserved (clob := [.x10]) (by decide) s1 _) (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm),
              fun a ha => (SymState.memEq_of_nil hvMemNilFail s1 _ a).trans (hmem1 a ha),
              by simp only [ExecCost.add, hvSymFail.res, hvLayersSteps, hl4, ↓reduceDIte]; omega,
              by simp only [ExecCost.add, hvSymFail.res, hvLayersCycles, hl4, ↓reduceDIte]; omega,
              by simp only [ExecCost.add, hvLayersBlocks, hl4, ↓reduceDIte]; omega⟩
          | some nextClaim =>
            obtain ⟨hs1_pc, hm0, hm8, hm16, hm24, _⟩ := hres
            have hstB := symRun_reloc hvSymLBr hvIndepLBr (hvSub 185 2 hvBlkLBr rfl (by decide)) s1 hs1_pc
              (by simp [Result.obligs, hvSymLBr.res, Oblig.all])
            set s2 := hvSymLBr.res.st.toState s1 (hvSymLBr.res.pc.eval s1 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 185)) - 0x1000#64)) with hs2
            have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 l := (hreg1 .x8 (by decide)).trans h8
            have hs2_pc : s2.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 187) := by
              rw [hs2, SymState.toState_pc]; simp only [hvSymLBr.res, E.eval, CmpOp.eval, hs1_8, hne3, Bool.false_eq_true, ↓reduceIte]; decide
            have hregB : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved (by decide) s1 _
            have hmemB : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil hvMemNilLBr s1 _
            have hstCp := symRun_reloc hvSymLCopy hvIndepLCopy (hvSub 187 14 hvBlkLCopy rfl (by decide)) s2 hs2_pc
              (by simp [Result.obligs, hvSymLCopy.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
            set s3 := hvSymLCopy.res.st.toState s2 (hvSymLCopy.res.pc.eval s2 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 187)) - 0x1000#64)) with hs3
            have hs3_pc : s3.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 14) := by
              rw [hs3, SymState.toState_pc]; simp only [hvSymLCopy.res, E.eval]; decide
            have hregCp : RegsPreserved [.x5, .x6, .x7, .x8] s2 s3 := SymState.regsPreserved (by decide) s2 _
            have hmemCp : MemEqOutside [(0x1080, 0x10a0)] s2 s3 := by
              rw [hs3]; apply SymState.memEqOutside s2 _
              intro kv hkv a ha; have h0 := ha (0x1080, 0x10a0) (by simp)
              simp only [hvSymLCopy.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
              rcases hkv with rfl | rfl | rfl | rfl <;>
                (intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq; have := congrArg BitVec.toNat heq; simp at h0 this; omega)
            have hmem03 : MemEqOutside hvWorkRange s s3 := fun a ha => by
              have h1 := ha (0x1080, 0x10a0) (by simp [hvWorkRange])
              rw [hmemCp a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1), hmemB, hmem1 a ha]
            obtain ⟨hro3, hpos3, hsig3, hpk0_3, hpk8_3⟩ := ht_mem_preserves s s3 hmem03 pos pk sig hro hpos hsig hpk0 hpk8
            have htail := ih (l + 1) (by omega) (by omega) nextClaim s3 hs3_pc hro3 (hvWork_denseAt hdense hmem03)
              hpos3 hsig3 hpk0_3 hpk8_3
              (by rw [hs3, SymState.toState_getMem]; simp [hvSymLCopy.res, memEval, Addr.eval, E.eval, ADDR_CLAIM, hmemB, show (4160#64 : Word) = ADDR_HOUT from rfl, hm0])
              (by rw [hs3, SymState.toState_getMem]; simp [hvSymLCopy.res, memEval, Addr.eval, E.eval, ADDR_CLAIM, hmemB, show (4168#64 : Word) = ADDR_HOUT + 8#64 from rfl, hm8])
              (by rw [hs3, SymState.toState_getMem]; simp [hvSymLCopy.res, memEval, Addr.eval, E.eval, ADDR_CLAIM, hmemB, show (4176#64 : Word) = ADDR_HOUT + 16#64 from rfl, hm16])
              (by rw [hs3, SymState.toState_getMem]; simp [hvSymLCopy.res, memEval, Addr.eval, E.eval, ADDR_CLAIM, hmemB, show (4184#64 : Word) = ADDR_HOUT + 24#64 from rfl, hm24])
              (by rw [hs3, SymState.toState_getReg]; simp only [hvSymLCopy.res, RegFile.get, E.eval, BinOp.eval, hregB .x8 (by decide), hs1_8, bv_ofNat_add])
            refine (SimRun.steps_then (hstB.trans hstCp) htail).conseq (by simp only [hvSymLBr.res, hvSymLCopy.res]; omega) ?_
            rintro t ok cT ⟨cT', ⟨htpc, ht10, hregT, hmemT, hcT_st, hcT_cyc, hcT_blk⟩, _, rfl⟩ _
            refine ⟨htpc, ht10,
              ((hreg1.trans hregB (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)).trans hregCp (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm)).trans hregT (fun _ h => h) (fun _ h => h),
              hmem03.trans hmemT,
              by simp only [ExecCost.add, hvSymLBr.res, hvSymLCopy.res, hvLayersSteps, hl4, ↓reduceDIte] at hcT_st ⊢; omega,
              by simp only [ExecCost.add, hvSymLBr.res, hvSymLCopy.res, hvLayersCycles, hl4, ↓reduceDIte] at hcT_cyc ⊢; omega,
              by simp only [ExecCost.add, hvLayersBlocks, hl4, ↓reduceDIte] at hcT_blk ⊢; omega⟩)).conseq (m₂ := hvLayersSteps (m' + 2) l) (by simp only [hvLayersSteps, hl4, ↓reduceDIte]; omega) (fun _ _ _ h _ => h)

/-- Full RV64IM refinement of `ht_verify` (`VF_CODE_ht_verify` at `0x1f3c#64`, `sp = DATA_BASE`). -/
theorem htVerify_spec (pos : Nat) (hpos_lt : pos < BGS_POS) (pk : PublicKey)
    (claim : BitVec 256) (sig : Sig) (s : MachineState)
    (hpc : s.pc = VF_HV_BASE) (hsp : s.getReg .x2 = DATA_BASE)
    (hro : RodataAt s) (hdense : F5d.DenseAt s)
    (hpos : s.getMem ADDR_POS = BitVec.ofNat 64 pos) (hsig : SigInMem s sig)
    (hpk0 : s.getMem 0x20#64 = (unpackNode16 pk).1) (hpk8 : s.getMem 0x28#64 = (unpackNode16 pk).2)
    (hcl0 : s.getMem ADDR_CLAIM = claim.extractLsb' 0 64)
    (hcl8 : s.getMem (ADDR_CLAIM + 8#64) = claim.extractLsb' 64 64)
    (hcl16 : s.getMem (ADDR_CLAIM + 16#64) = claim.extractLsb' 128 64)
    (hcl24 : s.getMem (ADDR_CLAIM + 24#64) = claim.extractLsb' 192 64) :
    SimRun verifyImage s (htVerifyIdeal pos pk claim sig) 94958
      (fun t ok cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = (if ok then 0#64 else 1#64) ∧
        RegsPreserved htVerifyClob s t ∧
        MemEqOutside htVerifyMemRanges s t ∧
        cost.steps ≤ 94958 ∧
        cost.cycles ≤ 365000 ∧
        cost.blocks ≤ 1803) := by
  have hoblP : hvSymProl.res.obligs s := by
    simp only [Result.obligs, hvSymProl.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero]; decide
  have hstP := symRun_reloc hvSymProl hvIndepProl (hvSub 0 14 hvBlkProl rfl (by decide)) s hpc hoblP
  set s1 := hvSymProl.res.st.toState s (hvSymProl.res.pc.eval s + (VF_HV_BASE - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 14) := by
    rw [hs1, SymState.toState_pc]; simp only [hvSymProl.res, E.eval]; decide
  have hregP : RegsPreserved [.x2, .x8] s s1 := SymState.regsPreserved (by decide) s _
  have hmemP : MemEqOutside [(HV_SP_FRAME.toNat, DATA_BASE.toNat)] s s1 := by
    rw [hs1]; apply SymState.memEqOutside s _
    intro kv hkv a ha; have h0 := ha (HV_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    simp only [hvSymProl.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero] at heq;
       subst heq; simp only [HV_SP_FRAME, DATA_BASE] at h0; revert h0; decide)
  have hs1_2 : s1.getReg .x2 = HV_SP_FRAME := by
    rw [hs1, SymState.toState_getReg]; simp only [hvSymProl.res, RegFile.get, E.eval, BinOp.eval, hsp, HV_SP_FRAME, DATA_BASE]; decide
  have hs1_sp : ∀ (off : Nat) (r : Reg),
      (off = 0 ∧ r = .x1) ∨ (off = 8 ∧ r = .x8) ∨ (off = 16 ∧ r = .x9) ∨ (off = 24 ∧ r = .x18) ∨
      (off = 32 ∧ r = .x19) ∨ (off = 40 ∧ r = .x20) ∨ (off = 48 ∧ r = .x21) ∨ (off = 56 ∧ r = .x22) ∨
      (off = 64 ∧ r = .x23) ∨ (off = 72 ∧ r = .x24) ∨ (off = 80 ∧ r = .x25) ∨ (off = 88 ∧ r = .x26) →
      s1.getMem (HV_SP_FRAME + BitVec.ofNat 64 off) = s.getReg r := by
    intro off r hcase
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (rw [hs1, SymState.toState_getMem]; simp [hvSymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, HV_SP_FRAME, DATA_BASE])
  have hro1 : RodataAt s1 := hro.of_memEqOutside hmemP (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hdense1 : F5d.DenseAt s1 := hdense.of_memEq hmemP (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hsig1 : SigInMem s1 sig := SigInMem.of_memEqOutside hsig hmemP (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hmemP_lo : ∀ a : Word, a.toNat < HV_SP_FRAME.toNat → s1.getMem a = s.getMem a := fun a ha =>
    hmemP a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; exact ha)
  have hlayers := hv_layers_spec pos hpos_lt pk sig 4 0 (by decide) (by decide) claim s1 hs1_pc hro1 hdense1
    (by rw [hmemP_lo _ (by decide), hpos]) hsig1
    (by rw [hmemP_lo _ (by decide), hpk0]) (by rw [hmemP_lo _ (by decide), hpk8])
    (by rw [hmemP_lo _ (by decide), hcl0]) (by rw [hmemP_lo _ (by decide), hcl8])
    (by rw [hmemP_lo _ (by decide), hcl16]) (by rw [hmemP_lo _ (by decide), hcl24])
    (by rw [hs1, SymState.toState_getReg]; simp [hvSymProl.res, RegFile.get, E.eval])
  have hrun := (SimRun.steps_then hstP hlayers).then_steps_var (M := 14)
    (Q := fun t ok cost =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if ok then 0#64 else 1#64) ∧
      RegsPreserved htVerifyClob s t ∧
      MemEqOutside htVerifyMemRanges s t ∧
      cost.steps ≤ 94958 ∧
      cost.cycles ≤ 365000 ∧
      cost.blocks ≤ 1803)
    (fun s2 ok c1 hP1 _ => by
      obtain ⟨c1', ⟨hs2_pc, hs2_10, hregL, hmemL, hc1_st, hc1_cyc, hc1_blk⟩, _, rfl⟩ := hP1
      have hs2_2 : s2.getReg .x2 = HV_SP_FRAME := (hregL .x2 (by decide)).trans hs1_2
      have hoblE : hvSymEpil.res.obligs s2 := by
        simp only [Result.obligs, hvSymEpil.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs2_2, BitVec.add_zero]; decide
      have hstE := symRun_reloc hvSymEpil hvIndepEpil (hvSub 211 13 hvBlkEpil rfl (by decide)) s2 hs2_pc hoblE
      set s3 := hvSymEpil.res.st.toState s2 (hvSymEpil.res.pc.eval s2 + ((VF_HV_BASE + BitVec.ofNat 64 (4 * 211)) - 0x1000#64)) with hs3
      have hs3_pc : s3.pc = VF_HV_BASE + BitVec.ofNat 64 (4 * 224) := by
        rw [hs3, SymState.toState_pc]; simp only [hvSymEpil.res, E.eval]; decide
      have hregE : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26] s2 s3 :=
        SymState.regsPreserved (by decide) s2 _
      have hmemE : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil hvMemNilEpil s2 _
      have hret := Steps.of_ret codeAt_VF_ht_verify 224 rfl s3 hs3_pc
      set t := s3.setPC (s3.getReg .x1 &&& ~~~1#64) with ht
      have hsp_eq : ∀ off, off ≤ 88 → s2.getMem (HV_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (HV_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff =>
        hmemL _ (fun rng hrng => by
          simp only [hvWorkRange, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl <;> (right; simp [HV_SP_FRAME, BitVec.toNat_add]; omega))
      have hs3_1 : s3.getReg .x1 = s.getReg .x1 := by
        rw [hs3, SymState.toState_getReg]
        simp only [hvSymEpil.res, RegFile.get, E.eval, Addr.eval, hs2_2, BitVec.add_zero]
        have h0 := hsp_eq 0 (by decide); simp only [BitVec.add_zero] at h0
        rw [h0]; simpa only [BitVec.add_zero] using hs1_sp 0 .x1 (Or.inl ⟨rfl, rfl⟩)
      have hst4 := hvLayersSteps_4
      have hcyc4 : hvLayersCycles 4 0 ≤ 360000 :=
        hvLayersCycles_4.le.trans (by decide : 346166 ≤ 360000)
      have hblk4 := hvLayersBlocks_4
      refine ⟨14, 14, t, le_rfl, Steps.of_eq (hstE.trans hret) (by simp [hvSymEpil.res]) (by simp [hvSymEpil.res]),
        by change s3.getReg .x1 &&& ~~~1#64 = _; rw [hs3_1],
        by rw [ht, MachineState.getReg_setPC, hregE .x10 (by decide), hs2_10],
        ?_, ?_, ?_, ?_, ?_⟩
      · intro reg hreg; rw [ht, MachineState.getReg_setPC]
        by_cases h1 : reg = .x1; · subst h1; exact hs3_1
        by_cases h2 : reg = .x2; · subst h2; rw [hs3, SymState.toState_getReg]; simp [hvSymEpil.res, RegFile.get, E.eval, BinOp.eval, hs2_2, HV_SP_FRAME, hsp]
        by_cases h8 : reg = .x8; · subst h8; rw [hs3, SymState.toState_getReg]; simp [hvSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs2_2, hsp_eq 8 (by decide), hs1_sp 8 .x8 (by simp)]
        by_cases h9 : reg = .x9; · subst h9; rw [hs3, SymState.toState_getReg]; simp [hvSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs2_2, hsp_eq 16 (by decide), hs1_sp 16 .x9 (by simp)]
        by_cases h18 : reg = .x18; · subst h18; rw [hs3, SymState.toState_getReg]; simp [hvSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs2_2, hsp_eq 24 (by decide), hs1_sp 24 .x18 (by simp)]
        by_cases h19 : reg = .x19; · subst h19; rw [hs3, SymState.toState_getReg]; simp [hvSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs2_2, hsp_eq 32 (by decide), hs1_sp 32 .x19 (by simp)]
        by_cases h20 : reg = .x20; · subst h20; rw [hs3, SymState.toState_getReg]; simp [hvSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs2_2, hsp_eq 40 (by decide), hs1_sp 40 .x20 (by simp)]
        by_cases h21 : reg = .x21; · subst h21; rw [hs3, SymState.toState_getReg]; simp [hvSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs2_2, hsp_eq 48 (by decide), hs1_sp 48 .x21 (by simp)]
        by_cases h22 : reg = .x22; · subst h22; rw [hs3, SymState.toState_getReg]; simp [hvSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs2_2, hsp_eq 56 (by decide), hs1_sp 56 .x22 (by simp)]
        by_cases h23 : reg = .x23; · subst h23; rw [hs3, SymState.toState_getReg]; simp [hvSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs2_2, hsp_eq 64 (by decide), hs1_sp 64 .x23 (by simp)]
        by_cases h24 : reg = .x24; · subst h24; rw [hs3, SymState.toState_getReg]; simp [hvSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs2_2, hsp_eq 72 (by decide), hs1_sp 72 .x24 (by simp)]
        by_cases h25 : reg = .x25; · subst h25; rw [hs3, SymState.toState_getReg]; simp [hvSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs2_2, hsp_eq 80 (by decide), hs1_sp 80 .x25 (by simp)]
        by_cases h26 : reg = .x26; · subst h26; rw [hs3, SymState.toState_getReg]; simp [hvSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs2_2, hsp_eq 88 (by decide), hs1_sp 88 .x26 (by simp)]
        have hrem : reg = .x0 ∨ reg = .x3 ∨ reg = .x4 ∨ reg = .x27 := by
          cases reg <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) |
            exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h8 | exact absurd rfl h9 |
            exact absurd rfl h18 | exact absurd rfl h19 | exact absurd rfl h20 | exact absurd rfl h21 |
            exact absurd rfl h22 | exact absurd rfl h23 | exact absurd rfl h24 | exact absurd rfl h25 |
            exact absurd rfl h26 | exact absurd (by decide) hreg
        rcases hrem with rfl | rfl | rfl | rfl <;> rw [hregE _ (by decide), hregL _ (by decide), hregP _ (by decide)]
      · intro a ha
        have h0 := ha (0x1000, 0x1060) (by simp [htVerifyMemRanges])
        have h1 := ha (0x1080, 0x10a0) (by simp [htVerifyMemRanges])
        have h2 := ha (0x1500, 0x1780) (by simp [htVerifyMemRanges])
        have h3 := ha (HV_SP_FRAME.toNat, DATA_BASE.toNat) (by simp [htVerifyMemRanges])
        rw [ht, MachineState.getMem_setPC, hmemE,
          hmemL a (fun rng hrng => by simp only [hvWorkRange, List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl; exact h0; exact h1; exact h2),
          hmemP a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h3)]
      · simp only [ExecCost.add, hvSymProl.res] at hc1_st ⊢; omega
      · simp only [ExecCost.add, hvSymProl.res] at hc1_cyc ⊢; omega
      · simp only [ExecCost.add] at hc1_blk ⊢; omega)
  exact hrun.conseq (by have := hvLayersSteps_4; simp [hvSymProl.res]; omega) (fun _ _ _ h _ => h)

end ShrincsGolfCandidate.F5_2871.Machine.HtVerifyProof

#print axioms ShrincsGolfCandidate.F5_2871.Machine.HtVerifyProof.htVerify_spec
