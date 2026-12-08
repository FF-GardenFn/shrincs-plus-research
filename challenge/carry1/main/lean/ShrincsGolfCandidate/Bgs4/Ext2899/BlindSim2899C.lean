import ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899B
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindBound2899Core

/-!
# EXT-15B · `BlindSim2899C.lean`: §5c — the R97 seam of the detached game, `trimmed_le_blind_2899`,
# `real_le_blind_2899`

**What is proved here.**
* The detached game of §5b is `finalBad` of its final state (`detachedGame_eq_map`), and `finalBad` splits into the
  non-`H_msg` part `finalBadO` (an immediate hit or a WOTS collision) and the `H_msg` part `finalBadH`
  (`finalBad_eq_or`). Hence the union bound `detachedWin_le_split`: the averaged detached failure is at most
  `Pr[finalBadO] + Pr[finalBadH]`. These are exactly the two terms of EXT-15A's
  `r97Cost P covered c adv Q L = Pr[detBadH | detGame] + c · E[#other]`.
* `trimmed_le_blind_2899`, `real_le_blind_2899` (any sign program meeting `SignIface`) and `trimHyp_of_blind`
  (EXT-15A's `BB2899.TrimHyp covGT`, for this lane's `idealProgram`), from the §5c seam below.

**What is NOT proved (the open §5c seam, stated as `BlindProjSplit` / `BlindProjHyp`).** A projection
`(Ω, μ, A : Ω → R97.Adv)` of the detached game such that
* (H) `Pr[finalBadH] ≤ E_μ[Pr[detBadH covGT | detGame P2899 (A ω) Q 2^40]]` — the two-stream tape coupling of the
  `H_msg` part (EXT-3/EXT-10's `run_stream_law` / `detGame_eq_blind` side is proved abstractly; the concrete
  projection of the detached game onto `R97.run` is missing), and
* (O) `Pr[finalBadO] ≤ E_μ[c2899 · E[#other | detGameO P2899 (A ω) Q 2^40]]` — the blind potential: Wave D's §5c
  lazy-secret simulator (`WaveD/BlindSim.lean`) plus the per-step bound by the per-tag rows `perTag_le_c2899`, which
  Wave D never wrote (its Stage 2A-3 `BlindBound`).
Nothing in this file assumes either inequality silently: every theorem that needs them takes `BlindProjSplit` /
`BlindProjHyp` as an explicit hypothesis.

The coverage predicate is EXT-13's true one, `covGT = bgsDigestCoveredGT` (spec correction 5); it is never identified
with EXT-8's / EXT-9's `bgsDigestCovered`.

**Carry1** (derived from the accepted 2,881-byte leader's file of the same path, with the earlier accepted family's
form of `finalBadO`; both from the organizer's Apache 2.0 repository): `finalBadO`'s WOTS collision is the reference
(digit-`0`) test `decodeHWots0` on the recorded inverse shift, i.e. the TARGET test on the adversary's answer
(`BlindSim2899B1`, `recordBadDet`).
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BB2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv MaxFormHyp DetFMHyp Cov2Hyp detGame)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97.Refined (r97Cost detBadH detGameO)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] keygenIdeal signIdeal verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome overlaySearchAux patchAt

/-! ### 1. The true coverage predicate -/

/-- EXT-13's true forgery-coverage predicate (`bgsDigestCoveredGT`), as EXT-15A's `covered` parameter. -/
abbrev covGT : List GoodDigest → GoodDigest → Prop := bgsDigestCoveredGT

theorem covGT_mono : ∀ (l1 l2 : List GoodDigest) (g : GoodDigest), (∀ y ∈ l1, y ∈ l2) → covGT l1 g → covGT l2 g :=
  fun _ _ _ h c => coveredGT_mono h c

/-! ### 2. The detached game as `finalBad` of its final state, and the split of `finalBad` -/

/-- The detached game's final state. -/
noncomputable def detachedFinal (sgn : SignProg) (ω : FullSecrets M_FTS M_WOTS) (Q : Nat)
    (adv : Adversary bgs4Sizes) : OracleComp World DetState := do
  let pk := pkRootOf (ω.v.av topRootSite)
  let (res, st1) ← detachedInteract sgn ω (adv pk) Q (min Q LIFETIME) initDetState
  match res with
  | some (some forgery, remAfter) =>
      if st1.log.Contains forgery.message forgery.signature then
        pure st1
      else
        let (_, st2) ← detachedRunHash ω
          (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) st1
        pure st2
  | _ => pure st1

theorem detachedGame_eq_map (sgn : SignProg) (ω : FullSecrets M_FTS M_WOTS) (Q : Nat) (adv : Adversary bgs4Sizes) :
    detachedGame sgn ω Q adv = finalBad <$> detachedFinal sgn ω Q adv := by
  unfold detachedGame detachedFinal
  rw [map_bind]
  refine bind_congr fun r => ?_
  rcases r with ⟨_ | ⟨_ | forgery, remAfter⟩, st1⟩
  · rfl
  · rfl
  · show (if st1.log.Contains forgery.message forgery.signature then pure (finalBad st1) else _) =
      finalBad <$> (if st1.log.Contains forgery.message forgery.signature then pure st1 else _)
    split_ifs
    · simp
    · rw [map_bind]; rfl

/-- The `H_msg` part of `finalBad`. -/
noncomputable def finalBadH (st : DetState) : Bool := st.tag3.any (hmsgBadEntry st)

/-- The non-`H_msg` part of `finalBad`: an immediate hit (`badNow`) or a WOTS codeword collision. -/
noncomputable def finalBadO (st : DetState) : Bool :=
  st.badNow ||
  st.tag4Ans.any (fun p =>
    match st.sw p.1 with
    | some (_, cw0) => decide (decodeHWots0 p.1.l.val p.2 = some cw0)
    | none => false)

theorem finalBad_eq_or (st : DetState) : finalBad st = (finalBadO st || finalBadH st) := by
  unfold finalBad finalBadO finalBadH
  cases st.badNow <;> cases st.tag3.any (hmsgBadEntry st) <;> simp <;> rfl

/-- The averaged detached game of §5b (`real_le_detached`'s right-hand side), as a law on the final state. -/
noncomputable def detachedWinSt (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) : ProbComp DetState :=
  sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
    (simulateQ shared (detachedFinal sgn ω Q adv)).run' ∅

/-- The right-hand side of `trimmed_le_detached` / `real_le_detached` is `finalBad` under `detachedWinSt`. -/
theorem detachedWin_eq (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) :
    Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame sgn ω Q adv)).run' ∅] =
      Pr[fun st => finalBad st = true | detachedWinSt sgn Q adv] := by
  unfold detachedWinSt
  rw [probOutput_bind_eq_tsum, probEvent_bind_eq_tsum]
  refine tsum_congr fun ω => ?_
  congr 1
  rw [detachedGame_eq_map, simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map,
    ← probEvent_eq_eq_probOutput, probEvent_map, probEvent_map, probEvent_map]
  rfl

/-- **Union bound along EXT-15A's cost.** The averaged detached failure is at most its non-`H_msg` part plus its
    `H_msg` part. -/
theorem detachedWin_le_split (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) :
    Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame sgn ω Q adv)).run' ∅] ≤
      Pr[fun st => finalBadO st = true | detachedWinSt sgn Q adv] +
        Pr[fun st => finalBadH st = true | detachedWinSt sgn Q adv] := by
  rw [detachedWin_eq]
  refine le_trans (probEvent_mono fun st _ h => ?_) (probEvent_or_le _ _ _)
  rw [finalBad_eq_or, Bool.or_eq_true] at h
  exact h

/-! ### 3. The open §5c seam -/

/-- **The open §5c seam, split along EXT-15A's cost** (spec item 3; not proved here). For every adversary and
    `1 ≤ Q ≤ 2^127` there is a mixture `(Ω, μ, A)` of R97 adversaries with
    (H) the detached `H_msg` failure `≤ E_μ[Pr[detBadH covGT | detGame P2899 (A ω) Q 2^40]]`, and
    (O) the detached non-`H_msg` failure `≤ E_μ[c2899 · E[#other | detGameO P2899 (A ω) Q 2^40]]`. -/
def BlindProjSplit (sgn : SignProg) : Prop :=
  ∀ (adv : Adversary bgs4Sizes) (Q : ℕ), 1 ≤ Q → Q ≤ 2 ^ 127 →
    ∃ (Ω : Type) (μ : ProbComp Ω) (A : Ω → Adv G97 Message GoodDigest),
      Pr[fun st => finalBadH st = true | detachedWinSt sgn Q adv] ≤
        expectedValue μ (fun ω => Pr[detBadH covGT | detGame P2899 (A ω) Q L2899]) ∧
      Pr[fun st => finalBadO st = true | detachedWinSt sgn Q adv] ≤
        expectedValue μ (fun ω => c2899 * expectedValue (detGameO P2899 (A ω) Q L2899) (fun p => (p.2 : ℝ≥0∞)))

/-- **The open §5c seam, single-inequality form**: the averaged detached game of §5b is dominated by a mixture of R97
    costs at the true coverage predicate (EXT-15A's `TrimHyp` shape, on the detached game). -/
def BlindProjHyp (sgn : SignProg) : Prop :=
  ∀ (adv : Adversary bgs4Sizes) (Q : ℕ), 1 ≤ Q → Q ≤ 2 ^ 127 →
    ∃ (Ω : Type) (μ : ProbComp Ω) (A : Ω → Adv G97 Message GoodDigest),
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
          (simulateQ shared (detachedGame sgn ω Q adv)).run' ∅] ≤
        expectedValue μ (fun ω => cost2899 covGT (A ω) Q)

/-- The split seam implies the single-inequality seam (union bound + linearity of the mixture expectation). -/
theorem blindProjHyp_of_split {sgn : SignProg} (h : BlindProjSplit sgn) : BlindProjHyp sgn := by
  intro adv Q h1 h2
  obtain ⟨Ω, μ, A, hH, hO⟩ := h adv Q h1 h2
  refine ⟨Ω, μ, A, (detachedWin_le_split sgn Q adv).trans ?_⟩
  have hsum : expectedValue μ (fun ω => cost2899 covGT (A ω) Q) =
      expectedValue μ (fun ω => Pr[detBadH covGT | detGame P2899 (A ω) Q L2899]) +
        expectedValue μ (fun ω => c2899 * expectedValue (detGameO P2899 (A ω) Q L2899) (fun p => (p.2 : ℝ≥0∞))) := by
    rw [← expectedValue_add]
    rfl
  rw [hsum, add_comm (expectedValue μ _)]
  exact add_le_add hO hH

/-! ### 4. `trimmed_le_blind_2899`, `real_le_blind_2899` -/

/-- **`trimmed_le_blind_2899`** (§3–§5 on the trimmed game): for any sign program meeting the interface, the trimmed
    game is dominated by a mixture of R97 costs at `covGT`, given the §5c seam. -/
theorem trimmed_le_blind_2899 {sgn : SignProg} (hI : SignIface sgn) (hP : BlindProjHyp sgn)
    (adv : Adversary bgs4Sizes) (Q : ℕ) (h1 : 1 ≤ Q) (h2 : Q ≤ 2 ^ 127) :
    ∃ (Ω : Type) (μ : ProbComp Ω) (A : Ω → Adv G97 Message GoodDigest),
      Pr[= true | (simulateQ shared (gameTrimmed (progWith sgn) Q adv)).run' ∅] ≤
        expectedValue μ (fun ω => cost2899 covGT (A ω) Q) := by
  obtain ⟨Ω, μ, A, hle⟩ := hP adv Q h1 h2
  exact ⟨Ω, μ, A, (trimmed_le_detached hI adv Q).trans hle⟩

/-- EXT-15A's `TrimHyp` for the programs `progWith sgn` (its `winProb` is for `Scheme.idealProgram`). -/
def TrimHypWith (sgn : SignProg) (covered : List GoodDigest → GoodDigest → Prop) : Prop :=
  ∀ (adv : Adversary bgs4Sizes) (Q : ℕ), 1 ≤ Q → Q ≤ 2 ^ 127 →
    ∃ (Ω : Type) (μ : ProbComp Ω) (A : Ω → Adv G97 Message GoodDigest),
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment (progWith sgn) adv] ≤
        expectedValue μ (fun ω => cost2899 covered (A ω) Q)

/-- **`real_le_blind_2899`** (`real_le_trimmed` composed with `trimmed_le_blind_2899`). -/
theorem real_le_blind_2899 {sgn : SignProg} (hI : SignIface sgn) (hP : BlindProjHyp sgn) :
    TrimHypWith sgn covGT := by
  intro adv Q h1 h2
  obtain ⟨Ω, μ, A, hle⟩ := trimmed_le_blind_2899 hI hP adv Q h1 h2
  exact ⟨Ω, μ, A, (real_le_trimmed_with sgn hI adv Q).trans hle⟩

/-- For this lane's `idealProgram` (whose `signIdeal` is the plain signer): EXT-15A's `TrimHyp covGT` exactly. -/
theorem trimHyp_of_blind (hP : BlindProjHyp Memo.signIdealMemo) : TrimHyp covGT := by
  intro adv Q h1 h2
  obtain ⟨Ω, μ, A, hle⟩ := real_le_blind_2899 Memo.signIface_memo hP adv Q h1 h2
  refine ⟨Ω, μ, A, ?_⟩
  show Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤ _
  rw [← progWith_signIdeal]
  exact hle

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899

#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.real_le_detached
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.detachedWin_le_split
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.trimmed_le_blind_2899
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.trimHyp_of_blind
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.real_le_blind_2899
