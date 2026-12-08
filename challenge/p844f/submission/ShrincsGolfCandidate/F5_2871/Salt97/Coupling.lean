import ShrincsGolfCandidate.F5_2871.Salt97Gate
import ShrincsGolfCandidate.F5_2871.Salt97.Top97

/-!
# SALT97 P1–P4: the coupling statement (what the observed game must provide)

**What changes.** In F5 an early hit (a raw `H_MSG` query on the accepted salt of a not-yet-signed message) is the
`advance` loss, billed `rHi` per raw tag-3 call (`SecAdvance.advance_monitor_bound`). Under SALT97 the salt has 97 bits,
so that bill no longer fits; instead the early hit is *flagged* and its answer becomes an early-tape cell (the signer
replays it), and the losses left are:
* `EARLY_CAP < flags` (more early hits than early-tape cells): `≤ 2^-367` for the whole game (P3, `flag_count_tail`
  from an `EarlyTail.FMHyp` on the real game);
* a flagged answer covered by the cap set (C3): per raw tag-3 call at most the light fee `2·2^-71·δ` or, for messages
  with `> 2^71` calls, `δ` once (`flagged_charge`, `Rates97.heavy_fee_le`), all inside `advanceRate = rHi`;
* (C1, unflagged fresh answers covered by the cap set) moves into the coverage term, now on the cap set of load
  `≤ L97` (`Cover97.coverage97`, `≤ rLo` per call).

**Interface for the integration (this file + `Top97`).**
* `FlagCoupling p qs advance` bundles exactly what the observed game must satisfy; `ha97_of_coupling` turns it into
  the `ha` hypothesis of `Salt97Top.planted_bound_of_monitor97` (PROVED).
* `FlagCoupling.ofFMHyp` discharges the overflow field from an `EarlyTail.FMHyp` (PROVED, via `flag_count_tail`).
* The carrier is `G := BitVec 97`; `off_one_bitvec` is the
  bridge to `Salt97Gate.off` at `d = 1` (PROVED).
* The remaining nodes (`sorry`, each with its argument) are the construction of the flagged observed game (P1), its law
  against the real game (P2), the FMHyp on it (P3) and the terminal split + cap-set coverage (P4).
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish.Salt97P

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871
open Requests Spec SecAdvance Rates
open scoped ENNReal

/-! ## Carrier bridge (`G := BitVec 97`) -/

/-- The counter-mode walk `s + BitVec.ofNat 97 i` is `Salt97Gate.off 1 i` on `BitVec 97`. -/
theorem off_one_bitvec (s : BitVec 97) (i : Nat) : s + Salt97.off (1 : BitVec 97) i = s + BitVec.ofNat 97 i := by
  unfold Salt97.off
  congr 1
  rw [nsmul_eq_mul, mul_one]
  rfl

/-! ## The coupling obligations -/

/-- **What the SALT97 observed game must provide** (replaces the `advance` monitor of `SecAdvance`):
the run's flag count, the flagged-coverage event, the case split of the remaining `advance` loss, the overflow tail and
the flagged-coverage charge. -/
structure FlagCoupling {α : Type} (p : ProbComp α) (qs : α → List Query) (advance : α → Prop) where
  /-- P1: number of early hits (flagged raw tag-3 queries) in the run. -/
  flags : α → ℕ
  /-- C3: some flagged answer is covered by the rest of the cap set. -/
  coverF : α → Prop
  /-- P4: with the flag replay, an `advance` loss is an overflow or a covered flagged answer. -/
  advance_cases : ∀ z, advance z → Salt97.EARLY_CAP < flags z ∨ coverF z
  /-- P3: the flag-cap overflow. -/
  overflow : Pr[fun z => Salt97.EARLY_CAP < flags z | p] ≤ ((2 : ℝ≥0∞) ^ 367)⁻¹
  /-- C3 charge, billed per raw tag-3 call inside `advanceRate = rHi`. -/
  flaggedCover : Pr[coverF | p] ≤ expectedValue p (fun z => ((qs z).map SecAdvance.advanceRate).sum)

/-- The `ha` hypothesis of `Salt97Top.planted_bound_of_monitor97` from the coupling (PROVED). -/
theorem ha97_of_coupling {α : Type} {p : ProbComp α} {qs : α → List Query} {advance : α → Prop}
    (c : FlagCoupling p qs advance) :
    Pr[advance | p] ≤
      expectedValue p (fun z => ((qs z).map SecAdvance.advanceRate).sum) + ((2 : ℝ≥0∞) ^ 367)⁻¹ := by
  calc Pr[advance | p] ≤ Pr[fun z => Salt97.EARLY_CAP < c.flags z ∨ c.coverF z | p] :=
        probEvent_mono fun z _ h => c.advance_cases z h
    _ ≤ Pr[fun z => Salt97.EARLY_CAP < c.flags z | p] + Pr[c.coverF | p] := probEvent_or_le _ _ _
    _ ≤ ((2 : ℝ≥0∞) ^ 367)⁻¹ + expectedValue p (fun z => ((qs z).map SecAdvance.advanceRate).sum) :=
        add_le_add c.overflow c.flaggedCover
    _ = _ := add_comm _ _

/-- The overflow field from an `EarlyTail.FMHyp` on the run (PROVED, `Salt97.flag_count_tail`). -/
theorem overflow_of_FMHyp {α : Type} {p : ProbComp α} {K : α → ℕ} {Q : ℕ} {q : ℝ≥0∞}
    (fm : Salt97.EarlyTail.FMHyp p K Q q) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 31) :
    Pr[fun z => Salt97.EARLY_CAP < K z | p] ≤ ((2 : ℝ≥0∞) ^ 367)⁻¹ :=
  Salt97.flag_count_tail fm hq hQq

/-! ## P1–P4 nodes on the real game (to be closed) -/

/-
**Open node (P1 + P2 + P3 + C3), stated in words until the flagged game exists:**
`salt97_flag_coupling : FlagCoupling (sampleObservedGame97 tgt g hi a Q) (trace) (fun z => z.advanced = true)` for the
flagged observed game `sampleObservedGame97` (the SALT97 `sampleObservedGame` of `SecFinishTail`), with the same trace law
as today's game.

Construction (P1): base salts `R₀(m)` (the PRF reply is already a random function on the digest region, `mixTables` /
`digestHash`); a raw tag-3 query `(x, m)` with `m` unsigned is *flagged* iff `x` is `m`'s honest salt
(`Salt97.honest`, walk `foldSalt s i = s + i`, `off_one_bitvec`); flagged answers are read in order from the early tape
`e[0..EARLY_CAP)` of i.i.d. uniform accepted answers (`Salt97.flag_bayes` / `answer_marginal`: the flagged answer is
uniform accepted and independent of the past); signing a flagged message replays its cell, signing an unflagged one draws
the rest of the row conditioned on `NoHitAmong` (today's `effective` / `transplant`).
P2: the trace law equals today's (`tracked_presample`, `tapeObserve_advance_presample`, `advanceHandler_law`,
`compileTape_law` re-proved for the flagged step; the Blind side is untouched).
P3: the flag count is `earlyHitsL` of the game tree closed by final signings (`Salt97.flags_FM_tree`), averaged:
`EarlyTail.FMHyp` with `q = (2 − p)/2^97` and `Q·q ≤ 2^31` for `Q < 2^127` (`Q ≥ 2^127`: `Rates97.combine97_large`);
then `overflow_of_FMHyp`.
C3: `Salt97.flagged_charge` pointwise (`flagProb_le` with `n_m ≤ 2^71`) and `Rates97.heavy_fee_le` for heavy messages,
with the cap-set density `≤ rLo ≤ 2^-112` (`Rates97.rLo_le_two_pow_neg112`), so the fee fits `rHi`
(`Salt97.flagRate_le_rHi`).
P4 (coverage): `observedGame_coverage` on the cap set `signingHistory tape ++ earlyHistory e` (length `≤ L97`) from
`Cover97.coverage97`; the BGS-exposure lemmas `FromTape` / `TapeWithin` / `onTape_sign` read "tape or early tape".
-/

end ShrincsGolfCandidate.F5_2871.SecFinish.Salt97P
