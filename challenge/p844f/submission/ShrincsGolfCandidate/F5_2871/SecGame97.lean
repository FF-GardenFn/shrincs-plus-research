import ShrincsGolfCandidate.F5_2871.SecFinishMid
import ShrincsGolfCandidate.F5_2871.SecObserve97

/-!
# SALT97 observed game: the blind game run against the flagged tape handler

`sampleObservedGame97` presamples the digest tape (`Program97.sampleEarly`, `LIFETIME` i.i.d. accepted cells) and the
early tape (`EARLY_CAP` cells), then observes the blind game under `SecObserve97.observe97` from `init97 d e`. The
coverage history is the cap set: the digest cells followed by the early cells.
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec BgsCode
open SecObserve97 Salt97.Program97
open SecBlindGame (Address)
open scoped ENNReal

variable {tgt : Nat → Nat}

/-- The decoded fields of the early tape. -/
def earlyHistory (e : List (BitVec 256)) : List HMsgDecoded := e.map decodeHMsg

/-- The cap set of a run: the digest tape, then the early tape (length `LIFETIME + EARLY_CAP = L97`). -/
def capHistory (d e : List (BitVec 256)) : List HMsgDecoded :=
  earlyHistory d ++ earlyHistory e

abbrev ObservedGame97 := Observed97 ((Option GameOutput × BlindGameState) × BindingState)

variable (tgt) in
noncomputable def sampleObservedGame97 (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (a : F5Adversary) (Q : Nat) : ProbComp ObservedGame97 :=
  sampleEarly tgt LIFETIME >>= fun d =>
    sampleEarly tgt Salt97.EARLY_CAP >>= fun e =>
      (observe97 tgt) (capHistory d e) (tapeBlindGame g hi a Q) (init97 d e, d)

end ShrincsGolfCandidate.F5_2871.SecFinish
