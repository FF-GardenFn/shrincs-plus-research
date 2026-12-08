import ShrincsGolfCandidate.F5_2871.SecBind97

/-!
# The residual footprint of the flagged game

`residualFootprint97 a Q` is the hash footprint of the table-independent compiled flagged game (`compiledGame97`,
which draws its digest and early tapes after the start reveals), run under the world monitor over a uniform table
pair. It is the residual of the planted run in the SALT97 transfer, and `compiledGame97_covered` is the covering
fact the transfer and the WOTS charge use (counterparts of `residualFootprint` / `compiledGame_covered`).
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec BgsCode
open SecObserve97 Salt97.Program97
open SecBlindGame (Address)
open scoped ENNReal

noncomputable def residualFootprint97 (a : F5Adversary) (Q : Nat) : Finset Query :=
  SecTransfer.footprint (do
    let tables ← (liftM ($ᵗ (BlindCore.Table Address × SecBlindGame.HighTable Address)) :
      OracleComp World _)
    (simulateQ (SecFinalTransfer.worldMonitor tables.1) (compiledGame97 tables.2 a Q)).run
      (fun _ => none, false))

theorem compiledGame97_covered (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (Q : Nat) (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address) :
    SecTransfer.footprint ((simulateQ (SecFinalTransfer.worldMonitor g) (compiledGame97 hi a Q)).run
      (fun _ => none, false)) ⊆ commonQueries layout image a (residualFootprint97 a Q) := by
  let run (tables : BlindCore.Table Address × SecBlindGame.HighTable Address) :=
    (simulateQ (SecFinalTransfer.worldMonitor tables.1) (compiledGame97 tables.2 a Q)).run
      (fun _ => none, false)
  let draws : ProbComp (BlindCore.Table Address × SecBlindGame.HighTable Address) := $ᵗ _
  exact (SecTransfer.footprint_after_coins draws run (g, hi) (by simp [draws])).trans
    (residual_in_common layout image a _)

end ShrincsGolfCandidate.F5_2871.SecFinish
