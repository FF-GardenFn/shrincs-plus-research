import ShrincsGolfCandidate.F5_2871.SecTransfer97
import ShrincsGolfCandidate.F5_2871.SecTerminal97
import ShrincsGolfCandidate.F5_2871.SecWots97
import ShrincsGolfCandidate.F5_2871.Salt97.Assembly97

/-!
# SALT97 strong unforgeability

`security97_of_parts` (SecMonitor97) with every part supplied: the overflow and flagged-cover facts
(`Salt97Laws.salt97_top_overflow` / `salt97_top_flagged`, Assembly97), the planted residual `residualFootprint97`,
the transfer (`transfer97`), the terminal analysis (`terminal97`) and the two binding charges of the flagged game
(`bindingFlag97_charge`, `observedWots97_charge`). The early-hit tail hypothesis `P3` is `flags_FMHyp_E`.
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec BgsCode
open SecObserve97 Salt97.Program97
open SecBlindGame (Address)
open scoped ENNReal

theorem f5_security97_of_P3 (P3 : Salt97Laws.P3Statement) (layout : Layout) (image : Program → Riscv.Image)
    (href : F5OutputRefines layout image) (hcalls : Security.F5CallsLowerBound layout image) :
    (f5Sub layout image).Security :=
  security97_of_parts layout image href hcalls Salt97Laws.coverF
    (fun a Q small g => Salt97Laws.salt97_top_overflow P3 a Q small g)
    (fun a Q small g => Salt97Laws.salt97_top_flagged a Q small g)
    residualFootprint97
    (fun a Q enough small => transfer97 layout image a Q enough small)
    (fun a Q enough small => terminal97 layout image a Q enough small)
    (fun a Q _ _ => bindingFlag97_charge a Q)
    (fun a Q _ _ => observedWots97_charge layout image a Q)

end ShrincsGolfCandidate.F5_2871.SecFinish
