import ShrincsGolfCandidate.F5_2871.SecFinal97
import ShrincsGolfCandidate.F5_2871.Salt97.LawsP3

/-! The unconditional SALT97 top theorem: `f5_security97_of_P3` with P3 := `flags_FMHyp_E`. -/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec BgsCode

theorem f5_security97 (layout : Layout) (image : Program → Riscv.Image)
    (href : F5OutputRefines layout image) (hcalls : Security.F5CallsLowerBound layout image) :
    (f5Sub layout image).Security :=
  f5_security97_of_P3 (@Salt97P3.flags_FMHyp_E) layout image href hcalls

end ShrincsGolfCandidate.F5_2871.SecFinish
