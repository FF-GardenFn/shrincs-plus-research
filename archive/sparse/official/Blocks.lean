import ShrincsGolfCandidate.Sparse.Images
import ShrincsGolfCandidate.W2.Ref.KeygenBlocks
import ShrincsGolfCandidate.ShrincsRvTactic

/- Closed checks for the organizer's own symbolic RV64IM evaluator. The Mac
   source-policy pass does not elaborate this module. -/
namespace ShrincsGolfCandidate.Sparse.Blocks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv ShrincsGolfCandidate.Sparse
open ShrincsGolfCandidate.W2.Ref.KeygenBlocks (cfgNA)
open ShrincsGolfCandidate.W2.Prog.Keygen (pcAt)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def scratch : SymState := { SymState.init with regs :=
  ((SymState.init.regs.set .x31 (.c 4096)).set .x25 (.c 8192)).set .x26 (.c 8256) }

shrincs_block signRedirect := pathRun cfgNA sign (pcAt 627) 2 (pcAt 191) SymState.init
shrincs_block signEncode := pathRun cfgNA sign (pcAt 683) 57 (pcAt 627) SymState.init
shrincs_block verifyRedirect := pathRun cfgNA verify (pcAt 406) 2 (pcAt 0) SymState.init
shrincs_block verifySetup := pathRun cfgNA verify (pcAt 465) 60 (pcAt 406) SymState.init
shrincs_block verifyFrame := pathRun cfgNA verify (pcAt 471) 7 (pcAt 465) scratch
shrincs_block verifyPredicate := pathRun cfgNA verify (pcAt 476) 5 (pcAt 472) scratch
shrincs_block verifyHitBranch := symRun {} ((verify.code.drop 476).take 1) (pcAt 476) 2
shrincs_block verifyIncrement := pathRun cfgNA verify (pcAt 479) 3 (pcAt 477) scratch
shrincs_block verifyMoreBranch := symRun {} ((verify.code.drop 479).take 1) (pcAt 479) 2
shrincs_block verifyReject := pathRun cfgNA verify (pcAt 482) 3 (pcAt 480) scratch
shrincs_block verifyRestore := pathRun cfgNA verify (pcAt 197) 32 (pcAt 483) scratch

theorem ecall_fetches : fetch sign (initialMachine.setPC (pcAt 683)) = some (.base .ECALL) ∧
    fetch verify (initialMachine.setPC (pcAt 471)) = some (.base .ECALL) ∧
    fetch verify (initialMachine.setPC (pcAt 482)) = some (.base .ECALL) := by decide

theorem sign_block_costs : signRedirect.res.cycles = 1 ∧ signEncode.res.cycles = 56 := by decide

theorem verify_block_costs : verifyRedirect.res.cycles = 1 ∧ verifySetup.res.cycles = 59 ∧
    verifyFrame.res.cycles = 6 ∧ verifyPredicate.res.cycles = 4 ∧
    verifyHitBranch.res.cycles = 1 ∧ verifyIncrement.res.cycles = 2 ∧
    verifyMoreBranch.res.cycles = 1 ∧ verifyReject.res.cycles = 2 ∧
    verifyRestore.res.cycles = 31 := by decide

end ShrincsGolfCandidate.Sparse.Blocks
