import ShrincsGolfCandidate.Bgs4.Machine.BuildL3Cache
import ShrincsGolfCandidate.Tail7.Scheme
import ShrincsGolfCandidate.Tail7.Machine.Code

/-!
# Tail7 `match_search`: the statement (package M-search)

Definitions only: the step and cycle bounds, the clobbered registers, the written memory and
`MatchSearchSpec`, the refinement of `matchSearchCode` (any image, any base) against
`Tail7.matchSearch`. The proof is `Search.lean` (`matchSearch_spec : MatchSearchSpec`).

Worst case (from the frozen code): 42 setup steps, 34 steps and 427 cycles per failed trial
(3 HASH of one block at 130 cycles, 2 `remu` at 4), 48 steps and 444 cycles for the matching trial,
2 steps for the cap exit: at most `42 + 34 * 28671 + 48 = 974,904` steps and
`42 + 427 * 28671 + 444 = 12,243,003` cycles. The constants below round these up.
-/

namespace ShrincsGolfCandidate.Tail7.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BuildTree
open ShrincsGolfCandidate.Bgs4.Machine.BuildL3Cache
open ShrincsGolfCandidate.Tail7

/-- Step bound of one call of `match_search` (worst case `974,904`). -/
def MS_MAX_STEPS : Nat := 975000

/-- Cycle bound of one call of `match_search` (worst case `12,243,003`). -/
def MS_MAX_CYCLES : Nat := 12250000

/-- Registers `match_search` may change: `t0`-`t6` (`x5`-`x7`, `x28`-`x31`) and `a0`-`a7` (`x10`-`x17`).
    Every other register (`ra`, `sp`, `gp`, `tp`, `s0`-`s11`) is preserved. -/
def matchSearchClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Memory `match_search` may change: the three frame buffers `[0x1000, 0x10c0)`, `HOUT [0x1200, 0x1220)`,
    and the `lo0`/`lo1` dwords of the cache slots `(8,1)` `[0x80060, 0x80070)`, `(7,3)` `[0x800e0, 0x800f0)`
    and `(6,7)` `[0x801e0, 0x801f0)` (written only on a match). Every other dword is unchanged. -/
def matchSearchMem : List (Nat × Nat) :=
  [(0x1000, 0x10c0), (0x1200, 0x1220), (0x80060, 0x80070), (0x800e0, 0x800f0), (0x801e0, 0x801f0)]

/-- `match_search` at `base` of any image refines `matchSearch tr` when the L3 cache holds `tr`: it returns
    to `ra`; on a match (`some tr'`, `tr' = setSpine a b y tr`) with `a0 = 0` and the cache holding `tr'`, at
    the cap (`none`) with `a0 = 1` and the cache still holding `tr`; it preserves every register outside
    `matchSearchClob` and every memory dword outside `matchSearchMem`. -/
def MatchSearchSpec : Prop :=
  ∀ {image : Image} {base : Word} (_hcode : CodeAt image base matchSearchCode) (tr : MerkleTree)
    (s : MachineState), s.pc = base → L3CacheAt s tr →
    SimRun image s (matchSearch tr) MS_MAX_STEPS (fun t r cost =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x2 = s.getReg .x2 ∧
      RegsPreserved matchSearchClob s t ∧
      MemEqOutside matchSearchMem s t ∧
      (match r with
        | none => t.getReg .x10 = 1#64 ∧ L3CacheAt t tr
        | some tr' => t.getReg .x10 = 0#64 ∧ L3CacheAt t tr') ∧
      cost.steps ≤ MS_MAX_STEPS ∧ cost.cycles ≤ MS_MAX_CYCLES)

end ShrincsGolfCandidate.Tail7.Machine
