import ShrincsGolfCandidate.F5_2871.OccDP

/-!
# SALT97 on the ecf9306b tree: Gate A at the cap-set load, in Lean's kernel, on kaan's 32-owner `OccDP` arrays

`OccDP.f5_priced` certifies `HMSG_ACCEPT_COUNT · grandUpper ≤ rLoWeight35 · unit` at kaan's `BGS_GATE_LIM = 1228` with
the position mass of `life = 2^40` (`OccNumeric.massT37`). The short salt needs the same certificate at the cap-set
load `L97 = 2^40 + 2^31 + 2^20` (signing tape + early tape). As in the GLR tree, the mass is generalised to any `L`
(square-and-multiply with ceilings, then the ratio recursion with `L − q`; its upper bound is
`Cover97.massL97_upper`), the four `OccDP` terms are recomputed with it, and the kernel decides:
* `priced97`: the gate `1209` prices at `L97`;
* `not_priced97_1210`: `1210` does not (so `1209` is the largest gate at this load on this rounding path);
* `control_grand`: at `L = 2^40` the generalised mass reproduces kaan's `grandUpper`;
* `control_1228`: kaan's gate `1228` prices at `2^40` on this path (so does `1229`: kaan's gate is not maximal there).
Everything except the mass is `OccDP`'s own (`f5Predicted`, `f5PredLo6`, `f5PredUp6`, `pBUArr`, `round`, `round2`,
`sum`, `Q_CUT`, `rLoWeight35`).
-/

namespace ShrincsGolfCandidate.F5_2871.Salt97.GateA

open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccDP
open ShrincsGolfCandidate.F5_2871.BgsCode

/-- Square-and-multiply with ceilings: an upper bound for `unit·(b/unit)^e` (fuel 64 bits). -/
def sqMul : Nat → Nat → Nat → Nat → Nat
  | 0, x, _, _ => x
  | fuel + 1, x, b, e =>
    if e = 0 then x else sqMul fuel (if e % 2 = 1 then round (x * b) else x) (round (b * b)) (e / 2)

/-- `unit·(1 − 2^-37)^L`, rounded up. -/
def initMassL (L : Nat) : Nat := sqMul 64 unit (ceilDiv (unit * (2 ^ 37 - 1)) (2 ^ 37)) L

/-- Position mass for lifetime `L` (the `massT37` recursion with `L − q`). -/
def massL (L : Nat) : Nat → Nat
  | 0 => initMassL L
  | q + 1 => ceilDiv (massL L q * (L - q)) ((q + 1) * (2 ^ 37 - 1))

def f5UpperL (L : Nat) : Nat :=
  sum (Q_CUT + 1) (fun q => round (massL L q * f5Predicted q)) + 2 * massL L 68

def buUpperL (L : Nat) : Nat :=
  sum (Q_CUT + 1 - 16) (fun d => let q := 16 + d; round2 (massL L q * pBUArr.getD q 0 * f5PredLo6 q))

def buLowerL (L : Nat) : Nat :=
  sum (Q_CUT + 1 - 16) (fun d => let q := 16 + d; round2 (massL L q * pBUArr.getD q 0 * f5PredUp6 q))

def buBothL (L : Nat) : Nat :=
  sum (Q_CUT + 1 - 16) (fun d => let q := 16 + d; round2 (massL L q * pBUArr.getD q 0 * pBUArr.getD q 0))

def grandL (L : Nat) : Nat := f5UpperL L + buUpperL L + buLowerL L + buBothL L

/-- Accepted `H_MSG` answers at gate limit `gl` (the `HMSG_ACCEPT_COUNT` formula). -/
def accL (gl : Nat) : Nat := (gl * 2 ^ 37) * 2 ^ 64 * BGS_LIM2 * BGS_LIM3

/-- The cap-set load: `LIFETIME + EARLY_CAP = 2^40 + 2^31 + 2^20`. -/
abbrev L97 : Nat := 2 ^ 40 + 2 ^ 31 + 2 ^ 20

/-- The SALT97 gate on kaan's tables. -/
abbrev GATE97 : Nat := 1209

/-- **Gate A at the short-salt point:** `GATE_LIM = 1209` prices on the cap-set load. -/
theorem priced97 : accL GATE97 * grandL L97 ≤ rLoWeight35 * unit := by decide +kernel

/-- `1210` does not price on this rounding path (`1209` is the largest gate at this load). -/
theorem not_priced97_1210 : ¬ (accL 1210 * grandL L97 ≤ rLoWeight35 * unit) := by
  decide +kernel

/-- Control: at `L = 2^40` the generalised mass reproduces kaan's `OccDP.grandUpper`. -/
theorem control_grand : grandL (2 ^ 40) = grandUpper := by decide +kernel

/-- Control: `1228` (kaan's `BGS_GATE_LIM`) prices at `2^40` (`OccDP.f5_priced`'s inequality, recomputed). -/
theorem control_1228 : accL 1228 * grandL (2 ^ 40) ≤ rLoWeight35 * unit := by decide +kernel

end ShrincsGolfCandidate.F5_2871.Salt97.GateA
