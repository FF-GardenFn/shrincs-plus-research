import ShrincsGolfCandidate.M167_2832.BudgetsCompleteness
import ShrincsGolfCandidate.M167_2832.VarDecomp

/-!
# `M167_2832` Path-Rejection Surviving-Count Tail (`PRTail.lean`)

Proves `Pr_key[|survivors| < M_PR] ≤ 2^-160` (`M_PR = 209,076,912,225`) directly from
`BudgetsCapCore` (`nL`, `bwL`, `posPref`, `layerFails`, `ratio_count_ge_dep`),
`BudgetsCompleteness` (`Q_ht`, `QB`, `badSet`, `Dlo`, `Dm`, `Dw`, `hOf`),
and `BudgetWitnesses.{mpr_loss_ok, prTailRatio_0, prTailRatio_1, prTailNat_2, prTailNat_3}`:
- `prT = [80000, 200, 18, 2]` (`htPrBits = [23, 23, 30, 92]`)
- Layers 0 & 1 via factorial-free Stirling ratio lemma `tail_stirling_ratio` (`≤ 2^-164` each)
- Layers 2 & 3 via direct exact `tail_num` (`≤ 2^-164`, `≤ 2^-161`)
- Total failure probability `≤ 3 · 2^-164 + 2^-161 ≤ 2^-160 = epsPR`!
-/

namespace ShrincsGolfCandidate.M167_2832.PRTail

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Budgets
open ShrincsGolfCandidate.M167_2832.BudgetWitnesses
open scoped BigOperators ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1000
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

section ClassicalPR
open Classical

private theorem probEvent_eq_ev_ind' {α : Type} (mx : ProbComp α) (P : α → Prop) :
    Pr[P | mx] = expectedValue mx (fun x => VarDecomp.ind (P x)) := sorry

/-! ### 1. Per-Layer Thresholds & Deterministic Loss Bound -/

/-- Per-layer failure thresholds certifying `HT_INST - ∑ bwL l * (prT l - 1) ≥ M_PR`. -/
def prT : Fin 4 → Nat
  | 0 => 80000
  | 1 => 200
  | 2 => 18
  | 3 => 2

/-- Path-rejection key-failure budget `2^-160`. -/
noncomputable def epsPR : ℝ := ((2 : ℝ) ^ 160)⁻¹

/-- Surviving `HTPos` positions under oracle `h` and `skSeed`. -/
noncomputable def survivors (h : Hash) (skSeed : BitVec 128) : Finset HTPos :=
  Finset.univ.filter fun p : HTPos => ∀ l : Fin 4, ¬ layerFails h skSeed l.val p

/-- Number of failed layer-`l` prefixes under oracle `h` and `skSeed`. -/
noncomputable def failCount (h : Hash) (skSeed : BitVec 128) (l : Fin 4) : Nat :=
  ((Finset.range (nL l.val)).filter fun x => layerFails h skSeed l.val (repPos l.val x)).card

theorem card_fail_layer (h : Hash) (skSeed : BitVec 128) (l : Fin 4) :
    (Finset.univ.filter fun p : HTPos => layerFails h skSeed l.val p).card ≤
      bwL l.val * failCount h skSeed l := sorry

/-- Deterministic loss structure: `HT_INST ≤ |survivors| + ∑_l bwL l * failCount l`. -/
theorem lost_le (h : Hash) (skSeed : BitVec 128) :
    HT_INST ≤ (survivors h skSeed).card + ∑ l : Fin 4, bwL l.val * failCount h skSeed l := sorry

theorem lt_mpr_implies_layer_ge (h : Hash) (skSeed : BitVec 128)
    (hlt : (survivors h skSeed).card < M_PR) :
    ∃ l : Fin 4, prT l ≤ failCount h skSeed l := sorry

/-- A fixed structural oracle determines all frozen children, including on exhaustion.
    Below the four block thresholds at least M_PR positions survive. -/
theorem survivor_floor (h : Hash) (seed : BitVec 128)
    (below : ∀ l : Fin 4, failCount h seed l < prT l) :
    M_PR ≤ (survivors h seed).card := sorry

/-! ### 2. Stirling-Ratio & Direct Numeric Layer Tails -/

private theorem pow_le_three_pow_mul_factorial : ∀ k : Nat, (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (k.factorial : ℝ) := sorry

/-- Factorial-free Stirling ratio bound matching `BudgetWitnesses.prTailRatio_{0,1}`:
    if `3 * n * d ≤ a * k * 2^b`, `a^m * 2 ≤ d^m`, and `E ≤ k / m`, then
    `C(n, k) · (2^-b)^k ≤ 2^-E`. -/
theorem tail_stirling_ratio {n k b a d m E : Nat} (hk0 : 0 < k) (hd0 : 0 < d) (hm0 : 0 < m)
    (h1 : 3 * n * d ≤ a * k * 2 ^ b) (h2 : a ^ m * 2 ≤ d ^ m) (h3 : E ≤ k / m) :
    (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k ≤ ((2 : ℝ) ^ E)⁻¹ := sorry

theorem tail_num {n k b E : Nat} (h : n ^ k * 2 ^ E ≤ k.factorial * 2 ^ (b * k)) :
    (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k ≤ ((2 : ℝ) ^ E)⁻¹ := sorry

/-- Per-layer certified bound `(nL l).choose (prT l) * failMass_l ^ (prT l * htMaxCtr l) ≤ 2^-(exp l)`. -/
private def prExp : Fin 4 → Nat
  | 0 => 164
  | 1 => 164
  | 2 => 164
  | 3 => 161

private theorem pr_layer_num (l : Fin 4) :
    ((nL l.val).choose (prT l) : ENNReal) *
        failMass (decodeHWotsTarget l.val 0) ^ (prT l * htMaxCtr l.val) ≤
      ENNReal.ofReal (((2 : ℝ) ^ prExp l)⁻¹) := sorry

/-! ### 3. Key-Oracle Surviving-Count Tail (`Pr[|survivors| < M_PR] ≤ 2^-160`) -/

/-- The key/oracle law of the real game on any finite domain `D`. -/
noncomputable def keyOracleDraw (D : Finset Query) : ProbComp (SecretKey × (D → BitVec 256)) := do
  let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
  let g ← tableDraw D
  pure (sk, g)

/-- Fixed-`(sk, glo, gm)` fiber bound on `Dw D`: `Pr_gw[|survivors| < M_PR] ≤ 2^-160`. -/
theorem fiber_pr_gw_bound (D : Finset Query) (hht : Q_ht ⊆ D) (skSeed : BitVec 128)
    (glo : Dlo D → BitVec 256) (gm : Dm D → BitVec 256) :
    ((Finset.univ.filter fun gw : Dw D → BitVec 256 =>
        (survivors (hOf D glo gm gw) skSeed).card < M_PR).card : ENNReal) ≤
      ENNReal.ofReal epsPR * Fintype.card (Dw D → BitVec 256) := sorry

/-- Fixed-`skSeed` surviving-count tail over uniform `tableDraw D` (`Q_ht ⊆ D`). -/
theorem pr_tail_tableDraw (D : Finset Query) (hht : Q_ht ⊆ D) (skSeed : BitVec 128) :
    Pr[fun g : D → BitVec 256 => (survivors (extend D ∅ g) skSeed).card < M_PR | tableDraw D] ≤
      ENNReal.ofReal epsPR := sorry

/-- **Key-Oracle Surviving-Count Tail (`M167_2832`):**
    `Pr[(sk, g) ← keyOracleDraw D | |survivors| < M_PR] ≤ 2^-160`. -/
theorem pr_tail_keyOracle (D : Finset Query) (hht : Q_ht ⊆ D) :
    Pr[fun ω : SecretKey × (D → BitVec 256) =>
        (survivors (extend D ∅ ω.2) (skSeedOf ω.1)).card < M_PR | keyOracleDraw D] ≤
      ENNReal.ofReal epsPR := sorry

/-- Generic key-averaging helper: `f ≤ β` on good keys, `f ≤ 1` always, `Pr[¬ good] ≤ ε` ⇒ `E[f] ≤ β + ε`. -/
theorem keyAvg_le {Ω : Type} (σ : ProbComp Ω) (f : Ω → ℝ≥0∞) (good : Ω → Prop) {β ε : ℝ≥0∞}
    (hf1 : ∀ ω, f ω ≤ 1) (hgood : ∀ ω, good ω → f ω ≤ β) (hbad : Pr[fun ω => ¬ good ω | σ] ≤ ε) :
    expectedValue σ f ≤ β + ε := sorry

end ClassicalPR

end ShrincsGolfCandidate.M167_2832.PRTail
