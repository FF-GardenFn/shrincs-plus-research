import ShrincsGolf.Statements
import ShrincsGolfCandidate.M167_2832.SchemeCorrect
import ShrincsGolfCandidate.M167_2832.SchemeCounts
import ShrincsGolfCandidate.M167_2832.BudgetsPad
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# `M167_2832` Budgets Infrastructure (`BudgetsInfra.lean`)

Parameterized over `(layout : Layout) (image : Program → Riscv.Image)` via `m167Sub layout image`
so Track A has ZERO dependency on `M167_2832/Machine/`.

Provides:
- `m167Sub`, `idealProgram`, `OutputRefines`, `CompRefines`
- `OnlyQueries`, `countWith`, `countBlocks`, `roRun`, exponential moment `V`, `V_searchLoop_cont`, `V_searchLoop_crude`
- Exact decoder fail masses: `failMass_decodeHMsgTarget`, `failMass_decodeHWotsTarget`
- 2-term exponential tail `pow_one_sub_le_inv_two_pow_quad` and `ht_range_fail` (`b = [23, 23, 30, 92]`)
- Finite-table eager sampling `hashEager` and `card_fun_forall` / `ratio_fun_forall`
- Sign moment base `zSign = 2^(16 / BUDGET_SIGN)` and `zSign_le_zr`, `zSign_pow_le`
-/

namespace ShrincsGolfCandidate.M167_2832.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.BudgetWitnesses
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000

section ExpectedValueHelpers
variable {α β : Type}

@[simp] theorem ev_pure (x : α) (g : α → ENNReal) :
    expectedValue (pure x : ProbComp α) g = g x := sorry

theorem ev_bind (mx : ProbComp α) (my : α → ProbComp β) (g : β → ENNReal) :
    expectedValue (mx >>= my) g = expectedValue mx fun x => expectedValue (my x) g := sorry

@[simp] theorem ev_map (mx : ProbComp α) (f : α → β) (g : β → ENNReal) :
    expectedValue (f <$> mx) g = expectedValue mx fun x => g (f x) := sorry

theorem ev_congr {mx my : ProbComp α} (h : ∀ x, Pr[= x | mx] = Pr[= x | my])
    (g : α → ENNReal) : expectedValue mx g = expectedValue my g := sorry

end ExpectedValueHelpers

/-! ### 1. Submission Interface & Machine Refinement Contracts -/

abbrev M167Sizes : Sizes := { signature := S_BYTES }

def m167Sub (layout : Layout) (image : Program → Riscv.Image) : Submission :=
  { sizes := M167Sizes, layout := layout, image := image }

def idealProgram : (p : Program) → Input M167Sizes p → OracleComp HashSpec (Option (Output M167Sizes p))
  | .keygen, sk => keygenIdeal sk
  | .sign, (sk, msg) => signIdeal sk msg
  | .verify, (msg, pk, sig) => (fun ok => if ok then some () else none) <$> verifyIdeal pk msg sig

/-- The compiled RV64IM images return the same `Option` outputs as `idealProgram` on every oracle. -/
def OutputRefines (layout : Layout) (image : Program → Riscv.Image) : Prop :=
  ∀ (h : Hash) (p : Program) (input : Input M167Sizes p),
    (evalWithAnswerFn h ((m167Sub layout image).run p input)).output =
      evalWithAnswerFn h (idealProgram p input)

/-- The compiled RV64IM images spend the exact same compression blocks as `idealProgram`. -/
def CompRefines (layout : Layout) (image : Program → Riscv.Image) : Prop :=
  ∀ (h : Hash) (p : Program) (input : Input M167Sizes p),
    (evalWithAnswerFn h ((m167Sub layout image).run p input)).compressions =
      compBlocks h (idealProgram p input)

theorem compBlocks_map (h : Hash) {α β : Type} (f : α → β) (oa : OracleComp HashSpec α) :
    compBlocks h (f <$> oa) = compBlocks h oa := sorry

/-! ### 2. `OnlyQueries`, Block-Counting, `roRun`, and Exponential Moment `V` -/

abbrev RCache := QueryCache HashSpec

/-- Every query on every branch of `oa` satisfies predicate `P`. -/
def OnlyQueries (P : Query → Prop) {α : Type} (oa : OracleComp HashSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ next => P q ∧ ∀ u, next u) oa

@[simp] theorem onlyQueries_pure (P : Query → Prop) {α : Type} (a : α) :
    OnlyQueries P (pure a : OracleComp HashSpec α) := sorry

theorem onlyQueries_hQuery (P : Query → Prop) (q : Query) :
    OnlyQueries P (hQuery q) ↔ P q := sorry

theorem onlyQueries_bind {P : Query → Prop} {α β : Type} {oa : OracleComp HashSpec α}
    {f : α → OracleComp HashSpec β}
    (hoa : OnlyQueries P oa) (hf : ∀ a, OnlyQueries P (f a)) :
    OnlyQueries P (oa >>= f) := sorry

theorem onlyQueries_mono {P Q : Query → Prop} {α : Type} {oa : OracleComp HashSpec α}
    (hPQ : ∀ q, P q → Q q) (h : OnlyQueries P oa) : OnlyQueries Q oa := sorry

theorem evalWithAnswerFn_congr_of_onlyQueries {P : Query → Prop} {α : Type}
    {oa : OracleComp HashSpec α} (hoa : OnlyQueries P oa)
    {h1 h2 : Hash} (heq : ∀ q, P q → h1 q = h2 q) :
    evalWithAnswerFn h1 oa = evalWithAnswerFn h2 oa := sorry

/-- Query-weight accumulator on `OracleComp HashSpec`. -/
def countImpl (wt : Query → Nat) : QueryImpl HashSpec (StateT Nat (OracleComp HashSpec)) :=
  fun q => do
    modify (· + wt q)
    liftM (HashSpec.query q)

def countWith (wt : Query → Nat) {α : Type} (oa : OracleComp HashSpec α) :
    OracleComp HashSpec (α × Nat) :=
  (simulateQ (countImpl wt) oa).run 0

def countBlocks {α : Type} (oa : OracleComp HashSpec α) : OracleComp HashSpec (α × Nat) :=
  countWith Query.blocks oa

theorem countImpl_run (wt : Query → Nat) {α : Type} (oa : OracleComp HashSpec α) (n : Nat) :
    (simulateQ (countImpl wt) oa).run n = (fun p => (p.1, n + p.2)) <$> countWith wt oa := sorry

@[simp] theorem countWith_pure (wt : Query → Nat) {α : Type} (a : α) :
    countWith wt (pure a : OracleComp HashSpec α) = pure (a, 0) := sorry

theorem countWith_bind (wt : Query → Nat) {α β : Type} (oa : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) :
    countWith wt (oa >>= f) =
      countWith wt oa >>= fun p => (fun r => (r.1, p.2 + r.2)) <$> countWith wt (f p.1) := sorry

@[simp] theorem countWith_hQuery (wt : Query → Nat) (q : Query) :
    countWith wt (hQuery q) = (fun a => (a, wt q)) <$> hQuery q := sorry

@[simp] theorem fst_countWith (wt : Query → Nat) {α : Type} (oa : OracleComp HashSpec α) :
    Prod.fst <$> countWith wt oa = oa := sorry

theorem evalWithAnswerFn_countBlocks {α : Type} (h : Hash) (oa : OracleComp HashSpec α) :
    evalWithAnswerFn h (countBlocks oa) = (evalWithAnswerFn h oa, compBlocks h oa) := sorry

def roRun {α : Type} (oa : OracleComp HashSpec α) (c : RCache) : ProbComp (α × RCache) :=
  (simulateQ HashSpec.randomOracle oa).run c

@[simp] theorem roRun_pure {α : Type} (a : α) (c : RCache) :
    roRun (pure a : OracleComp HashSpec α) c = pure (a, c) := sorry

theorem roRun_bind {α β : Type} (oa : OracleComp HashSpec α) (f : α → OracleComp HashSpec β)
    (c : RCache) :
    roRun (oa >>= f) c = roRun oa c >>= fun x => roRun (f x.1) x.2 := sorry

theorem roRun_map {α β : Type} (g : α → β) (oa : OracleComp HashSpec α) (c : RCache) :
    roRun (g <$> oa) c = (fun x => (g x.1, x.2)) <$> roRun oa c := sorry

theorem roRun_hQuery (q : Query) (c : RCache) :
    roRun (hQuery q) c = (HashSpec.randomOracle q).run c := sorry

theorem mem_support_ro (q : Query) (c : RCache) (y : BitVec 256 × RCache)
    (hy : y ∈ support ((HashSpec.randomOracle q).run c)) :
    (c q = some y.1 ∧ y.2 = c) ∨ (c q = none ∧ y.2 = c.cacheQuery q y.1) := sorry

theorem mem_support_roRun_of_count {α : Type} (wt : Query → Nat) (oa : OracleComp HashSpec α)
    (c : RCache) (x : (α × Nat) × RCache) (hx : x ∈ support (roRun (countWith wt oa) c)) :
    (x.1.1, x.2) ∈ support (roRun oa c) := sorry

theorem roRun_preserves_fresh {P : Query → Prop} {α : Type} {oa : OracleComp HashSpec α}
    (hoa : OnlyQueries P oa) {q : Query} (hnot : ¬ P q) :
    ∀ (c : RCache), c q = none → ∀ x ∈ support (roRun oa c), x.2 q = none := sorry

attribute [local irreducible] OnlyQueries

theorem expectedValue_ro_fresh (q : Query) (c : RCache) (hq : c q = none)
    (g : BitVec 256 × RCache → ENNReal) :
    expectedValue ((HashSpec.randomOracle q).run c) g =
      expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun u => g (u, c.cacheQuery q u)) := sorry

theorem ev_const_mul {γ : Type} (mx : ProbComp γ) (g : γ → ENNReal) (a : ENNReal) :
    expectedValue mx (fun x => a * g x) = a * expectedValue mx g := sorry

/-- Exponential moment `E[z^(blocks spent)]` of `oa` under `randomOracle` starting at cache `c`. -/
noncomputable def V (z : ENNReal) {α : Type} (oa : OracleComp HashSpec α) (c : RCache) : ENNReal :=
  expectedValue (roRun (countBlocks oa) c) (fun x => z ^ x.1.2)

@[simp] theorem V_pure (z : ENNReal) {α : Type} (a : α) (c : RCache) :
    V z (pure a : OracleComp HashSpec α) c = 1 := sorry

theorem V_bind_eq (z : ENNReal) {α β : Type} (oa : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) (c : RCache) :
    V z (oa >>= f) c =
      expectedValue (roRun (countBlocks oa) c) (fun x => z ^ x.1.2 * V z (f x.1.1) x.2) := sorry

theorem V_bind_le (z : ENNReal) {α β : Type} (oa : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) (c : RCache) (b : ENNReal)
    (h : ∀ x ∈ support (roRun oa c), V z (f x.1) x.2 ≤ b) :
    V z (oa >>= f) c ≤ V z oa c * b := sorry

theorem V_map (z : ENNReal) {α β : Type} (g : α → β) (oa : OracleComp HashSpec α) (c : RCache) :
    V z (g <$> oa) c = V z oa c := sorry

theorem V_query (z : ENNReal) {α : Type} (q : Query) (f : BitVec 256 → OracleComp HashSpec α)
    (c : RCache) :
    V z (hQuery q >>= f) c =
      z ^ q.blocks * expectedValue ((HashSpec.randomOracle q).run c) (fun y => V z (f y.1) y.2) := sorry

theorem V_of_compBlocks_le (z : ENNReal) (hz : 1 ≤ z) {α : Type}
    (oa : OracleComp HashSpec α) (B : Nat) (hB : ∀ h : Hash, compBlocks h oa ≤ B)
    (c : RCache) : V z oa c ≤ z ^ B := sorry

/-! ### 3. Exact Decoder Fail Masses & 2-Term Exponential PR Range Certificates -/

instance decidableEqNone {β : Type} (o : Option β) : Decidable (o = none) :=
  match o with
  | none => isTrue rfl
  | some _ => isFalse (by simp)

/-- Probability that a uniform 256-bit oracle output fails `decode`. -/
noncomputable def failMass {β : Type} (decode : BitVec 256 → Option β) : ENNReal :=
  ((Finset.univ.filter fun u : BitVec 256 => decode u = none).card : ENNReal) / 2 ^ 256

theorem card_bitVec_any (w : Nat) : Fintype.card (BitVec w) = 2 ^ w := sorry

theorem failMass_eq_card_subtype {β : Type} (decode : BitVec 256 → Option β)
    [inst : Fintype {u : BitVec 256 // decode u = none}] :
    failMass decode = (@Fintype.card _ inst : ENNReal) / 2 ^ 256 := sorry

theorem failMass_eq_probEvent {β : Type} (decode : BitVec 256 → Option β) :
    failMass decode =
      Pr[fun u : BitVec 256 => decode u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := sorry

theorem card_decode_none_add_some {β : Type} (decode : BitVec 256 → Option β) :
    Fintype.card {u : BitVec 256 // decode u = none} +
      Fintype.card {u : BitVec 256 // (decode u).isSome = true} = 2 ^ 256 := sorry

/-- Reduced exact numerator of `Pr[(decodeHMsgTarget targetFn u).isSome]` over `2^174`:
    `HT_INST * 2^50 * BGS_N0 * BGS_NM^10 * BGS_NL * HMSG_MULT = 2^82 * HMSG_PASS_174`. -/
abbrev HMSG_PASS_174 : Nat := 186344290532972713410935843688803092197076992000
abbrev HMSG_DEN_174 : Nat := 2 ^ 174

theorem hmsg_pass_factor :
    HT_INST * (2 ^ 50 * BGS_N0 * BGS_NM ^ 10 * BGS_NL) * HMSG_MULT = 2 ^ 82 * HMSG_PASS_174 := sorry

theorem hmsg_pass_le : HMSG_PASS_174 ≤ HMSG_DEN_174 := sorry

theorem failMass_decodeHMsgTarget (targetFn : Nat → Nat)
    (ht : ∀ lf3 < htN 3, targetFn lf3 < HMSG_T_MSG) :
    failMass (decodeHMsgTarget targetFn) =
      ((HMSG_DEN_174 - HMSG_PASS_174 : Nat) : ENNReal) / (HMSG_DEN_174 : ENNReal) := sorry

/-- Exact accepted `H_wots` count at layer `l` over `2^144`: `K_HIT_144 * N_HTX l`. -/
def N_ACC (l : Nat) : Nat := K_HIT_144 * N_HTX l

theorem N_ACC_le (l : Nat) : N_ACC l ≤ 2 ^ 144 := sorry

theorem failMass_decodeHWotsTarget (l c : Nat) (hc : c < htCarryT l) :
    failMass (decodeHWotsTarget l c) = ((2 ^ 144 - N_ACC l : Nat) : ENNReal) / 2 ^ 144 := sorry

theorem failMass_decodeHWotsTarget_zero (l : Nat) :
    failMass (decodeHWotsTarget l 0) = ((2 ^ 144 - N_ACC l : Nat) : ENNReal) / 2 ^ 144 := sorry

theorem failMass_decodeHWotsTarget_eq_zero (l c : Nat) (hc : c < htCarryT l) :
    failMass (decodeHWotsTarget l c) = failMass (decodeHWotsTarget l 0) := sorry

/-- 2-term exponential inequality `1 - q ≤ exp(-q - q^2 / 2)` for `q ≥ 0`:
    `f(q) = (1 - q) · exp(q + q^2 / 2)` has derivative `-q^2 · exp(q + q^2 / 2) ≤ 0` and `f(0) = 1`. -/
theorem one_sub_le_exp_neg_quad {q : ℝ} (hq : 0 ≤ q) :
    1 - q ≤ Real.exp (-(q + q ^ 2 / 2)) := sorry

/-- Sharp 2-term tail bound `((A - B) / A)^N ≤ (1/2)^K` whenever
    `2 · K · 0.6931471808 · A^2 ≤ (2 · B · A + B^2) · N`. -/
theorem pow_one_sub_le_inv_two_pow_quad {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) (hA : 0 < A)
    {N K : Nat} (hNK : 2 * (K : ℝ) * 0.6931471808 * A ^ 2 ≤ (2 * B * A + B ^ 2) * N) :
    ((A - B) / A) ^ N ≤ ((1 : ℝ) / 2) ^ K := sorry

/-- Every PR counter range certifies its per-path rejection rate `2^-(htPrBits l)` (`[23, 23, 30, 92]`). -/
theorem ht_range_fail (l : Nat) (hl : l < D_LAYERS) :
    (((2 ^ 144 - N_ACC l : Nat) : ℝ) / 2 ^ 144) ^ htMaxCtr l ≤ ((1 : ℝ) / 2) ^ htPrBits l := sorry

/-! ### 4. Fresh Search Loops & Moment Bounds -/

theorem ev_ite_le (P : BitVec 256 → Prop) [DecidablePred P] (x y : ENNReal)
    (g : BitVec 256 → ENNReal) (hg : ∀ u, g u ≤ if P u then x else y) :
    expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) g ≤
      Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * x +
        Pr[fun u => ¬ P u | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * y := sorry

theorem probEvent_not_uniform (P : BitVec 256 → Prop) [DecidablePred P] :
    Pr[fun u => ¬ P u | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      1 - Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := sorry

/-- Fresh counter search followed by continuation `g`. -/
theorem V_searchLoop_cont {β γ : Type} (z S : ENNReal) (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (bound : Nat) (hblk : ∀ c, c < bound → (inputs c).blocks = 1)
    (hinj : ∀ s s', s < bound → s' < bound → inputs s = inputs s' → s = s')
    (g : Option (Nat × β) → OracleComp HashSpec γ) (Xs Xf : ENNReal) (R : RCache → Prop)
    (hR : ∀ c s u, s < bound → R c → R (c.cacheQuery (inputs s) u))
    (hgs : ∀ c ctr v u, R c → decode u = some v → V z (g (some (ctr, v))) c ≤ Xs)
    (hgf : ∀ c, R c → V z (g none) c ≤ Xf)
    (hS : z * ((1 - failMass decode) + failMass decode * S) ≤ S) :
    ∀ fuel ctr0, ctr0 + fuel ≤ bound → ∀ c, R c → (∀ s, ctr0 ≤ s → s < bound → c (inputs s) = none) →
      V z (searchLoop inputs decode fuel ctr0 >>= g) c ≤ S * Xs + (z * failMass decode) ^ fuel * Xf := sorry

/-- Possibly cached counter search followed by continuation `g`. -/
theorem V_searchLoop_crude {β γ : Type} (z : ENNReal) (hz : 1 ≤ z) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) (bound : Nat) (hblk : ∀ c, c < bound → (inputs c).blocks = 1)
    (g : Option (Nat × β) → OracleComp HashSpec γ) (X : ENNReal) (R : RCache → Prop)
    (hR : ∀ c s u, s < bound → R c → R (c.cacheQuery (inputs s) u))
    (hgs : ∀ c ctr v u, R c → decode u = some v → V z (g (some (ctr, v))) c ≤ X)
    (hgf : ∀ c, R c → V z (g none) c ≤ X) :
    ∀ fuel ctr0, ctr0 + fuel ≤ bound → ∀ c, R c →
      V z (searchLoop inputs decode fuel ctr0 >>= g) c ≤ z ^ fuel * X := sorry

/-! ### 5. Finite-Table Eager Sampling & Exact Function Counts -/

noncomputable def footprint {α : Type} (oa : OracleComp HashSpec α) : Finset Query := by
  classical
  exact OracleComp.construct (fun _ => ∅)
    (fun q _ tails => insert q (Finset.univ.biUnion tails)) oa

section
attribute [local irreducible] footprint

theorem footprint_head_mem {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α) :
    q ∈ footprint (hQuery q >>= k) := sorry

end

theorem footprint_tail_sub {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α)
    (u : BitVec 256) : footprint (k u) ⊆ footprint (hQuery q >>= k) := sorry

theorem eval_eq_of_footprint {α : Type} (p : OracleComp HashSpec α) (h h' : Hash)
    (agree : ∀ q ∈ footprint p, h q = h' q) : evalWithAnswerFn h p = evalWithAnswerFn h' p := sorry

noncomputable def extend (D : Finset Query) (c : RCache) (g : D → BitVec 256) : Hash :=
  fun r => (c r).getD (if h : r ∈ D then g ⟨r, h⟩ else 0)

theorem extend_update (D : Finset Query) (c : RCache) (g : D → BitVec 256)
    (q : Query) (hq : q ∈ D) (hc : c q = none) (v : BitVec 256) :
    extend D (c.cacheQuery q v) g = extend D c (Function.update g ⟨q, hq⟩ v) := sorry

@[instance_reducible]
noncomputable def tableSampler (D : Finset Query) : SampleableType (D → BitVec 256) := by
  classical exact inferInstance

noncomputable def tableDraw (D : Finset Query) : ProbComp (D → BitVec 256) :=
  @uniformSample _ (tableSampler D)

theorem absorb {D : Type} [Fintype D] [DecidableEq D] [SampleableType (D → BitVec 256)]
    {α : Type} (q : D) (f : (D → BitVec 256) → ProbComp α) :
    𝒮[do let v ← $ᵗ BitVec 256; let g ← $ᵗ (D → BitVec 256); f (Function.update g q v)] =
      𝒮[($ᵗ (D → BitVec 256)) >>= f] := sorry

attribute [local irreducible] footprint tableDraw extend

theorem hashEager {α : Type} (oa : OracleComp HashSpec α) (D : Finset Query)
    (hsub : footprint oa ⊆ D) (c : RCache) :
    𝒮[(simulateQ HashSpec.randomOracle oa).run' c] =
      𝒮[do let g ← tableDraw D; pure (evalWithAnswerFn (extend D c g) oa)] := sorry

theorem withRandomOracle_ext {α : Type} (p q : OracleComp HashSpec α)
    (heq : ∀ h : Hash, evalWithAnswerFn h p = evalWithAnswerFn h q) :
    𝒮[withRandomOracle p] = 𝒮[withRandomOracle q] := sorry

theorem expectedValue_withRandomOracle_congr {α : Type} (p q : OracleComp HashSpec α)
    (heq : ∀ h : Hash, evalWithAnswerFn h p = evalWithAnswerFn h q) (g : α → ENNReal) :
    expectedValue (withRandomOracle p) g = expectedValue (withRandomOracle q) g := sorry

theorem card_fun_forall {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (Bad : BitVec 256 → Prop) [DecidablePred Bad] :
    Fintype.card {g : α → BitVec 256 // ∀ x ∈ S, Bad (g x)} =
      (Fintype.card {u : BitVec 256 // Bad u}) ^ S.card * (2 ^ 256) ^ (Fintype.card α - S.card) := sorry

theorem ratio_fun_forall {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (Bad : BitVec 256 → Prop) [DecidablePred Bad] :
    (Fintype.card {g : α → BitVec 256 // ∀ x ∈ S, Bad (g x)} : ENNReal) /
        (Fintype.card (α → BitVec 256) : ENNReal) =
      ((Fintype.card {u : BitVec 256 // Bad u} : ENNReal) / 2 ^ 256) ^ S.card := sorry

/-! ### 6. Sign Moment Base `zSign = 2^(16 / BUDGET_SIGN)` & Rational Power Bounds -/

noncomputable def zSign : ENNReal :=
  (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN)

theorem one_le_zSign : 1 ≤ zSign := sorry

theorem zSign_eq_ofReal : zSign = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN)) := sorry

noncomputable def zrR : ℝ := (ZR_NUM : ℝ) / (ZR_DEN : ℝ)

theorem zrR_nonneg : 0 ≤ zrR := sorry

/-- `zSign = 2^(16 / 3744996) ≤ ZR_NUM / ZR_DEN` via `exp(x) ≤ 1 + x + x^2` for `0 ≤ x ≤ 1`. -/
theorem zSign_le_zr : zSign ≤ ENNReal.ofReal zrR := sorry

theorem zSign_pow_le (n ip fa : Nat) (sn sd : Nat) (hsd : 0 < sd)
    (hexp : 16 * n * 1024 ≤ (1024 * ip + fa) * BUDGET_SIGN)
    (hroot : 2 ^ fa * sd ^ 1024 ≤ sn ^ 1024) :
    zSign ^ n ≤ ENNReal.ofReal (((sn : ℝ) / (sd : ℝ)) * 2 ^ ip) := sorry

theorem expectedValue_eager {α : Type} (oa : OracleComp HashSpec α)
    (D : Finset Query) (hd : footprint oa ⊆ D) (f : α → ENNReal) :
    expectedValue (withRandomOracle oa) f =
      expectedValue (tableDraw D) (fun g => f (evalWithAnswerFn (extend D ∅ g) oa)) := sorry

theorem expectedValue_withRandomOracle_le {α β : Type} (oa : OracleComp HashSpec α)
    (ob : OracleComp HashSpec β) (f : α → ENNReal) (g : β → ENNReal)
    (h : ∀ H : Hash, f (evalWithAnswerFn H oa) ≤ g (evalWithAnswerFn H ob)) :
    expectedValue (withRandomOracle oa) f ≤ expectedValue (withRandomOracle ob) g := sorry

end ShrincsGolfCandidate.M167_2832.Budgets
