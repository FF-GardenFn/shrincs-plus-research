-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolf.Statements
import ShrincsGolfCandidate.M167_2832.SchemeCorrect
import ShrincsGolfCandidate.M167_2832.SchemeCounts
import ShrincsGolfCandidate.M167_2832.BudgetWitnesses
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
    expectedValue (pure x : ProbComp α) g = g x := by
  let _ : DecidableEq α := Classical.decEq α
  simp [expectedValue_def]

theorem ev_bind (mx : ProbComp α) (my : α → ProbComp β) (g : β → ENNReal) :
    expectedValue (mx >>= my) g = expectedValue mx fun x => expectedValue (my x) g := by
  simp only [expectedValue_def, probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

@[simp] theorem ev_map (mx : ProbComp α) (f : α → β) (g : β → ENNReal) :
    expectedValue (f <$> mx) g = expectedValue mx fun x => g (f x) := by
  simp only [map_eq_bind_pure_comp, ev_bind, Function.comp_apply, ev_pure]

theorem ev_congr {mx my : ProbComp α} (h : ∀ x, Pr[= x | mx] = Pr[= x | my])
    (g : α → ENNReal) : expectedValue mx g = expectedValue my g :=
  tsum_congr fun x => by rw [h x]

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
    compBlocks h (f <$> oa) = compBlocks h oa := by
  rw [map_eq_bind_pure_comp, compBlocks_bind]
  simp

/-! ### 2. `OnlyQueries`, Block-Counting, `roRun`, and Exponential Moment `V` -/

abbrev RCache := QueryCache HashSpec

/-- Every query on every branch of `oa` satisfies predicate `P`. -/
def OnlyQueries (P : Query → Prop) {α : Type} (oa : OracleComp HashSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ next => P q ∧ ∀ u, next u) oa

@[simp] theorem onlyQueries_pure (P : Query → Prop) {α : Type} (a : α) :
    OnlyQueries P (pure a : OracleComp HashSpec α) := trivial

theorem onlyQueries_hQuery (P : Query → Prop) (q : Query) :
    OnlyQueries P (hQuery q) ↔ P q := by
  change (P q ∧ ∀ _ : BitVec 256, True) ↔ P q
  simp

theorem onlyQueries_bind {P : Query → Prop} {α β : Type} {oa : OracleComp HashSpec α}
    {f : α → OracleComp HashSpec β}
    (hoa : OnlyQueries P oa) (hf : ∀ a, OnlyQueries P (f a)) :
    OnlyQueries P (oa >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using hf a
  | query_bind q k ih =>
    rw [bind_assoc]
    exact ⟨hoa.1, fun u => ih u (hoa.2 u)⟩

theorem onlyQueries_mono {P Q : Query → Prop} {α : Type} {oa : OracleComp HashSpec α}
    (hPQ : ∀ q, P q → Q q) (h : OnlyQueries P oa) : OnlyQueries Q oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q k ih => exact ⟨hPQ q h.1, fun u => ih u (h.2 u)⟩

theorem evalWithAnswerFn_congr_of_onlyQueries {P : Query → Prop} {α : Type}
    {oa : OracleComp HashSpec α} (hoa : OnlyQueries P oa)
    {h1 h2 : Hash} (heq : ∀ q, P q → h1 q = h2 q) :
    evalWithAnswerFn h1 oa = evalWithAnswerFn h2 oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change evalWithAnswerFn h1 (k (h1 q)) = evalWithAnswerFn h2 (k (h2 q))
    rw [heq q hoa.1]
    exact ih (h2 q) (hoa.2 (h2 q))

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
    (simulateQ (countImpl wt) oa).run n = (fun p => (p.1, n + p.2)) <$> countWith wt oa := by
  unfold countWith
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind q f ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, countImpl,
      StateT.run_modify, pure_bind, map_bind]
    have hl : ∀ s, (liftM (OracleSpec.query q) : StateT Nat (OracleComp HashSpec) _).run s =
        (fun a => (a, s)) <$> (liftM (OracleSpec.query q) : OracleComp HashSpec _) := fun _ => rfl
    simp only [hl, bind_map_left, ih _ (n + wt q), ih _ (0 + wt q), Functor.map_map]
    congr 1; funext a; congr 1; funext p
    simp only [Prod.mk.injEq, true_and]; omega

@[simp] theorem countWith_pure (wt : Query → Nat) {α : Type} (a : α) :
    countWith wt (pure a : OracleComp HashSpec α) = pure (a, 0) := rfl

theorem countWith_bind (wt : Query → Nat) {α β : Type} (oa : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) :
    countWith wt (oa >>= f) =
      countWith wt oa >>= fun p => (fun r => (r.1, p.2 + r.2)) <$> countWith wt (f p.1) := by
  conv_lhs => unfold countWith
  rw [simulateQ_bind, StateT.run_bind]
  exact congrArg _ (funext fun p => countImpl_run wt (f p.1) p.2)

@[simp] theorem countWith_hQuery (wt : Query → Nat) (q : Query) :
    countWith wt (hQuery q) = (fun a => (a, wt q)) <$> hQuery q := by
  unfold countWith hQuery
  rw [simulateQ_spec_query]
  simp only [countImpl, StateT.run_bind, StateT.run_modify, pure_bind, Nat.zero_add]
  rfl

@[simp] theorem fst_countWith (wt : Query → Nat) {α : Type} (oa : OracleComp HashSpec α) :
    Prod.fst <$> countWith wt oa = oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q f ih =>
    change Prod.fst <$> countWith wt (hQuery q >>= f) = hQuery q >>= f
    rw [countWith_bind, countWith_hQuery]
    simp only [map_bind, bind_map_left, Functor.map_map]
    congr 1; funext a
    exact ih a

theorem evalWithAnswerFn_countBlocks {α : Type} (h : Hash) (oa : OracleComp HashSpec α) :
    evalWithAnswerFn h (countBlocks oa) = (evalWithAnswerFn h oa, compBlocks h oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q f ih =>
    change evalWithAnswerFn h (countBlocks (hQuery q >>= f)) =
      (evalWithAnswerFn h (hQuery q >>= f), compBlocks h (hQuery q >>= f))
    unfold countBlocks at *
    rw [countWith_bind, countWith_hQuery]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map, evalWithAnswerFn_hQuery,
      ih (h q), compBlocks_bind, compBlocks_hQuery]

def roRun {α : Type} (oa : OracleComp HashSpec α) (c : RCache) : ProbComp (α × RCache) :=
  (simulateQ HashSpec.randomOracle oa).run c

@[simp] theorem roRun_pure {α : Type} (a : α) (c : RCache) :
    roRun (pure a : OracleComp HashSpec α) c = pure (a, c) := by
  simp [roRun]

theorem roRun_bind {α β : Type} (oa : OracleComp HashSpec α) (f : α → OracleComp HashSpec β)
    (c : RCache) :
    roRun (oa >>= f) c = roRun oa c >>= fun x => roRun (f x.1) x.2 := by
  simp only [roRun, simulateQ_bind, StateT.run_bind]

theorem roRun_map {α β : Type} (g : α → β) (oa : OracleComp HashSpec α) (c : RCache) :
    roRun (g <$> oa) c = (fun x => (g x.1, x.2)) <$> roRun oa c := by
  simp only [roRun, simulateQ_map, StateT.run_map]

theorem roRun_hQuery (q : Query) (c : RCache) :
    roRun (hQuery q) c = (HashSpec.randomOracle q).run c := by
  simp [roRun, hQuery]

theorem mem_support_ro (q : Query) (c : RCache) (y : BitVec 256 × RCache)
    (hy : y ∈ support ((HashSpec.randomOracle q).run c)) :
    (c q = some y.1 ∧ y.2 = c) ∨ (c q = none ∧ y.2 = c.cacheQuery q y.1) := by
  rw [randomOracle.run_eq] at hy
  cases hq : c q with
  | some u =>
    rw [hq] at hy
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact Or.inl ⟨rfl, rfl⟩
  | none =>
    rw [hq] at hy
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at hy
    obtain ⟨u, _, rfl⟩ := hy
    exact Or.inr ⟨rfl, rfl⟩

theorem mem_support_roRun_of_count {α : Type} (wt : Query → Nat) (oa : OracleComp HashSpec α)
    (c : RCache) (x : (α × Nat) × RCache) (hx : x ∈ support (roRun (countWith wt oa) c)) :
    (x.1.1, x.2) ∈ support (roRun oa c) := by
  have h : roRun oa c = (fun p => (p.1.1, p.2)) <$> roRun (countWith wt oa) c := by
    conv_lhs => rw [← fst_countWith wt oa]
    rw [roRun_map]
  rw [h, support_map]
  exact ⟨x, hx, rfl⟩

theorem roRun_preserves_fresh {P : Query → Prop} {α : Type} {oa : OracleComp HashSpec α}
    (hoa : OnlyQueries P oa) {q : Query} (hnot : ¬ P q) :
    ∀ (c : RCache), c q = none → ∀ x ∈ support (roRun oa c), x.2 q = none := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro c hc x hx
    rw [roRun_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact hc
  | query_bind q0 k ih =>
    intro c hc x hx
    change x ∈ support (roRun (hQuery q0 >>= k) c) at hx
    rw [roRun_bind, support_bind] at hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨y, hy, hx'⟩ := hx
    rw [roRun_hQuery] at hy
    refine ih y.1 (hoa.2 y.1) y.2 ?_ x hx'
    rcases mem_support_ro q0 c y hy with ⟨_, h2⟩ | ⟨_, h2⟩
    · rw [h2]; exact hc
    · rw [h2, QueryCache.cacheQuery_of_ne]
      · exact hc
      · intro heq; subst heq; exact hnot hoa.1

attribute [local irreducible] OnlyQueries

theorem expectedValue_ro_fresh (q : Query) (c : RCache) (hq : c q = none)
    (g : BitVec 256 × RCache → ENNReal) :
    expectedValue ((HashSpec.randomOracle q).run c) g =
      expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun u => g (u, c.cacheQuery q u)) := by
  rw [randomOracle.run_eq, hq]
  simp only
  rw [ev_bind]
  simp

theorem ev_const_mul {γ : Type} (mx : ProbComp γ) (g : γ → ENNReal) (a : ENNReal) :
    expectedValue mx (fun x => a * g x) = a * expectedValue mx g := by
  simp only [mul_comm a]
  exact expectedValue_mul_const mx g a

/-- Exponential moment `E[z^(blocks spent)]` of `oa` under `randomOracle` starting at cache `c`. -/
noncomputable def V (z : ENNReal) {α : Type} (oa : OracleComp HashSpec α) (c : RCache) : ENNReal :=
  expectedValue (roRun (countBlocks oa) c) (fun x => z ^ x.1.2)

@[simp] theorem V_pure (z : ENNReal) {α : Type} (a : α) (c : RCache) :
    V z (pure a : OracleComp HashSpec α) c = 1 := by
  simp [V, countBlocks]

theorem V_bind_eq (z : ENNReal) {α β : Type} (oa : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) (c : RCache) :
    V z (oa >>= f) c =
      expectedValue (roRun (countBlocks oa) c) (fun x => z ^ x.1.2 * V z (f x.1.1) x.2) := by
  unfold V countBlocks
  rw [countWith_bind, roRun_bind, ev_bind]
  congr 1; funext x
  rw [roRun_map, ev_map]
  simp only [pow_add]
  exact ev_const_mul _ _ _

theorem V_bind_le (z : ENNReal) {α β : Type} (oa : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) (c : RCache) (b : ENNReal)
    (h : ∀ x ∈ support (roRun oa c), V z (f x.1) x.2 ≤ b) :
    V z (oa >>= f) c ≤ V z oa c * b := by
  rw [V_bind_eq]
  unfold V
  rw [← expectedValue_mul_const]
  refine expectedValue_mono_of_support fun x hx => ?_
  exact mul_le_mul' le_rfl (h (x.1.1, x.2) (mem_support_roRun_of_count _ oa c x hx))

theorem V_map (z : ENNReal) {α β : Type} (g : α → β) (oa : OracleComp HashSpec α) (c : RCache) :
    V z (g <$> oa) c = V z oa c := by
  rw [map_eq_bind_pure_comp, V_bind_eq, V]
  simp

theorem V_query (z : ENNReal) {α : Type} (q : Query) (f : BitVec 256 → OracleComp HashSpec α)
    (c : RCache) :
    V z (hQuery q >>= f) c =
      z ^ q.blocks * expectedValue ((HashSpec.randomOracle q).run c) (fun y => V z (f y.1) y.2) := by
  rw [V_bind_eq]
  unfold countBlocks
  rw [countWith_hQuery, roRun_map, ev_map, roRun_hQuery]
  exact ev_const_mul ((HashSpec.randomOracle q).run c) (fun y => V z (f y.1) y.2) (z ^ q.blocks)

theorem V_of_compBlocks_le (z : ENNReal) (hz : 1 ≤ z) {α : Type}
    (oa : OracleComp HashSpec α) (B : Nat) (hB : ∀ h : Hash, compBlocks h oa ≤ B)
    (c : RCache) : V z oa c ≤ z ^ B := by
  unfold V
  apply expectedValue_le_of_support
  intro x hx
  have hmem : ∃ cache', (x.1, cache') ∈ support ((simulateQ HashSpec.randomOracle (countBlocks oa)).run c) :=
    ⟨x.2, hx⟩
  obtain ⟨h, _, hh⟩ := (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support (countBlocks oa) c x.1).mpr hmem
  have hle : x.1.2 ≤ B := by
    rw [← hh, evalWithAnswerFn_countBlocks]
    exact hB h
  exact pow_le_pow_right₀ hz hle

/-! ### 3. Exact Decoder Fail Masses & 2-Term Exponential PR Range Certificates -/

instance decidableEqNone {β : Type} (o : Option β) : Decidable (o = none) :=
  match o with
  | none => isTrue rfl
  | some _ => isFalse (by simp)

/-- Probability that a uniform 256-bit oracle output fails `decode`. -/
noncomputable def failMass {β : Type} (decode : BitVec 256 → Option β) : ENNReal :=
  ((Finset.univ.filter fun u : BitVec 256 => decode u = none).card : ENNReal) / 2 ^ 256

theorem card_bitVec_any (w : Nat) : Fintype.card (BitVec w) = 2 ^ w := Fintype.card_bitVec w

theorem failMass_eq_card_subtype {β : Type} (decode : BitVec 256 → Option β)
    [inst : Fintype {u : BitVec 256 // decode u = none}] :
    failMass decode = (@Fintype.card _ inst : ENNReal) / 2 ^ 256 := by
  have h : (Finset.univ.filter fun u : BitVec 256 => decode u = none).card =
      @Fintype.card _ inst := by
    rw [← Fintype.card_subtype]
  unfold failMass
  rw [h]

theorem failMass_eq_probEvent {β : Type} (decode : BitVec 256 → Option β) :
    failMass decode =
      Pr[fun u : BitVec 256 => decode u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  rw [probEvent_uniformSample, card_bitVec_any, failMass, Nat.cast_pow, Nat.cast_ofNat]

theorem card_decode_none_add_some {β : Type} (decode : BitVec 256 → Option β) :
    Fintype.card {u : BitVec 256 // decode u = none} +
      Fintype.card {u : BitVec 256 // (decode u).isSome = true} = 2 ^ 256 := by
  let e : BitVec 256 ≃ {u : BitVec 256 // decode u = none} ⊕
      {u : BitVec 256 // (decode u).isSome = true} := {
    toFun := fun u =>
      if h : decode u = none then Sum.inl ⟨u, h⟩
      else Sum.inr ⟨u, Option.isSome_iff_ne_none.mpr h⟩
    invFun := fun s => match s with | Sum.inl x => x.1 | Sum.inr x => x.1
    left_inv := fun u => by dsimp only; split_ifs <;> rfl
    right_inv := fun s => by
      cases s with
      | inl x => simp [x.2]
      | inr x =>
        have hne : decode x.1 ≠ none := Option.isSome_iff_ne_none.mp x.2
        simp [hne]
  }
  have hcard := Fintype.card_congr e
  rw [card_bitVec_any, Fintype.card_sum] at hcard
  exact hcard.symm

/-- Reduced exact numerator of `Pr[(decodeHMsgTarget targetFn u).isSome]` over `2^174`:
    `HT_INST * 2^50 * BGS_N0 * BGS_NM^10 * BGS_NL * HMSG_MULT = 2^82 * HMSG_PASS_174`. -/
abbrev HMSG_PASS_174 : Nat := 186344290532972713410935843688803092197076992000
abbrev HMSG_DEN_174 : Nat := 2 ^ 174

theorem hmsg_pass_factor :
    HT_INST * (2 ^ 50 * BGS_N0 * BGS_NM ^ 10 * BGS_NL) * HMSG_MULT = 2 ^ 82 * HMSG_PASS_174 := by
  decide +kernel

theorem hmsg_pass_le : HMSG_PASS_174 ≤ HMSG_DEN_174 := by decide +kernel

theorem failMass_decodeHMsgTarget (targetFn : Nat → Nat)
    (ht : ∀ lf3 < htN 3, targetFn lf3 < HMSG_T_MSG) :
    failMass (decodeHMsgTarget targetFn) =
      ((HMSG_DEN_174 - HMSG_PASS_174 : Nat) : ENNReal) / (HMSG_DEN_174 : ENNReal) := by
  have hcard : Fintype.card {u : BitVec 256 // decodeHMsgTarget targetFn u = none} =
      (HMSG_DEN_174 - HMSG_PASS_174) * 2 ^ 82 := by
    have hadd := card_decode_none_add_some (decodeHMsgTarget targetFn)
    have hsome : Fintype.card {u : BitVec 256 // (decodeHMsgTarget targetFn u).isSome = true} =
        2 ^ 82 * HMSG_PASS_174 := by
      have h0 := card_decodeHMsgTarget_some targetFn ht
      rw [← Fintype.card_subtype] at h0
      exact (Fintype.card_congr (Equiv.refl _)).trans (h0.trans hmsg_pass_factor)
    rw [hsome] at hadd
    have hmul : (HMSG_DEN_174 - HMSG_PASS_174) * 2 ^ 82 + 2 ^ 82 * HMSG_PASS_174 = 2 ^ 256 := by
      rw [Nat.mul_comm (2 ^ 82) HMSG_PASS_174, ← Nat.add_mul, Nat.sub_add_cancel hmsg_pass_le]
      decide +kernel
    exact Nat.add_right_cancel (hadd.trans hmul.symm)
  rw [failMass_eq_card_subtype, hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ENNReal) ^ 256 = (HMSG_DEN_174 : ENNReal) * (2 : ENNReal) ^ 82 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  rw [h2, ENNReal.mul_div_mul_right _ _ (ENNReal.pow_ne_zero (by norm_num) _)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

/-- Exact accepted `H_wots` count at layer `l` over `2^144`: `K_HIT_144 * N_HTX l`. -/
def N_ACC (l : Nat) : Nat := K_HIT_144 * N_HTX l

theorem N_ACC_le (l : Nat) : N_ACC l ≤ 2 ^ 144 := by
  rcases l with _ | _ | _ | k <;> simp only [N_ACC, N_HTX] <;> decide +kernel

theorem failMass_decodeHWotsTarget (l c : Nat) (hc : c < htCarryT l) :
    failMass (decodeHWotsTarget l c) = ((2 ^ 144 - N_ACC l : Nat) : ENNReal) / 2 ^ 144 := by
  have hcard : Fintype.card {u : BitVec 256 // decodeHWotsTarget l c u = none} =
      (2 ^ 144 - N_ACC l) * 2 ^ 112 := by
    have hadd := card_decode_none_add_some (decodeHWotsTarget l c)
    have hsome : Fintype.card {u : BitVec 256 // (decodeHWotsTarget l c u).isSome = true} =
        N_ACC l * 2 ^ 112 := by
      have h0 := card_decodeHWotsTarget_some l c hc
      rw [← Fintype.card_subtype] at h0
      exact (Fintype.card_congr (Equiv.refl _)).trans h0
    rw [hsome] at hadd
    have hle : N_ACC l ≤ 2 ^ 144 := N_ACC_le l
    have hmul : (2 ^ 144 - N_ACC l) * 2 ^ 112 + N_ACC l * 2 ^ 112 = 2 ^ 256 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hle, ← pow_add]
    exact Nat.add_right_cancel (hadd.trans hmul.symm)
  rw [failMass_eq_card_subtype, hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ENNReal) ^ 256 = (2 : ENNReal) ^ 144 * (2 : ENNReal) ^ 112 := by
    rw [← pow_add]
  rw [h2, ENNReal.mul_div_mul_right _ _ (ENNReal.pow_ne_zero (by norm_num) _)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

theorem failMass_decodeHWotsTarget_zero (l : Nat) :
    failMass (decodeHWotsTarget l 0) = ((2 ^ 144 - N_ACC l : Nat) : ENNReal) / 2 ^ 144 :=
  failMass_decodeHWotsTarget l 0 (htCarryT_pos l)

theorem failMass_decodeHWotsTarget_eq_zero (l c : Nat) (hc : c < htCarryT l) :
    failMass (decodeHWotsTarget l c) = failMass (decodeHWotsTarget l 0) := by
  rw [failMass_decodeHWotsTarget l c hc, failMass_decodeHWotsTarget_zero l]

/-- 2-term exponential inequality `1 - q ≤ exp(-q - q^2 / 2)` for `q ≥ 0`:
    `f(q) = (1 - q) · exp(q + q^2 / 2)` has derivative `-q^2 · exp(q + q^2 / 2) ≤ 0` and `f(0) = 1`. -/
theorem one_sub_le_exp_neg_quad {q : ℝ} (hq : 0 ≤ q) :
    1 - q ≤ Real.exp (-(q + q ^ 2 / 2)) := by
  let f : ℝ → ℝ := fun x => (1 - x) * Real.exp (x + x ^ 2 / 2)
  have hderiv : ∀ x : ℝ, HasDerivAt f (-(x ^ 2) * Real.exp (x + x ^ 2 / 2)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun t : ℝ => t + t ^ 2 / 2) (1 + ((2 : ℕ) * x ^ (2 - 1)) / 2) x :=
      (hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2)
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (t + t ^ 2 / 2))
        (Real.exp (x + x ^ 2 / 2) * (1 + x)) x := by
      convert h2.exp using 1
      norm_num
    have hm : HasDerivAt f ((0 - 1) * Real.exp (x + x ^ 2 / 2) +
        (1 - x) * (Real.exp (x + x ^ 2 / 2) * (1 + x))) x := h1.mul h3
    convert hm using 1; ring
  have hanti : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun x => (hderiv x).differentiableAt.continuousAt).continuousOn
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hderiv x).deriv]
      have hexp : 0 ≤ Real.exp (x + x ^ 2 / 2) := (Real.exp_pos _).le
      nlinarith [sq_nonneg x]
  have hle : f q ≤ f 0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hq) hq
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(q + q ^ 2 / 2))).le
  simp only [f, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

/-- Sharp 2-term tail bound `((A - B) / A)^N ≤ (1/2)^K` whenever
    `2 · K · 0.6931471808 · A^2 ≤ (2 · B · A + B^2) · N`. -/
theorem pow_one_sub_le_inv_two_pow_quad {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) (hA : 0 < A)
    {N K : Nat} (hNK : 2 * (K : ℝ) * 0.6931471808 * A ^ 2 ≤ (2 * B * A + B ^ 2) * N) :
    ((A - B) / A) ^ N ≤ ((1 : ℝ) / 2) ^ K := by
  set q := B / A with hqdef
  have hq0 : 0 ≤ q := div_nonneg hB hA.le
  have hq1 : q ≤ 1 := (div_le_one hA).mpr hBA
  have heq : (A - B) / A = 1 - q := by rw [hqdef]; field_simp
  rw [heq]
  have h1 : 1 - q ≤ Real.exp (-(q + q ^ 2 / 2)) := one_sub_le_exp_neg_quad hq0
  have h2 : (1 - q) ^ N ≤ Real.exp (-(q + q ^ 2 / 2)) ^ N := pow_le_pow_left₀ (by linarith) h1 N
  have h3 : Real.exp (-(q + q ^ 2 / 2)) ^ N = Real.exp (-((q + q ^ 2 / 2) * N)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hqN : (K : ℝ) * 0.6931471808 ≤ (q + q ^ 2 / 2) * N := by
    have hA2 : (0 : ℝ) < 2 * A ^ 2 := by positivity
    rw [hqdef]
    have hident : (B / A + (B / A) ^ 2 / 2) * N = ((2 * B * A + B ^ 2) * N) / (2 * A ^ 2) := by
      field_simp
    rw [hident, le_div_iff₀ hA2]
    linarith
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h4 : Real.exp (-((q + q ^ 2 / 2) * N)) ≤ Real.exp (-((K : ℝ) * Real.log 2)) := by
    apply Real.exp_le_exp.mpr
    have : (K : ℝ) * Real.log 2 ≤ (K : ℝ) * 0.6931471808 :=
      mul_le_mul_of_nonneg_left hlog.le (Nat.cast_nonneg K)
    linarith
  have h5 : Real.exp (-((K : ℝ) * Real.log 2)) = ((1 : ℝ) / 2) ^ K := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]
  exact h2.trans (h3.le.trans (h4.trans h5.le))

/-- Every PR counter range certifies its per-path rejection rate `2^-(htPrBits l)` (`[23, 23, 30, 92]`). -/
theorem ht_range_fail (l : Nat) (hl : l < D_LAYERS) :
    (((2 ^ 144 - N_ACC l : Nat) : ℝ) / 2 ^ 144) ^ htMaxCtr l ≤ ((1 : ℝ) / 2) ^ htPrBits l := by
  have hle := N_ACC_le l
  have hA : (0 : ℝ) < 2 ^ 144 := by positivity
  have hcast : ((2 ^ 144 - N_ACC l : Nat) : ℝ) = (2 : ℝ) ^ 144 - (N_ACC l : ℝ) := by
    rw [Nat.cast_sub hle]; push_cast; ring
  rw [hcast]
  apply pow_one_sub_le_inv_two_pow_quad (by positivity) (by exact_mod_cast hle) hA
  have hnat : 2 * htPrBits l * 6931471808 * (2 ^ 144) ^ 2 ≤
      (2 * N_ACC l * 2 ^ 144 + N_ACC l ^ 2) * htMaxCtr l * 10000000000 := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide +kernel
  have hR : ((2 * htPrBits l * 6931471808 * (2 ^ 144) ^ 2 : Nat) : ℝ) ≤
      (((2 * N_ACC l * 2 ^ 144 + N_ACC l ^ 2) * htMaxCtr l * 10000000000 : Nat) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hR
  linarith

/-! ### 4. Fresh Search Loops & Moment Bounds -/

theorem ev_ite_le (P : BitVec 256 → Prop) [DecidablePred P] (x y : ENNReal)
    (g : BitVec 256 → ENNReal) (hg : ∀ u, g u ≤ if P u then x else y) :
    expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) g ≤
      Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * x +
        Pr[fun u => ¬ P u | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * y := by
  calc expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) g
      ≤ expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256))
          (fun u => (if P u then 1 else 0) * x + (if ¬ P u then 1 else 0) * y) :=
        expectedValue_mono _ fun u => (hg u).trans (by by_cases h : P u <;> simp [h])
    _ = _ := by
        rw [expectedValue_add, expectedValue_mul_const, expectedValue_mul_const,
          expectedValue_ite_one, expectedValue_ite_one]

theorem probEvent_not_uniform (P : BitVec 256 → Prop) [DecidablePred P] :
    Pr[fun u => ¬ P u | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      1 - Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  have hc := probEvent_compl ($ᵗ BitVec 256 : ProbComp (BitVec 256)) P
  have hfail : Pr[⊥ | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = 0 := by simp
  rw [hfail, tsub_zero] at hc
  exact ENNReal.eq_sub_of_add_eq probEvent_ne_top ((add_comm _ _).trans hc)

/-- The successful part of a capped fresh WOTS scan; the exhausted part is (zf)^n. -/
noncomputable def freshSuccess (z f : ENNReal) (n : Nat) : ENNReal :=
  z * (1-f) * ∑ i ∈ Finset.range n, (z*f)^i

private theorem freshSuccess_succ (z f : ENNReal) (n : Nat) :
    freshSuccess z f (n+1) = z*((1-f) + f*freshSuccess z f n) := by
  unfold freshSuccess
  rw [Finset.sum_range_succ']
  simp only [pow_succ', pow_zero, ← Finset.mul_sum]
  ring

/-- In real notation the finite successful price is wz(1-h^K)/(1-h), h=(1-w)z. -/
theorem freshSuccess_sum_real (w z : ℝ) (n : Nat) (hd : (1-w)*z ≠ 1) :
    w*z*(∑ i ∈ Finset.range n, ((1-w)*z)^i) = w*z*(1-((1-w)*z)^n)/(1-(1-w)*z) := by
  have h : 1-(1-w)*z ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
  apply (eq_div_iff h).2
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linear_combination ih

/-- Fresh counter search with both stopped branches, before rounding either price. -/
theorem V_searchLoop_cont_finite {β γ : Type} (z : ENNReal) (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (bound : Nat) (hblk : ∀ c, c < bound → (inputs c).blocks = 1)
    (hinj : ∀ s s', s < bound → s' < bound → inputs s = inputs s' → s = s')
    (g : Option (Nat × β) → OracleComp HashSpec γ) (Xs Xf : ENNReal) (R : RCache → Prop)
    (hR : ∀ c s u, s < bound → R c → R (c.cacheQuery (inputs s) u))
    (hgs : ∀ c ctr v u, R c → decode u = some v → V z (g (some (ctr, v))) c ≤ Xs)
    (hgf : ∀ c, R c → V z (g none) c ≤ Xf) :
    ∀ fuel ctr0, ctr0 + fuel ≤ bound → ∀ c, R c → (∀ s, ctr0 ≤ s → s < bound → c (inputs s) = none) →
      V z (searchLoop inputs decode fuel ctr0 >>= g) c ≤
        freshSuccess z (failMass decode) fuel * Xs + (z * failMass decode) ^ fuel * Xf := by
  intro fuel
  induction fuel with
  | zero =>
    intro ctr0 _ c hRc _
    simpa [searchLoop, freshSuccess] using hgf c hRc
  | succ fuel ih =>
    intro ctr0 hb c hRc hfresh
    unfold searchLoop
    rw [bind_assoc, V_query, hblk ctr0 (by omega),
      expectedValue_ro_fresh _ _ (hfresh ctr0 le_rfl (by omega))]
    let S := freshSuccess z (failMass decode) fuel
    have hstep := ev_ite_le (fun u => decode u = none) (S * Xs + (z * failMass decode) ^ fuel * Xf) Xs
      (fun u => V z ((match decode u with
          | some v => pure (some (ctr0, v))
          | none => searchLoop inputs decode fuel (ctr0 + 1)) >>= g) (c.cacheQuery (inputs ctr0) u))
      (fun u => by
        cases hd : decode u with
        | some v =>
          simp only [reduceCtorEq, if_false, pure_bind]
          exact hgs _ ctr0 v u (hR c ctr0 u (by omega) hRc) hd
        | none =>
          simp only [if_true]
          refine ih (ctr0 + 1) (by omega) _ (hR c ctr0 u (by omega) hRc) fun s hs hsb => ?_
          rw [QueryCache.cacheQuery_of_ne]
          · exact hfresh s (by omega) hsb
          · intro heq; have := hinj s ctr0 hsb (by omega) heq; omega)
    rw [probEvent_not_uniform, ← failMass_eq_probEvent] at hstep
    calc z ^ 1 * expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) _
        ≤ z * (failMass decode * (S * Xs + (z * failMass decode) ^ fuel * Xf) + (1 - failMass decode) * Xs) := by
          rw [pow_one]; exact mul_le_mul' le_rfl hstep
      _ = Xs * (z * ((1 - failMass decode) + failMass decode * S)) +
            (z * failMass decode) ^ (fuel + 1) * Xf := by ring
      _ = _ := by rw [freshSuccess_succ]; dsimp only [S]; ring

/-- A rational supersolution rounds up the successful coefficient only. -/
theorem V_searchLoop_cont {β γ : Type} (z S : ENNReal) (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (bound : Nat) (hblk : ∀ c, c < bound → (inputs c).blocks = 1)
    (hinj : ∀ s s', s < bound → s' < bound → inputs s = inputs s' → s = s')
    (g : Option (Nat × β) → OracleComp HashSpec γ) (Xs Xf : ENNReal) (R : RCache → Prop)
    (hR : ∀ c s u, s < bound → R c → R (c.cacheQuery (inputs s) u))
    (hgs : ∀ c ctr v u, R c → decode u = some v → V z (g (some (ctr, v))) c ≤ Xs)
    (hgf : ∀ c, R c → V z (g none) c ≤ Xf)
    (hS : z * ((1 - failMass decode) + failMass decode * S) ≤ S) :
    ∀ fuel ctr0, ctr0 + fuel ≤ bound → ∀ c, R c → (∀ s, ctr0 ≤ s → s < bound → c (inputs s) = none) →
      V z (searchLoop inputs decode fuel ctr0 >>= g) c ≤ S * Xs + (z * failMass decode) ^ fuel * Xf := by
  have hs (n : Nat) : freshSuccess z (failMass decode) n ≤ S := by
    induction n with
    | zero => simp [freshSuccess]
    | succ n ih =>
      rw [freshSuccess_succ]
      exact (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl ih))).trans hS
  intro fuel ctr0 hb c hc hf
  exact (V_searchLoop_cont_finite z inputs decode bound hblk hinj g Xs Xf R hR hgs hgf fuel ctr0 hb c hc hf).trans
    (add_le_add (mul_le_mul' (hs fuel) le_rfl) le_rfl)

/-- Possibly cached counter search followed by continuation `g`. -/
theorem V_searchLoop_crude {β γ : Type} (z : ENNReal) (hz : 1 ≤ z) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) (bound : Nat) (hblk : ∀ c, c < bound → (inputs c).blocks = 1)
    (g : Option (Nat × β) → OracleComp HashSpec γ) (X : ENNReal) (R : RCache → Prop)
    (hR : ∀ c s u, s < bound → R c → R (c.cacheQuery (inputs s) u))
    (hgs : ∀ c ctr v u, R c → decode u = some v → V z (g (some (ctr, v))) c ≤ X)
    (hgf : ∀ c, R c → V z (g none) c ≤ X) :
    ∀ fuel ctr0, ctr0 + fuel ≤ bound → ∀ c, R c →
      V z (searchLoop inputs decode fuel ctr0 >>= g) c ≤ z ^ fuel * X := by
  intro fuel
  induction fuel with
  | zero =>
    intro ctr0 _ c hRc
    simp only [searchLoop, pure_bind, pow_zero, one_mul]
    exact hgf c hRc
  | succ fuel ih =>
    intro ctr0 hb c hRc
    unfold searchLoop
    rw [bind_assoc, V_query, hblk ctr0 (by omega)]
    have hbnd : ∀ y ∈ support ((HashSpec.randomOracle (inputs ctr0)).run c),
        V z ((match decode y.1 with
          | some v => pure (some (ctr0, v))
          | none => searchLoop inputs decode fuel (ctr0 + 1)) >>= g) y.2 ≤ z ^ fuel * X := by
      intro y hy
      have hRy : R y.2 := by
        rcases mem_support_ro _ c y hy with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2]; exact hRc
        · rw [h2]; exact hR c ctr0 y.1 (by omega) hRc
      cases hd : decode y.1 with
      | some v =>
        simp only [pure_bind]
        exact le_trans (hgs _ ctr0 v y.1 hRy hd) (le_mul_of_one_le_left' (one_le_pow₀ hz))
      | none => exact ih (ctr0 + 1) (by omega) _ hRy
    rw [pow_one, pow_succ, mul_comm (z ^ fuel) z, mul_assoc]
    exact mul_le_mul' le_rfl (expectedValue_le_of_support hbnd)

/-! ### 5. Finite-Table Eager Sampling & Exact Function Counts -/

noncomputable def footprint {α : Type} (oa : OracleComp HashSpec α) : Finset Query := by
  classical
  exact OracleComp.construct (fun _ => ∅)
    (fun q _ tails => insert q (Finset.univ.biUnion tails)) oa

theorem footprint_head_mem {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α) :
    q ∈ footprint (hQuery q >>= k) := by
  classical
  change q ∈ insert q (Finset.univ.biUnion fun v => footprint (k v))
  simp

theorem footprint_tail_sub {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α)
    (u : BitVec 256) : footprint (k u) ⊆ footprint (hQuery q >>= k) := by
  classical
  change footprint (k u) ⊆ insert q (Finset.univ.biUnion fun v => footprint (k v))
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_biUnion]
  exact Or.inr ⟨u, Finset.mem_univ _, hr⟩

noncomputable def extend (D : Finset Query) (c : RCache) (g : D → BitVec 256) : Hash :=
  fun r => (c r).getD (if h : r ∈ D then g ⟨r, h⟩ else 0)

theorem extend_update (D : Finset Query) (c : RCache) (g : D → BitVec 256)
    (q : Query) (hq : q ∈ D) (hc : c q = none) (v : BitVec 256) :
    extend D (c.cacheQuery q v) g = extend D c (Function.update g ⟨q, hq⟩ v) := by
  classical
  funext r
  by_cases e : q = r
  · subst r; simp [extend, QueryCache.cacheQuery, hc, hq]
  · by_cases hr : r ∈ D
    · have hn : (⟨r, hr⟩ : D) ≠ ⟨q, hq⟩ := fun he => e (congrArg Subtype.val he).symm
      simp [extend, QueryCache.cacheQuery, Function.update_of_ne (Ne.symm e), hr,
        Function.update_of_ne hn]
    · simp [extend, QueryCache.cacheQuery, Function.update_of_ne (Ne.symm e), hr]

@[instance_reducible]
noncomputable def tableSampler (D : Finset Query) : SampleableType (D → BitVec 256) := by
  classical exact inferInstance

noncomputable def tableDraw (D : Finset Query) : ProbComp (D → BitVec 256) :=
  @uniformSample _ (tableSampler D)

theorem absorb {D : Type} [Fintype D] [DecidableEq D] [SampleableType (D → BitVec 256)]
    {α : Type} (q : D) (f : (D → BitVec 256) → ProbComp α) :
    𝒮[do let v ← $ᵗ BitVec 256; let g ← $ᵗ (D → BitVec 256); f (Function.update g q v)] =
      𝒮[($ᵗ (D → BitVec 256)) >>= f] := by
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) q
  have he := congrArg (fun m => m >>= fun t => 𝒮[f t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

attribute [local irreducible] footprint tableDraw extend

theorem hashEager {α : Type} (oa : OracleComp HashSpec α) (D : Finset Query)
    (hsub : footprint oa ⊆ D) (c : RCache) :
    𝒮[(simulateQ HashSpec.randomOracle oa).run' c] =
      𝒮[do let g ← tableDraw D; pure (evalWithAnswerFn (extend D c g) oa)] := by
  classical
  let _ : DecidableEq α := Classical.decEq α
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a =>
    apply evalSPMF_ext; intro y; simp [simulateQ_pure, tableDraw]
  | query_bind q k ih =>
    have hq : q ∈ D := hsub (footprint_head_mem q k)
    have htail : ∀ u, footprint (k u) ⊆ D := fun u => (footprint_tail_sub q k u).trans hsub
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
    change 𝒮[(HashSpec.randomOracle q).run c >>= fun u =>
      (simulateQ HashSpec.randomOracle (k u.1)).run' u.2] = _
    rw [randomOracle.run_eq]
    have heval : ∀ g : D → BitVec 256,
        evalWithAnswerFn (extend D c g) (liftM (HashSpec.query q) >>= k) =
          evalWithAnswerFn (extend D c g) (k (extend D c g q)) := by
      intro g; rw [evalWithAnswerFn_bind]; rfl
    simp_rw [heval]
    cases hc : c q with
    | some v =>
      simp only [pure_bind]
      have hv : ∀ g : D → BitVec 256, extend D c g q = v := by intro g; unfold extend; simp [hc]
      simp_rw [hv]
      exact ih v (htail v) c
    | none =>
      simp only [bind_assoc, pure_bind]
      let f : (D → BitVec 256) → ProbComp α :=
        fun g => pure (evalWithAnswerFn (extend D c g) (k (extend D c g q)))
      trans 𝒮[do let v ← $ᵗ BitVec 256; let g ← tableDraw D; f (Function.update g ⟨q, hq⟩ v)]
      · apply evalSPMF_bind_congr' _
        intro v
        rw [ih v (htail v) (c.cacheQuery q v)]
        apply evalSPMF_bind_congr' _
        intro g
        have hval : extend D c (Function.update g ⟨q, hq⟩ v) q = v := by unfold extend; simp [hc, hq]
        simp only [f, hval, extend_update D c g q hq hc v]
      · let _ : SampleableType (D → BitVec 256) := tableSampler D
        unfold tableDraw
        exact @absorb D _ _ (tableSampler D) α ⟨q, hq⟩ f

theorem withRandomOracle_ext {α : Type} (p q : OracleComp HashSpec α)
    (heq : ∀ h : Hash, evalWithAnswerFn h p = evalWithAnswerFn h q) :
    𝒮[withRandomOracle p] = 𝒮[withRandomOracle q] := by
  classical
  let D := footprint p ∪ footprint q
  unfold withRandomOracle
  rw [hashEager p D Finset.subset_union_left, hashEager q D Finset.subset_union_right]
  exact evalSPMF_bind_congr' _ fun g => by simp [heq]

theorem expectedValue_withRandomOracle_congr {α : Type} (p q : OracleComp HashSpec α)
    (heq : ∀ h : Hash, evalWithAnswerFn h p = evalWithAnswerFn h q) (g : α → ENNReal) :
    expectedValue (withRandomOracle p) g = expectedValue (withRandomOracle q) g := by
  apply ev_congr; intro x
  rw [probOutput_def, probOutput_def, withRandomOracle_ext p q heq]

theorem card_fun_forall {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (Bad : BitVec 256 → Prop) [DecidablePred Bad] :
    Fintype.card {g : α → BitVec 256 // ∀ x ∈ S, Bad (g x)} =
      (Fintype.card {u : BitVec 256 // Bad u}) ^ S.card * (2 ^ 256) ^ (Fintype.card α - S.card) := by
  let e : {g : α → BitVec 256 // ∀ x ∈ S, Bad (g x)} ≃
      ({x : α // x ∈ S} → {u : BitVec 256 // Bad u}) × ({x : α // x ∉ S} → BitVec 256) := {
    toFun := fun ⟨g, hg⟩ => (fun ⟨x, hx⟩ => ⟨g x, hg x hx⟩, fun ⟨x, _⟩ => g x)
    invFun := fun ⟨f1, f2⟩ =>
      ⟨fun x => if h : x ∈ S then (f1 ⟨x, h⟩).1 else f2 ⟨x, h⟩,
       fun x hx => by simp only [hx, ↓reduceDIte]; exact (f1 ⟨x, hx⟩).2⟩
    left_inv := fun ⟨g, _⟩ => by
      apply Subtype.ext; funext x; by_cases hx : x ∈ S <;> simp [hx]
    right_inv := fun ⟨f1, f2⟩ => by
      apply Prod.ext
      · funext ⟨x, hx⟩; apply Subtype.ext; simp [hx]
      · funext ⟨x, hx⟩; simp [hx]
  }
  have h1 : Fintype.card {x : α // x ∈ S} = S.card := Fintype.card_coe S
  have h2 : Fintype.card {x : α // x ∉ S} = Fintype.card α - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    card_bitVec_any, h1, h2]

theorem ratio_fun_forall {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (Bad : BitVec 256 → Prop) [DecidablePred Bad] :
    (Fintype.card {g : α → BitVec 256 // ∀ x ∈ S, Bad (g x)} : ENNReal) /
        (Fintype.card (α → BitVec 256) : ENNReal) =
      ((Fintype.card {u : BitVec 256 // Bad u} : ENNReal) / 2 ^ 256) ^ S.card := by
  rw [card_fun_forall, Fintype.card_fun, card_bitVec_any]
  have hle : S.card ≤ Fintype.card α := Finset.card_le_univ S
  have hsplit : (2 ^ 256) ^ Fintype.card α =
      (2 ^ 256) ^ S.card * (2 ^ 256) ^ (Fintype.card α - S.card) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hsplit]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [ENNReal.mul_div_mul_right _ _
    (ENNReal.pow_ne_zero (ENNReal.pow_ne_zero (by norm_num) _) _)
    (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_pow, ENNReal.inv_pow]

/-! ### 6. Sign Moment Base `zSign = 2^(16 / BUDGET_SIGN)` & Rational Power Bounds -/

noncomputable def zSign : ENNReal :=
  (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN)

theorem one_le_zSign : 1 ≤ zSign := by
  unfold zSign
  calc (1 : ENNReal) = (2 : ENNReal) ^ (0 : ℝ) := by simp
    _ ≤ (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
          (by unfold COMPRESSION_TAIL_PARAMETER BUDGET_SIGN; positivity)

theorem zSign_eq_ofReal : zSign = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN)) := by
  unfold zSign COMPRESSION_TAIL_PARAMETER
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp

noncomputable def zrR : ℝ := (ZR_NUM : ℝ) / (ZR_DEN : ℝ)

theorem zrR_nonneg : 0 ≤ zrR := by unfold zrR ZR_NUM ZR_DEN; positivity

/-- `zSign = 2^(16 / 3744996) ≤ ZR_NUM / ZR_DEN` via `exp(x) ≤ 1 + x + x^2` for `0 ≤ x ≤ 1`. -/
theorem zSign_le_zr : zSign ≤ ENNReal.ofReal zrR := by
  rw [zSign_eq_ofReal]
  apply ENNReal.ofReal_le_ofReal
  have hlog : Real.log 2 < 693147181 / 1000000000 :=
    lt_trans Real.log_two_lt_d9 (by norm_num)
  set x : ℝ := (16 : ℝ) / BUDGET_SIGN * Real.log 2
  set t : ℝ := (16 * 693147181 : ℝ) / (BUDGET_SIGN * 1000000000 : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hxt : x ≤ t := by
    have hB : (0 : ℝ) < BUDGET_SIGN := by unfold BUDGET_SIGN; norm_num
    have h1 : (16 : ℝ) / BUDGET_SIGN * Real.log 2 ≤
        (16 : ℝ) / BUDGET_SIGN * (693147181 / 1000000000) :=
      mul_le_mul_of_nonneg_left hlog.le (by positivity)
    convert h1 using 1; ring
  have ht1 : t ≤ 1 := by unfold t BUDGET_SIGN; norm_num
  have hpow : (2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN) = Real.exp x := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  rw [hpow]
  have hexp : Real.exp x ≤ 1 + x + x ^ 2 := by
    have hq := Real.exp_bound' hx0 (hxt.trans ht1) (n := 2) (by decide)
    -- `exp x ≤ ∑_{k<2} x^k/k! + x^2 * 3 / (2! * 2)` — even simpler: `1 + x + x^2` from `exp x ≤ 1/(1-x)`!
    -- Wait: for `0 ≤ x ≤ 1/2`, `Real.exp_le_one_add_of_nonpos` or `Real.add_one_le_exp (-x)` gives `exp x ≤ 1 / (1 - x) ≤ 1 + x + 2*x^2`!
    -- Better: `Real.exp_bound'` with `n = 3`: `1 + x + x^2/2 + x^3 * ... ≤ 1 + x + x^2` since `x ≤ 1/1000`!
    have hx_small : x ≤ 1 / 1000 := hxt.trans (by unfold t BUDGET_SIGN; norm_num)
    have h3 := Real.exp_bound' hx0 (hx_small.trans (by norm_num)) (n := 3) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at h3
    norm_num at h3
    nlinarith [sq_nonneg x]
  have hmono : 1 + x + x ^ 2 ≤ 1 + t + t ^ 2 := by nlinarith
  have hw : 1 + t + t ^ 2 ≤ zrR := by
    unfold t zrR BUDGET_SIGN ZR_NUM ZR_DEN
    norm_num
  exact hexp.trans (hmono.trans hw)

theorem zSign_pow_le (n ip fa : Nat) (sn sd : Nat) (hsd : 0 < sd)
    (hexp : 16 * n * 1024 ≤ (1024 * ip + fa) * BUDGET_SIGN)
    (hroot : 2 ^ fa * sd ^ 1024 ≤ sn ^ 1024) :
    zSign ^ n ≤ ENNReal.ofReal (((sn : ℝ) / (sd : ℝ)) * 2 ^ ip) := by
  have hsdR : (0 : ℝ) < sd := by exact_mod_cast hsd
  have hs0 : (0 : ℝ) ≤ (sn : ℝ) / (sd : ℝ) := by positivity
  have h1 : zSign ^ n = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN * n)) := by
    rw [zSign_eq_ofReal, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
  rw [h1]
  apply ENNReal.ofReal_le_ofReal
  have hrootR : (2 : ℝ) ^ fa ≤ ((sn : ℝ) / (sd : ℝ)) ^ 1024 := by
    rw [div_pow, le_div_iff₀ (pow_pos hsdR 1024)]
    exact_mod_cast hroot
  have hfrac : (2 : ℝ) ^ ((fa : ℝ) / 1024) ≤ (sn : ℝ) / (sd : ℝ) := by
    have hx : 0 ≤ (2 : ℝ) ^ ((fa : ℝ) / 1024) := by positivity
    rw [← pow_le_pow_iff_left₀ hx hs0 (by norm_num : (1024 : ℕ) ≠ 0),
      ← Real.rpow_natCast ((2 : ℝ) ^ ((fa : ℝ) / 1024)) 1024, ← Real.rpow_mul (by norm_num),
      show (fa : ℝ) / 1024 * ((1024 : ℕ) : ℝ) = (fa : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact hrootR
  calc (2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN * n) ≤ (2 : ℝ) ^ ((ip : ℝ) + (fa : ℝ) / 1024) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hc : ((16 * n * 1024 : ℕ) : ℝ) ≤ (((1024 * ip + fa) * BUDGET_SIGN : ℕ) : ℝ) := by
          exact_mod_cast hexp
        unfold BUDGET_SIGN at hc ⊢
        push_cast at hc ⊢
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
        linarith
    _ = (2 : ℝ) ^ ip * (2 : ℝ) ^ ((fa : ℝ) / 1024) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ip * ((sn : ℝ) / (sd : ℝ)) := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = ((sn : ℝ) / (sd : ℝ)) * 2 ^ ip := mul_comm _ _

/-! ### Outward-rounded exponentials for the two pilot budgets -/

private noncomputable def fpVal (n : Nat) : ℝ := (n : ℝ) / fpUnit

private theorem div_round (a d : Nat) (hd : 0 < d) :
    ((a / d : Nat) : ℝ) ≤ (a : ℝ) / d ∧ (a : ℝ) / d ≤ ((a / d + 1 : Nat) : ℝ) := by
  have h : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ h).2
    exact_mod_cast Nat.div_mul_le_self a d
  · apply (div_le_iff₀ h).2
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (a / d))).le

private theorem fp_round (x b : Nat) :
    fpVal (x*x*b / (fpUnit*fpUnit)) ≤ fpVal x ^ 2 * fpVal b ∧
    fpVal x ^ 2 * fpVal b ≤ fpVal (x*x*b / (fpUnit*fpUnit) + 1) := by
  obtain ⟨hl, hu⟩ := div_round (x*x*b) (fpUnit*fpUnit) (by decide)
  have hd : (0:ℝ) < fpUnit := by norm_num [fpUnit]
  have he : fpVal x ^ 2 * fpVal b =
      (((x*x*b : Nat) : ℝ) / ((fpUnit*fpUnit : Nat) : ℝ)) / fpUnit := by
    unfold fpVal; push_cast; field_simp [hd.ne'] <;> ring
  rw [he]
  exact ⟨div_le_div_of_nonneg_right hl hd.le, div_le_div_of_nonneg_right hu hd.le⟩

private theorem roundedPow_bounds (a : Nat) : ∀ k n, n < 2^k →
    fpVal (roundedPow false a k n) ≤ fpVal a ^ n ∧
    fpVal a ^ n ≤ fpVal (roundedPow true a k n) := by
  intro k; induction k with
  | zero =>
    intro n hn; have : n = 0 := by simpa using hn
    subst n; simp [roundedPow, fpVal, fpUnit]
  | succ k ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst n; simp [roundedPow, fpVal, fpUnit]
    rw [pow_succ] at hn
    obtain ⟨hl, hu⟩ := ih (n/2) (by omega)
    let b := if n % 2 = 0 then fpUnit else a
    have hb : 0 ≤ fpVal b := by unfold fpVal; positivity
    have he : fpVal a ^ n = (fpVal a ^ (n/2))^2 * fpVal b := by
      by_cases hh : n % 2 = 0
      · conv_lhs => rw [show n = n/2 * 2 by omega, pow_mul]
        simp [b, hh, fpVal, fpUnit]
      · conv_lhs => rw [show n = n/2 * 2 + 1 by omega, pow_succ, pow_mul]
        simp [b, hh]
    rw [he]
    simp only [roundedPow, h0, if_false, Bool.false_eq_true, Nat.add_zero, ↓reduceIte]
    exact ⟨(fp_round _ b).1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by unfold fpVal; positivity) hl 2) hb),
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold fpVal; positivity) hu 2) hb).trans
        (fp_round _ b).2⟩

noncomputable def baseR (a : Nat) : ℝ := (a : ℝ) / baseDen
noncomputable def priceR (a : Nat) : ℝ := (a : ℝ) / priceDen

private theorem fpVal_scaled (a : Nat) : fpVal (scaledBase a) = baseR a := by
  unfold fpVal scaledBase baseR; push_cast; norm_num [fpUnit, baseDen] <;> ring

private theorem z_base_le {b a : Nat} (hb : 0 < b) (hk : b < 2^24)
    (h : fpUnit * 2^16 ≤ roundedPow false (scaledBase a) 24 b) :
    (2 : ENNReal) ^ ((16 : ℝ) / b) ≤ ENNReal.ofReal (baseR a) := by
  have hd : (0 : ℝ) < fpUnit := by norm_num [fpUnit]
  have h1 : (2 : ℝ)^16 ≤ fpVal (roundedPow false (scaledBase a) 24 b) := by
    apply (le_div_iff₀ hd).2
    rw [mul_comm]; exact_mod_cast h
  have h2 := (roundedPow_bounds (scaledBase a) 24 b hk).1
  rw [fpVal_scaled] at h2
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hr : (2 : ℝ)^((16 : ℝ)/b) ≤ baseR a := by
    rw [← pow_le_pow_iff_left₀ (by positivity : 0 ≤ (2 : ℝ)^((16 : ℝ)/b))
      (by unfold baseR; positivity : 0 ≤ baseR a) hb.ne',
      ← Real.rpow_natCast ((2 : ℝ)^((16 : ℝ)/b)) b, ← Real.rpow_mul (by norm_num),
      div_mul_cancel₀ _ hb', show (2 : ℝ)^(16 : ℝ) = (2 : ℝ)^(16 : Nat) by norm_num]
    exact h1.trans h2
  have he : (2 : ENNReal) ^ ((16 : ℝ) / b) = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / b)) := by
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp
  rw [he]
  exact ENNReal.ofReal_le_ofReal hr

noncomputable def zKey : ENNReal := (2 : ENNReal)^((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_KEYGEN)

theorem one_le_zKey : 1 ≤ zKey := by
  change (1 : ENNReal) ≤ 2 ^ ((16 : ℝ) / 395263)
  calc _ = (2 : ENNReal) ^ (0 : ℝ) := by simp
       _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

theorem zKey_base_le : zKey ≤ ENNReal.ofReal (baseR keyBaseN) :=
  z_base_le (b := 395263) (by decide) (by decide) keyBase_ok

theorem zSign_base_le : zSign ≤ ENNReal.ofReal (baseR signBaseN) :=
  z_base_le (b := 3744996) (by decide) (by decide) signBase_ok

theorem price_of_check {z : ENNReal} {a n v : Nat}
    (hz : z ≤ ENNReal.ofReal (baseR a)) (hn : n < 2^24)
    (hc : roundedPow true (scaledBase a) 24 n * priceDen ≤ v * fpUnit) :
    z^n ≤ ENNReal.ofReal (priceR v) := by
  have hu := (roundedPow_bounds (scaledBase a) 24 n hn).2
  rw [fpVal_scaled] at hu
  refine (pow_le_pow_left' hz n).trans ?_
  rw [← ENNReal.ofReal_pow (by unfold baseR; positivity)]
  refine ENNReal.ofReal_le_ofReal (hu.trans ?_)
  unfold fpVal priceR
  apply (div_le_div_iff₀ (by norm_num [fpUnit]) (by norm_num [priceDen])).2
  exact_mod_cast hc

theorem key_fixed_price : zKey ^ 392639 ≤ ENNReal.ofReal (priceR keyFixedN) :=
  price_of_check zKey_base_le (by decide) keyFixed_ok

theorem sign_price {n : Nat}
    (hn : n ∈ [0, 517, 941, 1130, 392639, 573470, 579070, 816602, 835543, 934718, 3342171])
    (hk : n < 2^24) : zSign^n ≤ ENNReal.ofReal (priceR (signPriceN n)) :=
  price_of_check zSign_base_le hk (of_decide_eq_true (List.all_eq_true.mp signPrices_ok n hn))

/-- Use the same finite table on both sides, even when the two computations
visit different queries or one of their branches stops early. -/
theorem expectedValue_eager {α : Type} (oa : OracleComp HashSpec α)
    (D : Finset Query) (hd : footprint oa ⊆ D) (f : α → ENNReal) :
    expectedValue (withRandomOracle oa) f =
      expectedValue (tableDraw D) (fun g => f (evalWithAnswerFn (extend D ∅ g) oa)) := by
  calc _ = expectedValue (tableDraw D >>= fun g => pure (evalWithAnswerFn (extend D ∅ g) oa)) f := by
            apply ev_congr; intro a
            rw [probOutput_def, probOutput_def, withRandomOracle, hashEager oa D hd]
       _ = _ := by rw [ev_bind]; simp

theorem expectedValue_withRandomOracle_le {α β : Type} (oa : OracleComp HashSpec α)
    (ob : OracleComp HashSpec β) (f : α → ENNReal) (g : β → ENNReal)
    (h : ∀ H : Hash, f (evalWithAnswerFn H oa) ≤ g (evalWithAnswerFn H ob)) :
    expectedValue (withRandomOracle oa) f ≤ expectedValue (withRandomOracle ob) g := by
  classical
  let D := footprint oa ∪ footprint ob
  rw [expectedValue_eager oa D Finset.subset_union_left, expectedValue_eager ob D Finset.subset_union_right]
  exact expectedValue_mono _ fun t => h (extend D ∅ t)

end ShrincsGolfCandidate.M167_2832.Budgets
