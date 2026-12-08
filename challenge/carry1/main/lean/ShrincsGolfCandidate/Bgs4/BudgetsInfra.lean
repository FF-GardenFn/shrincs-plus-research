import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.PublicScheme
import ShrincsGolfCandidate.Bgs4.Machine.Images
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `S = 2,883 B` Budgets infrastructure (`bgs9l5-2883`)

Scheme-independent machinery for `Budgets.lean`, ported from the Wave D 2,925 B `Budgets.lean` (sections 2-5)
and the EXT-6 2,899 B core `Budgets.lean` (refinement contracts, exact decoder fail masses, PR range certificates):
`OnlyQueries`, block counting, the lazy-oracle run `roRun` and exponential moment `V`, `V_searchLoop`, finite-table
eager sampling (`hashEager`), exact function counts (`card_fun_forall` / `ratio_fun_forall`), `zSign`.

Carry1 (`S = 2,874 B`): added the exact acceptance count of the dense target decoder (`card_decodeTargetC_some`,
`474 · N_HTX l · 2^120` for every digit `c < T_l`) and its fail mass, equal to the leader's
(`failMass_decodeTargetC`). Derived from the digest-carry counting of the earlier accepted contest entry (Apache 2.0
repository).
-/

namespace ShrincsGolfCandidate.Bgs4.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Images (submission)
open ShrincsGolfCandidate.Bgs4.PublicScheme (publicProgram)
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

/-! ### 1. Machine Refinement Contracts -/

/-- The compiled RV64IM images return the same `Option` outputs as `publicProgram` (the ideal programs on
    the transmitted signature format) on every oracle. -/
def OutputRefines : Prop :=
  ∀ (h : Hash) (p : Program) (input : Input submission.sizes p),
    (evalWithAnswerFn h (submission.run p input)).output =
      evalWithAnswerFn h (publicProgram p input)

/-- The compiled RV64IM images spend the exact same compression blocks as `publicProgram`. -/
def CompRefines : Prop :=
  ∀ (h : Hash) (p : Program) (input : Input submission.sizes p),
    (evalWithAnswerFn h (submission.run p input)).compressions =
      compBlocks h (publicProgram p input)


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

/-! ### 3. Exact decoder fail masses, PR range certificates (EXT-6 core) -/

instance decidableEqNone {β : Type} (o : Option β) : Decidable (o = none) :=
  match o with
  | none => isTrue rfl
  | some _ => isFalse (by simp)

/-- Probability that a uniform 256-bit oracle output fails `decode`. -/
noncomputable def failMass {β : Type} (decode : BitVec 256 → Option β) : ENNReal :=
  ((Finset.univ.filter fun u : BitVec 256 => decode u = none).card : ENNReal) / 2 ^ 256

theorem failMass_eq_card_subtype {β : Type} (decode : BitVec 256 → Option β)
    [inst : Fintype {u : BitVec 256 // decode u = none}] :
    failMass decode = (@Fintype.card _ inst : ENNReal) / 2 ^ 256 := by
  have h : (Finset.univ.filter fun u : BitVec 256 => decode u = none).card =
      @Fintype.card _ inst := by
    rw [← Fintype.card_subtype]
    try exact Fintype.card_congr (Equiv.refl _)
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


/-- Reduced numerator of `Pr[(decodeHMsg u).isSome]` over `2^205` (exact `2^51` factor cancelled). -/
def HMSG_PASS : Nat := HMSG_MULT * HT_INST * BGS_NP ^ 8

theorem hmsg_pass_le : HMSG_PASS ≤ 2 ^ 205 := by
  unfold HMSG_PASS HMSG_MULT T_GATE HT_INST BGS_Q5 BGS_Q4 BGS_NP; norm_num

theorem hmsg_card_factor :
    T_GATE * HT_INST * 2 ^ 51 * BGS_Q5 * BGS_Q4 * BGS_NP ^ 9 = 2 ^ 51 * HMSG_PASS := by
  unfold HMSG_PASS HMSG_MULT; ring

theorem failMass_decodeHMsg :
    failMass decodeHMsg = ((2 ^ 205 - HMSG_PASS : Nat) : ENNReal) / 2 ^ 205 := by
  have hcard : Fintype.card {u : BitVec 256 // decodeHMsg u = none} =
      (2 ^ 205 - HMSG_PASS) * 2 ^ 51 := by
    have hadd := card_decode_none_add_some decodeHMsg
    have hsome : Fintype.card {u : BitVec 256 // (decodeHMsg u).isSome = true} =
        2 ^ 51 * HMSG_PASS := by
      have h0 := card_decodeHMsg_some
      rw [← Fintype.card_subtype] at h0
      exact (Fintype.card_congr (Equiv.refl _)).trans (h0.trans hmsg_card_factor)
    rw [hsome] at hadd
    have hmul : (2 ^ 205 - HMSG_PASS) * 2 ^ 51 + 2 ^ 51 * HMSG_PASS = 2 ^ 256 := by
      rw [Nat.mul_comm (2 ^ 51) HMSG_PASS, ← Nat.add_mul, Nat.sub_add_cancel hmsg_pass_le,
        ← pow_add]
    exact Nat.add_right_cancel (hadd.trans hmul.symm)
  rw [failMass_eq_card_subtype, hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ENNReal) ^ 256 = (2 : ENNReal) ^ 205 * (2 : ENNReal) ^ 51 := by
    rw [← pow_add]
  rw [h2, ENNReal.mul_div_mul_right _ _ (ENNReal.pow_ne_zero (by norm_num) _)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

/-- `p_acc = HMSG_PASS / 2^205 ≥ 2^-17` (contract 40-bit gate). -/
theorem pacc_cert : 2 ^ 188 ≤ HMSG_PASS := by
  unfold HMSG_PASS HMSG_MULT T_GATE HT_INST BGS_Q5 BGS_Q4 BGS_NP; decide +kernel

/-- Accepted `H_wots` outputs at layer `l`, over `2^136`: `WOTS_HIT_K · N_HTX l`. -/
def N_ACC (l : Nat) : Nat := WOTS_HIT_K * N_HTX l

theorem N_ACC_0 : N_ACC 0 = WOTS_HIT_K * N_HTX_0 := rfl
theorem N_ACC_1 : N_ACC 1 = WOTS_HIT_K * N_HTX_0 := rfl
theorem N_ACC_2 : N_ACC 2 = WOTS_HIT_K * N_HTX_2 := rfl
theorem N_ACC_ge3 {l : Nat} (hl : 3 ≤ l) : N_ACC l = WOTS_HIT_K * N_HTX_3 := by
  unfold N_ACC N_HTX
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem N_ACC_le (l : Nat) : N_ACC l ≤ 2 ^ 136 := by
  by_cases h0 : l = 0
  · subst h0; rw [N_ACC_0]; unfold WOTS_HIT_K N_HTX_0; norm_num
  · by_cases h1 : l = 1
    · subst h1; rw [N_ACC_1]; unfold WOTS_HIT_K N_HTX_0; norm_num
    · by_cases h2 : l = 2
      · subst h2; rw [N_ACC_2]; unfold WOTS_HIT_K N_HTX_2; norm_num
      · rw [N_ACC_ge3 (by omega)]; unfold WOTS_HIT_K N_HTX_3; norm_num

theorem failMass_decodeHWots (l : Nat) :
    failMass (decodeHWots l) = ((2 ^ 136 - N_ACC l : Nat) : ENNReal) / 2 ^ 136 := by
  have hcard : Fintype.card {u : BitVec 256 // decodeHWots l u = none} =
      (2 ^ 136 - N_ACC l) * 2 ^ 120 := by
    have hadd := card_decode_none_add_some (decodeHWots l)
    have hsome : Fintype.card {u : BitVec 256 // (decodeHWots l u).isSome = true} =
        N_ACC l * 2 ^ 120 := by
      have h0 := card_decodeHWots_some l
      rw [← Fintype.card_subtype] at h0
      exact (Fintype.card_congr (Equiv.refl _)).trans h0
    rw [hsome] at hadd
    have hle : N_ACC l ≤ 2 ^ 136 := N_ACC_le l
    have hmul : (2 ^ 136 - N_ACC l) * 2 ^ 120 + N_ACC l * 2 ^ 120 = 2 ^ 256 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hle, ← pow_add]
    exact Nat.add_right_cancel (hadd.trans hmul.symm)
  rw [failMass_eq_card_subtype, hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ENNReal) ^ 256 = (2 : ENNReal) ^ 136 * (2 : ENNReal) ^ 120 := by
    rw [← pow_add]
  rw [h2, ENNReal.mul_div_mul_right _ _ (ENNReal.pow_ne_zero (by norm_num) _)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

/-! #### Carry1: the dense target decoder `decodeTargetC l c` has the leader's acceptance mass

For every target digit `c < T_l`, exactly `474 · N_HTX l · 2^120` answers are accepted (the accepted `x = ans[0..136)`
are `r + (c + T_l·j)·N_l`, `r < N_l`, `j < 474`), so `failMass (decodeTargetC l c) = failMass (decodeHWots l)`:
the signer's per-trial acceptance under a fixed target is the leader's. -/

/-- A 256-bit answer with top `120` bits `hi` and low `136` bits `x`. -/
def hwBuildC (hi : BitVec 120) (x : Nat) : BitVec 256 := hi ++ BitVec.ofNat 136 x

theorem hwX_hwBuildC (hi : BitVec 120) (x : Nat) : Carry1.hwX (hwBuildC hi x) = x % 2 ^ 136 := by
  have : (hwBuildC hi x).extractLsb' 0 136 = BitVec.ofNat 136 x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [hwBuildC, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]
    simp [hi']
  unfold Carry1.hwX; rw [this, BitVec.toNat_ofNat]

theorem hi_hwBuildC (hi : BitVec 120) (x : Nat) : (hwBuildC hi x).extractLsb' 136 120 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hwBuildC, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi', show ¬ (136 + i < 136) by omega, show 136 + i - 136 = i by omega]

theorem hwBuildC_eta (a : BitVec 256) : hwBuildC (a.extractLsb' 136 120) (Carry1.hwX a) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hwBuildC, Carry1.hwX, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 136
  · simp [h1]
  · simp [h1, show i - 136 < 120 by omega, show 136 + (i - 136) = i by omega]

theorem decodeTargetC_isSome_iff (l c : Nat) (a : BitVec 256) :
    (Carry1.decodeTargetC l c a).isSome = true ↔
      Carry1.hwX a < Carry1.hwCap l ∧ Carry1.hwX a / N_HTX l % Carry1.htDigitRadix l = c := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨h1, _, h3⟩ :=
      (Carry1.decodePairC_eq_some_iff l a v c).mp ((Carry1.decodeTargetC_some_iff l c a v).mp hv)
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, (Carry1.decodeTargetC_some_iff l c a _).mpr
      ((Carry1.decodePairC_eq_some_iff l a _ c).mpr ⟨h1, rfl, h2⟩)⟩

section CarrySlab

variable {l : Nat}

private theorem cslab_mod {r d j : Nat} (hr : r < N_HTX l) :
    (r + (d + Carry1.htDigitRadix l * j) * N_HTX l) % N_HTX l = r := by
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

private theorem cslab_div {r d j : Nat} (hr : r < N_HTX l) :
    (r + (d + Carry1.htDigitRadix l * j) * N_HTX l) / N_HTX l = d + Carry1.htDigitRadix l * j := by
  rw [Nat.add_mul_div_right _ _ (Carry1.nHtx_pos l), Nat.div_eq_of_lt hr, Nat.zero_add]

private theorem cslab_digit {d j : Nat} (hd : d < Carry1.htDigitRadix l) :
    (d + Carry1.htDigitRadix l * j) % Carry1.htDigitRadix l = d := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

private theorem cslab_hit {d j : Nat} (hd : d < Carry1.htDigitRadix l) :
    (d + Carry1.htDigitRadix l * j) / Carry1.htDigitRadix l = j := by
  rw [Nat.add_mul_div_left _ _ (Carry1.htDigitRadix_pos l), Nat.div_eq_of_lt hd, Nat.zero_add]

private theorem cslab_lt {r d j : Nat} (hr : r < N_HTX l) (hd : d < Carry1.htDigitRadix l)
    (hj : j < WOTS_HIT_K) : r + (d + Carry1.htDigitRadix l * j) * N_HTX l < Carry1.hwCap l := by
  unfold Carry1.hwCap
  have hq : d + Carry1.htDigitRadix l * j < WOTS_HIT_K * Carry1.htDigitRadix l := by
    have : Carry1.htDigitRadix l * j + Carry1.htDigitRadix l ≤ Carry1.htDigitRadix l * WOTS_HIT_K := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    rw [Nat.mul_comm WOTS_HIT_K]; omega
  have : (d + Carry1.htDigitRadix l * j) * N_HTX l + N_HTX l ≤
      (WOTS_HIT_K * Carry1.htDigitRadix l) * N_HTX l := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
  omega

private theorem cslab_hit_lt {x : Nat} (hx : x < Carry1.hwCap l) :
    x / N_HTX l / Carry1.htDigitRadix l < WOTS_HIT_K := by
  rw [Nat.div_lt_iff_lt_mul (Carry1.htDigitRadix_pos l), Nat.div_lt_iff_lt_mul (Carry1.nHtx_pos l)]
  exact hx

private theorem cslab_eta (x : Nat) :
    x % N_HTX l + (x / N_HTX l % Carry1.htDigitRadix l +
      Carry1.htDigitRadix l * (x / N_HTX l / Carry1.htDigitRadix l)) * N_HTX l = x := by
  rw [Nat.mod_add_div (x / N_HTX l) (Carry1.htDigitRadix l), Nat.mul_comm, Nat.mod_add_div]

end CarrySlab

/-- For every target digit `c < T_l`, exactly `474 · N_HTX l · 2^120` answers are accepted by `decodeTargetC l c`. -/
theorem card_decodeTargetC_some (l c : Nat) (hc : c < Carry1.htDigitRadix l) :
    Fintype.card {a : BitVec 256 // (Carry1.decodeTargetC l c a).isSome = true} = N_ACC l * 2 ^ 120 := by
  have hN := Carry1.nHtx_pos l
  have hspec : ∀ a (ha : (Carry1.decodeTargetC l c a).isSome = true),
      Carry1.hwX a < Carry1.hwCap l ∧ Carry1.hwX a / N_HTX l % Carry1.htDigitRadix l = c :=
    fun a ha => (decodeTargetC_isSome_iff l c a).mp ha
  have hcap136 := Carry1.hwCap_lt l
  let e : {a : BitVec 256 // (Carry1.decodeTargetC l c a).isSome = true} ≃
      Fin (N_HTX l) × Fin WOTS_HIT_K × BitVec 120 := {
    toFun := fun ⟨a, ha⟩ =>
      (⟨Carry1.hwX a % N_HTX l, Nat.mod_lt _ hN⟩,
       ⟨Carry1.hwX a / N_HTX l / Carry1.htDigitRadix l, cslab_hit_lt (hspec a ha).1⟩,
       a.extractLsb' 136 120)
    invFun := fun ⟨r, j, hi⟩ =>
      ⟨hwBuildC hi (r.val + (c + Carry1.htDigitRadix l * j.val) * N_HTX l), by
        have hlt := cslab_lt r.isLt hc j.isLt
        rw [decodeTargetC_isSome_iff, hwX_hwBuildC, Nat.mod_eq_of_lt (lt_trans hlt hcap136),
          cslab_div r.isLt, cslab_digit hc]
        exact ⟨hlt, rfl⟩⟩
    left_inv := fun ⟨a, ha⟩ => by
      apply Subtype.ext; dsimp only
      have hcy := (hspec a ha).2
      have hrec : Carry1.hwX a % N_HTX l +
          (c + Carry1.htDigitRadix l * (Carry1.hwX a / N_HTX l / Carry1.htDigitRadix l)) * N_HTX l =
          Carry1.hwX a := by
        rw [← hcy, cslab_eta]
      rw [hrec, hwBuildC_eta]
    right_inv := fun ⟨r, j, hi⟩ => by
      have hlt136 : r.val + (c + Carry1.htDigitRadix l * j.val) * N_HTX l < 2 ^ 136 :=
        lt_trans (cslab_lt r.isLt hc j.isLt) hcap136
      dsimp only
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · apply Fin.ext; dsimp only
        rw [hwX_hwBuildC, Nat.mod_eq_of_lt hlt136, cslab_mod r.isLt]
      · apply Fin.ext; dsimp only
        rw [hwX_hwBuildC, Nat.mod_eq_of_lt hlt136, cslab_div r.isLt, cslab_hit hc]
      · exact hi_hwBuildC hi _
  }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, card_bitVec_any, N_ACC]
  ring

/-- Exact fail mass of the dense target decoder: `(2^136 - 474 · N_HTX l) / 2^136`, the leader's. -/
theorem failMass_decodeTargetC_eq (l c : Nat) (hc : c < Carry1.htDigitRadix l) :
    failMass (Carry1.decodeTargetC l c) = ((2 ^ 136 - N_ACC l : Nat) : ENNReal) / 2 ^ 136 := by
  have hcard : Fintype.card {u : BitVec 256 // Carry1.decodeTargetC l c u = none} =
      (2 ^ 136 - N_ACC l) * 2 ^ 120 := by
    have hadd := card_decode_none_add_some (Carry1.decodeTargetC l c)
    have hsome : Fintype.card {u : BitVec 256 // (Carry1.decodeTargetC l c u).isSome = true} =
        N_ACC l * 2 ^ 120 :=
      (Fintype.card_congr (Equiv.refl _)).trans (card_decodeTargetC_some l c hc)
    rw [hsome] at hadd
    have hle : N_ACC l ≤ 2 ^ 136 := N_ACC_le l
    have hmul : (2 ^ 136 - N_ACC l) * 2 ^ 120 + N_ACC l * 2 ^ 120 = 2 ^ 256 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hle, ← pow_add]
    exact Nat.add_right_cancel (hadd.trans hmul.symm)
  rw [failMass_eq_card_subtype, hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ENNReal) ^ 256 = (2 : ENNReal) ^ 136 * (2 : ENNReal) ^ 120 := by
    rw [← pow_add]
  rw [h2, ENNReal.mul_div_mul_right _ _ (ENNReal.pow_ne_zero (by norm_num) _)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

/-- **Carry1.** Under any fixed target digit `c < T_l` the dense decoder fails exactly as often as the leader's. -/
theorem failMass_decodeTargetC (l c : Nat) (hc : c < Carry1.htDigitRadix l) :
    failMass (Carry1.decodeTargetC l c) = failMass (decodeHWots l) := by
  rw [failMass_decodeTargetC_eq l c hc, failMass_decodeHWots]

/-! ### 3. Path-rejection counter ranges: `(1 - p_l)^range_l ≤ 2^-30` -/

/-- Sharp tail bound `((A - B) / A)^N ≤ (1/2)^K` from `1 - q ≤ e^{-q}` and `log 2 < 0.6931471808`,
    whenever `K · 0.6931471808 ≤ (B / A) · N` (no integer rounding of `1/p`). -/
theorem pow_one_sub_le_inv_two_pow {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) (hA : 0 < A)
    {N K : Nat} (hNK : (K : ℝ) * 0.6931471808 ≤ (B / A) * N) :
    ((A - B) / A) ^ N ≤ ((1 : ℝ) / 2) ^ K := by
  set q := B / A with hqdef
  have hq0 : 0 ≤ q := div_nonneg hB hA.le
  have hq1 : q ≤ 1 := (div_le_one hA).mpr hBA
  have heq : (A - B) / A = 1 - q := by rw [hqdef]; field_simp
  rw [heq]
  have h1 : 1 - q ≤ Real.exp (-q) := by have := Real.add_one_le_exp (-q); linarith
  have h2 : (1 - q) ^ N ≤ Real.exp (-q) ^ N := pow_le_pow_left₀ (by linarith) h1 N
  have h3 : Real.exp (-q) ^ N = Real.exp (-(q * N)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h4 : Real.exp (-(q * N)) ≤ Real.exp (-((K : ℝ) * Real.log 2)) := by
    apply Real.exp_le_exp.mpr
    have : (K : ℝ) * Real.log 2 ≤ (K : ℝ) * 0.6931471808 :=
      mul_le_mul_of_nonneg_left hlog.le (Nat.cast_nonneg K)
    linarith
  have h5 : Real.exp (-((K : ℝ) * Real.log 2)) = ((1 : ℝ) / 2) ^ K := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]
  calc (1 - q) ^ N ≤ Real.exp (-q) ^ N := h2
    _ = Real.exp (-(q * N)) := h3
    _ ≤ Real.exp (-((K : ℝ) * Real.log 2)) := h4
    _ = ((1 : ℝ) / 2) ^ K := h5


/-- Every PR counter range certifies its per-path rejection rate `2^-30` (`CONTRACT_2899.md` §1). -/
theorem ht_range_fail (l : Nat) (hl : l < D_LAYERS) :
    (((2 ^ 136 - N_ACC l : Nat) : ℝ) / 2 ^ 136) ^ htMaxCtr l ≤ ((1 : ℝ) / 2) ^ PR_BITS := by
  have hle := N_ACC_le l
  have hA : (0 : ℝ) < 2 ^ 136 := by positivity
  have hcast : ((2 ^ 136 - N_ACC l : Nat) : ℝ) = (2 : ℝ) ^ 136 - (N_ACC l : ℝ) := by
    rw [Nat.cast_sub hle]; push_cast; ring
  rw [hcast]
  apply pow_one_sub_le_inv_two_pow (by positivity) (by exact_mod_cast hle) hA
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp only [N_ACC, N_HTX, WOTS_HIT_K, N_HTX_0, N_HTX_2, N_HTX_3, htMaxCtr, htRadix, PR_BITS] <;> norm_num

/-! ### 4. The `skip_top`-free retry ratio of §6 (formal witness of the SIGN-budget obstruction) -/

/-- Compressions of one §6 attempt rejected at the top layer, lower bound: `PRF_msg` excluded, forest `704,158`,
    layer `0..2` trees `664,062 + 664,062 + 964,606`, the exhausted layer-3 range `1,136,753`. -/
def C3_ATTEMPT : Nat := 704158 + 664062 + 664062 + 964606 + 1136753

/-- `16 · C3 ≥ 9 · B_sign`: the moment factor `2^(16·C3/B)` of one repeated top-layer rejection is `≥ 2^9 > 418`,
    so the per-attempt retry ratio `2^(16·C3/B) / 418` exceeds `1` and the §6 sign moment diverges up to the trial
    cap on oracles where a top-layer search fails. -/
theorem sign_retry_ratio_gt_one :
    9 * BUDGET_SIGN ≤ 16 * C3_ATTEMPT ∧ (418 : ℝ) < 2 ^ ((16 : ℝ) * C3_ATTEMPT / BUDGET_SIGN) := by
  refine ⟨by unfold BUDGET_SIGN C3_ATTEMPT; norm_num, ?_⟩
  have h9 : (9 : ℝ) ≤ (16 : ℝ) * C3_ATTEMPT / BUDGET_SIGN := by
    rw [le_div_iff₀ (by unfold BUDGET_SIGN; norm_num)]
    unfold BUDGET_SIGN C3_ATTEMPT; norm_num
  calc (418 : ℝ) < 2 ^ (9 : ℝ) := by norm_num
    _ ≤ 2 ^ ((16 : ℝ) * C3_ATTEMPT / BUDGET_SIGN) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h9

/-! ### 4. Fresh search loops -/

theorem fresh_run (input : Query) (cache : RCache) (hfresh : cache input = none)
    {δ : Type} (next : BitVec 256 × RCache → ProbComp δ) (p : δ → Prop) :
    Pr[p | (HashSpec.randomOracle input).run cache >>= next] =
      ∑' u : BitVec 256, ((2 : ENNReal) ^ 256)⁻¹ *
        Pr[p | next (u, cache.cacheQuery input u)] := by
  rw [randomOracle.run_eq, hfresh]
  simp only [bind_assoc, pure_bind]
  rw [probEvent_bind_eq_tsum]
  refine tsum_congr fun u => ?_
  rw [probOutput_uniformSample, card_bitVec_any, Nat.cast_pow, Nat.cast_ofNat]

theorem probEvent_searchLoop {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (bound : Nat) (hinj : ∀ s s', s < bound → s' < bound → inputs s = inputs s' → s = s') :
    ∀ (fuel ctr0 : Nat), ctr0 + fuel ≤ bound → ∀ cache : RCache,
      (∀ s, ctr0 ≤ s → s < bound → cache (inputs s) = none) →
      Pr[fun r => r.1 = none |
        (simulateQ HashSpec.randomOracle (searchLoop inputs decode fuel ctr0)).run cache] ≤
        failMass decode ^ fuel := by
  intro fuel
  induction fuel with
  | zero => intro ctr0 _ cache _; simp [searchLoop]
  | succ fuel ih =>
    intro ctr0 hbound cache hfresh
    rw [searchLoop]
    simp only [hQuery, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [fresh_run (inputs ctr0) cache (hfresh ctr0 le_rfl (by omega))]
    have hterm : ∀ u : BitVec 256,
        Pr[fun r => r.1 = none | (simulateQ HashSpec.randomOracle
            (match decode u with
              | some v => pure (some (ctr0, v))
              | none => searchLoop inputs decode fuel (ctr0 + 1))).run
            (cache.cacheQuery (inputs ctr0) u)] ≤
          (if decode u = none then failMass decode ^ fuel else 0) := by
      intro u
      cases hu : decode u with
      | some v => simp
      | none =>
        simp only [if_true]
        refine ih (ctr0 + 1) (by omega) _ fun s hs hsb => ?_
        have hne : inputs s ≠ inputs ctr0 := fun hcon => by
          have := hinj s ctr0 hsb (by omega) hcon
          omega
        exact (QueryCache.cacheQuery_of_ne cache u hne).trans (hfresh s (by omega) hsb)
    refine le_trans (ENNReal.tsum_le_tsum fun u => mul_le_mul_right (hterm u) _) ?_
    rw [tsum_fintype, Finset.sum_congr rfl (fun u _ => by rw [mul_ite, mul_zero]),
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      pow_succ', failMass, div_eq_mul_inv, ← mul_assoc]
    ring_nf; rfl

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

theorem V_searchLoop {β : Type} (z b : ENNReal) (blk : Nat) (_hz : 1 ≤ z) (hb : 1 ≤ b)
    (inputs : Nat → Query) (decode : BitVec 256 → Option β) (bound : Nat)
    (hblk : ∀ c, c < bound → (inputs c).blocks = blk)
    (hinj : ∀ s s', s < bound → s' < bound → inputs s = inputs s' → s = s')
    (hstep : z ^ blk * (failMass decode * b + (1 - failMass decode)) ≤ b) :
    ∀ (fuel ctr0 : Nat), ctr0 + fuel ≤ bound → ∀ cache : RCache,
      (∀ s, ctr0 ≤ s → s < bound → cache (inputs s) = none) →
      V z (searchLoop inputs decode fuel ctr0) cache ≤ b := by
  intro fuel
  induction fuel with
  | zero => intro ctr0 _ cache _; simp [searchLoop, hb]
  | succ fuel ih =>
    intro ctr0 hbound cache hfresh
    unfold searchLoop
    rw [V_query, hblk ctr0 (by omega), expectedValue_ro_fresh _ _ (hfresh ctr0 le_rfl (by omega))]
    refine le_trans (mul_le_mul' le_rfl (ev_ite_le (fun u => decode u = none) b 1 _ fun u => ?_)) ?_
    · dsimp only
      cases hd : decode u with
      | some v => simp
      | none =>
        simp only [if_true]
        refine ih (ctr0 + 1) (by omega) _ fun s hs hsb => ?_
        rw [QueryCache.cacheQuery_of_ne]
        · exact hfresh s (by omega) hsb
        · intro heq; have := hinj s ctr0 hsb (by omega) heq; omega
    · rw [probEvent_not_uniform, ← failMass_eq_probEvent, mul_one]
      exact hstep

/-! ### 5. Finite-table eager sampling and exact function counts -/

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

/-- Extend a cache `c` and a finite eager table `g : D → BitVec 256` to a total `Hash`. -/
noncomputable def extend (D : Finset Query) (c : RCache) (g : D → BitVec 256) : Hash :=
  fun r => (c r).getD (if h : r ∈ D then g ⟨r, h⟩ else 0)

theorem extend_update (D : Finset Query) (c : RCache) (g : D → BitVec 256)
    (q : Query) (hq : q ∈ D) (hc : c q = none) (v : BitVec 256) :
    extend D (c.cacheQuery q v) g = extend D c (Function.update g ⟨q, hq⟩ v) := by
  classical
  funext r
  by_cases e : q = r
  · subst r
    simp [extend, QueryCache.cacheQuery, hc, hq]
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

/-- Running `oa` under the lazy random oracle equals sampling a uniform table on any finite
superset `D` of `footprint oa` and evaluating `oa` deterministically. -/
theorem hashEager {α : Type} (oa : OracleComp HashSpec α) (D : Finset Query)
    (hsub : footprint oa ⊆ D) (c : RCache) :
    𝒮[(simulateQ HashSpec.randomOracle oa).run' c] =
      𝒮[do let g ← tableDraw D; pure (evalWithAnswerFn (extend D c g) oa)] := by
  classical
  let _ : DecidableEq α := Classical.decEq α
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a =>
    apply evalSPMF_ext; intro y
    simp [simulateQ_pure, tableDraw]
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
      have hv : ∀ g : D → BitVec 256, extend D c g q = v := by
        intro g; unfold extend; simp [hc]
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
        have hval : extend D c (Function.update g ⟨q, hq⟩ v) q = v := by
          unfold extend; simp [hc, hq]
        simp only [f, hval, extend_update D c g q hq hc v]
      · let _ : SampleableType (D → BitVec 256) := tableSampler D
        unfold tableDraw
        exact @absorb D _ _ (tableSampler D) α ⟨q, hq⟩ f

/-- Fixed-hash pointwise equality transfers to equality of output laws under `withRandomOracle`. -/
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
  apply ev_congr
  intro x
  rw [probOutput_def, probOutput_def, withRandomOracle_ext p q heq]

/-- Exact count of functions `α → BitVec 256` whose values on `S` all satisfy `Bad`. -/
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
      apply Subtype.ext; funext x
      by_cases hx : x ∈ S <;> simp [hx]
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

/-! ### 6. Sign moment base `zSign = 2^(16 / BUDGET_SIGN)` -/

/-- Base exponential-moment factor `z = 2^(16 / BUDGET_SIGN)` for `.sign` compression budgets. -/
noncomputable def zSign : ENNReal :=
  (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN)

theorem one_le_zSign : 1 ≤ zSign := by
  unfold zSign
  calc (1 : ENNReal) = (2 : ENNReal) ^ (0 : ℝ) := by simp
    _ ≤ (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold COMPRESSION_TAIL_PARAMETER BUDGET_SIGN; positivity)

/-- `zSign = 2^(16/3744996) ≤ 1 + 2.9625·10⁻⁶`, via `(1 + 2.9625·10⁻⁶)^234000 ≥ 2` (exact rational
    powers with rounded-down intermediate values) and `16 · 234000 ≤ BUDGET_SIGN`. -/
theorem zSign_le_ub : zSign ≤ (80000237 : ENNReal) / 80000000 := by
  have hbase : (2 : ℝ) ≤ ((80000237 : ℝ) / 80000000) ^ (10 * 10 * 10 * 9 * 26) := by
    have h1 : (100002962539 : ℝ) / 100000000000 ≤ ((80000237 : ℝ) / 80000000) ^ 10 := by norm_num
    have h2 : (100029629339 : ℝ) / 100000000000 ≤ ((100002962539 : ℝ) / 100000000000) ^ 10 := by norm_num
    have h3 : (25074172189 : ℝ) / 25000000000 ≤ ((100029629339 : ℝ) / 100000000000) ^ 10 := by norm_num
    have h4 : (51351053937 : ℝ) / 50000000000 ≤ ((25074172189 : ℝ) / 25000000000) ^ 9 := by norm_num
    have h5 : (2 : ℝ) ≤ ((51351053937 : ℝ) / 50000000000) ^ 26 := by norm_num
    calc (2 : ℝ)
        ≤ ((51351053937 : ℝ) / 50000000000) ^ 26 := h5
      _ ≤ (((25074172189 : ℝ) / 25000000000) ^ 9) ^ 26 := pow_le_pow_left₀ (by norm_num) h4 26
      _ ≤ ((((100029629339 : ℝ) / 100000000000) ^ 10) ^ 9) ^ 26 :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h3 9) 26
      _ ≤ (((((100002962539 : ℝ) / 100000000000) ^ 10) ^ 10) ^ 9) ^ 26 :=
          pow_le_pow_left₀ (by positivity)
            (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h2 10) 9) 26
      _ ≤ (((((((80000237 : ℝ) / 80000000) ^ 10) ^ 10) ^ 10) ^ 9) ^ 26) :=
          pow_le_pow_left₀ (by positivity)
            (pow_le_pow_left₀ (by positivity)
              (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h1 10) 10) 9) 26
      _ = ((80000237 : ℝ) / 80000000) ^ (10 * 10 * 10 * 9 * 26) := by
          rw [pow_mul, pow_mul, pow_mul, pow_mul]
  have hpowB : (2 : ℝ) ^ COMPRESSION_TAIL_PARAMETER ≤ ((80000237 : ℝ) / 80000000) ^ BUDGET_SIGN := by
    have hexp : 10 * 10 * 10 * 9 * 26 * COMPRESSION_TAIL_PARAMETER ≤ BUDGET_SIGN := by
      unfold COMPRESSION_TAIL_PARAMETER BUDGET_SIGN; norm_num
    calc (2 : ℝ) ^ COMPRESSION_TAIL_PARAMETER
        ≤ (((80000237 : ℝ) / 80000000) ^ (10 * 10 * 10 * 9 * 26)) ^ COMPRESSION_TAIL_PARAMETER :=
          pow_le_pow_left₀ (by norm_num) hbase _
      _ = ((80000237 : ℝ) / 80000000) ^ (10 * 10 * 10 * 9 * 26 * COMPRESSION_TAIL_PARAMETER) := by rw [← pow_mul]
      _ ≤ ((80000237 : ℝ) / 80000000) ^ BUDGET_SIGN := pow_le_pow_right₀ (by norm_num) hexp
  have hr : (2 : ℝ) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN) ≤ (80000237 : ℝ) / 80000000 := by
    have hBpos : (0 : ℝ) < BUDGET_SIGN := by unfold BUDGET_SIGN; norm_num
    have h1 := Real.rpow_le_rpow (by positivity) hpowB (by positivity : (0 : ℝ) ≤ (BUDGET_SIGN : ℝ)⁻¹)
    rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((80000237 : ℝ) / 80000000), ← Real.rpow_mul (by norm_num),
        mul_inv_cancel₀ (ne_of_gt hBpos), Real.rpow_one, div_eq_mul_inv] at h1
    exact h1
  have hof := ENNReal.ofReal_le_ofReal hr
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)] at hof
  simpa [zSign] using hof

end ShrincsGolfCandidate.Bgs4.Budgets
