import ShrincsGolfCandidate.F5_2871.BgsCover
import ShrincsGolfCandidate.F5_2871.BlindCore
import ShrincsGolfCandidate.F5_2871.SecAdvance

namespace ShrincsGolfCandidate.F5_2871.SecCoverage

open ShrincsGolf Requests BgsCode BgsCover OracleComp OracleComp.EvalDist
open scoped ENNReal

-- gate target of the signer's walk (fixed by the key and the tree answers)
variable {tgt : Nat → Nat}

variable (tgt) in
/-- The R2a BGS occupancy certificate (the R2a counterpart of V3's
`prob_hmsgAccept_and_bgsCoveredList_list_le`, at `rLo`). It is threaded through the security chain as a
hypothesis until the R2a occupancy proof lands; it is not assumed anywhere as an axiom. -/
def CoverageBound : Prop :=
  ∀ n, n ≤ 2 ^ 40 →
    Pr[fun p : List HMsgDecoded × BitVec 256 =>
        (hmsgAcceptT tgt) p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
      do
        let hist ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))
        let x ← $ᵗ BitVec 256
        pure (hist, x)] ≤ Rates.rLo

variable (tgt) in
noncomputable def density (history : List HMsgDecoded) : ENNReal :=
  Pr[fun ans : BitVec 256 => (hmsgAcceptT tgt) ans = true ∧ bgsCoveredList history (decodeHMsg ans) |
    ($ᵗ BitVec 256)]

theorem density_mono {a b : List HMsgDecoded} (sub : a ⊆ b) :
    (density tgt) a ≤ (density tgt) b :=
  probEvent_mono (fun _ _ h => ⟨h.1, bgsCoveredList_mono sub h.2⟩)

noncomputable def coverageRate (q : Query) : ENNReal :=
  if tagOf q = 3 then Rates.rLo else 0

/-- Under a fixed independent sampling schedule, the occupancy bound is the
    mean conditional density of the whole signing tape. -/
theorem mean_density (cov : (CoverageBound tgt)) (n : Nat) (hn : n ≤ LIFETIME) :
    expectedValue (List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))) (density tgt) ≤ Rates.rLo := by
  have ht := cov n hn
  rw [probEvent_bind_eq_expectedValue] at ht
  apply le_trans _ ht
  apply expectedValue_mono
  intro history
  rw [show (do
      let x ← ($ᵗ BitVec 256)
      pure (history, x)) = (fun x => (history, x)) <$> ($ᵗ BitVec 256) by
        simp [map_eq_bind_pure_comp], probEvent_map]
  exact le_rfl

theorem mean_bind {α β : Type} (p : ProbComp α) (k : α → ProbComp β) (f : β → ENNReal) :
    expectedValue (p >>= k) f = expectedValue p (fun x => expectedValue (k x) f) := by
  simp only [expectedValue, probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_right, mul_assoc]
  exact ENNReal.tsum_comm

theorem mean_pure {α : Type} (a : α) (f : α → ENNReal) :
    expectedValue (pure a : ProbComp α) f = f a := by
  let : DecidableEq α := Classical.decEq α
  simp [expectedValue, probOutput_pure, eq_comm]

theorem mean_const {α : Type} (p : ProbComp α) (c : ENNReal) :
    expectedValue p (fun _ => c) = c := by
  have total : (∑' r : α, Pr[= r | p]) = 1 := by simp
  rw [expectedValue, ENNReal.tsum_mul_right, total, one_mul]

private theorem mean_mul {α : Type} (p : ProbComp α) (f : α → ENNReal) (c : ENNReal) :
    expectedValue p (fun x => f x * c) = expectedValue p f * c := by
  simp only [expectedValue, ← mul_assoc, ENNReal.tsum_mul_right]

theorem mean_sum {ι α : Type} (p : ProbComp α) (s : Finset ι) (f : ι → α → ENNReal) :
    expectedValue p (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expectedValue p (f i) := by
  let : DecidableEq ι := Classical.decEq ι
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mean_const]
  | insert i s hi ih => simp only [Finset.sum_insert hi, expectedValue_add, ih]

theorem coverage_fixed_query (cov : (CoverageBound tgt)) (n : Nat) (hn : n ≤ LIFETIME) (q : Query) :
    Pr[fun p : List HMsgDecoded × BitVec 256 =>
        tagOf q = 3 ∧ (hmsgAcceptT tgt) p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
      do
        let history ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))
        let ans ← $ᵗ BitVec 256
        pure (history, ans)] ≤ coverageRate q := by
  by_cases h : tagOf q = 3
  · simpa only [coverageRate, h, if_true, true_and] using cov n hn
  · simp [coverageRate, h]

section Monitor

open Requests

abbrev TapeState := SecAdvance.State × List SecAdvance.Row

variable (tgt) in
noncomputable def rate (h : List HMsgDecoded) (q : Query) : ENNReal :=
  if tagOf q = 3 then (density tgt) h else 0

def probes : SecAdvance.TapeSpec.Domain → List Query
  | .inl (.inr q) => [q]
  | _ => []

variable (tgt) in
noncomputable def step (q : SecAdvance.TapeSpec.Domain) (s : TapeState) :
    ProbComp (SecAdvance.TapeSpec.Range q × TapeState) :=
  match q with
  | .inl q => (fun z => (z.1, z.2, s.2)) <$> (SecAdvance.ordinary q).run s.1
  | .inr m => (SecAdvance.signFrom tgt) s.1 m s.2

variable (tgt) in
def marked (h : List HMsgDecoded) (s : TapeState) :
    (q : SecAdvance.TapeSpec.Domain) → SecAdvance.TapeSpec.Range q → Prop
  | .inl (.inr q), x => tagOf q = 3 ∧ s.1.cache q = none ∧ ((hmsgAcceptT tgt) x = true ∧ bgsCoveredList h (decodeHMsg x))
  | _, _ => False

theorem raw_coverage_charge (h : List HMsgDecoded) (s : SecAdvance.State) (q : Query) :
    Pr[fun x => s.cache q = none ∧ ((hmsgAcceptT tgt) x.1 = true ∧ bgsCoveredList h (decodeHMsg x.1)) | SecAdvance.raw q s] ≤ (density tgt) h := by
  rw [SecAdvance.raw, probEvent_map, randomOracle.run_eq]
  cases hc : s.cache q with
  | some _ => simp
  | none =>
    simp only [true_and, ← map_eq_pure_bind, probEvent_map, Function.comp_def]
    exact le_rfl

theorem step_charge (h : List HMsgDecoded) (q : SecAdvance.TapeSpec.Domain) (s : TapeState) :
    Pr[fun z => (marked tgt) h s q z.1 | (step tgt) q s] ≤ ((probes q).map ((rate tgt) h)).sum := by
  cases q with
  | inr m => simp [marked, probes]
  | inl w =>
    cases w with
    | inl n => simp [marked, probes]
    | inr q =>
      by_cases ht : tagOf q = 3
      swap
      · simp [marked, probes, rate, ht]
      simp only [step, SecAdvance.ordinary, StateT.run,
        probEvent_map, marked, probes, rate, ht, true_and, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, if_true, Function.comp_def]
      exact raw_coverage_charge h s.1 q

structure Observed (α : Type) where
  value : α
  state : TapeState
  calls : List Query
  hit : Bool

variable (tgt) in
noncomputable def record {α : Type} (h : List HMsgDecoded) (s : TapeState)
    (q : SecAdvance.TapeSpec.Domain) (v : SecAdvance.TapeSpec.Range q) (z : Observed α) : Observed α := by
  classical
  exact {z with calls := probes q ++ z.calls, hit := decide ((marked tgt) h s q v) || z.hit}

variable (tgt) in
/-- The monitor records whether a fresh raw digest was covered, including a
    digest first read during the verifier. Its flags do not affect its choices. -/
noncomputable def observe {α : Type} (h : List HMsgDecoded) (p : OracleComp SecAdvance.TapeSpec α) :
    TapeState → ProbComp (Observed α) :=
  OracleComp.construct (fun a s => pure ⟨a, s, [], false⟩) (fun q _ rec s => do
    let (v, s') ← (step tgt) q s
    (record tgt) h s q v <$> rec v s') p

/-- Forgetting the monitor restores the programmed experiment with the same
    tape and public cache. -/
theorem observe_projection {α : Type} (h : List HMsgDecoded) (p : OracleComp SecAdvance.TapeSpec α)
    (s : TapeState) :
    (fun z => (z.value, z.state.1)) <$> (observe tgt) h p s = (SecAdvance.digestRun tgt) p s.1 s.2 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp [observe, SecAdvance.digestRun, construct_pure]
  | query_bind q k ih =>
    simp only [observe, SecAdvance.digestRun, construct_query_bind, map_bind, Functor.map_map]
    change ((step tgt) q s >>= fun x => (fun z => (z.value, z.state.1)) <$> (observe tgt) h (k x.1) x.2) = _
    simp only [ih]
    cases q with
    | inl w => simp only [step, bind_map_left]; rfl
    | inr m => rfl

theorem mean_indicator {α : Type} (p : ProbComp α) (e : α → Prop) [DecidablePred e] :
    expectedValue p (fun x => if e x then 1 else 0) = Pr[e | p] := by
  classical
  rw [expectedValue, probEvent_eq_tsum_ite]
  apply tsum_congr
  intro x
  by_cases hx : e x <;> simp [hx]

/-- With the signing tape held fixed, the coverage loss is charged only to
    raw digest-domain queries actually made on the adaptive run. -/
theorem coverage_charge {α : Type} (h : List HMsgDecoded) (p : OracleComp SecAdvance.TapeSpec α)
    (s : TapeState) :
    Pr[fun z => z.hit = true | (observe tgt) h p s] ≤
      expectedValue ((observe tgt) h p s) (fun z => (z.calls.map ((rate tgt) h)).sum) := by
  classical
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp [observe, construct_pure]
  | query_bind q k ih =>
    simp only [observe, construct_query_bind]
    change Pr[fun z : Observed α => z.hit = true | (step tgt) q s >>= fun x =>
      (record tgt) h s q x.1 <$> (observe tgt) h (k x.1) x.2] ≤
        expectedValue ((step tgt) q s >>= fun x => (record tgt) h s q x.1 <$> (observe tgt) h (k x.1) x.2)
          (fun z => (z.calls.map ((rate tgt) h)).sum)
    rw [probEvent_bind_eq_expectedValue, mean_bind]
    have he (x : SecAdvance.TapeSpec.Range q × TapeState) :
        expectedValue ((record tgt) h s q x.1 <$> (observe tgt) h (k x.1) x.2) (fun z => (z.calls.map ((rate tgt) h)).sum) =
          ((probes q).map ((rate tgt) h)).sum + expectedValue ((observe tgt) h (k x.1) x.2) (fun z => (z.calls.map ((rate tgt) h)).sum) := by
      simp only [map_eq_pure_bind, mean_bind, mean_pure, record, List.map_append, List.sum_append,
        expectedValue_add, mean_const]
    simp only [he, expectedValue_add, mean_const]
    refine le_trans ?_ (add_le_add (step_charge h q s) le_rfl)
    rw [← mean_indicator, ← expectedValue_add]
    apply expectedValue_mono
    intro x
    rw [probEvent_map]
    by_cases hx : (marked tgt) h s q x.1
    · simp only [hx, if_true]
      exact probEvent_le_one.trans le_self_add
    · simp only [Function.comp_def, record, hx, decide_false, Bool.false_or, if_false, zero_add]
      exact ih x.1 x.2

end Monitor

/-- The relabeled gate has the same coverage density as the unrelabeled gate, for every history
(`card_hmsgAcceptT`: the relabeling is an involution that keeps the decoded tuple). -/
theorem keyed_point (hist : List HMsgDecoded) :
    Pr[fun x : BitVec 256 => (hmsgAcceptT tgt) x = true ∧ bgsCoveredList hist (decodeHMsg x) |
      ($ᵗ BitVec 256)] =
    Pr[fun x : BitVec 256 => hmsgAccept x = true ∧ bgsCoveredList hist (decodeHMsg x) |
      ($ᵗ BitVec 256)] := by
  classical
  rw [probEvent_uniformSample, probEvent_uniformSample]
  have hc := card_hmsgAcceptT tgt (fun d => bgsCoveredList hist d)
  simp only [hc]

/-- Unconditional `F5_2871` coverage certificate (`≤ Rates.rLo`) at every gate target, transferred
from the unrelabeled certificate proved in `BgsCover`. -/
theorem f5_coverageBound : (CoverageBound tgt) := by
  intro n hn
  refine le_trans (le_of_eq ?_) (BgsCover.f5_coverageBound n hn)
  rw [probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
  congr 1
  funext hist
  simp only [bind_pure_comp, probEvent_map, Function.comp_def]
  exact keyed_point hist

end ShrincsGolfCandidate.F5_2871.SecCoverage
