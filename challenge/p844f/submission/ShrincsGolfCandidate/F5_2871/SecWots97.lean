import ShrincsGolfCandidate.F5_2871.SecBind97
import ShrincsGolfCandidate.F5_2871.SecFootprint97
import ShrincsGolfCandidate.F5_2871.SecFinishWots

/-! SALT97 monitor part [wots] (frozen statement): the WOTS charge of the flagged observed game (counterpart of
`observedWots_charge`, through `compiledGame97` as in `bindingFlag97_charge`). -/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec BgsCode
open SecObserve97 Salt97.Program97
open SecBlindGame (Address)
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512
set_option linter.constructorNameAsVariable false

variable {tgt : Nat → Nat}

open private expectedValue_map from ShrincsGolfCandidate.F5_2871.BlindCore in
theorem compiledStep97_wots (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (hist : List HMsgDecoded) (q : GameSpec.Domain) (s : BlindGameState)
    (ts : TapeState97) (b : BindingState) (E : Finset Query)
    (cover : SecTransfer.footprint ((simulateQ (SecFinalTransfer.worldMonitor g)
      ((compileTape97 tgt) hist ((blindStep tgt) hi q s) ts)).run b) ⊆ E) :
    let p := ((simulateQ (BlindCore.monitor g) ((compileTape97 tgt) hist ((blindStep tgt) hi q s) ts)).run b)
    expectedValue p (fun x => wotsPotential g E x.1.value.2.circuit.cache)
        ≤ wotsPotential g E s.circuit.cache + stepFee q s ∧
      ∀ x ∈ support p, wotsFee x.1.value.2 = wotsFee s + stepFee q s := by
  classical
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [blindStep, ← map_eq_pure_bind, compileTape97_map, simulateQ_map, StateT.run_map,
      expectedValue_map, stepFee, add_zero, SecCoverage.mean_const, le_rfl, support_map, true_and]
    rintro _ ⟨_, _, rfl⟩
    rfl
  · by_cases room : s.remaining = 0
    · simp only [blindStep, room, if_true, compileTape97_pure, simulateQ_pure, StateT.run_pure,
        SecCoverage.mean_pure, stepFee, add_zero, le_rfl, mem_support_pure_iff, true_and]
      rintro _ rfl
      rfl
    · by_cases tag : tagOf q = 3
      · have fee : wotsRate q = 0 := by simp only [wotsRate, tag, reduceCtorEq, false_and, if_false]
        simp only [blindStep, room, tag, if_false, if_true, ← map_eq_pure_bind, compileTape97_map,
          simulateQ_map, StateT.run_map, expectedValue_map, stepFee, fee, add_zero,
          SecCoverage.mean_const, le_rfl, support_map, true_and]
        rintro _ ⟨_, _, rfl⟩
        simp only [wotsFee, List.map_cons, List.sum_cons, fee, zero_add]
      · simp only [blindStep, room, tag, if_false, ← map_eq_pure_bind, compileTape97_map,
          compileTape97_liftBlind, Functor.map_map] at cover ⊢
        obtain cover := worldRuns_map_sub g _ _ b E cover
        simp only [simulateQ_map, StateT.run_map, expectedValue_map, support_map, stepFee, room, if_false]
        refine ⟨wotsPotential_request g hi q s.circuit b E cover, ?_⟩
        rintro _ ⟨_, _, rfl⟩
        simp only [wotsFee, List.map_cons, List.sum_cons, add_comm]
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [blindStep, cap, if_true, compileTape97_pure, simulateQ_pure, StateT.run_pure,
        SecCoverage.mean_pure, stepFee, add_zero, le_rfl, mem_support_pure_iff, true_and]
      rintro _ rfl
      rfl
    · simp only [blindStep, cap, if_false, compileTape97_bind] at cover ⊢
      have tailCover := (worldRuns_sub g _ _ b E cover).2
      simp only [simulateQ_bind, StateT.run_bind, SecCoverage.mean_bind, mem_support_bind_iff,
        simulateQ_map, StateT.run_map, expectedValue_map, support_map, stepFee, add_zero]
      constructor
      · refine (expectedValue_mono_of_support (fun head ran => ?_)).trans_eq (SecCoverage.mean_const _ _)
        have tail := worldRuns_map_sub g _ _ head.2 E (tailCover head ran)
        rw [compileTape97_liftBlind] at tail
        have signCover := (worldRuns_sub g _ _ head.2 E tail).1
        have known := worldRuns_map_sub g _ _ head.2 E signCover
        rw [compileTape97_liftBlind, simulateQ_map, StateT.run_map, expectedValue_map]
        refine le_trans (expectedValue_mono _ (fun x => ?_))
          (wotsPotential_sign g head.1.value s.circuit head.2 E known)
        split <;> simp only [compileTape97_pure, simulateQ_pure, StateT.run_pure, SecCoverage.mean_pure,
          merge97, signNext, le_rfl]
      · rintro _ ⟨head, _, tail, ran, rfl⟩
        simp only [compileTape97_bind, compileTape97_liftBlind, simulateQ_bind, StateT.run_bind,
          mem_support_bind_iff, simulateQ_map, StateT.run_map, support_map] at ran
        obtain ⟨inner, _, last, ran, rfl⟩ := ran
        split at ran <;> simp only [compileTape97_pure, simulateQ_pure, StateT.run_pure,
          mem_support_pure_iff] at ran <;> subst last <;> rfl

open private expectedValue_map from ShrincsGolfCandidate.F5_2871.BlindCore in
theorem compiledRun97_wots (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (hist : List HMsgDecoded) {α : Type} (p : OracleComp GameSpec α) (s : BlindGameState)
    (ts : TapeState97) (b : BindingState) (E : Finset Query)
    (cover : SecTransfer.footprint ((simulateQ (SecFinalTransfer.worldMonitor g)
      ((compileTape97 tgt) hist ((blindRun tgt) hi p s) ts)).run b) ⊆ E) :
    let m := ((simulateQ (BlindCore.monitor g) ((compileTape97 tgt) hist ((blindRun tgt) hi p s) ts)).run b)
    expectedValue m (fun x => wotsPotential g E x.1.value.2.circuit.cache) + wotsFee s ≤
      wotsPotential g E s.circuit.cache + expectedValue m (fun x => wotsFee x.1.value.2) := by
  induction p using OracleComp.inductionOn generalizing s ts b with
  | pure x =>
    simp only [blindRun, construct_pure, compileTape97_pure, simulateQ_pure, StateT.run_pure,
      SecCoverage.mean_pure, le_rfl]
  | query_bind q f ih =>
    simp only [blindRun, construct_query_bind, compileTape97_bind] at cover ⊢
    obtain ⟨stepCover, tailCover⟩ := worldRuns_sub g _ _ b E cover
    obtain ⟨charged, stepTrace⟩ := compiledStep97_wots g hi hist q s ts b E stepCover
    simp only [simulateQ_bind, StateT.run_bind, SecCoverage.mean_bind, simulateQ_map,
      StateT.run_map, expectedValue_map, merge97]
    let step := ((simulateQ (BlindCore.monitor g) ((compileTape97 tgt) hist ((blindStep tgt) hi q s) ts)).run b)
    let follow (x : Observed97 (Option (GameSpec.Range q) × BlindGameState) × BindingState) :=
      ((simulateQ (BlindCore.monitor g) ((compileTape97 tgt) hist (match x.1.value.1 with
        | none => pure (none, x.1.value.2)
        | some answer => (blindRun tgt) hi (f answer) x.1.value.2) x.1.state)).run x.2)
    let φ (x : Observed97 (Option α × BlindGameState) × BindingState) :=
      wotsPotential g E x.1.value.2.circuit.cache
    let fee (x : Observed97 (Option α × BlindGameState) × BindingState) :=
      wotsFee x.1.value.2
    change expectedValue step (fun x => expectedValue (follow x) φ) + wotsFee s ≤
      wotsPotential g E s.circuit.cache + expectedValue step (fun x => expectedValue (follow x) fee)
    have branch : ∀ x ∈ support step,
        expectedValue (follow x) φ + (wotsFee s + stepFee q s) ≤
          wotsPotential g E x.1.value.2.circuit.cache + expectedValue (follow x) fee := by
      intro x ran
      rw [← stepTrace x ran]
      have tail := worldRuns_map_sub g _ _ x.2 E (tailCover x ran)
      cases answer : x.1.value.1 with
      | none =>
        simp only [follow, answer, compileTape97_pure, simulateQ_pure, StateT.run_pure,
          SecCoverage.mean_pure, φ, fee, le_rfl]
      | some a =>
        simpa only [follow, answer, φ, fee] using
          ih a x.1.value.2 x.1.state x.2 (by simpa only [answer, blindRun] using tail)
    have mean := expectedValue_mono_of_support branch
    simp only [expectedValue_add, SecCoverage.mean_const] at mean
    apply (ENNReal.add_le_add_iff_right (stepFee_finite q s)).mp
    calc
      _ = expectedValue step (fun x => expectedValue (follow x) φ) + (wotsFee s + stepFee q s) :=
        add_assoc _ _ _
      _ ≤ _ := mean
      _ ≤ (wotsPotential g E s.circuit.cache + stepFee q s) +
          expectedValue step (fun x => expectedValue (follow x) fee) := add_le_add charged le_rfl
      _ = _ := add_right_comm _ _ _

open private expectedValue_map from ShrincsGolfCandidate.F5_2871.BlindCore in
theorem compiledGame97_wots (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (Q : Nat) (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address) :
    let b : BindingState := (fun _ => none, false)
    let E := commonQueries layout image a (residualFootprint97 a Q)
    let run := ((simulateQ (BlindCore.monitor g) (compiledGame97 hi a Q)).run b)
    expectedValue run (fun x => wotsPotential g E x.1.value.2.circuit.cache) ≤
      expectedValue run (fun x => wotsFee x.1.value.2) := by
  intro b E run
  obtain ⟨-, tailCover⟩ := worldRuns_sub g _ _ b E (compiledGame97_covered layout image a Q g hi)
  have revealed : ((g keygenRoot, g (topSite7 0), g (topSite7 1)), revealedRecord g (fun _ => none), false) ∈
      support ((simulateQ (BlindCore.monitor g) startReveals).run ((fun _ => none), false)) := by
    rw [startReveals_monitor, mem_support_pure_iff]
  have cov1 := tailCover _ revealed
  let T := tgtOfNodes (g (topSite7 0)) (g (topSite7 1))
  let v0 : BitVec 256 × BitVec 256 × BitVec 256 := (g keygenRoot, g (topSite7 0), g (topSite7 1))
  let b1 : BindingState := (revealedRecord g (fun _ => none), false)
  let s0 : BlindGameState :=
    ⟨⟨startSeen (g keygenRoot) (g (topSite7 0)) (g (topSite7 1)), ∅⟩, Q - KEYGEN_CALLS, [], []⟩
  have inner : ∀ d ∈ support (sampleEarly T LIFETIME), ∀ e ∈ support (sampleEarly T Salt97.EARLY_CAP),
      expectedValue ((simulateQ (BlindCore.monitor g)
          (compiledTail97 T (capHistory d e) hi a Q v0 (init97 d e, d))).run b1)
          (fun x => wotsPotential g E x.1.value.2.circuit.cache) ≤
        expectedValue ((simulateQ (BlindCore.monitor g)
          (compiledTail97 T (capHistory d e) hi a Q v0 (init97 d e, d))).run b1)
          (fun x => wotsFee x.1.value.2) := by
    intro d hd e he
    have c2 := (worldRuns_sub g _ _ b1 E cov1).2 (d, b1) (by
      rw [monitor_coins (BlindCore.monitor g) (fun _ _ => rfl), support_map]
      exact ⟨d, hd, rfl⟩)
    have c3 := (worldRuns_sub g _ _ b1 E c2).2 (e, b1) (by
      rw [monitor_coins (BlindCore.monitor g) (fun _ _ => rfl), support_map]
      exact ⟨e, he, rfl⟩)
    unfold compiledTail97 at c3
    have c4 := worldRuns_map_sub g _ _ b1 E c3
    have bound := compiledRun97_wots g hi (capHistory d e) (queryGame a (packNode16 (merkleWords v0.1))) s0
      (init97 d e, d) b1 E c4
    have fee0 : wotsFee s0 = 0 := by simp [s0, wotsFee]
    have pot0 : wotsPotential g E s0.circuit.cache = 0 := wotsPotential_empty g E
    simp only [fee0, add_zero, pot0, zero_add] at bound
    unfold compiledTail97
    simpa only [simulateQ_map, StateT.run_map, expectedValue_map, Function.comp_def, merge97] using bound
  have hrun : run = sampleEarly T LIFETIME >>= fun d => sampleEarly T Salt97.EARLY_CAP >>= fun e =>
      (simulateQ (BlindCore.monitor g) (compiledTail97 T (capHistory d e) hi a Q v0 (init97 d e, d))).run b1 := by
    simp only [run, b, compiledGame97, simulateQ_bind, StateT.run_bind, startReveals_monitor, pure_bind,
      monitor_coins (BlindCore.monitor g) (fun _ _ => rfl), bind_map_left]
    rfl
  rw [hrun, SecCoverage.mean_bind, SecCoverage.mean_bind]
  refine expectedValue_mono_of_support (fun d hd => ?_)
  rw [SecCoverage.mean_bind, SecCoverage.mean_bind]
  exact expectedValue_mono_of_support (fun e he => inner d hd e he)

open private expectedValue_map from ShrincsGolfCandidate.F5_2871.BlindCore in
theorem observedWots97_charge (layout : Layout) (image : Program → Riscv.Image) (a : F5Adversary) (Q : Nat) :
    Pr[observedWots97 | observedWithKey97 a Q] ≤
      expectedValue (observedWithKey97 a Q) (fun z => ((observedTrace97 z).map wotsRate).sum) := by
  classical
  simp only [observedWithKey97, sampleObservedWorld97, SecCoverage.mean_bind,
    SecCoverage.mean_pure, expectedValue_map, probEvent_bind_eq_expectedValue, probEvent_pure,
    probEvent_map, observedWots97, observedTrace97, SecCoverage.mean_const]
  apply expectedValue_mono
  intro g
  let E := commonQueries layout image a (residualFootprint97 a Q)
  simp only [compiledGame97_law g (fun _ => 0) a Q, expectedValue_map, Function.comp_apply, moveMonitor97,
    SecCoverage.mean_const]
  refine le_trans (expectedValue_mono _ (fun x => ?_)) (compiledGame97_wots layout image a Q g (fun _ => 0))
  rw [← SecCoverage.mean_indicator]
  refine (expectedValue_mono _ (fun sk => ?_)).trans_eq (SecCoverage.mean_const _ _)
  split
  · rename_i hit
    obtain ⟨q, _, threat⟩ := hit
    exact wotsPotential_hit g E _ q threat
  · exact zero_le

end ShrincsGolfCandidate.F5_2871.SecFinish
