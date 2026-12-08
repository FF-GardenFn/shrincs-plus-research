import ShrincsGolfCandidate.F5_2871.Salt97.SplitPresample
import ShrincsGolfCandidate.F5_2871.Salt97.SplitOneStep

/-! SALT97 split.

The flag-overflow bound on the observed game, from P3 and
S2'. Two bridges: the observer's (value, state) is the plain run of `tapeImpl97`,
and with an empty digest tape `tapeImpl97` is `programmed97` (the tape stays empty: `sign97 … []` returns `[]`).

Keep every helper `private` so the merge into `Assembly97` stays conflict-free. -/

namespace ShrincsGolfCandidate.F5_2871.SecFinish.Salt97Laws

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec SecCodec BgsCode BgsCover
open SecPlantedTransfer
open SecPlanting (Words structuredQueries)
open SecObserve97 Salt97.FlagStep Salt97.Sign97 Salt97.Program97
open SecBlindGame (Address)
open scoped ENNReal

set_option linter.constructorNameAsVariable false

variable {tgt : Nat → Nat}

private theorem br_bind_congr_supp {β γ : Type} (p : ProbComp β) (f g : β → ProbComp γ)
    (h : ∀ b ∈ support p, 𝒮[f b] = 𝒮[g b]) : 𝒮[p >>= f] = 𝒮[p >>= g] := by
  apply evalSPMF_ext
  intro c
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  refine tsum_congr fun b => ?_
  by_cases hb : b ∈ support p
  · congr 1
    simp only [probOutput_def, h b hb]
  · rw [probOutput_eq_zero_of_not_mem_support hb, zero_mul, zero_mul]

private theorem br_prEq {β : Type} {p q : ProbComp β} (h : 𝒮[p] = 𝒮[q]) (E : β → Prop) :
    Pr[E | p] = Pr[E | q] := by
  simp only [probEvent_def, h]

/-- **Bridge 1.** The observer's value and state have the law of the plain flagged run. -/
theorem observe97_run {α : Type} (h : List HMsgDecoded) (p : OracleComp SecAdvance.TapeSpec α) (s : TapeState97) :
    𝒮[(fun z : Observed97 α => (z.value, z.state)) <$> (observe97 tgt) h p s] =
    𝒮[(simulateQ (tapeImpl97 tgt) p).run s] := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp [observe97_pure]
  | query_bind q k ih =>
    rw [observe97_query_bind, map_bind, run_simulateQ_query_bind]
    change 𝒮[(step97 tgt) q s >>= fun x => (fun z : Observed97 α => (z.value, z.state)) <$>
        ((record97 tgt) h s x.2 q x.1 <$> (observe97 tgt) h (k x.1) x.2)] =
      𝒮[(step97 tgt) q s >>= fun x => (simulateQ (tapeImpl97 tgt) (k x.1)).run x.2]
    refine evalSPMF_bind_congr' _ fun x => ?_
    rw [Functor.map_map]
    exact ih x.1 x.2

/-- **Bridge 2.** With an empty digest tape the tape handler is the single handler `programmed97` (P3's game). -/
theorem tapeImpl97_nil {α : Type} (p : OracleComp SecAdvance.TapeSpec α) (s : State97 Salt) :
    𝒮[(simulateQ (tapeImpl97 tgt) p).run (s, [])] =
    𝒮[(fun z : α × State97 Salt => (z.1, (z.2, ([] : List (BitVec 256))))) <$>
        (simulateQ (programmed97 tgt) p).run s] := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, map_bind]
    cases q with
    | inl q =>
      change 𝒮[((fun z => (z.1, z.2, ([] : List (BitVec 256)))) <$> ((programmed97 tgt) (.inl q)).run s) >>= fun x =>
          (simulateQ (tapeImpl97 tgt) (k x.1)).run x.2] =
        𝒮[((programmed97 tgt) (.inl q)).run s >>= fun x =>
          (fun z : α × State97 Salt => (z.1, (z.2, ([] : List (BitVec 256))))) <$>
            (simulateQ (programmed97 tgt) (k x.1)).run x.2]
      rw [bind_map_left]
      exact evalSPMF_bind_congr' _ fun x => ih x.1 x.2
    | inr m =>
      change 𝒮[(sign97 tgt s m []) >>= fun x => (simulateQ (tapeImpl97 tgt) (k x.1)).run x.2] =
        𝒮[((fun z => (z.1, z.2.1)) <$> sign97 tgt s m []) >>= fun x =>
          (fun z : α × State97 Salt => (z.1, (z.2, ([] : List (BitVec 256))))) <$>
            (simulateQ (programmed97 tgt) (k x.1)).run x.2]
      rw [bind_map_left]
      refine br_bind_congr_supp _ _ _ fun x hx => ?_
      have ht : x.2.2 = [] := by
        rcases sign97_tape s m [] x hx with h | ⟨d, hd⟩
        · exact h
        · cases hd
      have hx2 : x.2 = (x.2.1, []) := Prod.ext rfl ht
      rw [hx2]
      exact ih x.1 x.2.1

/-- **The flag-cap overflow on the observed game**. `fm` is P3
(`flags_FMHyp_E tgt (tapeBlindGame g hi a Q) (Q - KEYGEN_CALLS) (tapeBlindGame_tag3 …)`); then `presample97` (with
`n = LIFETIME`, `k = EARLY_CAP`), the two bridges and `flag_overflow_of_FM`. -/
theorem salt97_overflow (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address) (a : F5Adversary)
    (Q : Nat) (small : Q ≤ 2 ^ 127)
    (fm : Salt97.EarlyTail.FMHyp ((simulateQ (programmed97 tgt) (tapeBlindGame g hi a Q)).run (init97 [] []))
      (fun z => z.2.count) (Q - KEYGEN_CALLS) (qHit tgt)) :
    Pr[fun z => Salt97.EARLY_CAP < flagCount z | (sampleObservedGame97 tgt) g hi a Q] ≤ ((2 : ℝ≥0∞) ^ 367)⁻¹ := by
  classical
  have hobs : ∀ d e : List (BitVec 256),
      𝒮[(fun z : ObservedGame97 => (z.value, forget97 tgt z.state.1)) <$>
          (observe97 tgt) (capHistory d e) (tapeBlindGame g hi a Q) (init97 d e, d)] =
      𝒮[(fun z : ((Option GameOutput × BlindGameState) × BindingState) × TapeState97 => (z.1, forget97 tgt z.2.1)) <$>
          (simulateQ (tapeImpl97 tgt) (tapeBlindGame g hi a Q)).run (init97 d e, d)] := by
    intro d e
    have h1 := observe97_run (tgt := tgt) (capHistory d e) (tapeBlindGame g hi a Q) (init97 d e, d)
    have h2 : 𝒮[(fun w : ((Option GameOutput × BlindGameState) × BindingState) × TapeState97 =>
          (w.1, forget97 tgt w.2.1)) <$>
        ((fun z : ObservedGame97 => (z.value, z.state)) <$>
          (observe97 tgt) (capHistory d e) (tapeBlindGame g hi a Q) (init97 d e, d))] =
      𝒮[(fun w : ((Option GameOutput × BlindGameState) × BindingState) × TapeState97 =>
          (w.1, forget97 tgt w.2.1)) <$>
          (simulateQ (tapeImpl97 tgt) (tapeBlindGame g hi a Q)).run (init97 d e, d)] := by
      rw [evalSPMF_map, h1, ← evalSPMF_map]
    rw [Functor.map_map] at h2
    exact h2
  have hgame : 𝒮[(fun z : ObservedGame97 => (z.value, forget97 tgt z.state.1)) <$>
        (sampleObservedGame97 tgt) g hi a Q] =
      𝒮[sampleEarly tgt LIFETIME >>= fun d => sampleEarly tgt Salt97.EARLY_CAP >>= fun e =>
        (fun z : ((Option GameOutput × BlindGameState) × BindingState) × TapeState97 => (z.1, forget97 tgt z.2.1)) <$>
          (simulateQ (tapeImpl97 tgt) (tapeBlindGame g hi a Q)).run (init97 d e, d)] := by
    unfold sampleObservedGame97
    simp only [map_bind]
    refine evalSPMF_bind_congr' _ fun d => ?_
    refine evalSPMF_bind_congr' _ fun e => ?_
    exact hobs d e
  have hpre := presample97 (tgt := tgt) (tapeBlindGame g hi a Q) LIFETIME Salt97.EARLY_CAP
  have hnil := tapeImpl97_nil (tgt := tgt) (tapeBlindGame g hi a Q) (init97 [] [])
  calc Pr[fun z => Salt97.EARLY_CAP < flagCount z | (sampleObservedGame97 tgt) g hi a Q]
      = Pr[fun w => Salt97.EARLY_CAP < w.2.2.2.2 |
          (fun z : ObservedGame97 => (z.value, forget97 tgt z.state.1)) <$> (sampleObservedGame97 tgt) g hi a Q] := by
        rw [probEvent_map]; rfl
    _ = Pr[fun w => Salt97.EARLY_CAP < w.2.2.2.2 |
          (fun z : ((Option GameOutput × BlindGameState) × BindingState) × TapeState97 => (z.1, forget97 tgt z.2.1)) <$>
            (simulateQ (tapeImpl97 tgt) (tapeBlindGame g hi a Q)).run (init97 [] [], [])] :=
        (br_prEq hgame _).trans (br_prEq hpre.symm _)
    _ = Pr[fun z => Salt97.EARLY_CAP < z.2.1.count |
          (simulateQ (tapeImpl97 tgt) (tapeBlindGame g hi a Q)).run (init97 [] [], [])] := by
        rw [probEvent_map]; rfl
    _ = Pr[fun z => Salt97.EARLY_CAP < z.2.1.count |
          (fun z : ((Option GameOutput × BlindGameState) × BindingState) × State97 Salt =>
            (z.1, (z.2, ([] : List (BitVec 256))))) <$>
            (simulateQ (programmed97 tgt) (tapeBlindGame g hi a Q)).run (init97 [] [])] := br_prEq hnil _
    _ = Pr[fun z => Salt97.EARLY_CAP < z.2.count |
          (simulateQ (programmed97 tgt) (tapeBlindGame g hi a Q)).run (init97 [] [])] := by
        rw [probEvent_map]; rfl
    _ ≤ _ := flag_overflow_of_FM Q small fm

#print axioms observe97_run
#print axioms tapeImpl97_nil
#print axioms salt97_overflow

end ShrincsGolfCandidate.F5_2871.SecFinish.Salt97Laws
