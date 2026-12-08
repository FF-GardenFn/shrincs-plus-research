import ShrincsGolfCandidate.F5_2871.CarryFacts
import ShrincsGolfCandidate.F5_2871.SecTransfer
import ShrincsGolfCandidate.F5_2871.SecAdvance
import ShrincsGolfCandidate.F5_2871.SecCoverage

/-!
# F5_2871 Security: Transfer to the Ideal Game and Per-Call Budget (`S = 2,871 B`)

Parameterized over `(layout, image)` via `f5Sub layout image`, with `F5_2871` pure-additive
Fermat-5 rates:
- key guess at `risk = 2^-128`,
- folded-salt advance fee `rHi` and coverage `rLo` per raw `H_MSG` query,
- blind-game binding bill `rHi + pairRisk` per public query,
- combined total `≤ Q / 2^127` (`Rates.combine_f5`).
-/

namespace ShrincsGolfCandidate.F5_2871.Security

open ShrincsGolf OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871
open Requests Spec Wire SecCodec SecAdvance SecCoverage Rates
open scoped ENNReal

set_option linter.constructorNameAsVariable false

-- gate target of the signer's walk (fixed by the key and the tree answers)
variable {tgt : Nat → Nat}

/-- Billed hash-call lower-bound refinement interface for `F5_2871`. -/
def F5CallsLowerBound (layout : Layout) (image : Program → Riscv.Image) : Prop :=
  (∀ h sk, Spec.KEYGEN_CALLS ≤ Spec.hashCalls h ((f5Sub layout image).run .keygen sk)) ∧
  (∀ h sk msg, Spec.signCallsF h sk msg ≤ Spec.hashCalls h ((f5Sub layout image).run .sign (sk, msg))) ∧
  (∀ h msg pk sig, Spec.verifyWireCallsF h msg sig ≤
    Spec.hashCalls h ((f5Sub layout image).run .verify (msg, pk, sig)))

/-- The fixed-oracle `F5_2871` functions, with the costs used by the reduction. -/
def entries (h : Hash) : SecTransfer.Entries { signature := SIG_BYTES }
  | .keygen, sk => (some (Spec.keygenF h sk), Spec.KEYGEN_CALLS)
  | .sign, (sk, msg) => ((Spec.signStructF h sk msg).map WireCodec.encodeSig, Spec.signCallsF h sk msg)
  | .verify, (msg, pk, sig) =>
    (if Spec.verifyWireF h pk msg sig then some () else none, Spec.verifyWireCallsF h msg sig)

attribute [local irreducible] Submission.run Spec.keygenF Spec.signStructF
  Spec.verifyStructF Spec.signCallsF Spec.verifyCallsF

private theorem calls_eq {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    SecTransfer.calls h p = Spec.hashCalls h p := rfl

private theorem refines_entries {layout : Layout} {image : Program → Riscv.Image}
    (href : F5OutputRefines layout image) (hcalls : F5CallsLowerBound layout image)
    (h : Hash) : SecTransfer.EntryRefines h (f5Sub layout image) (entries h) := by
  intro p input
  rw [calls_eq]
  cases p with
  | keygen => exact ⟨href.1 h input, hcalls.1 h input⟩
  | sign =>
    obtain ⟨sk, msg⟩ := input
    exact ⟨href.2.1 h sk msg, hcalls.2.1 h sk msg⟩
  | verify =>
    obtain ⟨msg, pk, sig⟩ := input
    exact ⟨href.2.2 h msg pk sig, hcalls.2.2 h msg pk sig⟩

/-- Transfer the measured RV64IM win event to the ideal fixed-answer programs. -/
theorem experiment_dom {layout : Layout} {image : Program → Riscv.Image}
    (href : F5OutputRefines layout image) (hcalls : F5CallsLowerBound layout image)
    (a : Adversary (f5Sub layout image).sizes) (extra : Finset Query) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | (f5Sub layout image).securityExperiment a] ≤
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
        SecTransfer.idealExperiment (f5Sub layout image) entries a extra] :=
  SecTransfer.idealExperiment_dom (f5Sub layout image) entries (refines_entries href hcalls) a extra Q

/-- A call budget below the key-generation charge leaves no winning runs. -/
theorem security_below_keygen {layout : Layout} {image : Program → Riscv.Image}
    (href : F5OutputRefines layout image) (hcalls : F5CallsLowerBound layout image)
    (a : Adversary (f5Sub layout image).sizes) (Q : Nat) (small : Q < Spec.KEYGEN_CALLS) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | (f5Sub layout image).securityExperiment a] = 0 := by
  apply le_antisymm _ zero_le
  refine (experiment_dom href hcalls a ∅ Q).trans ?_
  unfold SecTransfer.idealExperiment
  rw [probEvent_bind_eq_expectedValue]
  refine (expectedValue_mono _ (fun g => le_of_eq (probEvent_eq_zero_iff.mpr ?_))).trans_eq
    (by simp [expectedValue])
  intro r hr hrWin
  exact (not_le_of_gt small)
    ((SecTransfer.specGame_keygen_cost _ _ a Spec.KEYGEN_CALLS (fun _ => le_rfl) r hr).trans hrWin.2)

private def packNode16 (n : Node) : BitVec 128 := n.2 ++ n.1
private def unpackNode16 (x : BitVec 128) : Node := (x.extractLsb' 0 64, x.extractLsb' 64 64)

private theorem unpackNode16_packNode16 (n : Node) : unpackNode16 (packNode16 n) = n := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [unpackNode16, packNode16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi,
      ↓reduceIte, decide_true, Bool.true_and, Nat.zero_add]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hnot : ¬ (64 + i < 64) := by omega
    simp only [unpackNode16, packNode16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi,
      hnot, ↓reduceIte, decide_true, Bool.true_and, Nat.add_sub_cancel_left]

private theorem pack_loNode (x : BitVec 256) : packNode16 (Spec.skSeedOf x) = x.extractLsb' 0 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [packNode16, Spec.skSeedOf, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi]
  split <;> rename_i hh
  · simp [hh]
  · have hb : i - 64 < 64 := by omega
    have he : 64 + (i - 64) = i := by omega
    simp [hb, he]

private theorem pack_hiNode (x : BitVec 256) : packNode16 (Spec.skPrfOf x) = x.extractLsb' 128 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [packNode16, Spec.skPrfOf, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi]
  split <;> rename_i hh
  · simp [hh]
  · have hb : i - 64 < 64 := by omega
    have he : 192 + (i - 64) = 128 + i := by omega
    simp [hb, he]

private theorem uniform_loNode (target : Node) :
    Pr[fun x : BitVec 256 => Spec.skSeedOf x = target | ($ᵗ BitVec 256)] = risk := by
  have he (x : BitVec 256) :
      Spec.skSeedOf x = target ↔ x.extractLsb' 0 128 = packNode16 target := by
    rw [← pack_loNode]
    exact ⟨congrArg _, fun h => by
      simpa only [unpackNode16_packNode16] using congrArg unpackNode16 h⟩
  simp only [he]
  exact BlindCore.uniform_low_answer _

private theorem uniform_hiNode (target : Node) :
    Pr[fun x : BitVec 256 => Spec.skPrfOf x = target | ($ᵗ BitVec 256)] = risk := by
  have he (x : BitVec 256) :
      Spec.skPrfOf x = target ↔ x.extractLsb' 128 128 = packNode16 target := by
    rw [← pack_hiNode]
    exact ⟨congrArg _, fun h => by
      simpa only [unpackNode16_packNode16] using congrArg unpackNode16 h⟩
  simp only [he]
  exact BlindCore.uniform_high_answer _

def SeedRequest (sk : SecretKey) (q : Query) : Prop :=
  tagOf q = 1 ∧ queryNode q 2 = Spec.skSeedOf sk

def SecretRequest (sk : SecretKey) (q : Query) : Prop :=
  SeedRequest sk q ∨ ∃ m, reqPrfMsg (Spec.skPrfOf sk) m = q

noncomputable def keyRate (q : Query) : ENNReal :=
  if tagOf q = 1 ∨ tagOf q = 2 then risk else 0

noncomputable def bindingRate (q : Query) : ENNReal :=
  if tagOf q = 0 then rHi + pairRisk else 0

theorem key_guess (q : Query) :
    Pr[fun sk : SecretKey => SecretRequest sk q | ($ᵗ SecretKey)] ≤ keyRate q := by
  by_cases h1 : tagOf q = 1
  · rw [keyRate, if_pos (Or.inl h1)]
    refine (probEvent_mono ?_).trans (uniform_loNode (queryNode q 2)).le
    intro sk _ hs
    rcases hs with hs | ⟨m, rfl⟩
    · exact hs.2.symm
    · rw [tagOf_reqPrfMsg] at h1; cases h1
  · by_cases h2 : tagOf q = 2
    · rw [keyRate, if_pos (Or.inr h2)]
      refine (probEvent_mono ?_).trans (uniform_hiNode (queryNode q 2)).le
      intro sk _ hs
      rcases hs with hs | ⟨m, rfl⟩
      · exact (h1 hs.1).elim
      · symm
        exact queryNode_qBlock1_2 2#64 0#64 (Spec.skPrfOf sk)
          (m.extractLsb' 0 64, m.extractLsb' 64 64)
          (m.extractLsb' 128 64, m.extractLsb' 192 64)
    · have h (sk : SecretKey) : ¬ SecretRequest sk q := by
        rintro (hs | ⟨m, rfl⟩)
        · exact h1 hs.1
        · exact h2 (tagOf_reqPrfMsg _ _)
      simp [keyRate, h1, h2, h]

theorem one_call_precise_rates (q : Query) :
    keyRate q + advanceRate q + bindingRate q ≤ rHi + pairRisk := by
  by_cases h0 : tagOf q = 0
  · simp [keyRate, advanceRate, bindingRate, h0]
  · by_cases h1 : tagOf q = 1
    · simpa [keyRate, advanceRate, bindingRate, h1] using risk_le_rHi.trans le_self_add
    · by_cases h2 : tagOf q = 2
      · simpa [keyRate, advanceRate, bindingRate, h2] using risk_le_rHi.trans le_self_add
      · by_cases h3 : tagOf q = 3
        · simpa [keyRate, advanceRate, bindingRate, h0, h1, h2, h3] using
            (le_self_add : rHi ≤ rHi + pairRisk)
        · simp [keyRate, advanceRate, bindingRate, h0, h1, h2, h3]

theorem precise_trace_rates (qs : List Query) :
    (qs.map keyRate).sum + (qs.map advanceRate).sum + (qs.map bindingRate).sum ≤
      (qs.length : ENNReal) * (rHi + pairRisk) := by
  simp only [← List.sum_map_add]
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    rw [add_comm ((qs.length : ENNReal) * (rHi + pairRisk))]
    exact add_le_add (one_call_precise_rates q) ih

theorem key_trace (qs : List Query) :
    Pr[fun sk : SecretKey => ∃ q ∈ qs, SecretRequest sk q | ($ᵗ SecretKey)] ≤
      (qs.map keyRate).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
    exact (probEvent_or_le _ _ _).trans (add_le_add (key_guess q) ih)

theorem key_trace_bound {α : Type} (p : ProbComp α) (qs : α → List Query) :
    Pr[fun z : α × SecretKey => ∃ q ∈ qs z.1, SecretRequest z.2 q |
      (p >>= fun z => (fun sk => (z, sk)) <$> ($ᵗ SecretKey))] ≤
      expectedValue p (fun z => ((qs z).map keyRate).sum) := by
  rw [probEvent_bind_eq_expectedValue]
  apply expectedValue_mono
  intro z
  rw [probEvent_map]
  exact key_trace (qs z)

private theorem keygen_charged : 2 ≤ Spec.KEYGEN_CALLS := by decide

/-- Sum the deterministic rates on the bounded adaptive trace and use
    the separate mean coverage bound for the signing tape. -/
theorem trace_risk_bound_precise {α : Type} (p : ProbComp α) (qs : α → List Query) (Q : Nat)
    (enough : Spec.KEYGEN_CALLS ≤ Q) (small : Q < 2 ^ 127)
    (bounded : ∀ z ∈ support p, (qs z).length ≤ Q - Spec.KEYGEN_CALLS)
    (key advance coverage binding : α → Prop)
    (hk : Pr[key | p] ≤ expectedValue p (fun z => ((qs z).map keyRate).sum))
    (ha : Pr[advance | p] ≤ expectedValue p (fun z => ((qs z).map advanceRate).sum))
    (hb : Pr[binding | p] ≤ expectedValue p (fun z => ((qs z).map bindingRate).sum))
    (hc : Pr[coverage | p] ≤ (Q : ENNReal) * rLo) :
    Pr[fun z => ((key z ∨ advance z) ∨ binding z) ∨ coverage z | p] ≤
      (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  have charged : Pr[key | p] + Pr[advance | p] + Pr[binding | p] ≤
      ((Q - Spec.KEYGEN_CALLS : Nat) : ENNReal) * (rHi + pairRisk) := by
    refine (add_le_add (add_le_add hk ha) hb).trans ?_
    simp only [← expectedValue_add]
    refine (expectedValue_mono_of_support (fun z hz => (precise_trace_rates (qs z)).trans ?_)).trans_eq
      (SecCoverage.mean_const p _)
    exact mul_le_mul' (by exact_mod_cast bounded z hz) le_rfl
  calc
    _ ≤ Pr[fun z => (key z ∨ advance z) ∨ binding z | p] + Pr[coverage | p] :=
      probEvent_or_le _ _ _
    _ ≤ Pr[key | p] + Pr[advance | p] + Pr[binding | p] + Pr[coverage | p] :=
      add_le_add ((probEvent_or_le _ _ _).trans (add_le_add (probEvent_or_le _ _ _) le_rfl)) le_rfl
    _ ≤ _ := by
      rw [SECURITY_BITS]
      exact combine_f5 Q Spec.KEYGEN_CALLS enough small keygen_charged charged hc

/-- Average the conditional coverage loss over an independent signing history. -/
theorem coverage_tape_bound {α : Type} (n Q : Nat) (lifetime : n ≤ LIFETIME)
    (run : List BgsCode.HMsgDecoded → ProbComp α) (covered : α → Prop)
    (charge : ∀ history, Pr[covered | run history] ≤ (Q : ENNReal) * (density tgt) history) :
    Pr[covered | (List.ofFn <$> ($ᵗ (Fin n → BgsCode.HMsgDecoded))) >>= run] ≤
      (Q : ENNReal) * rLo := by
  let histories := List.ofFn <$> ($ᵗ (Fin n → BgsCode.HMsgDecoded))
  rw [probEvent_bind_eq_expectedValue]
  refine (expectedValue_mono _ charge).trans ?_
  have factor : expectedValue histories (fun history => (Q : ENNReal) * (density tgt) history) =
      (Q : ENNReal) * expectedValue histories (density tgt) := by
    rw [expectedValue, expectedValue, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun history => mul_left_comm _ _ _
  change expectedValue histories (fun history => (Q : ENNReal) * (density tgt) history) ≤ _
  rw [factor]
  exact mul_le_mul' le_rfl (mean_density f5_coverageBound n lifetime)

end ShrincsGolfCandidate.F5_2871.Security
