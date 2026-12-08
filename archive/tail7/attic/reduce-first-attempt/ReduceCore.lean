import ShrincsGolfCandidate.Tail7.Security.ReduceWrap

/-!
# Tail7 security, package `Reduce`: the facts, the games after the key, the final verification

`Reduce.lean` is the package entry; see its header for the plan.
-/

namespace ShrincsGolfCandidate.Tail7.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Tail7
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 200000

-- As in `FiniteTable`: never unfold a footprint (its coin branches range over all answers).
attribute [local irreducible] footprint
-- Never unfold the programs themselves: every step below works on their outputs and call counts.
attribute [local irreducible] keygenIdeal7 signIdeal7 verifyIdeal7 keygenIdeal signIdeal verifyIdeal

/-! ### 5. The per-oracle core -/

/-- The facts the reduction consumes, proved by the `Static` and `Complete` packages. -/
structure ReduceFacts (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES)) :
    Prop where
  hInv : ∀ c : Nat, c < 2 ^ 64 → Function.Involutive (swapQ c)
  hWin : ∀ (h : Hash) (s : BitVec 128) (c : Nat), c < SEARCH_CAP →
    (winner h s = some c ↔ Fpar c (swapHash c h) s)
  hFpar : ∀ (c : Nat) (h : Hash) (s : BitVec 128), evalWithAnswerFn h (fparM c s) = decide (Fpar c h s)
  hKg : ∀ (h : Hash) (sk : SecretKey) (c : Nat), winner h (skSeedOf sk) = some c →
    evalWithAnswerFn h (keygenIdeal7 sk) = evalWithAnswerFn (swapHash c h) (keygenIdeal sk)
  hKgNone : ∀ (h : Hash) (sk : SecretKey), winner h (skSeedOf sk) = none →
    evalWithAnswerFn h (keygenIdeal7 sk) = none
  hSg : ∀ (h : Hash) (sk : SecretKey) (m : Message) (c : Nat), winner h (skSeedOf sk) = some c →
    evalWithAnswerFn h (signIdeal7 (sk, m)) = (evalWithAnswerFn (swapHash c h) (signIdeal (sk, m))).map dropByte
  hKgCalls : ∀ (h : Hash) (sk : SecretKey), 392639 ≤ calls h (keygenIdeal7 sk)
  hVf : ∀ (h : Hash) (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES),
    evalWithAnswerFn h (verifyIdeal7 (m, pk, s)) =
      evalWithAnswerFn h (verifyIdeal (m, pk, evalWithAnswerFn h (completeM m s)))
  hVfSwap : ∀ (c : Nat) (h : Hash) (x : Message × PublicKey × Bytes S_BYTES),
    evalWithAnswerFn (swapHash c h) (verifyIdeal x) = evalWithAnswerFn h (verifyIdeal x)
  hCmSwap : ∀ (c : Nat) (h : Hash) (m : Message) (s : Bytes S7_BYTES),
    evalWithAnswerFn (swapHash c h) (completeM m s) = evalWithAnswerFn h (completeM m s)
  hDrop : ∀ (h : Hash) (m : Message) (s : Bytes S7_BYTES), dropByte (evalWithAnswerFn h (completeM m s)) = s
  hCmCalls : ∀ (h : Hash) (m : Message) (s : Bytes S7_BYTES), calls h (completeM m s) ≤ 2367

/-- The weighted parent theorem at the meeting point (`WeightGame.lean`), a hypothesis here. -/
def WPT : Prop :=
  ∀ (adv : Adversary bgs4Sizes) (Q c : Nat), 1 ≤ Q → Q ≤ 2 ^ 127 → c < SEARCH_CAP →
    Pr[= true | (simulateQ shared (gameTrimmedW idealProgram Q adv c)).run' ∅] ≤
      ((Q : ℝ≥0∞) / 2 ^ 127) * Pr[= true | (simulateQ shared (fparGame c)).run' ∅]

/-- The tail of `game` after the key draw. -/
def gameWithSk {sizes : Sizes} (programs : Programs sizes) (adv : Adversary sizes) (sk : SecretKey) :
    OracleComp World Bool := do
  let some pk ← liftM (programs .keygen sk) | return false
  let (final, log) ← interact programs sk adv pk
  let some forgery := final | return false
  let forged ← liftM (checkForgery programs pk log forgery)
  return decide log.WithinLifetime && forged

theorem game_eq_bind {sizes : Sizes} (programs : Programs sizes) (adv : Adversary sizes) :
    game programs adv =
      (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) >>= fun sk =>
        gameWithSk programs adv sk := rfl

/-- The game handlers of a program family (`gameHandlers` in `FiniteTable`). -/
abbrev handlersOf {sizes : Sizes} (P : Programs sizes) (sk : SecretKey) :=
  QueryImpl.ofLift World (WriterT (SigningLog sizes) (OracleComp World)) + signingOracle P sk

/-- A parent signing log read as a Tail7 log: each answer through `dropByte`. -/
def mapLog (log : SigningLog bgs4Sizes) : SigningLog sizes7 :=
  log.map fun e => ⟨e.1, Option.map dropByte e.2⟩

@[simp] theorem mapLog_nil : mapLog [] = [] := rfl

theorem mapLog_append (l₁ l₂ : SigningLog bgs4Sizes) : mapLog (l₁ ++ l₂) = mapLog l₁ ++ mapLog l₂ :=
  List.map_append ..

theorem mapLog_singleton (msg : Message) (a : Option (Bytes S_BYTES)) :
    mapLog [⟨msg, a⟩] = [⟨msg, Option.map dropByte a⟩] := rfl

@[simp] theorem mapLog_length (l : SigningLog bgs4Sizes) : (mapLog l).length = l.length :=
  List.length_map ..

theorem contains_mapLog (l : SigningLog bgs4Sizes) (m : Message) (t : Bytes S_BYTES)
    (hc : l.Contains m t) : (mapLog l).Contains m (dropByte t) := by
  obtain ⟨e, he, h1, h2⟩ := hc
  refine ⟨⟨e.1, Option.map dropByte e.2⟩, List.mem_map.mpr ⟨e, he, rfl⟩, h1, ?_⟩
  show Option.map dropByte e.2 = some (dropByte t)
  simp [h2]

/-! Everything from here to `Reduce.lean` is generic in the two program families `P7` (Tail7's) and `PP`
(the parent's), as the parent's `Trim.lean` is: the kernel then never unfolds a program body. The ideal
programs are substituted only in `Reduce.lean`. -/

/-- Tail7's game after the interaction (the parent's `km` in `fixed_real_le_trimmed`). -/
def km7 (P7 : Programs sizes7) (h : Hash) (pk : PublicKey) (Q : Nat)
    (r : (Option (Forgery sizes7) × SigningLog sizes7) × Nat) : ProbComp Bool :=
  match r.1.1 with
  | none => pure false
  | some forgery =>
      pure ((decide r.1.2.WithinLifetime && evalWithAnswerFn h (checkForgery P7 pk r.1.2 forgery)) &&
        decide (r.2 + calls h (checkForgery P7 pk r.1.2 forgery) ≤ Q))

/-- The trimmed game after the interaction (the parent's `kt`). -/
def ktP (PP : Programs bgs4Sizes) (h : Hash) (pk : PublicKey) :
    Option (Option (Forgery bgs4Sizes) × SigningLog bgs4Sizes × Nat) → ProbComp Bool
  | none => pure false
  | some (none, _, _) => pure false
  | some (some forgery, log, remAfter) =>
      pure (evalWithAnswerFn h (verifyTrimmed PP pk log forgery remAfter))

theorem km7_zero (P7 : Programs sizes7) (h : Hash) (pk : PublicKey) (Q : Nat)
    (r : (Option (Forgery sizes7) × SigningLog sizes7) × Nat)
    (hbad : Q < r.2 ∨ LIFETIME < r.1.2.length) : Pr[= true | km7 P7 h pk Q r] = 0 := by
  rcases r with ⟨⟨x, log⟩, uf⟩
  cases x with
  | none => simp [km7]
  | some f =>
    rcases hbad with hQ | hL
    · have hQ' : Q < uf := hQ
      have : ¬ (uf + calls h (checkForgery P7 pk log f) ≤ Q) := by omega
      simp [km7, this]
    · have hL' : LIFETIME < log.length := hL
      have : ¬ log.WithinLifetime := by unfold SigningLog.WithinLifetime; omega
      simp [km7, this]

theorem bind_km7_zero {γ : Type} (P7 : Programs sizes7) (h : Hash) (pk : PublicKey) (Q : Nat)
    (m : ProbComp γ) (f : γ → (Option (Forgery sizes7) × SigningLog sizes7) × Nat)
    (hbad : ∀ r ∈ support m, Q < (f r).2 ∨ LIFETIME < (f r).1.2.length) :
    Pr[= true | m >>= fun r => km7 P7 h pk Q (f r)] = 0 := by
  rw [probOutput_bind_eq_tsum]
  refine ENNReal.tsum_eq_zero.mpr fun r => ?_
  by_cases hr : r ∈ support m
  · rw [km7_zero P7 h pk Q (f r) (hbad r hr), mul_zero]
  · rw [(probOutput_eq_zero_iff _ _).mpr hr, zero_mul]

theorem eval_verifyTrimmed_true (PP : Programs bgs4Sizes) (h : Hash) (pk : PublicKey)
    (log : SigningLog bgs4Sizes) (fg : Forgery bgs4Sizes) (rem : Nat)
    (hcalls : calls h (PP .verify (fg.message, pk, fg.signature)) ≤ rem)
    (hacc : evalWithAnswerFn h (PP .verify (fg.message, pk, fg.signature)) = some ())
    (hfresh : ¬ log.Contains fg.message fg.signature) :
    evalWithAnswerFn h (verifyTrimmed PP pk log fg rem) = true := by
  unfold verifyTrimmed
  rw [evalWithAnswerFn_bind, eval_cut_hash_of_le h _ rem hcalls, hacc]
  simp [hfresh]

section Core

variable (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES))

/-- The facts of `ReduceFacts`, for any two program families (`ReduceFacts.toGen` in `Reduce.lean` gives
    them for the ideal programs). -/
structure GenFacts (P7 : Programs sizes7) (PP : Programs bgs4Sizes) : Prop where
  hInv : ∀ c : Nat, c < 2 ^ 64 → Function.Involutive (swapQ c)
  hWin : ∀ (h : Hash) (s : BitVec 128) (c : Nat), c < SEARCH_CAP →
    (winner h s = some c ↔ Fpar c (swapHash c h) s)
  hFpar : ∀ (c : Nat) (h : Hash) (s : BitVec 128), evalWithAnswerFn h (fparM c s) = decide (Fpar c h s)
  hKg : ∀ (h : Hash) (sk : SecretKey) (c : Nat), winner h (skSeedOf sk) = some c →
    evalWithAnswerFn h (P7 .keygen sk) = evalWithAnswerFn (swapHash c h) (PP .keygen sk)
  hKgNone : ∀ (h : Hash) (sk : SecretKey), winner h (skSeedOf sk) = none →
    evalWithAnswerFn h (P7 .keygen sk) = none
  hSg : ∀ (h : Hash) (sk : SecretKey) (m : Message) (c : Nat), winner h (skSeedOf sk) = some c →
    evalWithAnswerFn h (P7 .sign (sk, m)) = Option.map dropByte (evalWithAnswerFn (swapHash c h) (PP .sign (sk, m)))
  hKgCalls : ∀ (h : Hash) (sk : SecretKey), 4734 ≤ calls h (P7 .keygen sk)
  hSgCalls : ∀ (h : Hash) (sk : SecretKey) (m : Message), 1 ≤ calls h (P7 .sign (sk, m))
  hVf : ∀ (h : Hash) (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES),
    evalWithAnswerFn h (P7 .verify (m, pk, s)) =
      evalWithAnswerFn h (PP .verify (m, pk, evalWithAnswerFn h (completeM m s)))
  hVfSwap : ∀ (c : Nat) (h : Hash) (x : Message × PublicKey × Bytes S_BYTES),
    evalWithAnswerFn (swapHash c h) (PP .verify x) = evalWithAnswerFn h (PP .verify x)
  hVfCalls : ∀ (h : Hash) (x : Message × PublicKey × Bytes S_BYTES), calls h (PP .verify x) ≤ 2367
  hCmSwap : ∀ (c : Nat) (h : Hash) (m : Message) (s : Bytes S7_BYTES),
    evalWithAnswerFn (swapHash c h) (completeM m s) = evalWithAnswerFn h (completeM m s)
  hDrop : ∀ (h : Hash) (m : Message) (s : Bytes S7_BYTES), dropByte (evalWithAnswerFn h (completeM m s)) = s
  hCmCalls : ∀ (h : Hash) (m : Message) (s : Bytes S7_BYTES), calls h (completeM m s) ≤ 2367

/-- The wrapper's last steps on a forgery: complete it, verify it under the parent's trimmed verifier. -/
theorem fixed_finish_some (PP : Programs bgs4Sizes) (h : Hash) (pk : PublicKey) (sk : SecretKey)
    (f : Forgery sizes7) (rem srem : Nat) (log0 : SigningLog bgs4Sizes)
    (hcm : calls h (completeM f.message f.signature) ≤ rem)
    (hv : calls h (PP .verify (f.message, pk, evalWithAnswerFn h (completeM f.message f.signature))) ≤
      rem - calls h (completeM f.message f.signature))
    (hacc : evalWithAnswerFn h (PP .verify (f.message, pk, evalWithAnswerFn h (completeM f.message f.signature))) =
      some ())
    (hfresh : ¬ log0.Contains f.message (evalWithAnswerFn h (completeM f.message f.signature))) :
    simulateQ (fixed h) (interactTrimmed PP sk (wrapFinish completeM (some f)) rem srem log0) >>=
      ktP PP h pk = pure true := by
  have e1 : wrapFinish completeM (some f) =
      liftHashK (completeM f.message f.signature) (fun t => pure (some ⟨f.message, t⟩)) := rfl
  rw [e1, fixed_interactTrimmed_liftHashK, if_pos hcm, interactTrimmed_pure', simulateQ_pure, pure_bind]
  exact congrArg (pure : Bool → ProbComp Bool) (eval_verifyTrimmed_true PP h pk log0
    ⟨f.message, evalWithAnswerFn h (completeM f.message f.signature)⟩ _ hv hacc hfresh)

end Core

end ShrincsGolfCandidate.Tail7.Security
