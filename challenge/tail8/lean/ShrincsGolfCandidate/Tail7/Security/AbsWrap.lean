import ShrincsGolfCandidate.Tail7.Security.AbsSwap

/-!
# Tail7 security, package `Abs`: the wrapper adversary and the trimmed interaction on its steps

`AbsTop.lean` is the package entry; this file holds §3 of its plan. Generic in the parent's programs.
-/

namespace ShrincsGolfCandidate.Tail7.Security.Abs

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
set_option maxHeartbeats 400000

-- As in `FiniteTable`: never unfold a footprint (its coin branches range over all answers).
attribute [local irreducible] footprint

/-! ### 3. The wrapper adversary -/

/-- Lift a hash computation into the parent adversary's interface (each query an adversary hash query,
    unswapped), then continue with `k`. -/
def liftHashK {γ β : Type} (p : OracleComp HashSpec γ)
    (k : γ → OracleComp (World + SigningSpec bgs4Sizes) β) : OracleComp (World + SigningSpec bgs4Sizes) β :=
  OracleComp.construct (fun a => k a)
    (fun q _ recur => (liftM ((World + SigningSpec bgs4Sizes).query (.inl (.inr q))) :
        OracleComp (World + SigningSpec bgs4Sizes) _) >>= recur) p

/-- One wrapper step: a coin is forwarded, a hash query is sent as `swapQ c q`, a signing answer is passed
    through `dropByte` (a failure stays a failure). -/
def wrapStep {β : Type} (c : Nat) (q : (World + SigningSpec sizes7).Domain)
    (recur : (World + SigningSpec sizes7).Range q → OracleComp (World + SigningSpec bgs4Sizes) β) :
    OracleComp (World + SigningSpec bgs4Sizes) β :=
  match q, recur with
  | .inl (.inl n), recur =>
      (liftM ((World + SigningSpec bgs4Sizes).query (.inl (.inl n))) :
        OracleComp (World + SigningSpec bgs4Sizes) _) >>= recur
  | .inl (.inr hq), recur =>
      (liftM ((World + SigningSpec bgs4Sizes).query (.inl (.inr (swapQ c hq)))) :
        OracleComp (World + SigningSpec bgs4Sizes) _) >>= recur
  | .inr msg, recur =>
      (liftM ((World + SigningSpec bgs4Sizes).query (.inr msg)) :
        OracleComp (World + SigningSpec bgs4Sizes) _) >>= fun o => recur (Option.map dropByte o)

/-- Run a Tail7 adversary computation through `wrapStep`, then `fin` on its result. -/
def wrapComp {α β : Type} (c : Nat) (fin : α → OracleComp (World + SigningSpec bgs4Sizes) β) :
    OracleComp (World + SigningSpec sizes7) α → OracleComp (World + SigningSpec bgs4Sizes) β :=
  OracleComp.construct (fun a => fin a) (fun q _ recur => wrapStep c q recur)

/-- Turn a Tail7 forgery `(m, s)` into the parent forgery `(m, t)`, `t` the completion of `s` computed with
    the wrapper's own hash queries (unswapped). -/
def wrapFinish (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES)) :
    Option (Forgery sizes7) → OracleComp (World + SigningSpec bgs4Sizes) (Option (Forgery bgs4Sizes))
  | none => pure none
  | some f => liftHashK (completeM f.message f.signature) fun t => pure (some ⟨f.message, t⟩)

/-- **The wrapper adversary.** Runs `adv` with every hash query swapped by `swapQ c`, every signing answer
    passed through `dropByte`, and completes the final forgery with `completeM` (at most `2367` more hash
    queries under `hCmCalls`). -/
def wrapAdv (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES)) (c : Nat)
    (adv : Adversary sizes7) : Adversary bgs4Sizes :=
  fun pk => wrapComp c (wrapFinish completeM) (adv pk)

theorem wrapComp_pure {α β : Type} (c : Nat) (fin : α → OracleComp (World + SigningSpec bgs4Sizes) β)
    (a : α) : wrapComp c fin (pure a) = fin a := rfl

theorem wrapComp_query {α β : Type} (c : Nat) (fin : α → OracleComp (World + SigningSpec bgs4Sizes) β)
    (q : (World + SigningSpec sizes7).Domain)
    (k : (World + SigningSpec sizes7).Range q → OracleComp (World + SigningSpec sizes7) α) :
    wrapComp c fin ((liftM ((World + SigningSpec sizes7).query q) :
        OracleComp (World + SigningSpec sizes7) _) >>= k) =
      wrapStep c q (fun u => wrapComp c fin (k u)) := rfl

theorem wrapAdv_apply (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES)) (c : Nat)
    (adv : Adversary sizes7) (pk : PublicKey) :
    wrapAdv completeM c adv pk = wrapComp c (wrapFinish completeM) (adv pk) := rfl

/-! #### The trimmed interaction on wrapper steps -/

theorem interactTrimmed_pure' {α : Type} (programs : Programs bgs4Sizes) (sk : SecretKey) (a : α)
    (rem srem : Nat) (log : SigningLog bgs4Sizes) :
    interactTrimmed programs sk (pure a) rem srem log = pure (some (a, log, rem)) := rfl

theorem interactTrimmed_liftHashK_query {γ β : Type} (programs : Programs bgs4Sizes) (sk : SecretKey)
    (q : Query) (f : HashSpec.Range q → OracleComp HashSpec γ)
    (k : γ → OracleComp (World + SigningSpec bgs4Sizes) β) (rem srem : Nat) (log : SigningLog bgs4Sizes) :
    interactTrimmed programs sk (liftHashK ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= f) k)
        rem srem log =
      if rem = 0 then pure none
      else (liftM (World.query (.inr q)) : OracleComp World _) >>= fun ans =>
        interactTrimmed programs sk (liftHashK (f ans) k) (rem - 1) srem log := rfl

theorem interactTrimmed_wrap_coin {α β : Type} (programs : Programs bgs4Sizes) (sk : SecretKey) (c : Nat)
    (fin : α → OracleComp (World + SigningSpec bgs4Sizes) β) (n : ℕ)
    (k : (World + SigningSpec sizes7).Range (.inl (.inl n)) → OracleComp (World + SigningSpec sizes7) α)
    (rem srem : Nat) (log : SigningLog bgs4Sizes) :
    interactTrimmed programs sk (wrapComp c fin
        ((liftM ((World + SigningSpec sizes7).query (.inl (.inl n))) :
          OracleComp (World + SigningSpec sizes7) _) >>= k)) rem srem log =
      (liftM (World.query (.inl n)) : OracleComp World _) >>= fun x =>
        interactTrimmed programs sk (wrapComp c fin (k x)) rem srem log := rfl

theorem interactTrimmed_wrap_hash {α β : Type} (programs : Programs bgs4Sizes) (sk : SecretKey) (c : Nat)
    (fin : α → OracleComp (World + SigningSpec bgs4Sizes) β) (hq : Query)
    (k : (World + SigningSpec sizes7).Range (.inl (.inr hq)) → OracleComp (World + SigningSpec sizes7) α)
    (rem srem : Nat) (log : SigningLog bgs4Sizes) :
    interactTrimmed programs sk (wrapComp c fin
        ((liftM ((World + SigningSpec sizes7).query (.inl (.inr hq))) :
          OracleComp (World + SigningSpec sizes7) _) >>= k)) rem srem log =
      if rem = 0 then pure none
      else (liftM (World.query (.inr (swapQ c hq))) : OracleComp World _) >>= fun ans =>
        interactTrimmed programs sk (wrapComp c fin (k ans)) (rem - 1) srem log := rfl

theorem interactTrimmed_wrap_sign {α β : Type} (programs : Programs bgs4Sizes) (sk : SecretKey) (c : Nat)
    (fin : α → OracleComp (World + SigningSpec bgs4Sizes) β) (msg : Message)
    (k : (World + SigningSpec sizes7).Range (.inr msg) → OracleComp (World + SigningSpec sizes7) α)
    (rem srem : Nat) (log : SigningLog bgs4Sizes) :
    interactTrimmed programs sk (wrapComp c fin
        ((liftM ((World + SigningSpec sizes7).query (.inr msg)) :
          OracleComp (World + SigningSpec sizes7) _) >>= k)) rem srem log =
      if rem = 0 ∨ srem = 0 then pure none
      else liftM (programs .sign (sk, msg)) >>= fun ans =>
        interactTrimmed programs sk (wrapComp c fin (k (Option.map dropByte ans))) (rem - 1) (srem - 1)
          (log ++ [⟨msg, ans⟩]) := rfl

/-- Under a fixed oracle the trimmed interaction runs the lifted hash computation `p` (one unit per call)
    when the budget covers its calls, and stops otherwise. -/
theorem fixed_interactTrimmed_liftHashK {γ β : Type} (programs : Programs bgs4Sizes) (sk : SecretKey)
    (h : Hash) (k : γ → OracleComp (World + SigningSpec bgs4Sizes) β) (srem : Nat)
    (log : SigningLog bgs4Sizes) :
    ∀ (p : OracleComp HashSpec γ) (rem : Nat),
      simulateQ (fixed h) (interactTrimmed programs sk (liftHashK p k) rem srem log) =
        if calls h p ≤ rem then
          simulateQ (fixed h) (interactTrimmed programs sk (k (evalWithAnswerFn h p)) (rem - calls h p) srem log)
        else pure none := by
  intro p
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem
    rw [calls_pure, if_pos (Nat.zero_le rem), Nat.sub_zero]
    rfl
  | query_bind q f ih =>
    intro rem
    have hc : calls h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= f) = 1 + calls h (f (h q)) := rfl
    have he : evalWithAnswerFn h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= f) =
        evalWithAnswerFn h (f (h q)) := rfl
    rw [interactTrimmed_liftHashK_query, hc, he]
    by_cases h0 : rem = 0
    · rw [if_pos h0, if_neg (show ¬ (1 + calls h (f (h q)) ≤ rem) by omega)]
      rfl
    · rw [if_neg h0, simulateQ_bind, simulateQ_spec_query]
      simp only [fixed, pure_bind]
      rw [ih (h q) (rem - 1)]
      by_cases hle : calls h (f (h q)) ≤ rem - 1
      · rw [if_pos hle, if_pos (show 1 + calls h (f (h q)) ≤ rem by omega),
          show rem - 1 - calls h (f (h q)) = rem - (1 + calls h (f (h q))) by omega]
      · rw [if_neg hle, if_neg (show ¬ (1 + calls h (f (h q)) ≤ rem) by omega)]


end ShrincsGolfCandidate.Tail7.Security.Abs
