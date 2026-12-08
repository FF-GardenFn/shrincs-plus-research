import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.PublicWire

/-!
# Programs on the transmitted format (`2,874 B`, carry1)

Derived from the accepted 2,881-byte leader's `Bgs4/PublicScheme.lean` (organizer repository, Apache License 2.0);
carry1 changes one proof line (`decodes_of_verify`: the verifier decodes through `decodeSigW`).

`publicProgram` wraps `Scheme.idealProgram` with the identity wire transform of `PublicWire`
(`PUB_BYTES = S_BYTES = 2,881`, `widen := id`, `compact := id`, `Normalized _ := True`).
Key generation, signing, and verification are unchanged and make the exact same hash calls.
-/

namespace ShrincsGolfCandidate.Bgs4.PublicScheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.PublicWire

/-- The three programs on the transmitted signature format. -/
def publicProgram : (p : Program) → Input pubSizes p → OracleComp HashSpec (Option (Output pubSizes p))
  | .keygen, sk => keygenIdeal sk
  | .sign, input => (Option.map compact) <$> signIdeal input
  | .verify, (msg, pk, w) => verifyIdeal (msg, pk, widen w)

/-- Every encodable signature is normalized (`Normalized _ := True`). -/
theorem encodeSig_normalized {p : ParsedSig} (_hp : Encodable p) : Normalized (encodeSig p) := trivial

theorem widen_compact_encodeSig {p : ParsedSig} (hp : Encodable p) :
    widen (compact (encodeSig p)) = encodeSig p :=
  widen_compact _ (encodeSig_normalized hp)

/-! ### Honest signatures are normalized -/

theorem keygen_exists (h : Hash) (sk : SecretKey) :
    ∃ pk, evalWithAnswerFn h (keygenIdeal sk) = some pk := by
  have aux : ∀ (m : OracleComp HashSpec (BitVec 256 × List Node × List Node)),
      ∃ pk, evalWithAnswerFn h (do let (root, _, _) ← m; pure (some (pkRootOf root))) = some pk := by
    intro m
    rw [evalWithAnswerFn_bind]
    rcases evalWithAnswerFn h m with ⟨root, a, s⟩
    exact ⟨pkRootOf root, rfl⟩
  exact aux _

/-- A signature the verifier accepts decodes. -/
theorem decodes_of_verify (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (hv : evalWithAnswerFn h (verifyIdeal (msg, pk, sig)) = some ()) :
    ∃ p, decodeSig sig = some p := by
  cases hd : decodeSig sig with
  | some p => exact ⟨p, rfl⟩
  | none =>
    exfalso
    unfold verifyIdeal at hv
    simp only [decodeSigW_eq_none hd, evalWithAnswerFn_pure] at hv
    cases hv

/-- Every signature the ideal signer returns is normalized (`Normalized _ := True`). -/
theorem sign_normalized (_h : Hash) (_input : SecretKey × Message) (sig : Bytes S_BYTES)
    (_hs : evalWithAnswerFn _h (signIdeal _input) = some sig) : Normalized sig := trivial

theorem widen_compact_sign (h : Hash) (input : SecretKey × Message) (sig : Bytes S_BYTES)
    (hs : evalWithAnswerFn h (signIdeal input) = some sig) : widen (compact sig) = sig :=
  widen_compact sig (sign_normalized h input sig hs)

/-! ### Evaluation of the public programs -/

theorem eval_public_keygen (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (publicProgram .keygen sk) = evalWithAnswerFn h (idealProgram .keygen sk) := rfl

theorem eval_public_sign (h : Hash) (input : SecretKey × Message) :
    evalWithAnswerFn h (publicProgram .sign input) =
      (evalWithAnswerFn h (idealProgram .sign input)).map compact := by
  show evalWithAnswerFn h ((Option.map compact) <$> signIdeal input) = _
  rw [evalWithAnswerFn_map]
  rfl

theorem eval_public_verify (h : Hash) (msg : Message) (pk : PublicKey) (w : Bytes PUB_BYTES) :
    evalWithAnswerFn h (publicProgram .verify (msg, pk, w)) =
      evalWithAnswerFn h (idealProgram .verify (msg, pk, widen w)) := rfl

theorem compBlocks_map {α β : Type} (h : Hash) (f : α → β) (oa : OracleComp HashSpec α) :
    compBlocks h (f <$> oa) = compBlocks h oa := by
  rw [map_eq_bind_pure_comp, compBlocks_bind]
  simp [compBlocks_pure]

theorem publicProgram_sign (input : SecretKey × Message) :
    publicProgram .sign input = (Option.map compact) <$> signIdeal input := rfl

theorem compBlocks_public_sign (h : Hash) (input : SecretKey × Message) :
    compBlocks h (publicProgram .sign input) = compBlocks h (signIdeal input) :=
  compBlocks_map h _ _

theorem compBlocks_public_verify (h : Hash) (msg : Message) (pk : PublicKey) (w : Bytes PUB_BYTES) :
    compBlocks h (publicProgram .verify (msg, pk, w)) = compBlocks h (verifyIdeal (msg, pk, widen w)) := rfl

end ShrincsGolfCandidate.Bgs4.PublicScheme
