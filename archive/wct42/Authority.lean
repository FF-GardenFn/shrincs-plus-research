import ShrincsGolfCandidate.WctCompact.GameCore
import ShrincsGolfCandidate.Wct5.Security.FiniteTable
namespace ShrincsGolfCandidate.WctCompact
open ShrincsGolf OracleSpec OracleComp ShrincsGolfCandidate.Wct5.Security.FiniteTable
abbrev worldHandler : QueryImpl World (OracleComp World) := QueryImpl.ofLift World _
abbrev secretDraw : OracleComp World SecretKey := liftM ($ᵗ SecretKey : ProbComp SecretKey)

theorem official_handlers {z : Sizes} (p : Programs z) (sk : SecretKey) :
    handlers (z:=z) worldHandler (fun m => (liftM (p .sign (sk,m)) : OracleComp World _)) =
      QueryImpl.ofLift World (WriterT (SigningLog z) (OracleComp World)) + signingOracle p sk := by
  funext q
  apply WriterT.ext
  cases q with
  | inl t =>
    change ((liftM (World.query t) : OracleComp World _) >>= fun u => pure (u,([] : SigningLog z))) =
      (fun u => (u,([] : SigningLog z))) <$> (liftM (World.query t) : OracleComp World _)
    exact bind_pure_comp _ _
  | inr m => exact (signingOracle_run p sk m).symm

/-- The organizer's functional game is the concrete instance of our generic checked game.
The draw, keygen, signing, final verifier and forwarding all run in the same World. -/
theorem official_game {z : Sizes} (p : Programs z) (a : Adversary z) :
    game p a = gameCore (z:=z) worldHandler secretDraw
      (fun sk => liftM (p .keygen sk)) (fun sk m => liftM (p .sign (sk,m)))
      (fun m pk sig => liftM (p .verify (m,pk,sig))) a pure := by
  classical
  unfold game gameCore
  apply congrArg (fun k => secretDraw >>= k)
  funext sk
  apply congrArg (fun k => (liftM (p .keygen sk) : OracleComp World _) >>= k)
  funext pk
  cases pk with
  | none => rfl
  | some pk =>
    change PublicKey at pk
    dsimp only
    unfold interact interpret
    rw [←official_handlers p sk]
    congr 1
    funext v
    rcases v with ⟨(_ | f),l⟩
    · rfl
    · simp only [checkForgery,liftM_bind,liftM_pure,bind_assoc,pure_bind,verdict]
      by_cases hl : l.WithinLifetime <;> by_cases hf : l.Contains f.message f.signature <;> simp [hl,hf] <;> rfl

end ShrincsGolfCandidate.WctCompact
