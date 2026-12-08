import ShrincsGolfCandidate.WctCompact.Probability
import ShrincsGolfCandidate.Wct5.Security.BlindBound

namespace ShrincsGolfCandidate.WctCompact
open ShrincsGolf OracleSpec OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Scheme ShrincsGolfCandidate.Wct5.Security.FiniteTable
open scoped ENNReal

noncomputable def compactOf (p : Programs fullSizes) : Programs compactSizes
  | .keygen, sk => p .keygen sk
  | .sign, input => Option.map pack <$> p .sign input
  | .verify, (m,pk,x) => p .verify (m,pk,expand x)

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

theorem joint_official (p : Programs fullSizes) (a : Adversary compactSizes) :
    ∃ joint : OracleComp World Votes,
      game (compactOf p) a = Votes.compact <$> joint ∧
      game p (reduce World a) = Votes.full <$> joint := by
  rw [official_game,official_game]
  have hm (sk : SecretKey) (msg : Message) :
      (liftM (Option.map pack <$> p .sign (sk,msg)) : OracleComp World _) =
      Option.map pack <$> (liftM (p .sign (sk,msg)) : OracleComp World _) :=
    liftM_map (m:=OracleComp HashSpec) (n:=OracleComp World) (Option.map pack) (p .sign (sk,msg))
  obtain ⟨joint,lo,hi⟩ := coupled_games worldHandler secretDraw
      (fun sk => (liftM (p .keygen sk) : OracleComp World _))
      (fun sk m => (liftM (p .sign (sk,m)) : OracleComp World _))
      (fun m pk y => (liftM (p .verify (m,pk,y)) : OracleComp World _)) a
  refine ⟨joint,?_,hi⟩
  refine Eq.trans ?_ lo
  apply congrArg (fun sg => gameCore (z:=compactSizes) worldHandler secretDraw
      (fun sk => liftM (p .keygen sk)) sg
      (fun m pk x => liftM (p .verify (m,pk,expand x))) a pure)
  funext sk m
  exact hm sk m

/-- No loss in the budgeted win probability for the organizer's actual two games, for every
shared cache interpreter and any probability functional with map and event monotonicity. -/
theorem game_probability {σ T : Type} [LE T]
    (H : QueryImpl World (StateT σ ProbComp)) (initial : σ)
    (mass : {b : Type} → ProbComp b → (b → Prop) → T)
    (mapLaw : ∀ {a b : Type} (f : a → b) (x : ProbComp a) (e : b → Prop),
      mass (f <$> x) e = mass x (fun y => e (f y)))
    (monoLaw : ∀ {a : Type} (x : ProbComp a) (e e' : a → Prop),
      (∀ y, e y → e' y) → mass x e ≤ mass x e')
    (p : Programs fullSizes) (a : Adversary compactSizes) (Q : Nat) :
    mass ((simulateQ H (count (game (compactOf p) a) 0)).run' initial) (budgetEvent Q) ≤
      mass ((simulateQ H (count (game p (reduce World a)) 0)).run' initial) (budgetEvent Q) := by
  obtain ⟨joint,lo,hi⟩ := joint_official p a
  rw [lo,hi,counted_state_relabel,counted_state_relabel]
  exact event_domination mass mapLaw monoLaw _ Q

/-- Relabeling a terminal answer after all queries leaves the official experiment's count unchanged. -/
theorem official_count_map {α β : Type} (f : α → β) (p : OracleComp World α) :
    (simulateQ countedOracle (f <$> p)).run.run' ∅ =
      (fun r : α × Nat => (f r.1,r.2)) <$> (simulateQ countedOracle p).run.run' ∅ := by
  calc
    _ = (simulateQ shared (count (f <$> p) 0)).run' ∅ := (shared_count_eq_counted _ ∅).symm
    _ = (fun r : α × Nat => (f r.1,r.2)) <$> (simulateQ shared (count p 0)).run' ∅ :=
      counted_state_relabel shared ∅ f p 0
    _ = _ := congrArg (fun x : ProbComp (α × Nat) => (fun r => (f r.1,r.2)) <$> x)
      (shared_count_eq_counted p ∅)

theorem compact_secure_of_full (p : Programs fullSizes) (hs : IdealSecure p) : IdealSecure (compactOf p) := by
  intro a Q hQ
  obtain ⟨joint,left,right⟩ := joint_official p a
  have old := hs (reduce World a) Q hQ
  unfold experiment at old ⊢
  rw [left,official_count_map,probEvent_map]
  rw [right,official_count_map,probEvent_map] at old
  refine (probEvent_mono'' (fun r h => within_budget r Q h)).trans old

theorem compact_ideal_secure : IdealSecure (compactOf idealProgram) :=
  compact_secure_of_full idealProgram ShrincsGolfCandidate.Wct5.Security.BlindBound.ideal_secure

end ShrincsGolfCandidate.WctCompact
