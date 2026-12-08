import ShrincsGolfCandidate.WctCompact.Interaction

namespace ShrincsGolfCandidate.WctCompact
open ShrincsGolf OracleSpec
variable {I : Type} {W : OracleSpec.{0,0} I} {M : Type → Type} [Monad M] [LawfulMonad M]
variable {α β γ : Type}

/-- Relabeling a terminal value cannot add an oracle call or a signing-log entry. -/
theorem interpret_map {z : Sizes} (world : QueryImpl W M) (sig : Message → M (Option (Bytes z.signature)))
    (a : OracleComp (W + SigningSpec z) α) (f : α → β) (k : β → SigningLog z → M γ) :
    interpret world sig (PFunctor.FreeM.map f a) k =
      interpret world sig a (fun x l => k (f x) l) := by
  induction a using PFunctor.FreeM.induction generalizing k with
  | pure x =>
    change interpret world sig (.pure (f x)) k = interpret world sig (.pure x) _
    rw [interpret_pure,interpret_pure]
  | lift_bind q next ih =>
    cases q with
    | inl q =>
      simp only [PFunctor.FreeM.map,interpret_world]
      exact congrArg (fun g => world q >>= g) (funext (fun u => ih u k))
    | inr m =>
      simp only [PFunctor.FreeM.map,interpret_sign]
      apply congrArg (fun g => sig m >>= g)
      funext y
      exact ih y (fun x l => k x (⟨m,y⟩::l))

noncomputable def verdict {z : Sizes} (log : SigningLog z) (f : Forgery z) (accepted : Bool) : Bool := by
  classical
  exact decide log.WithinLifetime && (accepted && decide (¬log.Contains f.message f.signature))

def expandForgery (f : Forgery compactSizes) : Forgery fullSizes := ⟨f.message,expand f.signature⟩

theorem verdict_forward (l : SigningLog fullSizes) (f : Forgery compactSizes) (accepted : Bool) :
    verdict (packLog l) f accepted = true → verdict l (expandForgery f) accepted = true := by
  classical
  simp only [verdict,Bool.and_eq_true,decide_eq_true_eq,expandForgery]
  rintro ⟨life,ok,fresh⟩
  exact ⟨(log_lifetime l).mp life,ok,decide_eq_true (log_fresh l _ _ fresh)⟩

structure Votes where
  compact : Bool
  full : Bool
  inclusion : compact=true → full=true

def rejected : Votes := ⟨false,false,id⟩
noncomputable def votes (l : SigningLog fullSizes) (f : Forgery compactSizes) (accepted : Bool) : Votes :=
  ⟨verdict (packLog l) f accepted,verdict l (expandForgery f) accepted,verdict_forward l f accepted⟩

abbrev Client (W : OracleSpec.{0,0} I) (z : Sizes) :=
  PublicKey → OracleComp (W + SigningSpec z) (Option (Forgery z))

def reduce (W : OracleSpec.{0,0} I) (a : Client W compactSizes) : Client W fullSizes :=
  fun pk => PFunctor.FreeM.map (Option.map expandForgery) (forward W (a pk))

noncomputable def gameCore {z : Sizes} (world : QueryImpl W M) (draw : M SecretKey)
    (kg : SecretKey → M (Option PublicKey)) (sg : SecretKey → Message → M (Option (Bytes z.signature)))
    (vr : Message → PublicKey → Bytes z.signature → M (Option Unit))
    (a : Client W z) (done : Bool → M β) : M β := do
  let sk ← draw
  let some pk ← kg sk | done false
  interpret world (sg sk) (a pk) fun last l => do
    let some f := last | done false
    let accepted ← vr f.message pk f.signature
    done (verdict l f accepted.isSome)

/-- One shared run, even when a forgery is a replay or the lifetime was exceeded.
Both votes are computed after the identical final verification. -/
noncomputable def coupled (world : QueryImpl W M) (draw : M SecretKey)
    (kg : SecretKey → M (Option PublicKey)) (sg : SecretKey → Message → M (Option (Bytes 3599)))
    (vr : Message → PublicKey → Bytes 3599 → M (Option Unit))
    (a : Client W compactSizes) (done : Votes → M β) : M β := do
  let sk ← draw
  let some pk ← kg sk | done rejected
  interpret world (sg sk) (forward W (a pk)) fun last l => do
    let some f := last | done rejected
    let accepted ← vr f.message pk (expand f.signature)
    done (votes l f accepted.isSome)

theorem compact_projection (world : QueryImpl W M) (draw : M SecretKey)
    (kg : SecretKey → M (Option PublicKey)) (sg : SecretKey → Message → M (Option (Bytes 3599)))
    (vr : Message → PublicKey → Bytes 3599 → M (Option Unit))
    (a : Client W compactSizes) (done : Bool → M β) :
    gameCore (z:=compactSizes) world draw kg (fun sk m => Option.map pack <$> sg sk m)
      (fun m pk x => vr m pk (expand x)) a done =
      coupled world draw kg sg vr a (fun r => done r.compact) := by
  unfold gameCore coupled
  apply congrArg (fun k => draw >>= k)
  funext sk
  apply congrArg (fun k => kg sk >>= k)
  funext p
  cases p with
  | none => rfl
  | some pk =>
    dsimp only
    apply Eq.trans (interaction_forward world (sg sk) (a pk) _)
    apply congrArg (interpret world (sg sk) (forward W (a pk)))
    funext last l
    cases last <;> rfl

theorem full_projection (world : QueryImpl W M) (draw : M SecretKey)
    (kg : SecretKey → M (Option PublicKey)) (sg : SecretKey → Message → M (Option (Bytes 3599)))
    (vr : Message → PublicKey → Bytes 3599 → M (Option Unit))
    (a : Client W compactSizes) (done : Bool → M β) :
    gameCore (z:=fullSizes) world draw kg sg vr (reduce W a) done =
      coupled world draw kg sg vr a (fun r => done r.full) := by
  unfold gameCore coupled
  apply congrArg (fun k => draw >>= k)
  funext sk
  apply congrArg (fun k => kg sk >>= k)
  funext p
  cases p with
  | none => rfl
  | some pk =>
    dsimp only [reduce]
    rw [interpret_map]
    apply congrArg (interpret world (sg sk) (forward W (a pk)))
    funext last l
    cases last <;> rfl

/-- Running the joint game and then a continuation is the same as passing it inside.
This fact makes both original games relabelings of one unmodified effect tree. -/
theorem coupled_then (world : QueryImpl W M) (draw : M SecretKey)
    (kg : SecretKey → M (Option PublicKey)) (sg : SecretKey → Message → M (Option (Bytes 3599)))
    (vr : Message → PublicKey → Bytes 3599 → M (Option Unit))
    (a : Client W compactSizes) (k : Votes → M β) :
    coupled world draw kg sg vr a k = (coupled world draw kg sg vr a pure >>= k) := by
  unfold coupled
  rw [bind_assoc]
  apply congrArg (fun j => draw >>= j)
  funext sk
  rw [bind_assoc]
  apply congrArg (fun j => kg sk >>= j)
  funext pk
  cases pk with
  | none => simp only [pure_bind]
  | some pk =>
    dsimp only
    unfold interpret
    rw [bind_assoc]
    apply congrArg (fun j => (simulateQ (handlers world (sg sk)) (forward W (a pk))).run >>= j)
    funext v
    rcases v with ⟨(_ | f),l⟩
    · simp only [pure_bind]
    · dsimp only
      rw [bind_assoc]
      apply congrArg (fun j => vr f.message pk (expand f.signature) >>= j)
      funext v
      simp only [pure_bind]

theorem coupled_games (world : QueryImpl W M) (draw : M SecretKey)
    (kg : SecretKey → M (Option PublicKey)) (sg : SecretKey → Message → M (Option (Bytes 3599)))
    (vr : Message → PublicKey → Bytes 3599 → M (Option Unit)) (a : Client W compactSizes) :
    ∃ joint : M Votes,
      gameCore (z:=compactSizes) world draw kg (fun sk m => Option.map pack <$> sg sk m)
        (fun m pk x => vr m pk (expand x)) a pure = Votes.compact <$> joint ∧
      gameCore (z:=fullSizes) world draw kg sg vr (reduce W a) pure = Votes.full <$> joint := by
  refine ⟨coupled world draw kg sg vr a pure,?_,?_⟩
  · rw [compact_projection,coupled_then]
    exact bind_pure_comp _ _
  · rw [full_projection,coupled_then]
    exact bind_pure_comp _ _

end ShrincsGolfCandidate.WctCompact
