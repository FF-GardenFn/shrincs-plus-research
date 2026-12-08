import ShrincsGolfCandidate.WctCompact.Logs

namespace ShrincsGolfCandidate.WctCompact
open ShrincsGolf OracleSpec

variable {I : Type} {W : OracleSpec.{0,0} I} {M : Type → Type} [Monad M] [LawfulMonad M]
variable {α β : Type}

/-- The old-world client asks the identical public queries and maps only the signing answers. -/
def forward (W : OracleSpec.{0,0} I) :
    OracleComp (W + SigningSpec compactSizes) α → OracleComp (W + SigningSpec fullSizes) α
  | .pure a => .pure a
  | .liftBind (.inl q) next => .liftBind (.inl q) (fun u => forward W (next u))
  | .liftBind (.inr msg) next => .liftBind (.inr msg) (fun y => forward W (next (y.map pack)))

/-- The run equations of the official world forwarder and withLogging signing handler. -/
def handlers {z : Sizes} (world : QueryImpl W M) (sig : Message → M (Option (Bytes z.signature))) :
    QueryImpl (W + SigningSpec z) (WriterT (SigningLog z) M)
  | .inl q => WriterT.mk (do let u ← world q; pure (u, []))
  | .inr m => WriterT.mk (do let y ← sig m; pure (y, [⟨m,y⟩]))

def interpret {z : Sizes} (world : QueryImpl W M) (sig : Message → M (Option (Bytes z.signature)))
    (a : OracleComp (W + SigningSpec z) α) (k : α → SigningLog z → M β) : M β :=
  (simulateQ (handlers world sig) a).run >>= fun v => k v.1 v.2

theorem interpret_pure {z : Sizes} (world : QueryImpl W M) (sig : Message → M (Option (Bytes z.signature)))
    (x : α) (k : α → SigningLog z → M β) : interpret world sig (.pure x) k=k x [] := by
  change (pure (x,([] : SigningLog z)) >>= _) = _
  rw [pure_bind]

theorem interpret_world {z : Sizes} (world : QueryImpl W M) (sig : Message → M (Option (Bytes z.signature)))
    (q : I) (next : W.Range q → OracleComp (W + SigningSpec z) α) (k : α → SigningLog z → M β) :
    interpret world sig (.liftBind (.inl q) next) k =
      world q >>= fun u => interpret world sig (next u) k := by
  unfold interpret
  change (((world q >>= fun u => pure (u,([] : SigningLog z))) >>= fun (v,w) =>
    (fun (b,w') => (b,w++w')) <$> (simulateQ (handlers world sig) (next v)).run) >>= _) = _
  simp only [bind_assoc,pure_bind,bind_map_left,List.nil_append]

theorem interpret_sign {z : Sizes} (world : QueryImpl W M) (sig : Message → M (Option (Bytes z.signature)))
    (m : Message) (next : Option (Bytes z.signature) → OracleComp (W + SigningSpec z) α)
    (k : α → SigningLog z → M β) :
    interpret world sig (.liftBind (.inr m) next) k =
      sig m >>= fun y => interpret world sig (next y) (fun x l => k x (⟨m,y⟩::l)) := by
  unfold interpret
  change (((sig m >>= fun y => pure (y,([⟨m,y⟩] : SigningLog z))) >>= fun (v,w) =>
    (fun (b,w') => (b,w++w')) <$> (simulateQ (handlers world sig) (next v)).run) >>= _) = _
  simp only [bind_assoc,pure_bind,bind_map_left,List.cons_append,List.nil_append]

/-- Equality of complete interactions in any lawful base monad, including a shared counted oracle.
The continuation sees the final adversary value and its chronological signed-response transcript. -/
theorem interaction_forward (world : QueryImpl W M) (sig : Message → M (Option (Bytes 3599)))
    (a : OracleComp (W + SigningSpec compactSizes) α) (k : α → SigningLog compactSizes → M β) :
    interpret world (fun m => Option.map pack <$> sig m) a k =
      interpret world sig (forward W a) (fun x l => k x (packLog l)) := by
  induction a using PFunctor.FreeM.induction generalizing k with
  | pure x =>
    change interpret world _ (.pure x) k = interpret world sig (.pure x) _
    rw [interpret_pure,interpret_pure,packLog_nil]
  | lift_bind q next ih =>
    cases q with
    | inl q =>
      rw [forward,interpret_world,interpret_world]
      exact congrArg (fun f => world q >>= f) (funext (fun u => ih u k))
    | inr m =>
      rw [forward,interpret_sign,interpret_sign,bind_map_left]
      apply congrArg (fun f => sig m >>= f)
      funext y
      exact ih (y.map pack) (fun x l => k x (⟨m,y.map pack⟩::l))

end ShrincsGolfCandidate.WctCompact
