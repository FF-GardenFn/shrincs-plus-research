import ShrincsGolfCandidate.Window42.Ideal

namespace ShrincsGolfCandidate.Window42
open ShrincsGolf OracleComp ShrincsGolfCandidate.Wct5.Scheme
attribute [local irreducible] recoverEvidence restore pack keygenIdeal signIdeal evalWithAnswerFn
set_option maxRecDepth 2048

theorem afterPublic_eval {α β : Type} (h : Hash) (q : OracleComp HashSpec α) (f : α → β) :
    evalWithAnswerFn h (afterPublic q f)=f (evalWithAnswerFn h q) :=
  (evalWithAnswerFn_bind h q (fun x => pure (f x))).trans (evalWithAnswerFn_pure h _)

theorem rejoin {α β γ : Type} (g : α → Option β) (f : β → Option γ) (z : γ)
    (ok : ∀ a b, g a=some b → f b=some z) (e : Option α) (y : β)
    (found : e.bind g=some y) : f y=some z := by
  cases e with
  | none => cases found
  | some r => exact ok r y found

theorem repack_evidence (x : Small) (e : Option Residues) (y : Bytes 3453)
    (a : e.bind (restore x)=some y) : pack y=some x :=
  rejoin (restore x) pack x (fun r b hr => @repacks x r b hr) e y a

theorem lift_repacks (h : Hash) {m : Message} {pk : PublicKey} {x : Small} {y : Bytes 3453}
    (a : evalWithAnswerFn h (publicLift m pk x)=some y) : pack y=some x :=
  repack_evidence x _ y ((afterPublic_eval h (recoverEvidence m pk x) (fun e => e.bind (restore x))).symm.trans a)

theorem lift_no_alias (h : Hash) {m1 m2 : Message} {p1 p2 : PublicKey} {x1 x2 : Small} {y : Bytes 3453}
    (a : evalWithAnswerFn h (publicLift m1 p1 x1)=some y)
    (b : evalWithAnswerFn h (publicLift m2 p2 x2)=some y) : x1=x2 := by
  exact Option.some.inj ((lift_repacks h a).symm.trans (lift_repacks h b))

theorem lift_fresh_of_compact (h : Hash) (m : Message) (pk : PublicKey) (x : Small) (y : Bytes 3453)
    (log : List (Message × Option (Bytes 3453)))
    (a : evalWithAnswerFn h (publicLift m pk x)=some y)
    (fresh : (m,some x) ∉ log.map (fun p => (p.1,p.2.bind pack))) : (m,some y) ∉ log := by
  intro member
  apply fresh
  have hm := List.mem_map_of_mem (f:=fun p : Message × Option (Bytes 3453) => (p.1,p.2.bind pack)) member
  change (m,(some y).bind pack) ∈ _ at hm
  rw [Option.bind_some,lift_repacks h a] at hm
  exact hm

theorem ideal_keygen_fixed (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (windowProgram .keygen sk)=evalWithAnswerFn h (keygenIdeal sk) := by
  apply congrArg (evalWithAnswerFn h)
  rfl

theorem ideal_sign_fixed (h : Hash) (sk : SecretKey) (m : Message) :
    evalWithAnswerFn h (windowProgram .sign (sk,m))=(evalWithAnswerFn h (signIdeal (sk,m))).bind pack :=
  afterPublic_eval h (signIdeal (sk,m)) (fun y => y.bind pack)

theorem ideal_verify_fixed (h : Hash) (m : Message) (pk : PublicKey) (x : Small) :
    evalWithAnswerFn h (windowProgram .verify (m,pk,x))=
        (evalWithAnswerFn h (publicLift m pk x)).map (fun _ => ()) :=
  afterPublic_eval h (publicLift m pk x) (fun y => y.map (fun _ => ()))

end ShrincsGolfCandidate.Window42
