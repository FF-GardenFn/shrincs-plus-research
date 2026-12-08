import ShrincsGolfCandidate.CounterRank.Game
import ShrincsGolfCandidate.CounterRank.Authority

namespace ShrincsGolfCandidate.CounterRank.Protocol
open ShrincsGolf OracleSpec OracleComp ShrincsGolfCandidate.WctCompact
open ShrincsGolfCandidate.Wct5.Security.FiniteTable
variable [Codec43]

noncomputable def rankedOf43 (p : Programs big) : Programs small
  | .keygen,sk => p .keygen sk
  | .sign,input => response <$> p .sign input
  | .verify,(m,pk,x) => verify43 (fun m pk y => p .verify (m,pk,y)) m pk x

theorem same_official43 (p : Programs big) (a : Adversary small) :
    game (rankedOf43 p) a = game p (reduce43 World a) := by
  rw [official_game,official_game]
  have sg (sk : SecretKey) (m : Message) :
      (liftM (rankedOf43 p .sign (sk,m)) : OracleComp World _) =
      response <$> (liftM (p .sign (sk,m)) : OracleComp World _) :=
    liftM_map (m:=OracleComp HashSpec) (n:=OracleComp World) response (p .sign (sk,m))
  have vr (m : Message) (pk : PublicKey) (x : Compact) :
      (liftM (rankedOf43 p .verify (m,pk,x)) : OracleComp World _) =
      verify43 (fun m pk y => (liftM (p .verify (m,pk,y)) : OracleComp World _)) m pk x := by
    dsimp only [rankedOf43,verify43]
    cases h : get43 x with
    | none => exact liftM_pure _
    | some y => rfl
  calc
    _ = gameCore (z:=small) worldHandler secretDraw
      (fun sk => (liftM (p .keygen sk) : OracleComp World _))
      (fun sk m => response <$> (liftM (p .sign (sk,m)) : OracleComp World _))
      (verify43 (fun m pk y => (liftM (p .verify (m,pk,y)) : OracleComp World _))) a pure := by
        exact (congrArg (fun s => gameCore (z:=small) worldHandler secretDraw
          (fun sk => (liftM (p .keygen sk) : OracleComp World _)) s
          (fun m pk x => (liftM (rankedOf43 p .verify (m,pk,x)) : OracleComp World _)) a pure)
          (funext fun sk => funext (sg sk))).trans
          (congrArg (fun v => gameCore (z:=small) worldHandler secretDraw
            (fun sk => (liftM (p .keygen sk) : OracleComp World _))
            (fun sk m => response <$> (liftM (p .sign (sk,m)) : OracleComp World _)) v a pure)
            (funext fun m => funext fun pk => funext (vr m pk)))
    _ = _ := same_game43 worldHandler secretDraw _ _ _ a pure

theorem same_counter43 (p : Programs big) (a : Adversary small) (start : Nat) :
    count (game (rankedOf43 p) a) start = count (game p (reduce43 World a)) start :=
  congrArg (fun g => count g start) (same_official43 p a)

theorem same_observer43 {T : Type} (observe : OracleComp World Bool → T)
    (p : Programs big) (a : Adversary small) :
    observe (game (rankedOf43 p) a)=observe (game p (reduce43 World a)) :=
  congrArg observe (same_official43 p a)

/-- The observer above can be the actual shared cache, its counter, and the threshold event. -/
theorem secure_of_full43 (p : Programs big) (h : IdealSecure p) : IdealSecure (rankedOf43 p) := by
  intro a Q hQ
  unfold experiment
  rw [same_official43 p a]
  exact h (reduce43 World a) Q hQ

end ShrincsGolfCandidate.CounterRank.Protocol
