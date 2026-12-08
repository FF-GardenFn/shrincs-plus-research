import ShrincsGolfCandidate.CounterRank.Game
import ShrincsGolfCandidate.CounterRank.Authority

namespace ShrincsGolfCandidate.CounterRank.Protocol
open ShrincsGolf OracleSpec OracleComp ShrincsGolfCandidate.WctCompact
open ShrincsGolfCandidate.Wct5.Security.FiniteTable
variable [Codec42]

noncomputable def rankedOf42 (p : Programs big) : Programs small
  | .keygen,sk => p .keygen sk
  | .sign,input => response <$> p .sign input
  | .verify,(m,pk,x) => verify42 (fun m pk y => p .verify (m,pk,y)) m pk x

theorem same_official42 (p : Programs big) (a : Adversary small) :
    game (rankedOf42 p) a = game p (reduce42 World a) := by
  rw [official_game,official_game]
  have sg (sk : SecretKey) (m : Message) :
      (liftM (rankedOf42 p .sign (sk,m)) : OracleComp World _) =
      response <$> (liftM (p .sign (sk,m)) : OracleComp World _) :=
    liftM_map (m:=OracleComp HashSpec) (n:=OracleComp World) response (p .sign (sk,m))
  have vr (m : Message) (pk : PublicKey) (x : Compact) :
      (liftM (rankedOf42 p .verify (m,pk,x)) : OracleComp World _) =
      verify42 (fun m pk y => (liftM (p .verify (m,pk,y)) : OracleComp World _)) m pk x := by
    dsimp only [rankedOf42,verify42]
    cases h : get42 x with
    | none => exact liftM_pure _
    | some y => rfl
  calc
    _ = gameCore (z:=small) worldHandler secretDraw
      (fun sk => (liftM (p .keygen sk) : OracleComp World _))
      (fun sk m => response <$> (liftM (p .sign (sk,m)) : OracleComp World _))
      (verify42 (fun m pk y => (liftM (p .verify (m,pk,y)) : OracleComp World _))) a pure := by
        exact (congrArg (fun s => gameCore (z:=small) worldHandler secretDraw
          (fun sk => (liftM (p .keygen sk) : OracleComp World _)) s
          (fun m pk x => (liftM (rankedOf42 p .verify (m,pk,x)) : OracleComp World _)) a pure)
          (funext fun sk => funext (sg sk))).trans
          (congrArg (fun v => gameCore (z:=small) worldHandler secretDraw
            (fun sk => (liftM (p .keygen sk) : OracleComp World _))
            (fun sk m => response <$> (liftM (p .sign (sk,m)) : OracleComp World _)) v a pure)
            (funext fun m => funext fun pk => funext (vr m pk)))
    _ = _ := same_game42 worldHandler secretDraw _ _ _ a pure

theorem same_counter42 (p : Programs big) (a : Adversary small) (start : Nat) :
    count (game (rankedOf42 p) a) start = count (game p (reduce42 World a)) start :=
  congrArg (fun g => count g start) (same_official42 p a)

theorem same_observer42 {T : Type} (observe : OracleComp World Bool → T)
    (p : Programs big) (a : Adversary small) :
    observe (game (rankedOf42 p) a)=observe (game p (reduce42 World a)) :=
  congrArg observe (same_official42 p a)

/-- The observer above can be the actual shared cache, its counter, and the threshold event. -/
theorem secure_of_full42 (p : Programs big) (h : IdealSecure p) : IdealSecure (rankedOf42 p) := by
  intro a Q hQ
  unfold experiment
  rw [same_official42 p a]
  exact h (reduce42 World a) Q hQ

end ShrincsGolfCandidate.CounterRank.Protocol
