import ShrincsGolfCandidate.WctCompact.GameCore

namespace ShrincsGolfCandidate.CounterRank.Protocol
open ShrincsGolf OracleSpec ShrincsGolfCandidate.WctCompact
variable {I : Type} {W : OracleSpec.{0,0} I} {M : Type → Type} [Monad M] [LawfulMonad M]
variable {α β : Type}

abbrev Full := Bytes 3453
abbrev Compact := Bytes 3452
class Codec42 where
  put : Full → Option Compact
  get : Compact → Option Full
  inverse : ∀ {y x}, put y=some x ↔ get x=some y
variable [Codec42]
abbrev put42 := Codec42.put
abbrev get42 := Codec42.get
theorem put_get {x : Compact} {y : Full} (h : get42 x=some y) : put42 y=some x := Codec42.inverse.mpr h
theorem get_put {y : Full} {x : Compact} (h : put42 y=some x) : get42 x=some y := Codec42.inverse.mp h

abbrev small : Sizes := ⟨3452⟩
abbrev big : Sizes := ⟨3453⟩
def response (v : Option Full) : Option Compact := v.bind put42
def entry42 (e : Entry big) : Entry small := ⟨e.1,response e.2⟩
def history42 (l : SigningLog big) : SigningLog small := l.map entry42

theorem within42 (l : SigningLog big) : (history42 l).WithinLifetime ↔ l.WithinLifetime := by
  unfold SigningLog.WithinLifetime history42
  rw [List.length_map]

theorem contains42 (l : SigningLog big) (m : Message) (x : Compact) (y : Full)
    (h : get42 x=some y) : (history42 l).Contains m x ↔ l.Contains m y := by
  constructor
  · rintro ⟨e,he,hm,hs⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    change response v.2=some x at hs
    cases hr : v.2 with
    | none => simp [response,hr] at hs
    | some u =>
      have hu : put42 u=some x := by simpa only [response,hr,Option.bind_some] using hs
      have eq := Option.some.inj ((get_put hu).symm.trans h)
      exact ⟨v,hv,hm,by rw [hr,eq]⟩
  · rintro ⟨e,he,hm,hs⟩
    refine ⟨entry42 e,List.mem_map.mpr ⟨e,he,rfl⟩,hm,?_⟩
    change response e.2=some x
    simpa only [response,hs,Option.bind_some] using put_get h

def forward42 (W : OracleSpec.{0,0} I) :
    OracleComp (W + SigningSpec small) α → OracleComp (W + SigningSpec big) α
  | .pure x => .pure x
  | .liftBind (.inl q) next => .liftBind (.inl q) fun a => forward42 W (next a)
  | .liftBind (.inr m) next => .liftBind (.inr m) fun y => forward42 W (next (response y))

theorem interaction42 (world : QueryImpl W M) (sg : Message → M (Option Full))
    (a : OracleComp (W+SigningSpec small) α) (k : α → SigningLog small → M β) :
    interpret (z:=small) world (fun m => response <$> sg m) a k =
      interpret (z:=big) world sg (forward42 W a) (fun x l => k x (history42 l)) := by
  induction a using PFunctor.FreeM.induction generalizing k with
  | pure x =>
    change interpret world _ (.pure x) k=interpret world sg (.pure x) _
    rw [interpret_pure,interpret_pure]; rfl
  | lift_bind q next ih =>
    cases q with
    | inl q =>
      rw [forward42,interpret_world,interpret_world]
      exact congrArg (fun f => world q >>= f) (funext fun u => ih u k)
    | inr m =>
      rw [forward42,interpret_sign,interpret_sign,bind_map_left]
      exact congrArg (fun f => sg m >>= f) (funext fun y =>
        ih (response y) (fun x l => k x (⟨m,response y⟩::l)))

def mapped42 (f : Forgery small) : Option (Forgery big) := (get42 f.signature).map fun y => ⟨f.message,y⟩
def reduce42 (W : OracleSpec.{0,0} I) (a : Client W small) : Client W big :=
  fun pk => PFunctor.FreeM.map (fun f => f.bind mapped42) (forward42 W (a pk))
def verify42 (vr : Message → PublicKey → Full → M (Option Unit)) (m : Message) (pk : PublicKey)
    (x : Compact) : M (Option Unit) := match get42 x with | none => pure none | some y => vr m pk y

theorem verdict42 (l : SigningLog big) (f : Forgery small) (y : Full)
    (hy : get42 f.signature=some y) (accept : Bool) :
    verdict (history42 l) f accept = verdict l (⟨f.message,y⟩ : Forgery big) accept := by
  classical
  simp [verdict,within42 l,contains42 l f.message f.signature y hy]
omit [Codec42] in
theorem verdict_none42 (l : SigningLog small) (f : Forgery small) : verdict l f false=false := by
  classical
  simp [verdict]

/-- Stronger than domination: both games are the identical complete effect tree. If the
reported rank is invalid, the compact verifier and the original adversary both stop without HASH. -/
noncomputable def joint42 (world : QueryImpl W M) (draw : M SecretKey)
    (kg : SecretKey → M (Option PublicKey)) (sg : SecretKey → Message → M (Option Full))
    (vr : Message → PublicKey → Full → M (Option Unit)) (a : Client W small) (done : Bool → M β) : M β := do
  let sk ← draw
  let some pk ← kg sk | done false
  interpret (z:=big) world (sg sk) (forward42 W (a pk)) fun last l => do
    let some f := last | done false
    let some y := get42 f.signature | done false
    let accepted ← vr f.message pk y
    done (verdict l (⟨f.message,y⟩ : Forgery big) accepted.isSome)

theorem small_joint42 (world : QueryImpl W M) (draw : M SecretKey)
    (kg : SecretKey → M (Option PublicKey)) (sg : SecretKey → Message → M (Option Full))
    (vr : Message → PublicKey → Full → M (Option Unit)) (a : Client W small) (done : Bool → M β) :
    gameCore (z:=small) world draw kg (fun sk m => response <$> sg sk m) (verify42 vr) a done =
      joint42 world draw kg sg vr a done := by
  unfold gameCore joint42
  apply congrArg (fun k => draw >>= k)
  funext sk
  apply congrArg (fun k => kg sk >>= k)
  funext op
  cases op with
  | none => rfl
  | some pk =>
    dsimp only
    rw [interaction42]
    apply congrArg (interpret (z:=big) world (sg sk) (forward42 W (a pk)))
    funext last l
    cases last with
    | none => rfl
    | some f =>
      dsimp only
      cases hy : get42 f.signature with
      | none => simp only [verify42,hy,pure_bind,Option.isSome_none,verdict_none42]
      | some y =>
        simp only [verify42,hy]
        apply congrArg (fun k => vr f.message pk y >>= k)
        funext ans
        rw [verdict42 l f y hy]

theorem big_joint42 (world : QueryImpl W M) (draw : M SecretKey)
    (kg : SecretKey → M (Option PublicKey)) (sg : SecretKey → Message → M (Option Full))
    (vr : Message → PublicKey → Full → M (Option Unit)) (a : Client W small) (done : Bool → M β) :
    gameCore (z:=big) world draw kg sg vr (reduce42 W a) done = joint42 world draw kg sg vr a done := by
  unfold gameCore joint42
  apply congrArg (fun k => draw >>= k)
  funext sk
  apply congrArg (fun k => kg sk >>= k)
  funext op
  cases op with
  | none => rfl
  | some pk =>
    dsimp only [reduce42]
    rw [interpret_map]
    apply congrArg (interpret (z:=big) world (sg sk) (forward42 W (a pk)))
    funext last l
    cases last with
    | none => rfl
    | some f =>
      cases hy : get42 f.signature <;> simp only [Option.bind_some,mapped42,hy,Option.map_none,Option.map_some]

theorem same_game42 (world : QueryImpl W M) (draw : M SecretKey)
    (kg : SecretKey → M (Option PublicKey)) (sg : SecretKey → Message → M (Option Full))
    (vr : Message → PublicKey → Full → M (Option Unit)) (a : Client W small) (done : Bool → M β) :
    gameCore (z:=small) world draw kg (fun sk m => response <$> sg sk m) (verify42 vr) a done =
    gameCore (z:=big) world draw kg sg vr (reduce42 W a) done :=
  (small_joint42 world draw kg sg vr a done).trans (big_joint42 world draw kg sg vr a done).symm

end ShrincsGolfCandidate.CounterRank.Protocol
