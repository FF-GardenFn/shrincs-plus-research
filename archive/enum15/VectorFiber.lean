import Fiber
import Language
namespace ShrincsGolfCandidate.Enum15.Language
open ShrincsGolfCandidate.Enum15

/-- The mathematical public decoder, conditioned on a fixed topologically earlier sibling target. -/
def vectorAt (w n s a : Nat) (t : Carry) (q : Answer) : Option (List Nat) :=
  (select (count w n s a) t q).bind (unrank w n s a)

theorem vector_iff_rank {w n s a : Nat} {v : List Nat} (hv : Legal w n s a v) (t : Carry) (q : Answer) :
    vectorAt w n s a t q = some v ↔ select (count w n s a) t q = some (rank w n s a v) := by
  unfold vectorAt
  cases hs : select (count w n s a) t q with
  | none => simp
  | some r =>
    obtain ⟨hg,he,_⟩ := read_select hs
    have hr : r<count w n s a := he ▸ (word_fields _ hg).1
    obtain ⟨x,hu,_,hx⟩ := unrank_in_range w n s a r hr
    constructor
    · intro h
      change unrank w n s a r = some v at h
      rw [hu] at h
      have e := Option.some.inj h
      subst x;rw [hx]
    · intro h
      have e := Option.some.inj h
      change unrank w n s a r=some v
      rw [e]
      exact (rank_in_range w n s a v hv).2

/-- Composition with the exact 256-bit digest fiber: the target and the entire vector are fixed. -/
def vectorFiber {w n s a : Nat} (v : List Nat) (hv : Legal w n s a v)
    (bound : 489 * count w n s a < 2^121) (t : Carry) :
    Iso (High × Fin 489) {q : Answer // vectorAt w n s a t q = some v} :=
  let j : Fin (count w n s a) := ⟨rank w n s a v,(rank_in_range _ _ _ _ _ hv).1⟩
  let b := pairFiber (count w n s a) bound j t
  { to := fun x => ⟨(b.to x).val,(vector_iff_rank hv t _).2 (b.to x).property⟩
    inv := fun q => b.inv ⟨q.val,(vector_iff_rank hv t _).1 q.property⟩
    inv_to := fun p => b.inv_to p
    to_inv := fun q => by
      apply Subtype.ext
      exact congrArg (fun z : {q : Answer // select (count w n s a) t q=some j.val} => z.val)
        (b.to_inv ⟨q.val,(vector_iff_rank hv t _).1 q.property⟩) }

theorem vector_shifted_target (w n s a : Nat) (t d : Carry) (q : Answer) :
    vectorAt w n s a (t ^^^ d) (shift (count w n s a) d q) = vectorAt w n s a t q := by
  unfold vectorAt; rw [shifted_target]

end ShrincsGolfCandidate.Enum15.Language
