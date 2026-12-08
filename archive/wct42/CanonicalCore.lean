import ShrincsGolfCandidate.CounterRank.SignGood
import ShrincsGolfCandidate.Wct5.Budgets

namespace ShrincsGolfCandidate.CounterRank
open ShrincsGolf OracleComp ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Codebook
open ShrincsGolfCandidate.Wct5.Scheme ShrincsGolfCandidate.Wct5.Wire ShrincsGolfCandidate.Wct5.Budgets

theorem position_step42 (l : Nat) (hl : l<D_LAYERS) :
    htRemPosBound l=2^htHeight l * htRemPosBound (l+1) := by
  have v : l=0 ∨ l=1 ∨ l=2 ∨ l=3 ∨ l=4 := by unfold D_LAYERS at hl; omega
  rcases v with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Six finite families suffice. Positional bounds are propagated by integer division.
The two root equations below are discharged from the parent's forest/tree identities. -/
theorem sign_from_positions42 (h : Hash) (sk : SecretKey) (m : Message) (R : Nat → Nat → Node)
    (ft : ∃ c<ftsCap,(decodeHMsg (h (wireHMsg c (nonce42 h sk m) m))).isSome=true)
    (ht : ∀ i : HtPos, ∃ c<htCap i.1.val,
      (decodeWots (h (frame42 i.1.val i.2.val (R i.1.val i.2.val) c))).isSome=true)
    (forest : ∀ (pos : BitVec 42) coords, seedRoot42 h (skSeedOf sk) pos.toNat coords=R 0 pos.toNat)
    (tree : ∀ l pos v, next42 h (skSeedOf sk) l pos v=R (l+1) (pos/2^htHeight l)) :
    ∃ y x, evalWithAnswerFn h (signIdeal (sk,m))=some y ∧ pack y=some x := by
  apply sign_early42 h sk m (fun l pos root => pos<htRemPosBound l ∧ root=R l pos) ft
  · intro pos coords
    exact ⟨pos.isLt,forest pos coords⟩
  · rintro l pos root hl ⟨hb,rfl⟩
    exact ht ⟨⟨l,hl⟩,⟨pos,hb⟩⟩
  · rintro l pos root hl ⟨hb,_⟩ v
    refine ⟨Nat.div_lt_of_lt_mul ?_,tree l pos v⟩
    rw [←position_step42 l (by omega)]; exact hb
end ShrincsGolfCandidate.CounterRank
