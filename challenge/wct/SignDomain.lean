import ShrincsGolfCandidate.WctCompact.Fields

namespace ShrincsGolfCandidate.WctCompact
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Codebook
open ShrincsGolfCandidate.Wct5.Wire ShrincsGolfCandidate.Wct5.Scheme

/-- A postcondition at a fixed oracle. Bind exposes the concrete answer without unfolding the next stage. -/
def inDomain (h : Hash) (p : OracleComp HashSpec (Option (Bytes S_BYTES))) : Prop :=
  ∀ y, evalWithAnswerFn h p=some y → Domain y

theorem inDomain_bind (h : Hash) (p : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec (Option (Bytes S_BYTES)))
    (ok : ∀ a, evalWithAnswerFn h p=a → inDomain h (f a)) : inDomain h (p >>= f) := by
  unfold inDomain
  rw [evalWithAnswerFn_bind]
  exact ok _ rfl

theorem inDomain_none (h : Hash) : inDomain h (pure none) := by
  intro y hy
  rw [evalWithAnswerFn_pure] at hy
  cases hy

theorem inDomain_some (h : Hash) (y : Bytes S_BYTES) (ok : Domain y) : inDomain h (pure (some y)) := by
  intro z hz
  rw [evalWithAnswerFn_pure] at hz
  exact (Option.some.inj hz) ▸ ok

attribute [local irreducible] searchLoop signWctLoop signHtLoop encodeSig

/-- Every successful output of the original ideal signing program lies in the wire domain. -/
theorem sign_domain (h : Hash) (sk : SecretKey) (msg : Message) : inDomain h (signIdeal (sk,msg)) := by
  unfold signIdeal
  apply inDomain_bind
  intro ra _
  apply inDomain_bind
  rintro (_ | ⟨ctr,pos,coords⟩) hf
  · exact inDomain_none h
  · have hctr := (evalWithAnswerFn_searchLoop_some h _ _ M_FTS 0 ctr (pos,coords) hf).2.1
    apply inDomain_bind
    rintro ⟨roots,nodes⟩ _
    apply inDomain_bind
    intro fa _
    apply inDomain_bind
    rintro (_ | ⟨outNodes,outCtrs⟩) _
    · exact inDomain_none h
    · apply inDomain_some
      exact honest_fields _ ctr (by simpa only [Nat.zero_add] using hctr) rfl

theorem sign_roundtrip (h : Hash) (sk : SecretKey) (msg : Message) (sig : Bytes S_BYTES)
    (hs : evalWithAnswerFn h (signIdeal (sk,msg))=some sig) : expand (pack sig)=sig :=
  expand_pack sig (sign_domain h sk msg sig hs)

end ShrincsGolfCandidate.WctCompact
