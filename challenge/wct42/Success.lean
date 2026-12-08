import ShrincsGolfCandidate.CounterRank.Canonical
import ShrincsGolfCandidate.CounterRank.Charges
import ShrincsGolfCandidate.CounterRank.Submission
import ShrincsGolfCandidate.CounterRank.Secure
namespace ShrincsGolfCandidate.CounterRank
open ShrincsGolf OracleComp ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Codebook
open ShrincsGolfCandidate.Wct5.Scheme ShrincsGolfCandidate.Wct5.Wire ShrincsGolfCandidate.Wct5.Budgets

def RankedOutputs : Prop := ∀ (h : Hash) (p : Program) (input : Input submission42.sizes p),
    (evalWithAnswerFn h (submission42.run p input)).output =
      evalWithAnswerFn h (Protocol.rankedOf42 idealProgram p input)

theorem every_from_frames42 (machine : RankedOutputs) (h : Hash) (sk : SecretKey)
    (ft : ∀ m : Message, ∃ c<ftsCap, (decodeHMsg (h (wireHMsg c (nonce42 h sk m) m))).isSome=true)
    (ht : ∀ i : HtPos, ∃ c<htCap i.1.val,
      (decodeWots (h (frame42 i.1.val i.2.val (canonHtCurRoot h (skSeedOf sk) i.1.val i.2.val) c))).isSome=true) :
    evalWithAnswerFn h (submission42.everyMessageSucceeds sk)=true := by
  obtain ⟨pk,hpk⟩ := ParentRoots.evalWithAnswerFn_keygenIdeal_exists h sk
  have kg : (evalWithAnswerFn h (submission42.run .keygen sk)).output=some pk :=
    (machine h .keygen sk).trans hpk
  apply all_fixed42 (Finset.univ : Finset Message).toList (submission42.honest sk) h
  intro m
  obtain ⟨y,x,hy,hx⟩ := canonical_good42 h sk m (ft m) ht
  apply honest_success42 submission42 h sk m pk x kg
  · rw [machine]
    change evalWithAnswerFn h (Protocol.response <$> signIdeal (sk,m)) = some x
    rw [evalWithAnswerFn_map,hy]
    exact hx
  · rw [machine]
    change evalWithAnswerFn h (match expand x with | none => pure none | some z => verifyIdeal (m,pk,z))=some ()
    rw [expand_pack hx]
    exact ShrincsGolfCandidate.Wct5.Scheme.honest_correct h sk m pk y hpk hy
end ShrincsGolfCandidate.CounterRank
