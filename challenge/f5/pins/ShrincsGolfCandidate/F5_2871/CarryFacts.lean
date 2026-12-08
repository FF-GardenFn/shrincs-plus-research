import ShrincsGolfCandidate.F5_2871.Wire

/-!
# F5_2871 WOTS+C Carry Facts & Parameterized Submission Constructor

Derived from the accepted leader's `F5_2871/CarryFacts.lean` (organizer master `de9b7034946b`), Apache 2.0.
Changed for the dense layer labels (`f5/SPEC.md`): `wots_incomparableC` keeps its statement; its proof gets
equality of every digit from the fixed digit sum and then applies the restated `acceptC_inj` (equality of all
`extractDigitC` coordinates). `f5Sub` now has `sizes.signature = 2870`. Every other statement is the leader's.

Provides:
- `f5Sub`: parameterized `Submission` with `sizes := { signature := SIG_BYTES }`, so
  `Completeness`, `Budgets`, and `Security` compile independently of `Images.lean`;
- `wots_pos_chainC`: every structurally valid carry digest has a digit below `w - 1`;
- `wots_incomparableC`: two digests accepted for the same target with pointwise ordered digits
  are equal (WOTS+C unforgeability);
- `verify_steps_sumC`: constant WOTS+C verification step sum.
-/

namespace ShrincsGolfCandidate.F5_2871.Spec

open ShrincsGolf BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode

/-- Parameterized `F5_2871` submission (`sizes.signature = 2870` definitionally). -/
def f5Sub (layout : Layout) (image : Program → Riscv.Image) : Submission :=
  { sizes := { signature := SIG_BYTES }, layout := layout, image := image }

/-- Output refinement interface for any `F5_2871` RV64IM image pair against `Spec` + `Wire`. -/
def F5OutputRefines (layout : Layout) (image : Program → Riscv.Image) : Prop :=
  (∀ h sk, (evalWithAnswerFn h ((f5Sub layout image).run .keygen sk)).output =
    some (keygenF h sk)) ∧
  (∀ h sk msg, (evalWithAnswerFn h ((f5Sub layout image).run .sign (sk, msg))).output =
    (signStructF h sk msg).map WireCodec.encodeSig) ∧
  (∀ h msg pk sig, (evalWithAnswerFn h ((f5Sub layout image).run .verify (msg, pk, sig))).output =
    if verifyWireF h pk msg sig then some () else none)

/-- Every oracle query made by all three `F5_2871` programs has at most 6 compression blocks (`q.1 < 6`). -/
def F5QueriesBounded (layout : Layout) (image : Program → Riscv.Image) : Prop :=
  ∀ (p : Program) (input : Input (f5Sub layout image).sizes p),
    AllQueriesBounded ((f5Sub layout image).run p input)

/-- The constant sum forces a digit below `w - 1` in every structurally valid digest. -/
theorem wots_pos_chainC (l : Fin 4) (dig : Node) (valid : wotsValidC l dig.1 dig.2 = true) :
    ∃ c : Fin (htL l), extractDigitC l dig.1 dig.2 c < htW l - 1 := by
  have hs := extractDigitC_sum l dig.1 dig.2 valid
  by_contra hn
  push Not at hn
  have hge : htL l * (htW l - 1) ≤ ∑ c : Fin (htL l), extractDigitC l dig.1 dig.2 c := by
    calc htL l * (htW l - 1) = ∑ _c : Fin (htL l), (htW l - 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun c _ => hn c
  rw [hs] at hge
  have hlt : htTargetSum l < htL l * (htW l - 1) := by fin_cases l <;> decide
  omega

/-- Two digests accepted for the same target, with pointwise ordered digits, are equal. -/
theorem wots_incomparableC (l : Fin 4) (t : Nat) {p q : Node}
    (hp : wotsAcceptC l p.1 p.2 t = true) (hq : wotsAcceptC l q.1 q.2 t = true)
    (hle : ∀ c : Fin (htL l), extractDigitC l p.1 p.2 c ≤ extractDigitC l q.1 q.2 c) : p = q := by
  have vp : wotsValidC l p.1 p.2 = true := (Bool.and_eq_true _ _ |>.mp hp).1
  have vq : wotsValidC l q.1 q.2 = true := (Bool.and_eq_true _ _ |>.mp hq).1
  have sp := extractDigitC_sum l p.1 p.2 vp
  have sq := extractDigitC_sum l q.1 q.2 vq
  have heq : ∀ c : Fin (htL l), extractDigitC l p.1 p.2 c = extractDigitC l q.1 q.2 c := by
    have hsum : ∑ c : Fin (htL l), extractDigitC l p.1 p.2 c =
        ∑ c : Fin (htL l), extractDigitC l q.1 q.2 c := by rw [sp, sq]
    exact fun c => (Finset.sum_eq_sum_iff_of_le (fun c _ => hle c)).mp hsum c (Finset.mem_univ c)
  exact acceptC_inj l t hp hq heq

/-- Constant WOTS+C verification step sum for any structurally valid carry digest. -/
theorem verify_steps_sumC (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true) :
    (∑ c : Fin (htL l), (htW l - 1 - extractDigitC l lo hi c)) = htVerifyChains l := by
  have hle : ∀ c, extractDigitC l lo hi c ≤ htW l - 1 := fun c => extractDigitC_le_max l lo hi valid c
  have hadd : (∑ c : Fin (htL l), (htW l - 1 - extractDigitC l lo hi c)) +
      ∑ c : Fin (htL l), extractDigitC l lo hi c = htL l * (htW l - 1) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun c _ => Nat.sub_add_cancel (hle c))]
    simp
  rw [extractDigitC_sum l lo hi valid] at hadd
  unfold htVerifyChains
  omega

end ShrincsGolfCandidate.F5_2871.Spec

#print axioms ShrincsGolfCandidate.F5_2871.Spec.wots_incomparableC
