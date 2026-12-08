import ShrincsGolfCandidate.Tail7.Security.Weight
import ShrincsGolfCandidate.Tail7.CompletenessFiber
import ShrincsGolfCandidate.Tail7.CompletenessTop

/-!
# Tail7: completeness (package `complete`)

`completeness7`: the contract's `Completeness` for any submission `⟨sizes7, layout, image⟩` whose images
compute `idealProgram7` (`OutputRefines7`, left as a hypothesis exactly as the parent leaves `OutputRefines`), from
the parent's completeness argument and the results of the other Tail7 packages, taken as explicit hypotheses.

1. **Fixed oracle** (`everyMessageSucceeds7_of_parent`). If the search stops at `c` under `h` and the parent's
   ideal signer succeeds on every message under `h' = swapHash c h`, Tail7's honest run succeeds on every message
   under `h`. The new point is the verifier: the completion of `dropByte σ` gives back the parent's honest
   signature `σ` (hypothesis `CompletionRecovers`, stated in the parent's world `h'`, where the root children agree
   on `f7` because `Fpar c h' s` holds).
2. **Weighted fibre** (`fracOn_weight_le`). Over an eager table, the parent's fibre bound
   (`CompletenessFiber.lean`, the parent's argument over any finite domain) gives, for every weight `W` that reads
   only circuit/`PRF` answers (tags `< 3`), `Pr[W ∧ the parent fails] ≤ tailT · Pr[W]`.
3. **The swap** (`fracOn_swap`). On a finite domain closed under `swapQ c` (`closeQ`), reading the table through
   the swap is a bijection of tables, so `Pr[E (swapHash c h)] = Pr[E h]`.
4. **Sum** (`completeness7`). `Pr[fail] ≤ Pr[winner = none] + Σ_{c < cap} tailT · Pr[winner = some c]
   ≤ 2^-130 + tailT ≤ 2^-128`, with `tailT = 4 · 2^-364 + 2^-150 + 2^-129` the parent's tail sum (the same on
   #375 and on #403: #403 changed the proofs of `conc_tail` and `cap_tail`, not their bounds). The search misses
   its cap `SEARCH_CAP = 28672` with probability at most `(255/256)^28671 ≈ 2^-161.9`, inside `2^-130`.

The final form is `completeness7_of_spec`: `CompletionRecovers` is derived from `honestTop` (the parent's honest
signature at the top layer, proved in `CompletenessTop.lean`) and `CompletionSpec` (the completion restores a
signature whose eight dropped bits already equal `f7` of the on-path child the parent's verifier computes on it).
-/

namespace ShrincsGolfCandidate.Tail7.Completeness

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Budgets
open ShrincsGolfCandidate.Tail7
open ShrincsGolfCandidate.Tail7.Security
open scoped BigOperators ENNReal

/-! ### 1. Fixed oracle -/

section FixedOracle

/-- The parent's ideal signer fails on some message under `h`. -/
def ParentFails (sk : SecretKey) (h : Hash) : Prop :=
  ∃ msg, evalWithAnswerFn h (signIdeal (sk, msg)) = none

/-- The images of a Tail7 submission return `idealProgram7`'s outputs on every oracle (the parent's
    `OutputRefines`, for the new programs and sizes). -/
def OutputRefines7 (layout : Layout) (image : Program → Riscv.Image) : Prop :=
  ∀ (h : Hash) (p : Program) (input : Input sizes7 p),
    (evalWithAnswerFn h ((⟨sizes7, layout, image⟩ : Submission).run p input)).output =
      evalWithAnswerFn h (idealProgram7 p input)

/-- Step 1's new point, in the parent's world: when the parent's top tree has root children agreeing on `f7`,
    the completion of the dropped parent's honest signature gives the signature back. -/
def CompletionRecovers (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES)) : Prop :=
  ∀ (h : Hash) (sk : SecretKey) (msg : Message) (σ : Bytes S_BYTES),
    f7 (evalWithAnswerFn h (buildL3CacheM (skSeedOf sk))).leftChild =
      f7 (evalWithAnswerFn h (buildL3CacheM (skSeedOf sk))).rightChild →
    evalWithAnswerFn h (signIdeal (sk, msg)) = some σ →
    evalWithAnswerFn h (completeM msg (dropByte σ)) = σ

theorem keygenIdeal7_eq_none_iff (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (keygenIdeal7 sk) = none ↔ winner h (skSeedOf sk) = none := by
  rw [evalWithAnswerFn_keygenIdeal7 h sk (spineOf_buildL3CacheM h (skSeedOf sk))]
  show _ ↔ firstMatch h (canonSpine h (skSeedOf sk)).kl (canonSpine h (skSeedOf sk)).kr
    (canonSpine h (skSeedOf sk)).s6 (canonSpine h (skSeedOf sk)).s7 (canonSpine h (skSeedOf sk)).xL SEARCH_CAP 0 = none
  cases firstMatch h (canonSpine h (skSeedOf sk)).kl (canonSpine h (skSeedOf sk)).kr
    (canonSpine h (skSeedOf sk)).s6 (canonSpine h (skSeedOf sk)).s7 (canonSpine h (skSeedOf sk)).xL SEARCH_CAP 0 <;>
    simp

theorem winner_lt_cap {h : Hash} {s : BitVec 128} {c : Nat} (hw : winner h s = some c) : c < SEARCH_CAP := by
  have hw' : firstMatch h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 (canonSpine h s).s7
      (canonSpine h s).xL SEARCH_CAP 0 = some c := hw
  have := ((firstMatch_eq_some_iff h _ _ _ _ _ SEARCH_CAP 0 c).mp hw').2.1
  omega

/-- On the event `Fpar c h s` the parent's top tree under `h` has root children agreeing on `f7`
    (it is the trial at tree word `0`). -/
theorem children_agree_of_Fpar {c : Nat} {h : Hash} {s : BitVec 128} (hF : Fpar c h s) :
    f7 (evalWithAnswerFn h (buildL3CacheM s)).leftChild = f7 (evalWithAnswerFn h (buildL3CacheM s)).rightChild := by
  have h0 : f7 (merkleNodeOf (trialY h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6
      (canonSpine h s).s7 0)) = f7 (canonSpine h s).xL := hF.1
  rw [(trialAt_zero_canon h s).2.2] at h0
  rw [evalWithAnswerFn_buildL3CacheM_eq]
  simp only [MerkleTree.leftChild, MerkleTree.rightChild]
  exact h0.symm

variable (layout : Layout) (image : Program → Riscv.Image)

theorem honest7_success (href : OutputRefines7 layout image) (h : Hash) (sk : SecretKey) (msg : Message)
    (pk : PublicKey) (sig : Bytes S7_BYTES)
    (hkg : evalWithAnswerFn h (keygenIdeal7 sk) = some pk)
    (hsg : evalWithAnswerFn h (signIdeal7 (sk, msg)) = some sig)
    (hvf : evalWithAnswerFn h (verifyIdeal7 (msg, pk, sig)) = some ()) :
    (evalWithAnswerFn h ((⟨sizes7, layout, image⟩ : Submission).honest sk msg)).success = true := by
  have hk : (evalWithAnswerFn h ((⟨sizes7, layout, image⟩ : Submission).run .keygen sk)).output = some pk :=
    (href h .keygen sk).trans hkg
  have hs : (evalWithAnswerFn h ((⟨sizes7, layout, image⟩ : Submission).run .sign (sk, msg))).output =
      some sig :=
    (href h .sign (sk, msg)).trans hsg
  have hv : (evalWithAnswerFn h ((⟨sizes7, layout, image⟩ : Submission).run .verify (msg, pk, sig))).output =
      some () :=
    (href h .verify (msg, pk, sig)).trans hvf
  simp only [Submission.honest, evalWithAnswerFn_bind, hk, hs, evalWithAnswerFn_pure]
  change (evalWithAnswerFn h ((⟨sizes7, layout, image⟩ : Submission).run .verify (msg, pk, sig))).output.isSome =
    true
  rw [hv]
  rfl

theorem everyMessageSucceeds7_of_honest (h : Hash) (sk : SecretKey)
    (hhon : ∀ msg : Message,
      (evalWithAnswerFn h ((⟨sizes7, layout, image⟩ : Submission).honest sk msg)).success = true) :
    evalWithAnswerFn h ((⟨sizes7, layout, image⟩ : Submission).everyMessageSucceeds sk) = true := by
  have loop : ∀ (messages : List Message),
      evalWithAnswerFn h
        (forIn messages true fun msg ok => do
          let result ← (⟨sizes7, layout, image⟩ : Submission).honest sk msg
          pure (ForInStep.yield (ok && result.success))) = true := by
    intro messages
    induction messages with
    | nil => simp only [List.forIn_nil, evalWithAnswerFn_pure]
    | cons msg rest ih =>
      rw [List.forIn_cons]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hhon, Bool.and_true]
      exact ih
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList

/-- **Step 1 (fixed oracle).** If the search stops at `c` under `h` and the parent's ideal signer succeeds on
    every message under `swapHash c h`, Tail7's honest run succeeds on every message under `h`. -/
theorem everyMessageSucceeds7_of_parent (href : OutputRefines7 layout image)
    (hWin : ∀ (h : Hash) (s : BitVec 128) (c : Nat), c < SEARCH_CAP →
      (winner h s = some c ↔ Fpar c (swapHash c h) s))
    (hKg : ∀ (h : Hash) (sk : SecretKey) (c : Nat), winner h (skSeedOf sk) = some c →
      evalWithAnswerFn h (keygenIdeal7 sk) = evalWithAnswerFn (swapHash c h) (keygenIdeal sk))
    (hSg : ∀ (h : Hash) (sk : SecretKey) (m : Message) (c : Nat), winner h (skSeedOf sk) = some c →
      evalWithAnswerFn h (signIdeal7 (sk, m)) = (evalWithAnswerFn (swapHash c h) (signIdeal (sk, m))).map dropByte)
    (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES))
    (hVf : ∀ (h : Hash) (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES),
      evalWithAnswerFn h (verifyIdeal7 (m, pk, s)) =
        evalWithAnswerFn h (verifyIdeal (m, pk, evalWithAnswerFn h (completeM m s))))
    (hVfSwap : ∀ (c : Nat) (h : Hash) (x : Message × PublicKey × Bytes S_BYTES),
      evalWithAnswerFn (swapHash c h) (verifyIdeal x) = evalWithAnswerFn h (verifyIdeal x))
    (hCmSwap : ∀ (c : Nat) (h : Hash) (m : Message) (s : Bytes S7_BYTES),
      evalWithAnswerFn (swapHash c h) (completeM m s) = evalWithAnswerFn h (completeM m s))
    (hRec : CompletionRecovers completeM)
    (h : Hash) (sk : SecretKey) (c : Nat) (hw : winner h (skSeedOf sk) = some c)
    (hpar : ¬ ParentFails sk (swapHash c h)) :
    evalWithAnswerFn h ((⟨sizes7, layout, image⟩ : Submission).everyMessageSucceeds sk) = true := by
  have hF : Fpar c (swapHash c h) (skSeedOf sk) := (hWin h (skSeedOf sk) c (winner_lt_cap hw)).mp hw
  have hagree := children_agree_of_Fpar hF
  apply everyMessageSucceeds7_of_honest layout image h sk
  intro msg
  obtain ⟨pk, hpk⟩ := evalWithAnswerFn_keygenIdeal_exists (swapHash c h) sk
  cases hσ : evalWithAnswerFn (swapHash c h) (signIdeal (sk, msg)) with
  | none => exact absurd ⟨msg, hσ⟩ hpar
  | some σ =>
    apply honest7_success layout image href h sk msg pk (dropByte σ)
    · rw [hKg h sk c hw, hpk]
    · rw [hSg h sk msg c hw, hσ]; rfl
    · rw [hVf h msg pk (dropByte σ), ← hCmSwap c h msg (dropByte σ),
        hRec (swapHash c h) sk msg σ hagree hσ, ← hVfSwap c h (msg, pk, σ)]
      exact honest_correct (swapHash c h) sk msg pk σ hpk hσ

end FixedOracle

/-! ### 2. Eager tables -/

section Tables

/-- `Pr[E]` for an oracle drawn as a uniform table on the finite domain `D` (zero elsewhere). -/
noncomputable def fracOn (D : Finset Query) (E : Hash → Prop) : ENNReal :=
  (Nat.card {g : D → BitVec 256 // E (extend D ∅ g)} : ENNReal) / (Nat.card (D → BitVec 256) : ENNReal)

/-- The lazy random oracle on a computation is the uniform table on any finite domain containing its footprint. -/
theorem probOutput_eq_fracOn {α : Type} [DecidableEq α] (oa : OracleComp HashSpec α) (D : Finset Query)
    (hD : footprint oa ⊆ D) (x : α) :
    Pr[= x | withRandomOracle oa] = fracOn D (fun h => evalWithAnswerFn h oa = x) := by
  have heager := hashEager oa D hD ∅
  unfold fracOn
  rw [probOutput_def, withRandomOracle, heager, ← probOutput_def,
    ← probEvent_eq_eq_probOutput, probEvent_bind_eq_tsum]
  have hstep : ∀ g : D → BitVec 256,
      Pr[fun b => b = x | (pure (evalWithAnswerFn (extend D ∅ g) oa) : ProbComp α)] =
        if evalWithAnswerFn (extend D ∅ g) oa = x then 1 else 0 := by
    intro g
    by_cases hb : evalWithAnswerFn (extend D ∅ g) oa = x
    · simp [hb]
    · have hb' : ¬ x = evalWithAnswerFn (extend D ∅ g) oa := fun e => hb e.symm
      simp [hb, hb']
  simp_rw [hstep]
  let _ : SampleableType (D → BitVec 256) := tableSampler D
  have hprobUnif : ∀ g : D → BitVec 256,
      Pr[= g | tableDraw D] = (Fintype.card (D → BitVec 256) : ENNReal)⁻¹ := by
    intro g
    unfold tableDraw
    rw [probOutput_uniformSample]
  simp_rw [hprobUnif]
  rw [tsum_fintype, Finset.sum_congr rfl (fun g _ => by rw [mul_ite, mul_one, mul_zero]),
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv, ← Fintype.card_subtype, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

theorem fracOn_congr (D : Finset Query) {E F : Hash → Prop} (hEF : ∀ h, E h ↔ F h) :
    fracOn D E = fracOn D F := by
  have : E = F := funext fun h => propext (hEF h)
  rw [this]

/-- Union bound. -/
theorem fracOn_union_le (D : Finset Query) (E E1 : Hash → Prop) (S : Finset Nat) (E2 : Nat → Hash → Prop)
    (himp : ∀ h, E h → E1 h ∨ ∃ c ∈ S, E2 c h) :
    fracOn D E ≤ fracOn D E1 + ∑ c ∈ S, fracOn D (E2 c) := by
  classical
  simp only [fracOn, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← add_mul]
  refine mul_le_mul' ?_ le_rfl
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsub : (Finset.univ.filter fun g : D → BitVec 256 => E (extend D ∅ g)) ⊆
      (Finset.univ.filter fun g : D → BitVec 256 => E1 (extend D ∅ g)) ∪
        S.biUnion (fun c => Finset.univ.filter fun g : D → BitVec 256 => E2 c (extend D ∅ g)) := by
    intro g hg
    rcases himp _ (Finset.mem_filter.mp hg).2 with h1 | ⟨c, hc, h2⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Nat.add_le_add_left (Finset.card_biUnion_le (s := S)
    (t := fun c => Finset.univ.filter fun g : D → BitVec 256 => E2 c (extend D ∅ g)))
    (Finset.univ.filter fun g : D → BitVec 256 => E1 (extend D ∅ g)).card
  have h3 := h1.trans h2
  calc ((Finset.univ.filter fun g : D → BitVec 256 => E (extend D ∅ g)).card : ENNReal)
      ≤ (((Finset.univ.filter fun g : D → BitVec 256 => E1 (extend D ∅ g)).card +
          ∑ c ∈ S, (Finset.univ.filter fun g : D → BitVec 256 => E2 c (extend D ∅ g)).card : Nat) : ENNReal) := by
        exact_mod_cast h3
    _ = _ := by rw [Nat.cast_add, Nat.cast_sum]

/-- Disjoint events: `Σ_c Pr[f = some c] ≤ 1`. -/
theorem sum_fracOn_some_le (D : Finset Query) (f : Hash → Option Nat) (S : Finset Nat) :
    ∑ c ∈ S, fracOn D (fun h => f h = some c) ≤ 1 := by
  classical
  simp only [fracOn, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  apply ENNReal.div_le_of_le_mul
  rw [one_mul]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdisj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      Disjoint (Finset.univ.filter fun g : D → BitVec 256 => f (extend D ∅ g) = some x)
        (Finset.univ.filter fun g : D → BitVec 256 => f (extend D ∅ g) = some y) := by
    intro x _ y _ hxy
    rw [Finset.disjoint_filter]
    intro g _ h1 h2
    exact hxy (Option.some.inj (h1.symm.trans h2))
  have hcard := Finset.card_biUnion hdisj
  have hle : (S.biUnion fun c => Finset.univ.filter fun g : D → BitVec 256 => f (extend D ∅ g) = some c).card ≤
      Fintype.card (D → BitVec 256) := by
    rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
  rw [hcard] at hle
  exact_mod_cast hle

/-! #### The swap on a closed domain -/

/-- The orbit of `q` under every `swapQ c`, `c < SEARCH_CAP`: `q` and its handle frames at tree words `< cap`. -/
noncomputable def orbitQ (q : Query) : Finset Query :=
  insert q ((Finset.range SEARCH_CAP).image fun j => setWord1 q (BitVec.ofNat 64 j))

/-- The closure of a domain under the swaps. -/
noncomputable def closeQ (D : Finset Query) : Finset Query := D.biUnion orbitQ

theorem subset_closeQ (D : Finset Query) : D ⊆ closeQ D := fun q hq =>
  Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_insert_self _ _⟩

theorem setWord1_setWord1 (q : Query) (a b : BitVec 64) : setWord1 (setWord1 q a) b = setWord1 q b := by
  obtain ⟨n, v⟩ := q
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hW : i < 8 * (64 * (n + 1)) := hi
  simp only [setWord1, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h1 : i < 64
  · simp [h1]
  · have h3 : i - 64 < 8 * (64 * (n + 1)) := by omega
    by_cases h2 : i - 64 < 64
    · simp [h1, h2, hW, h3]
    · have ha : a.getLsbD (i - 64) = false := BitVec.getLsbD_of_ge a (i - 64) (by omega)
      have hb : b.getLsbD (i - 64) = false := BitVec.getLsbD_of_ge b (i - 64) (by omega)
      simp [h1, h2, ha, hb]

theorem swapQ_cases (c : Nat) (q : Query) :
    swapQ c q = q ∨ swapQ c q = setWord1 q (BitVec.ofNat 64 c) ∨ swapQ c q = setWord1 q 0 := by
  unfold swapQ
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem setWord1_mem_orbitQ (q : Query) {j : Nat} (hj : j < SEARCH_CAP) :
    setWord1 q (BitVec.ofNat 64 j) ∈ orbitQ q :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)

theorem swapQ_mem_orbitQ {c : Nat} (hc : c < SEARCH_CAP) {q x : Query} (hx : x ∈ orbitQ q) :
    swapQ c x ∈ orbitQ q := by
  have h0 : setWord1 q 0 ∈ orbitQ q := setWord1_mem_orbitQ q (j := 0) (by unfold SEARCH_CAP; omega)
  rcases Finset.mem_insert.mp hx with hxq | hx'
  · rw [hxq]
    rcases swapQ_cases c q with h | h | h <;> rw [h]
    · exact Finset.mem_insert_self _ _
    · exact setWord1_mem_orbitQ q hc
    · exact h0
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx'
    rcases swapQ_cases c (setWord1 q (BitVec.ofNat 64 j)) with h | h | h <;> rw [h]
    · exact setWord1_mem_orbitQ q (Finset.mem_range.mp hj)
    · rw [setWord1_setWord1]; exact setWord1_mem_orbitQ q hc
    · rw [setWord1_setWord1]; exact h0

theorem swapQ_mem_closeQ (D : Finset Query) {c : Nat} (hc : c < SEARCH_CAP) {q : Query} (hq : q ∈ closeQ D) :
    swapQ c q ∈ closeQ D := by
  obtain ⟨q0, hq0, hq⟩ := Finset.mem_biUnion.mp hq
  exact Finset.mem_biUnion.mpr ⟨q0, hq0, swapQ_mem_orbitQ hc hq⟩

/-- Reading a table through the swap: a permutation of the tables on a closed domain. -/
def swapTab (D : Finset Query) (c : Nat) (hcl : ∀ q ∈ D, swapQ c q ∈ D)
    (hinv : Function.Involutive (swapQ c)) : (D → BitVec 256) ≃ (D → BitVec 256) where
  toFun g q := g ⟨swapQ c q.1, hcl _ q.2⟩
  invFun g q := g ⟨swapQ c q.1, hcl _ q.2⟩
  left_inv g := by funext q; exact congrArg g (Subtype.ext (hinv q.1))
  right_inv g := by funext q; exact congrArg g (Subtype.ext (hinv q.1))

theorem swapHash_extend (D : Finset Query) (c : Nat) (hcl : ∀ q ∈ D, swapQ c q ∈ D)
    (hinv : Function.Involutive (swapQ c)) (g : D → BitVec 256) :
    swapHash c (extend D ∅ g) = extend D ∅ (swapTab D c hcl hinv g) := by
  funext r
  by_cases hr : r ∈ D
  · have hr' : swapQ c r ∈ D := hcl r hr
    simp [swapHash, extend, hr, hr', swapTab]
  · have hr' : swapQ c r ∉ D := fun h => hr (by have := hcl _ h; rwa [hinv r] at this)
    simp [swapHash, extend, hr, hr']

/-- **The swap.** On a domain closed under `swapQ c` (an involution), `Pr[E (swapHash c h)] = Pr[E h]`. -/
theorem fracOn_swap (D : Finset Query) {c : Nat} (hcl : ∀ q ∈ D, swapQ c q ∈ D)
    (hinv : Function.Involutive (swapQ c)) (E : Hash → Prop) :
    fracOn D (fun h => E (swapHash c h)) = fracOn D E := by
  have hc : Nat.card {g : D → BitVec 256 // E (swapHash c (extend D ∅ g))} =
      Nat.card {g : D → BitVec 256 // E (extend D ∅ g)} :=
    Nat.card_congr ((swapTab D c hcl hinv).subtypeEquiv
      (fun g => iff_of_eq (congrArg E (swapHash_extend D c hcl hinv g))))
  simp only [fracOn]
  rw [hc]

/-! #### The weighted fibre -/

/-- The parent's split of a table, as one equivalence. -/
noncomputable def splitE (sk' : Gen.SkD) :
    (Gen.Dc sk' → BitVec 256) ≃ (Gen.Dlo sk' → BitVec 256) × ((Gen.Dm sk' → BitVec 256) × (Gen.Dw sk' → BitVec 256)) :=
  (Gen.splitD sk').trans (Equiv.prodCongr (Equiv.refl _) (Gen.splitH sk'))

theorem hOf_splitE (sk' : Gen.SkD) (g : Gen.Dc sk' → BitVec 256) :
    Gen.hOf sk' (splitE sk' g).1 (splitE sk' g).2.1 (splitE sk' g).2.2 = extend (Gen.Dc sk') ∅ g := by
  show extend _ ∅ ((Gen.splitD sk').symm ((Gen.splitD sk' g).1,
    (Gen.splitH sk').symm ((Gen.splitH sk' (Gen.splitD sk' g).2).1, (Gen.splitH sk' (Gen.splitD sk' g).2).2))) = _
  rw [Prod.mk.eta, Equiv.symm_apply_apply, Prod.mk.eta, Equiv.symm_apply_apply]

theorem card_split (sk' : Gen.SkD) (P : Hash → Prop) :
    (Nat.card {g : Gen.Dc sk' → BitVec 256 // P (extend (Gen.Dc sk') ∅ g)} : ENNReal) =
      ∑ glo : Gen.Dlo sk' → BitVec 256,
        (Nat.card {p : (Gen.Dm sk' → BitVec 256) × (Gen.Dw sk' → BitVec 256) //
          P (Gen.hOf sk' glo p.1 p.2)} : ENNReal) := by
  classical
  have h1 : Nat.card {g : Gen.Dc sk' → BitVec 256 // P (extend (Gen.Dc sk') ∅ g)} =
      Nat.card {x : (Gen.Dlo sk' → BitVec 256) × ((Gen.Dm sk' → BitVec 256) × (Gen.Dw sk' → BitVec 256)) //
        P (Gen.hOf sk' x.1 x.2.1 x.2.2)} :=
    Nat.card_congr ((splitE sk').subtypeEquiv (fun g => by rw [hOf_splitE]))
  have h2 : Nat.card {x : (Gen.Dlo sk' → BitVec 256) × ((Gen.Dm sk' → BitVec 256) × (Gen.Dw sk' → BitVec 256)) //
        P (Gen.hOf sk' x.1 x.2.1 x.2.2)} =
      Nat.card ((glo : Gen.Dlo sk' → BitVec 256) × {p : (Gen.Dm sk' → BitVec 256) × (Gen.Dw sk' → BitVec 256) //
        P (Gen.hOf sk' glo p.1 p.2)}) :=
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun (a : Gen.Dlo sk' → BitVec 256) (b : (Gen.Dm sk' → BitVec 256) × (Gen.Dw sk' → BitVec 256)) =>
        P (Gen.hOf sk' a b.1 b.2)))
  rw [h1, h2]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]

/-- **Weighted fibre.** For a weight `W` reading only tag-`< 3` answers, `Pr[W ∧ the parent fails] ≤ tailT · Pr[W]`
    on any domain containing the parent's trial and search queries. -/
theorem fracOn_weight_le (sk' : Gen.SkD) (W : Hash → Prop)
    (hW : ∀ h1 h2 : Hash, (∀ q, queryTag q < 3 → h1 q = h2 q) → (W h1 ↔ W h2)) :
    fracOn (Gen.Dc sk') (fun h => W h ∧ ParentFails sk'.key h) ≤ Gen.tailT * fracOn (Gen.Dc sk') W := by
  simp only [fracOn]
  rw [← mul_div_assoc]
  apply ENNReal.div_le_div_right
  rw [card_split sk' (fun h => W h ∧ ParentFails sk'.key h), card_split sk' W, Finset.mul_sum]
  refine Finset.sum_le_sum fun glo _ => ?_
  have hWlo : ∀ p : (Gen.Dm sk' → BitVec 256) × (Gen.Dw sk' → BitVec 256),
      W (Gen.hOf sk' glo p.1 p.2) ↔ W (Gen.hLo sk' glo) :=
    fun p => hW _ _ (fun q hq => Gen.hOf_tag_lt3 sk' glo p.1 p.2 q hq)
  by_cases hw : W (Gen.hLo sk' glo)
  · have hA : Nat.card {p : (Gen.Dm sk' → BitVec 256) × (Gen.Dw sk' → BitVec 256) //
          W (Gen.hOf sk' glo p.1 p.2)} =
        Nat.card ((Gen.Dm sk' → BitVec 256) × (Gen.Dw sk' → BitVec 256)) :=
      Nat.card_congr (Equiv.subtypeUnivEquiv (fun p => (hWlo p).mpr hw))
    have hB : Nat.card {p : (Gen.Dm sk' → BitVec 256) × (Gen.Dw sk' → BitVec 256) //
          W (Gen.hOf sk' glo p.1 p.2) ∧ ParentFails sk'.key (Gen.hOf sk' glo p.1 p.2)} =
        Nat.card {p : (Gen.Dm sk' → BitVec 256) × (Gen.Dw sk' → BitVec 256) //
          ∃ msg, evalWithAnswerFn (Gen.hOf sk' glo p.1 p.2) (signIdeal (sk'.key, msg)) = none} :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun p => by
        unfold ParentFails
        exact ⟨fun h => h.2, fun h => ⟨(hWlo p).mpr hw, h⟩⟩))
    rw [hB, hA]
    exact Gen.fiber_bound_natCard sk' glo
  · have : IsEmpty {p : (Gen.Dm sk' → BitVec 256) × (Gen.Dw sk' → BitVec 256) //
        W (Gen.hOf sk' glo p.1 p.2) ∧ ParentFails sk'.key (Gen.hOf sk' glo p.1 p.2)} :=
      ⟨fun p => hw ((hWlo p.1).mp p.2.1)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    exact bot_le

end Tables

/-! ### 3. The weight reads only circuit answers -/

theorem wireH_tag_lt (l t i n : Nat) (a b : Node) : queryTag (wireH l t i n a b) < 3 := by
  rw [wireH, queryTag_wireCircuit]; decide

theorem canonSpine_congr {h1 h2 : Hash} (heq : ∀ q, queryTag q < 3 → h1 q = h2 q) (s : BitVec 128) :
    canonSpine h1 s = canonSpine h2 s := by
  have hl : ∀ n b, l3Sub h1 s n b = l3Sub h2 s n b := fun n b =>
    evalWithAnswerFn_congr_of_onlyQueries (onlyQueries_buildTreeCacheM s 3 0 n b) (fun q hq => heq q (by omega))
  unfold canonSpine
  rw [hl 5 14, hl 5 15, hl 6 6, hl 7 2, hl 8 0]

theorem trialY_congr {h1 h2 : Hash} (heq : ∀ q, queryTag q < 3 → h1 q = h2 q) (kl kr s6 s7 : Node) (j : Nat) :
    trialY h1 kl kr s6 s7 j = trialY h2 kl kr s6 s7 j := by
  unfold trialY trialB trialA
  rw [heq _ (wireH_tag_lt 3 j 7 5 kl kr), heq _ (wireH_tag_lt 3 0 3 6 _ _), heq _ (wireH_tag_lt 3 0 1 7 _ _)]

theorem Fpar_congr {h1 h2 : Hash} (heq : ∀ q, queryTag q < 3 → h1 q = h2 q) (c : Nat) (s : BitVec 128) :
    Fpar c h1 s ↔ Fpar c h2 s := by
  simp only [Fpar, trialHit, canonSpine_congr heq s, trialY_congr heq]

/-! ### 4. Numbers -/

set_option exponentiation.threshold 2000 in
/-- The room: `tailT + 2^-130 ≤ 2^-128` (`FAILURE - tailT = 2^-129 - 2^-150 - 4 · 2^-364`). -/
theorem tail_room : Gen.tailT + ENNReal.ofReal ((1 / 2) ^ 130) ≤ FAILURE := by
  unfold Gen.tailT
  have h4 : (D_LAYERS : ENNReal) = ENNReal.ofReal 4 := by unfold D_LAYERS; simp
  rw [h4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hF : FAILURE = ENNReal.ofReal ((1 / 2) ^ 128) := by
    rw [FAILURE, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    simp [ENNReal.inv_pow]
  rw [hF]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-! ### 5. Completeness -/

/-- **Completeness of Tail7.** Every submission `⟨sizes7, layout, image⟩` whose images compute `idealProgram7`
    satisfies the contract's `Completeness`, given the other packages' results:

    * `hInv`, `hWin` (package `Static`): the swap is an involution, and the search stops at `c` exactly when the
      weight `Fpar c` holds for the swapped oracle;
    * `hKg`, `hSg` (package `Static`): on a stop at `c`, key generation and signing are the parent's on the swapped
      oracle (signing up to `dropByte`);
    * `hVf`, `hVfSwap`, `hCmSwap` (package `Complete`, and `Static` for the parent's verifier): the copy verifier is
      the parent's on the completed signature; the parent's verifier and the completion never read a swapped
      frame;
    * `hRec` (step 1's new point, `CompletionRecovers`): on a top tree whose root children agree on `f7`, the
      completion gives back the parent's honest signature;
    * `hCap` (package `Budgets`): the search reaches its cap with probability at most `2^-130`. -/
theorem completeness7 (layout : Layout) (image : Program → Riscv.Image)
    (href : OutputRefines7 layout image)
    (hInv : ∀ c, c < 2 ^ 64 → Function.Involutive (swapQ c))
    (hWin : ∀ (h : Hash) (s : BitVec 128) (c : Nat), c < SEARCH_CAP →
      (winner h s = some c ↔ Fpar c (swapHash c h) s))
    (hKg : ∀ (h : Hash) (sk : SecretKey) (c : Nat), winner h (skSeedOf sk) = some c →
      evalWithAnswerFn h (keygenIdeal7 sk) = evalWithAnswerFn (swapHash c h) (keygenIdeal sk))
    (hSg : ∀ (h : Hash) (sk : SecretKey) (m : Message) (c : Nat), winner h (skSeedOf sk) = some c →
      evalWithAnswerFn h (signIdeal7 (sk, m)) = (evalWithAnswerFn (swapHash c h) (signIdeal (sk, m))).map dropByte)
    (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES))
    (hVf : ∀ (h : Hash) (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES),
      evalWithAnswerFn h (verifyIdeal7 (m, pk, s)) =
        evalWithAnswerFn h (verifyIdeal (m, pk, evalWithAnswerFn h (completeM m s))))
    (hVfSwap : ∀ (c : Nat) (h : Hash) (x : Message × PublicKey × Bytes S_BYTES),
      evalWithAnswerFn (swapHash c h) (verifyIdeal x) = evalWithAnswerFn h (verifyIdeal x))
    (hCmSwap : ∀ (c : Nat) (h : Hash) (m : Message) (s : Bytes S7_BYTES),
      evalWithAnswerFn (swapHash c h) (completeM m s) = evalWithAnswerFn h (completeM m s))
    (hRec : CompletionRecovers completeM)
    (hCap : ∀ sk : SecretKey, Pr[= none | withRandomOracle (keygenIdeal7 sk)] ≤ ENNReal.ofReal ((1 / 2) ^ 130)) :
    (⟨sizes7, layout, image⟩ : Submission).Completeness := by
  classical
  intro sk
  set sub : Submission := ⟨sizes7, layout, image⟩ with hsub
  have hsum : Pr[= true | withRandomOracle (sub.everyMessageSucceeds sk)] +
      Pr[= false | withRandomOracle (sub.everyMessageSucceeds sk)] = 1 := by
    have hc := probEvent_compl (withRandomOracle (sub.everyMessageSucceeds sk)) (fun b : Bool => b = true)
    have hfail : Pr[⊥ | withRandomOracle (sub.everyMessageSucceeds sk)] = 0 := by simp
    have hne : (fun b : Bool => ¬ (b = true)) = (fun b : Bool => b = false) := by
      funext b; cases b <;> simp
    rw [hfail, tsub_zero, hne, probEvent_eq_eq_probOutput, probEvent_eq_eq_probOutput] at hc
    exact hc
  suffices hfailBound : Pr[= false | withRandomOracle (sub.everyMessageSucceeds sk)] ≤ FAILURE by
    exact tsub_le_iff_right.mpr (by rw [← hsum]; exact add_le_add le_rfl hfailBound)
  set s := skSeedOf sk with hs
  -- the domain: both footprints and the parent's trial / search queries, closed under the swaps
  set Dbase : Finset Query :=
    footprint (sub.everyMessageSucceeds sk) ∪ footprint (keygenIdeal7 sk) ∪ Q_fts ∪ Q_ht with hDbase
  set Dbig : Finset Query := closeQ Dbase with hDbig
  have hbase : Dbase ⊆ Dbig := subset_closeQ Dbase
  have hfootE : footprint (sub.everyMessageSucceeds sk) ⊆ Dbig :=
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)).trans hbase
  have hfootK : footprint (keygenIdeal7 sk) ⊆ Dbig :=
    (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)).trans hbase
  have hfts : Q_fts ⊆ Dbig := (Finset.subset_union_right.trans Finset.subset_union_left).trans hbase
  have hht : Q_ht ⊆ Dbig := Finset.subset_union_right.trans hbase
  let sk' : Gen.SkD := ⟨sk, Dbig, hfts, hht⟩
  have hcl : ∀ c, c < SEARCH_CAP → ∀ q ∈ Dbig, swapQ c q ∈ Dbig := fun c hc q hq => swapQ_mem_closeQ Dbase hc hq
  have hinv : ∀ c, c < SEARCH_CAP → Function.Involutive (swapQ c) := fun c hc =>
    hInv c (lt_of_lt_of_le hc (by unfold SEARCH_CAP; norm_num))
  -- the cap term
  have hnone : fracOn Dbig (fun h => winner h s = none) ≤ ENNReal.ofReal ((1 / 2) ^ 130) := by
    rw [fracOn_congr Dbig (fun h => (keygenIdeal7_eq_none_iff h sk).symm), ← probOutput_eq_fracOn _ Dbig hfootK]
    exact hCap sk
  -- one counter
  have hterm : ∀ c ∈ Finset.range SEARCH_CAP,
      fracOn Dbig (fun h => winner h s = some c ∧ ParentFails sk (swapHash c h)) ≤
        Gen.tailT * fracOn Dbig (fun h => winner h s = some c) := by
    intro c hc
    have hc' : c < SEARCH_CAP := Finset.mem_range.mp hc
    calc fracOn Dbig (fun h => winner h s = some c ∧ ParentFails sk (swapHash c h))
        = fracOn Dbig (fun h => Fpar c (swapHash c h) s ∧ ParentFails sk (swapHash c h)) :=
          fracOn_congr Dbig (fun h => by rw [hWin h s c hc'])
      _ = fracOn Dbig (fun h' => Fpar c h' s ∧ ParentFails sk h') :=
          fracOn_swap Dbig (hcl c hc') (hinv c hc') (fun h' => Fpar c h' s ∧ ParentFails sk h')
      _ ≤ Gen.tailT * fracOn Dbig (fun h' => Fpar c h' s) :=
          fracOn_weight_le sk' (fun h' => Fpar c h' s) (fun h1 h2 heq => Fpar_congr heq c s)
      _ = Gen.tailT * fracOn Dbig (fun h => Fpar c (swapHash c h) s) := by
          rw [fracOn_swap Dbig (hcl c hc') (hinv c hc') (fun h' => Fpar c h' s)]
      _ = Gen.tailT * fracOn Dbig (fun h => winner h s = some c) := by
          rw [fracOn_congr Dbig (fun h => hWin h s c hc')]
  rw [probOutput_eq_fracOn _ Dbig hfootE false]
  calc fracOn Dbig (fun h => evalWithAnswerFn h (sub.everyMessageSucceeds sk) = false)
      ≤ fracOn Dbig (fun h => winner h s = none) +
          ∑ c ∈ Finset.range SEARCH_CAP, fracOn Dbig (fun h => winner h s = some c ∧ ParentFails sk (swapHash c h)) := by
        refine fracOn_union_le Dbig _ _ _ _ (fun h hf => ?_)
        cases hw : winner h s with
        | none => exact Or.inl rfl
        | some c =>
          refine Or.inr ⟨c, Finset.mem_range.mpr (winner_lt_cap hw), rfl, ?_⟩
          by_contra hpar
          have htrue := everyMessageSucceeds7_of_parent layout image href hWin hKg hSg completeM hVf hVfSwap hCmSwap
            hRec h sk c hw hpar
          rw [htrue] at hf
          cases hf
    _ ≤ ENNReal.ofReal ((1 / 2) ^ 130) +
          ∑ c ∈ Finset.range SEARCH_CAP, Gen.tailT * fracOn Dbig (fun h => winner h s = some c) :=
        add_le_add hnone (Finset.sum_le_sum hterm)
    _ = ENNReal.ofReal ((1 / 2) ^ 130) +
          Gen.tailT * ∑ c ∈ Finset.range SEARCH_CAP, fracOn Dbig (fun h => winner h s = some c) := by
        rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal ((1 / 2) ^ 130) + Gen.tailT * 1 := by
        gcongr
        exact sum_fracOn_some_le Dbig (fun h => winner h s) _
    _ ≤ FAILURE := by rw [mul_one, add_comm]; exact tail_room

/-! ### 6. Step 1's new point, split between the parent and the completion

`CompletionRecovers` follows from two statements that do not mention each other's objects:

* `HonestTop` (`CompletenessTop.lean`, the parent alone, PROVED as `honestTop`): for the parent's honest signature
  `σ`, the parent's verifier stopped before its root hash (`topCurM`) computes one root child of the parent's top
  tree, while `σ`'s bits `23088..23095` (raw bits `88..95` of Merkle slot `39`, the ninth top-layer
  authentication node; the signature's last byte) are `f7` of the other root child;
* `CompletionSpec` (the completion alone, the package `Complete`'s to prove for its `completeM`): completion of
  `dropByte t` gives `t` back when its bits `23088..23095` already equal `f7` of the on-path child that
  `topCurM` computes on `t`.

Both keep the conjunct `t.getLsbD BIT_PAD = false` of the 2,888-byte version: the parent has no pad bit
(`BIT_PAD = 23096 = 8 · S_BYTES`), so it holds for every `t`. -/

/-- What step 1 needs of the completion: it restores a signature whose dropped bits already equal `f7` of the
    on-path child the parent's verifier computes on it (the conjunct on bit `BIT_PAD`, past the last bit, is
    always true). -/
def CompletionSpec (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES)) : Prop :=
  ∀ (h : Hash) (m : Message) (t : Bytes S_BYTES) (cur : BitVec 256),
    evalWithAnswerFn h (topCurM (m, t)) = some cur → t.getLsbD BIT_PAD = false →
    top7 t = f7 (merkleNodeOf cur) → evalWithAnswerFn h (completeM m (dropByte t)) = t

theorem completionRecovers_of (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES))
    (hHT : HonestTop) (hCS : CompletionSpec completeM) : CompletionRecovers completeM := by
  intro h sk msg σ hagree hσ
  obtain ⟨hpad, cur, hcur, hcase⟩ := hHT h sk msg σ hσ
  refine hCS h msg σ cur hcur hpad ?_
  rcases hcase with ⟨hc, ht⟩ | ⟨hc, ht⟩
  · rw [ht, hc, hagree]
  · rw [ht, hc, hagree]

/-- **Completeness of Tail7** (the final form): step 1's new point is `CompletionSpec` for the completion, the parent's
    side (`honestTop`) being proved. -/
theorem completeness7_of_spec (layout : Layout) (image : Program → Riscv.Image)
    (href : OutputRefines7 layout image)
    (hInv : ∀ c, c < 2 ^ 64 → Function.Involutive (swapQ c))
    (hWin : ∀ (h : Hash) (s : BitVec 128) (c : Nat), c < SEARCH_CAP →
      (winner h s = some c ↔ Fpar c (swapHash c h) s))
    (hKg : ∀ (h : Hash) (sk : SecretKey) (c : Nat), winner h (skSeedOf sk) = some c →
      evalWithAnswerFn h (keygenIdeal7 sk) = evalWithAnswerFn (swapHash c h) (keygenIdeal sk))
    (hSg : ∀ (h : Hash) (sk : SecretKey) (m : Message) (c : Nat), winner h (skSeedOf sk) = some c →
      evalWithAnswerFn h (signIdeal7 (sk, m)) = (evalWithAnswerFn (swapHash c h) (signIdeal (sk, m))).map dropByte)
    (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES))
    (hVf : ∀ (h : Hash) (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES),
      evalWithAnswerFn h (verifyIdeal7 (m, pk, s)) =
        evalWithAnswerFn h (verifyIdeal (m, pk, evalWithAnswerFn h (completeM m s))))
    (hVfSwap : ∀ (c : Nat) (h : Hash) (x : Message × PublicKey × Bytes S_BYTES),
      evalWithAnswerFn (swapHash c h) (verifyIdeal x) = evalWithAnswerFn h (verifyIdeal x))
    (hCmSwap : ∀ (c : Nat) (h : Hash) (m : Message) (s : Bytes S7_BYTES),
      evalWithAnswerFn (swapHash c h) (completeM m s) = evalWithAnswerFn h (completeM m s))
    (hCS : CompletionSpec completeM)
    (hCap : ∀ sk : SecretKey, Pr[= none | withRandomOracle (keygenIdeal7 sk)] ≤ ENNReal.ofReal ((1 / 2) ^ 130)) :
    (⟨sizes7, layout, image⟩ : Submission).Completeness :=
  completeness7 layout image href hInv hWin hKg hSg completeM hVf hVfSwap hCmSwap
    (completionRecovers_of completeM honestTop hCS) hCap

#print axioms completeness7
#print axioms completeness7_of_spec

end ShrincsGolfCandidate.Tail7.Completeness
