import ShrincsGolfCandidate.Tail7.SchemeStatic

/-!
# WORK IN PROGRESS, DOES NOT BUILD, not imported by any receipt: the table under the swap

Goal: `tableSwap : TableSwap c h s` (`SchemeStatic.lean`), which discharges the hypothesis of the `_of_winner_swap`
lemmas (`…_swap'` at the end of this file).

State at the last build (`/build/logs/c-tail-20261206T035533.log`, BUILD_EXIT=1): every theorem here passes the
kernel EXCEPT `evalWithAnswerFn_topTableM_shape` (the `theorem` at line 127 of this file; the log says 121, before
this header was written), which hits `(kernel) deterministic timeout` at
`maxHeartbeats 100000` (at `1000000` the build was killed by the 30G cap, `…T033812.log`); `tableSwap` and the
`…'` lemmas fail only because that constant is missing. Passing the kernel: `tableShape_setSpine` (pure),
`eval_topTblM_8_1`, `eval_topTblM_7_3`, `eval_topTblM_6_7` (one level each, through
`evalWithAnswerFn_topTblM_succ'`), `canonSpine_eval`, `spineA_swapHash`, `spineB_swapHash`, `spineY_swapHash`.
Not yet isolated: which step of `evalWithAnswerFn_topTableM_shape` (the `rw` by `evalWithAnswerFn_topTableM_eq` and
the three level lemmas, `unfold spineY spineB`, the `generalize`s, or the closing `simp only [tableShape]`) makes
the kernel evaluate. Next step: one `theorem` per step, as was done for the levels.
-/

namespace ShrincsGolfCandidate.Tail7

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme

attribute [local irreducible] wireH canonTop topTableM topTblM treehashM

/- A runaway evaluation must fail as a timeout, not exhaust the build host. -/
set_option maxHeartbeats 100000

/-- The table of `topTableM` as a function of its left half `L`, the subtrees off the right spine (`A` at `(7, 2)`,
    `B6` at `(6, 6)`, `K14`, `K15` at `(5, 14)`, `(5, 15)`) and the three spine answers `a` `(6, 7)`, `b` `(7, 3)`,
    `y` `(8, 1)`. -/
def tableShape (L A B6 K14 K15 : BitVec 256 × TopTbl) (a b y : BitVec 256) : TopTbl := fun k j =>
  if j / 2 ^ (8 - k) = 0 then L.2 k j
  else if k = 8 then y
  else if j / 2 ^ (7 - k) = 2 then A.2 k j
  else if k = 7 then b
  else if j / 2 ^ (6 - k) = 6 then B6.2 k j
  else if k = 6 then a
  else if j / 2 ^ (5 - k) = 14 then K14.2 k j
  else K15.2 k j

/-- Pure: replacing the three spine answers of the shape is `setSpine`. -/
theorem tableShape_setSpine (L A B6 K14 K15 : BitVec 256 × TopTbl) (a b y a' b' y' : BitVec 256) :
    tableShape L A B6 K14 K15 a' b' y' = setSpine a' b' y' (tableShape L A B6 K14 K15 a b y) := by
  funext k j
  simp only [tableShape, setSpine]
  by_cases k6 : k = 6
  · subst k6
    rcases (show j / 4 = 0 ∨ (j / 4 ≠ 0 ∧ j / 2 = 2) ∨ (j / 4 ≠ 0 ∧ j / 2 ≠ 2 ∧ j = 6) ∨ 7 ≤ j by omega) with
      hj | ⟨h1, hj⟩ | ⟨h1, h2, hj⟩ | hj
    · have hn : ¬ 7 ≤ j := by omega
      simp [hj, hn]
    · have hn : ¬ 7 ≤ j := by omega
      simp [h1, hj, hn]
    · subst hj
      simp
    · have h1 : j / 4 ≠ 0 := by omega
      have h2 : j / 2 ≠ 2 := by omega
      have h3 : j ≠ 6 := by omega
      simp [h1, h2, h3, hj]
  · by_cases k7 : k = 7
    · subst k7
      rcases (show j / 2 = 0 ∨ j = 2 ∨ 3 ≤ j by omega) with hj | hj | hj
      · have hn : ¬ 3 ≤ j := by omega
        simp [hj, hn]
      · subst hj
        simp
      · have h1 : j / 2 ≠ 0 := by omega
        have h2 : j ≠ 2 := by omega
        simp [h1, h2, hj]
    · by_cases k8 : k = 8
      · subst k8
        rcases (show j = 0 ∨ 1 ≤ j by omega) with hj | hj
        · subst hj
          simp
        · have h1 : j ≠ 0 := by omega
          simp [h1, hj]
      · simp [k6, k7, k8]

/-- The handle's answer under `g` (node `(6, 7)`). -/
def spineA (g : Hash) (s : BitVec 128) : BitVec 256 :=
  g (wireH 3 0 7 5 (merkleNodeOf (evalWithAnswerFn g (topTblM s 5 14)).1)
    (merkleNodeOf (evalWithAnswerFn g (topTblM s 5 15)).1))

/-- Its parent's answer under `g` (node `(7, 3)`). -/
def spineB (g : Hash) (s : BitVec 128) : BitVec 256 :=
  g (wireH 3 0 3 6 (merkleNodeOf (evalWithAnswerFn g (topTblM s 6 6)).1) (merkleNodeOf (spineA g s)))

/-- The right root child's answer under `g` (node `(8, 1)`). -/
def spineY (g : Hash) (s : BitVec 128) : BitVec 256 :=
  g (wireH 3 0 1 7 (merkleNodeOf (evalWithAnswerFn g (topTblM s 7 2)).1) (merkleNodeOf (spineB g s)))

/-- Level `8`, right half (localized so that a kernel timeout names its level). -/
theorem eval_topTblM_8_1 (g : Hash) (s : BitVec 128) :
    evalWithAnswerFn g (topTblM s 8 1) =
      (g (wireH 3 0 1 7 (merkleNodeOf (evalWithAnswerFn g (topTblM s 7 2)).1)
          (merkleNodeOf (evalWithAnswerFn g (topTblM s 7 3)).1)),
        fun k j => if k = 8 then g (wireH 3 0 1 7 (merkleNodeOf (evalWithAnswerFn g (topTblM s 7 2)).1)
            (merkleNodeOf (evalWithAnswerFn g (topTblM s 7 3)).1))
          else if j / 2 ^ (7 - k) = 2 then (evalWithAnswerFn g (topTblM s 7 2)).2 k j
          else (evalWithAnswerFn g (topTblM s 7 3)).2 k j) :=
  evalWithAnswerFn_topTblM_succ' g s (H1 := 8) (H := 7) (base := 1) (b0 := 2) (b1 := 3) rfl rfl rfl

theorem eval_topTblM_7_3 (g : Hash) (s : BitVec 128) :
    evalWithAnswerFn g (topTblM s 7 3) =
      (g (wireH 3 0 3 6 (merkleNodeOf (evalWithAnswerFn g (topTblM s 6 6)).1)
          (merkleNodeOf (evalWithAnswerFn g (topTblM s 6 7)).1)),
        fun k j => if k = 7 then g (wireH 3 0 3 6 (merkleNodeOf (evalWithAnswerFn g (topTblM s 6 6)).1)
            (merkleNodeOf (evalWithAnswerFn g (topTblM s 6 7)).1))
          else if j / 2 ^ (6 - k) = 6 then (evalWithAnswerFn g (topTblM s 6 6)).2 k j
          else (evalWithAnswerFn g (topTblM s 6 7)).2 k j) :=
  evalWithAnswerFn_topTblM_succ' g s (H1 := 7) (H := 6) (base := 3) (b0 := 6) (b1 := 7) rfl rfl rfl

theorem eval_topTblM_6_7 (g : Hash) (s : BitVec 128) :
    evalWithAnswerFn g (topTblM s 6 7) =
      (spineA g s, fun k j => if k = 6 then spineA g s
          else if j / 2 ^ (5 - k) = 14 then (evalWithAnswerFn g (topTblM s 5 14)).2 k j
          else (evalWithAnswerFn g (topTblM s 5 15)).2 k j) :=
  evalWithAnswerFn_topTblM_succ' g s (H1 := 6) (H := 5) (base := 7) (b0 := 14) (b1 := 15) rfl rfl rfl

/-- The table under any answer function, through its right spine. -/
theorem evalWithAnswerFn_topTableM_shape (g : Hash) (s : BitVec 128) :
    evalWithAnswerFn g (topTableM s) =
      tableShape (evalWithAnswerFn g (topTblM s 8 0)) (evalWithAnswerFn g (topTblM s 7 2))
        (evalWithAnswerFn g (topTblM s 6 6)) (evalWithAnswerFn g (topTblM s 5 14))
        (evalWithAnswerFn g (topTblM s 5 15)) (spineA g s) (spineB g s) (spineY g s) := by
  rw [evalWithAnswerFn_topTableM_eq, eval_topTblM_8_1, eval_topTblM_7_3, eval_topTblM_6_7]
  unfold spineY spineB
  generalize spineA g s = a
  generalize evalWithAnswerFn g (topTblM s 8 0) = L
  generalize evalWithAnswerFn g (topTblM s 7 2) = A
  generalize evalWithAnswerFn g (topTblM s 6 6) = B6
  generalize evalWithAnswerFn g (topTblM s 5 14) = K14
  generalize evalWithAnswerFn g (topTblM s 5 15) = K15
  funext k j
  simp only [tableShape] <;> rfl

/-- The canonical spine read through the subtree evaluations. -/
theorem canonSpine_eval (h : Hash) (s : BitVec 128) :
    (canonSpine h s).kl = merkleNodeOf (evalWithAnswerFn h (topTblM s 5 14)).1 ∧
    (canonSpine h s).kr = merkleNodeOf (evalWithAnswerFn h (topTblM s 5 15)).1 ∧
    (canonSpine h s).s6 = merkleNodeOf (evalWithAnswerFn h (topTblM s 6 6)).1 ∧
    (canonSpine h s).s7 = merkleNodeOf (evalWithAnswerFn h (topTblM s 7 2)).1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(evalWithAnswerFn_topTblM h s 5 14).1]; rfl
  · rw [(evalWithAnswerFn_topTblM h s 5 15).1]; rfl
  · rw [(evalWithAnswerFn_topTblM h s 6 6).1]; rfl
  · rw [(evalWithAnswerFn_topTblM h s 7 2).1]; rfl

theorem spineA_swapHash (c : Nat) (h : Hash) (s : BitVec 128) :
    spineA (swapHash c h) s = trialA h (canonSpine h s).kl (canonSpine h s).kr c := by
  obtain ⟨hkl, hkr, -, -⟩ := canonSpine_eval h s
  unfold spineA trialA
  rw [evalWithAnswerFn_swapHash_of_noHandle (noHandle_topTblM_le5 s 5 14 le_rfl) c h,
    evalWithAnswerFn_swapHash_of_noHandle (noHandle_topTblM_le5 s 5 15 le_rfl) c h, swapHash_wireH_zero, hkl, hkr]

theorem spineB_swapHash (c : Nat) (h : Hash) (s : BitVec 128) :
    spineB (swapHash c h) s = trialB h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 c := by
  obtain ⟨-, -, hs6, -⟩ := canonSpine_eval h s
  unfold spineB trialB
  rw [evalWithAnswerFn_swapHash_of_noHandle (noHandle_topTblM_6 s 6 (by decide)) c h, spineA_swapHash,
    swapHash_wireH_of_not (l := 3) (i := 3) (ht := 6) (by decide), hs6]

theorem spineY_swapHash (c : Nat) (h : Hash) (s : BitVec 128) :
    spineY (swapHash c h) s =
      trialY h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 (canonSpine h s).s7 c := by
  obtain ⟨-, -, -, hs7⟩ := canonSpine_eval h s
  unfold spineY trialY
  rw [evalWithAnswerFn_swapHash_of_noHandle (noHandle_topTblM_7 s 2 (by decide)) c h, spineB_swapHash,
    swapHash_wireH_of_not (l := 3) (i := 1) (ht := 7) (by decide), hs7]

/-- **The table under the swap.** -/
theorem tableSwap (c : Nat) (h : Hash) (s : BitVec 128) : TableSwap c h s := by
  unfold TableSwap searchedTable
  rw [evalWithAnswerFn_topTableM_shape (swapHash c h) s,
    evalWithAnswerFn_swapHash_of_noHandle (noHandle_topTblM_8 s 0 (by decide)) c h,
    evalWithAnswerFn_swapHash_of_noHandle (noHandle_topTblM_7 s 2 (by decide)) c h,
    evalWithAnswerFn_swapHash_of_noHandle (noHandle_topTblM_6 s 6 (by decide)) c h,
    evalWithAnswerFn_swapHash_of_noHandle (noHandle_topTblM_le5 s 5 14 le_rfl) c h,
    evalWithAnswerFn_swapHash_of_noHandle (noHandle_topTblM_le5 s 5 15 le_rfl) c h,
    spineA_swapHash, spineB_swapHash, spineY_swapHash, evalWithAnswerFn_topTableM_shape h s]
  exact tableShape_setSpine _ _ _ _ _ _ _ _ _ _ _

/-! ### The programs at the winner, unconditionally -/

theorem searchedTable_zero' (h : Hash) (s : BitVec 128) : searchedTable h s 0 = evalWithAnswerFn h (topTableM s) :=
  searchedTable_zero (tableSwap 0 h s)

theorem evalWithAnswerFn_signIdeal7_of_winner_swap' {h : Hash} {sk : SecretKey} {c : Nat} (msg : Message)
    (hw : winner h (skSeedOf sk) = some c) :
    evalWithAnswerFn h (signIdeal7 (sk, msg)) =
      (evalWithAnswerFn (swapHash c h) (signIdeal (sk, msg))).map dropByte :=
  evalWithAnswerFn_signIdeal7_of_winner_swap msg hw (tableSwap c h _)

theorem evalWithAnswerFn_signIdeal7_of_winner_zero' {h : Hash} {sk : SecretKey} (msg : Message)
    (hw : winner h (skSeedOf sk) = some 0) :
    evalWithAnswerFn h (signIdeal7 (sk, msg)) = (evalWithAnswerFn h (signIdeal (sk, msg))).map dropByte :=
  evalWithAnswerFn_signIdeal7_of_winner_zero msg hw (tableSwap 0 h _)

theorem evalWithAnswerFn_keygenIdeal7_of_winner_swap' {h : Hash} {sk : SecretKey} {c : Nat}
    (hw : winner h (skSeedOf sk) = some c) :
    evalWithAnswerFn h (keygenIdeal7 sk) = some (pkRootOf (swapHash c h (wireH 3 0 0 8
      (merkleNodeOf (canonTop (swapHash c h) (skSeedOf sk) 8 0))
      (merkleNodeOf (canonTop (swapHash c h) (skSeedOf sk) 8 1))))) :=
  evalWithAnswerFn_keygenIdeal7_of_winner_swap hw (tableSwap c h _)

#print axioms tableShape_setSpine
#print axioms eval_topTblM_8_1
#print axioms eval_topTblM_6_7
#print axioms evalWithAnswerFn_topTableM_shape
#print axioms tableSwap
#print axioms evalWithAnswerFn_signIdeal7_of_winner_swap'
#print axioms evalWithAnswerFn_keygenIdeal7_of_winner_swap'

end ShrincsGolfCandidate.Tail7
