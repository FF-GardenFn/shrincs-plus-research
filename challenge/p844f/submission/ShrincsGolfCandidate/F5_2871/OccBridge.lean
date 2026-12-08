import ShrincsGolfCandidate.F5_2871.OccDP

/-!
# F5_2871 Lane Replay Bridge (`F5ParamsOK`, `f5FastKG`, `f5FastKGL`, `f5_kernel*_correct`)
-/

namespace ShrincsGolfCandidate.F5_2871.OccBridge

open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open ShrincsGolfCandidate.F5_2871.OccLocalTables
open ShrincsGolfCandidate.F5_2871.OccDP

def f5TermLOK (m e : Nat) : Bool :=
  decide (round (sum (m + 1) fun v => bin 8 m v * f5LocalGHi true m v) = word e m)

def f5TermGOK (m e : Nat) : Bool :=
  decide (round (sum (m + 1) fun v => bin 16 m v * f5LocalGHi false m v) = word e m)

def f5FastKG (z i : Nat) (p rows cols : Vec) : Bool :=
  fastKernelG (f5LocalGHi false) z i (p.getD i 0) (p.getD (z - i) 0) (rows.getD i 0) &&
  fastTranspose z i rows (cols.getD i 0)

def f5FastKGL (is0 : Bool) (z i : Nat) (p rows cols : Vec) : Bool :=
  fastKernelGL (f5LocalGLHi is0) 6 z i (p.getD i 0) (p.getD (z - i) 0) (rows.getD i 0) &&
  fastTranspose z i rows (cols.getD i 0)

theorem f5_kernelG_correct {q : Nat} (hq : q ≤ 113) (p : Vec) (rows cols : Mat)
    (hp : ∀ n ≤ q, WeightOK 16 n (p.getD n 0) = true)
    (hk : ∀ z ≤ q, ∀ i ≤ z, f5FastKG z i p (rows.getD z #[]) (cols.getD z #[]) = true) :
    KernelCorrect q (f5KernelG q) cols := by
  intro z hz m hm j hj
  have hk_m := Bool.and_eq_true_iff.mp (hk z hz m hm)
  have hk_j := Bool.and_eq_true_iff.mp (hk z hz j hj)
  have hrow := checked_fastKernelG (f5LocalGHi_le_unit false) (by omega) hm
    (p.getD m 0) (p.getD (z - m) 0) ((rows.getD z #[]).getD m 0) hk_m.1 j hj
  have htr := transpose_cell (rows.getD z #[]) ((cols.getD z #[]).getD j 0)
    (by rw [transpose_fast]; exact hk_j.2) m (by omega)
  have hread : read ((f5KernelG q).getD z #[]) m j =
      round2 (sum (m + 1) fun v =>
        if v ≤ j then read (bins 16 q) m v * f5LocalGHi false m v * read (bins 16 q) (z - m) (j - v) else 0) := by
    simp only [f5KernelG, OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz),
      tab_get _ _ _ (Nat.lt_succ_of_le hm), tab_get _ _ _ (Nat.lt_succ_of_le hj)]
  rw [hread]
  have hsum : (sum (m + 1) fun v =>
      if v ≤ j then read (bins 16 q) m v * f5LocalGHi false m v * read (bins 16 q) (z - m) (j - v) else 0) =
    sum (m + 1) fun v =>
      if v ≤ j then word (p.getD m 0) v * f5LocalGHi false m v * word (p.getD (z - m) 0) (j - v) else 0 := by
    apply list_sum_congr; intro v _
    split_ifs
    · rw [weights_full p hp m (by omega) v, weights_full p hp (z - m) (by omega) (j - v)]
    · rfl
  rw [hsum, hrow, htr]; rfl

theorem f5_kernelGL_correct (is0 : Bool) {q : Nat} (hq : q ≤ 113) (p : Vec) (rows cols : Mat)
    (hp : ∀ n ≤ q, WeightOK 16 n (p.getD n 0) = true)
    (hk : ∀ z ≤ q, ∀ i ≤ z, f5FastKGL is0 z i p (rows.getD z #[]) (cols.getD z #[]) = true) :
    KernelCorrect q (f5KernelGL is0 q) cols := by
  intro z hz m hm j hj
  have hk_m := Bool.and_eq_true_iff.mp (hk z hz m hm)
  have hk_j := Bool.and_eq_true_iff.mp (hk z hz j hj)
  have hrow := checked_fastKernelGL (f5LocalGLHi_le_unit is0) (f5LocalGLHi_cut is0) (by omega) hm
    (p.getD m 0) (p.getD (z - m) 0) ((rows.getD z #[]).getD m 0) hk_m.1 j hj
  have htr := transpose_cell (rows.getD z #[]) ((cols.getD z #[]).getD j 0)
    (by rw [transpose_fast]; exact hk_j.2) m (by omega)
  have hread : read ((f5KernelGL is0 q).getD z #[]) m j =
      round2 (sum (m + 1) fun v =>
        if v ≤ j then
          read (bins 16 q) m v * f5LocalGLHi is0 v (m - v) (z - m - (j - v)) * read (bins 16 q) (z - m) (j - v)
        else 0) := by
    simp only [f5KernelGL, OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz),
      tab_get _ _ _ (Nat.lt_succ_of_le hm), tab_get _ _ _ (Nat.lt_succ_of_le hj)]
  rw [hread]
  have hsum : (sum (m + 1) fun v =>
      if v ≤ j then
        read (bins 16 q) m v * f5LocalGLHi is0 v (m - v) (z - m - (j - v)) * read (bins 16 q) (z - m) (j - v)
      else 0) =
    sum (m + 1) fun v =>
      if v ≤ j then
        word (p.getD m 0) v * f5LocalGLHi is0 v (m - v) (z - m - (j - v)) * word (p.getD (z - m) 0) (j - v)
      else 0 := by
    apply list_sum_congr; intro v _
    split_ifs
    · rw [weights_full p hp m (by omega) v, weights_full p hp (z - m) (by omega) (j - v)]
    · rfl
  rw [hsum, hrow, htr]; rfl

theorem f5_startL_correct (q : Nat) (s : Vec) (endsL : Nat)
    (he : ∀ m ≤ q, f5TermLOK m endsL = true)
    (hs : ∀ z ≤ q, fastStartOK z (s.getD z 0) endsL = true) :
    f5TermL q = matrix q s :=
  start_correct_gen 8 q (f5LocalGHi true) s endsL
    (fun m hm => of_decide_eq_true (he m hm))
    (fun z hz => by rw [startOK_fast]; exact hs z hz)

theorem f5_startG_correct (q : Nat) (s : Vec) (endsG : Nat)
    (he : ∀ m ≤ q, f5TermGOK m endsG = true)
    (hs : ∀ z ≤ q, fastStartOK z (s.getD z 0) endsG = true) :
    f5TermG q = matrix q s :=
  start_correct_gen 16 q (f5LocalGHi false) s endsG
    (fun m hm => of_decide_eq_true (he m hm))
    (fun z hz => by rw [startOK_fast]; exact hs z hz)

structure F5ParamsOK (q : Nat) (p a : Vec) (endsL endsG : Nat)
    (rowsG colsG rowsGL colsGL rows0 cols0 : Mat) : Prop where
  weights : ∀ n ≤ q, WeightOK 16 n (p.getD n 0) = true
  initial : ∀ n ≤ q, WeightOK 2 n (a.getD n 0) = true
  termL : ∀ m ≤ q, f5TermLOK m endsL = true
  termG : ∀ m ≤ q, f5TermGOK m endsG = true
  kernelG : ∀ z ≤ q, ∀ i ≤ z, f5FastKG z i p (rowsG.getD z #[]) (colsG.getD z #[]) = true
  kernelGL : ∀ z ≤ q, ∀ i ≤ z, f5FastKGL false z i p (rowsGL.getD z #[]) (colsGL.getD z #[]) = true
  kernel0 : ∀ z ≤ q, ∀ i ≤ z, f5FastKGL true z i p (rows0.getD z #[]) (cols0.getD z #[]) = true

theorem F5ParamsOK.down {q q' : Nat} {p a : Vec} {endsL endsG : Nat}
    {rowsG colsG rowsGL colsGL rows0 cols0 : Mat}
    (h : F5ParamsOK q p a endsL endsG rowsG colsG rowsGL colsGL rows0 cols0) (hle : q' ≤ q) :
    F5ParamsOK q' p a endsL endsG rowsG colsG rowsGL colsGL rows0 cols0 :=
  ⟨fun n hn => h.weights n (le_trans hn hle),
   fun n hn => h.initial n (le_trans hn hle),
   fun m hm => h.termL m (le_trans hm hle),
   fun m hm => h.termG m (le_trans hm hle),
   fun z hz => h.kernelG z (le_trans hz hle),
   fun z hz => h.kernelGL z (le_trans hz hle),
   fun z hz => h.kernel0 z (le_trans hz hle)⟩

end ShrincsGolfCandidate.F5_2871.OccBridge
