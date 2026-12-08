import Init.Omega
import Init.Data.List.Count
namespace ShrincsGolfCandidate.Enum15.Language

/-- Prefix sum of the exact multiplicities of first-digit buckets. Zero-sized buckets are allowed. -/
def pref (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pref f n + f n

theorem pref_mono (f : Nat → Nat) {a b : Nat} (h : a ≤ b) : pref f a ≤ pref f b := by
  induction b with
  | zero => have : a=0 := by omega
            subst a; exact Nat.le_refl _
  | succ b ih =>
    by_cases he : a=b+1
    · rw [he]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

def locate (f : Nat → Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | n+1, r => if r < pref f n then locate f n r
    else if r < pref f n + f n then some (n,r-pref f n) else none

theorem locate_at (f : Nat → Nat) {w d u : Nat} (hd : d < w) (hu : u < f d) :
    locate f w (pref f d+u) = some (d,u) := by
  induction w with
  | zero => omega
  | succ w ih =>
    by_cases h : d=w
    · subst d
      simp [locate, show ¬pref f w+u<pref f w by omega, show pref f w+u<pref f w+f w by omega]
    · have hd' : d<w := by omega
      have ha : pref f d+f d ≤ pref f w := pref_mono f (show d+1≤w by omega)
      simp [locate, show pref f d+u < pref f w by omega, ih hd']

theorem locate_exists (f : Nat → Nat) {w r : Nat} (h : r < pref f w) :
    ∃ d u, d<w ∧ u<f d ∧ r=pref f d+u ∧ locate f w r=some (d,u) := by
  induction w with
  | zero => simp [pref] at h
  | succ w ih =>
    by_cases hl : r < pref f w
    · obtain ⟨d,u,hd,hu,he,hc⟩ := ih hl
      exact ⟨d,u,by omega,hu,he,by simp [locate,hl,hc]⟩
    · have ha : r<pref f w+f w := h
      refine ⟨w,r-pref f w,by omega,by omega,by omega,?_⟩
      simp [locate,hl,ha]

def allowed (w s a d : Nat) : Prop := d ≤ s ∧ (d = w-2 → 0 < a)
instance (w s a d : Nat) : Decidable (allowed w s a d) := by unfold allowed;infer_instance
def after (w a d : Nat) := a - (if d=w-2 then 1 else 0)

def count (w : Nat) : Nat → Nat → Nat → Nat
  | 0, s, _ => if s=0 then 1 else 0
  | n+1, s, a => pref (fun d => if allowed w s a d then count w n (s-d) (after w a d) else 0) w

def bucket (w n s a d : Nat) := if allowed w s a d then count w n (s-d) (after w a d) else 0

def Legal (w : Nat) : Nat → Nat → Nat → List Nat → Prop
  | 0, s, _, ds => ds=[] ∧ s=0
  | _+1, _, _, [] => False
  | n+1, s, a, d::ds => d<w ∧ allowed w s a d ∧ Legal w n (s-d) (after w a d) ds

def rank (w : Nat) : Nat → Nat → Nat → List Nat → Nat
  | 0, _, _, _ => 0
  | _+1, _, _, [] => 0
  | n+1, s, a, d::ds => pref (bucket w n s a) d + rank w n (s-d) (after w a d) ds

def unrank (w : Nat) : Nat → Nat → Nat → Nat → Option (List Nat)
  | 0, s, _, r => if s=0 ∧ r=0 then some [] else none
  | n+1, s, a, r => do
      let (d,u) ← locate (bucket w n s a) w r
      let tail ← unrank w n (s-d) (after w a d) u
      return d::tail

theorem legal_shape (w n s a : Nat) (v : List Nat) :
    Legal w n s a v ↔ v.length=n ∧ v.sum=s ∧ (∀ d ∈ v, d<w) ∧ v.count (w-2)≤a := by
  induction n generalizing s a v with
  | zero =>
    cases v with
    | nil => simp [Legal,eq_comm]
    | cons d ds => simp [Legal]
  | succ n ih =>
    cases v with
    | nil => simp [Legal]
    | cons d ds =>
      simp only [Legal, allowed, ih, List.length_cons, Nat.add_right_cancel_iff,
        List.sum_cons, List.forall_mem_cons]
      constructor
      · rintro ⟨hd,⟨hs,hcap⟩,hlen,hsum,hall,hcnt⟩
        refine ⟨hlen,by omega,⟨hd,hall⟩,?_⟩
        by_cases he : d=w-2
        · subst d
          have hpos := hcap rfl
          simp [after] at hcnt
          rw [List.count_cons_self];omega
        · rw [List.count_cons_of_ne he]
          simpa [after,he] using hcnt
      · rintro ⟨hlen,hsum,⟨hd,hall⟩,hcnt⟩
        have hs : d≤s := by omega
        by_cases he : d=w-2
        · subst d
          rw [List.count_cons_self] at hcnt
          exact ⟨hd,⟨hs,fun _ => by omega⟩,hlen,by omega,hall,by simp [after];omega⟩
        · rw [List.count_cons_of_ne he] at hcnt
          exact ⟨hd,⟨hs,fun h => False.elim (he h)⟩,hlen,by omega,hall,by simpa [after,he] using hcnt⟩

theorem unrank_in_range (w n s a r : Nat) (h : r < count w n s a) :
    ∃ ds, unrank w n s a r = some ds ∧ Legal w n s a ds ∧ rank w n s a ds=r := by
  induction n generalizing s a r with
  | zero =>
    have hz : s=0 := by
      by_cases hn : s=0
      · exact hn
      · simp [count,hn] at h
    subst s
    have hr : r=0 := Nat.lt_one_iff.mp (by simpa [count] using h)
    subst r; exact ⟨[],rfl,⟨rfl,rfl⟩,rfl⟩
  | succ n ih =>
    have hb : r<pref (bucket w n s a) w := h
    obtain ⟨d,u,hd,hu,he,hc⟩ := locate_exists _ hb
    have ha : allowed w s a d := by
      by_cases hn : allowed w s a d
      · exact hn
      · simp [bucket,hn] at hu
    have ht : u<count w n (s-d) (after w a d) := by simpa [bucket,ha] using hu
    obtain ⟨ds,hy,hv,hr⟩ := ih _ _ u ht
    refine ⟨d::ds,?_,⟨hd,ha,hv⟩,?_⟩
    · simp [unrank,hc,hy]
    · change pref (bucket w n s a) d + rank w n (s-d) (after w a d) ds = r
      rw [hr,←he]

theorem rank_in_range (w n s a : Nat) (ds : List Nat) (h : Legal w n s a ds) :
    rank w n s a ds < count w n s a ∧ unrank w n s a (rank w n s a ds) = some ds := by
  induction n generalizing s a ds with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨Nat.zero_lt_one,rfl⟩
  | succ n ih =>
    cases ds with
    | nil => exact False.elim h
    | cons d xs =>
      obtain ⟨hd,ha,hv⟩ := h
      obtain ⟨hr,hu⟩ := ih _ _ xs hv
      let u := rank w n (s-d) (after w a d) xs
      have hb : u<bucket w n s a d := by simpa [u,bucket,ha] using hr
      have le : pref (bucket w n s a) d+bucket w n s a d ≤ pref (bucket w n s a) w :=
        pref_mono _ (show d+1≤w from hd)
      constructor
      · change pref (bucket w n s a) d+u<pref (bucket w n s a) w
        omega
      · have hl := locate_at (bucket w n s a) hd hb
        change unrank w (n+1) s a (pref (bucket w n s a) d+u) = _
        simp [unrank,hl,u,hu]

theorem equal_rank_iff {w n s a : Nat} {x y : List Nat}
    (hx : Legal w n s a x) (hy : Legal w n s a y) :
    rank w n s a x = rank w n s a y ↔ x=y := by
  constructor
  · intro h
    have ax := (rank_in_range w n s a x hx).2
    have ay := (rank_in_range w n s a y hy).2
    rw [h,ay] at ax
    exact (Option.some.inj ax).symm
  · intro h;rw [h]

end ShrincsGolfCandidate.Enum15.Language
