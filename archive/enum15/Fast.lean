import AlphabetCount
import Search
namespace ShrincsGolfCandidate.Enum15.Language
open ShrincsGolfCandidate.Enum15.Search

def row (w n a k : Nat) := pref (fun j => count w n j a) (k+1)
def leftPrefix (p : Nat → Nat) (lo : Nat) := if lo=0 then 0 else p (lo-1)

theorem row_mono (w n a i j : Nat) (h : i≤j) : row w n a i ≤ row w n a j :=
  pref_mono _ (Nat.succ_le_succ h)

theorem row_point (w n a k : Nat) : point (row w n a) k = count w n k a := by
  cases k with
  | zero => simp [point,row,pref]
  | succ k => simp [point,row,pref]

theorem row_left (w n a k : Nat) : leftPrefix (row w n a) k = pref (fun j => count w n j a) k := by
  cases k with
  | zero => rfl
  | succ k => simp [leftPrefix,row]

/-- Reversed cumulative sum of the ordinary-digit buckets, including truncated or empty tails. -/
theorem ordinary_prefix (w n s a d : Nat) (limit : d≤w-2) :
    pref (bucket w n s a) d + pref (fun j => count w n j a) (s+1-d) = row w n a s := by
  induction d with
  | zero => simp [row,pref]
  | succ d ih =>
    have hd : d≠w-2 := by omega
    have prev := ih (by omega)
    by_cases hs : d≤s
    · have hb : bucket w n s a d=count w n (s-d) a := by simp [bucket,allowed,after,hs,hd]
      have re : s+1-d=(s-d)+1 := by omega
      rw [re] at prev
      change pref (bucket w n s a) d+(pref (fun j => count w n j a) (s-d)+count w n (s-d) a)=_ at prev
      rw [show s+1-(d+1)=s-d by omega]
      change (pref (bucket w n s a) d+bucket w n s a d) + _ = _
      rw [hb];omega
    · have hb : bucket w n s a d=0 := by simp [bucket,allowed,hs]
      have r0 : s+1-d=0 := by omega
      rw [r0] at prev
      change (pref (bucket w n s a) d+bucket w n s a d) + _ = _
      rw [hb,show s+1-(d+1)=0 by omega,Nat.add_zero]
      exact prev

def before (w n s a : Nat) := row w n a s - leftPrefix (row w n a) (s-(w-3))
def exceptional (w n s a : Nat) :=
  if 0<a ∧ w-2≤s then point (row w n 0) (s-(w-2)) else 0

theorem before_eq (w n s a : Nat) (width : 3≤w) :
    before w n s a = pref (bucket w n s a) (w-2) := by
  have h := ordinary_prefix w n s a (w-2) (Nat.le_refl _)
  rw [show s+1-(w-2)=s-(w-3) by omega] at h
  unfold before;rw [row_left];omega

theorem exceptional_eq (w n s a : Nat) (room : a≤1) :
    exceptional w n s a = bucket w n s a (w-2) := by
  by_cases hs : w-2≤s <;> by_cases ha : a=0
  · subst a;simp [exceptional,bucket,allowed]
  · have one : a=1 := by omega
    subst a;simp [exceptional,bucket,allowed,after,hs,row_point]
  · subst a;simp [exceptional,bucket,allowed]
  · have pos : 0<a := by omega
    simp [exceptional,bucket,allowed,hs]

/-- The three numerical branches in unrank.c; the nonfinal row represents n remaining digits. -/
def fastStep (w n s a r : Nat) : Option (Nat × Nat) :=
  let p := row w n a
  let b := before w n s a
  if r<b then
    let k := (lower p (p s-1-r) 6 (s-(w-3)) s).1
    some (s-k,r-(p s-p k))
  else
    let u := r-b
    let e := exceptional w n s a
    if u<e then some (w-2,u)
    else if w-1≤s ∧ u-e<point p (s-(w-1)) then some (w-1,u-e)
    else none

theorem fast_bucket (w n s a d u : Nat) (wlo : 3≤w) (whi : w≤66) (room : a≤1)
    (hd : d<w) (live : u<bucket w n s a d) :
    fastStep w n s a (pref (bucket w n s a) d+u) = some (d,u) := by
  have active : allowed w s a d := by
    by_cases hh : allowed w s a d
    · exact hh
    · simp [bucket,hh] at live
  have ds := active.1
  by_cases ordinary : d<w-2
  · have lim : d≤w-2 := by omega
    have earlier : pref (bucket w n s a) d+bucket w n s a d ≤ pref (bucket w n s a) (w-2) :=
      pref_mono _ (show d+1≤w-2 by omega)
    have front : pref (bucket w n s a) d+u < before w n s a := by rw [before_eq _ _ _ _ wlo];omega
    have sub := ordinary_prefix w n s a d lim
    rw [show s+1-d=(s-d)+1 by omega] at sub
    change pref (bucket w n s a) d+row w n a (s-d)=row w n a s at sub
    have rem : u<point (row w n a) (s-d) := by
      rw [row_point];simpa [bucket,active,after,show d≠w-2 by omega] using live
    have picked := ordinary_choice (row w n a) (row_mono w n a) w s d u whi (by omega) ds rem
    rw [fastStep,if_pos front]
    rw [show pref (bucket w n s a) d=row w n a s-row w n a (s-d) by omega]
    exact congrArg some (Prod.ext picked.1 picked.2.1)
  · by_cases special : d=w-2
    · subst d
      rw [fastStep,before_eq _ _ _ _ wlo,exceptional_eq _ _ _ _ room]
      simp [show ¬pref (bucket w n s a) (w-2)+u<pref (bucket w n s a) (w-2) by omega,live]
    · have last : d=w-1 := by omega
      have re : pref (bucket w n s a) d = before w n s a+exceptional w n s a := by
        rw [before_eq _ _ _ _ wlo,exceptional_eq _ _ _ _ room,show d=(w-2)+1 by omega,pref]
      have pointLive : u<point (row w n a) (s-(w-1)) := by
        rw [row_point,← last];simpa [bucket,active,after,special] using live
      rw [fastStep,re]
      simp only [if_neg (show ¬ before w n s a+exceptional w n s a+u<before w n s a by omega),
        show before w n s a+exceptional w n s a+u-before w n s a=exceptional w n s a+u by omega,
        if_neg (show ¬ exceptional w n s a+u<exceptional w n s a by omega),
        Nat.add_sub_cancel_left,if_pos (show w-1≤s ∧ u<point _ _ from ⟨by omega,pointLive⟩),last]

/-- Equivalent mathematical loop using the cumulative rows; it consumes no digests internally. -/
def fastList (w : Nat) : Nat → Nat → Nat → Nat → Option (List Nat)
  | 0,s,_,r => if s=0 ∧ r=0 then some [] else none
  | n+1,s,a,r => do
    let (d,u) ← fastStep w n s a r
    let ds ← fastList w n (s-d) (after w a d) u
    return d::ds

theorem fast_rank (w n s a : Nat) (ds : List Nat) (wlo : 3≤w) (whi : w≤66) (room : a≤1)
    (hv : Legal w n s a ds) : fastList w n s a (rank w n s a ds)=some ds := by
  induction n generalizing s a ds with
  | zero => obtain ⟨rfl,rfl⟩ := hv;rfl
  | succ n ih =>
    cases ds with
    | nil => exact False.elim hv
    | cons d ds =>
      obtain ⟨hd,ha,hv⟩ := hv
      let u := rank w n (s-d) (after w a d) ds
      have below := (rank_in_range _ _ _ _ _ hv).1
      have live : u<bucket w n s a d := by simpa [u,bucket,ha] using below
      have picked := fast_bucket w n s a d u wlo whi room hd live
      have cap : after w a d≤1 := by unfold after;omega
      have tailOk := ih (s-d) (after w a d) ds cap hv
      change fastList w (n+1) s a (pref (bucket w n s a) d+u)=some (d::ds)
      simp [fastList,picked,u,tailOk]

theorem fast_in_range (w n s a r : Nat) (wlo : 3≤w) (whi : w≤66) (room : a≤1) (h : r<count w n s a) :
    ∃ v, fastList w n s a r=some v ∧ Legal w n s a v ∧ rank w n s a v=r := by
  obtain ⟨v,_,hv,hr⟩ := unrank_in_range w n s a r h
  exact ⟨v,hr ▸ fast_rank w n s a v wlo whi room hv,hv,hr⟩

theorem fast_agrees (w n s a r : Nat) (wlo : 3≤w) (whi : w≤66) (room : a≤1) (h : r<count w n s a) :
    fastList w n s a r=unrank w n s a r := by
  obtain ⟨v,hu,hv,hr⟩ := unrank_in_range w n s a r h
  rw [hu,←hr]
  exact fast_rank _ _ _ _ v wlo whi room hv

theorem last_digit_state (w s a r : Nat) (h : r<count w 1 s a) :
    r=0 ∧ s<w ∧ (s=w-2 → 0<a) ∧ unrank w 1 s a r=some [s] := by
  obtain ⟨v,hu,hv,hr⟩ := unrank_in_range w 1 s a r h
  cases v with
  | nil => exact False.elim hv
  | cons d xs =>
    obtain ⟨hd,ha,hv⟩ := hv
    obtain ⟨rfl,hz⟩ := hv
    have sd : s=d := by have := ha.1;omega
    subst s
    have pre : pref (bucket w 0 d a) d=0 := by
      apply Nat.eq_zero_of_le_zero
      change pref (bucket w 0 d a) d ≤ d*0
      apply pref_bound;intro k hk
      unfold bucket;split
      · simp [count,show d-k≠0 by omega]
      · exact Nat.le_refl _
    change pref (bucket w 0 d a) d + 0 = r at hr
    exact ⟨by omega,hd,ha.2,hu⟩

end ShrincsGolfCandidate.Enum15.Language
