import Fast
import Profiles
namespace ShrincsGolfCandidate.Enum15.Language
open ShrincsGolfCandidate.Enum15

/-- Nonfinal selection plus the direct last-digit check, as distinguished in unrank.c. -/
def codeList (w : Nat) : Nat → Nat → Nat → Nat → Option (List Nat)
  | 0,s,_,r => if s=0 ∧ r=0 then some [] else none
  | 1,s,a,r => if r=0 ∧ s<w ∧ (s=w-2 → 0<a) then some [s] else none
  | n+2,s,a,r => do
    let (d,u) ← fastStep w (n+1) s a r
    let ds ← codeList w (n+1) (s-d) (after w a d) u
    return d::ds

theorem code_rank (w n s a : Nat) (ds : List Nat) (wlo : 3≤w) (whi : w≤66) (room : a≤1)
    (hv : Legal w n s a ds) : codeList w n s a (rank w n s a ds)=some ds := by
  induction n generalizing s a ds with
  | zero => obtain ⟨rfl,rfl⟩ := hv;rfl
  | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨hr,hu⟩ := rank_in_range _ _ _ _ _ hv
      obtain ⟨hz,hw,ha,hs⟩ := last_digit_state _ _ _ _ hr
      have eq := Option.some.inj (hs.symm.trans hu)
      rw [codeList,if_pos ⟨hz,hw,ha⟩,eq]
    | succ m =>
      cases ds with
      | nil => exact False.elim hv
      | cons d ds =>
        obtain ⟨hd,ha,hv⟩ := hv
        let u := rank w (m+1) (s-d) (after w a d) ds
        have below := (rank_in_range _ _ _ _ _ hv).1
        have live : u<bucket w (m+1) s a d := by simpa [u,bucket,ha] using below
        have picked := fast_bucket w (m+1) s a d u wlo whi room hd live
        have cap : after w a d≤1 := by unfold after;omega
        have tailOk := ih (s-d) (after w a d) ds cap hv
        change codeList w (m+2) s a (pref (bucket w (m+1) s a) d+u)=some (d::ds)
        simp [codeList,picked,u,tailOk]

theorem code_agrees (w n s a r : Nat) (wlo : 3≤w) (whi : w≤66) (room : a≤1) (h : r<count w n s a) :
    codeList w n s a r=unrank w n s a r := by
  obtain ⟨v,hu,hv,hr⟩ := unrank_in_range w n s a r h
  rw [hu,←hr]
  exact code_rank _ _ _ _ v wlo whi room hv

def fixedCode (w n s limit : Nat) (t : Carry) (q : Answer) :=
  (select limit t q).bind (codeList w n s 1)

theorem fixedCode_eq (w n s limit : Nat) (t : Carry) (q : Answer) (wlo : 3≤w) (whi : w≤66)
    (size : count w n s 1=limit) :
    fixedCode w n s limit t q = candidateDigits w n s limit t q := by
  unfold fixedCode candidateDigits
  cases got : select limit t q with
  | none => rfl
  | some r =>
    obtain ⟨admit,he,_⟩ := read_select got
    have bound := (word_fields _ admit).1
    rw [he,←size] at bound
    exact code_agrees _ _ _ _ _ wlo whi (by decide) bound

def useCodeFiber {w n s lim : Nat} (v : List Nat) (t : Carry) (wlo : 3≤w) (whi : w≤66)
    (size : count w n s 1=lim)
    (f : Iso (High × Fin 489) {q : Answer // candidateDigits w n s lim t q=some v}) :
    Iso (High × Fin 489) {q : Answer // fixedCode w n s lim t q=some v} :=
  let eq := fun q => fixedCode_eq w n s lim t q wlo whi size
  { to := fun x => ⟨(f.to x).val,(eq _).trans (f.to x).property⟩
    inv := fun q => f.inv ⟨q.val,(eq _).symm.trans q.property⟩
    inv_to := fun x => f.inv_to x
    to_inv := fun q => by
      apply Subtype.ext
      exact congrArg (fun y : {a : Answer // candidateDigits w n s lim t a=some v} => y.val)
        (f.to_inv ⟨q.val,(eq _).symm.trans q.property⟩) }

def earlyCodeFiber (v : List Nat) (hv : Legal 65 20 524 1 v) (t : Carry) :
    Iso (High × Fin 489) {q : Answer // fixedCode 65 20 524 nEarly t q=some v} :=
  useCodeFiber v t (by decide) (by decide) early_count (earlyVectorFiber v hv t)

def lateCodeFiber (v : List Nat) (hv : Legal 43 22 402 1 v) (t : Carry) :
    Iso (High × Fin 489) {q : Answer // fixedCode 43 22 402 nLate t q=some v} :=
  useCodeFiber v t (by decide) (by decide) late_count (lateVectorFiber v hv t)

end ShrincsGolfCandidate.Enum15.Language
